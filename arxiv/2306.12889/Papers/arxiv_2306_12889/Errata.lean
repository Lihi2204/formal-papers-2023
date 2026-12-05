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

public import Papers.arxiv_2306_12889.AccommodationExample
public import Papers.arxiv_2306_12889.PsiIntervals

/-!
# Counterexamples for Source Statement Discrepancies

This module formalizes compiling counterexamples—on genuine collections, capacities/monotone
measures, and families of conditional aggregation operators satisfying all standing assumptions of
`arXiv:2306.12889`—exhibiting each source statement discrepancy documented in
`README.md#formalization-notes`.

## Main declarations

- `weakestMeasure_swapped_choquet_counterexample`,
  `greatestMeasure_swapped_choquet_counterexample`: swap of `greatestMeasure` and `weakestMeasure`
  in the displayed conclusions of Corollary 5.3(i)–(ii).
- `not_forall_singleton_eq_shapleyValue_of_sum_ne_one`,
  `accommodation_singleton_shapley_impossible`, `shapleyValue_accommodation_ne_singleton`:
  impossibility of `m {i} = shapleyValue m i` for capacities whose singleton weights do not sum to
  `1` (`main.tex:1332` vs. Table 1 `\label{charaktery}` and Table 6
  `\label{monotone_measure_Shapley}`).
- `mu_psiR_not_antitone_counterexample`: non-antitonicity of `i ↦ μ (E_ (psiR E_ μ i)).1ᶜ` for
  Remark 6.8 (`main.tex:1658-1668`).
- `psi_strict_left_pred_lt_hyp_impossible`: impossibility of the literal `<` hypothesis in Lemma
  6.10(ii1).
- `psiR_zero_convention_counterexample`: failure of the `ψ^*(-1) = 0` convention at `α = 0` in
  Proposition 6.11 and `main.tex:1725`.
- `isIntegralEquiv_psi_pos_idx_counterexample`: failure of restricting `i'` to `0 < i'.1` in Remark
  6.14 (`main.tex:1789-1792`).
- `isIntegralEquiv_psiL_unprimed_counterexample`, `isIntegralEquiv_psiL_primed_counterexample`:
  counterexamples to the parenthetical `psiL` criterion in Corollary 6.15 (`main.tex:1809`), both
  literally (shared `E_*`, `ψ_*`) and with distinct primed enumerations.
- `intEquivEx2_condMax_display_mismatch`: numerical mismatch (`5 ≠ 9`) when `A^max` replaces
  `A^sum` in the display of Example 6.18 (`main.tex:1884`).
- `algMeasEnum_uncomplemented_pool_counterexample`: unmatched complement `{0}ᶜ` when Appendix
  Algorithm 3 (`\label{alg_EF}`, `main.tex:2225`) initializes `ℰ' := ℰ` instead of
  `complCollection ℰ`.

## Source correspondence

Exhibits counterexamples to the literal compiled statements in `arXiv:2306.12889` at Corollary
5.3(i)–(ii) (`\label{specimieryCh}`, `main.tex:1222-1223`), the Section 5 Shapley calibration
display (`main.tex:1332`), Remark 6.8 (`main.tex:1658-1668`), Lemma 6.10(ii1)
(`\label{lema_ku_psi}`, `main.tex:1694`), Proposition 6.11 (`\label{skratenie_cez_psi}`,
`main.tex:1712-1725`), Remark 6.14 and Corollary 6.15 (`main.tex:1789-1809`), Example 6.18
(`main.tex:1884`), and Appendix Algorithm 3 (`\label{alg_EF}`, `main.tex:2225`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2306_12889

/-! ### Shared Finite Measures and Helpers -/

section Helpers

private def capFin2 (v0 v1 : ℝ) (F : Finset (Fin 2)) : ℝ :=
  if (0 : Fin 2) ∈ F then if (1 : Fin 2) ∈ F then 1 else v0
  else if (1 : Fin 2) ∈ F then v1 else 0

private lemma capFin2_empty (v0 v1 : ℝ) : capFin2 v0 v1 ∅ = 0 := by
  simp [capFin2]

private lemma capFin2_univ (v0 v1 : ℝ) : capFin2 v0 v1 Finset.univ = 1 := by
  simp [capFin2]

private lemma isCapacity_capFin2 {v0 v1 : ℝ} (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv01 : v0 ≤ 1)
    (hv11 : v1 ≤ 1) : IsCapacity Finset.univ (capFin2 v0 v1) := by
  have hnonneg : ∀ F : Finset (Fin 2), 0 ≤ capFin2 v0 v1 F := fun F ↦ by
    rw [capFin2]; split_ifs <;> linarith
  refine ⟨⟨fun F _ ↦ hnonneg F, capFin2_empty v0 v1, fun E _ F _ hEF ↦ ?_,
    fun _ ↦ by rw [capFin2_univ]; exact zero_lt_one⟩, capFin2_univ v0 v1⟩
  rw [capFin2, capFin2]
  by_cases h0E : (0 : Fin 2) ∈ E <;> by_cases h1E : (1 : Fin 2) ∈ E
  · simp [h0E, h1E, hEF h0E, hEF h1E]
  · simp only [h0E, h1E, hEF h0E, ↓reduceIte]; split_ifs <;> linarith
  · simp only [h0E, h1E, hEF h1E, ↓reduceIte]; split_ifs <;> linarith
  · simp only [h0E, h1E, ↓reduceIte]; split_ifs <;> linarith

private lemma monotone_of_erase_le_real {α : Type*} [DecidableEq α]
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

private lemma isMonotoneMeasure_compl_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure Finset.univ μ) :
    IsMonotoneMeasure (complCollection (Finset.univ : Finset (Finset ι))) μ :=
  ⟨fun F _ ↦ hμ.nonneg (Finset.mem_univ F), hμ.map_empty,
    fun E _ F _ hEF ↦ hμ.mono (Finset.mem_univ E) (Finset.mem_univ F) hEF,
    fun _ ↦ hμ.univ_pos (Finset.mem_univ _)⟩

private lemma prefixMinReal_fin4 (g : Fin 4 → ℝ) {v0 v1 v2 v3 : ℝ}
    (h0 : g 0 = v0) (h1 : g 1 = v1) (h2 : g 2 = v2) (h3 : g 3 = v3) :
    prefixMinReal g 0 = v0 ∧
    prefixMinReal g 1 = min v0 v1 ∧
    prefixMinReal g 2 = min (min v0 v1) v2 ∧
    prefixMinReal g 3 = min (min (min v0 v1) v2) v3 := by
  have hk4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have p0 : prefixMinReal g 0 = v0 := by
    refine le_antisymm ((prefixMinReal_le g le_rfl).trans_eq h0)
      ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
    have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hk))
    rw [hk0, h0]
  have p1 : prefixMinReal g 1 = min v0 v1 := by
    refine le_antisymm
      (le_min ((prefixMinReal_le g (by decide : (0 : Fin 4) ≤ 1)).trans_eq h0)
        ((prefixMinReal_le g le_rfl).trans_eq h1))
      ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
    rcases hk4 k with rfl | rfl | rfl | rfl
    · rw [h0]; exact min_le_left _ _
    · rw [h1]; exact min_le_right _ _
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
  have p2 : prefixMinReal g 2 = min (min v0 v1) v2 := by
    refine le_antisymm
      (le_min (le_min ((prefixMinReal_le g (by decide : (0 : Fin 4) ≤ 2)).trans_eq h0)
          ((prefixMinReal_le g (by decide : (1 : Fin 4) ≤ 2)).trans_eq h1))
        ((prefixMinReal_le g le_rfl).trans_eq h2))
      ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
    rcases hk4 k with rfl | rfl | rfl | rfl
    · rw [h0]; exact (min_le_left _ _).trans (min_le_left _ _)
    · rw [h1]; exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [h2]; exact min_le_right _ _
    · exact absurd hk (by decide)
  have p3 : prefixMinReal g 3 = min (min (min v0 v1) v2) v3 := by
    refine le_antisymm
      (le_min (le_min (le_min ((prefixMinReal_le g (by decide : (0 : Fin 4) ≤ 3)).trans_eq h0)
            ((prefixMinReal_le g (by decide : (1 : Fin 4) ≤ 3)).trans_eq h1))
          ((prefixMinReal_le g (by decide : (2 : Fin 4) ≤ 3)).trans_eq h2))
        ((prefixMinReal_le g le_rfl).trans_eq h3))
      ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
    rcases hk4 k with rfl | rfl | rfl | rfl
    · rw [h0]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · rw [h1]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · rw [h2]; exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [h3]; exact min_le_right _ _
  exact ⟨p0, p1, p2, p3⟩

private noncomputable def equivUnivFinset {κ n : ℕ} (hcard : Fintype.card (Finset (Fin n)) = κ)
    (sets : Fin κ → Finset (Fin n)) (hinj : Function.Injective sets) :
    Fin κ ≃ {E : Finset (Fin n) // E ∈ (Finset.univ : Finset (Finset (Fin n)))} :=
  Equiv.ofBijective (fun k ↦ ⟨sets k, Finset.mem_univ _⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), by simp [hcard]⟩)

private lemma equivUnivFinset_val {κ n : ℕ} (hcard : Fintype.card (Finset (Fin n)) = κ)
    (sets : Fin κ → Finset (Fin n)) (hinj : Function.Injective sets) (k : Fin κ) :
    (equivUnivFinset hcard sets hinj k).1 = sets k := rfl

private noncomputable def enumFin2Std :
    Fin 4 ≃ {E : Finset (Fin 2) // E ∈ (Finset.univ : Finset (Finset (Fin 2)))} :=
  equivUnivFinset (by decide : Fintype.card (Finset (Fin 2)) = 4)
    ![∅, {0}, {1}, {0, 1}] (by decide)

private lemma enumFin2Std_val (k : Fin 4) :
    (enumFin2Std k).1 = (![∅, {0}, {1}, {0, 1}] : Fin 4 → Finset (Fin 2)) k := rfl

private lemma isNondecSetEnum_condSum_enumFin2Std {x : Fin 2 → ℝ}
    (hx0 : 0 ≤ x 0) (hx01 : x 0 ≤ x 1) :
    IsNondecSetEnum Finset.univ condSum x enumFin2Std := by
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
  fin_cases k <;> simp [enumFin2Std_val, condSum_def] <;> linarith

private lemma seqWithTop_condSum_fin4 {x : Fin 2 → ℝ} (sets : Fin 4 → Finset (Fin 2))
    (hinj : Function.Injective sets) {v0 v1 v2 v3 : ℝ}
    (h0 : condSum (sets 0) x = v0) (h1 : condSum (sets 1) x = v1)
    (h2 : condSum (sets 2) x = v2) (h3 : condSum (sets 3) x = v3) :
    let E_ := equivUnivFinset (by decide : Fintype.card (Finset (Fin 2)) = 4) sets hinj
    seqWithTop (fun k ↦ condSum (E_ k).1 x) 0 = (v0 : WithTop ℝ) ∧
    seqWithTop (fun k ↦ condSum (E_ k).1 x) 1 = (v1 : WithTop ℝ) ∧
    seqWithTop (fun k ↦ condSum (E_ k).1 x) 2 = (v2 : WithTop ℝ) ∧
    seqWithTop (fun k ↦ condSum (E_ k).1 x) 3 = (v3 : WithTop ℝ) := by
  intro E_
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [E_, equivUnivFinset_val, h0] using seqWithTop_fin (fun k ↦ condSum (E_ k).1 x) 0
  · simpa [E_, equivUnivFinset_val, h1] using seqWithTop_fin (fun k ↦ condSum (E_ k).1 x) 1
  · simpa [E_, equivUnivFinset_val, h2] using seqWithTop_fin (fun k ↦ condSum (E_ k).1 x) 2
  · have hfin : seqWithTop (fun k ↦ condSum (E_ k).1 x) 3 =
        (condSum (E_ (3 : Fin 4)).1 x : WithTop ℝ) :=
      seqWithTop_fin (fun k ↦ condSum (E_ k).1 x) 3
    simpa [E_, equivUnivFinset_val, h3] using hfin

private lemma seqWithTop_condSum_enumFin2Std {x : Fin 2 → ℝ} {v0 v1 v2 v3 : ℝ}
    (h0 : condSum ∅ x = v0) (h1 : condSum {0} x = v1)
    (h2 : condSum {1} x = v2) (h3 : condSum {0, 1} x = v3) :
    seqWithTop (fun k ↦ condSum (enumFin2Std k).1 x) 0 = (v0 : WithTop ℝ) ∧
    seqWithTop (fun k ↦ condSum (enumFin2Std k).1 x) 1 = (v1 : WithTop ℝ) ∧
    seqWithTop (fun k ↦ condSum (enumFin2Std k).1 x) 2 = (v2 : WithTop ℝ) ∧
    seqWithTop (fun k ↦ condSum (enumFin2Std k).1 x) 3 = (v3 : WithTop ℝ) :=
  seqWithTop_condSum_fin4 ![∅, {0}, {1}, {0, 1}] (by decide) h0 h1 h2 h3

end Helpers

/-! ### Corollary 5.3(i)–(ii) (`\label{specimieryCh}`, lines 1222–1223) -/

section CorollaryFiveThree

/-- On `Finset.univ` over `Fin 2` with `condSum`, `x = ![1, 2]`, and `weakestMeasure`, all
collection, FCA, nonnegativity, and monotone-measure axioms hold while
`genChoquet ℰ condSum weakestMeasure x ≠ condSum Finset.univ x`. -/
theorem weakestMeasure_swapped_choquet_counterexample :
    let ℰ : Finset (Finset (Fin 2)) := Finset.univ
    let x : Fin 2 → ℝ := ![1, 2]
    IsCollection ℰ ∧ IsFCA ℰ condSum ∧ (∀ i, 0 ≤ x i) ∧
      IsMonotoneMeasure (complCollection ℰ) (weakestMeasure (ι := Fin 2)) ∧
      genChoquet ℰ condSum weakestMeasure x ≠ condSum Finset.univ x := by
  let ℰ : Finset (Finset (Fin 2)) := Finset.univ
  let x : Fin 2 → ℝ := ![1, 2]
  have hℰ : IsCollection ℰ := ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  refine ⟨hℰ, isFCA_condSum ℰ, hx,
    isMonotoneMeasure_compl_univ (isMonotoneMeasure_weakestMeasure (ι := Fin 2)), ?_⟩
  rw [genChoquet_weakestMeasure hℰ (isFCA_condSum ℰ) hx]
  have hne : (ℰ.filter Finset.Nonempty).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
  have hmin : (ℰ.filter Finset.Nonempty).inf' hne (fun E ↦ condSum E x) = 1 := by
    have hflt : ℰ.filter Finset.Nonempty = {{0}, {1}, {0, 1}} := by decide
    have hle : ∀ E ∈ ℰ.filter Finset.Nonempty, (1 : ℝ) ≤ condSum E x := fun E hE ↦ by
      rw [hflt] at hE
      rcases Finset.mem_insert.mp hE with rfl | hE
      · simp [condSum_def, x]
      · rcases Finset.mem_insert.mp hE with rfl | hE
        · simp [condSum_def, x]
        · rw [Finset.mem_singleton.mp hE]; simp [condSum_def, x]
    refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr hle)
    have h0 : ({0} : Finset (Fin 2)) ∈ ℰ.filter Finset.Nonempty := by decide
    exact (Finset.inf'_le (fun E ↦ condSum E x) h0).trans (by simp [condSum_def, x])
  have huniv : condSum (Finset.univ : Finset (Fin 2)) x = 3 := by
    simp [condSum_def, Fin.sum_univ_two, x]; norm_num
  rw [hmin, huniv]
  norm_num

/-- On `Finset.univ` over `Fin 2` with `condSum`, `x = ![1, 2]`, and `greatestMeasure`, all
collection, FCA, nonnegativity, and monotone-measure axioms hold while
`genChoquet ℰ condSum greatestMeasure x` differs from `min_{E ≠ ∅} condSum E x`. -/
theorem greatestMeasure_swapped_choquet_counterexample :
    let ℰ : Finset (Finset (Fin 2)) := Finset.univ
    let x : Fin 2 → ℝ := ![1, 2]
    let m := (ℰ.filter Finset.Nonempty).inf'
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
      fun E ↦ condSum E x
    IsCollection ℰ ∧ IsFCA ℰ condSum ∧ (∀ i, 0 ≤ x i) ∧
      IsMonotoneMeasure (complCollection ℰ) (greatestMeasure (ι := Fin 2)) ∧
      genChoquet ℰ condSum greatestMeasure x ≠ m := by
  let ℰ : Finset (Finset (Fin 2)) := Finset.univ
  let x : Fin 2 → ℝ := ![1, 2]
  have hℰ : IsCollection ℰ := ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  refine ⟨hℰ, isFCA_condSum ℰ, hx,
    isMonotoneMeasure_compl_univ (isMonotoneMeasure_greatestMeasure (ι := Fin 2)), ?_⟩
  rw [genChoquet_greatestMeasure hℰ (isFCA_condSum ℰ) hx]
  have hmin : (ℰ.filter Finset.Nonempty).inf'
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
      (fun E ↦ condSum E x) = 1 := by
    have hflt : ℰ.filter Finset.Nonempty = {{0}, {1}, {0, 1}} := by decide
    have hle : ∀ E ∈ ℰ.filter Finset.Nonempty, (1 : ℝ) ≤ condSum E x := fun E hE ↦ by
      rw [hflt] at hE
      rcases Finset.mem_insert.mp hE with rfl | hE
      · simp [condSum_def, x]
      · rcases Finset.mem_insert.mp hE with rfl | hE
        · simp [condSum_def, x]
        · rw [Finset.mem_singleton.mp hE]; simp [condSum_def, x]
    refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr hle)
    have h0 : ({0} : Finset (Fin 2)) ∈ ℰ.filter Finset.Nonempty := by decide
    exact (Finset.inf'_le (fun E ↦ condSum E x) h0).trans (by simp [condSum_def, x])
  have huniv : condSum (Finset.univ : Finset (Fin 2)) x = 3 := by
    simp [condSum_def, Fin.sum_univ_two, x]; norm_num
  rw [hmin, huniv]
  norm_num

end CorollaryFiveThree

/-! ### Section 5 Shapley Calibration Display (`main.tex:1332`, Tables 1 and 6) -/

section ShapleyCalibrationErratum

/-- No capacity `m` on `Finset.univ` with `∑ i, m {i} ≠ 1` can satisfy
`∀ i, m {i} = shapleyValue m i`, since `∑ i, shapleyValue m i = 1`. -/
theorem not_forall_singleton_eq_shapleyValue_of_sum_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : Finset ι → ℝ} (hm : IsCapacity Finset.univ m) (hsum : ∑ i : ι, m {i} ≠ 1) :
    ¬ (∀ i : ι, m {i} = shapleyValue m i) := by
  intro heq
  apply hsum
  calc ∑ i : ι, m {i}
      = ∑ i : ι, shapleyValue m i := Finset.sum_congr rfl fun i _ ↦ heq i
    _ = 1 := sum_shapleyValue_eq_one hm

/-- None of the three singleton-weight profiles in Table 1 (`(0.3, 0.8, 0.1)`, `(0.75, 0.4, 0.2)`,
`(0.2, 0.5, 0.7)`) admits any capacity `m` on `Finset.univ` (`Finset (Fin 3)`) satisfying
`∀ i, m {i} = shapleyValue m i`. -/
theorem accommodation_singleton_shapley_impossible :
    (¬ ∃ m : Finset (Fin 3) → ℝ, IsCapacity Finset.univ m ∧
      m {0} = 0.3 ∧ m {1} = 0.8 ∧ m {2} = 0.1 ∧ ∀ i, m {i} = shapleyValue m i) ∧
    (¬ ∃ m : Finset (Fin 3) → ℝ, IsCapacity Finset.univ m ∧
      m {0} = 0.75 ∧ m {1} = 0.4 ∧ m {2} = 0.2 ∧ ∀ i, m {i} = shapleyValue m i) ∧
    (¬ ∃ m : Finset (Fin 3) → ℝ, IsCapacity Finset.univ m ∧
      m {0} = 0.2 ∧ m {1} = 0.5 ∧ m {2} = 0.7 ∧ ∀ i, m {i} = shapleyValue m i) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm, h0, h1, h2, heq⟩
    exact not_forall_singleton_eq_shapleyValue_of_sum_ne_one hm
      (by rw [Fin.sum_univ_three, h0, h1, h2]; norm_num) heq
  · rintro ⟨m, hm, h0, h1, h2, heq⟩
    exact not_forall_singleton_eq_shapleyValue_of_sum_ne_one hm
      (by rw [Fin.sum_univ_three, h0, h1, h2]; norm_num) heq
  · rintro ⟨m, hm, h0, h1, h2, heq⟩
    exact not_forall_singleton_eq_shapleyValue_of_sum_ne_one hm
      (by rw [Fin.sum_univ_three, h0, h1, h2]; norm_num) heq

/-- The calibrated capacities `muAnthony`, `muBrittany`, and `muCharley` from Table 6 satisfy
`IsCapacity Finset.univ`, yet their Shapley values differ from the unnormalized singleton weights by
more than `1 / 10` (ruling out two-decimal rounding in `m {i} = shapleyValue m i`). -/
theorem shapleyValue_accommodation_ne_singleton :
    IsCapacity Finset.univ muAnthony ∧
      IsCapacity Finset.univ muBrittany ∧
      IsCapacity Finset.univ muCharley ∧
      1 / 10 < |shapleyValue muAnthony 1 - muAnthony {1}| ∧
      1 / 10 < |shapleyValue muBrittany 0 - muBrittany {0}| ∧
      1 / 10 < |shapleyValue muCharley 2 - muCharley {2}| := by
  refine ⟨isCapacity_muAnthony, isCapacity_muBrittany, isCapacity_muCharley, ?_, ?_, ?_⟩
  · have hA := abs_le.mp (shapleyValue_muAnthony_approx 1)
    have hsumA : ∑ j : Fin 3, muAnthony {j} = 6 / 5 := by
      rw [Fin.sum_univ_three, muAnthony_def]
      simp [fin3Measure_def]; norm_num
    have h1A : muAnthony {1} = 4 / 5 := by
      rw [muAnthony_def]; simp [fin3Measure_def]; norm_num
    rw [hsumA, h1A] at hA
    rw [h1A, lt_abs]
    right; linarith [hA.2]
  · have hB := abs_le.mp (shapleyValue_muBrittany_approx 0)
    have hsumB : ∑ j : Fin 3, muBrittany {j} = 27 / 20 := by
      rw [Fin.sum_univ_three, muBrittany_def]
      simp [fin3Measure_def]; norm_num
    have h0B : muBrittany {0} = 3 / 4 := by
      rw [muBrittany_def]; simp [fin3Measure_def]; norm_num
    rw [hsumB, h0B] at hB
    rw [h0B, lt_abs]
    right; linarith [hB.2]
  · have hC := abs_le.mp (shapleyValue_muCharley_approx 2)
    have hsumC : ∑ j : Fin 3, muCharley {j} = 7 / 5 := by
      rw [Fin.sum_univ_three, muCharley_def]
      simp [fin3Measure_def]; norm_num
    have h2C : muCharley {2} = 7 / 10 := by
      rw [muCharley_def]; simp [fin3Measure_def]; norm_num
    rw [hsumC, h2C] at hC
    rw [h2C, lt_abs]
    right; linarith [hC.2]

end ShapleyCalibrationErratum

/-! ### Remark 6.8 (`main.tex:1658-1668`) -/

section RemarkPsiR

private def muExPsiR (F : Finset (Fin 3)) : ℝ :=
  if (0 : Fin 3) ∈ F then
    if (1 : Fin 3) ∈ F then if (2 : Fin 3) ∈ F then 1 else 0.8
    else if (2 : Fin 3) ∈ F then 0.5 else 0.2
  else
    if (1 : Fin 3) ∈ F then if (2 : Fin 3) ∈ F then 0.5 else 0.2
    else if (2 : Fin 3) ∈ F then 0.3 else 0

private lemma muExPsiR_erase_le (a : Fin 3) (S : Finset (Fin 3)) :
    muExPsiR (S.erase a) ≤ muExPsiR S := by
  fin_cases a <;>
    by_cases h0 : (0 : Fin 3) ∈ S <;>
    by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;>
    simp [muExPsiR, h0, h1, h2] <;>
    norm_num

private lemma isCapacity_muExPsiR : IsCapacity Finset.univ muExPsiR := by
  have hnonneg : ∀ F : Finset (Fin 3), 0 ≤ muExPsiR F := fun F ↦ by
    rw [muExPsiR]; split_ifs <;> norm_num
  have hmono : Monotone muExPsiR := monotone_of_erase_le_real fun a S _ ↦ muExPsiR_erase_le a S
  have hempty : muExPsiR ∅ = 0 := by simp [muExPsiR]
  have huniv : muExPsiR Finset.univ = 1 := by simp [muExPsiR]
  exact ⟨⟨fun F _ ↦ hnonneg F, hempty, fun E _ F _ hEF ↦ hmono hEF,
    fun _ ↦ by rw [huniv]; exact zero_lt_one⟩, huniv⟩

/-- Witness on `Finset (Fin 3)` with `condSum`, `x = ![1, 10, 100]`, and a normalized capacity `μ`
sorted by `E_` where `(1 : Fin 8) ≤ 3` yet `μ (E_ (psiR E_ μ 1)).1ᶜ < μ (E_ (psiR E_ μ 3)).1ᶜ`,
showing `i ↦ μ (E_ (psiR E_ μ i)).1ᶜ` need not be antitone. -/
theorem mu_psiR_not_antitone_counterexample :
    ∃ (μ : Finset (Fin 3) → ℝ) (x : Fin 3 → ℝ)
      (E_ : Fin 8 ≃ {E : Finset (Fin 3) // E ∈ (Finset.univ : Finset (Finset (Fin 3)))}),
      IsCapacity (Finset.univ : Finset (Finset (Fin 3))) μ ∧
      IsFCA (Finset.univ : Finset (Finset (Fin 3))) condSum ∧
      (∀ i, 0 ≤ x i) ∧ IsNondecSetEnum Finset.univ condSum x E_ ∧
      μ (E_ (psiR E_ μ 1)).1ᶜ < μ (E_ (psiR E_ μ 3)).1ᶜ := by
  let x : Fin 3 → ℝ := ![1, 10, 100]
  let sets : Fin 8 → Finset (Fin 3) :=
    ![∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {0, 1, 2}]
  let E_ := equivUnivFinset (by decide : Fintype.card (Finset (Fin 3)) = 8) sets (by decide)
  have hE_ : IsNondecSetEnum Finset.univ condSum x E_ := by
    refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
    (fin_cases k <;> simp [E_, equivUnivFinset_val, sets, condSum_def, x]); norm_num
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  refine ⟨muExPsiR, x, E_, isCapacity_muExPsiR, isFCA_condSum Finset.univ, hx, hE_, ?_⟩
  let g : Fin 8 → ℝ := fun k ↦ muExPsiR (E_ k).1ᶜ
  have hg : ∀ k : Fin 8, g k = ![1, 0.5, 0.5, 0.3, 0.8, 0.2, 0.2, 0] k := fun k ↦ by
    fin_cases k <;> simp [g, E_, equivUnivFinset_val, sets, muExPsiR]
  have hpm : ∀ i : Fin 8, prefixMinReal g i = ![1, 0.5, 0.5, 0.3, 0.3, 0.2, 0.2, 0] i := by
    intro i
    have h0 : prefixMinReal g 0 = 1 := by
      refine le_antisymm ((prefixMinReal_le g le_rfl).trans_eq (by rw [hg 0]; simp))
        ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
      have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hk))
      rw [hk0, hg 0]; norm_num
    have h1 : prefixMinReal g 1 = 0.5 := by
      refine le_antisymm ((prefixMinReal_le g le_rfl).trans_eq (by rw [hg 1]; simp))
        ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
      (fin_cases k <;> simp_all); norm_num
    have h2 : prefixMinReal g 2 = 0.5 := by
      refine le_antisymm ((prefixMinReal_le g le_rfl).trans_eq (by rw [hg 2]; simp))
        ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
      (fin_cases k <;> simp_all); norm_num
    have h3 : prefixMinReal g 3 = 0.3 := by
      refine le_antisymm ((prefixMinReal_le g le_rfl).trans_eq (by rw [hg 3]; simp))
        ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
      fin_cases k <;> simp_all <;> norm_num
    have h4 : prefixMinReal g 4 = 0.3 := by
      refine le_antisymm
        ((prefixMinReal_le g (by decide : (3 : Fin 8) ≤ 4)).trans_eq (by rw [hg 3]; simp))
        ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
      fin_cases k <;> simp_all <;> norm_num
    have h5 : prefixMinReal g 5 = 0.2 := by
      refine le_antisymm ((prefixMinReal_le g le_rfl).trans_eq (by rw [hg 5]; simp))
        ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
      fin_cases k <;> simp_all <;> norm_num
    have h6 : prefixMinReal g 6 = 0.2 := by
      refine le_antisymm ((prefixMinReal_le g le_rfl).trans_eq (by rw [hg 6]; simp))
        ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
      fin_cases k <;> simp_all <;> norm_num
    have h7 : prefixMinReal g 7 = 0 := by
      refine le_antisymm ((prefixMinReal_le g le_rfl).trans_eq (by rw [hg 7]; simp))
        ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
      fin_cases k <;> simp_all <;> norm_num
    fin_cases i <;> simpa using ‹_›
  have hpsi1 : psiR E_ muExPsiR 1 = 2 := by
    refine le_antisymm ?_ (le_psiR_of_eq (by rw [hpm 2, hpm 1]; norm_num))
    rw [psiR_def]
    refine Finset.max'_le _ _ _ fun l hl ↦ ?_
    have hl_eq : prefixMinReal g l = prefixMinReal g 1 := (Finset.mem_filter.mp hl).2
    rw [hpm l, hpm 1] at hl_eq
    fin_cases l <;> simp at hl_eq <;> norm_num at hl_eq <;> decide
  have hpsi3 : psiR E_ muExPsiR 3 = 4 := by
    refine le_antisymm ?_ (le_psiR_of_eq (by rw [hpm 4, hpm 3]; norm_num))
    rw [psiR_def]
    refine Finset.max'_le _ _ _ fun l hl ↦ ?_
    have hl_eq : prefixMinReal g l = prefixMinReal g 3 := (Finset.mem_filter.mp hl).2
    rw [hpm l, hpm 3] at hl_eq
    fin_cases l <;> simp at hl_eq <;> norm_num at hl_eq <;> decide
  rw [hpsi1, hpsi3]
  change g 2 < g 4
  rw [hg 2, hg 4]
  norm_num

end RemarkPsiR

/-! ### Lemma 6.10(ii1) (`\label{lema_ku_psi}`, `main.tex:1694`) -/

section PsiStrictLeftErratum

/-- Because `prefixMinReal` is antitone, the strict-increase condition
`prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) ⟨i.1 - 1, _⟩ < prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i`
never holds for `0 < i.1`. -/
theorem psi_strict_left_pred_lt_hyp_impossible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℰ : Finset (Finset ι)} {κ : ℕ} (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (μ : Finset ι → ℝ) {i : Fin κ} (hi : 0 < i.1) :
    ¬ (prefixMinReal (fun k ↦ μ (E_ k).1ᶜ)
          ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ <
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i) :=
  not_lt_of_ge (antitone_prefixMinReal (fun k ↦ μ (E_ k).1ᶜ)
    (Fin.le_iff_val_le_val.mpr (Nat.sub_le i.1 1)))

end PsiStrictLeftErratum

/-! ### Proposition 6.11 (`\label{skratenie_cez_psi}`, `main.tex:1712-1725`) -/

section PsiRZeroConventionErratum

/-- Witness on `Finset (Fin 2)` with `condSum`, `x = ![1, 2]`, and `greatestMeasure` showing that
starting the `i = 0` lower index of the `psiR` step-function sum at `1` instead of `0` yields `0`
at `α = 0`, whereas `gsf Finset.univ condSum μ x 0 = 1`. -/
theorem psiR_zero_convention_counterexample :
    ∃ (μ : Finset (Fin 2) → ℝ) (x : Fin 2 → ℝ)
      (E_ : Fin 4 ≃ {E : Finset (Fin 2) // E ∈ (Finset.univ : Finset (Finset (Fin 2)))}),
      IsCapacity (Finset.univ : Finset (Finset (Fin 2))) μ ∧
      IsFCA (Finset.univ : Finset (Finset (Fin 2))) condSum ∧
      (∀ i, 0 ≤ x i) ∧ IsNondecSetEnum Finset.univ condSum x E_ ∧
      gsf Finset.univ condSum μ x 0 ≠
        ∑ i : Fin 3,
          μ (E_ (psiL E_ μ ⟨i.1, by omega⟩)).1ᶜ *
            (halfOpen
              (seqWithTop (fun k ↦ condSum (E_ k).1 x)
                (if hi : 0 < i.1 then (psiR E_ μ ⟨i.1 - 1, by omega⟩).1 + 1 else 1))
              (seqWithTop (fun k ↦ condSum (E_ k).1 x)
                ((psiR E_ μ ⟨i.1, by omega⟩).1 + 1))).indicator (fun _ ↦ (1 : ℝ)) 0 := by
  let x : Fin 2 → ℝ := ![1, 2]
  let E_ := enumFin2Std
  have hE_ : IsNondecSetEnum Finset.univ condSum x E_ :=
    isNondecSetEnum_condSum_enumFin2Std (by norm_num [x]) (by norm_num [x])
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hcap : IsCapacity Finset.univ (greatestMeasure (ι := Fin 2)) :=
    ⟨isMonotoneMeasure_greatestMeasure, greatestMeasure_of_nonempty Finset.univ_nonempty⟩
  refine ⟨greatestMeasure, x, E_, hcap, isFCA_condSum Finset.univ, hx, hE_, ?_⟩
  have hℰ : IsCollection (Finset.univ : Finset (Finset (Fin 2))) :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hgsf0 : gsf Finset.univ condSum greatestMeasure x 0 = 1 := by
    have h0lt : (0 : ℝ) < condSum Finset.univ x := by
      simp [condSum_def, Fin.sum_univ_two, x]; norm_num
    have hmem_iv : (0 : ℝ) ∈ halfOpen 0 (condSum Finset.univ x : WithTop ℝ) :=
      ⟨WithTop.coe_le_coe.mpr le_rfl, WithTop.coe_lt_coe.mpr h0lt⟩
    rw [gsf_greatestMeasure hℰ (isFCA_condSum Finset.univ) hx le_rfl,
      Set.indicator_of_mem hmem_iv]
  rw [hgsf0]
  have hsum0 : ∑ i : Fin 3,
      greatestMeasure (E_ (psiL E_ greatestMeasure ⟨i.1, by omega⟩)).1ᶜ *
        (halfOpen
          (seqWithTop (fun k ↦ condSum (E_ k).1 x)
            (if hi : 0 < i.1 then (psiR E_ greatestMeasure ⟨i.1 - 1, by omega⟩).1 + 1 else 1))
          (seqWithTop (fun k ↦ condSum (E_ k).1 x)
            ((psiR E_ greatestMeasure ⟨i.1, by omega⟩).1 + 1))).indicator
          (fun _ ↦ (1 : ℝ)) 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : (0 : ℝ) ∉ halfOpen
        (seqWithTop (fun k ↦ condSum (E_ k).1 x)
          (if hi : 0 < i.1 then (psiR E_ greatestMeasure ⟨i.1 - 1, by omega⟩).1 + 1 else 1))
        (seqWithTop (fun k ↦ condSum (E_ k).1 x)
          ((psiR E_ greatestMeasure ⟨i.1, by omega⟩).1 + 1)) := by
      intro hm
      have hlo := hm.1
      have hidx_pos : 1 ≤ if hi : 0 < i.1 then
          (psiR E_ greatestMeasure ⟨i.1 - 1, by omega⟩).1 + 1 else 1 := by
        split_ifs <;> omega
      have hA1 : (1 : WithTop ℝ) ≤ seqWithTop (fun k ↦ condSum (E_ k).1 x) 1 := by
        have h1lt : (1 : ℕ) < 4 := by decide
        have hfin : seqWithTop (fun k ↦ condSum (E_ k).1 x) 1 =
            (condSum (E_ ⟨1, h1lt⟩).1 x : WithTop ℝ) :=
          seqWithTop_fin (fun k ↦ condSum (E_ k).1 x) ⟨1, h1lt⟩
        rw [hfin]
        norm_num [E_, enumFin2Std_val, condSum_def, x]
      have hle := WithTop.coe_le_coe.mp (hA1.trans ((monotone_seqWithTop hE_ hidx_pos).trans hlo))
      norm_num at hle
    rw [Set.indicator_of_notMem hnot, mul_zero]
  rw [hsum0]
  norm_num

end PsiRZeroConventionErratum

/-! ### Remark 6.14 and Corollary 6.15 (`main.tex:1789-1809`) -/

section IndistinguishabilityErrata

/-- Witness on `Finset (Fin 2)` with `condSum`, `weakestMeasure`, and `x = ![1, 2]` where
`(Finset.univ, condSum, weakestMeasure, x)` is integral-equivalent to itself and the `i = 0`
`psiL`/`psiR` interval is nonempty, yet no positive index `i' : Fin 4` (`0 < i'.1`) matches
`weakestMeasure (E_ (psiL E_ weakestMeasure 0)).1ᶜ`. -/
theorem isIntegralEquiv_psi_pos_idx_counterexample :
    ∃ (x : Fin 2 → ℝ)
      (E_ : Fin 4 ≃ {E : Finset (Fin 2) // E ∈ (Finset.univ : Finset (Finset (Fin 2)))}),
      IsCapacity (Finset.univ : Finset (Finset (Fin 2))) (weakestMeasure (ι := Fin 2)) ∧
      IsFCA (Finset.univ : Finset (Finset (Fin 2))) condSum ∧ (∀ i, 0 ≤ x i) ∧
      IsNondecSetEnum Finset.univ condSum x E_ ∧
      IsIntegralEquiv Finset.univ condSum weakestMeasure x
        Finset.univ condSum weakestMeasure x ∧
      seqWithTop (fun k ↦ condSum (E_ k).1 x) (psiL E_ weakestMeasure 0).1 <
        seqWithTop (fun k ↦ condSum (E_ k).1 x) ((psiR E_ weakestMeasure 0).1 + 1) ∧
      ∀ i' : Fin 4, 0 < i'.1 →
        weakestMeasure (E_ (psiL E_ weakestMeasure 0)).1ᶜ ≠
          weakestMeasure (E_ (psiL E_ weakestMeasure i')).1ᶜ := by
  let x : Fin 2 → ℝ := ![1, 2]
  let E_ := enumFin2Std
  have hE_ : IsNondecSetEnum Finset.univ condSum x E_ :=
    isNondecSetEnum_condSum_enumFin2Std (by norm_num [x]) (by norm_num [x])
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hcap : IsCapacity Finset.univ (weakestMeasure (ι := Fin 2)) :=
    ⟨isMonotoneMeasure_weakestMeasure, weakestMeasure_univ⟩
  let g : Fin 4 → ℝ := fun k ↦ weakestMeasure (E_ k).1ᶜ
  have hg : ∀ k : Fin 4, g k = ![1, 0, 0, 0] k := fun k ↦ by
    fin_cases k <;> simp [g, E_, enumFin2Std_val, weakestMeasure_def]
  have hpm1 : prefixMinReal g 1 = 0 := by
    refine le_antisymm ((prefixMinReal_le g le_rfl).trans_eq (by rw [hg 1]; simp))
      ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
    fin_cases k <;> simp_all
  have hpm0 : prefixMinReal g 0 = 1 := by
    refine le_antisymm ((prefixMinReal_le g le_rfl).trans_eq (by rw [hg 0]; simp))
      ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
    have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hk))
    rw [hk0, hg 0]; norm_num
  have hpsiR0 : psiR E_ weakestMeasure 0 = 0 := by
    refine le_antisymm ?_ (le_psiR _ _ 0)
    rw [psiR_def]
    refine Finset.max'_le _ _ _ fun l hl ↦ ?_
    have hl_eq : prefixMinReal g l = prefixMinReal g 0 := (Finset.mem_filter.mp hl).2
    have hl0 : l = 0 := by
      by_contra hne
      have h1le : (1 : Fin 4) ≤ l := Fin.le_iff_val_le_val.mpr (Nat.pos_of_ne_zero (by
        intro h0; exact hne (Fin.ext h0)))
      have hle0 : prefixMinReal g l ≤ 0 := (antitone_prefixMinReal g h1le).trans_eq hpm1
      linarith [hl_eq, hpm0]
    simp [hl0]
  refine ⟨x, E_, hcap, isFCA_condSum Finset.univ, hx, hE_,
    IsIntegralEquiv.refl _ _ _ _, ?_, ?_⟩
  · rw [psiL_zero, hpsiR0]
    simp only [Fin.val_zero, zero_add]
    obtain ⟨ha0, ha1, -, -⟩ := seqWithTop_condSum_enumFin2Std (x := x)
      (v0 := 0) (v1 := 1) (v2 := 2) (v3 := 3)
      (by simp [condSum_def]) (by simp [condSum_def, x])
      (by simp [condSum_def, x]) (by simp [condSum_def, x]; norm_num)
    rw [ha0, ha1, WithTop.coe_lt_coe]
    norm_num
  · intro i' hi'
    have h1le : (1 : Fin 4) ≤ i' := Fin.le_iff_val_le_val.mpr hi'
    have hpm_i' : prefixMinReal g i' = 0 := le_antisymm
      ((antitone_prefixMinReal g h1le).trans_eq hpm1)
      ((le_prefixMinReal_iff g).mpr fun k _ ↦
        isMonotoneMeasure_weakestMeasure.nonneg (Finset.mem_univ _))
    rw [mu_E_psiL_eq_prefixMinReal E_ weakestMeasure 0,
      mu_E_psiL_eq_prefixMinReal E_ weakestMeasure i', hpm0, hpm_i']
    norm_num

/-- Witness on `Finset (Fin 2)` with `condSum` and a symmetric capacity `μ` where `x = ![1, 2]` and
`x' = ![2, 1]` are integral-equivalent, yet
`condSum (E_ (psiL E_ μ 1)).1 x ≠ condSum (E_ (psiL E_ μ 1)).1 x'` for a nondecreasing enumeration
`E_` of `x`. -/
theorem isIntegralEquiv_psiL_unprimed_counterexample :
    ∃ (μ : Finset (Fin 2) → ℝ) (x x' : Fin 2 → ℝ)
      (E_ : Fin 4 ≃ {E : Finset (Fin 2) // E ∈ (Finset.univ : Finset (Finset (Fin 2)))}),
      IsCapacity (Finset.univ : Finset (Finset (Fin 2))) μ ∧
      IsFCA (Finset.univ : Finset (Finset (Fin 2))) condSum ∧
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ x' i) ∧
      IsNondecSetEnum Finset.univ condSum x E_ ∧
      IsIntegralEquiv Finset.univ condSum μ x Finset.univ condSum μ x' ∧
      condSum (E_ (psiL E_ μ 1)).1 x ≠ condSum (E_ (psiL E_ μ 1)).1 x' := by
  let μ := capFin2 (0.5 : ℝ) 0.5
  let x : Fin 2 → ℝ := ![1, 2]
  let x' : Fin 2 → ℝ := ![2, 1]
  let E_ := enumFin2Std
  have hE_ : IsNondecSetEnum Finset.univ condSum x E_ :=
    isNondecSetEnum_condSum_enumFin2Std (by norm_num [x]) (by norm_num [x])
  let sets' : Fin 4 → Finset (Fin 2) := ![∅, {1}, {0}, {0, 1}]
  let E'_ := equivUnivFinset (by decide : Fintype.card (Finset (Fin 2)) = 4) sets' (by decide)
  have hE'_ : IsNondecSetEnum Finset.univ condSum x' E'_ := by
    refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
    fin_cases k <;> simp [E'_, equivUnivFinset_val, sets', condSum_def, x']
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx' : ∀ i, 0 ≤ x' i := fun i ↦ by fin_cases i <;> norm_num [x']
  have hcap : IsCapacity Finset.univ μ :=
    isCapacity_capFin2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hℰ : IsCollection (Finset.univ : Finset (Finset (Fin 2))) :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  let g : Fin 4 → ℝ := fun k ↦ μ (E_ k).1ᶜ
  let g' : Fin 4 → ℝ := fun k ↦ μ (E'_ k).1ᶜ
  have hpm := prefixMinReal_fin4 g (v0 := 1) (v1 := 0.5) (v2 := 0.5) (v3 := 0)
    (by simp [g, E_, enumFin2Std_val, μ, capFin2])
    (by simp [g, E_, enumFin2Std_val, μ, capFin2])
    (by simp [g, E_, enumFin2Std_val, μ, capFin2])
    (by simp [g, E_, enumFin2Std_val, μ, capFin2])
  have hpm' := prefixMinReal_fin4 g' (v0 := 1) (v1 := 0.5) (v2 := 0.5) (v3 := 0)
    (by simp [g', E'_, equivUnivFinset_val, sets', μ, capFin2])
    (by simp [g', E'_, equivUnivFinset_val, sets', μ, capFin2])
    (by simp [g', E'_, equivUnivFinset_val, sets', μ, capFin2])
    (by simp [g', E'_, equivUnivFinset_val, sets', μ, capFin2])
  have heq : IsIntegralEquiv Finset.univ condSum μ x Finset.univ condSum μ x' := by
    intro α hα
    rw [gsf_eq_sum_prefixMin hℰ (isFCA_condSum _) μ hx hE_ hα,
      gsf_eq_sum_prefixMin hℰ (isFCA_condSum _) μ hx' hE'_ hα]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    obtain ⟨ha0, ha1, ha2, ha3⟩ := seqWithTop_condSum_enumFin2Std (x := x)
      (v0 := 0) (v1 := 1) (v2 := 2) (v3 := 3)
      (by simp [condSum_def]) (by simp [condSum_def, x])
      (by simp [condSum_def, x]) (by simp [condSum_def, x]; norm_num)
    obtain ⟨ha0', ha1', ha2', ha3'⟩ := seqWithTop_condSum_fin4 (x := x') sets' (by decide)
      (v0 := 0) (v1 := 1) (v2 := 2) (v3 := 3)
      (by simp [sets', condSum_def]) (by simp [sets', condSum_def, x'])
      (by simp [sets', condSum_def, x']) (by simp [sets', condSum_def, x']; norm_num)
    change prefixMinReal g 0 * _ + prefixMinReal g 1 * _ +
        prefixMinReal g 2 * _ + prefixMinReal g 3 * _ =
      prefixMinReal g' 0 * _ + prefixMinReal g' 1 * _ +
        prefixMinReal g' 2 * _ + prefixMinReal g' 3 * _
    rw [hpm.1, hpm.2.1, hpm.2.2.1, hpm.2.2.2, hpm'.1, hpm'.2.1, hpm'.2.2.1, hpm'.2.2.2]
    simp only [E_, E'_, Fin.val_zero, zero_add, Fin.val_one, Nat.reduceAdd, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl, seqWithTop_of_le _ (le_refl 4),
      ha0, ha1, ha2, ha3, ha0', ha1', ha2', ha3']
  refine ⟨μ, x, x', E_, hcap, isFCA_condSum _, hx, hx', hE_, heq, ?_⟩
  have hpsi1 : psiL E_ μ 1 = 1 := by
    refine le_antisymm (psiL_le _ _ 1) ?_
    rw [psiL_def]
    refine Finset.le_min' _ _ _ fun l hl ↦ ?_
    have hleq : prefixMinReal g l = prefixMinReal g 1 := (Finset.mem_filter.mp hl).2
    have hl4 : ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide
    rcases hl4 l with rfl | rfl | rfl | rfl
    · rw [hpm.1, hpm.2.1] at hleq
      norm_num at hleq
    · exact le_rfl
    · decide
    · decide
  rw [hpsi1]
  simp [E_, enumFin2Std_val, condSum_def, x, x']

/-- Witness on `Finset (Fin 2)` with a capacity `μ` where `(condSum, ![1, 4])` sorted by `E_` and
`(condMax, ![1, 5])` sorted by `E'_` are integral-equivalent, yet
`condSum (E_ (psiL E_ μ 2)).1 x ≠ condMax (E'_ (psiL E'_ μ 2)).1 x'`. -/
theorem isIntegralEquiv_psiL_primed_counterexample :
    ∃ (μ : Finset (Fin 2) → ℝ) (x x' : Fin 2 → ℝ)
      (E_ E'_ : Fin 4 ≃ {E : Finset (Fin 2) // E ∈ (Finset.univ : Finset (Finset (Fin 2)))}),
      IsCapacity (Finset.univ : Finset (Finset (Fin 2))) μ ∧
      IsFCA (Finset.univ : Finset (Finset (Fin 2))) condSum ∧
      IsFCA (Finset.univ : Finset (Finset (Fin 2))) condMax ∧
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ x' i) ∧
      IsNondecSetEnum Finset.univ condSum x E_ ∧
      IsNondecSetEnum Finset.univ condMax x' E'_ ∧
      IsIntegralEquiv Finset.univ condSum μ x Finset.univ condMax μ x' ∧
      condSum (E_ (psiL E_ μ 2)).1 x ≠ condMax (E'_ (psiL E'_ μ 2)).1 x' := by
  let μ := capFin2 (0.6 : ℝ) 0.4
  let x : Fin 2 → ℝ := ![1, 4]
  let x' : Fin 2 → ℝ := ![1, 5]
  let E_ := enumFin2Std
  have hE_ : IsNondecSetEnum Finset.univ condSum x E_ :=
    isNondecSetEnum_condSum_enumFin2Std (by norm_num [x]) (by norm_num [x])
  let sets' : Fin 4 → Finset (Fin 2) := ![∅, {0}, {0, 1}, {1}]
  let E'_ := equivUnivFinset (by decide : Fintype.card (Finset (Fin 2)) = 4) sets' (by decide)
  have hE'_ : IsNondecSetEnum Finset.univ condMax x' E'_ := by
    refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
    fin_cases k <;> simp [E'_, equivUnivFinset_val, sets', condMax_def, x']
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx' : ∀ i, 0 ≤ x' i := fun i ↦ by fin_cases i <;> norm_num [x']
  have hcap : IsCapacity Finset.univ μ :=
    isCapacity_capFin2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hℰ : IsCollection (Finset.univ : Finset (Finset (Fin 2))) :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  let g₁ : Fin 4 → ℝ := fun k ↦ μ (E_ k).1ᶜ
  let g₂ : Fin 4 → ℝ := fun k ↦ μ (E'_ k).1ᶜ
  have hpm1 := prefixMinReal_fin4 g₁ (v0 := 1) (v1 := 0.4) (v2 := 0.6) (v3 := 0)
    (by simp [g₁, E_, enumFin2Std_val, μ, capFin2])
    (by simp [g₁, E_, enumFin2Std_val, μ, capFin2])
    (by simp [g₁, E_, enumFin2Std_val, μ, capFin2])
    (by simp [g₁, E_, enumFin2Std_val, μ, capFin2])
  have hpm2 := prefixMinReal_fin4 g₂ (v0 := 1) (v1 := 0.4) (v2 := 0) (v3 := 0.6)
    (by simp [g₂, E'_, equivUnivFinset_val, sets', μ, capFin2])
    (by simp [g₂, E'_, equivUnivFinset_val, sets', μ, capFin2])
    (by simp [g₂, E'_, equivUnivFinset_val, sets', μ, capFin2])
    (by simp [g₂, E'_, equivUnivFinset_val, sets', μ, capFin2])
  have hgsf1 : ∀ α : ℝ, 0 ≤ α →
      gsf Finset.univ condSum μ x α =
        (halfOpen (0 : WithTop ℝ) (1 : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α +
          0.4 * (halfOpen (1 : WithTop ℝ) (5 : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α := by
    intro α hα
    rw [gsf_eq_sum_prefixMin hℰ (isFCA_condSum _) μ hx hE_ hα, Fin.sum_univ_four]
    obtain ⟨ha0, ha1, ha2, ha3⟩ := seqWithTop_condSum_enumFin2Std (x := x)
      (v0 := 0) (v1 := 1) (v2 := 4) (v3 := 5)
      (by simp [condSum_def]) (by simp [condSum_def, x])
      (by simp [condSum_def, x]) (by simp [condSum_def, x]; norm_num)
    simp only [WithTop.coe_zero, WithTop.coe_one,
      show ((4 : ℝ) : WithTop ℝ) = 4 by norm_cast,
      show ((5 : ℝ) : WithTop ℝ) = 5 by norm_cast] at ha0 ha1 ha2 ha3
    have h_union := halfOpen_union_halfOpen (a := (1 : WithTop ℝ)) (b := (4 : WithTop ℝ))
      (c := (5 : WithTop ℝ)) (WithTop.coe_le_coe.mpr (by norm_num))
      (WithTop.coe_le_coe.mpr (by norm_num))
    have h_disj : Disjoint (halfOpen (1 : WithTop ℝ) (4 : WithTop ℝ))
        (halfOpen (4 : WithTop ℝ) (5 : WithTop ℝ)) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      exact (lt_of_lt_of_le ht1.2 ht2.1).false
    have hind : (halfOpen (1 : WithTop ℝ) (4 : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α +
        (halfOpen (4 : WithTop ℝ) (5 : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α =
        (halfOpen (1 : WithTop ℝ) (5 : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α := by
      rw [← h_union, Set.indicator_union_of_disjoint h_disj]
    change prefixMinReal g₁ 0 * _ + prefixMinReal g₁ 1 * _ +
        prefixMinReal g₁ 2 * _ + prefixMinReal g₁ 3 * _ = _
    rw [hpm1.1, hpm1.2.1, hpm1.2.2.1, hpm1.2.2.2]
    norm_num
    simp only [E_, ha0, ha1, ha2, ha3]
    rw [add_assoc, ← mul_add, hind]
  have hgsf2 : ∀ α : ℝ, 0 ≤ α →
      gsf Finset.univ condMax μ x' α =
        (halfOpen (0 : WithTop ℝ) (1 : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α +
          0.4 * (halfOpen (1 : WithTop ℝ) (5 : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α := by
    intro α hα
    rw [gsf_eq_sum_prefixMin hℰ (isFCA_condMax _) μ hx' hE'_ hα, Fin.sum_univ_four]
    have ha0 : seqWithTop (fun k ↦ condMax (E'_ k).1 x') 0 = 0 := by
      simpa [E'_, equivUnivFinset_val, sets', condMax_def] using
        seqWithTop_fin (fun k ↦ condMax (E'_ k).1 x') 0
    have ha1 : seqWithTop (fun k ↦ condMax (E'_ k).1 x') 1 = (1 : WithTop ℝ) := by
      simpa [E'_, equivUnivFinset_val, sets', condMax_def, x'] using
        seqWithTop_fin (fun k ↦ condMax (E'_ k).1 x') 1
    have ha2 : seqWithTop (fun k ↦ condMax (E'_ k).1 x') 2 = (5 : WithTop ℝ) := by
      have hfin : seqWithTop (fun k ↦ condMax (E'_ k).1 x') 2 =
          (condMax (E'_ (2 : Fin 4)).1 x' : WithTop ℝ) :=
        seqWithTop_fin (fun k ↦ condMax (E'_ k).1 x') 2
      have hval : condMax (E'_ (2 : Fin 4)).1 x' = 5 := by
        simp [E'_, equivUnivFinset_val, sets', condMax_def, x', Finset.sup'_insert,
          Finset.sup'_singleton]
      simpa [hval] using hfin
    change prefixMinReal g₂ 0 * _ + prefixMinReal g₂ 1 * _ +
        prefixMinReal g₂ 2 * _ + prefixMinReal g₂ 3 * _ = _
    rw [hpm2.1, hpm2.2.1, hpm2.2.2.1, hpm2.2.2.2]
    norm_num
    simp only [ha0, ha1, ha2]
  have heq : IsIntegralEquiv Finset.univ condSum μ x Finset.univ condMax μ x' := fun α hα ↦
    (hgsf1 α hα).trans (hgsf2 α hα).symm
  refine ⟨μ, x, x', E_, E'_, hcap, isFCA_condSum _, isFCA_condMax _, hx, hx', hE_, hE'_, heq, ?_⟩
  have hpsi : psiL E_ μ 2 = 1 := by
    refine le_antisymm ?_ ?_
    · refine psiL_le_of_eq ?_
      change prefixMinReal g₁ 1 = prefixMinReal g₁ 2
      rw [hpm1.2.1, hpm1.2.2.1]
      norm_num
    · rw [psiL_def]
      refine Finset.le_min' _ _ _ fun l hl ↦ ?_
      have hleq : prefixMinReal g₁ l = prefixMinReal g₁ 2 := (Finset.mem_filter.mp hl).2
      have hl4 : ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide
      rcases hl4 l with rfl | rfl | rfl | rfl
      · rw [hpm1.1, hpm1.2.2.1] at hleq; norm_num at hleq
      · exact le_rfl
      · decide
      · decide
  have hpsi' : psiL E'_ μ 2 = 2 := by
    refine le_antisymm (psiL_le _ _ 2) ?_
    rw [psiL_def]
    refine Finset.le_min' _ _ _ fun l hl ↦ ?_
    have hleq : prefixMinReal g₂ l = prefixMinReal g₂ 2 := (Finset.mem_filter.mp hl).2
    have hl4 : ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide
    rcases hl4 l with rfl | rfl | rfl | rfl
    · rw [hpm2.1, hpm2.2.2.1] at hleq; norm_num at hleq
    · rw [hpm2.2.1, hpm2.2.2.1] at hleq; norm_num at hleq
    · exact le_rfl
    · decide
  rw [hpsi, hpsi']
  have h5 : condMax (E'_ 2).1 x' = 5 := by
    simp [E'_, equivUnivFinset_val, sets', condMax_def, Finset.sup'_insert,
      Finset.sup'_singleton, x']
  have h1 : condSum (E_ 1).1 x = 1 := by
    simp [E_, enumFin2Std_val, condSum_def, x]
  rw [h1, h5]
  norm_num

end IndistinguishabilityErrata

/-! ### Example 6.18 (`main.tex:1884`) and Algorithm 3 (`\label{alg_EF}`, `main.tex:2225`) -/

section DisplayAndAlgorithmErrata

/-- On `Fin 3`, the conditional maximum `condMax Finset.univ ![1, 3, 5]` does not equal `9` (its
value is `5`, whereas `condSum Finset.univ ![1, 3, 5] = 9`). -/
theorem intEquivEx2_condMax_display_mismatch :
    condMax (Finset.univ : Finset (Fin 3)) (![1, 3, 5] : Fin 3 → ℝ) ≠ 9 := by
  rw [condMax_of_nonempty Finset.univ_nonempty]
  have hle : (Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty (![1, 3, 5] : Fin 3 → ℝ) ≤
      5 :=
    Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num
  linarith

/-- The collection `ℰ = {∅, {0}, {0, 1}}` on `Fin 2` satisfies `IsCollection ℰ` and contains `{0}`,
yet no `F ∈ ℰ` satisfies `{0} = Fᶜ`, showing `ℰ` need not contain all complements of its members.
-/
theorem algMeasEnum_uncomplemented_pool_counterexample :
    let ℰ : Finset (Finset (Fin 2)) := {∅, {0}, {0, 1}}
    IsCollection ℰ ∧ ({0} : Finset (Fin 2)) ∈ ℰ ∧ ∀ F ∈ ℰ, ({0} : Finset (Fin 2)) ≠ Fᶜ := by
  intro ℰ
  refine ⟨⟨by decide, by decide⟩, by decide, ?_⟩
  decide

end DisplayAndAlgorithmErrata

end Papers.arxiv_2306_12889
