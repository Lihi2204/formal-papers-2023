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

public import Papers.arxiv_2306_12889.Indices
public import Papers.arxiv_2306_12889.SpecialMeasures

/-!
# Generalized Choquet Integral, Special Measures, and Shapley Value

This module formalizes the generalized `A`-Choquet integral `genChoquet` (`C_A(x, μ)`), proves
integrability of `gsf` on `[0, +∞)`, establishes the four computational formulas (and their
summation-by-parts counterparts) for `genChoquet`, specializes `genChoquet` to five canonical
families of monotone measures, recovers `stdChoquet` and Yager's OWA representation under
`condMax`, and proves efficiency of the Shapley value.

## Main declarations

- `gsf_powerset_condMax`: recovery of `μ {i | α < x i}` from `gsf Finset.univ condMax`.
- `genChoquet`, `genChoquet_def`, `gsf_integrableOn_Ici`: generalized Choquet integral and
  Lebesgue integrability of `gsf` on `Set.Ici 0`.
- `genChoquet_eq_sum_idxMap`, `genChoquet_eq_sum_idxMap_by_parts`,
  `genChoquet_eq_sum_invIdxMap`, `genChoquet_eq_sum_invIdxMap_by_parts`,
  `genChoquet_eq_sum_prefixMin`, `genChoquet_eq_sum_prefixMin_by_parts`,
  `genChoquet_eq_sum_meas_prefixMin`, `genChoquet_eq_sum_meas_prefixMin_by_parts`:
  computational and summation-by-parts formulas for `genChoquet`.
- `genChoquet_greatestMeasure`, `genChoquet_weakestMeasure`, `genChoquet_symmetricMeasure`,
  `genChoquet_possibilityMeasure`, `genChoquet_necessityMeasure`: specializations of `genChoquet`
  to extremal, symmetric, possibility, and necessity measures.
- `stdChoquet_eq_sum_by_parts`, `genChoquet_condMax_eq_stdChoquet`,
  `genChoquet_condMax_symmetricMeasure`, `genChoquet_condMax_symmetricMeasure_owa`,
  `genChoquet_condMax_possibilityMeasure`, `genChoquet_condMax_possibilityMeasure_eq_level`,
  `genChoquet_condMax_necessityMeasure`, `genChoquet_condMax_necessityMeasure_eq_level`:
  recovery of `stdChoquet` and ordered weighted averaging, possibility, and necessity formulas.
- `shapleyValue`, `shapleyValue_def`, `sum_shapleyValue_eq_univ`, `sum_shapleyValue_eq_one`:
  Shapley value formula and total-weight identity.

## Source correspondence

Formalizes Remark 2.2, Section 5, Definition 5.1, Theorem 5.2, Corollary 5.3, Remark 5.4,
`\eqref{Chformula}`, and `\eqref{shapley_formula}` of
`arXiv:2306.12889`.

## Formalization Notes

In `arXiv:2306.12889`, Corollary 5.3(i)–(ii) swaps `greatestMeasure`
and `weakestMeasure` in the two displayed conclusions relative to Corollary 3.9(i)–(ii);
`genChoquet_greatestMeasure` and `genChoquet_weakestMeasure` formalize the corrected identities.
In Theorem 5.2(i) and (iii), the summation-by-parts sums stop at index `κ - 2` (`Fin (κ - 1)`),
avoiding the boundary `κ - 1` term which vanishes without `(+∞) * 0` conventions.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2306_12889

/-! ### Remark 2.2: Classical Survival Function via `condMax` -/

section RemarkTwoTwo

/-- For a monotone measure `μ` on `Finset.univ`, `x ≥ 0`, and `α ≥ 0`,
`gsf Finset.univ condMax μ x α` equals `μ {i | α < x i}`. -/
theorem gsf_powerset_condMax {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure Finset.univ μ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : 0 ≤ α) :
    gsf Finset.univ condMax μ x α = μ (Finset.univ.filter fun i ↦ α < x i) := by
  have hCollection : IsCollection (Finset.univ : Finset (Finset ι)) :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  let S : Finset ι := Finset.univ.filter fun i ↦ x i ≤ α
  have hSc : Sᶜ = Finset.univ.filter fun i ↦ α < x i := by ext i; simp [S]
  have hAS : condMax S x ≤ α := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, condMax_empty]; exact hα
    · rw [condMax_of_nonempty hS, Finset.sup'_le_iff]
      exact fun i hi ↦ (Finset.mem_filter.mp hi).2
  rw [← hSc]
  refine le_antisymm (gsf_le_of_mem condMax μ (Finset.mem_univ S) hAS) ?_
  rw [le_gsf_iff hCollection (isFCA_condMax Finset.univ) μ hx hα]
  intro E _ hAE
  have hES : E ⊆ S := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
    have hEne : E.Nonempty := ⟨i, hi⟩
    rw [condMax_of_nonempty hEne, Finset.sup'_le_iff] at hAE
    exact hAE i hi⟩
  exact hμ.mono (Finset.mem_univ Sᶜ) (Finset.mem_univ Eᶜ) (Finset.compl_subset_compl.mpr hES)

end RemarkTwoTwo

/-! ### Step-Function Integrals on `[0, +∞)` and Definition 5.1 -/

section DefinitionAndIntegrals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generalized Choquet integral `C_A(x, μ) = ∫ α in Set.Ici 0, gsf ℰ A μ x α`. -/
noncomputable def genChoquet (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ)
    (μ : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∫ α in Set.Ici (0 : ℝ), gsf ℰ A μ x α

/-- Definitional unfolding of `genChoquet`. -/
theorem genChoquet_def (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ)
    (μ : Finset ι → ℝ) (x : ι → ℝ) :
    genChoquet ℰ A μ x = ∫ α in Set.Ici (0 : ℝ), gsf ℰ A μ x α := rfl

end DefinitionAndIntegrals

section StepIntegrals

private lemma integrableOn_halfOpen_coe_Ici (c a b : ℝ) :
    IntegrableOn
      (fun α ↦ c * (halfOpen (a : WithTop ℝ) (b : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α)
      (Set.Ici (0 : ℝ)) volume := by
  rw [halfOpen_coe_coe]
  have hfin : volume (Set.Ico a b ∩ Set.Ici (0 : ℝ)) ≠ ⊤ := by
    refine ((measure_mono Set.inter_subset_left).trans_lt ?_).ne
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  exact ((integrableOn_indicator_iff measurableSet_Ico.nullMeasurableSet).mpr
    (integrableOn_const hfin)).const_mul c

private lemma setIntegral_halfOpen_coe_Ici_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ α in Set.Ici (0 : ℝ),
        (halfOpen (a : WithTop ℝ) (b : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α =
      b - a := by
  rw [halfOpen_coe_coe, setIntegral_indicator measurableSet_Ico,
    show Set.Ici (0 : ℝ) ∩ Set.Ico a b = Set.Ico a b from
      Set.inter_eq_right.mpr fun _ hx ↦ ha.trans hx.1,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hab]

private lemma setIntegral_halfOpen_coe_Ici_of_ge {a b : ℝ} (hba : b ≤ a) :
    ∫ α in Set.Ici (0 : ℝ),
        (halfOpen (a : WithTop ℝ) (b : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α =
      0 := by
  rw [halfOpen_eq_empty_of_le (WithTop.coe_le_coe.mpr hba)]
  simp

private lemma integrableOn_of_eq_sum_halfOpen_Ici {γ : Type*} (s : Finset γ) (c l u : γ → ℝ)
    {f : ℝ → ℝ} (hf : ∀ α : ℝ, 0 ≤ α →
      f α = ∑ i ∈ s, c i * (halfOpen (l i : WithTop ℝ) (u i : WithTop ℝ)).indicator
        (fun _ ↦ (1 : ℝ)) α) :
    IntegrableOn f (Set.Ici (0 : ℝ)) volume := by
  have hsum : IntegrableOn
      (fun α ↦ ∑ i ∈ s, c i * (halfOpen (l i : WithTop ℝ) (u i : WithTop ℝ)).indicator
        (fun _ ↦ (1 : ℝ)) α)
      (Set.Ici (0 : ℝ)) volume :=
    integrable_finsetSum s fun i _ ↦ integrableOn_halfOpen_coe_Ici (c i) (l i) (u i)
  exact hsum.congr_fun (fun α hα ↦ (hf α hα).symm) measurableSet_Ici

private lemma setIntegral_Ici_of_eq_sum_halfOpen {γ : Type*} (s : Finset γ) (c l u : γ → ℝ)
    (hlu : ∀ i ∈ s, 0 ≤ l i ∧ l i ≤ u i) {f : ℝ → ℝ}
    (hf : ∀ α : ℝ, 0 ≤ α →
      f α = ∑ i ∈ s, c i * (halfOpen (l i : WithTop ℝ) (u i : WithTop ℝ)).indicator
        (fun _ ↦ (1 : ℝ)) α) :
    ∫ α in Set.Ici (0 : ℝ), f α = ∑ i ∈ s, c i * (u i - l i) := by
  rw [setIntegral_congr_fun measurableSet_Ici fun α hα ↦ hf α hα]
  have hint : ∀ i ∈ s, IntegrableOn
      (fun α ↦ c i * (halfOpen (l i : WithTop ℝ) (u i : WithTop ℝ)).indicator
        (fun _ ↦ (1 : ℝ)) α)
      (Set.Ici (0 : ℝ)) volume :=
    fun i _ ↦ integrableOn_halfOpen_coe_Ici (c i) (l i) (u i)
  rw [integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_const_mul, setIntegral_halfOpen_coe_Ici_of_le (hlu i hi).1 (hlu i hi).2]

private lemma setIntegral_Ici_of_eq_sum_halfOpen_withTop {γ : Type*} (s : Finset γ) (c : γ → ℝ)
    (l u : γ → WithTop ℝ) (hlu : ∀ i ∈ s, 0 ≤ l i ∧ l i ≤ u i)
    (htop : ∀ i ∈ s, u i = ⊤ → c i = 0) {f : ℝ → ℝ}
    (hf : ∀ α : ℝ, 0 ≤ α →
      f α = ∑ i ∈ s, c i * (halfOpen (l i) (u i)).indicator (fun _ ↦ (1 : ℝ)) α) :
    ∫ α in Set.Ici (0 : ℝ), f α =
      ∑ i ∈ s, c i * (WithTop.untopD 0 (u i) - WithTop.untopD 0 (l i)) := by
  let lr : γ → ℝ := fun i ↦ if u i = ⊤ then 0 else WithTop.untopD 0 (l i)
  let ur : γ → ℝ := fun i ↦ if u i = ⊤ then 0 else WithTop.untopD 0 (u i)
  let cr : γ → ℝ := fun i ↦ if u i = ⊤ then 0 else c i
  have hlu_r : ∀ i ∈ s, 0 ≤ lr i ∧ lr i ≤ ur i := fun i hi ↦ by
    by_cases hu : u i = ⊤
    · simp [lr, ur, hu]
    · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hu
      have hl_ne : l i ≠ ⊤ := fun hlt ↦
        not_le_of_gt (hb ▸ WithTop.coe_lt_top b) (hlt ▸ (hlu i hi).2)
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hl_ne
      have ha0 : 0 ≤ a := WithTop.coe_le_coe.mp (ha ▸ (hlu i hi).1)
      have hab : a ≤ b := WithTop.coe_le_coe.mp (ha ▸ hb ▸ (hlu i hi).2)
      simp [lr, ur, ← ha, ← hb, ha0, hab]
  have hf_r : ∀ α : ℝ, 0 ≤ α →
      f α = ∑ i ∈ s, cr i * (halfOpen (lr i : WithTop ℝ) (ur i : WithTop ℝ)).indicator
        (fun _ ↦ (1 : ℝ)) α := fun α hα ↦ by
    rw [hf α hα]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hu : u i = ⊤
    · simp [cr, hu, htop i hi hu]
    · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hu
      have hl_ne : l i ≠ ⊤ := fun hlt ↦
        not_le_of_gt (hb ▸ WithTop.coe_lt_top b) (hlt ▸ (hlu i hi).2)
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hl_ne
      simp [cr, lr, ur, ← ha, ← hb]
  rw [setIntegral_Ici_of_eq_sum_halfOpen s cr lr ur hlu_r hf_r]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hu : u i = ⊤
  · simp [cr, hu, htop i hi hu]
  · simp [cr, lr, ur, hu]

end StepIntegrals

section GSFIntegrable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma prefixMinReal_last_eq_zero {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ) {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) :
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ)
      ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ = 0 := by
  refine le_antisymm ?_ ((le_prefixMinReal_iff _).mpr fun k _ ↦
    hμ.nonneg (mem_complCollection_iff.mpr (by simp)))
  let iu := E_.symm ⟨Finset.univ, hℰ.univ_mem⟩
  have hiu : iu ≤ ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ :=
    Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt iu.2)
  have hle := prefixMinReal_le (fun k ↦ μ (E_ k).1ᶜ) hiu
  have heq : (E_ iu).1 = Finset.univ := by simp [iu]
  rw [heq, Finset.compl_univ, hμ.map_empty] at hle
  exact hle

/-- The generalized survival function `gsf ℰ A μ x` is integrable on `[0, +∞)`. -/
theorem gsf_integrableOn_Ici {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    IntegrableOn (gsf ℰ A μ x) (Set.Ici (0 : ℝ)) volume := by
  obtain ⟨E_, hE_⟩ := exists_nondecSetEnum ℰ A x
  have hκ_pos : 0 < ℰ.card := (E_.symm ⟨∅, hℰ.empty_mem⟩).pos
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ℰ.card = m + 1 := ⟨ℰ.card - 1, (Nat.sub_add_cancel hκ_pos).symm⟩
  let E_' : Fin (m + 1) ≃ {E : Finset ι // E ∈ ℰ} := (Fin.castOrderIso hm.symm).toEquiv.trans E_
  have hE_' : IsNondecSetEnum ℰ A x E_' := fun i j hij ↦ hE_ (by simpa [E_'] using hij)
  refine integrableOn_of_eq_sum_halfOpen_Ici Finset.univ
    (fun i : Fin m ↦ prefixMinReal (fun k ↦ μ (E_' k).1ᶜ) i.castSucc)
    (fun i : Fin m ↦ A (E_' i.castSucc).1 x) (fun i : Fin m ↦ A (E_' i.succ).1 x)
    fun α hα ↦ ?_
  rw [gsf_eq_sum_prefixMin hℰ hA μ hx hE_' hα, Fin.sum_univ_castSucc,
    show (Fin.last m : Fin (m + 1)) = ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩
      from rfl,
    prefixMinReal_last_eq_zero hℰ hμ E_', zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [seqWithTop_fin (fun k ↦ A (E_' k).1 x) i.castSucc,
    show seqWithTop (fun k ↦ A (E_' k).1 x) (i.castSucc.1 + 1) =
      (A (E_' i.succ).1 x : WithTop ℝ) from seqWithTop_fin (fun k ↦ A (E_' k).1 x) i.succ]

end GSFIntegrable

/-! ### Summation by Parts and Theorem 5.2 -/

section TheoremFiveTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_by_parts_fin (n : ℕ) (a b : Fin n → ℝ) :
    (∑ i : Fin n, b i * (a i - if _ : 0 < i.1 then
      a ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0)) =
      ∑ i : Fin n, a i * (b i - if h : i.1 + 1 < n then b ⟨i.1 + 1, h⟩ else 0) := by
  cases n with
  | zero => simp
  | succ m =>
    have hL : (∑ i : Fin (m + 1), b i * (a i - if _ : 0 < i.1 then
        a ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0)) =
        (∑ i : Fin (m + 1), a i * b i) - ∑ k : Fin m, a k.castSucc * b k.succ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, sub_zero, Fin.val_succ,
        Nat.succ_pos', Nat.add_one_sub_one, mul_sub, Finset.sum_sub_distrib]
      have hpos : b 0 * a 0 + ∑ k : Fin m, b k.succ * a k.succ =
          ∑ i : Fin (m + 1), a i * b i := by
        rw [Fin.sum_univ_succ, mul_comm (b 0) (a 0)]
        exact congrArg (a 0 * b 0 + ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
      have hneg : ∑ k : Fin m, b k.succ * a ⟨k.1, Nat.lt_of_le_of_lt (Nat.le_succ _) k.succ.2⟩ =
          ∑ k : Fin m, a k.castSucc * b k.succ := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hneg]; linarith
    have hR : (∑ i : Fin (m + 1), a i * (b i - if h : i.1 + 1 < m + 1 then
        b ⟨i.1 + 1, h⟩ else 0)) =
        (∑ i : Fin (m + 1), a i * b i) - ∑ k : Fin m, a k.castSucc * b k.succ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, sub_zero, mul_sub,
        Finset.sum_sub_distrib]
      have hpos : (∑ k : Fin m, a k.castSucc * b k.castSucc) + a (Fin.last m) * b (Fin.last m) =
          ∑ i : Fin (m + 1), a i * b i :=
        (Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ a i * b i)).symm
      have hneg : ∑ k : Fin m, a k.castSucc * (if h : k.castSucc.1 + 1 < m + 1 then
          b ⟨k.castSucc.1 + 1, h⟩ else 0) = ∑ k : Fin m, a k.castSucc * b k.succ :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hk : k.castSucc.1 + 1 < m + 1 := Nat.succ_lt_succ k.2
          simp only [hk, ↓reduceDIte]; rfl
      rw [hneg]; linarith
    rw [hL, hR]

private lemma exists_nondecMeasEnum_fin {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) :
    ∃ F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}, IsNondecMeasEnum ℰ μ F_ := by
  have hκ : κ = ℰ.card := by
    simpa using (Fintype.card_congr E_.symm).symm.trans (Fintype.card_coe ℰ)
  obtain ⟨F₀, hF₀⟩ := exists_nondecMeasEnum ℰ μ
  exact ⟨(Fin.castOrderIso hκ).toEquiv.trans F₀,
    fun i j hij ↦ hF₀ ((Fin.castOrderIso hκ).monotone hij)⟩

private lemma exists_nondecSetEnum_fin {ℰ : Finset (Finset ι)} {κ : ℕ}
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (A : Finset ι → (ι → ℝ) → ℝ)
    (x : ι → ℝ) :
    ∃ E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}, IsNondecSetEnum ℰ A x E_ := by
  have hκ : κ = ℰ.card := by
    simpa [card_complCollection] using
      (Fintype.card_congr F_.symm).symm.trans (Fintype.card_coe (complCollection ℰ))
  obtain ⟨E₀, hE₀⟩ := exists_nondecSetEnum ℰ A x
  exact ⟨(Fin.castOrderIso hκ).toEquiv.trans E₀,
    fun i j hij ↦ hE₀ ((Fin.castOrderIso hκ).monotone hij)⟩

/-- Computational formula for `genChoquet ℰ A μ x` via `idxMap` weighted by adjacent differences
of `A (E_ ·).1 x` along nondecreasing enumerations `E_` and `F_`. -/
theorem genChoquet_eq_sum_idxMap {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) :
    genChoquet ℰ A μ x =
      ∑ i : Fin (κ - 1),
        μ (F_ (idxMap E_ F_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1 *
          (A (E_ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 x -
           A (E_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 x) := by
  have hκ_pos : 0 < κ := (E_.symm ⟨∅, hℰ.empty_mem⟩).pos
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, κ = m + 1 := ⟨κ - 1, (Nat.sub_add_cancel hκ_pos).symm⟩
  let c : Fin m → ℝ := fun i ↦ μ (F_ (idxMap E_ F_ i.castSucc)).1
  let l : Fin m → ℝ := fun i ↦ A (E_ i.castSucc).1 x
  let u : Fin m → ℝ := fun i ↦ A (E_ i.succ).1 x
  have hlu : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ l i ∧ l i ≤ u i := fun i _ ↦
    ⟨hA.apply_nonneg (E_ i.castSucc).2 hx, hE_ i.castSucc_le_succ⟩
  rw [genChoquet_def]
  refine setIntegral_Ici_of_eq_sum_halfOpen Finset.univ c l u hlu fun α hα ↦ ?_
  rw [gsf_eq_sum_idxMap hℰ hA hx hE_ hF_ hα, Fin.sum_univ_castSucc,
    show (Fin.last m : Fin (m + 1)) = ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩
      from rfl,
    idxMap_last, hF_.apply_zero hℰ hμ, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [seqWithTop_fin (fun k ↦ A (E_ k).1 x) i.castSucc,
    show seqWithTop (fun k ↦ A (E_ k).1 x) (i.castSucc.1 + 1) = (u i : WithTop ℝ) from
      seqWithTop_fin (fun k ↦ A (E_ k).1 x) i.succ]

/-- Summation-by-parts formula for `genChoquet ℰ A μ x` via `idxMap`, weighting
`A (E_ (i + 1)).1 x` by `μ (F_ (idxMap E_ F_ i)).1 - μ (F_ (idxMap E_ F_ (i + 1))).1`. -/
theorem genChoquet_eq_sum_idxMap_by_parts {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) :
    genChoquet ℰ A μ x =
      ∑ i : Fin (κ - 1),
        A (E_ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 x *
          (μ (F_ (idxMap E_ F_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1 -
           μ (F_ (idxMap E_ F_ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)).1) := by
  have hκ_pos : 0 < κ := (E_.symm ⟨∅, hℰ.empty_mem⟩).pos
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, κ = m + 1 := ⟨κ - 1, (Nat.sub_add_cancel hκ_pos).symm⟩
  rw [genChoquet_eq_sum_idxMap hℰ hA hμ hx hE_ hF_]
  let a : Fin m → ℝ := fun i ↦ A (E_ i.succ).1 x
  let b : Fin m → ℝ := fun i ↦ μ (F_ (idxMap E_ F_ i.castSucc)).1
  change (∑ i : Fin m, b i * (A (E_ i.succ).1 x - A (E_ i.castSucc).1 x)) =
    ∑ i : Fin m, a i * (b i - μ (F_ (idxMap E_ F_ i.succ)).1)
  have hfirst : (∑ i : Fin m, b i * (A (E_ i.succ).1 x - A (E_ i.castSucc).1 x)) =
      ∑ i : Fin m, b i * (a i - if _ : 0 < i.1 then
        a ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by
      congr 2; split_ifs with hi
      · exact congrArg (fun k : Fin (m + 1) ↦ A (E_ k).1 x) (Fin.ext (by simp; omega))
      · have h0 : i.castSucc = 0 := Fin.ext (Nat.eq_zero_of_not_pos hi)
        rw [h0, hE_.apply_zero hℰ hA hx]
  rw [hfirst, sum_by_parts_fin]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (a i * ·) ?_
  split_ifs with hi
  · rfl
  · have hlast : i.succ = Fin.last m := Fin.ext (by change i.1 + 1 = m; omega)
    rw [hlast,
      show (Fin.last m : Fin (m + 1)) = ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩
        from rfl,
      idxMap_last, hF_.apply_zero hℰ hμ]

/-- Computational formula for `genChoquet ℰ A μ x` via `invIdxMap`, weighting `μ (F_ (i + 1)).1`
by adjacent differences of `A (E_ (invIdxMap E_ F_ ·)).1 x`. -/
theorem genChoquet_eq_sum_invIdxMap {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) :
    genChoquet ℰ A μ x =
      ∑ i : Fin (κ - 1),
        μ (F_ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 *
          (A (E_ (invIdxMap E_ F_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1 x -
           A (E_ (invIdxMap E_ F_ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)).1 x) := by
  have hκ_pos : 0 < κ := (E_.symm ⟨∅, hℰ.empty_mem⟩).pos
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, κ = m + 1 := ⟨κ - 1, (Nat.sub_add_cancel hκ_pos).symm⟩
  let c : Fin m → ℝ := fun i ↦ μ (F_ i.succ).1
  let l : Fin m → ℝ := fun i ↦ A (E_ (invIdxMap E_ F_ i.succ)).1 x
  let u : Fin m → ℝ := fun i ↦ A (E_ (invIdxMap E_ F_ i.castSucc)).1 x
  have hlu : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ l i ∧ l i ≤ u i := fun i _ ↦
    ⟨hA.apply_nonneg (E_ _).2 hx, hE_ (antitone_invIdxMap E_ F_ i.castSucc_le_succ)⟩
  rw [genChoquet_def]
  refine setIntegral_Ici_of_eq_sum_halfOpen Finset.univ c l u hlu fun α hα ↦ ?_
  rw [gsf_eq_sum_invIdxMap hℰ hA μ hx hE_ hF_ hα, Fin.sum_univ_succ, hF_.apply_zero hℰ hμ,
    zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < i.succ.1 := Nat.succ_pos i.1
  simp only [hpos, ↓reduceDIte]
  have hidx : (⟨i.succ.1 - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.succ.2⟩ : Fin (m + 1)) = i.castSucc :=
    Fin.ext (by simp)
  rw [hidx]

/-- Summation-by-parts formula for `genChoquet ℰ A μ x` via `invIdxMap`, weighting
`A (E_ (invIdxMap E_ F_ i)).1 x` by `μ (F_ (i + 1)).1 - μ (F_ i).1`. -/
theorem genChoquet_eq_sum_invIdxMap_by_parts {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) :
    genChoquet ℰ A μ x =
      ∑ i : Fin (κ - 1),
        A (E_ (invIdxMap E_ F_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1 x *
          (μ (F_ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 -
           μ (F_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1) := by
  have hκ_pos : 0 < κ := (E_.symm ⟨∅, hℰ.empty_mem⟩).pos
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, κ = m + 1 := ⟨κ - 1, (Nat.sub_add_cancel hκ_pos).symm⟩
  rw [genChoquet_eq_sum_invIdxMap hℰ hA hμ hx hE_ hF_]
  let a : Fin m → ℝ := fun i ↦ μ (F_ i.succ).1
  let b : Fin m → ℝ := fun i ↦ A (E_ (invIdxMap E_ F_ i.castSucc)).1 x
  change (∑ i : Fin m, a i * (b i - A (E_ (invIdxMap E_ F_ i.succ)).1 x)) =
    ∑ i : Fin m, b i * (a i - μ (F_ i.castSucc).1)
  have hlhs : (∑ i : Fin m, a i * (b i - A (E_ (invIdxMap E_ F_ i.succ)).1 x)) =
      ∑ i : Fin m, a i * (b i - if h : i.1 + 1 < m then b ⟨i.1 + 1, h⟩ else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by
      congr 2; split_ifs with hi
      · rfl
      · have hlast : i.succ = Fin.last m := Fin.ext (by change i.1 + 1 = m; omega)
        rw [hlast,
          show (Fin.last m : Fin (m + 1)) = ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩
            from rfl,
          invIdxMap_last, hE_.apply_zero hℰ hA hx]
  rw [hlhs, ← sum_by_parts_fin]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (b i * ·) ?_
  split_ifs with hi
  · exact congrArg (fun k : Fin (m + 1) ↦ μ (F_ i.succ).1 - μ (F_ k).1)
      (Fin.ext (by simp; omega))
  · have h0 : i.castSucc = 0 := Fin.ext (Nat.eq_zero_of_not_pos hi)
    rw [h0, hF_.apply_zero hℰ hμ]

/-- Computational formula for `genChoquet ℰ A μ x` along a nondecreasing set enumeration `E_` via
`prefixMinReal (fun k ↦ μ (E_ k).1ᶜ)` and adjacent `A`-differences. -/
theorem genChoquet_eq_sum_prefixMin {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_) :
    genChoquet ℰ A μ x =
      ∑ i : Fin (κ - 1),
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ)
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ *
          (A (E_ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 x -
           A (E_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 x) := by
  obtain ⟨F_, hF_⟩ := exists_nondecMeasEnum_fin E_ μ
  rw [genChoquet_eq_sum_idxMap hℰ hA hμ hx hE_ hF_]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prefixMinReal_eq_mu_idxMap hF_]

/-- Summation-by-parts formula for `genChoquet ℰ A μ x` along a nondecreasing set enumeration
`E_`, weighting `A (E_ (i + 1)).1 x` by adjacent differences of `prefixMinReal`. -/
theorem genChoquet_eq_sum_prefixMin_by_parts {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_) :
    genChoquet ℰ A μ x =
      ∑ i : Fin (κ - 1),
        A (E_ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 x *
          (prefixMinReal (fun k ↦ μ (E_ k).1ᶜ)
            ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ -
           prefixMinReal (fun k ↦ μ (E_ k).1ᶜ)
            ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) := by
  obtain ⟨F_, hF_⟩ := exists_nondecMeasEnum_fin E_ μ
  rw [genChoquet_eq_sum_idxMap_by_parts hℰ hA hμ hx hE_ hF_]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prefixMinReal_eq_mu_idxMap hF_, prefixMinReal_eq_mu_idxMap hF_]

/-- Computational formula for `genChoquet ℰ A μ x` along a nondecreasing measure enumeration `F_`,
weighting `μ (F_ (i + 1)).1` by adjacent differences of `prefixMinReal (fun k ↦ A (F_ k).1ᶜ x)`. -/
theorem genChoquet_eq_sum_meas_prefixMin {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) :
    genChoquet ℰ A μ x =
      ∑ i : Fin (κ - 1),
        μ (F_ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 *
          (prefixMinReal (fun k ↦ A (F_ k).1ᶜ x)
            ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ -
           prefixMinReal (fun k ↦ A (F_ k).1ᶜ x)
            ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) := by
  obtain ⟨E_, hE_⟩ := exists_nondecSetEnum_fin F_ A x
  rw [genChoquet_eq_sum_invIdxMap hℰ hA hμ hx hE_ hF_]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prefixMinReal_eq_agg_invIdxMap hE_ F_, prefixMinReal_eq_agg_invIdxMap hE_ F_]

/-- Summation-by-parts formula for `genChoquet ℰ A μ x` along a nondecreasing measure enumeration
`F_`, weighting `prefixMinReal (fun k ↦ A (F_ k).1ᶜ x) i` by `μ (F_ (i + 1)).1 - μ (F_ i).1`. -/
theorem genChoquet_eq_sum_meas_prefixMin_by_parts {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) :
    genChoquet ℰ A μ x =
      ∑ i : Fin (κ - 1),
        prefixMinReal (fun k ↦ A (F_ k).1ᶜ x)
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ *
          (μ (F_ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 -
           μ (F_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1) := by
  obtain ⟨E_, hE_⟩ := exists_nondecSetEnum_fin F_ A x
  rw [genChoquet_eq_sum_invIdxMap_by_parts hℰ hA hμ hx hE_ hF_]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prefixMinReal_eq_agg_invIdxMap hE_ F_]

end TheoremFiveTwo

/-! ### Corollary 5.3: Generalized Choquet Integral for Special Measures -/

section SpecialMeasuresChoquet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a nonempty finite index type, for any collection `ℰ`, FCA `A`, and `x ≥ 0`,
`genChoquet ℰ A greatestMeasure x` equals `A Finset.univ x`. -/
theorem genChoquet_greatestMeasure [Nonempty ι] {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    genChoquet ℰ A greatestMeasure x = A Finset.univ x := by
  rw [genChoquet_def, setIntegral_congr_fun measurableSet_Ici
    fun α hα ↦ gsf_greatestMeasure hℰ hA hx hα]
  change ∫ α in Set.Ici (0 : ℝ),
    (halfOpen ((0 : ℝ) : WithTop ℝ) (A Finset.univ x : WithTop ℝ)).indicator
      (fun _ ↦ (1 : ℝ)) α = A Finset.univ x
  rw [setIntegral_halfOpen_coe_Ici_of_le le_rfl (hA.apply_nonneg hℰ.univ_mem hx), sub_zero]

/-- On a nonempty finite index type, for any collection `ℰ`, FCA `A`, and `x ≥ 0`,
`genChoquet ℰ A weakestMeasure x` equals the minimum of `A E x` over nonempty `E ∈ ℰ`. -/
theorem genChoquet_weakestMeasure [Nonempty ι] {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    genChoquet ℰ A weakestMeasure x =
      (ℰ.filter Finset.Nonempty).inf'
        ⟨Finset.univ, Finset.mem_filter.mpr ⟨hℰ.univ_mem, Finset.univ_nonempty⟩⟩
        fun E ↦ A E x := by
  let hne : (ℰ.filter Finset.Nonempty).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨hℰ.univ_mem, Finset.univ_nonempty⟩⟩
  let m : ℝ := (ℰ.filter Finset.Nonempty).inf' hne fun E ↦ A E x
  have hm0 : 0 ≤ m := (Finset.le_inf'_iff _ _).mpr fun E hE ↦
    hA.apply_nonneg (Finset.mem_filter.mp hE).1 hx
  rw [genChoquet_def, setIntegral_congr_fun measurableSet_Ici
    fun α hα ↦ gsf_weakestMeasure hℰ hA hx hα]
  change ∫ α in Set.Ici (0 : ℝ),
    (halfOpen ((0 : ℝ) : WithTop ℝ) (m : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α = m
  rw [setIntegral_halfOpen_coe_Ici_of_le le_rfl hm0, sub_zero]

omit [DecidableEq ι] in
private lemma coe_inf'_card_eq_minCardAgg (A : Finset ι → (ι → ℝ) → ℝ) (x : ι → ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card ι) :
    let hne : (Finset.univ.filter fun E : Finset ι ↦ E.card = m).Nonempty :=
      let h := Finset.exists_subset_card_eq (show m ≤ (Finset.univ : Finset ι).card by simpa)
      ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec.2⟩⟩
    (((Finset.univ.filter fun E : Finset ι ↦ E.card = m).inf' hne fun E ↦ A E x : ℝ) :
      WithTop ℝ) = minCardAgg A x m := by
  classical
  intro hne
  let s := Finset.univ.filter fun E : Finset ι ↦ E.card = m
  have himg : (s.image fun E ↦ A E x).Nonempty := hne.image _
  have hmin : minCardAgg A x m = (s.image fun E ↦ A E x).min := rfl
  rw [hmin, ← Finset.coe_min' himg, WithTop.coe_eq_coe]
  refine le_antisymm ?_ ?_
  · obtain ⟨E, hE, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image fun E ↦ A E x) himg)
    exact hEq ▸ Finset.inf'_le (fun E ↦ A E x) hE
  · obtain ⟨E, hE, hEq⟩ := Finset.exists_mem_eq_inf' hne fun E ↦ A E x
    exact hEq ▸ Finset.min'_le _ _ (Finset.mem_image.mpr ⟨E, hE, rfl⟩)

/-- Closed-form evaluation of `genChoquet Finset.univ A μ x` for a set-monotone FCA `A`, a
symmetric monotone measure `μ` on `Finset.univ`, and `x ≥ 0`. -/
theorem genChoquet_symmetricMeasure {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsSetMonotoneFCA Finset.univ A) {μ : Finset ι → ℝ}
    (hμ : IsMonotoneMeasure Finset.univ μ) (hμ_sym : IsSymmetricMeasure μ)
    {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e) :
    let n := Fintype.card ι
    genChoquet Finset.univ A μ x =
      ∑ i : Fin n, (muCard μ (i.1 + 1) - muCard μ i.1) *
        (Finset.univ.filter fun E : Finset ι ↦ E.card = n - i.1).inf'
          (let h := Finset.exists_subset_card_eq
            (show n - i.1 ≤ (Finset.univ : Finset ι).card by simp [n])
          ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec.2⟩⟩)
          fun E ↦ A E x := by
  intro n
  let mCard : ∀ m : ℕ, m ≤ n → ℝ := fun m hm ↦
    (Finset.univ.filter fun E : Finset ι ↦ E.card = m).inf'
      (let h := Finset.exists_subset_card_eq
        (show m ≤ (Finset.univ : Finset ι).card by simp [n, hm])
      ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec.2⟩⟩)
      fun E ↦ A E x
  let c : Fin n → ℝ := fun i ↦ muCard μ (i.1 + 1)
  let l : Fin n → ℝ := fun i ↦ mCard (n - (i.1 + 1)) (Nat.sub_le _ _)
  let u : Fin n → ℝ := fun i ↦ mCard (n - i.1) (Nat.sub_le _ _)
  have hlu : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ l i ∧ l i ≤ u i := fun i _ ↦ by
    refine ⟨(Finset.le_inf'_iff _ _).mpr fun E _ ↦ hA.toIsFCA.apply_nonneg (Finset.mem_univ E) hx,
      ?_⟩
    have hle := monotone_minCardAgg hA hx (Nat.sub_le_sub_left (Nat.le_add_right i.1 1) n)
    dsimp only [l, u]
    rw [← coe_inf'_card_eq_minCardAgg A x (m := n - (i.1 + 1)) (Nat.sub_le _ _),
      ← coe_inf'_card_eq_minCardAgg A x (m := n - i.1) (Nat.sub_le _ _),
      WithTop.coe_le_coe] at hle
    exact hle
  have hmu0 : muCard μ 0 = 0 := by
    rw [← Finset.card_empty (α := ι), muCard_eq_apply hμ_sym ∅, hμ.map_empty]
  have hint : genChoquet Finset.univ A μ x = ∑ i : Fin n, c i * (u i - l i) := by
    rw [genChoquet_def]
    refine setIntegral_Ici_of_eq_sum_halfOpen Finset.univ c l u hlu fun α hα ↦ ?_
    rw [gsf_symmetricMeasure hA hμ hμ_sym hx hα, Fin.sum_univ_succ, Fin.val_zero, hmu0, zero_mul,
      zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : n - i.succ.1 + 1 = n - i.1 := by
      change n - (i.1 + 1) + 1 = n - i.1; have := i.2; omega
    rw [← coe_inf'_card_eq_minCardAgg A x (Nat.sub_le _ _), hsub,
      ← coe_inf'_card_eq_minCardAgg A x (Nat.sub_le _ _)]
    rfl
  have hm0 : mCard 0 (Nat.zero_le n) = 0 := le_antisymm
    ((Finset.inf'_le (fun E ↦ A E x) (by simp)).trans (hA.toIsFCA.apply_empty hx).le)
    ((Finset.le_inf'_iff _ _).mpr fun E _ ↦ hA.toIsFCA.apply_nonneg (Finset.mem_univ E) hx)
  have hl_next : (∑ i : Fin n, c i * (u i - l i)) =
      ∑ i : Fin n, c i * (u i - if h : i.1 + 1 < n then u ⟨i.1 + 1, h⟩ else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by
      congr 2; split_ifs with hi
      · rfl
      · have hsub : n - (i.1 + 1) = 0 := by have := i.2; omega
        dsimp only [l]; simp_rw [hsub]; exact hm0
  rw [hint, hl_next, ← sum_by_parts_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (u i)]
  refine congrArg (· * u i) ?_
  split_ifs with hi
  · exact congrArg (muCard μ (i.1 + 1) - muCard μ ·) (by dsimp; omega)
  · have hi0 : i.1 = 0 := Nat.eq_zero_of_not_pos hi
    dsimp only [c]
    rw [hi0, hmu0, sub_zero]

/-- Closed-form evaluation of `genChoquet` on `Finset.univ` for a set-monotone FCA `A`, the
possibility measure of a contour `π` sorted by `σ`, and `x ≥ 0`. -/
theorem genChoquet_possibilityMeasure {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsSetMonotoneFCA Finset.univ A) {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e)
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Monotone (π ∘ σ)) :
    let n := Fintype.card ι
    genChoquet Finset.univ A (fun F ↦ ProbabilityTheory.possibilityMeasure π F) x =
      ∑ i : Fin n,
        (π (σ i) - if _ : 0 < i.1 then
          π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) *
        A (tailSet σ i.1) x := by
  intro n
  let c : Fin n → ℝ := fun i ↦ π (σ i)
  let l : Fin n → ℝ := fun i ↦ A (tailSet σ (i.1 + 1)) x
  let u : Fin n → ℝ := fun i ↦ A (tailSet σ i.1) x
  have hlu : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ l i ∧ l i ≤ u i := fun i _ ↦
    ⟨hA.toIsFCA.apply_nonneg (Finset.mem_univ _) hx,
      hA.set_mono (Finset.mem_univ _) (Finset.mem_univ _)
        (antitone_tailSet σ (Nat.le_succ i.1)) hx⟩
  have hint : genChoquet Finset.univ A (fun F ↦ ProbabilityTheory.possibilityMeasure π F) x =
      ∑ i : Fin n, c i * (u i - l i) := by
    rw [genChoquet_def]
    refine setIntegral_Ici_of_eq_sum_halfOpen Finset.univ c l u hlu fun α hα ↦ ?_
    rw [gsf_possibilityMeasure hA hπ hx hσ hα, Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Nat.succ_pos, ↓reduceDIte, Fin.val_succ, Nat.add_one_sub_one, Fin.eta]; rfl
  have hnext : (∑ i : Fin n, c i * (u i - l i)) =
      ∑ i : Fin n, c i * (u i - if h : i.1 + 1 < n then u ⟨i.1 + 1, h⟩ else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by
      congr 2; split_ifs with hi
      · rfl
      · dsimp only [l]; rw [tailSet_of_ge σ (not_lt.mp hi), hA.toIsFCA.apply_empty hx]
  rw [hint, hnext, ← sum_by_parts_fin]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) _

/-- Closed-form evaluation of `genChoquet Finset.univ A (necessityMeasure π) x` for a set-monotone
FCA `A`, a possibility contour `π` sorted by `σ`, and `x ≥ 0`. -/
theorem genChoquet_necessityMeasure {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsSetMonotoneFCA Finset.univ A) {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e)
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Monotone (π ∘ σ)) :
    let n := Fintype.card ι
    genChoquet Finset.univ A (necessityMeasure π) x =
      ∑ i : Fin n,
        (π (σ i) - if _ : 0 < i.1 then
          π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) *
        (Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1).inf'
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ fun k ↦ A {σ k} x := by
  intro n
  have hne_iota : Nonempty ι := hπ.nonempty
  have hn : 0 < n := Fintype.card_pos
  have hpi_last : π (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = 1 := by
    refine le_antisymm (hπ.le_one _) (hπ.sSup_eq_one ▸ csSup_le (Set.range_nonempty π) ?_)
    rintro _ ⟨e, rfl⟩
    have hle_last : σ.symm e ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (σ.symm e).2)
    exact by simpa using hσ hle_last
  let mS : Fin n → ℝ := fun i ↦
    (Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1).inf'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ fun k ↦ A {σ k} x
  have hmS_coe : ∀ i : Fin n,
      ((Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1).image fun k ↦ A {σ k} x).min =
        (mS i : WithTop ℝ) := fun i ↦ by
    let s := Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1
    have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
    have himg : (s.image fun k ↦ A {σ k} x).Nonempty := hs.image _
    rw [← Finset.coe_min' himg, WithTop.coe_eq_coe]
    refine le_antisymm ?_ ?_
    · obtain ⟨k, hk, hEq⟩ := Finset.exists_mem_eq_inf' hs fun k ↦ A {σ k} x
      exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)).trans_eq
        (show A {σ k} x = mS i from hEq.symm)
    · obtain ⟨k, hk, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg)
      exact hEq ▸ Finset.inf'_le (fun k ↦ A {σ k} x) hk
  let c : Fin n → ℝ := fun i ↦
    1 - if _ : 0 < i.1 then π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0
  let l : Fin n → ℝ := fun i ↦
    if _ : 0 < i.1 then mS ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0
  have hlu : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ l i ∧ l i ≤ mS i := fun i _ ↦ by
    dsimp only [l]; split_ifs with hi
    · refine ⟨(Finset.le_inf'_iff _ _).mpr fun k _ ↦
        hA.toIsFCA.apply_nonneg (Finset.mem_univ _) hx,
        (Finset.le_inf'_iff _ _).mpr fun k hk ↦ Finset.inf'_le (fun t ↦ A {σ t} x)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
            change i.1 - 1 ≤ k.1
            have hk2 := (Finset.mem_filter.mp hk).2
            omega⟩)⟩
    · exact ⟨le_rfl, (Finset.le_inf'_iff _ _).mpr fun k _ ↦
        hA.toIsFCA.apply_nonneg (Finset.mem_univ _) hx⟩
  have hint : genChoquet Finset.univ A (necessityMeasure π) x =
      ∑ i : Fin n, c i * (mS i - l i) := by
    rw [genChoquet_def]
    refine setIntegral_Ici_of_eq_sum_halfOpen Finset.univ c l mS hlu fun α hα ↦ ?_
    rw [gsf_necessityMeasure hA hπ hx hσ hα, Fin.sum_univ_castSucc]
    have hlast : (1 - if _ : 0 < (Fin.last n).1 then
        π (σ ⟨(Fin.last n).1 - 1, by omega⟩) else 0) = 0 := by
      simp only [Fin.val_last, hn, ↓reduceDIte, hpi_last, sub_self]
    rw [hlast, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    have hl_eq : (if i.castSucc.1 = 0 then (0 : WithTop ℝ) else
        ((Finset.univ.filter fun k : Fin n ↦ i.castSucc.1 - 1 ≤ k.1).image
          fun k ↦ A {σ k} x).min) = (l i : WithTop ℝ) := by
      dsimp only [l]; by_cases hi : 0 < i.1
      · simp only [Fin.val_castSucc, hi.ne', ↓reduceIte, hi, ↓reduceDIte]
        exact hmS_coe ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
      · have hi0 : i.1 = 0 := Nat.eq_zero_of_not_pos hi
        simp [Fin.val_castSucc, hi0]
    have hu_eq : (if i.castSucc.1 + 1 = 0 then (0 : WithTop ℝ) else
        ((Finset.univ.filter fun k : Fin n ↦ i.castSucc.1 + 1 - 1 ≤ k.1).image
          fun k ↦ A {σ k} x).min) = (mS i : WithTop ℝ) := by
      simp only [Fin.val_castSucc, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact hmS_coe i
    rw [hl_eq, hu_eq]
    dsimp only [c]
    simp only [Fin.val_castSucc]
  rw [hint, sum_by_parts_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (mS i)]
  refine congrArg (· * mS i) ?_
  dsimp only [c]
  by_cases hnext : i.1 + 1 < n
  · have hsucc : 0 < (⟨i.1 + 1, hnext⟩ : Fin n).1 := Nat.succ_pos i.1
    have hidx : (⟨(⟨i.1 + 1, hnext⟩ : Fin n).1 - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (⟨i.1 + 1, hnext⟩ : Fin n).2⟩ : Fin n) = i :=
      Fin.ext (by simp)
    simp only [hnext, ↓reduceDIte, hsucc]
    rw [hidx]
    ring
  · have hi_lt : i.1 < n := i.2
    have hi_last : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (show i.1 = n - 1 by omega)
    have hpi_i : π (σ i) = 1 := (congrArg (fun k ↦ π (σ k)) hi_last).trans hpi_last
    simp only [hnext, ↓reduceDIte, sub_zero, hpi_i]

end SpecialMeasuresChoquet

/-! ### Remark 5.4: Classical Choquet Integral and OWA Representation -/

section RemarkFiveFour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Summation-by-parts representation of `stdChoquet μ x` along a nondecreasing permutation `σ` of
`x` when `μ ∅ = 0`. -/
theorem stdChoquet_eq_sum_by_parts (μ : Finset ι → ℝ) (h0 : μ ∅ = 0) {x : ι → ℝ}
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Monotone (x ∘ σ)) :
    stdChoquet μ x =
      ∑ i : Fin (Fintype.card ι),
        x (σ i) * (μ (tailSet σ i.1) - μ (tailSet σ (i.1 + 1))) := by
  rw [stdChoquet_eq_sum_of_monotone μ h0 hσ]
  have htail : ∀ i : Fin (Fintype.card ι),
      (Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ i ≤ j) |>.image σ) =
        tailSet σ i.1 := fun i ↦ by
    rw [tailSet_def]; rfl
  simp_rw [htail]
  rw [sum_by_parts_fin (Fintype.card ι) (fun i ↦ x (σ i)) (fun i ↦ μ (tailSet σ i.1))]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (x (σ i) * ·) ?_
  split_ifs with hi
  · rfl
  · rw [tailSet_of_ge σ (not_lt.mp hi), h0]

/-- For a monotone measure `μ` on `Finset.univ` and `x ≥ 0`, `genChoquet Finset.univ condMax μ x`
coincides with `stdChoquet μ x`. -/
theorem genChoquet_condMax_eq_stdChoquet {μ : Finset ι → ℝ}
    (hμ : IsMonotoneMeasure Finset.univ μ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    genChoquet Finset.univ condMax μ x = stdChoquet μ x := by
  let n := Fintype.card ι
  obtain ⟨σ, hσ⟩ := exists_equiv_monotone x
  rw [stdChoquet_eq_sum_of_monotone μ hμ.map_empty hσ]
  let c : Fin n → ℝ := fun i ↦ μ (tailSet σ i.1)
  let l : Fin n → ℝ := fun i ↦
    if _ : 0 < i.1 then x (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0
  let u : Fin n → ℝ := fun i ↦ x (σ i)
  have hlu : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ l i ∧ l i ≤ u i := fun i _ ↦ by
    dsimp only [l, u]; split_ifs with hi
    · exact ⟨hx _, hσ (Fin.le_iff_val_le_val.mpr (Nat.sub_le i.1 1))⟩
    · exact ⟨le_rfl, hx _⟩
  have hint : genChoquet Finset.univ condMax μ x = ∑ i : Fin n, c i * (u i - l i) := by
    rw [genChoquet_def]
    refine setIntegral_Ici_of_eq_sum_halfOpen Finset.univ c l u hlu fun α hα ↦ ?_
    rw [gsf_powerset_condMax hμ hx hα]
    let a : ℕ → WithTop ℝ := fun k ↦
      if hk : k = 0 then 0 else if h : k ≤ n then
        (x (σ ⟨k - 1, by
          have hpos : 0 < k := Nat.pos_of_ne_zero hk
          have hkn : k ≤ Fintype.card ι := h
          omega⟩) : WithTop ℝ) else ⊤
    have ha_mono : Monotone a := fun p q hpq ↦ by
      by_cases hp0 : p = 0
      · subst hp0; by_cases hq0 : q = 0
        · subst hq0; exact le_rfl
        · by_cases hqn : q ≤ n
          · simp only [a, hq0, ↓reduceDIte, hqn]; exact WithTop.coe_le_coe.mpr (hx _)
          · simp [a, hq0, hqn]
      · have hq0 : q ≠ 0 := by omega
        by_cases hqn : q ≤ n
        · simp only [a, hp0, hq0, ↓reduceDIte, hpq.trans hqn, hqn, WithTop.coe_le_coe]
          exact hσ (Fin.mk_le_mk.mpr (by omega))
        · simp [a, hp0, hq0, hqn]
    let c' : Fin (n + 1) → ℝ := fun i ↦ if h : i.1 < n then c ⟨i.1, h⟩ else 0
    have hfull : μ (Finset.univ.filter fun i ↦ α < x i) =
        ∑ i : Fin (n + 1), c' i *
          (halfOpen (a i.1) (a (i.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) α := by
      refine eq_sum_indicator_of_existsUnique
        (existsUnique_mem_halfOpen_of_monotone ha_mono (by simp [a, hα]) (by simp [a]))
        fun i hi ↦ ?_
      by_cases hin : i.1 < n
      · simp only [c', hin, ↓reduceDIte, c]
        have hflt : (Finset.univ.filter fun e ↦ α < x e) = tailSet σ i.1 := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_tailSet_iff]
          constructor
          · intro hlt; by_contra hnot; rw [not_le] at hnot
            have hk_le : (σ.symm e).1 + 1 ≤ i.1 := hnot
            have hxe : a ((σ.symm e).1 + 1) = (x e : WithTop ℝ) := by
              simp only [a, Nat.succ_ne_zero, ↓reduceDIte, hk_le.trans hin.le,
                Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]
            exact (not_le_of_gt hlt) (WithTop.coe_le_coe.mp (hxe ▸ (ha_mono hk_le).trans hi.1))
          · intro hle
            have hlt_x : (α : WithTop ℝ) < (x (σ ⟨i.1, hin⟩) : WithTop ℝ) := by
              have h2 := hi.2
              have hin_le : i.1 + 1 ≤ n := hin
              simp only [a, Nat.succ_ne_zero, ↓reduceDIte, hin_le, Nat.add_sub_cancel] at h2
              exact h2
            have hle_fin : (⟨i.1, hin⟩ : Fin (Fintype.card ι)) ≤ σ.symm e :=
              Fin.le_iff_val_le_val.mpr hle
            have hx_le : x (σ ⟨i.1, hin⟩) ≤ x e := by simpa using hσ hle_fin
            exact (WithTop.coe_lt_coe.mp hlt_x).trans_le hx_le
        rw [hflt]
      · have hi_eq : i.1 = n := by omega
        simp only [c', hin, ↓reduceDIte]
        have hflt : (Finset.univ.filter fun e ↦ α < x e) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e _; rw [not_lt]
          have hpos : n ≠ 0 := Nat.ne_zero_of_lt (lt_of_le_of_lt (Nat.zero_le _) (σ.symm e).2)
          have h1 := hi.1
          simp only [a, hi_eq, hpos, ↓reduceDIte, le_refl, WithTop.coe_le_coe] at h1
          have hle_ind : σ.symm e ≤ ⟨n - 1, by omega⟩ :=
            Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (σ.symm e).2)
          have hle_x : x e ≤ x (σ ⟨n - 1, by omega⟩) := by simpa using hσ hle_ind
          exact hle_x.trans h1
        rw [hflt, hμ.map_empty]
    rw [hfull, Fin.sum_univ_castSucc, show c' (Fin.last n) = 0 by simp [c'], zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc' : c' i.castSucc = c i := by simp [c', i.2]
    have hl_eq : a i.castSucc.1 = (l i : WithTop ℝ) := by
      change a i.1 = _; by_cases hi0 : 0 < i.1
      · simp [a, hi0.ne', i.2.le, l, hi0]
      · simp [a, Nat.eq_zero_of_not_pos hi0, l]
    have hu_eq : a (i.castSucc.1 + 1) = (u i : WithTop ℝ) := by
      change a (i.1 + 1) = _; simp [a, i.2, u]
    rw [hc', hl_eq, hu_eq]
  rw [hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [c, u, l]
  rw [tailSet_def]
  rfl

omit [DecidableEq ι] in
private lemma condMax_minCardAgg_eq (x : ι → ℝ) {σ : Fin (Fintype.card ι) ≃ ι}
    (hσ : Monotone (x ∘ σ)) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι) :
    let hne : (Finset.univ.filter fun E : Finset ι ↦ E.card = m).Nonempty :=
      let h := Finset.exists_subset_card_eq (show m ≤ (Finset.univ : Finset ι).card by simpa)
      ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec.2⟩⟩
    (Finset.univ.filter fun E : Finset ι ↦ E.card = m).inf' hne (fun E ↦ condMax E x) =
      x (σ ⟨m - 1, by omega⟩) := by
  classical
  intro hne
  let E₀ : Finset ι := (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < m).image σ
  have hE₀_card : E₀.card = m := by
    rw [Finset.card_image_of_injective _ σ.injective]
    have hsub : (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < m) =
        Finset.Iio (⟨m - 1, by omega⟩ : Fin (Fintype.card ι)) ∪ {⟨m - 1, by omega⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_singleton, Fin.lt_def, Fin.ext_iff]
      omega
    have hdisj : Disjoint (Finset.Iio (⟨m - 1, by omega⟩ : Fin (Fintype.card ι)))
        {⟨m - 1, by omega⟩} := by simp
    rw [hsub, Finset.card_union_of_disjoint hdisj, Fin.card_Iio, Finset.card_singleton]
    dsimp; omega
  have hE₀_val : condMax E₀ x = x (σ ⟨m - 1, by omega⟩) := by
    rw [condMax_of_nonempty (Finset.card_pos.mp (by omega))]
    refine le_antisymm (Finset.sup'_le _ x fun e he ↦ ?_) (Finset.le_sup' x (Finset.mem_image.mpr
      ⟨(⟨m - 1, by omega⟩ : Fin (Fintype.card ι)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_filter] at hk
    exact hσ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  refine le_antisymm (hE₀_val ▸ Finset.inf'_le (fun E ↦ condMax E x)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ E₀, hE₀_card⟩))
    (Finset.le_inf'_iff _ _ |>.mpr fun E hE ↦ ?_)
  rw [Finset.mem_filter] at hE
  let S : Finset ι := (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < m - 1).image σ
  have hS_card : S.card ≤ m - 1 := by
    rw [Finset.card_image_of_injective _ σ.injective]
    have hsub : (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < m - 1) ⊆
        Finset.Iio ⟨m - 1, by omega⟩ := fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simpa [Fin.lt_def] using hk
    exact (Finset.card_le_card hsub).trans (by rw [Fin.card_Iio])
  have hnot : ¬ E ⊆ S := fun hsub ↦ by
    have hc := Finset.card_le_card hsub; omega
  obtain ⟨e, heE, heS⟩ := Finset.not_subset.mp hnot
  have he_ge : m - 1 ≤ (σ.symm e).1 := by
    by_contra hlt; rw [not_le] at hlt
    exact heS (Finset.mem_image.mpr
      ⟨σ.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, σ.apply_symm_apply e⟩)
  have hle_fin : (⟨m - 1, by omega⟩ : Fin (Fintype.card ι)) ≤ σ.symm e :=
    Fin.le_iff_val_le_val.mpr he_ge
  have hle_xe : x (σ ⟨m - 1, by omega⟩) ≤ x e := by simpa using hσ hle_fin
  rw [condMax_of_nonempty ⟨e, heE⟩]
  exact hle_xe.trans (Finset.le_sup' x heE)

/-- For `condMax`, a symmetric monotone measure `μ` on `Finset.univ`, and `x ≥ 0` sorted
nondecreasingly by `σ`, `genChoquet` equals `∑ i, (muCard μ (i + 1) - muCard μ i) * x (σ i.rev)`. -/
theorem genChoquet_condMax_symmetricMeasure {μ : Finset ι → ℝ}
    (hμ : IsMonotoneMeasure Finset.univ μ) (hμ_sym : IsSymmetricMeasure μ)
    {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e) {σ : Fin (Fintype.card ι) ≃ ι}
    (hσ : Monotone (x ∘ σ)) :
    let n := Fintype.card ι
    genChoquet Finset.univ condMax μ x =
      ∑ i : Fin n, (muCard μ (i.1 + 1) - muCard μ i.1) * x (σ i.rev) := by
  intro n
  rw [genChoquet_symmetricMeasure (isSetMonotoneFCA_condMax Finset.univ) hμ hμ_sym hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [condMax_minCardAgg_eq x hσ (by have := i.2; omega) (Nat.sub_le _ _)]
  exact congrArg (fun k ↦ x (σ k)) (Fin.ext (by
    have := i.2; have hn_eq : n = Fintype.card ι := rfl
    simp only [Fin.val_rev]; omega))

/-- Index-reversed ordered weighted averaging representation of `genChoquet Finset.univ condMax μ x`
for a symmetric monotone measure `μ` and `x ≥ 0` sorted nondecreasingly by `σ`. -/
theorem genChoquet_condMax_symmetricMeasure_owa {μ : Finset ι → ℝ}
    (hμ : IsMonotoneMeasure Finset.univ μ) (hμ_sym : IsSymmetricMeasure μ)
    {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e) {σ : Fin (Fintype.card ι) ≃ ι}
    (hσ : Monotone (x ∘ σ)) :
    let n := Fintype.card ι
    genChoquet Finset.univ condMax μ x =
      ∑ i : Fin n, (muCard μ (n - i.1) - muCard μ (n - 1 - i.1)) * x (σ i) := by
  intro n
  rw [genChoquet_condMax_symmetricMeasure hμ hμ_sym hx hσ, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hn_eq : n = Fintype.card ι := rfl
  have hi2 : i.1 < Fintype.card ι := i.2
  have h2 : (Fin.revPerm i).1 = n - 1 - i.1 := by
    simp [Fin.revPerm_apply, Fin.val_rev, hn_eq]; omega
  have h1 : (Fin.revPerm i).1 + 1 = n - i.1 := by rw [h2, hn_eq]; omega
  rw [h1, h2, Fin.revPerm_apply, Fin.rev_rev]

private lemma filter_contour_le_eq_tailSet {π : ι → ℝ} {σ : Fin (Fintype.card ι) ≃ ι}
    (hσ : Monotone (π ∘ σ)) {i : Fin (Fintype.card ι)}
    (hstrict : (if _ : 0 < i.1 then
      π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) < π (σ i)) :
    (Finset.univ.filter fun k : ι ↦ π (σ i) ≤ π k) = tailSet σ i.1 := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_tailSet_iff]
  constructor
  · intro hle; by_contra hlt_i; rw [not_le] at hlt_i
    have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (by omega)
    simp only [hi_pos, ↓reduceDIte] at hstrict
    have hle_prev : σ.symm e ≤ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ :=
      Fin.le_iff_val_le_val.mpr (by dsimp; omega)
    have hpi_le : π e ≤ π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) := by
      simpa using hσ hle_prev
    exact (not_le_of_gt (hstrict.trans_le hle)) hpi_le
  · intro hle
    exact by simpa using hσ (Fin.le_iff_val_le_val.mpr hle)

/-- Under `condMax` and the possibility measure of a contour `π` sorted by `σ`, `genChoquet` equals
the sum of contour increments weighted by suffix maxima of `x ∘ σ`. -/
theorem genChoquet_condMax_possibilityMeasure {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e)
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Monotone (π ∘ σ)) :
    let n := Fintype.card ι
    genChoquet Finset.univ condMax (fun F ↦ ProbabilityTheory.possibilityMeasure π F) x =
      ∑ i : Fin n,
        (π (σ i) - if _ : 0 < i.1 then
          π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) *
        (Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1).sup'
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ fun k ↦ x (σ k) := by
  intro n
  rw [genChoquet_possibilityMeasure (isSetMonotoneFCA_condMax Finset.univ) hπ hx hσ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  calc condMax (tailSet σ i.1) x
      = (tailSet σ i.1).sup' ⟨σ i, mem_tailSet_iff.mpr (by simp)⟩ x :=
        condMax_of_nonempty (E := tailSet σ i.1) (x := x) ⟨σ i, mem_tailSet_iff.mpr (by simp)⟩
    _ = ((Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1).image σ).sup' _ x :=
        Finset.sup'_congr _ (tailSet_def σ i.1) fun _ _ ↦ rfl
    _ = (Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1).sup'
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ fun k ↦ x (σ k) :=
        Finset.sup'_image _ x

/-- Under `condMax` and the possibility measure of a contour `π` sorted by `σ`, `genChoquet` equals
the sum of contour increments weighted by maxima of `x` over `{k | π (σ i) ≤ π k}`. -/
theorem genChoquet_condMax_possibilityMeasure_eq_level {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e)
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Monotone (π ∘ σ)) :
    let n := Fintype.card ι
    genChoquet Finset.univ condMax (fun F ↦ ProbabilityTheory.possibilityMeasure π F) x =
      ∑ i : Fin n,
        (π (σ i) - if _ : 0 < i.1 then
          π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) *
        (Finset.univ.filter fun k : ι ↦ π (σ i) ≤ π k).sup'
          ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ x := by
  intro n
  rw [genChoquet_condMax_possibilityMeasure hπ hx hσ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hzero : (if _ : 0 < i.1 then
      π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) = π (σ i)
  · simp [hzero]
  · have hle : (if _ : 0 < i.1 then
          π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) ≤ π (σ i) := by
      split_ifs
      · exact hσ (Fin.le_iff_val_le_val.mpr (Nat.sub_le _ 1))
      · exact hπ.nonneg _
    have hlt := lt_of_le_of_ne hle hzero
    congr 1
    calc (Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1).sup' _ (fun k ↦ x (σ k))
        = ((Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1).image σ).sup'
            ⟨σ i, Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, rfl⟩⟩ x :=
          (Finset.sup'_image _ x).symm
      _ = (tailSet σ i.1).sup' ⟨σ i, mem_tailSet_iff.mpr (by simp)⟩ x :=
          Finset.sup'_congr _ (tailSet_def σ i.1).symm fun _ _ ↦ rfl
      _ = (Finset.univ.filter fun k : ι ↦ π (σ i) ≤ π k).sup' _ x :=
          Finset.sup'_congr _ (filter_contour_le_eq_tailSet hσ hlt).symm fun _ _ ↦ rfl

/-- Under `condMax` and the necessity measure of a contour `π` sorted by `σ`, `genChoquet` equals
the sum of contour increments weighted by suffix minima of `x ∘ σ`. -/
theorem genChoquet_condMax_necessityMeasure {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e)
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Monotone (π ∘ σ)) :
    let n := Fintype.card ι
    genChoquet Finset.univ condMax (necessityMeasure π) x =
      ∑ i : Fin n,
        (π (σ i) - if _ : 0 < i.1 then
          π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) *
        (Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1).inf'
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ fun k ↦ x (σ k) := by
  intro n
  rw [genChoquet_necessityMeasure (isSetMonotoneFCA_condMax Finset.univ) hπ hx hσ]
  have hsingle : ∀ k : Fin n, condMax {σ k} x = x (σ k) := fun k ↦ by
    rw [condMax_of_nonempty (Finset.singleton_nonempty (σ k)), Finset.sup'_singleton]
  simp_rw [hsingle]
  rfl

/-- Under `condMax` and the necessity measure of a contour `π` sorted by `σ`, `genChoquet` equals
the sum of contour increments weighted by minima of `x` over `{k | π (σ i) ≤ π k}`. -/
theorem genChoquet_condMax_necessityMeasure_eq_level {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e)
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Monotone (π ∘ σ)) :
    let n := Fintype.card ι
    genChoquet Finset.univ condMax (necessityMeasure π) x =
      ∑ i : Fin n,
        (π (σ i) - if _ : 0 < i.1 then
          π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) *
        (Finset.univ.filter fun k : ι ↦ π (σ i) ≤ π k).inf'
          ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ x := by
  intro n
  rw [genChoquet_condMax_necessityMeasure hπ hx hσ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hzero : (if _ : 0 < i.1 then
      π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) = π (σ i)
  · simp [hzero]
  · have hle : (if _ : 0 < i.1 then
          π (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) else 0) ≤ π (σ i) := by
      split_ifs
      · exact hσ (Fin.le_iff_val_le_val.mpr (Nat.sub_le _ 1))
      · exact hπ.nonneg _
    have hlt := lt_of_le_of_ne hle hzero
    congr 1
    calc (Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1).inf' _ (fun k ↦ x (σ k))
        = ((Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1).image σ).inf'
            ⟨σ i, Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, rfl⟩⟩ x :=
          (Finset.inf'_image _ x).symm
      _ = (tailSet σ i.1).inf' ⟨σ i, mem_tailSet_iff.mpr (by simp)⟩ x :=
          Finset.inf'_congr _ (tailSet_def σ i.1).symm fun _ _ ↦ rfl
      _ = (Finset.univ.filter fun k : ι ↦ π (σ i) ≤ π k).inf' _ x :=
          Finset.inf'_congr _ (filter_contour_le_eq_tailSet hσ hlt).symm fun _ _ ↦ rfl

end RemarkFiveFour

/-! ### Shapley Value and Total-Weight Identity -/

section Shapley

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Shapley value `φ_μ(i)` of element `i : ι` with respect to a set function `μ : Finset ι → ℝ`.
-/
noncomputable def shapleyValue (μ : Finset ι → ℝ) (i : ι) : ℝ :=
  let n := Fintype.card ι
  ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A ↦ i ∉ A),
    (((n - A.card - 1).factorial * A.card.factorial : ℕ) : ℝ) / (n.factorial : ℝ) *
      (μ (insert i A) - μ A)

/-- Definitional unfolding of `shapleyValue`. -/
theorem shapleyValue_def (μ : Finset ι → ℝ) (i : ι) :
    shapleyValue μ i =
      let n := Fintype.card ι
      ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A ↦ i ∉ A),
        (((n - A.card - 1).factorial * A.card.factorial : ℕ) : ℝ) / (n.factorial : ℝ) *
          (μ (insert i A) - μ A) := rfl

/-- Efficiency of the Shapley value: `∑ i : ι, shapleyValue μ i = μ Finset.univ - μ ∅`. -/
theorem sum_shapleyValue_eq_univ (μ : Finset ι → ℝ) :
    ∑ i : ι, shapleyValue μ i = μ Finset.univ - μ ∅ := by
  by_cases hne : IsEmpty ι
  · simp [Finset.univ_eq_empty]
  · rw [not_isEmpty_iff] at hne
    let n := Fintype.card ι
    have hn : 0 < n := Fintype.card_pos
    let w : ℕ → ℝ := fun k ↦
      (((n - k - 1).factorial * k.factorial : ℕ) : ℝ) / (n.factorial : ℝ)
    have hsplit : (∑ i : ι, shapleyValue μ i) =
        (∑ i : ι, ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ i ∉ A), w A.card * μ (insert i A)) -
        (∑ i : ι, ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ i ∉ A), w A.card * μ A) := by
      simp only [shapleyValue_def, mul_sub, Finset.sum_sub_distrib]; rfl
    have hpos_sum : (∑ i : ι, ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ i ∉ A),
        w A.card * μ (insert i A)) =
        ∑ B : Finset ι, (B.card : ℝ) * w (B.card - 1) * μ B := by
      have h1 : ∀ i : ι,
          (∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ i ∉ A), w A.card * μ (insert i A)) =
            ∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ i ∈ B), w (B.card - 1) * μ B := by
        intro i
        refine Finset.sum_bij (fun A _ ↦ insert i A) ?_ ?_ ?_ ?_
        · intro A hA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i A⟩
        · intro A₁ hA₁ A₂ hA₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
          ext e; by_cases he : e = i
          · subst he; simp [hA₁, hA₂]
          · have hmem := Finset.ext_iff.mp heq e
            simpa [Finset.mem_insert, he] using hmem
        · intro B hB
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
          exact ⟨B.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i B⟩,
            Finset.insert_erase hB⟩
        · intro A hA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
          rw [Finset.card_insert_of_notMem hA, Nat.add_sub_cancel]
      simp_rw [h1, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_assoc]
    have hneg_sum : (∑ i : ι, ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ i ∉ A),
        w A.card * μ A) = ∑ A : Finset ι, ((n - A.card : ℕ) : ℝ) * w A.card * μ A := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc,
        show (Finset.univ.filter fun i : ι ↦ i ∉ A) = Aᶜ from by ext; simp, Finset.card_compl]
    have hterm : (∑ S : Finset ι, (S.card : ℝ) * w (S.card - 1) * μ S) -
        ∑ S : Finset ι, ((n - S.card : ℕ) : ℝ) * w S.card * μ S =
        ∑ S : Finset ι,
          ((S.card : ℝ) * w (S.card - 1) - ((n - S.card : ℕ) : ℝ) * w S.card) * μ S := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ ↦ by ring
    have hcoeff : ∀ S : Finset ι, S ≠ Finset.univ → S ≠ ∅ →
        ((S.card : ℝ) * w (S.card - 1) - ((n - S.card : ℕ) : ℝ) * w S.card) * μ S = 0 := by
      intro S hSu hSe
      have hpos_S : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSe)
      have hlt_S : S.card < n := lt_of_le_of_ne (Finset.card_le_univ S)
        fun hc ↦ hSu (Finset.eq_univ_of_card S (by simpa [n] using hc))
      have h1 : (S.card : ℝ) * w (S.card - 1) =
          (((n - S.card).factorial * S.card.factorial : ℕ) : ℝ) / (n.factorial : ℝ) := by
        calc (S.card : ℝ) * w (S.card - 1)
            = (((n - S.card).factorial * (S.card * (S.card - 1).factorial) : ℕ) : ℝ) /
                (n.factorial : ℝ) := by
              dsimp only [w]
              rw [show n - (S.card - 1) - 1 = n - S.card by omega]
              push_cast; ring
          _ = (((n - S.card).factorial * S.card.factorial : ℕ) : ℝ) / (n.factorial : ℝ) := by
              rw [Nat.mul_factorial_pred hpos_S.ne']
      have h2 : ((n - S.card : ℕ) : ℝ) * w S.card =
          (((n - S.card).factorial * S.card.factorial : ℕ) : ℝ) / (n.factorial : ℝ) := by
        have hsub : 0 < n - S.card := by omega
        calc ((n - S.card : ℕ) : ℝ) * w S.card
            = ((((n - S.card) * (n - S.card - 1).factorial) * S.card.factorial : ℕ) : ℝ) /
                (n.factorial : ℝ) := by
              dsimp only [w]; push_cast; ring
          _ = (((n - S.card).factorial * S.card.factorial : ℕ) : ℝ) / (n.factorial : ℝ) := by
              rw [Nat.mul_factorial_pred hsub.ne']
      rw [h1, h2, sub_self, zero_mul]
    have hfac_n : (n : ℝ) * (((n - 1).factorial : ℝ) / (n.factorial : ℝ)) = 1 := by
      have hne0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      calc (n : ℝ) * (((n - 1).factorial : ℝ) / (n.factorial : ℝ))
          = ((n * (n - 1).factorial : ℕ) : ℝ) / (n.factorial : ℝ) := by push_cast; ring
        _ = (n.factorial : ℝ) / (n.factorial : ℝ) := by rw [Nat.mul_factorial_pred hn.ne']
        _ = 1 := div_self hne0
    have huniv : (((Finset.univ : Finset ι).card : ℝ) * w ((Finset.univ : Finset ι).card - 1) -
        ((n - (Finset.univ : Finset ι).card : ℕ) : ℝ) * w (Finset.univ : Finset ι).card) *
          μ Finset.univ = μ Finset.univ := by
      rw [Finset.card_univ, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
      have hw : (n : ℝ) * w (n - 1) = 1 := by
        dsimp only [w]
        rw [show n - (n - 1) - 1 = 0 by omega, Nat.factorial_zero, one_mul, hfac_n]
      rw [hw, one_mul]
    have hempty : (((∅ : Finset ι).card : ℝ) * w ((∅ : Finset ι).card - 1) -
        ((n - (∅ : Finset ι).card : ℕ) : ℝ) * w (∅ : Finset ι).card) * μ ∅ = -μ ∅ := by
      rw [Finset.card_empty, Nat.cast_zero, zero_mul, zero_sub, Nat.sub_zero]
      have hw : (n : ℝ) * w 0 = 1 := by
        dsimp only [w]; rw [Nat.sub_zero, Nat.factorial_zero, mul_one, hfac_n]
      rw [hw, neg_one_mul]
    rw [hsplit, hpos_sum, hneg_sum, hterm,
      Finset.sum_eq_add_of_mem Finset.univ ∅ (Finset.mem_univ _) (Finset.mem_univ _)
        Finset.univ_nonempty.ne_empty (fun S _ h ↦ hcoeff S h.1 h.2),
      huniv, hempty, sub_eq_add_neg]

/-- For a capacity `μ` on `Finset.univ`, the Shapley values sum to `1`. -/
theorem sum_shapleyValue_eq_one {μ : Finset ι → ℝ} (hμ : IsCapacity Finset.univ μ) :
    ∑ i : ι, shapleyValue μ i = 1 := by
  rw [sum_shapleyValue_eq_univ, hμ.2, hμ.1.map_empty, sub_zero]

end Shapley

end Papers.arxiv_2306_12889
