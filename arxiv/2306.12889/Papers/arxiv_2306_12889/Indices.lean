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
# Index Maps, Permutation Formulas, and Indexed Generalized Survival Function

This module develops the prefix-minimum index maps `idxMap` and `invIdxMap` induced by the
complement permutation `compPerm`, the minimization-free step-function decompositions of `gsf`,
their simplification when `compPerm` is antitone, the indexed generalized survival function
`gsfIdx`, the range duality between `idxMap` and `invIdxMap`, and the iterative prefix-minimum
loop recurrences `runMinLoop` computing `gsf`.

## Main declarations

- `idxMap`, `invIdxMap`: index prefix-minimum maps `i(k) = min_{t ≤ k} (t)` and
  `j(k) = min_{t ≤ k} ⟨t⟩`.
- `prefixMinReal_eq_mu_idxMap`, `gsf_eq_sum_idxMap`: index-based evaluation and step-function
  decomposition of `gsf` via `idxMap`.
- `prefixMinReal_eq_agg_invIdxMap`, `prefixMinLe_eq_agg_invIdxMap`,
  `prefixMinLt_eq_agg_invIdxMap`, `gsf_eq_sum_invIdxMap`: index-based evaluation and
  step-function decomposition of `gsf` via `invIdxMap`.
- `antitone_perm_fin_iff`, `idxMap_eq_perm_of_antitone`, `gsf_eq_sum_rev_E`,
  `gsf_eq_sum_rev_F`: simplification when `compPerm` is antitone.
- `gsfIdx`, `gsfIdx_eq_sum_idxMap`, `gsfIdx_eq_sum_invIdxMap`: indexed generalized survival
  function and its dual decompositions.
- `min_preimage_invIdxMap_eq_idxMap`, `min_preimage_idxMap_eq_invIdxMap`,
  `gsfIdx_eq_sInf_perm`, `gsfIdx_eq_sInf_perm_symm`: range duality and infimum formulas.
- `runMinLoop`, `gsf_eq_algFromIdxMap`, `gsf_eq_algFromInvIdxMap`: iterative prefix-minimum
  loop recurrence and correctness of the resulting `gsf` formulas.

## Source correspondence

Formalizes Section 4 (`\label{druhy_sposob}`, Lemma 4.2 `\label{vl_i}`,
Corollary 4.3 `\label{application_i}`, Remark 4.4 `\label{nerastucost_i_j}`, Lemma 4.5
`\label{vl_j}`, Corollary 4.6 `\label{application_j}`, Corollary 4.7
`\label{dosledok_formuly_bez_i_a_j}`, Section 4.2 `\eqref{index_formula_1}`,
`\eqref{index_formula_2}`, Algorithms 1–2 `\label{alg_GSF_from_i}`,
and Remarks 4.9–4.10) of `arXiv:2306.12889`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2306_12889

/-! ### Prefix-Minimum Index Maps `idxMap` (`i`) and `invIdxMap` (`j`) -/

section IndexMaps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Index prefix-minimum map `i(k) = min_{t ≤ k} (t)` where `(·) = compPerm E_ F_`. -/
def idxMap {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (k : Fin κ) : Fin κ :=
  ((Finset.univ.filter fun t : Fin κ ↦ t ≤ k).image (compPerm E_ F_)).min'
    ⟨compPerm E_ F_ k, Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩⟩

/-- Definitional unfolding of `idxMap`. -/
theorem idxMap_def {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (k : Fin κ) :
    idxMap E_ F_ k =
      ((Finset.univ.filter fun t : Fin κ ↦ t ≤ k).image (compPerm E_ F_)).min'
        ⟨compPerm E_ F_ k, Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩⟩ := rfl

/-- Any `t ≤ k` satisfies `idxMap E_ F_ k ≤ compPerm E_ F_ t`. -/
theorem idxMap_le_of_le {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {t k : Fin κ} (ht : t ≤ k) :
    idxMap E_ F_ k ≤ compPerm E_ F_ t :=
  Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, rfl⟩)

/-- Lower-bound characterization of `idxMap`. -/
theorem le_idxMap_iff {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {k m : Fin κ} :
    m ≤ idxMap E_ F_ k ↔ ∀ t : Fin κ, t ≤ k → m ≤ compPerm E_ F_ t := by
  constructor
  · intro hm t ht
    exact hm.trans (idxMap_le_of_le E_ F_ ht)
  · intro h
    rw [idxMap_def]
    refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    exact h t (Finset.mem_filter.mp ht).2

/-- `idxMap E_ F_ k` is attained by `compPerm E_ F_ t` for some `t ≤ k`. -/
theorem exists_le_eq_idxMap {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (k : Fin κ) :
    ∃ t : Fin κ, t ≤ k ∧ idxMap E_ F_ k = compPerm E_ F_ t := by
  let s : Finset (Fin κ) := (Finset.univ.filter fun t : Fin κ ↦ t ≤ k).image (compPerm E_ F_)
  have hs : s.Nonempty := ⟨compPerm E_ F_ k, Finset.mem_image.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩⟩
  obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  rw [Finset.mem_filter] at ht
  exact ⟨t, ht.2, heq.symm⟩

/-- Pointwise upper bound `idxMap E_ F_ k ≤ compPerm E_ F_ k`. -/
theorem idxMap_le_perm {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (k : Fin κ) :
    idxMap E_ F_ k ≤ compPerm E_ F_ k :=
  idxMap_le_of_le E_ F_ le_rfl

/-- `idxMap E_ F_` is antitone. -/
theorem antitone_idxMap {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    Antitone (idxMap E_ F_) := by
  intro a b hab
  exact (le_idxMap_iff E_ F_).mpr fun t ht ↦ idxMap_le_of_le E_ F_ (ht.trans hab)

/-- At `0`, `idxMap E_ F_ 0 = compPerm E_ F_ 0`. -/
@[simp, grind =]
theorem idxMap_zero {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    idxMap E_ F_ 0 = compPerm E_ F_ 0 := by
  refine le_antisymm (idxMap_le_perm E_ F_ 0) ?_
  exact (le_idxMap_iff E_ F_).mpr fun t ht ↦ by
    have ht0 : t = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp ht))
    rw [ht0]

/-- At the last index `κ - 1`, `idxMap E_ F_` reaches `0`. -/
@[simp, grind =]
theorem idxMap_last {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    idxMap E_ F_ ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ = 0 := by
  refine le_antisymm ?_ (Fin.zero_le _)
  let t0 : Fin κ := (compPerm E_ F_).symm 0
  have ht0 : t0 ≤ ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ := by
    rw [Fin.le_iff_val_le_val]
    exact Nat.le_pred_of_lt t0.2
  have hle := idxMap_le_of_le E_ F_ ht0
  simpa [t0] using hle

/-- Recurrence step `idxMap E_ F_ k.succ = min (idxMap E_ F_ k.castSucc) (compPerm E_ F_ k.succ)`.
-/
theorem idxMap_succ {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin (κ + 1) ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin (κ + 1) ≃ {F : Finset ι // F ∈ complCollection ℰ}) (k : Fin κ) :
    idxMap E_ F_ k.succ = min (idxMap E_ F_ k.castSucc) (compPerm E_ F_ k.succ) := by
  refine le_antisymm ?_ ?_
  · exact le_min (antitone_idxMap E_ F_ k.castSucc_le_succ) (idxMap_le_perm E_ F_ k.succ)
  · rw [le_idxMap_iff]
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact min_le_right _ _
    · have hle : t ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hlt)
      exact (min_le_left _ _).trans (idxMap_le_of_le E_ F_ hle)

/-- Dual index prefix-minimum map `j(k) = min_{t ≤ k} ⟨t⟩` where `⟨·⟩ = (compPerm E_ F_).symm`. -/
def invIdxMap {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (k : Fin κ) : Fin κ :=
  ((Finset.univ.filter fun t : Fin κ ↦ t ≤ k).image (compPerm E_ F_).symm).min'
    ⟨(compPerm E_ F_).symm k, Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩⟩

/-- Definitional unfolding of `invIdxMap`. -/
theorem invIdxMap_def {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (k : Fin κ) :
    invIdxMap E_ F_ k =
      ((Finset.univ.filter fun t : Fin κ ↦ t ≤ k).image (compPerm E_ F_).symm).min'
        ⟨(compPerm E_ F_).symm k, Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩⟩ := rfl

/-- Any `t ≤ k` satisfies `invIdxMap E_ F_ k ≤ (compPerm E_ F_).symm t`. -/
theorem invIdxMap_le_of_le {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {t k : Fin κ} (ht : t ≤ k) :
    invIdxMap E_ F_ k ≤ (compPerm E_ F_).symm t :=
  Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, rfl⟩)

/-- Lower-bound characterization of `invIdxMap`. -/
theorem le_invIdxMap_iff {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {k m : Fin κ} :
    m ≤ invIdxMap E_ F_ k ↔ ∀ t : Fin κ, t ≤ k → m ≤ (compPerm E_ F_).symm t := by
  constructor
  · intro hm t ht
    exact hm.trans (invIdxMap_le_of_le E_ F_ ht)
  · intro h
    rw [invIdxMap_def]
    refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    exact h t (Finset.mem_filter.mp ht).2

/-- `invIdxMap E_ F_ k` is attained by `(compPerm E_ F_).symm t` for some `t ≤ k`. -/
theorem exists_le_eq_invIdxMap {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (k : Fin κ) :
    ∃ t : Fin κ, t ≤ k ∧ invIdxMap E_ F_ k = (compPerm E_ F_).symm t := by
  let s : Finset (Fin κ) :=
    (Finset.univ.filter fun t : Fin κ ↦ t ≤ k).image (compPerm E_ F_).symm
  have hs : s.Nonempty := ⟨(compPerm E_ F_).symm k, Finset.mem_image.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩⟩
  obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  rw [Finset.mem_filter] at ht
  exact ⟨t, ht.2, heq.symm⟩

/-- Pointwise upper bound `invIdxMap E_ F_ k ≤ (compPerm E_ F_).symm k`. -/
theorem invIdxMap_le_perm_symm {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (k : Fin κ) :
    invIdxMap E_ F_ k ≤ (compPerm E_ F_).symm k :=
  invIdxMap_le_of_le E_ F_ le_rfl

/-- `invIdxMap E_ F_` is antitone. -/
theorem antitone_invIdxMap {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    Antitone (invIdxMap E_ F_) := by
  intro a b hab
  exact (le_invIdxMap_iff E_ F_).mpr fun t ht ↦ invIdxMap_le_of_le E_ F_ (ht.trans hab)

/-- At `0`, `invIdxMap E_ F_ 0 = (compPerm E_ F_).symm 0`. -/
@[simp, grind =]
theorem invIdxMap_zero {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    invIdxMap E_ F_ 0 = (compPerm E_ F_).symm 0 := by
  refine le_antisymm (invIdxMap_le_perm_symm E_ F_ 0) ?_
  exact (le_invIdxMap_iff E_ F_).mpr fun t ht ↦ by
    have ht0 : t = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp ht))
    rw [ht0]

/-- At the last index `κ - 1`, `invIdxMap E_ F_` reaches `0`. -/
@[simp, grind =]
theorem invIdxMap_last {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    invIdxMap E_ F_ ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ = 0 := by
  refine le_antisymm ?_ (Fin.zero_le _)
  let t0 : Fin κ := compPerm E_ F_ 0
  have ht0 : t0 ≤ ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ := by
    rw [Fin.le_iff_val_le_val]
    exact Nat.le_pred_of_lt t0.2
  have hle := invIdxMap_le_of_le E_ F_ ht0
  simpa [t0] using hle

/-- Recurrence step
`invIdxMap E_ F_ k.succ = min (invIdxMap E_ F_ k.castSucc) ((compPerm E_ F_).symm k.succ)`. -/
theorem invIdxMap_succ {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin (κ + 1) ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin (κ + 1) ≃ {F : Finset ι // F ∈ complCollection ℰ}) (k : Fin κ) :
    invIdxMap E_ F_ k.succ =
      min (invIdxMap E_ F_ k.castSucc) ((compPerm E_ F_).symm k.succ) := by
  refine le_antisymm ?_ ?_
  · exact le_min (antitone_invIdxMap E_ F_ k.castSucc_le_succ) (invIdxMap_le_perm_symm E_ F_ k.succ)
  · rw [le_invIdxMap_iff]
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact min_le_right _ _
    · have hle : t ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hlt)
      exact (min_le_left _ _).trans (invIdxMap_le_of_le E_ F_ hle)

end IndexMaps

/-! ### Index-Based Formulas for `gsf` -/

section IndexFormulas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Along a nondecreasing measure enumeration `F_`, `prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i`
equals `μ (F_ (idxMap E_ F_ i)).1`. -/
theorem prefixMinReal_eq_mu_idxMap {ℰ : Finset (Finset ι)} {μ : Finset ι → ℝ} {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) (i : Fin κ) :
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i = μ (F_ (idxMap E_ F_ i)).1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht, heq⟩ := exists_le_eq_idxMap E_ F_ i
    rw [heq, val_F_compPerm E_ F_ t]
    exact prefixMinReal_le _ ht
  · rw [le_prefixMinReal_iff]
    intro k hk
    rw [mu_compl_E_eq μ E_ F_ k]
    exact hF_ (idxMap_le_of_le E_ F_ hk)

/-- Minimization-free step-function decomposition of `gsf` via `idxMap` along nondecreasing
enumerations `E_` and `F_` for `x ≥ 0` and `α ≥ 0`. -/
theorem gsf_eq_sum_idxMap {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {μ : Finset ι → ℝ} {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_) {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ i : Fin κ, μ (F_ (idxMap E_ F_ i)).1 *
      (halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) i.1)
        (seqWithTop (fun k ↦ A (E_ k).1 x) (i.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) α := by
  rw [gsf_eq_sum_prefixMin hℰ hA μ hx hE_ hα]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prefixMinReal_eq_mu_idxMap hF_ i]

/-- Along a nondecreasing set enumeration `E_`, `prefixMinReal (fun k ↦ A (F_ k).1ᶜ x) j` equals
`A (E_ (invIdxMap E_ F_ j)).1 x`. -/
theorem prefixMinReal_eq_agg_invIdxMap {ℰ : Finset (Finset ι)}
    {A : Finset ι → (ι → ℝ) → ℝ} {x : ι → ℝ} {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    prefixMinReal (fun k ↦ A (F_ k).1ᶜ x) j = A (E_ (invIdxMap E_ F_ j)).1 x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht, heq⟩ := exists_le_eq_invIdxMap E_ F_ j
    rw [heq, val_E_compPerm_symm E_ F_ t]
    exact prefixMinReal_le _ ht
  · rw [le_prefixMinReal_iff]
    intro k hk
    rw [agg_compl_F_eq A x E_ F_ k]
    exact hE_ (invIdxMap_le_of_le E_ F_ hk)

/-- Along a nondecreasing set enumeration `E_`, `prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) j.1` equals
`(A (E_ (invIdxMap E_ F_ j)).1 x : WithTop ℝ)`. -/
theorem prefixMinLe_eq_agg_invIdxMap {ℰ : Finset (Finset ι)}
    {A : Finset ι → (ι → ℝ) → ℝ} {x : ι → ℝ} {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) j.1 = (A (E_ (invIdxMap E_ F_ j)).1 x : WithTop ℝ) := by
  rw [← coe_prefixMinReal_eq_prefixMinLe, prefixMinReal_eq_agg_invIdxMap hE_ F_ j]

/-- Along a nondecreasing set enumeration `E_`, `prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) j.1`
evaluates to `A (E_ (invIdxMap E_ F_ ⟨j.1 - 1, _⟩)).1 x` for `j.1 > 0` and `⊤` at `0`. -/
theorem prefixMinLt_eq_agg_invIdxMap {ℰ : Finset (Finset ι)}
    {A : Finset ι → (ι → ℝ) → ℝ} {x : ι → ℝ} {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) j.1 =
      if _h : 0 < j.1 then
        (A (E_ (invIdxMap E_ F_ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩)).1 x :
          WithTop ℝ)
      else ⊤ := by
  split_ifs with hj
  · have hj_eq : j.1 = (j.1 - 1) + 1 := (Nat.sub_add_cancel hj).symm
    conv_lhs => rw [hj_eq, prefixMinLt_succ]
    exact prefixMinLe_eq_agg_invIdxMap hE_ F_ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
  · have hj0 : j.1 = 0 := Nat.eq_zero_of_not_pos hj
    rw [hj0, prefixMinLt_zero]

/-- Minimization-free step-function decomposition of `gsf` via `invIdxMap` along nondecreasing
enumerations `E_` and `F_` for `x ≥ 0` and `α ≥ 0`. -/
theorem gsf_eq_sum_invIdxMap {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ j : Fin κ, μ (F_ j).1 *
      (halfOpen (A (E_ (invIdxMap E_ F_ j)).1 x : WithTop ℝ)
        (if _h : 0 < j.1 then
          (A (E_ (invIdxMap E_ F_ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩)).1 x :
            WithTop ℝ)
        else ⊤)).indicator (fun _ ↦ (1 : ℝ)) α := by
  rw [gsf_eq_sum_meas hℰ hA μ hx hF_ hα]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prefixMinLe_eq_agg_invIdxMap hE_ F_ j, prefixMinLt_eq_agg_invIdxMap hE_ F_ j]

/-- An antitone permutation of `Fin κ` must be order-reversal `i ↦ κ - 1 - i`. -/
theorem antitone_perm_fin_iff {κ : ℕ} (π : Equiv.Perm (Fin κ)) :
    Antitone π ↔ ∀ i : Fin κ, (π i).1 = κ - 1 - i.1 := by
  constructor
  · intro hπ i
    have hstrict : StrictAnti π := hπ.strictAnti_of_injective π.injective
    have himg_lt : (Finset.univ.filter fun k : Fin κ ↦ k < i).image π ⊆
        Finset.univ.filter fun m : Fin κ ↦ π i < m := by
      intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, hstrict hk.2⟩
    have hcard_gt : i.1 ≤ κ - 1 - (π i).1 := by
      have hc := Finset.card_le_card himg_lt
      rw [Finset.card_image_of_injective _ π.injective] at hc
      have h1 : (Finset.univ.filter fun k : Fin κ ↦ k < i).card = i.1 := by
        rw [show (Finset.univ.filter fun k : Fin κ ↦ k < i) = Finset.Iio i from by ext; simp]
        exact Fin.card_Iio i
      have h2 : (Finset.univ.filter fun m : Fin κ ↦ π i < m).card = κ - 1 - (π i).1 := by
        rw [show (Finset.univ.filter fun m : Fin κ ↦ π i < m) = Finset.Ioi (π i) from by
          ext; simp]
        exact Fin.card_Ioi (π i)
      omega
    have himg_gt : (Finset.univ.filter fun k : Fin κ ↦ i < k).image π ⊆
        Finset.univ.filter fun m : Fin κ ↦ m < π i := by
      intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, hstrict hk.2⟩
    have hcard_lt : κ - 1 - i.1 ≤ (π i).1 := by
      have hc := Finset.card_le_card himg_gt
      rw [Finset.card_image_of_injective _ π.injective] at hc
      have h1 : (Finset.univ.filter fun k : Fin κ ↦ i < k).card = κ - 1 - i.1 := by
        rw [show (Finset.univ.filter fun k : Fin κ ↦ i < k) = Finset.Ioi i from by ext; simp]
        exact Fin.card_Ioi i
      have h2 : (Finset.univ.filter fun m : Fin κ ↦ m < π i).card = (π i).1 := by
        rw [show (Finset.univ.filter fun m : Fin κ ↦ m < π i) = Finset.Iio (π i) from by
          ext; simp]
        exact Fin.card_Iio (π i)
      omega
    have hi2 := i.2
    have hpi2 := (π i).2
    omega
  · intro h a b hab
    rw [Fin.le_iff_val_le_val, h a, h b]
    omega

/-- When `compPerm E_ F_` is antitone, `idxMap` agrees with `compPerm`, and `invIdxMap` agrees
with `(compPerm E_ F_).symm`. -/
theorem idxMap_eq_perm_of_antitone {ℰ : Finset (Finset ι)} {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hanti : Antitone (compPerm E_ F_)) :
    idxMap E_ F_ = compPerm E_ F_ ∧ invIdxMap E_ F_ = (compPerm E_ F_).symm ∧
      (compPerm E_ F_).symm = compPerm E_ F_ := by
  have hval := (antitone_perm_fin_iff (compPerm E_ F_)).mp hanti
  have hsymm : (compPerm E_ F_).symm = compPerm E_ F_ := by
    ext i
    have h_eq : compPerm E_ F_ ((compPerm E_ F_).symm i) = compPerm E_ F_ (compPerm E_ F_ i) := by
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      rw [hval, hval]
      have hi2 := i.2
      omega
    exact congrArg Fin.val ((compPerm E_ F_).injective h_eq)
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_, hsymm⟩
  · refine le_antisymm (idxMap_le_perm E_ F_ i) ?_
    exact (le_idxMap_iff E_ F_).mpr fun t ht ↦ hanti ht
  · refine le_antisymm (invIdxMap_le_perm_symm E_ F_ j) ?_
    exact (le_invIdxMap_iff E_ F_).mpr fun t ht ↦ by
      rw [hsymm]
      exact hanti ht

/-- When `compPerm E_ F_` is antitone, `gsf` decomposes along `E_` with reversed measure weights
`μ (F_ ⟨κ - 1 - i.1, _⟩).1` without `idxMap`. -/
theorem gsf_eq_sum_rev_E {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {μ : Finset ι → ℝ} {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_) {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) (hanti : Antitone (compPerm E_ F_)) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ i : Fin κ,
      μ (F_ ⟨κ - 1 - i.1, Nat.sub_lt_left_of_lt_add (Nat.le_pred_of_lt i.2) (by omega)⟩).1 *
        (halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) i.1)
          (seqWithTop (fun k ↦ A (E_ k).1 x) (i.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) α := by
  have hval := (antitone_perm_fin_iff (compPerm E_ F_)).mp hanti
  have ⟨hi, _, _⟩ := idxMap_eq_perm_of_antitone hanti
  rw [gsf_eq_sum_idxMap hℰ hA hx hE_ hF_ hα]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : idxMap E_ F_ i =
      ⟨κ - 1 - i.1, Nat.sub_lt_left_of_lt_add (Nat.le_pred_of_lt i.2) (by omega)⟩ := by
    rw [hi]; exact Fin.ext (hval i)
  rw [heq]

/-- When `compPerm E_ F_` is antitone, `gsf` decomposes along `F_` over reversed intervals
`[A(x | E_{κ - 1 - j}), A(x | E_{κ - j}))` without `invIdxMap`. -/
theorem gsf_eq_sum_rev_F {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_) {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) (hanti : Antitone (compPerm E_ F_)) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ j : Fin κ, μ (F_ j).1 *
      (halfOpen
        (seqWithTop (fun k ↦ A (E_ k).1 x) (κ - 1 - j.1))
        (seqWithTop (fun k ↦ A (E_ k).1 x) (κ - j.1))).indicator (fun _ ↦ (1 : ℝ)) α := by
  have hval := (antitone_perm_fin_iff (compPerm E_ F_)).mp hanti
  have ⟨_, hj, hsymm⟩ := idxMap_eq_perm_of_antitone hanti
  rw [gsf_eq_sum_invIdxMap hℰ hA μ hx hE_ hF_ hα]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_eq : (invIdxMap E_ F_ j).1 = κ - 1 - j.1 := by
    rw [hj, hsymm]; exact hval j
  have hleft : (A (E_ (invIdxMap E_ F_ j)).1 x : WithTop ℝ) =
      seqWithTop (fun k ↦ A (E_ k).1 x) (κ - 1 - j.1) := by
    have hlt : κ - 1 - j.1 < κ := by omega
    have hfin : invIdxMap E_ F_ j = ⟨κ - 1 - j.1, hlt⟩ := Fin.ext hj_eq
    rw [hfin]
    exact (seqWithTop_fin (fun k ↦ A (E_ k).1 x) ⟨κ - 1 - j.1, hlt⟩).symm
  have hright : (if _h : 0 < j.1 then
      (A (E_ (invIdxMap E_ F_ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩)).1 x :
        WithTop ℝ) else ⊤) = seqWithTop (fun k ↦ A (E_ k).1 x) (κ - j.1) := by
    split_ifs with hj0
    · have hlt : κ - j.1 < κ := by omega
      have hfin : invIdxMap E_ F_ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ =
          ⟨κ - j.1, hlt⟩ := by
        apply Fin.ext
        rw [hj, hsymm, hval]
        dsimp only
        omega
      rw [hfin]
      exact (seqWithTop_fin (fun k ↦ A (E_ k).1 x) ⟨κ - j.1, hlt⟩).symm
    · have hj_z : j.1 = 0 := Nat.eq_zero_of_not_pos hj0
      rw [hj_z, Nat.sub_zero, seqWithTop_of_le _ le_rfl]
  rw [hleft, hright]

end IndexFormulas

/-! ### Indexed Generalized Survival Function `gsfIdx` and Duality -/

section IndexedGSF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Indexed generalized survival function evaluating `(idxMap E_ F_ ⟨⌊β⌋₊, _⟩).1` when
`⌊β⌋₊ < κ - 1` and `(idxMap E_ F_ ⟨κ - 1, _⟩).1` otherwise. -/
noncomputable def gsfIdx {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (β : ℝ) : ℝ :=
  if h : ⌊β⌋₊ < κ - 1 then
    ((idxMap E_ F_ ⟨⌊β⌋₊, lt_of_lt_of_le h (Nat.sub_le _ _)⟩).1 : ℝ)
  else
    ((idxMap E_ F_ ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩).1 : ℝ)

/-- Definitional unfolding of `gsfIdx`. -/
theorem gsfIdx_def {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (β : ℝ) :
    gsfIdx E_ F_ β =
      if h : ⌊β⌋₊ < κ - 1 then
        ((idxMap E_ F_ ⟨⌊β⌋₊, lt_of_lt_of_le h (Nat.sub_le _ _)⟩).1 : ℝ)
      else
        ((idxMap E_ F_ ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩).1 : ℝ) := rfl

/-- For `β ≥ 0`, `gsfIdx E_ F_ β` decomposes as the sum of `(idxMap E_ F_ i).1` weighted by the
unit half-open indicators `[i, i + 1)` over `0 ≤ i < κ - 1`. -/
theorem gsfIdx_eq_sum_idxMap {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {β : ℝ} (hβ : 0 ≤ β) :
    gsfIdx E_ F_ β = ∑ i : Fin (κ - 1),
      ((idxMap E_ F_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 : ℝ) *
        (halfOpen ((i.1 : ℝ) : WithTop ℝ) (((i.1 + 1 : ℕ) : ℝ) : WithTop ℝ)).indicator
          (fun _ ↦ (1 : ℝ)) β := by
  by_cases hlt : ⌊β⌋₊ < κ - 1
  · let i₀ : Fin (κ - 1) := ⟨⌊β⌋₊, hlt⟩
    have hi₀_mem :
        β ∈ halfOpen ((i₀.1 : ℝ) : WithTop ℝ) (((i₀.1 + 1 : ℕ) : ℝ) : WithTop ℝ) := by
      rw [halfOpen_coe_coe]
      exact ⟨Nat.floor_le hβ, by push_cast; exact Nat.lt_floor_add_one β⟩
    rw [gsfIdx_def]
    simp only [hlt, ↓reduceDIte]
    symm
    rw [Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hi₀_mem, mul_one]
    · intro j _ hjne
      have hnot : β ∉ halfOpen ((j.1 : ℝ) : WithTop ℝ) (((j.1 + 1 : ℕ) : ℝ) : WithTop ℝ) := by
        rw [halfOpen_coe_coe]
        intro ⟨h1, h2⟩
        apply hjne
        ext
        exact ((Nat.floor_eq_iff hβ).mpr ⟨h1, by exact_mod_cast h2⟩).symm
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  · rw [gsfIdx_def]
    simp only [hlt, ↓reduceDIte, idxMap_last]
    symm
    rw [Finset.sum_eq_zero]
    · simp
    · intro i _
      have hge : ((κ - 1 : ℕ) : ℝ) ≤ β := by
        have hge_nat : κ - 1 ≤ ⌊β⌋₊ := not_lt.mp hlt
        exact le_trans (by exact_mod_cast hge_nat) (Nat.floor_le hβ)
      have hnot : β ∉ halfOpen ((i.1 : ℝ) : WithTop ℝ) (((i.1 + 1 : ℕ) : ℝ) : WithTop ℝ) := by
        rw [halfOpen_coe_coe]
        intro ⟨_, h2⟩
        have hi1 : ((i.1 + 1 : ℕ) : ℝ) ≤ ((κ - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show i.1 + 1 ≤ κ - 1 from i.2)
        linarith
      rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Dual step-function decomposition of `gsfIdx E_ F_ β` for `β ≥ 0` over the half-open intervals
`[invIdxMap E_ F_ (j + 1), invIdxMap E_ F_ j)` weighted by `j + 1`. -/
theorem gsfIdx_eq_sum_invIdxMap {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {β : ℝ} (hβ : 0 ≤ β) :
    gsfIdx E_ F_ β = ∑ j : Fin (κ - 1), ((j.1 + 1 : ℕ) : ℝ) *
      (halfOpen
        (((invIdxMap E_ F_ ⟨j.1 + 1, by have := j.2; omega⟩).1 : ℝ) : WithTop ℝ)
        (((invIdxMap E_ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1 : ℝ) :
          WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) β := by
  rw [gsfIdx_eq_sum_idxMap E_ F_ hβ]
  rcases Nat.eq_zero_or_pos (κ - 1) with h0 | hpos
  · have hκ1 : κ = 1 := by have := NeZero.pos κ; omega
    subst hκ1
    simp
  · by_cases hlt : ⌊β⌋₊ < κ - 1
    · let i₀ : Fin (κ - 1) := ⟨⌊β⌋₊, hlt⟩
      have hi₀_mem :
          β ∈ halfOpen ((i₀.1 : ℝ) : WithTop ℝ) (((i₀.1 + 1 : ℕ) : ℝ) : WithTop ℝ) := by
        rw [halfOpen_coe_coe]
        exact ⟨Nat.floor_le hβ, by push_cast; exact Nat.lt_floor_add_one β⟩
      let m := idxMap E_ F_ ⟨i₀.1, lt_of_lt_of_le i₀.2 (Nat.sub_le _ _)⟩
      have hL : (∑ i : Fin (κ - 1),
          ((idxMap E_ F_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 : ℝ) *
            (halfOpen ((i.1 : ℝ) : WithTop ℝ) (((i.1 + 1 : ℕ) : ℝ) : WithTop ℝ)).indicator
              (fun _ ↦ (1 : ℝ)) β) = (m.1 : ℝ) := by
        rw [Finset.sum_eq_single i₀]
        · rw [Set.indicator_of_mem hi₀_mem, mul_one]
        · intro j _ hjne
          have hnot :
              β ∉ halfOpen ((j.1 : ℝ) : WithTop ℝ) (((j.1 + 1 : ℕ) : ℝ) : WithTop ℝ) := by
            rw [halfOpen_coe_coe]
            intro ⟨h1, h2⟩
            apply hjne
            ext
            exact ((Nat.floor_eq_iff hβ).mpr ⟨h1, by exact_mod_cast h2⟩).symm
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      rw [hL]
      obtain ⟨t₀, ht₀_le, hm_eq⟩ :=
        exists_le_eq_idxMap E_ F_ ⟨i₀.1, lt_of_lt_of_le i₀.2 (Nat.sub_le _ _)⟩
      have ht₀_val : t₀.1 ≤ i₀.1 := Fin.le_iff_val_le_val.mp ht₀_le
      have hsymm_m : ((compPerm E_ F_).symm m).1 ≤ i₀.1 := by
        have hm_eq' : m = compPerm E_ F_ t₀ := hm_eq
        rw [hm_eq', Equiv.symm_apply_apply]
        exact ht₀_val
      have hinv_m : (invIdxMap E_ F_ m).1 ≤ i₀.1 :=
        (Fin.le_iff_val_le_val.mp (invIdxMap_le_perm_symm E_ F_ m)).trans hsymm_m
      rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
      · symm
        rw [hm0, Nat.cast_zero, Finset.sum_eq_zero]
        intro j _
        have hj_ge_m : m ≤ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ := by
          rw [Fin.le_iff_val_le_val, hm0]; exact Nat.zero_le _
        have hlt_right : (invIdxMap E_ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1 ≤
            i₀.1 :=
          (Fin.le_iff_val_le_val.mp (antitone_invIdxMap E_ F_ hj_ge_m)).trans hinv_m
        have hnot : β ∉ halfOpen
            (((invIdxMap E_ F_ ⟨j.1 + 1, by have := j.2; omega⟩).1 : ℝ) : WithTop ℝ)
            (((invIdxMap E_ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1 : ℝ) :
              WithTop ℝ) := by
          rw [halfOpen_coe_coe]
          intro ⟨_, h2⟩
          have : ((invIdxMap E_ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1 : ℝ) ≤
              (i₀.1 : ℝ) := by exact_mod_cast hlt_right
          have hi₀1 : (i₀.1 : ℝ) ≤ β := Nat.floor_le hβ
          linarith
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · let j₀ : Fin (κ - 1) := ⟨m.1 - 1, by have := m.2; omega⟩
        have hj₀_succ : (⟨j₀.1 + 1, by have := j₀.2; omega⟩ : Fin κ) = m := by
          ext; dsimp [j₀]; omega
        have hj₀_lt : i₀.1 < (invIdxMap E_ F_ ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩).1 := by
          by_contra hle
          rw [not_lt] at hle
          obtain ⟨s, hs_le, hs_eq⟩ :=
            exists_le_eq_invIdxMap E_ F_ ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩
          have hs_le_i₀ : ((compPerm E_ F_).symm s).1 ≤ i₀.1 := by
            have hval := congrArg Fin.val hs_eq
            omega
          let t' := (compPerm E_ F_).symm s
          have ht'_le : t' ≤ ⟨i₀.1, lt_of_lt_of_le i₀.2 (Nat.sub_le _ _)⟩ :=
            Fin.le_iff_val_le_val.mpr hs_le_i₀
          have hm_le_s : m ≤ s := by
            have := idxMap_le_of_le E_ F_ ht'_le
            simpa [m, t'] using this
          have hs_val : s.1 ≤ j₀.1 := Fin.le_iff_val_le_val.mp hs_le
          have hm_val : m.1 ≤ s.1 := Fin.le_iff_val_le_val.mp hm_le_s
          dsimp [j₀] at hs_val
          omega
        have hj₀_mem : β ∈ halfOpen
            (((invIdxMap E_ F_ ⟨j₀.1 + 1, by have := j₀.2; omega⟩).1 : ℝ) : WithTop ℝ)
            (((invIdxMap E_ F_ ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩).1 : ℝ) :
              WithTop ℝ) := by
          rw [halfOpen_coe_coe, hj₀_succ]
          refine ⟨le_trans (by exact_mod_cast hinv_m) (Nat.floor_le hβ), ?_⟩
          have hlt1 : β < ((i₀.1 + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one β
          have hle2 : ((i₀.1 + 1 : ℕ) : ℝ) ≤
              ((invIdxMap E_ F_ ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩).1 : ℝ) := by
            exact_mod_cast hj₀_lt
          exact lt_of_lt_of_le hlt1 hle2
        symm
        rw [Finset.sum_eq_single j₀]
        · rw [Set.indicator_of_mem hj₀_mem, mul_one]
          have hsub : j₀.1 + 1 = m.1 := by dsimp [j₀]; omega
          rw [hsub]
        · intro j _ hjne
          have hnot : β ∉ halfOpen
              (((invIdxMap E_ F_ ⟨j.1 + 1, by have := j.2; omega⟩).1 : ℝ) : WithTop ℝ)
              (((invIdxMap E_ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1 : ℝ) :
                WithTop ℝ) := by
            rw [halfOpen_coe_coe]
            intro ⟨h1, h2⟩
            apply hjne
            rcases lt_or_gt_of_ne hjne with hjj | hjj
            · have hle : j.1 + 1 ≤ j₀.1 := Nat.succ_le_of_lt (Fin.lt_def.mp hjj)
              have hmono := antitone_invIdxMap E_ F_ (show (⟨j.1 + 1, by have := j.2; omega⟩ :
                Fin κ) ≤ ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩ from
                Fin.le_iff_val_le_val.mpr hle)
              have hbound : ((invIdxMap E_ F_ ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩).1 :
                  ℝ) ≤ ((invIdxMap E_ F_ ⟨j.1 + 1, by have := j.2; omega⟩).1 : ℝ) := by
                exact_mod_cast Fin.le_iff_val_le_val.mp hmono
              have hlt1 : β < ((i₀.1 + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one β
              have hle2 : ((i₀.1 + 1 : ℕ) : ℝ) ≤
                  ((invIdxMap E_ F_ ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩).1 : ℝ) := by
                exact_mod_cast hj₀_lt
              linarith
            · have hle : j₀.1 + 1 ≤ j.1 := Nat.succ_le_of_lt (Fin.lt_def.mp hjj)
              have hmono := antitone_invIdxMap E_ F_ (show m ≤
                ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ from by
                rw [← hj₀_succ]; exact Fin.le_iff_val_le_val.mpr hle)
              have hbound : ((invIdxMap E_ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1 :
                  ℝ) ≤ (i₀.1 : ℝ) := by
                exact_mod_cast (Fin.le_iff_val_le_val.mp hmono).trans hinv_m
              have hi₀1 : (i₀.1 : ℝ) ≤ β := Nat.floor_le hβ
              linarith
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    · have hge : ((κ - 1 : ℕ) : ℝ) ≤ β := by
        have hge_nat : κ - 1 ≤ ⌊β⌋₊ := not_lt.mp hlt
        exact le_trans (by exact_mod_cast hge_nat) (Nat.floor_le hβ)
      have hL : (∑ i : Fin (κ - 1),
          ((idxMap E_ F_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 : ℝ) *
            (halfOpen ((i.1 : ℝ) : WithTop ℝ) (((i.1 + 1 : ℕ) : ℝ) : WithTop ℝ)).indicator
              (fun _ ↦ (1 : ℝ)) β) = 0 := by
        rw [Finset.sum_eq_zero]
        intro i _
        have hnot :
            β ∉ halfOpen ((i.1 : ℝ) : WithTop ℝ) (((i.1 + 1 : ℕ) : ℝ) : WithTop ℝ) := by
          rw [halfOpen_coe_coe]
          intro ⟨_, h2⟩
          have hi1 : ((i.1 + 1 : ℕ) : ℝ) ≤ ((κ - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show i.1 + 1 ≤ κ - 1 from i.2)
          linarith
        rw [Set.indicator_of_notMem hnot, mul_zero]
      have hR : (∑ j : Fin (κ - 1), ((j.1 + 1 : ℕ) : ℝ) *
          (halfOpen
            (((invIdxMap E_ F_ ⟨j.1 + 1, by have := j.2; omega⟩).1 : ℝ) : WithTop ℝ)
            (((invIdxMap E_ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1 : ℝ) :
              WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) β) = 0 := by
        rw [Finset.sum_eq_zero]
        intro j _
        have hnot : β ∉ halfOpen
            (((invIdxMap E_ F_ ⟨j.1 + 1, by have := j.2; omega⟩).1 : ℝ) : WithTop ℝ)
            (((invIdxMap E_ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1 : ℝ) :
              WithTop ℝ) := by
          rw [halfOpen_coe_coe]
          intro ⟨_, h2⟩
          have hle_k : ((invIdxMap E_ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1 : ℝ) ≤
              ((κ - 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_pred_of_lt
              (invIdxMap E_ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).2
          linarith
        rw [Set.indicator_of_notMem hnot, mul_zero]
      rw [hL, hR]

/-- Range duality: for `i ∈ Set.range (invIdxMap E_ F_)`, the smallest `k` satisfying
`invIdxMap E_ F_ k = i` equals `idxMap E_ F_ i`. -/
theorem min_preimage_invIdxMap_eq_idxMap {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {i : Fin κ}
    (hi : i ∈ Set.range (invIdxMap E_ F_)) :
    (Finset.univ.filter fun k : Fin κ ↦ invIdxMap E_ F_ k = i).min'
      (by obtain ⟨k, hk⟩ := hi; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩) =
      idxMap E_ F_ i := by
  let S := Finset.univ.filter fun k : Fin κ ↦ invIdxMap E_ F_ k = i
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₀ := S.min' hS
  have hk₀_mem : invIdxMap E_ F_ k₀ = i := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hk₀_perm : (compPerm E_ F_).symm k₀ = i := by
    obtain ⟨t, ht, heq⟩ := exists_le_eq_invIdxMap E_ F_ k₀
    have ht_eq : t = k₀ := by
      refine le_antisymm ht ?_
      have ht_mem : t ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_antisymm ?_ ?_⟩
        · exact (heq.symm.trans hk₀_mem) ▸ invIdxMap_le_perm_symm E_ F_ t
        · exact hk₀_mem ▸ antitone_invIdxMap E_ F_ ht
      exact Finset.min'_le S t ht_mem
    rw [← ht_eq, ← heq, hk₀_mem]
  have hk₀_eq : k₀ = compPerm E_ F_ i := by
    rw [← hk₀_perm, Equiv.apply_symm_apply]
  rw [show S.min' hS = k₀ from rfl, hk₀_eq]
  refine le_antisymm ?_ (idxMap_le_perm E_ F_ i)
  rw [le_idxMap_iff]
  intro t ht
  by_contra hlt
  rw [not_le] at hlt
  have h_inv_le : invIdxMap E_ F_ k₀ ≤ t := by
    have : t = (compPerm E_ F_).symm (compPerm E_ F_ t) := by simp
    rw [this]
    exact invIdxMap_le_of_le E_ F_ (hk₀_eq ▸ hlt.le)
  rw [hk₀_mem] at h_inv_le
  have hti : t = i := le_antisymm ht h_inv_le
  exact hlt.ne (congrArg (compPerm E_ F_) hti)

/-- Dual Galois range identity: for `j ∈ Set.range (idxMap E_ F_)`, the smallest `k` with
`idxMap E_ F_ k = j` equals `invIdxMap E_ F_ j`. -/
theorem min_preimage_idxMap_eq_invIdxMap {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {j : Fin κ}
    (hj : j ∈ Set.range (idxMap E_ F_)) :
    (Finset.univ.filter fun k : Fin κ ↦ idxMap E_ F_ k = j).min'
      (by obtain ⟨k, hk⟩ := hj; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩) =
      invIdxMap E_ F_ j := by
  let S := Finset.univ.filter fun k : Fin κ ↦ idxMap E_ F_ k = j
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hj
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₀ := S.min' hS
  have hk₀_mem : idxMap E_ F_ k₀ = j := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hk₀_perm : compPerm E_ F_ k₀ = j := by
    obtain ⟨t, ht, heq⟩ := exists_le_eq_idxMap E_ F_ k₀
    have ht_eq : t = k₀ := by
      refine le_antisymm ht ?_
      have ht_mem : t ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_antisymm ?_ ?_⟩
        · exact (heq.symm.trans hk₀_mem) ▸ idxMap_le_perm E_ F_ t
        · exact hk₀_mem ▸ antitone_idxMap E_ F_ ht
      exact Finset.min'_le S t ht_mem
    rw [← ht_eq, ← heq, hk₀_mem]
  have hk₀_eq : k₀ = (compPerm E_ F_).symm j := by
    rw [← hk₀_perm, Equiv.symm_apply_apply]
  rw [show S.min' hS = k₀ from rfl, hk₀_eq]
  refine le_antisymm ?_ (invIdxMap_le_perm_symm E_ F_ j)
  rw [le_invIdxMap_iff]
  intro t ht
  by_contra hlt
  rw [not_le] at hlt
  have h_idx_le : idxMap E_ F_ k₀ ≤ t := by
    have : t = compPerm E_ F_ ((compPerm E_ F_).symm t) := by simp
    rw [this]
    exact idxMap_le_of_le E_ F_ (hk₀_eq ▸ hlt.le)
  rw [hk₀_mem] at h_idx_le
  have htj : t = j := le_antisymm ht h_idx_le
  exact hlt.ne (congrArg (compPerm E_ F_).symm htj)

/-- For `β ≥ 0`, `gsfIdx E_ F_ β` equals the infimum of `(compPerm E_ F_ i).1` over all `i : Fin κ`
with `(i.1 : ℝ) ≤ β`. -/
theorem gsfIdx_eq_sInf_perm {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {β : ℝ} (hβ : 0 ≤ β) :
    gsfIdx E_ F_ β =
      sInf { r : ℝ | ∃ i : Fin κ, (i.1 : ℝ) ≤ β ∧ r = ((compPerm E_ F_ i).1 : ℝ) } := by
  let S : Set ℝ := { r : ℝ | ∃ i : Fin κ, (i.1 : ℝ) ≤ β ∧ r = ((compPerm E_ F_ i).1 : ℝ) }
  have hSne : S.Nonempty := ⟨((compPerm E_ F_ 0).1 : ℝ), 0, by simpa using hβ, rfl⟩
  let m : Fin κ := if h : ⌊β⌋₊ < κ - 1 then ⟨⌊β⌋₊, lt_of_lt_of_le h (Nat.sub_le _ _)⟩
    else ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩
  have hm_val : gsfIdx E_ F_ β = ((idxMap E_ F_ m).1 : ℝ) := by
    by_cases h : ⌊β⌋₊ < κ - 1
    · simp only [gsfIdx_def, m, h, ↓reduceDIte]
    · simp only [gsfIdx_def, m, h, ↓reduceDIte]
  rw [hm_val]
  have him_iff : ∀ i : Fin κ, (i.1 : ℝ) ≤ β ↔ i ≤ m := by
    intro i
    by_cases h : ⌊β⌋₊ < κ - 1
    · simp only [m, h, ↓reduceDIte, Fin.le_iff_val_le_val]
      exact (Nat.le_floor_iff hβ).symm
    · simp only [m, h, ↓reduceDIte, Fin.le_iff_val_le_val]
      have hge : κ - 1 ≤ ⌊β⌋₊ := not_lt.mp h
      have hi1 : i.1 ≤ κ - 1 := Nat.le_pred_of_lt i.2
      exact ⟨fun _ ↦ hi1, fun _ ↦ le_trans (by exact_mod_cast hi1.trans hge) (Nat.floor_le hβ)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne ?_
    rintro _ ⟨i, hi, rfl⟩
    exact_mod_cast Fin.le_iff_val_le_val.mp (idxMap_le_of_le E_ F_ ((him_iff i).mp hi))
  · obtain ⟨t, ht, heq⟩ := exists_le_eq_idxMap E_ F_ m
    rw [heq]
    exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨t, (him_iff t).mpr ht, rfl⟩

/-- For `β ≥ 0`, `gsfIdx E_ F_ β` equals the infimum of `(j.1 : ℝ)` over all `j : Fin κ` with
`(((compPerm E_ F_).symm j).1 : ℝ) ≤ β`. -/
theorem gsfIdx_eq_sInf_perm_symm {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {β : ℝ} (hβ : 0 ≤ β) :
    gsfIdx E_ F_ β =
      sInf { r : ℝ | ∃ j : Fin κ, (((compPerm E_ F_).symm j).1 : ℝ) ≤ β ∧ r = (j.1 : ℝ) } := by
  rw [gsfIdx_eq_sInf_perm E_ F_ hβ]
  congr 1
  ext r
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨compPerm E_ F_ i, by simpa using hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(compPerm E_ F_).symm j, hj, by simp⟩

end IndexedGSF

/-! ### Prefix-Minimum Loop Recurrences -/

section Algorithms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Iterative prefix-minimum recurrence on `f : Fin κ → Fin κ`, computing `min_{t ≤ k} f t`
sequentially in `k`. -/
def runMinLoop {κ : ℕ} [NeZero κ] (f : Fin κ → Fin κ) : ℕ → Fin κ
  | 0 => f 0
  | k + 1 => if h : k + 1 < κ then min (runMinLoop f k) (f ⟨k + 1, h⟩) else runMinLoop f k

private lemma runMinLoop_eq_idxMap {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    ∀ k (hk : k < κ), runMinLoop (compPerm E_ F_) k = idxMap E_ F_ ⟨k, hk⟩
  | 0, hk => by
    simp [runMinLoop, show (⟨0, hk⟩ : Fin κ) = 0 from rfl]
  | k + 1, hk => by
    have hk' : k < κ := Nat.lt_of_succ_lt hk
    rw [runMinLoop]
    simp only [hk, ↓reduceDIte, runMinLoop_eq_idxMap E_ F_ k hk']
    refine le_antisymm ?_ ?_
    · rw [le_idxMap_iff]
      intro t ht
      rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mp ht) with h_eq | h_lt
      · have ht_eq : t = ⟨k + 1, hk⟩ := Fin.ext h_eq
        rw [ht_eq]; exact min_le_right _ _
      · have hle : t ≤ ⟨k, hk'⟩ := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp h_lt)
        exact (min_le_left _ _).trans (idxMap_le_of_le E_ F_ hle)
    · exact le_min (antitone_idxMap E_ F_ (Fin.le_iff_val_le_val.mpr (Nat.le_succ k)))
        (idxMap_le_perm E_ F_ ⟨k + 1, hk⟩)

private lemma runMinLoop_eq_invIdxMap {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    ∀ k (hk : k < κ), runMinLoop (compPerm E_ F_).symm k = invIdxMap E_ F_ ⟨k, hk⟩
  | 0, hk => by
    simp [runMinLoop, show (⟨0, hk⟩ : Fin κ) = 0 from rfl]
  | k + 1, hk => by
    have hk' : k < κ := Nat.lt_of_succ_lt hk
    rw [runMinLoop]
    simp only [hk, ↓reduceDIte, runMinLoop_eq_invIdxMap E_ F_ k hk']
    refine le_antisymm ?_ ?_
    · rw [le_invIdxMap_iff]
      intro t ht
      rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mp ht) with h_eq | h_lt
      · have ht_eq : t = ⟨k + 1, hk⟩ := Fin.ext h_eq
        rw [ht_eq]; exact min_le_right _ _
      · have hle : t ≤ ⟨k, hk'⟩ := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp h_lt)
        exact (min_le_left _ _).trans (invIdxMap_le_of_le E_ F_ hle)
    · exact le_min (antitone_invIdxMap E_ F_ (Fin.le_iff_val_le_val.mpr (Nat.le_succ k)))
        (invIdxMap_le_perm_symm E_ F_ ⟨k + 1, hk⟩)

/-- Evaluating `runMinLoop (compPerm E_ F_)` over `0 ≤ i < κ - 1` computes `gsf ℰ A μ x α` for all
`x ≥ 0` and `α ≥ 0`. -/
theorem gsf_eq_algFromIdxMap {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ} [NeZero κ]
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ i : Fin (κ - 1),
      μ (F_ (runMinLoop (compPerm E_ F_) i.1)).1 *
        (halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) i.1)
          (seqWithTop (fun k ↦ A (E_ k).1 x) (i.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) α := by
  rw [gsf_eq_sum_idxMap hℰ hA hx hE_ hF_ hα]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, κ = m + 1 := ⟨κ - 1, (Nat.sub_add_cancel (NeZero.pos κ)).symm⟩
  subst hm
  rw [Fin.sum_univ_castSucc]
  have hlast : μ (F_ (idxMap E_ F_ (Fin.last m))).1 = 0 := by
    have hidx : idxMap E_ F_ (Fin.last m) = 0 := idxMap_last E_ F_
    rw [hidx, hF_.apply_zero hℰ hμ]
  rw [hlast, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_lt : i.1 < m + 1 := Nat.lt_succ_of_lt i.2
  rw [runMinLoop_eq_idxMap E_ F_ i.1 hi_lt]
  rfl

/-- Evaluating `runMinLoop (compPerm E_ F_).symm` over `0 ≤ j < κ - 1` computes `gsf ℰ A μ x α`
for all `x ≥ 0` and `α ≥ 0`. -/
theorem gsf_eq_algFromInvIdxMap {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ} [NeZero κ]
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ j : Fin (κ - 1),
      μ (F_ ⟨j.1 + 1, by have := j.2; omega⟩).1 *
        (halfOpen
          (A (E_ (runMinLoop (compPerm E_ F_).symm (j.1 + 1))).1 x : WithTop ℝ)
          (A (E_ (runMinLoop (compPerm E_ F_).symm j.1)).1 x : WithTop ℝ)).indicator
            (fun _ ↦ (1 : ℝ)) α := by
  rw [gsf_eq_sum_invIdxMap hℰ hA μ hx hE_ hF_ hα]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, κ = m + 1 := ⟨κ - 1, (Nat.sub_add_cancel (NeZero.pos κ)).symm⟩
  subst hm
  rw [Fin.sum_univ_succ]
  have hfirst : μ (F_ 0).1 = 0 := hF_.apply_zero hℰ hμ
  rw [hfirst, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_succ : j.1 + 1 < m + 1 := Nat.succ_lt_succ j.2
  have hj_cast : j.1 < m + 1 := Nat.lt_succ_of_lt j.2
  rw [runMinLoop_eq_invIdxMap E_ F_ (j.1 + 1) hj_succ,
    runMinLoop_eq_invIdxMap E_ F_ j.1 hj_cast]
  have hpos : 0 < (j.succ : Fin (m + 1)).1 := Nat.succ_pos j.1
  simp only [hpos, ↓reduceDIte]
  rfl

end Algorithms

end Papers.arxiv_2306_12889
