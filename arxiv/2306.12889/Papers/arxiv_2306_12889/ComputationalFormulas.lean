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

public import Papers.arxiv_2306_12889.Defs

/-!
# Computational Formulas for the Generalized Survival Function

This module establishes the two main computational decompositions of the generalized survival
function `gsf` via ascending arrangements of conditional aggregation operator values (`E_*`) and
monotone measure values (`F_*`), together with the interval refinement comparison between the two
resulting half-open partitions.

## Main declarations

- `prefixMinReal`: finite prefix minimum over `{k : Fin κ | k ≤ i}` in `ℝ`, bridged to
  `prefixMinLe`.
- `existsUnique_mem_halfOpen_of_monotone`, `existsUnique_mem_halfOpen_of_antitone`,
  `eq_sum_indicator_of_existsUnique`: partition helpers for monotone and antitone sequences of
  half-open intervals in `WithTop ℝ`.
- `gsf_eq_prefixMin_on_interval`, `gsf_eq_sum_prefixMin`: value and step-function decomposition of
  `gsf` along a nondecreasing set enumeration `E_*`.
- `tailSet`, `gsf_condMax_tailSet_eq_sum`: recovery of the standard survival function via `condMax`
  on complements of upper level chains.
- `gsf_eq_zero_of_last_le`, `gsf_eq_zero_of_F_zero_le`: vanishing regions of `gsf`.
- `gsf_eq_meas_on_interval`, `gsf_eq_sum_meas`: value and step-function decomposition of `gsf`
  along a nondecreasing measure enumeration `F_*`.
- `interval_subset_meas_interval`: refinement relation showing every `[A_i, A_{i+1})` lies inside
  some measure-based interval `[min_{k ≤ j} A_{⟨k⟩}, min_{k < j} A_{⟨k⟩})`.

## Source correspondence

Formalizes Section 3 of `arXiv:2306.12889`: Theorem 3.2, Remark 3.3, Remark 3.4, Remark 3.6,
Theorem 3.7, and Proposition 3.10.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2306_12889

/-! ### Finite Prefix Minima and Half-Open Partition Sums -/

section PartitionHelpers

/-- Real-valued prefix minimum `min_{k ≤ i} g k` over `{k : Fin κ | k ≤ i}`. -/
noncomputable def prefixMinReal {κ : ℕ} (g : Fin κ → ℝ) (i : Fin κ) : ℝ :=
  (Finset.univ.filter fun k : Fin κ ↦ k ≤ i).inf'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ g

/-- Definitional unfolding of `prefixMinReal`. -/
theorem prefixMinReal_def {κ : ℕ} (g : Fin κ → ℝ) (i : Fin κ) :
    prefixMinReal g i = (Finset.univ.filter fun k : Fin κ ↦ k ≤ i).inf'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ g := rfl

/-- Any `k ≤ i` satisfies `prefixMinReal g i ≤ g k`. -/
theorem prefixMinReal_le {κ : ℕ} (g : Fin κ → ℝ) {i k : Fin κ} (hk : k ≤ i) :
    prefixMinReal g i ≤ g k :=
  Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

/-- Lower bound characterization of `prefixMinReal`. -/
theorem le_prefixMinReal_iff {κ : ℕ} (g : Fin κ → ℝ) {i : Fin κ} {c : ℝ} :
    c ≤ prefixMinReal g i ↔ ∀ k : Fin κ, k ≤ i → c ≤ g k := by
  let s : Finset (Fin κ) := Finset.univ.filter fun k : Fin κ ↦ k ≤ i
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  change c ≤ s.inf' hs g ↔ ∀ k : Fin κ, k ≤ i → c ≤ g k
  rw [Finset.le_inf'_iff]
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `prefixMinReal g i` is attained at some `k ≤ i`. -/
theorem exists_le_eq_prefixMinReal {κ : ℕ} (g : Fin κ → ℝ) (i : Fin κ) :
    ∃ k : Fin κ, k ≤ i ∧ prefixMinReal g i = g k := by
  let s : Finset (Fin κ) := Finset.univ.filter fun k : Fin κ ↦ k ≤ i
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf' hs g
  rw [Finset.mem_filter] at hk
  exact ⟨k, hk.2, heq⟩

/-- `prefixMinReal` is antitone. -/
theorem antitone_prefixMinReal {κ : ℕ} (g : Fin κ → ℝ) : Antitone (prefixMinReal g) := by
  intro i j hij
  exact (le_prefixMinReal_iff g).mpr fun k hk ↦ prefixMinReal_le g (hk.trans hij)

/-- Embedding `prefixMinReal g i` into `WithTop ℝ` agrees with `prefixMinLe g i.1`. -/
theorem coe_prefixMinReal_eq_prefixMinLe {κ : ℕ} (g : Fin κ → ℝ) (i : Fin κ) :
    (prefixMinReal g i : WithTop ℝ) = prefixMinLe g i.1 := by
  refine le_antisymm ?_ ?_
  · rw [le_prefixMinLe_iff]
    intro k hk
    exact WithTop.coe_le_coe.mpr (prefixMinReal_le g (Fin.le_iff_val_le_val.mpr hk))
  · obtain ⟨k, hk, heq⟩ := exists_le_eq_prefixMinReal g i
    rw [heq]
    exact prefixMinLe_le_of_le g (Fin.le_iff_val_le_val.mpr hk)

/-- A monotone sequence `a : ℕ → WithTop ℝ` from `a 0 ≤ α` to `a m = ⊤` partitions `[a 0, ⊤)`
into half-open intervals `[a i, a (i + 1))`. -/
theorem existsUnique_mem_halfOpen_of_monotone {m : ℕ} {a : ℕ → WithTop ℝ}
    (ha : Monotone a) {α : ℝ} (ha0 : a 0 ≤ (α : WithTop ℝ)) (ham : a m = ⊤) :
    ∃! i : Fin m, α ∈ halfOpen (a i.1) (a (i.1 + 1)) := by
  classical
  have hex : ∃ k : ℕ, (α : WithTop ℝ) < a k := ⟨m, by rw [ham]; exact WithTop.coe_lt_top α⟩
  let k₀ := Nat.find hex
  have hk₀_spec : (α : WithTop ℝ) < a k₀ := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hz : k₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hk₀_spec
    exact (lt_of_le_of_lt ha0 hk₀_spec).false
  have hk₀_le : k₀ ≤ m := Nat.find_min' hex (by rw [ham]; exact WithTop.coe_lt_top α)
  let i : Fin m := ⟨k₀ - 1, by omega⟩
  have hi_mem : α ∈ halfOpen (a i.1) (a (i.1 + 1)) := by
    refine ⟨?_, by simpa [i, Nat.sub_add_cancel hk₀_pos] using hk₀_spec⟩
    by_contra hlt
    rw [not_le] at hlt
    have hk_lt : i.1 < k₀ := by dsimp only [i]; omega
    exact Nat.find_min hex hk_lt hlt
  refine ⟨i, hi_mem, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hji | hij
  · have hle : j.1 + 1 ≤ i.1 := Nat.succ_le_of_lt (Fin.lt_def.mp hji)
    exact (lt_of_lt_of_le hj.2 ((ha hle).trans hi_mem.1)).false
  · have hle : i.1 + 1 ≤ j.1 := Nat.succ_le_of_lt (Fin.lt_def.mp hij)
    exact (lt_of_lt_of_le hi_mem.2 ((ha hle).trans hj.1)).false

/-- An antitone sequence `b : ℕ → WithTop ℝ` from `b 0 = ⊤` down to `b m ≤ α` partitions
`[b m, ⊤)` into half-open intervals `[b (i + 1), b i)`. -/
theorem existsUnique_mem_halfOpen_of_antitone {m : ℕ} {b : ℕ → WithTop ℝ}
    (hb : Antitone b) {α : ℝ} (hb0 : b 0 = ⊤) (hbm : b m ≤ (α : WithTop ℝ)) :
    ∃! i : Fin m, α ∈ halfOpen (b (i.1 + 1)) (b i.1) := by
  classical
  have hex : ∃ k : ℕ, b k ≤ (α : WithTop ℝ) := ⟨m, hbm⟩
  let k₀ := Nat.find hex
  have hk₀_spec : b k₀ ≤ (α : WithTop ℝ) := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hz : k₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, hb0] at hk₀_spec
    exact not_lt_of_ge hk₀_spec (WithTop.coe_lt_top α)
  have hk₀_le : k₀ ≤ m := Nat.find_min' hex hbm
  let i : Fin m := ⟨k₀ - 1, by omega⟩
  have hi_mem : α ∈ halfOpen (b (i.1 + 1)) (b i.1) := by
    refine ⟨by simpa [i, Nat.sub_add_cancel hk₀_pos] using hk₀_spec, ?_⟩
    by_contra hle
    rw [not_lt] at hle
    have hk_lt : i.1 < k₀ := by dsimp only [i]; omega
    exact Nat.find_min hex hk_lt hle
  refine ⟨i, hi_mem, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hji | hij
  · have hle : j.1 + 1 ≤ i.1 := Nat.succ_le_of_lt (Fin.lt_def.mp hji)
    exact (lt_of_le_of_lt hj.1 (lt_of_lt_of_le hi_mem.2 (hb hle))).false
  · have hle : i.1 + 1 ≤ j.1 := Nat.succ_le_of_lt (Fin.lt_def.mp hij)
    exact (lt_of_le_of_lt hi_mem.1 (lt_of_lt_of_le hj.2 (hb hle))).false

/-- Evaluates a sum of indicator-weighted constants `c i` when `α` lies in a unique interval
`p i₀` and equals `y` there. -/
theorem eq_sum_indicator_of_existsUnique {m : ℕ} {p : Fin m → Set ℝ} {c : Fin m → ℝ}
    {α y : ℝ} (huniq : ∃! i : Fin m, α ∈ p i) (hy : ∀ i : Fin m, α ∈ p i → y = c i) :
    y = ∑ i : Fin m, c i * (p i).indicator (fun _ ↦ (1 : ℝ)) α := by
  classical
  obtain ⟨i₀, hi₀, hother⟩ := huniq
  have hsum : ∑ i : Fin m, c i * (p i).indicator (fun _ ↦ (1 : ℝ)) α = c i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hi₀]
    · intro j _ hjne
      have hnot : α ∉ p j := fun hj ↦ hjne (hother j hj)
      simp [Set.indicator_of_notMem hnot]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  rw [hsum, hy i₀ hi₀]

end PartitionHelpers

/-! ### Upper Tail Sets for Level Chains -/

section TailSet

variable {ι : Type*} [DecidableEq ι]

/-- Upper tail sets `G_{σ(i)} = {σ k | i ≤ k}` for a permutation `σ : Fin n ≃ ι`. -/
def tailSet {n : ℕ} (σ : Fin n ≃ ι) (i : ℕ) : Finset ι :=
  (Finset.univ.filter fun k : Fin n ↦ i ≤ k.1).image σ

/-- Definitional unfolding of `tailSet`. -/
theorem tailSet_def {n : ℕ} (σ : Fin n ≃ ι) (i : ℕ) :
    tailSet σ i = (Finset.univ.filter fun k : Fin n ↦ i ≤ k.1).image σ := rfl

/-- Membership characterization for `tailSet`. -/
@[simp, grind =]
theorem mem_tailSet_iff {n : ℕ} {σ : Fin n ≃ ι} {i : ℕ} {e : ι} :
    e ∈ tailSet σ i ↔ i ≤ (σ.symm e).1 := by
  simp only [tailSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk, he⟩ ↦ by subst he; simpa using hk,
    fun h ↦ ⟨σ.symm e, h, σ.apply_symm_apply e⟩⟩

/-- `tailSet σ 0 = Finset.univ`. -/
@[simp, grind =]
theorem tailSet_zero [Fintype ι] {n : ℕ} (σ : Fin n ≃ ι) : tailSet σ 0 = Finset.univ := by
  ext e; simp

/-- `tailSet σ i = ∅` whenever `n ≤ i`. -/
@[simp, grind =]
theorem tailSet_of_ge {n : ℕ} (σ : Fin n ≃ ι) {i : ℕ} (hi : n ≤ i) : tailSet σ i = ∅ := by
  ext e
  simp only [mem_tailSet_iff, Finset.notMem_empty, iff_false, not_le]
  exact (σ.symm e).2.trans_le hi

/-- `tailSet σ` is antitone. -/
theorem antitone_tailSet {n : ℕ} (σ : Fin n ≃ ι) : Antitone (tailSet σ) := by
  intro a b hab e he
  exact mem_tailSet_iff.mpr (hab.trans (mem_tailSet_iff.mp he))

end TailSet

/-! ### First Approach: Enumeration `E_*` of Conditional Aggregation Values -/

section FirstApproach

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Along a nondecreasing set enumeration `E_`, for any `α` in the half-open interval
`[A(x | E_i), A(x | E_{i+1}))`, `gsf ℰ A μ x α` equals `prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i`. -/
theorem gsf_eq_prefixMin_on_interval {ℰ : Finset (Finset ι)}
    {A : Finset ι → (ι → ℝ) → ℝ} (μ : Finset ι → ℝ) {x : ι → ℝ} {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    (i : Fin κ) {α : ℝ}
    (hα : α ∈ halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) i.1)
      (seqWithTop (fun k ↦ A (E_ k).1 x) (i.1 + 1))) :
    gsf ℰ A μ x α = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i := by
  have himg : ((fun E ↦ μ Eᶜ) '' {E ∈ ℰ | A E x ≤ α}) =
      ((Finset.univ.filter fun k : Fin κ ↦ k ≤ i).image fun k ↦ μ (E_ k).1ᶜ : Finset ℝ) := by
    ext r
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ,
      true_and, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨E, ⟨hE, hAE⟩, rfl⟩
      let k := E_.symm ⟨E, hE⟩
      refine ⟨k, ?_, by simp [k]⟩
      by_contra hki
      rw [not_le] at hki
      have hsucc : i.1 + 1 ≤ k.1 := Nat.succ_le_of_lt (Fin.lt_def.mp hki)
      have hA_le : seqWithTop (fun m ↦ A (E_ m).1 x) (i.1 + 1) ≤ (A E x : WithTop ℝ) := by
        simpa [k] using (monotone_seqWithTop hE_) hsucc
      exact (lt_of_lt_of_le hα.2 (hA_le.trans (WithTop.coe_le_coe.mpr hAE))).false
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(E_ k).1, ⟨(E_ k).2, ?_⟩, rfl⟩
      have hAi : A (E_ i).1 x ≤ α := by
        have h1 := hα.1
        rw [seqWithTop_fin] at h1
        exact WithTop.coe_le_coe.mp h1
      exact (hE_ hk).trans hAi
  rw [gsf_def, himg]
  let s : Finset ℝ :=
    (Finset.univ.filter fun k : Fin κ ↦ k ≤ i).image fun k ↦ μ (E_ k).1ᶜ
  have hs : s.Nonempty := ⟨μ (E_ i).1ᶜ, Finset.mem_image.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, rfl⟩⟩
  have hinf : sInf (s : Set ℝ) = s.min' hs :=
    le_antisymm (csInf_le s.bddBelow (Finset.min'_mem s hs))
      (le_csInf hs fun y hy ↦ Finset.min'_le s y hy)
  rw [hinf]
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk, heq⟩ := exists_le_eq_prefixMinReal (fun t ↦ μ (E_ t).1ᶜ) i
    rw [heq]
    exact Finset.min'_le s _ (Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩)
  · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
    rw [Finset.mem_filter] at hk
    rw [← heq]
    exact prefixMinReal_le _ hk.2

/-- Step-function decomposition of `gsf` along a nondecreasing set enumeration `E_` for `x ≥ 0`
and `α ≥ 0`. -/
theorem gsf_eq_sum_prefixMin {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ i : Fin κ, prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i *
      (halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) i.1)
        (seqWithTop (fun k ↦ A (E_ k).1 x) (i.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) α := by
  have hκ_pos : 0 < κ := (E_.symm ⟨∅, hℰ.empty_mem⟩).pos
  have : NeZero κ := ⟨hκ_pos.ne'⟩
  have ha0 : seqWithTop (fun k ↦ A (E_ k).1 x) 0 ≤ (α : WithTop ℝ) := by
    have h0 : (0 : Fin κ).1 = 0 := rfl
    rw [← h0, seqWithTop_fin, hE_.apply_zero hℰ hA hx]
    exact WithTop.coe_le_coe.mpr hα
  exact eq_sum_indicator_of_existsUnique
    (existsUnique_mem_halfOpen_of_monotone (monotone_seqWithTop hE_) ha0
      (seqWithTop_of_le _ le_rfl))
    fun i hi ↦ gsf_eq_prefixMin_on_interval μ hE_ i hi

/-- Recovery of the classical step-function survival representation from `gsf` using `condMax` on
the chain of complements `(tailSet σ k)ᶜ` along a nondecreasing permutation `σ` of `x ≥ 0`. -/
theorem gsf_condMax_tailSet_eq_sum {μ : Finset ι → ℝ} (hμ0 : μ ∅ = 0)
    (hμ_mono : Monotone μ) {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e)
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Monotone (x ∘ σ)) {α : ℝ} (hα : 0 ≤ α) :
    let n := Fintype.card ι
    let ℰ := Finset.univ.image fun k : Fin (n + 1) ↦ (tailSet σ k.1)ᶜ
    gsf ℰ condMax μ x α = ∑ i : Fin n, μ (tailSet σ i.1) *
      (halfOpen (if _ : 0 < i.1 then (x (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) :
        WithTop ℝ) else 0) (x (σ i) : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α := by
  intro n ℰ
  have hℰ : IsCollection ℰ := by
    refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩,
      Finset.mem_image.mpr ⟨Fin.last n, Finset.mem_univ _, ?_⟩⟩
    simp [tailSet_of_ge σ (le_refl n)]
  let a : ℕ → WithTop ℝ := fun k ↦
    if hk0 : k = 0 then 0 else if h : k ≤ n then (x (σ ⟨k - 1, by omega⟩) : WithTop ℝ) else ⊤
  have ha_mono : Monotone a := by
    intro p q hpq
    by_cases hp0 : p = 0
    · subst hp0
      by_cases hq0 : q = 0
      · subst hq0; exact le_rfl
      · by_cases hqn : q ≤ n
        · simp only [a, hq0, ↓reduceDIte, hqn]
          exact WithTop.coe_le_coe.mpr (hx _)
        · simp [a, hq0, hqn]
    · have hq0 : q ≠ 0 := by omega
      by_cases hqn : q ≤ n
      · have hpn : p ≤ n := hpq.trans hqn
        simp only [a, hp0, hq0, ↓reduceDIte, hpn, hqn, WithTop.coe_le_coe]
        exact hσ (Fin.mk_le_mk.mpr (by omega))
      · simp [a, hp0, hq0, hqn]
  have ha0 : a 0 ≤ (α : WithTop ℝ) := by simp [a, hα]
  have han : a (n + 1) = ⊤ := by simp [a]
  have hA_tail : ∀ k : Fin (n + 1),
      (condMax (tailSet σ k.1)ᶜ x : WithTop ℝ) = a k.1 := by
    intro k
    by_cases hk0 : k.1 = 0
    · simp [hk0, a]
    · have hk_lt : k.1 - 1 < Fintype.card ι := by
        have := k.2; change k.1 < n + 1 at this; omega
      have hne : ((tailSet σ k.1)ᶜ).Nonempty := by
        refine ⟨σ ⟨k.1 - 1, hk_lt⟩, ?_⟩
        simp only [Finset.mem_compl, mem_tailSet_iff, Equiv.symm_apply_apply, not_le]
        omega
      rw [condMax_of_nonempty hne]
      have hkn : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
      simp only [a, hk0, ↓reduceDIte, hkn, WithTop.coe_eq_coe]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne x fun e he ↦ ?_
        simp only [Finset.mem_compl, mem_tailSet_iff, not_le] at he
        have hle : σ.symm e ≤ ⟨k.1 - 1, hk_lt⟩ := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
        simpa using hσ hle
      · refine Finset.le_sup' x ?_
        simp only [Finset.mem_compl, mem_tailSet_iff, Equiv.symm_apply_apply, not_le]
        omega
  let c : Fin (n + 1) → ℝ := fun i ↦ if i.1 < n then μ (tailSet σ i.1) else 0
  have hfull : gsf ℰ condMax μ x α = ∑ i : Fin (n + 1), c i *
      (halfOpen (a i.1) (a (i.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) α := by
    refine eq_sum_indicator_of_existsUnique
      (existsUnique_mem_halfOpen_of_monotone ha_mono ha0 han) fun i hi ↦ ?_
    by_cases hin : i.1 < n
    · have hc : c i = μ (tailSet σ i.1) := ite_eq_left_iff.mpr fun h ↦ absurd hin h
      rw [hc, gsf_def]
      have himg : ((fun E ↦ μ Eᶜ) '' {E ∈ ℰ | condMax E x ≤ α}) =
          ((Finset.univ.filter fun k : Fin (n + 1) ↦ k.1 ≤ i.1).image fun k ↦
            μ (tailSet σ k.1) : Finset ℝ) := by
        ext r
        simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ,
          true_and, mem_image, mem_ofPred_eq]
        constructor
        · rintro ⟨E, ⟨hE, hAE⟩, rfl⟩
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hE
          refine ⟨k, ?_, by simp⟩
          by_contra hki
          rw [not_le] at hki
          have hle : a (i.1 + 1) ≤ a k.1 := ha_mono (Nat.succ_le_of_lt hki)
          have hle' := hle.trans_eq (hA_tail k).symm
          exact (lt_of_lt_of_le hi.2 (hle'.trans (WithTop.coe_le_coe.mpr hAE))).false
        · rintro ⟨k, hk, rfl⟩
          refine ⟨(tailSet σ k.1)ᶜ,
            ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, ?_⟩, by simp⟩
          have hle : (condMax (tailSet σ k.1)ᶜ x : WithTop ℝ) ≤ a i.1 :=
            (hA_tail k).symm ▸ ha_mono hk
          exact WithTop.coe_le_coe.mp (hle.trans hi.1)
      rw [himg]
      let s : Finset ℝ :=
        (Finset.univ.filter fun k : Fin (n + 1) ↦ k.1 ≤ i.1).image fun k ↦ μ (tailSet σ k.1)
      have hs : s.Nonempty := ⟨μ (tailSet σ i.1), Finset.mem_image.mpr
        ⟨⟨i.1, Nat.lt_succ_of_lt hin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩
      have hinf : sInf (s : Set ℝ) = s.min' hs :=
        le_antisymm (csInf_le s.bddBelow (Finset.min'_mem s hs))
          (le_csInf hs fun y hy ↦ Finset.min'_le s y hy)
      rw [hinf]
      refine le_antisymm (Finset.min'_le s _ (Finset.mem_image.mpr
        ⟨⟨i.1, Nat.lt_succ_of_lt hin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)) ?_
      rw [Finset.le_min'_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter] at hk
      exact hμ_mono (antitone_tailSet σ hk.2)
    · have hi_eq : i.1 = n := by omega
      have hc : c i = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hin
      rw [hc]
      refine le_antisymm ?_ ?_
      · have hmem : (tailSet σ n)ᶜ ∈ ℰ := by
          refine Finset.mem_image.mpr ⟨Fin.last n, Finset.mem_univ _, ?_⟩
          simp
        have hAE : condMax (tailSet σ n)ᶜ x ≤ α := by
          have htail := hA_tail (Fin.last n)
          simp only [Fin.val_last] at htail
          exact WithTop.coe_le_coe.mp (htail ▸ hi_eq ▸ hi.1)
        have hle := gsf_le_of_mem condMax μ hmem hAE
        rw [compl_compl, tailSet_of_ge σ (le_refl n), hμ0] at hle
        exact hle
      · exact (le_gsf_iff hℰ (isFCA_condMax ℰ) μ hx hα).mpr fun E _ _ ↦
          hμ0 ▸ hμ_mono (Finset.empty_subset _)
  rw [hfull, Fin.sum_univ_castSucc]
  have hlast : c (Fin.last n) = 0 := by simp [c]
  rw [hlast, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : c i.castSucc = μ (tailSet σ i.1) := by simp [c, i.2]
  have hiv : halfOpen (a i.castSucc.1) (a (i.castSucc.1 + 1)) =
      halfOpen (if _ : 0 < i.1 then (x (σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) :
        WithTop ℝ) else 0) (x (σ i) : WithTop ℝ) := by
    have hhi : a (i.1 + 1) = (x (σ i) : WithTop ℝ) := by
      simp [a, i.2]
    change halfOpen (a i.1) (a (i.1 + 1)) = _
    rw [hhi]
    by_cases hi0 : 0 < i.1
    · simp [a, hi0, hi0.ne', i.2.le]
    · have hz : i.1 = 0 := Nat.eq_zero_of_not_pos hi0
      simp [a, hz]
  rw [hc, hiv]

/-- Along a nondecreasing set enumeration `E_`, `gsf ℰ A μ x α = 0` whenever `α` is at least the
last aggregated value `A (E_ ⟨κ - 1, _⟩).1 x`. -/
theorem gsf_eq_zero_of_last_le {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ} [NeZero κ]
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {α : ℝ} (hα : A (E_ ⟨κ - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne κ)) zero_lt_one⟩).1 x ≤
      α) :
    gsf ℰ A μ x α = 0 := by
  have hle : A Finset.univ x ≤
      A (E_ ⟨κ - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne κ)) zero_lt_one⟩).1 x := by
    let iu := E_.symm ⟨Finset.univ, hℰ.univ_mem⟩
    have hlast : iu ≤ ⟨κ - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne κ)) zero_lt_one⟩ := by
      rw [Fin.le_iff_val_le_val]
      exact Nat.le_pred_of_lt iu.2
    simpa [iu] using hE_ hlast
  exact gsf_eq_zero_of_le hℰ hA hμ hx (hle.trans hα)

end FirstApproach

/-! ### Second Approach: Enumeration `F_*` of Measure Values -/

section SecondApproach

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Along a nondecreasing measure enumeration `F_`, `gsf ℰ A μ x α = 0` whenever
`A (F_ 0).1ᶜ x ≤ α`. -/
theorem gsf_eq_zero_of_F_zero_le {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ} [NeZero κ]
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}} (hF_ : IsNondecMeasEnum ℰ μ F_)
    {α : ℝ} (hα : A (F_ 0).1ᶜ x ≤ α) :
    gsf ℰ A μ x α = 0 := by
  have hmem : (F_ 0).1ᶜ ∈ ℰ := mem_complCollection_iff.mp (F_ 0).2
  have hα0 : 0 ≤ α := (hA.apply_nonneg hmem hx).trans hα
  refine le_antisymm ?_ (gsf_nonneg hℰ hA hμ hx hα0)
  have hle := gsf_le_of_mem A μ hmem hα
  simpa [hF_.apply_zero hℰ hμ] using hle

/-- Along a nondecreasing measure enumeration `F_`, on the half-open interval
`[min_{k ≤ j} A(x | F_kᶜ), min_{k < j} A(x | F_kᶜ))`, `gsf ℰ A μ x α` equals `μ (F_ j).1`. -/
theorem gsf_eq_meas_on_interval {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) (j : Fin κ) {α : ℝ}
    (hα : α ∈ halfOpen (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) j.1)
      (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) j.1)) :
    gsf ℰ A μ x α = μ (F_ j).1 := by
  have hα0 : 0 ≤ α := by
    obtain ⟨m, _, hm_eq⟩ := exists_eq_prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) j
    have h1 := hα.1
    rw [hm_eq, WithTop.coe_le_coe] at h1
    exact (hA.apply_nonneg (mem_complCollection_iff.mp (F_ m).2) hx).trans h1
  refine le_antisymm ?_ ?_
  · have hlt : prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) j.1 <
        prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) j.1 := lt_of_le_of_lt hα.1 hα.2
    have hFj_le : (A (F_ j).1ᶜ x : WithTop ℝ) ≤ (α : WithTop ℝ) := by
      obtain ⟨m, hm, hm_eq⟩ := exists_eq_prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) j
      rcases eq_or_lt_of_le hm with rfl | hm_lt
      · exact hm_eq ▸ hα.1
      · have hm_lt_lt : prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) j.1 ≤
            (A (F_ m).1ᶜ x : WithTop ℝ) :=
          Finset.min_le (Finset.mem_image.mpr
            ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp hm_lt⟩, rfl⟩)
        exact absurd (hm_eq ▸ hm_lt_lt) (not_le_of_gt hlt)
    have hmem : (F_ j).1ᶜ ∈ ℰ := mem_complCollection_iff.mp (F_ j).2
    simpa using gsf_le_of_mem A μ hmem (WithTop.coe_le_coe.mp hFj_le)
  · rw [le_gsf_iff hℰ hA μ hx hα0]
    intro E hE hAE
    let l := F_.symm ⟨Eᶜ, mem_complCollection_iff.mpr (by simpa using hE)⟩
    have hFl : (F_ l).1 = Eᶜ := by simp [l]
    rw [← hFl]
    by_contra hlt
    rw [not_le] at hlt
    have hlj : l < j := by
      by_contra hjl
      exact (not_le_of_gt hlt) (hF_ (not_lt.mp hjl))
    have hpl : prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) j.1 ≤ (A (F_ l).1ᶜ x : WithTop ℝ) :=
      Finset.min_le (Finset.mem_image.mpr
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp hlj⟩, rfl⟩)
    have hFlc : (F_ l).1ᶜ = E := by simp [l]
    rw [hFlc] at hpl
    exact (lt_of_lt_of_le hα.2 (hpl.trans (WithTop.coe_le_coe.mpr hAE))).false

/-- Step-function decomposition of `gsf` along a nondecreasing measure enumeration `F_` for `x ≥ 0`
and `α ≥ 0`. -/
theorem gsf_eq_sum_meas {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ j : Fin κ, μ (F_ j).1 *
      (halfOpen (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) j.1)
        (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) j.1)).indicator (fun _ ↦ (1 : ℝ)) α := by
  let b : ℕ → WithTop ℝ := fun t ↦ prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) t
  have hb0 : b 0 = ⊤ := prefixMinLt_zero _
  have hbm : b κ ≤ (α : WithTop ℝ) := by
    let ku := F_.symm ⟨Finset.univ, hℰ.complCollection.univ_mem⟩
    have hku_mem : (F_ ku).1ᶜ = ∅ := by simp [ku]
    have hle : b κ ≤ (A (F_ ku).1ᶜ x : WithTop ℝ) :=
      Finset.min_le (Finset.mem_image.mpr
        ⟨ku, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ku.2⟩, rfl⟩)
    rw [hku_mem, hA.apply_empty hx] at hle
    exact hle.trans (WithTop.coe_le_coe.mpr hα)
  have hu := existsUnique_mem_halfOpen_of_antitone (antitone_prefixMinLt _) hb0 hbm
  simp only [prefixMinLt_succ] at hu
  exact eq_sum_indicator_of_existsUnique hu fun j hj ↦
    gsf_eq_meas_on_interval hℰ hA μ hx hF_ j hj

end SecondApproach

/-! ### Comparison of Partition Intervals Between the Two Approaches -/

section Comparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every half-open interval `[A(x | E_i), A(x | E_{i+1}))` of a nondecreasing set enumeration `E_`
is contained in some interval `[min_{k ≤ j} A(x | F_kᶜ), min_{k < j} A(x | F_kᶜ))` of a
nondecreasing measure enumeration `F_`. -/
theorem interval_subset_meas_interval {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} {μ : Finset ι → ℝ} {x : ι → ℝ}
    {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) (i : Fin κ) :
    ∃ j : Fin κ,
      halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) i.1)
        (seqWithTop (fun k ↦ A (E_ k).1 x) (i.1 + 1)) ⊆
      halfOpen (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) j.1)
        (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) j.1) := by
  by_cases h_eq :
      seqWithTop (fun k ↦ A (E_ k).1 x) i.1 = seqWithTop (fun k ↦ A (E_ k).1 x) (i.1 + 1)
  · refine ⟨⟨0, (E_.symm ⟨∅, hℰ.empty_mem⟩).pos⟩, ?_⟩
    rw [halfOpen_eq_empty_of_le (le_of_eq h_eq.symm)]
    exact empty_subset _
  · let m : ℝ := prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i
    let S : Finset (Fin κ) := Finset.univ.filter fun l : Fin κ ↦
      A (F_ l).1ᶜ x ≤ A (E_ i).1 x ∧ m = μ (F_ l).1
    have hSne : S.Nonempty := by
      obtain ⟨il, hil, him_eq⟩ := exists_le_eq_prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i
      let l := compPerm E_ F_ il
      refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_, ?_⟩⟩
      · have hFc : (F_ l).1ᶜ = (E_ il).1 := by simp [l]
        rw [hFc]
        exact hE_ hil
      · have hFl : (F_ l).1 = (E_ il).1ᶜ := by simp [l]
        dsimp only [m]
        rw [hFl, him_eq]
    let j : Fin κ := S.min' hSne
    have hj_mem : j ∈ S := Finset.min'_mem S hSne
    rw [Finset.mem_filter] at hj_mem
    refine ⟨j, fun α hα ↦ ?_⟩
    have hleft : prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) j.1 ≤ (α : WithTop ℝ) := by
      have h1 : prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) j.1 ≤ (A (F_ j).1ᶜ x : WithTop ℝ) :=
        prefixMinLe_le_of_le _ le_rfl
      have h2 : (A (F_ j).1ᶜ x : WithTop ℝ) ≤ (A (E_ i).1 x : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr hj_mem.2.1
      have h3 : (A (E_ i).1 x : WithTop ℝ) ≤ (α : WithTop ℝ) := by
        simpa [seqWithTop_fin] using hα.1
      exact h1.trans (h2.trans h3)
    have hupper : seqWithTop (fun k ↦ A (E_ k).1 x) (i.1 + 1) ≤
        prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) j.1 := by
      rw [le_prefixMinLt_iff]
      intro k hk
      by_contra hnot
      rw [not_le] at hnot
      let ik : Fin κ := (compPerm E_ F_).symm k
      have hA_eq : A (F_ k).1ᶜ x = A (E_ ik).1 x := agg_compl_F_eq A x E_ F_ k
      have hik_le : ik ≤ i := by
        by_contra hgt
        rw [not_le] at hgt
        have hsucc : i.1 + 1 ≤ ik.1 := Nat.succ_le_of_lt (Fin.lt_def.mp hgt)
        have hAi1 : seqWithTop (fun t ↦ A (E_ t).1 x) (i.1 + 1) ≤
            (A (E_ ik).1 x : WithTop ℝ) := by
          simpa [seqWithTop_fin] using (monotone_seqWithTop hE_) hsucc
        have hAi1' : seqWithTop (fun t ↦ A (E_ t).1 x) (i.1 + 1) ≤
            (A (F_ k).1ᶜ x : WithTop ℝ) := by
          simpa [hA_eq] using hAi1
        exact (not_le_of_gt hnot) hAi1'
      have hm_le : m ≤ μ (F_ k).1 := by
        have hmu : μ (F_ k).1 = μ (E_ ik).1ᶜ := by
          rw [show (E_ ik).1 = (F_ k).1ᶜ from val_E_compPerm_symm E_ F_ k, compl_compl]
        rw [hmu]
        exact prefixMinReal_le (fun t ↦ μ (E_ t).1ᶜ) hik_le
      have hle_m : μ (F_ k).1 ≤ m :=
        hj_mem.2.2 ▸ hF_ (Fin.le_iff_val_le_val.mpr hk.le)
      have hkS : k ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, by rw [hA_eq]; exact hE_ hik_le, le_antisymm hm_le hle_m⟩
      have hjk : j ≤ k := Finset.min'_le S k hkS
      exact (not_le_of_gt hk) (Fin.le_iff_val_le_val.mp hjk)
    exact ⟨hleft, hα.2.trans_le hupper⟩

end Comparison

end Papers.arxiv_2306_12889
