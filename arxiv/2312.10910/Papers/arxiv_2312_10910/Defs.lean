module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin O'Bryant, "Bounds for Greedy
   $B_h$-Sets", arXiv:2312.10910, https://arxiv.org/abs/2312.10910, DOI:
   https://doi.org/10.37236/12977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.GreedySidon
public import PaperLib.Combinatorics.Additive.HigherSidon
public import Mathlib.Order.PiLex

/-!
# Greedy $B_h$-Sets: Definitions, Lexicographic Minimality, and Forbidden-Set Characterization

This module formalizes Sections 1 and 3 of Kevin O'Bryant's *Bounds for Greedy $B_h$-Sets*
(`arXiv:2312.10910`), defining the greedy $B_h$-set sequence $\gamma_k(h)$ on the canonical
`Set.IsAddSidonOfOrder` carrier, proving its characterization as the lexicographically first
infinite $B_h$-set of natural numbers and its bridge to the Mian–Chowla sequence at $h = 2$, and
establishing the minimal-excluded characterization $\gamma_{k+1}(h) = \mathrm{mex}\, F^{(k)}(h)$.

## Main declarations

* `Papers.arxiv_2312_10910.isAddSidonOfOrder_one_iff_ofFn_eq`: equivalence between the canonical
  $B_h[1]$ predicate `Set.IsAddSidonOfOrder S h 1` and the $h$-fold sum multiset equation
  `\eqref{eq:first}`.
* `Papers.arxiv_2312_10910.intDiam`, `Papers.arxiv_2312_10910.setMex`,
  `Papers.arxiv_2312_10910.ratMex`: finite integer-set diameter and minimal excluded nonnegative
  integer on `Set ℕ` and `Set ℚ`.
* `Papers.arxiv_2312_10910.IsBhExt`, `Papers.arxiv_2312_10910.greedyBhSeq`,
  `Papers.arxiv_2312_10910.greedyBhSet`: canonical inductive construction of $\gamma_k(h)$ and
  $\mathcal{G}(h)$.
* `Papers.arxiv_2312_10910.greedyBhSeq_zero`, `Papers.arxiv_2312_10910.greedyBhSeq_one`,
  `Papers.arxiv_2312_10910.greedyBhSeq_one_left`,
  `Papers.arxiv_2312_10910.strictMono_greedyBhSeq`,
  `Papers.arxiv_2312_10910.isAddSidonOfOrder_greedyBhSet`,
  `Papers.arxiv_2312_10910.greedyBhSeq_lex_min`,
  `Papers.arxiv_2312_10910.greedyBhSeq_two_add_one_eq_mianChowlaSeq`: initial values, row
  $h = 1$, strict monotonicity, $B_h$-property, lexicographic minimality, and Mian–Chowla bridge.
* `Papers.arxiv_2312_10910.greedyBhForbiddenFrac`,
  `Papers.arxiv_2312_10910.greedyBhForbiddenRat`,
  `Papers.arxiv_2312_10910.greedyBhForbidden`,
  `Papers.arxiv_2312_10910.greedyBhSeq_succ_eq_mex`: rational and integer forbidden sets
  $F_r^{(k)}(h)$ and $F^{(k)}(h)$ and `\label{lem:mex}`.

## Source correspondence

* Section 1 (`main.tex` lines 107–134): `\eqref{eq:first}`
  (`isAddSidonOfOrder_one_iff_ofFn_eq`), `intDiam`, `greedyBhSeq`, `greedyBhSet`,
  `greedyBhSeq_one_left`, `greedyBhSeq_lex_min`, `greedyBhSeq_two_add_one_eq_mianChowlaSeq`.
* Section 3 (`main.tex` lines 229–258): `\eqref{eq:F_r}` (`greedyBhForbiddenFrac`),
  `\eqref{eq:F}` (`greedyBhForbiddenRat`, `greedyBhForbidden`), `\label{lem:mex}`
  (`greedyBhSeq_succ_eq_mex`, `greedyBhSeq_succ_eq_ratMex`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2312_10910

section BhSetDefs

/-- Equivalence between `Set.IsAddSidonOfOrder S h 1` and Equation `\eqref{eq:first}`
(`main.tex` lines 108–111): a subset `S` of an additive commutative monoid is a $B_h$-set if and
only if every solution to $\sum_{i=1}^h a_i = \sum_{i=1}^h b_i$ with $a_i, b_i \in S$ has equal
underlying multisets $\{a_1, \dots, a_h\} = \{b_1, \dots, b_h\}$. -/
theorem isAddSidonOfOrder_one_iff_ofFn_eq {α : Type*} [AddCommMonoid α] {S : Set α} {h : ℕ} :
    Set.IsAddSidonOfOrder S h 1 ↔
      ∀ a b : Fin h → α, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
        ∑ i, a i = ∑ i, b i → (List.ofFn a : Multiset α) = (List.ofFn b : Multiset α) := by
  classical
  refine ⟨fun hS a b ha hb hsum ↦ ?_, fun hEq p F hFp ↦ ?_⟩
  · let m₁ : Sym α h := ⟨↑(List.ofFn a), by simp⟩
    let m₂ : Sym α h := ⟨↑(List.ofFn b), by simp⟩
    have hm₁ : (∀ z ∈ m₁, z ∈ S) ∧ (m₁ : Multiset α).sum = ∑ i, a i := by
      refine ⟨fun z hz ↦ ?_, by simp [m₁, List.sum_ofFn]⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [m₁] using hz)
      exact ha i
    have hm₂ : (∀ z ∈ m₂, z ∈ S) ∧ (m₂ : Multiset α).sum = ∑ i, a i := by
      refine ⟨fun z hz ↦ ?_, by simp [m₂, List.sum_ofFn, hsum]⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [m₂] using hz)
      exact hb i
    have hcard := hS (∑ i, a i) {m₁, m₂} fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hm₁
      · rw [Finset.mem_singleton.mp hm']
        exact hm₂
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      rw [Finset.card_pair hne] at hcard
      omega
    exact congrArg Sym.toMultiset hm_eq
  · refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    let l₁ : List α := Quotient.out (m₁ : Multiset α)
    let l₂ : List α := Quotient.out (m₂ : Multiset α)
    have hl₁ : (l₁ : Multiset α) = (m₁ : Multiset α) := Quotient.out_eq _
    have hl₂ : (l₂ : Multiset α) = (m₂ : Multiset α) := Quotient.out_eq _
    have hlen₁ : l₁.length = h := by simpa using (congrArg Multiset.card hl₁).trans m₁.2
    have hlen₂ : l₂.length = h := by simpa using (congrArg Multiset.card hl₂).trans m₂.2
    let a : Fin h → α := fun i ↦ l₁[i.1]'(hlen₁.symm ▸ i.2)
    let b : Fin h → α := fun i ↦ l₂[i.1]'(hlen₂.symm ▸ i.2)
    have hof₁ : List.ofFn a = l₁ := by
      apply List.ext_getElem (by simp [hlen₁])
      intro j hj₁ hj₂
      simp [a]
    have hof₂ : List.ofFn b = l₂ := by
      apply List.ext_getElem (by simp [hlen₂])
      intro j hj₁ hj₂
      simp [b]
    have haS : ∀ i, a i ∈ S := fun i ↦ by
      have hmem : a i ∈ (l₁ : Multiset α) := Multiset.mem_coe.mpr (List.getElem_mem _)
      rw [hl₁] at hmem
      exact (hFp m₁ hm₁).1 _ (Sym.mem_coe.mp hmem)
    have hbS : ∀ i, b i ∈ S := fun i ↦ by
      have hmem : b i ∈ (l₂ : Multiset α) := Multiset.mem_coe.mpr (List.getElem_mem _)
      rw [hl₂] at hmem
      exact (hFp m₂ hm₂).1 _ (Sym.mem_coe.mp hmem)
    have hsum : ∑ i, a i = ∑ i, b i := by
      have hs₁ : ∑ i, a i = (m₁ : Multiset α).sum := by
        rw [← List.sum_ofFn, hof₁, ← Multiset.sum_coe, hl₁]
      have hs₂ : ∑ i, b i = (m₂ : Multiset α).sum := by
        rw [← List.sum_ofFn, hof₂, ← Multiset.sum_coe, hl₂]
      rw [hs₁, hs₂, (hFp m₁ hm₁).2, (hFp m₂ hm₂).2]
    have hmult := hEq a b haS hbS hsum
    rw [hof₁, hof₂, hl₁, hl₂] at hmult
    exact Sym.ext hmult

/-- The diameter of a nonempty finite set of integers,
$\mathrm{diam}(\mathcal{A}) = 1 + \max \mathcal{A} - \min \mathcal{A}$ (with value `0` on the empty
set). -/
def intDiam (A : Finset ℤ) : ℤ :=
  if h : A.Nonempty then 1 + A.max' h - A.min' h else 0

/-- Definitional equality for `intDiam`. -/
theorem intDiam_def (A : Finset ℤ) :
    intDiam A = if h : A.Nonempty then 1 + A.max' h - A.min' h else 0 :=
  rfl

/-- Logical evaluation of `intDiam` on a nonempty finset. -/
@[simp]
theorem intDiam_of_nonempty {A : Finset ℤ} (h : A.Nonempty) :
    intDiam A = 1 + A.max' h - A.min' h := by
  simp [intDiam, h]

@[simp]
theorem intDiam_empty : intDiam ∅ = 0 :=
  rfl

/-- The smallest nonnegative integer excluded from a subset `S : Set ℕ` (assuming `Sᶜ.Nonempty`
when used mathematically). -/
noncomputable def setMex (S : Set ℕ) : ℕ :=
  sInf Sᶜ

/-- Definitional equality for `setMex`. -/
theorem setMex_def (S : Set ℕ) : setMex S = sInf Sᶜ :=
  rfl

/-- If `Sᶜ` is nonempty, then `setMex S ∉ S`. -/
theorem setMex_notMem {S : Set ℕ} (h : Sᶜ.Nonempty) : setMex S ∉ S :=
  Nat.sInf_mem h

/-- Every natural number strictly below `setMex S` belongs to `S`. -/
theorem lt_setMex_imp_mem {S : Set ℕ} {x : ℕ} (hx : x < setMex S) : x ∈ S := by
  by_contra hxS
  exact Nat.lt_le_asymm hx (Nat.sInf_le hxS)

/-- Characterization of `setMex S` as the unique minimal excluded element. -/
theorem setMex_eq_of_notMem_of_min {S : Set ℕ} {n : ℕ} (hn : n ∉ S) (hmin : ∀ m < n, m ∈ S) :
    setMex S = n := by
  refine le_antisymm (Nat.sInf_le hn) ?_
  refine le_csInf ⟨n, hn⟩ fun m hm ↦ ?_
  by_contra hlt
  exact hm (hmin m (lt_of_not_ge hlt))

/-- The smallest nonnegative integer excluded from a subset `S : Set ℚ` (`main.tex` line 240). -/
noncomputable def ratMex (S : Set ℚ) : ℕ :=
  setMex { x : ℕ | (x : ℚ) ∈ S }

/-- Definitional equality for `ratMex`. -/
theorem ratMex_def (S : Set ℚ) : ratMex S = setMex { x : ℕ | (x : ℚ) ∈ S } :=
  rfl

end BhSetDefs

section GreedyBhConstruction

/-- A sequence prefix `a 0, ..., a k` in `ℕ` validly extends by `x : ℕ` for a $B_h$-set
if `a i < x` for all `i ≤ k` and `insert x ((Finset.range (k + 1)).image a)` is a $B_h[1]$-set. -/
def IsBhExt (h : ℕ) (a : ℕ → ℕ) (k x : ℕ) : Prop :=
  (∀ i ≤ k, a i < x) ∧
    Set.IsAddSidonOfOrder ((insert x ((Finset.range (k + 1)).image a) : Finset ℕ) : Set ℕ) h 1

/-- Definitional equality for `IsBhExt`. -/
theorem isBhExt_def (h : ℕ) (a : ℕ → ℕ) (k x : ℕ) :
    IsBhExt h a k x =
      ((∀ i ≤ k, a i < x) ∧
        Set.IsAddSidonOfOrder
          ((insert x ((Finset.range (k + 1)).image a) : Finset ℕ) : Set ℕ) h 1) :=
  rfl

/-- Logical characterization of `IsBhExt`. -/
@[simp, grind =]
theorem isBhExt_iff {h : ℕ} {a : ℕ → ℕ} {k x : ℕ} :
    IsBhExt h a k x ↔
      (∀ i ≤ k, a i < x) ∧
        Set.IsAddSidonOfOrder
          ((insert x ((Finset.range (k + 1)).image a) : Finset ℕ) : Set ℕ) h 1 :=
  Iff.rfl

/-- Decidability of `IsBhExt` using `Set.IsAddSidonOfOrder.instDecidable`. -/
instance IsBhExt.instDecidable (h : ℕ) (a : ℕ → ℕ) (k x : ℕ) : Decidable (IsBhExt h a k x) :=
  decidable_of_iff _ isBhExt_iff.symm

private lemma multiset_split_count (m : Multiset ℕ) (x : ℕ) :
    m = Multiset.replicate (m.count x) x + m.filter (· ≠ x) := by
  ext y
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases hy : y = x
  · subst hy; simp
  · simp [Ne.symm hy, hy]

private lemma sum_count_le_card_of_multiset {α : Type*} [DecidableEq α]
    (m : Multiset α) (S : Finset α) :
    ∑ z ∈ S, m.count z ≤ m.card := by
  have h1 : ∑ z ∈ S, m.count z = (m.filter (· ∈ S)).card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, ih]
      have hsplit : m.filter (· ∈ insert a s) =
          m.filter (· = a) + m.filter (· ∈ s) := by
        ext y
        rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
        by_cases hya : y = a
        · subst hya; simp [has]
        · by_cases hys : y ∈ s <;> simp [hya, hys]
      have heq_cnt : m.count a = (m.filter (· = a)).card := by
        rw [Multiset.count_eq_card_filter_eq]
        congr 1; ext y; simp [eq_comm]
      rw [hsplit, Multiset.card_add, heq_cnt]
  rw [h1]
  exact Multiset.card_le_card (Multiset.filter_le _ m)

/-- Existence of a valid $B_h$-extension above any prefix `a 0, ..., a k`. -/
theorem exists_isBhExt (h : ℕ) (hh : 1 ≤ h) (a : ℕ → ℕ) (k : ℕ)
    (ha : Set.IsAddSidonOfOrder (((Finset.range (k + 1)).image a : Finset ℕ) : Set ℕ) h 1) :
    ∃ x : ℕ, IsBhExt h a k x := by
  classical
  let M : ℕ := (Finset.range (k + 1)).sup a
  let x : ℕ := h * M + 1
  refine ⟨x, fun i hi ↦ ?_, ?_⟩
  · have hle : a i ≤ M := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hM1 : M ≤ h * M := Nat.le_mul_of_pos_left M hh
    omega
  · intro p F hFp
    by_contra hcard
    have h2 : 2 ≤ F.card := by omega
    obtain ⟨m₁, hm₁, m₂, hm₂, hmne⟩ :=
      Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
    let A : Finset ℕ := (Finset.range (k + 1)).image a
    have hA_bound : ∀ y ∈ A, y ≤ M := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      exact Finset.le_sup hi
    have hm_mem (m : Sym ℕ h) (hm : m ∈ F) : ∀ y ∈ m, y ∈ insert x A := by
      intro y hy
      simpa [A] using (hFp m hm).1 y hy
    have hsum_eq : (m₁ : Multiset ℕ).sum = (m₂ : Multiset ℕ).sum :=
      (hFp m₁ hm₁).2.trans (hFp m₂ hm₂).2.symm
    have hsum_bound (m : Sym ℕ h) (hm : m ∈ F) :
        (m : Multiset ℕ).count x * x ≤ (m : Multiset ℕ).sum ∧
          (m : Multiset ℕ).sum ≤
            (m : Multiset ℕ).count x * x + (h - (m : Multiset ℕ).count x) * M := by
      let c := (m : Multiset ℕ).count x
      have hlen : (m : Multiset ℕ).card = h := m.2
      have hsplit := multiset_split_count (m : Multiset ℕ) x
      have hcard_f : ((m : Multiset ℕ).filter (· ≠ x)).card = h - c := by
        have h1 := congrArg Multiset.card hsplit
        rw [Multiset.card_add, Multiset.card_replicate, hlen] at h1
        change h = c + ((m : Multiset ℕ).filter (· ≠ x)).card at h1
        omega
      have hsum_f : ((m : Multiset ℕ).filter (· ≠ x)).sum ≤ (h - c) * M := by
        have hle_M : ∀ z ∈ (m : Multiset ℕ).filter (· ≠ x), z ≤ M := by
          intro z hz
          rw [Multiset.mem_filter] at hz
          have hzA : z ∈ A :=
            (Finset.mem_insert.mp (hm_mem m hm z (Sym.mem_coe.mp hz.1))).resolve_left hz.2
          exact hA_bound z hzA
        calc ((m : Multiset ℕ).filter (· ≠ x)).sum
            ≤ ((m : Multiset ℕ).filter (· ≠ x)).card • M :=
              Multiset.sum_le_card_nsmul _ M hle_M
          _ = (h - c) * M := by rw [hcard_f, smul_eq_mul]
      have hsum_split :
          (m : Multiset ℕ).sum = c * x + ((m : Multiset ℕ).filter (· ≠ x)).sum := by
        conv_lhs => rw [hsplit]
        simp [c]
      change c * x ≤ (m : Multiset ℕ).sum ∧ (m : Multiset ℕ).sum ≤ c * x + (h - c) * M
      omega
    have hcnt_eq : (m₁ : Multiset ℕ).count x = (m₂ : Multiset ℕ).count x := by
      obtain ⟨hl₁, hu₁⟩ := hsum_bound m₁ hm₁
      obtain ⟨hl₂, hu₂⟩ := hsum_bound m₂ hm₂
      let c₁ := (m₁ : Multiset ℕ).count x
      let c₂ := (m₂ : Multiset ℕ).count x
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : c₁ + 1 ≤ c₂ := hlt
        have hbound : (c₁ + 1) * x ≤ c₂ * x := Nat.mul_le_mul_right x h1
        have hdiff : c₁ * x + (h - c₁) * M < (c₁ + 1) * x := by
          have : (h - c₁) * M ≤ h * M := Nat.mul_le_mul_right M (Nat.sub_le h c₁)
          rw [add_mul, one_mul]
          dsimp [x]
          omega
        change c₁ * x ≤ (m₁ : Multiset ℕ).sum at hl₁
        change (m₁ : Multiset ℕ).sum ≤ c₁ * x + (h - c₁) * M at hu₁
        change c₂ * x ≤ (m₂ : Multiset ℕ).sum at hl₂
        omega
      · have h1 : c₂ + 1 ≤ c₁ := hlt
        have hbound : (c₂ + 1) * x ≤ c₁ * x := Nat.mul_le_mul_right x h1
        have hdiff : c₂ * x + (h - c₂) * M < (c₂ + 1) * x := by
          have : (h - c₂) * M ≤ h * M := Nat.mul_le_mul_right M (Nat.sub_le h c₂)
          rw [add_mul, one_mul]
          dsimp [x]
          omega
        change c₁ * x ≤ (m₁ : Multiset ℕ).sum at hl₁
        change c₂ * x ≤ (m₂ : Multiset ℕ).sum at hl₂
        change (m₂ : Multiset ℕ).sum ≤ c₂ * x + (h - c₂) * M at hu₂
        omega
    let c := (m₁ : Multiset ℕ).count x
    let r₁ : Multiset ℕ := (m₁ : Multiset ℕ).filter (· ≠ x)
    let r₂ : Multiset ℕ := (m₂ : Multiset ℕ).filter (· ≠ x)
    have hr₁_card : r₁.card = h - c := by
      have h1 := congrArg Multiset.card (multiset_split_count (m₁ : Multiset ℕ) x)
      rw [Multiset.card_add, Multiset.card_replicate] at h1
      have hm1c : (m₁ : Multiset ℕ).card = h := m₁.2
      rw [hm1c] at h1
      change h = c + r₁.card at h1
      omega
    have hr₂_card : r₂.card = h - c := by
      have h1 := congrArg Multiset.card (multiset_split_count (m₂ : Multiset ℕ) x)
      rw [Multiset.card_add, Multiset.card_replicate] at h1
      have hm2c : (m₂ : Multiset ℕ).card = h := m₂.2
      rw [hm2c] at h1
      change h = (m₂ : Multiset ℕ).count x + r₂.card at h1
      omega
    have hc_le : c ≤ h := by
      simpa [c, m₁.2] using Multiset.count_le_card x (m₁ : Multiset ℕ)
    let m₁' : Sym ℕ h := ⟨Multiset.replicate c (a 0) + r₁, by
      rw [Multiset.card_add, Multiset.card_replicate, hr₁_card]; omega⟩
    let m₂' : Sym ℕ h := ⟨Multiset.replicate c (a 0) + r₂, by
      rw [Multiset.card_add, Multiset.card_replicate, hr₂_card]; omega⟩
    have hm'_mem (r : Multiset ℕ) (hr : ∀ z ∈ r, z ∈ A) :
        ∀ z ∈ (Multiset.replicate c (a 0) + r), z ∈ (A : Set ℕ) := by
      intro z hz
      rcases Multiset.mem_add.mp hz with hrep | hrz
      · obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hrep
        exact Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k), rfl⟩)
      · exact Finset.mem_coe.mpr (hr z hrz)
    have hr₁_A : ∀ z ∈ r₁, z ∈ A := by
      intro z hz
      rw [Multiset.mem_filter] at hz
      exact (Finset.mem_insert.mp (hm_mem m₁ hm₁ z (Sym.mem_coe.mp hz.1))).resolve_left hz.2
    have hr₂_A : ∀ z ∈ r₂, z ∈ A := by
      intro z hz
      rw [Multiset.mem_filter] at hz
      exact (Finset.mem_insert.mp (hm_mem m₂ hm₂ z (Sym.mem_coe.mp hz.1))).resolve_left hz.2
    have hsum'_eq : (m₁' : Multiset ℕ).sum = (m₂' : Multiset ℕ).sum := by
      have hs₁ : (m₁ : Multiset ℕ).sum = c * x + r₁.sum := by
        have hsplit := multiset_split_count (m₁ : Multiset ℕ) x
        conv_lhs => rw [hsplit]
        simp [c, r₁]
      have hs₂ : (m₂ : Multiset ℕ).sum = c * x + r₂.sum := by
        have hsplit := multiset_split_count (m₂ : Multiset ℕ) x
        conv_lhs => rw [hsplit]
        simp [c, r₂, hcnt_eq]
      have hr_sum : r₁.sum = r₂.sum := by omega
      simp [m₁', m₂', hr_sum]
    have hm'_ne : m₁' ≠ m₂' := by
      intro heq
      have hmult : r₁ = r₂ := by
        have := congrArg Sym.toMultiset heq
        simpa [m₁', m₂'] using this
      apply hmne
      ext y
      by_cases hy : y = x
      · subst hy; exact hcnt_eq
      · have := congrArg (Multiset.count y) hmult
        simpa [r₁, r₂, hy] using this
    let F' : Finset (Sym ℕ h) := {m₁', m₂'}
    have hF' : ∀ m ∈ F',
        (∀ z ∈ m, z ∈ (A : Set ℕ)) ∧ (m : Multiset ℕ).sum = (m₁' : Multiset ℕ).sum := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact ⟨hm'_mem r₁ hr₁_A, rfl⟩
      · rw [Finset.mem_singleton] at hm'
        subst hm'
        exact ⟨hm'_mem r₂ hr₂_A, hsum'_eq.symm⟩
    have hcard_F' := ha (m₁' : Multiset ℕ).sum F' hF'
    rw [Finset.card_pair hm'_ne] at hcard_F'
    omega

/-- Recursive prefix-indexed construction of the greedy $B_h$-sequence. -/
noncomputable def greedyBhPrefix (h : ℕ) :
    (k : ℕ) →
      { a : ℕ → ℕ //
        Set.IsAddSidonOfOrder (((Finset.range (k + 1)).image a : Finset ℕ) : Set ℕ) h 1 }
  | 0 => ⟨fun _ ↦ 0, by
      rcases eq_or_ne h 0 with rfl | hh
      · simp
      · have h1 : 1 ≤ h := Nat.pos_iff_ne_zero.mpr hh
        refine Set.Subsingleton.isAddSidonOfOrder ?_ (by omega)
        simp⟩
  | k + 1 =>
    let ⟨a, ha⟩ := greedyBhPrefix h k
    if hh : 1 ≤ h then
      let x := Nat.find (exists_isBhExt h hh a k ha)
      let hx : IsBhExt h a k x := Nat.find_spec (exists_isBhExt h hh a k ha)
      let b : ℕ → ℕ := fun i ↦ if i ≤ k then a i else x
      ⟨b, by
        have himg : (Finset.range (k + 2)).image b = insert x ((Finset.range (k + 1)).image a) := by
          ext y
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, b]
          constructor
          · rintro ⟨i, hi, rfl⟩
            by_cases hik : i ≤ k
            · right; exact ⟨i, Nat.lt_succ_of_le hik, by simp [hik]⟩
            · left; simp [hik]
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact ⟨k + 1, Nat.lt_succ_self (k + 1), by simp⟩
            · have hik : i ≤ k := Nat.lt_succ_iff.mp hi
              exact ⟨i, lt_trans hi (Nat.lt_succ_self (k + 1)), by simp [hik]⟩
        rw [himg]
        exact hx.2⟩
    else ⟨id, by
      have hh0 : h = 0 := by omega
      subst hh0; simp⟩

/-- The $k$-th element $\gamma_k(h)$ of the greedy $B_h$-set (`\gamma_0 = 0`, `\gamma_1 = 1`, etc.),
defined for `h ≥ 1`. -/
noncomputable def greedyBhSeq (h k : ℕ) : ℕ :=
  (greedyBhPrefix h k).1 k

/-- Definitional equality for `greedyBhSeq`. -/
theorem greedyBhSeq_def (h k : ℕ) :
    greedyBhSeq h k = (greedyBhPrefix h k).1 k :=
  rfl

private lemma greedyBhPrefix_succ_apply {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    (greedyBhPrefix h (k + 1)).1 (k + 1) =
      Nat.find (exists_isBhExt h hh (greedyBhPrefix h k).1 k (greedyBhPrefix h k).2) := by
  simp [greedyBhPrefix, hh]

private lemma greedyBhPrefix_agree {h : ℕ} (hh : 1 ≤ h) :
    ∀ (k i : ℕ), i ≤ k → (greedyBhPrefix h k).1 i = greedyBhSeq h i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := Nat.le_zero.mp hi
    subst this
    rfl
  | succ k ih =>
    intro i hi
    by_cases hik : i ≤ k
    · have hval : (greedyBhPrefix h (k + 1)).1 i = (greedyBhPrefix h k).1 i := by
        simp [greedyBhPrefix, hh, hik]
      rw [hval, ih i hik]
    · have hik_eq : i = k + 1 := by omega
      subst hik_eq
      rfl

/-- $\gamma_0(h) = 0$ for all `h`. -/
@[simp]
theorem greedyBhSeq_zero (h : ℕ) : greedyBhSeq h 0 = 0 :=
  rfl

/-- For $h \ge 1$ and $k \ge 0$, the prefix $\{\gamma_0(h), \dots, \gamma_k(h)\}$ is a
$B_h[1]$-set. -/
theorem isAddSidonOfOrder_greedyBhSeq_range {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    Set.IsAddSidonOfOrder
      (((Finset.range (k + 1)).image (greedyBhSeq h) : Finset ℕ) : Set ℕ) h 1 := by
  have himg : (Finset.range (k + 1)).image (greedyBhSeq h) =
      (Finset.range (k + 1)).image (greedyBhPrefix h k).1 := by
    refine Finset.image_congr fun i hi ↦ ?_
    exact (greedyBhPrefix_agree hh k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm
  rw [himg]
  exact (greedyBhPrefix h k).2

/-- Step characterization: for $h \ge 1$, $\gamma_{k+1}(h)$ is the least integer `x` extending
`greedyBhSeq h 0, ..., greedyBhSeq h k` into a $B_h$-set. -/
theorem greedyBhSeq_succ_spec {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    IsBhExt h (greedyBhSeq h) k (greedyBhSeq h (k + 1)) ∧
      ∀ x < greedyBhSeq h (k + 1), ¬ IsBhExt h (greedyBhSeq h) k x := by
  have hpref : greedyBhSeq h (k + 1) =
      Nat.find (exists_isBhExt h hh (greedyBhPrefix h k).1 k (greedyBhPrefix h k).2) := by
    rw [greedyBhSeq_def]
    exact greedyBhPrefix_succ_apply hh k
  have himg : (Finset.range (k + 1)).image (greedyBhPrefix h k).1 =
      (Finset.range (k + 1)).image (greedyBhSeq h) := by
    refine Finset.image_congr fun i hi ↦ ?_
    exact greedyBhPrefix_agree hh k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hcongr (x : ℕ) :
      IsBhExt h (greedyBhPrefix h k).1 k x ↔ IsBhExt h (greedyBhSeq h) k x := by
    simp only [IsBhExt, himg]
    refine and_congr (forall₂_congr fun i hi ↦ ?_) Iff.rfl
    rw [greedyBhPrefix_agree hh k i hi]
  rw [hpref]
  refine ⟨(hcongr _).mp (Nat.find_spec _), fun x hx ↦ ?_⟩
  rw [← hcongr x]
  exact Nat.find_min _ hx

/-- For $h \ge 1$, `greedyBhSeq h` is strictly increasing. -/
theorem strictMono_greedyBhSeq {h : ℕ} (hh : 1 ≤ h) : StrictMono (greedyBhSeq h) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  exact (greedyBhSeq_succ_spec hh k).1.1 k (le_refl k)

/-- $\gamma_1(h) = 1$ for all $h \ge 1$. -/
@[simp]
theorem greedyBhSeq_one {h : ℕ} (hh : 1 ≤ h) : greedyBhSeq h 1 = 1 := by
  have h01 : greedyBhSeq h 0 < greedyBhSeq h 1 := strictMono_greedyBhSeq hh (Nat.zero_lt_one)
  rw [greedyBhSeq_zero] at h01
  have hle : greedyBhSeq h 1 ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < greedyBhSeq h 1 := by omega
    have hnot := (greedyBhSeq_succ_spec hh 0).2 1 h1lt
    apply hnot
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have : i = 0 := Nat.le_zero.mp hi; subst this; simp
    · have himg : insert 1 ((Finset.range 1).image (greedyBhSeq h)) = ({0, 1} : Finset ℕ) := by
        ext y; simp [Finset.mem_insert]; tauto
      rw [himg]
      intro p F hFp
      by_contra hcard
      have h2 : 2 ≤ F.card := by omega
      obtain ⟨m₁, hm₁, m₂, hm₂, hmne⟩ :=
        Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
      have hsplit01 (m : Sym ℕ h) (hm : m ∈ F) :
          (m : Multiset ℕ) = Multiset.replicate ((m : Multiset ℕ).count 0) 0 +
            Multiset.replicate ((m : Multiset ℕ).count 1) 1 := by
        have hmem : ∀ z ∈ (m : Multiset ℕ), z = 0 ∨ z = 1 := fun z hz ↦ by
          simpa using (hFp m hm).1 z (Sym.mem_coe.mp hz)
        ext z
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        rcases eq_or_ne z 0 with rfl | hz0
        · simp
        · rcases eq_or_ne z 1 with rfl | hz1
          · simp [Ne.symm hz0]
          · have hz_not : z ∉ (m : Multiset ℕ) := fun hz ↦ (hmem z hz).elim hz0 hz1
            simp [Multiset.count_eq_zero.mpr hz_not, Ne.symm hz0, Ne.symm hz1]
      have hsum_count (m : Sym ℕ h) (hm : m ∈ F) :
          (m : Multiset ℕ).sum = (m : Multiset ℕ).count 1 := by
        conv_lhs => rw [hsplit01 m hm]
        simp
      have hc_eq : (m₁ : Multiset ℕ).count 1 = (m₂ : Multiset ℕ).count 1 := by
        have := (hFp m₁ hm₁).2.trans (hFp m₂ hm₂).2.symm
        rwa [hsum_count m₁ hm₁, hsum_count m₂ hm₂] at this
      have hc₀_eq : (m₁ : Multiset ℕ).count 0 = (m₂ : Multiset ℕ).count 0 := by
        have hlen₁ := congrArg Multiset.card (hsplit01 m₁ hm₁)
        have hlen₂ := congrArg Multiset.card (hsplit01 m₂ hm₂)
        simp only [Multiset.card_add, Multiset.card_replicate] at hlen₁ hlen₂
        have hc1 : (m₁ : Multiset ℕ).card = h := m₁.2
        have hc2 : (m₂ : Multiset ℕ).card = h := m₂.2
        omega
      apply hmne
      ext z
      rcases eq_or_ne z 0 with rfl | hz0
      · exact hc₀_eq
      · rcases eq_or_ne z 1 with rfl | hz1
        · exact hc_eq
        · have hz₁ : z ∉ (m₁ : Multiset ℕ) := fun hz ↦ by
            have := (hFp m₁ hm₁).1 z (Sym.mem_coe.mp hz)
            simp [hz0, hz1] at this
          have hz₂ : z ∉ (m₂ : Multiset ℕ) := fun hz ↦ by
            have := (hFp m₂ hm₂).1 z (Sym.mem_coe.mp hz)
            simp [hz0, hz1] at this
          rw [Multiset.count_eq_zero.mpr hz₁, Multiset.count_eq_zero.mpr hz₂]
  omega

/-- The infinite greedy $B_h$-set $\mathcal{G}(h) = \{\gamma_0(h), \gamma_1(h), \dots\}$. -/
noncomputable def greedyBhSet (h : ℕ) : Set ℕ :=
  Set.range (greedyBhSeq h)

/-- Definitional equality for `greedyBhSet`. -/
theorem greedyBhSet_def (h : ℕ) : greedyBhSet h = Set.range (greedyBhSeq h) :=
  rfl

@[simp]
theorem mem_greedyBhSet_iff {h x : ℕ} : x ∈ greedyBhSet h ↔ ∃ k : ℕ, greedyBhSeq h k = x :=
  Iff.rfl

/-- For $h \ge 1$, $\mathcal{G}(h)$ is a $B_h$-set. -/
theorem isAddSidonOfOrder_greedyBhSet {h : ℕ} (hh : 1 ≤ h) :
    Set.IsAddSidonOfOrder (greedyBhSet h) h 1 := by
  intro p F hF
  classical
  have hexists_bound : ∃ K : ℕ, ∀ m ∈ F, ∀ z ∈ m, ∃ i ≤ K, greedyBhSeq h i = z := by
    have : ∀ m ∈ F, ∃ K_m : ℕ, ∀ z ∈ m, ∃ i ≤ K_m, greedyBhSeq h i = z := by
      intro m hm
      refine ⟨(m : Multiset ℕ).toFinset.sup fun z ↦
        if hz : z ∈ greedyBhSet h then Classical.choose hz else 0, fun z hz ↦ ?_⟩
      have hzG : z ∈ greedyBhSet h := (hF m hm).1 z hz
      refine ⟨Classical.choose hzG, ?_, Classical.choose_spec hzG⟩
      have hzm : z ∈ (m : Multiset ℕ).toFinset := Multiset.mem_toFinset.mpr (Sym.mem_coe.mpr hz)
      simpa [hzG] using
        Finset.le_sup (f := fun w ↦ if hw : w ∈ greedyBhSet h then Classical.choose hw else 0) hzm
    choose f hf using this
    refine ⟨F.sup (fun m ↦ if hm : m ∈ F then f m hm else 0), fun m hm z hz ↦ ?_⟩
    obtain ⟨i, hi, hiz⟩ := hf m hm z hz
    refine ⟨i, le_trans hi ?_, hiz⟩
    simpa [hm] using Finset.le_sup (f := fun m ↦ if hm : m ∈ F then f m hm else 0) hm
  obtain ⟨K, hK⟩ := hexists_bound
  refine isAddSidonOfOrder_greedyBhSeq_range hh K p F fun m hm ↦ ⟨fun z hz ↦ ?_, (hF m hm).2⟩
  obtain ⟨i, hi, rfl⟩ := hK m hm z hz
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)

/-- At $h = 1$, every subset is a $B_1$-set and $\gamma_k(1) = k$ for all $k \ge 0$
(`main.tex` lines 117, 121). -/
@[simp]
theorem greedyBhSeq_one_left (k : ℕ) : greedyBhSeq 1 k = k := by
  induction k with
  | zero => exact greedyBhSeq_zero 1
  | succ k ih =>
    have hh : 1 ≤ 1 := le_rfl
    obtain ⟨hext, hmin⟩ := greedyBhSeq_succ_spec hh k
    have hgt : k < greedyBhSeq 1 (k + 1) := by
      simpa [ih] using hext.1 k (le_refl k)
    have hle : greedyBhSeq 1 (k + 1) ≤ k + 1 := by
      by_contra hlt
      refine hmin (k + 1) (not_le.mp hlt) ⟨fun i hi ↦ ?_, Set.isAddSidonOfOrder_one (le_refl 1)⟩
      have hle_i : greedyBhSeq 1 i ≤ greedyBhSeq 1 k := (strictMono_greedyBhSeq hh).monotone hi
      omega
    omega

/-- Diameter of the $(k+1)$-element greedy prefix $\{\gamma_0(h), \dots, \gamma_k(h)\}$ in `ℤ`:
for $h \ge 1$, $\mathrm{diam}\{\gamma_0(h), \dots, \gamma_k(h)\} = 1 + \gamma_k(h)$. -/
theorem intDiam_greedyBhSeq_range {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    intDiam ((Finset.range (k + 1)).image (fun i ↦ (greedyBhSeq h i : ℤ))) =
      1 + (greedyBhSeq h k : ℤ) := by
  let A : Finset ℤ := (Finset.range (k + 1)).image (fun i ↦ (greedyBhSeq h i : ℤ))
  have hne : A.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k),
    by simp⟩⟩
  rw [intDiam_of_nonempty hne]
  have hmax : A.max' hne = (greedyBhSeq h k : ℤ) := by
    refine le_antisymm (Finset.max'_le A hne _ fun y hy ↦ ?_)
      (Finset.le_max' A _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k),
        rfl⟩))
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    exact_mod_cast (strictMono_greedyBhSeq hh).monotone
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hmin : A.min' hne = 0 := by
    refine le_antisymm
      (Finset.min'_le A _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k),
        by simp⟩))
      (Finset.le_min' A hne _ fun y hy ↦ ?_)
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact Int.natCast_nonneg _
  rw [hmax, hmin, sub_zero]

/-- Lexicographic minimality of the greedy $B_h$-set (`main.tex` lines 116, 231): for $h \ge 1$,
$\gamma(h)$ is strictly lexicographically smaller (`Pi.Lex`) than every other strictly increasing
sequence of natural numbers whose range is a $B_h$-set. -/
theorem greedyBhSeq_lex_min {h : ℕ} (hh : 1 ≤ h) {a : ℕ → ℕ} (ha_mono : StrictMono a)
    (ha_sidon : Set.IsAddSidonOfOrder (Set.range a) h 1) (hne : a ≠ greedyBhSeq h) :
    Pi.Lex (· < ·) (· < ·) (greedyBhSeq h) a := by
  classical
  have hex : ∃ k : ℕ, a k ≠ greedyBhSeq h k := Function.ne_iff.mp hne
  let k := Nat.find hex
  have hk_ne : a k ≠ greedyBhSeq h k := Nat.find_spec hex
  have hk_eq : ∀ i < k, a i = greedyBhSeq h i := fun i hi ↦ by_contra fun h ↦ Nat.find_min hex hi h
  refine ⟨k, fun i hi ↦ (hk_eq i hi).symm, ?_⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0, greedyBhSeq_zero] at hk_ne ⊢
    exact Nat.pos_of_ne_zero hk_ne
  · let m := k - 1
    have hkm : k = m + 1 := (Nat.sub_add_cancel hk_pos).symm
    rw [hkm] at hk_ne ⊢
    have hext : IsBhExt h (greedyBhSeq h) m (a (m + 1)) := by
      refine ⟨fun i hi ↦ ?_, ha_sidon.mono fun z hz ↦ ?_⟩
      · rw [← hk_eq i (by omega)]
        exact ha_mono (by omega)
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
        rcases hz with rfl | ⟨i, hi, rfl⟩
        · exact ⟨m + 1, rfl⟩
        · exact ⟨i, hk_eq i (by omega)⟩
    have hnot_lt : ¬ a (m + 1) < greedyBhSeq h (m + 1) :=
      fun hlt ↦ (greedyBhSeq_succ_spec hh m).2 (a (m + 1)) hlt hext
    exact lt_of_le_of_ne (not_lt.mp hnot_lt) hk_ne.symm

/-- Bridge to the Mian–Chowla greedy Sidon sequence (`main.tex` line 134,
`\cite{1944.Mian&Chowla}`): for every $k \ge 0$, $\gamma_k(2) + 1$ equals `Nat.mianChowlaSeq k`. -/
theorem greedyBhSeq_two_add_one_eq_mianChowlaSeq (k : ℕ) :
    greedyBhSeq 2 k + 1 = Nat.mianChowlaSeq k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · simp
    · have hh : 1 ≤ 2 := by decide
      have hext_iff (x : ℕ) :
          IsBhExt 2 (greedyBhSeq 2) m x ↔ Nat.IsSidonExt Nat.mianChowlaSeq (m + 1) (x + 1) := by
        rw [isBhExt_iff, Set.isAddSidonOfOrder_two_one_iff_isAddSidon, Nat.isSidonExt_iff]
        have hlt_iff : (∀ i ≤ m, greedyBhSeq 2 i < x) ↔
            ∀ i < m + 1, Nat.mianChowlaSeq i < x + 1 := by
          refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
          · rw [← ih i hi]
            exact Nat.succ_lt_succ (h i (Nat.lt_succ_iff.mp hi))
          · have := h i (Nat.lt_succ_of_le hi)
            rw [← ih i (Nat.lt_succ_of_le hi)] at this
            omega
        refine ⟨fun ⟨hlt, hsid⟩ ↦ ⟨hlt_iff.mp hlt, Nat.succ_pos x, fun i hi j hj l hl heq ↦ ?_⟩,
          fun ⟨hlt, _, hcol⟩ ↦ ⟨hlt_iff.mpr hlt, ?_⟩⟩
        · rw [← ih i hi, ← ih j hj, ← ih l hl] at heq
          have heq0 : greedyBhSeq 2 i + greedyBhSeq 2 j = greedyBhSeq 2 l + x := by omega
          have hmem (t : ℕ) (ht : t < m + 1) :
              greedyBhSeq 2 t ∈
                ((insert x ((Finset.range (m + 1)).image (greedyBhSeq 2)) : Finset ℕ) : Set ℕ) :=
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩))
          have hx_mem : x ∈
              ((insert x ((Finset.range (m + 1)).image (greedyBhSeq 2)) : Finset ℕ) : Set ℕ) :=
            Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
          rcases hsid (hmem i hi) (hmem j hj) (hmem l hl) hx_mem heq0 with ⟨_, hjx⟩ | ⟨hix, _⟩
          · exact (hlt j (Nat.lt_succ_iff.mp hj)).ne hjx
          · exact (hlt i (Nat.lt_succ_iff.mp hi)).ne hix
        · intro a ha b hb c hc d hd habcd
          have hlt' := hlt_iff.mpr hlt
          have hmem_iff (z : ℕ) :
              z ∈ ((insert x ((Finset.range (m + 1)).image (greedyBhSeq 2)) : Finset ℕ) : Set ℕ) ↔
                z = x ∨ ∃ i < m + 1, greedyBhSeq 2 i = z := by
            simp
          rcases (hmem_iff a).mp ha with rfl | ⟨ia, hia, rfl⟩ <;>
            rcases (hmem_iff b).mp hb with rfl | ⟨ib, hib, rfl⟩ <;>
            rcases (hmem_iff c).mp hc with rfl | ⟨ic, hic, rfl⟩ <;>
            rcases (hmem_iff d).mp hd with rfl | ⟨id', hid, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · have := hlt' id' (Nat.lt_succ_iff.mp hid); omega
          · have := hlt' ic (Nat.lt_succ_iff.mp hic); omega
          · have h1 := hlt' ic (Nat.lt_succ_iff.mp hic)
            have h2 := hlt' id' (Nat.lt_succ_iff.mp hid); omega
          · have := hlt' ib (Nat.lt_succ_iff.mp hib); omega
          · exact Or.inl ⟨rfl, by omega⟩
          · exact Or.inr ⟨rfl, by omega⟩
          · exfalso
            refine hcol ic hic id' hid ib hib ?_
            rw [← ih ic hic, ← ih id' hid, ← ih ib hib]; omega
          · have := hlt' ia (Nat.lt_succ_iff.mp hia); omega
          · exact Or.inr ⟨by omega, rfl⟩
          · exact Or.inl ⟨by omega, rfl⟩
          · exfalso
            refine hcol ic hic id' hid ia hia ?_
            rw [← ih ic hic, ← ih id' hid, ← ih ia hia]; omega
          · have h1 := hlt' ia (Nat.lt_succ_iff.mp hia)
            have h2 := hlt' ib (Nat.lt_succ_iff.mp hib); omega
          · exfalso
            refine hcol ia hia ib hib id' hid ?_
            rw [← ih ia hia, ← ih ib hib, ← ih id' hid]; omega
          · exfalso
            refine hcol ia hia ib hib ic hic ?_
            rw [← ih ia hia, ← ih ib hib, ← ih ic hic]; omega
          · have hpref := (Set.isAddSidonOfOrder_two_one_iff_isAddSidon).mp
              (isAddSidonOfOrder_greedyBhSeq_range hh m)
            have hmem_p (t : ℕ) (ht : t < m + 1) :
                greedyBhSeq 2 t ∈
                  (((Finset.range (m + 1)).image (greedyBhSeq 2) : Finset ℕ) : Set ℕ) :=
              Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
            exact hpref (hmem_p ia hia) (hmem_p ib hib) (hmem_p ic hic) (hmem_p id' hid) habcd
      obtain ⟨hext_g, hmin_g⟩ := greedyBhSeq_succ_spec hh m
      rw [Nat.mianChowlaSeq_eq_greedySidonNext]
      symm
      refine Nat.greedySidonNext_eq_of_isSidonExt_of_min ((hext_iff _).mp hext_g) fun y hy hy_ext ↦
        ?_
      have hy_pos : 0 < y := hy_ext.pos
      exact hmin_g (y - 1) (by omega) ((hext_iff (y - 1)).mpr (by rwa [Nat.sub_add_cancel hy_pos]))

end GreedyBhConstruction

section ForbiddenSetsAndMex

/-- The rational forbidden set $F_r^{(k)}(h)$ from line `\eqref{eq:F_r}` of Section 3 (`main.tex`
line 235), formalized in `ℚ` as
$$F_r^{(k)}(h) = \left\{\frac{1}{r} \sum_{i=1}^k \gamma_i(h)(m_i - m'_i) : \sum_{i=1}^k m_i \le h,
\sum_{i=1}^k m'_i \le h - r\right\}.$$ -/
noncomputable def greedyBhForbiddenFrac (h k r : ℕ) : Set ℚ :=
  { q : ℚ | ∃ m m' : Fin k → ℕ,
    (∑ i, m i ≤ h) ∧ (∑ i, m' i ≤ h - r) ∧
      q = (1 / (r : ℚ)) * ∑ i, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) }

/-- Definitional equality for `greedyBhForbiddenFrac`. -/
theorem greedyBhForbiddenFrac_def (h k r : ℕ) :
    greedyBhForbiddenFrac h k r =
      { q : ℚ | ∃ m m' : Fin k → ℕ,
        (∑ i, m i ≤ h) ∧ (∑ i, m' i ≤ h - r) ∧
          q = (1 / (r : ℚ)) * ∑ i, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) } :=
  rfl

@[simp]
theorem mem_greedyBhForbiddenFrac_iff {h k r : ℕ} {q : ℚ} :
    q ∈ greedyBhForbiddenFrac h k r ↔
      ∃ m m' : Fin k → ℕ,
        (∑ i, m i ≤ h) ∧ (∑ i, m' i ≤ h - r) ∧
          q = (1 / (r : ℚ)) * ∑ i, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) :=
  Iff.rfl

/-- The rational union forbidden set $F^{(k)}(h) = \bigcup_{r=1}^h F_r^{(k)}(h) \subseteq
\mathbb{Q}$ from line `\eqref{eq:F}` of Section 3 (`main.tex` line 236). -/
noncomputable def greedyBhForbiddenRat (h k : ℕ) : Set ℚ :=
  ⋃ r ∈ Set.Icc 1 h, greedyBhForbiddenFrac h k r

/-- Definitional equality for `greedyBhForbiddenRat`. -/
theorem greedyBhForbiddenRat_def (h k : ℕ) :
    greedyBhForbiddenRat h k = ⋃ r ∈ Set.Icc 1 h, greedyBhForbiddenFrac h k r :=
  rfl

@[simp]
theorem mem_greedyBhForbiddenRat_iff {h k : ℕ} {q : ℚ} :
    q ∈ greedyBhForbiddenRat h k ↔ ∃ r ∈ Set.Icc 1 h, q ∈ greedyBhForbiddenFrac h k r := by
  simp [greedyBhForbiddenRat]

/-- The natural-number slice $F^{(k)}(h) \cap \mathbb{N}$ of the union forbidden set
$F^{(k)}(h) = \bigcup_{r=1}^h F_r^{(k)}(h)$. -/
noncomputable def greedyBhForbidden (h k : ℕ) : Set ℕ :=
  { x : ℕ | ∃ r ∈ Set.Icc 1 h, (x : ℚ) ∈ greedyBhForbiddenFrac h k r }

/-- Definitional equality for `greedyBhForbidden`. -/
theorem greedyBhForbidden_def (h k : ℕ) :
    greedyBhForbidden h k =
      { x : ℕ | ∃ r ∈ Set.Icc 1 h, (x : ℚ) ∈ greedyBhForbiddenFrac h k r } :=
  rfl

@[simp]
theorem mem_greedyBhForbidden_iff {h k x : ℕ} :
    x ∈ greedyBhForbidden h k ↔ ∃ r ∈ Set.Icc 1 h, (x : ℚ) ∈ greedyBhForbiddenFrac h k r :=
  Iff.rfl

/-- Compatibility between `greedyBhForbidden` and `greedyBhForbiddenRat`. -/
theorem mem_greedyBhForbidden_iff_rat {h k x : ℕ} :
    x ∈ greedyBhForbidden h k ↔ (x : ℚ) ∈ greedyBhForbiddenRat h k := by
  simp

private lemma greedyBhForbidden_of_not_isAddSidonOfOrder_insert {h k x : ℕ} (hh : 1 ≤ h)
    (hx_not_mem : ∀ i ≤ k, x ≠ greedyBhSeq h i)
    (hfail : ¬ Set.IsAddSidonOfOrder
      ((insert x ((Finset.range (k + 1)).image (greedyBhSeq h)) : Finset ℕ) : Set ℕ) h 1) :
    x ∈ greedyBhForbidden h k := by
  classical
  let A : Finset ℕ := (Finset.range (k + 1)).image (greedyBhSeq h)
  have hnot_le : ¬ ∀ p : ℕ, ∀ F : Finset (Sym ℕ h),
      (∀ m ∈ F, (∀ a ∈ m, a ∈ ((insert x A : Finset ℕ) : Set ℕ)) ∧ (m : Multiset ℕ).sum = p) →
        F.card ≤ 1 := hfail
  push Not at hnot_le
  obtain ⟨p, F, hFp, hFcard⟩ := hnot_le
  obtain ⟨m₁, hm₁, m₂, hm₂, hmne⟩ := Finset.one_lt_card.mp hFcard
  have hc_ne : (m₁ : Multiset ℕ).count x ≠ (m₂ : Multiset ℕ).count x := by
    intro hcnt
    let c := (m₁ : Multiset ℕ).count x
    let r₁ : Multiset ℕ := (m₁ : Multiset ℕ).filter (· ≠ x)
    let r₂ : Multiset ℕ := (m₂ : Multiset ℕ).filter (· ≠ x)
    have hsplit₁ := multiset_split_count (m₁ : Multiset ℕ) x
    have hsplit₂ := multiset_split_count (m₂ : Multiset ℕ) x
    have hr₁_card : r₁.card = h - c := by
      have h1 := congrArg Multiset.card hsplit₁
      rw [Multiset.card_add, Multiset.card_replicate] at h1
      have hm1c : (m₁ : Multiset ℕ).card = h := m₁.2
      rw [hm1c] at h1
      change h = c + r₁.card at h1
      omega
    have hr₂_card : r₂.card = h - c := by
      have h1 := congrArg Multiset.card hsplit₂
      rw [Multiset.card_add, Multiset.card_replicate] at h1
      have hm2c : (m₂ : Multiset ℕ).card = h := m₂.2
      rw [hm2c] at h1
      change h = (m₂ : Multiset ℕ).count x + r₂.card at h1
      omega
    have hc_le : c ≤ h := by
      simpa [c, m₁.2] using Multiset.count_le_card x (m₁ : Multiset ℕ)
    let m₁' : Sym ℕ h := ⟨Multiset.replicate c 0 + r₁, by
      rw [Multiset.card_add, Multiset.card_replicate, hr₁_card]; omega⟩
    let m₂' : Sym ℕ h := ⟨Multiset.replicate c 0 + r₂, by
      rw [Multiset.card_add, Multiset.card_replicate, hr₂_card]; omega⟩
    have hm_mem (m : Sym ℕ h) (hm : m ∈ F) : ∀ z ∈ m, z ∈ insert x A := fun z hz ↦ by
      simpa [A] using (hFp m hm).1 z hz
    have hr_A (m : Sym ℕ h) (hm : m ∈ F) : ∀ z ∈ (m : Multiset ℕ).filter (· ≠ x), z ∈ A := by
      intro z hz
      rw [Multiset.mem_filter] at hz
      exact (Finset.mem_insert.mp (hm_mem m hm z (Sym.mem_coe.mp hz.1))).resolve_left hz.2
    have hm'_mem (r : Multiset ℕ) (hr : ∀ z ∈ r, z ∈ A) :
        ∀ z ∈ (Multiset.replicate c 0 + r), z ∈ (A : Set ℕ) := by
      intro z hz
      rcases Multiset.mem_add.mp hz with hrep | hrz
      · obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hrep
        exact Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k), greedyBhSeq_zero h⟩)
      · exact Finset.mem_coe.mpr (hr z hrz)
    have hsum_eq : (m₁ : Multiset ℕ).sum = (m₂ : Multiset ℕ).sum :=
      (hFp m₁ hm₁).2.trans (hFp m₂ hm₂).2.symm
    have hs₁ : (m₁ : Multiset ℕ).sum = c * x + r₁.sum := by
      conv_lhs => rw [hsplit₁]
      simp [c, r₁]
    have hs₂ : (m₂ : Multiset ℕ).sum = c * x + r₂.sum := by
      conv_lhs => rw [hsplit₂]
      simp [c, r₂, hcnt]
    have hsum'_eq : (m₁' : Multiset ℕ).sum = (m₂' : Multiset ℕ).sum := by
      have hr_sum : r₁.sum = r₂.sum := by omega
      simp [m₁', m₂', hr_sum]
    have hm'_ne : m₁' ≠ m₂' := by
      intro heq
      have hmult : r₁ = r₂ := by
        have := congrArg Sym.toMultiset heq
        simpa [m₁', m₂'] using this
      apply hmne
      ext y
      by_cases hy : y = x
      · subst hy; exact hcnt
      · have := congrArg (Multiset.count y) hmult
        simpa [r₁, r₂, hy] using this
    have hcard := isAddSidonOfOrder_greedyBhSeq_range hh k (m₁' : Multiset ℕ).sum {m₁', m₂'}
      fun m hm ↦ by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact ⟨hm'_mem r₁ (hr_A m₁ hm₁), rfl⟩
        · rw [Finset.mem_singleton] at hm'
          subst hm'
          exact ⟨hm'_mem r₂ (hr_A m₂ hm₂), hsum'_eq.symm⟩
    rw [Finset.card_pair hm'_ne] at hcard
    omega
  suffices hmain : ∀ mA mB : Sym ℕ h, mA ∈ F → mB ∈ F →
      (mA : Multiset ℕ).count x < (mB : Multiset ℕ).count x → x ∈ greedyBhForbidden h k by
    rcases lt_or_gt_of_ne hc_ne with hlt | hlt
    · exact hmain m₁ m₂ hm₁ hm₂ hlt
    · exact hmain m₂ m₁ hm₂ hm₁ hlt
  intro mA mB hmA hmB hcnt_lt
  let cA := (mA : Multiset ℕ).count x
  let cB := (mB : Multiset ℕ).count x
  let r := cB - cA
  have hr1 : 1 ≤ r := by omega
  have hcB_le : cB ≤ h := by
    simpa [cB, mB.2] using Multiset.count_le_card x (mB : Multiset ℕ)
  have hrh : r ≤ h := by omega
  let m : Fin k → ℕ := fun i ↦ (mA : Multiset ℕ).count (greedyBhSeq h (i.1 + 1))
  let m' : Fin k → ℕ := fun i ↦ (mB : Multiset ℕ).count (greedyBhSeq h (i.1 + 1))
  have hinj : Function.Injective (fun i : Fin k ↦ greedyBhSeq h (i.1 + 1)) := by
    intro i j hij
    ext
    have := (strictMono_greedyBhSeq hh).injective hij
    omega
  have hm_sum_le : ∑ i : Fin k, m i ≤ h := by
    rw [← Finset.sum_image (f := fun z ↦ (mA : Multiset ℕ).count z)
      (g := fun i : Fin k ↦ greedyBhSeq h (i.1 + 1)) (fun i _ j _ h ↦ hinj h)]
    calc ∑ z ∈ (Finset.univ : Finset (Fin k)).image (fun i ↦ greedyBhSeq h (i.1 + 1)),
          (mA : Multiset ℕ).count z
        ≤ (mA : Multiset ℕ).card := sum_count_le_card_of_multiset _ _
      _ = h := mA.2
  have hm'_sum_le : ∑ i : Fin k, m' i ≤ h - r := by
    have hx_not : x ∉ (Finset.univ : Finset (Fin k)).image (fun i ↦ greedyBhSeq h (i.1 + 1)) := by
      intro hx'
      rcases Finset.mem_image.mp hx' with ⟨i, _, hi⟩
      exact hx_not_mem (i.1 + 1) (by omega) hi.symm
    let S := insert x ((Finset.univ : Finset (Fin k)).image (fun i ↦ greedyBhSeq h (i.1 + 1)))
    have hsumS : ∑ z ∈ S, (mB : Multiset ℕ).count z ≤ h :=
      (sum_count_le_card_of_multiset (mB : Multiset ℕ) S).trans_eq mB.2
    rw [Finset.sum_insert hx_not, Finset.sum_image (fun i _ j _ h ↦ hinj h)] at hsumS
    change cB + ∑ i : Fin k, m' i ≤ h at hsumS
    omega
  have hsum_nat (m₀ : Sym ℕ h) (hm₀ : m₀ ∈ F) :
      (m₀ : Multiset ℕ).sum = (m₀ : Multiset ℕ).count x * x +
        ∑ i : Fin k,
          greedyBhSeq h (i.1 + 1) * (m₀ : Multiset ℕ).count (greedyBhSeq h (i.1 + 1)) := by
    have hsub : ∀ z ∈ (m₀ : Multiset ℕ), z ∈ insert x A :=
      fun z hz ↦ by simpa [A] using (hFp m₀ hm₀).1 z (Sym.mem_coe.mp hz)
    let S :=
      insert x ((Finset.univ : Finset (Fin k)).image (fun i ↦ greedyBhSeq h (i.1 + 1)))
    have h0_split : ∀ z ∈ (m₀ : Multiset ℕ), z = 0 ∨ z ∈ S := by
      intro z hz
      rcases Finset.mem_insert.mp (hsub z hz) with rfl | hzA
      · right; exact Finset.mem_insert_self _ _
      · rcases Finset.mem_image.mp hzA with ⟨i, hi, rfl⟩
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
        · left; exact greedyBhSeq_zero h
        · right
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i - 1, by
            have := Finset.mem_range.mp hi; omega⟩, Finset.mem_univ _, by
              simp [Nat.sub_add_cancel hipos]⟩)
    have hsum_S : (m₀ : Multiset ℕ).sum = ∑ z ∈ S, (m₀ : Multiset ℕ).count z * z := by
      have hdecomp : (m₀ : Multiset ℕ) =
          Multiset.replicate ((m₀ : Multiset ℕ).count 0) 0 +
            ∑ z ∈ S, Multiset.replicate ((m₀ : Multiset ℕ).count z) z := by
        have hx0 : 0 ∉ S := by
          intro h0S
          rcases Finset.mem_insert.mp h0S with h0x | h0im
          · exact hx_not_mem 0 (Nat.zero_le k) h0x.symm
          · rcases Finset.mem_image.mp h0im with ⟨i, _, hi⟩
            have hlt := strictMono_greedyBhSeq hh (Nat.zero_lt_succ i.1)
            rw [greedyBhSeq_zero, hi] at hlt
            exact absurd rfl (ne_of_lt hlt)
        ext z
        rw [Multiset.count_add, Multiset.count_replicate]
        have hsum_cnt : (∑ y ∈ S, Multiset.replicate ((m₀ : Multiset ℕ).count y) y).count z =
            if z ∈ S then (m₀ : Multiset ℕ).count z else 0 := by
          rw [Multiset.count_sum']
          simp only [Multiset.count_replicate]
          split_ifs with hzS
          · trans ∑ y ∈ S, if y = z then (m₀ : Multiset ℕ).count z else 0
            · refine Finset.sum_congr rfl fun y _ ↦ ?_
              split_ifs with h1 <;> simp_all [eq_comm]
            · simp [hzS]
          · refine Finset.sum_eq_zero fun y hy ↦ ?_
            split_ifs with h1
            · exact (hzS (h1 ▸ hy)).elim
            · rfl
        rw [hsum_cnt]
        by_cases hz0 : z = 0
        · subst hz0; simp [hx0]
        · by_cases hzS : z ∈ S
          · simp [Ne.symm hz0, hzS]
          · have hz_not : z ∉ (m₀ : Multiset ℕ) := fun hz ↦
              (h0_split z hz).elim hz0 hzS
            simp [Ne.symm hz0, hzS, Multiset.count_eq_zero.mpr hz_not]
      conv_lhs => rw [hdecomp]
      simp [Multiset.sum_sum]
    rw [hsum_S]
    have hx_not : x ∉ (Finset.univ : Finset (Fin k)).image (fun i ↦ greedyBhSeq h (i.1 + 1)) := by
      intro hx'
      rcases Finset.mem_image.mp hx' with ⟨i, _, hi⟩
      exact hx_not_mem (i.1 + 1) (by omega) hi.symm
    rw [Finset.sum_insert hx_not, Finset.sum_image (fun i _ j _ h ↦ hinj h)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsumA := hsum_nat mA hmA
  have hsumB := hsum_nat mB hmB
  have heqAB : (mA : Multiset ℕ).sum = (mB : Multiset ℕ).sum :=
    (hFp mA hmA).2.trans (hFp mB hmB).2.symm
  have hnat_eq : r * x + ∑ i : Fin k, greedyBhSeq h (i.1 + 1) * m' i =
      ∑ i : Fin k, greedyBhSeq h (i.1 + 1) * m i := by
    have hcx : cB * x = cA * x + r * x := by
      rw [← add_mul]
      congr 1
      omega
    change (mA : Multiset ℕ).sum = cA * x + ∑ i : Fin k, greedyBhSeq h (i.1 + 1) * m i at hsumA
    change (mB : Multiset ℕ).sum = cB * x + ∑ i : Fin k, greedyBhSeq h (i.1 + 1) * m' i at hsumB
    omega
  refine ⟨r, ⟨hr1, hrh⟩, m, m', hm_sum_le, hm'_sum_le, ?_⟩
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
  have hq_eq : (r : ℚ) * (x : ℚ) + ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * (m' i : ℚ) =
      ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * (m i : ℚ) := by
    exact_mod_cast hnat_eq
  have hq_diff : (r : ℚ) * (x : ℚ) =
      ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  field_simp [hr_pos.ne']
  linarith

/-- Lemma (`\label{lem:mex}`, `main.tex` line 242): for all $h \ge 1$ and $k \ge 0$, the $(k+1)$-st
positive element of the greedy $B_h$-set satisfies $\gamma_{k+1}(h) = \mathrm{mex}\, F^{(k)}(h)$. -/
theorem greedyBhSeq_succ_eq_mex {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    greedyBhSeq h (k + 1) = setMex (greedyBhForbidden h k) := by
  symm
  refine setMex_eq_of_notMem_of_min ?_ ?_
  · rintro ⟨r, hr, m, m', hm, hm', hq⟩
    have hr1 : 1 ≤ r := hr.1
    have hrh : r ≤ h := hr.2
    have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hsum_q : (r : ℚ) * (greedyBhSeq h (k + 1) : ℚ) +
        ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * (m' i : ℚ) =
        ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * (m i : ℚ) := by
      have h1 : (r : ℚ) * (greedyBhSeq h (k + 1) : ℚ) =
          ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) := by
        rw [hq]
        field_simp [hr_pos.ne']
      simp only [mul_sub, Finset.sum_sub_distrib] at h1
      linarith
    have hsum_nat : r * greedyBhSeq h (k + 1) +
        ∑ i : Fin k, greedyBhSeq h (i.1 + 1) * m' i =
        ∑ i : Fin k, greedyBhSeq h (i.1 + 1) * m i := by
      exact_mod_cast hsum_q
    let S : Multiset ℕ :=
      (∑ i : Fin k, Multiset.replicate (m i) (greedyBhSeq h (i.1 + 1))) +
        Multiset.replicate (h - ∑ i : Fin k, m i) 0
    let T : Multiset ℕ :=
      Multiset.replicate r (greedyBhSeq h (k + 1)) +
        (∑ i : Fin k, Multiset.replicate (m' i) (greedyBhSeq h (i.1 + 1))) +
        Multiset.replicate (h - r - ∑ i : Fin k, m' i) 0
    have hS_card : S.card = h := by
      have hcard_sum : (∑ i : Fin k, Multiset.replicate (m i) (greedyBhSeq h (i.1 + 1))).card =
          ∑ i : Fin k, m i := by
        simp [Multiset.card_sum]
      simp [S, hcard_sum]
      omega
    have hT_card : T.card = h := by
      have hcard_sum : (∑ i : Fin k, Multiset.replicate (m' i) (greedyBhSeq h (i.1 + 1))).card =
          ∑ i : Fin k, m' i := by
        simp [Multiset.card_sum]
      simp [T, hcard_sum]
      omega
    let mS : Sym ℕ h := ⟨S, hS_card⟩
    let mT : Sym ℕ h := ⟨T, hT_card⟩
    have hmS_mem : ∀ z ∈ mS, z ∈ (greedyBhSet h) := by
      intro z hz
      have hz' : z ∈ S := Sym.mem_coe.mp hz
      rcases Multiset.mem_add.mp hz' with h1 | h2
      · rcases Multiset.mem_sum.mp h1 with ⟨i, _, hi⟩
        obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hi
        exact ⟨i.1 + 1, rfl⟩
      · obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp h2
        exact ⟨0, greedyBhSeq_zero h⟩
    have hmT_mem : ∀ z ∈ mT, z ∈ (greedyBhSet h) := by
      intro z hz
      have hz' : z ∈ T := Sym.mem_coe.mp hz
      rcases Multiset.mem_add.mp hz' with h12 | h3
      · rcases Multiset.mem_add.mp h12 with h1 | h2
        · obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp h1
          exact ⟨k + 1, rfl⟩
        · rcases Multiset.mem_sum.mp h2 with ⟨i, _, hi⟩
          obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hi
          exact ⟨i.1 + 1, rfl⟩
      · obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp h3
        exact ⟨0, greedyBhSeq_zero h⟩
    have hsumS : (mS : Multiset ℕ).sum = ∑ i : Fin k, greedyBhSeq h (i.1 + 1) * m i := by
      have h1 : (∑ i : Fin k, Multiset.replicate (m i) (greedyBhSeq h (i.1 + 1))).sum =
          ∑ i : Fin k, greedyBhSeq h (i.1 + 1) * m i := by
        simp [Multiset.sum_sum, mul_comm]
      simp [mS, S, h1]
    have hsumT : (mT : Multiset ℕ).sum =
        r * greedyBhSeq h (k + 1) + ∑ i : Fin k, greedyBhSeq h (i.1 + 1) * m' i := by
      have h1 : (∑ i : Fin k, Multiset.replicate (m' i) (greedyBhSeq h (i.1 + 1))).sum =
          ∑ i : Fin k, greedyBhSeq h (i.1 + 1) * m' i := by
        simp [Multiset.sum_sum, mul_comm]
      simp [mT, T, h1, add_assoc]
    have hsums : (mS : Multiset ℕ).sum = (mT : Multiset ℕ).sum := by
      rw [hsumS, hsumT, hsum_nat]
    have hmne : mS ≠ mT := by
      intro heq
      have hc := congrArg (fun m : Sym ℕ h ↦ (m : Multiset ℕ).count (greedyBhSeq h (k + 1))) heq
      have hS_cnt : (mS : Multiset ℕ).count (greedyBhSeq h (k + 1)) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hz
        rcases Multiset.mem_add.mp hz with h1 | h2
        · rcases Multiset.mem_sum.mp h1 with ⟨i, _, hi⟩
          obtain ⟨_, hval⟩ := Multiset.mem_replicate.mp hi
          have hlt := strictMono_greedyBhSeq hh (show i.1 + 1 < k + 1 by omega)
          omega
        · obtain ⟨_, hval⟩ := Multiset.mem_replicate.mp h2
          have hlt := strictMono_greedyBhSeq hh (Nat.zero_lt_succ k)
          rw [greedyBhSeq_zero, hval] at hlt
          exact absurd rfl (ne_of_lt hlt)
      have hT_cnt : r ≤ (mT : Multiset ℕ).count (greedyBhSeq h (k + 1)) := by
        change r ≤ T.count (greedyBhSeq h (k + 1))
        simp only [T, Multiset.count_add, Multiset.count_replicate_self]
        omega
      omega
    have hcard := isAddSidonOfOrder_greedyBhSet hh (mS : Multiset ℕ).sum {mS, mT} fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact ⟨hmS_mem, rfl⟩
      · rw [Finset.mem_singleton] at hm'
        subst hm'
        exact ⟨hmT_mem, hsums.symm⟩
    rw [Finset.card_pair hmne] at hcard
    omega
  · intro x hx
    by_cases hx_le : ∃ i ≤ k, x = greedyBhSeq h i
    · obtain ⟨i, hi, rfl⟩ := hx_le
      rcases eq_or_lt_of_le (Nat.zero_le i) with hi0 | hipos
      · rw [← hi0, greedyBhSeq_zero]
        refine ⟨1, ⟨le_refl 1, hh⟩, fun _ ↦ 0, fun _ ↦ 0, by simp, by simp, by simp⟩
      · refine ⟨1, ⟨le_refl 1, hh⟩,
          fun j ↦ if j.1 + 1 = i then 1 else 0, fun _ ↦ 0, ?_, by simp, ?_⟩
        · calc ∑ j : Fin k, (if j.1 + 1 = i then 1 else 0)
              = ∑ j : Fin k, (if j = ⟨i - 1, by omega⟩ then 1 else 0) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hiff : j.1 + 1 = i ↔ j = ⟨i - 1, by omega⟩ := by
                  simp [Fin.ext_iff]; omega
                simp [hiff]
            _ = 1 := by simp
            _ ≤ h := hh
        · have hsum : ∑ j : Fin k, (greedyBhSeq h (j.1 + 1) : ℚ) *
              ((if j.1 + 1 = i then (1 : ℚ) else 0) - 0) = (greedyBhSeq h i : ℚ) := by
            trans ∑ j : Fin k, (if j = ⟨i - 1, by omega⟩ then (greedyBhSeq h i : ℚ) else 0)
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j.1 + 1 = i
              · have heq : j = ⟨i - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
                rw [heq]
                simp [Nat.sub_add_cancel hipos]
              · have hne : j ≠ ⟨i - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
                simp [hj, hne]
            · simp
          simp only [one_div, inv_one, one_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          exact hsum.symm
    · have hnot : ¬ IsBhExt h (greedyBhSeq h) k x := (greedyBhSeq_succ_spec hh k).2 x hx
      have hx_not_mem : ∀ i ≤ k, x ≠ greedyBhSeq h i := fun i hi hxeq ↦ hx_le ⟨i, hi, hxeq⟩
      have hfail : ¬ Set.IsAddSidonOfOrder
          ((insert x ((Finset.range (k + 1)).image (greedyBhSeq h)) : Finset ℕ) : Set ℕ) h 1 := by
        intro hsid
        apply hnot
        refine ⟨fun i hi ↦ ?_, hsid⟩
        have hxi : x ≠ greedyBhSeq h i := hx_not_mem i hi
        by_contra hlex
        have hlt_k : x < greedyBhSeq h k := by
          have h1 : x ≤ greedyBhSeq h i := not_lt.mp hlex
          have h2 : greedyBhSeq h i ≤ greedyBhSeq h k := (strictMono_greedyBhSeq hh).monotone hi
          exact lt_of_le_of_ne (le_trans h1 h2) (hx_not_mem k (le_refl k))
        have hex : ∃ j < k, greedyBhSeq h j < x ∧ x < greedyBhSeq h (j + 1) := by
          have h0 : greedyBhSeq h 0 < x := by
            rw [greedyBhSeq_zero]
            exact Nat.pos_of_ne_zero fun hz ↦
              hx_not_mem 0 (Nat.zero_le k) (hz.trans (greedyBhSeq_zero h).symm)
          let S := (Finset.range k).filter fun j ↦ x < greedyBhSeq h (j + 1)
          have hS : S.Nonempty := by
            have hk1 : 1 ≤ k := by
              by_contra hk0
              have hk_eq : k = 0 := by omega
              subst hk_eq
              rw [greedyBhSeq_zero] at hlt_k
              omega
            refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
            rwa [Nat.sub_add_cancel hk1]
          let j := S.min' hS
          have hj_mem := Finset.min'_mem S hS
          rw [Finset.mem_filter, Finset.mem_range] at hj_mem
          refine ⟨j, hj_mem.1, ?_, hj_mem.2⟩
          rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | hjpos
          · rwa [← hj0]
          · have hj1_not : j - 1 ∉ S := fun hm ↦
              Nat.not_le_of_gt (Nat.sub_lt hjpos Nat.one_pos) (Finset.min'_le S _ hm)
            rw [Finset.mem_filter, Finset.mem_range, not_and] at hj1_not
            have hle : greedyBhSeq h j ≤ x := by
              have := hj1_not (by omega)
              rw [Nat.sub_add_cancel hjpos] at this
              exact not_lt.mp this
            exact lt_of_le_of_ne hle (hx_not_mem j hj_mem.1.le).symm
        obtain ⟨j, hj_lt, hj_low, hj_high⟩ := hex
        have hnotj := (greedyBhSeq_succ_spec hh j).2 x hj_high
        apply hnotj
        refine ⟨fun t ht ↦ lt_of_le_of_lt ((strictMono_greedyBhSeq hh).monotone ht) hj_low, ?_⟩
        refine hsid.mono ?_
        intro z hz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz ⊢
        rcases hz with rfl | ⟨t, ht, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t, lt_trans ht (Nat.succ_lt_succ hj_lt), rfl⟩
      exact greedyBhForbidden_of_not_isAddSidonOfOrder_insert hh hx_not_mem hfail

/-- Nonemptiness of the complement of `greedyBhForbidden h k` for $h \ge 1$ (specifically,
$\gamma_{k+1}(h) \notin F^{(k)}(h)$), guarding `setMex`'s `sInf Sᶜ` from any empty-set default. -/
theorem nonempty_compl_greedyBhForbidden {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    (greedyBhForbidden h k)ᶜ.Nonempty := by
  refine ⟨greedyBhSeq h (k + 1), fun hmem ↦ ?_⟩
  rcases hmem with ⟨r, hr, m, m', hm, hm', hq⟩
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr.1
  have hsum_q : (r : ℚ) * (greedyBhSeq h (k + 1) : ℚ) +
      ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * (m' i : ℚ) =
      ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * (m i : ℚ) := by
    have h1 : (r : ℚ) * (greedyBhSeq h (k + 1) : ℚ) =
        ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) := by
      rw [hq]; field_simp [hr_pos.ne']
    simp only [mul_sub, Finset.sum_sub_distrib] at h1
    linarith
  have hle : ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * (m i : ℚ) ≤
      (h : ℚ) * (greedyBhSeq h k : ℚ) := by
    calc ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * (m i : ℚ)
        ≤ ∑ i : Fin k, (greedyBhSeq h k : ℚ) * (m i : ℚ) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast (strictMono_greedyBhSeq hh).monotone (by omega : i.1 + 1 ≤ k))
            (Nat.cast_nonneg _)
      _ = (greedyBhSeq h k : ℚ) * ∑ i : Fin k, (m i : ℚ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (h : ℚ) * (greedyBhSeq h k : ℚ) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg _)
  have hlt : (greedyBhSeq h k : ℚ) < (greedyBhSeq h (k + 1) : ℚ) := by
    exact_mod_cast strictMono_greedyBhSeq hh (Nat.lt_succ_self k)
  have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr.1
  have hm'_nn : (0 : ℚ) ≤ ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * (m' i : ℚ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  -- Use `greedyBhSeq_succ_eq_mex` characterization via `setMex`:
  have hmex := greedyBhSeq_succ_eq_mex hh k
  -- Alternatively, `greedyBhSeq h (k + 1)` was proved not in `greedyBhForbidden h k` in
  -- `greedyBhSeq_succ_eq_mex`: if `Sᶜ` were empty, `sInf ∅ = 0 = greedyBhSeq h (k + 1)`,
  -- contradicting `0 ≤ greedyBhSeq h k < greedyBhSeq h (k + 1)`!
  by_contra
  have hempty : (greedyBhForbidden h k)ᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp
    (fun hne ↦ absurd (hmex ▸ setMex_notMem hne) (not_not.mpr ⟨r, hr, m, m', hm, hm', hq⟩))
  have hzero : greedyBhSeq h (k + 1) = 0 := by
    rw [hmex, setMex_def, hempty, Nat.sInf_empty]
  have hpos : 0 < greedyBhSeq h (k + 1) :=
    lt_of_le_of_lt (Nat.zero_le _) (strictMono_greedyBhSeq hh (Nat.lt_succ_self k))
  omega

/-- Rational-union form of Lemma (`\label{lem:mex}`, `main.tex` line 242):
$\gamma_{k+1}(h) = \mathrm{ratMex}\, F^{(k)}(h)$. -/
theorem greedyBhSeq_succ_eq_ratMex {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    greedyBhSeq h (k + 1) = ratMex (greedyBhForbiddenRat h k) := by
  rw [greedyBhSeq_succ_eq_mex hh k, ratMex_def]
  congr 1
  ext x
  exact mem_greedyBhForbidden_iff_rat

end ForbiddenSetsAndMex

end Papers.arxiv_2312_10910
