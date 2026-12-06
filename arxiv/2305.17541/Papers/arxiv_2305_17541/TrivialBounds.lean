module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Minimal Posets with
   Prescribed Maximal Chain Cardinalities", arXiv:2305.17541, https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2305_17541.MaximalChains

import Mathlib.Data.Fintype.BigOperators

/-!
# Trivial Bounds for Minimal Posets with Prescribed Maximal Chain Cardinalities

This module formalizes Section 4 (Trivial Bounds, including Figure 1) of Todd Bichoupan,
*"Minimal Posets with Prescribed Maximal Chain Cardinalities"* (`arXiv:2305.17541v1`):

1. **Trivial lower bound** (`sup_maxChainCardMultiset_le_card`, `trivial_lower_bound`):
   any finite partial order `P` realizing `S` satisfies `S.sup ≤ Fintype.card P`.
2. **Trivial upper bound** (`TrivialUpperPoset S`):
   for every nonempty finite multiset `S` of positive integers, adjoining `S.card - 1`
   incomparable leaves above initial segments of a spine chain of length `S.sup` produces a
   finite poset of cardinality `S.sup + S.card - 1` whose maximal-chain cardinality multiset is
   `S` (`card_trivialUpperPoset`, `maxChainCardMultiset_trivialUpperPoset`,
   `exists_poset_card_eq_sup_add_card_sub_one`).
3. **Figure 1 concrete instantiation** (`figUBMultiset`):
   verification on `S = {2, 3, 3, 5, 5}` that `TrivialUpperPoset S` has cardinality `9` and
   maximal-chain cardinality multiset `{2, 3, 3, 5, 5}`.

## Main declarations

- `Papers.«arxiv-2305.17541».sup_maxChainCardMultiset_le_card`,
  `Papers.«arxiv-2305.17541».trivial_lower_bound`
- `Papers.«arxiv-2305.17541».TrivialUpperPoset`,
  `Papers.«arxiv-2305.17541».TrivialUpperPoset.inl`,
  `Papers.«arxiv-2305.17541».TrivialUpperPoset.inr`,
  `Papers.«arxiv-2305.17541».TrivialUpperPoset.le`,
  `Papers.«arxiv-2305.17541».TrivialUpperPoset.equiv`,
  `Papers.«arxiv-2305.17541».card_trivialUpperPoset`,
  `Papers.«arxiv-2305.17541».maxChainCardMultiset_trivialUpperPoset`,
  `Papers.«arxiv-2305.17541».exists_poset_card_eq_sup_add_card_sub_one`
- `Papers.«arxiv-2305.17541».figUBMultiset`,
  `Papers.«arxiv-2305.17541».figUBMultiset_ne_zero`,
  `Papers.«arxiv-2305.17541».pos_of_mem_figUBMultiset`,
  `Papers.«arxiv-2305.17541».card_trivialUpperPoset_figUB`,
  `Papers.«arxiv-2305.17541».maxChainCardMultiset_trivialUpperPoset_figUB`

## Source correspondence

- `arXiv:2305.17541v1`, Section 4 (Trivial Bounds):
  `sup_maxChainCardMultiset_le_card`, `trivial_lower_bound`, `TrivialUpperPoset`,
  `card_trivialUpperPoset`, `maxChainCardMultiset_trivialUpperPoset`,
  `exists_poset_card_eq_sup_add_card_sub_one`.
- `arXiv:2305.17541v1`, Figure 1:
  `figUBMultiset`, `card_trivialUpperPoset_figUB`,
  `maxChainCardMultiset_trivialUpperPoset_figUB`.
-/

public section

open Finset Function

namespace Papers.arxiv_2305_17541

/-! ### Section 4: Trivial Bounds -/

section TrivialBounds

/-- Any finite carrier equipped with `≤` has cardinality at least
`(maxChainCardMultiset P).sup`. -/
theorem sup_maxChainCardMultiset_le_card (P : Type*) [LE P] [Fintype P] :
    (maxChainCardMultiset P).sup ≤ Fintype.card P := by
  obtain ⟨M, -, hM⟩ := exists_mem_maximalChains_card_eq_sup (P := P)
  exact hM ▸ M.card_le_univ

/-- **Trivial lower bound**: if `P` is a finite partial order whose maximal chain cardinalities
form the multiset `S`, then `S.sup ≤ Fintype.card P`. -/
theorem trivial_lower_bound {P : Type*} [PartialOrder P] [Fintype P] {S : Multiset ℕ}
    (hP : maxChainCardMultiset P = S) : S.sup ≤ Fintype.card P :=
  hP ▸ sup_maxChainCardMultiset_le_card P

/-- Carrier for the trivial upper-bound poset realizing a multiset `S : Multiset ℕ`:
`TrivialUpperPoset.inl i` (`i : Fin S.sup`) represents the spine element `x_{i+1}`, and
`TrivialUpperPoset.inr ⟨j, k⟩` represents the `k`-th leaf `s_{jk}` attached above
`x_1, ..., x_{j-1}` for `j ∈ S.erase S.sup`. -/
inductive TrivialUpperPoset (S : Multiset ℕ) : Type
  | mk (toSum :
      Fin S.sup ⊕
        Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))) :
      TrivialUpperPoset S

/-- Underlying disjoint union of spine indices and leaf indices of `TrivialUpperPoset S`. -/
@[nolint defsWithUnderscore]
def TrivialUpperPoset.toSum {S : Multiset ℕ} :
    TrivialUpperPoset S →
      Fin S.sup ⊕
        Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))
  | ⟨x⟩ => x

@[nolint defsWithUnderscore]
instance instDecidableEqTrivialUpperPoset (S : Multiset ℕ) :
    DecidableEq (TrivialUpperPoset S) :=
  fun ⟨a⟩ ⟨b⟩ ↦
    if h : a = b then isTrue (congrArg TrivialUpperPoset.mk h)
    else isFalse fun h' ↦ h (TrivialUpperPoset.mk.inj h')

/-- Spine element `x_{i+1}` in `TrivialUpperPoset S`. -/
@[nolint defsWithUnderscore]
def TrivialUpperPoset.inl {S : Multiset ℕ} (i : Fin S.sup) : TrivialUpperPoset S :=
  ⟨Sum.inl i⟩

/-- Definitional unfolding of `TrivialUpperPoset.inl`. -/
lemma TrivialUpperPoset.inl_def {S : Multiset ℕ} (i : Fin S.sup) :
    TrivialUpperPoset.inl i = ⟨Sum.inl i⟩ := by
  rfl

/-- Leaf element `s_{jk}` in `TrivialUpperPoset S`. -/
@[nolint defsWithUnderscore]
def TrivialUpperPoset.inr {S : Multiset ℕ}
    (p : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))) :
    TrivialUpperPoset S :=
  ⟨Sum.inr p⟩

/-- Definitional unfolding of `TrivialUpperPoset.inr`. -/
lemma TrivialUpperPoset.inr_def {S : Multiset ℕ}
    (p : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))) :
    TrivialUpperPoset.inr p = ⟨Sum.inr p⟩ := by
  rfl

/-- Order relation on `TrivialUpperPoset S`: spine elements form a chain `x_1 < ... < x_m`,
and each leaf `s_{jk}` lies strictly above `x_1, ..., x_{j-1}` and is incomparable with all other
leaves and with `x_i` for `i ≥ j`. -/
@[nolint defsWithUnderscore]
def TrivialUpperPoset.le {S : Multiset ℕ} (x y : TrivialUpperPoset S) : Prop :=
  match x.toSum, y.toSum with
  | .inl i₁, .inl i₂ => i₁ ≤ i₂
  | .inl i, .inr ⟨j, _⟩ => i.1 + 1 < j.1
  | .inr _, .inl _ => False
  | .inr p₁, .inr p₂ => p₁ = p₂

@[nolint defsWithUnderscore]
instance (S : Multiset ℕ) : PartialOrder (TrivialUpperPoset S) where
  le := TrivialUpperPoset.le
  le_refl x := by
    rcases x with ⟨i | p⟩
    · exact le_rfl
    · rfl
  le_trans x y z h₁ h₂ := by
    rcases x with ⟨i₁ | p₁⟩ <;> rcases y with ⟨i₂ | p₂⟩ <;> rcases z with ⟨i₃ | p₃⟩
    · exact le_trans h₁ h₂
    · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h₁ 1) h₂
    · exact False.elim h₂
    · exact h₂ ▸ h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₂
    · exact h₁.trans h₂
  le_antisymm x y h₁ h₂ := by
    rcases x with ⟨i₁ | p₁⟩ <;> rcases y with ⟨i₂ | p₂⟩
    · exact congrArg TrivialUpperPoset.inl (le_antisymm h₁ h₂)
    · exact False.elim h₂
    · exact False.elim h₁
    · exact congrArg TrivialUpperPoset.inr h₁

/-- Equivalence between `TrivialUpperPoset S` and its underlying disjoint union of spine and
leaf indices. -/
@[nolint defsWithUnderscore]
def TrivialUpperPoset.equiv (S : Multiset ℕ) :
    TrivialUpperPoset S ≃
      Fin S.sup ⊕
        Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup)) where
  toFun := TrivialUpperPoset.toSum
  invFun := TrivialUpperPoset.mk
  left_inv
    | ⟨_⟩ => rfl
  right_inv _ := rfl

@[simp]
theorem TrivialUpperPoset.equiv_apply (S : Multiset ℕ) (x : TrivialUpperPoset S) :
    TrivialUpperPoset.equiv S x = x.toSum := by
  rfl

@[simp]
theorem TrivialUpperPoset.equiv_symm_inl {S : Multiset ℕ} (i : Fin S.sup) :
    (TrivialUpperPoset.equiv S).symm (Sum.inl i) = TrivialUpperPoset.inl i := by
  rfl

@[simp]
theorem TrivialUpperPoset.equiv_symm_inr {S : Multiset ℕ}
    (p : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))) :
    (TrivialUpperPoset.equiv S).symm (Sum.inr p) = TrivialUpperPoset.inr p := by
  rfl

@[nolint defsWithUnderscore]
instance (S : Multiset ℕ) : Fintype (TrivialUpperPoset S) :=
  Fintype.ofEquiv _ (TrivialUpperPoset.equiv S).symm

@[simp]
theorem TrivialUpperPoset.inl_le_inl_iff {S : Multiset ℕ} {i₁ i₂ : Fin S.sup} :
    TrivialUpperPoset.inl i₁ ≤ TrivialUpperPoset.inl i₂ ↔ i₁ ≤ i₂ :=
  Iff.rfl

@[simp]
theorem TrivialUpperPoset.inl_le_inr_iff {S : Multiset ℕ} {i : Fin S.sup}
    {p : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))} :
    TrivialUpperPoset.inl i ≤ TrivialUpperPoset.inr p ↔ i.1 + 1 < p.1.1 :=
  Iff.rfl

@[simp]
theorem TrivialUpperPoset.not_inr_le_inl {S : Multiset ℕ}
    {p : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))}
    {i : Fin S.sup} :
    ¬ (TrivialUpperPoset.inr p ≤ TrivialUpperPoset.inl i) :=
  id

@[simp]
theorem TrivialUpperPoset.inr_le_inr_iff {S : Multiset ℕ}
    {p₁ p₂ : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))} :
    TrivialUpperPoset.inr p₁ ≤ TrivialUpperPoset.inr p₂ ↔ p₁ = p₂ :=
  Iff.rfl

@[simp]
theorem TrivialUpperPoset.inl_ne_inr {S : Multiset ℕ} {i : Fin S.sup}
    {p : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))} :
    TrivialUpperPoset.inl i ≠ TrivialUpperPoset.inr p := by
  intro h
  cases congrArg TrivialUpperPoset.toSum h

/-- Injectivity of `TrivialUpperPoset.inl`. -/
theorem TrivialUpperPoset.inl_injective {S : Multiset ℕ} :
    Function.Injective (TrivialUpperPoset.inl (S := S)) := by
  intro i₁ i₂ h
  exact Sum.inl.inj (congrArg TrivialUpperPoset.toSum h)

/-- Injectivity of `TrivialUpperPoset.inr`. -/
theorem TrivialUpperPoset.inr_injective {S : Multiset ℕ} :
    Function.Injective (TrivialUpperPoset.inr (S := S)) := by
  intro p₁ p₂ h
  exact Sum.inr.inj (congrArg TrivialUpperPoset.toSum h)

@[simp]
theorem TrivialUpperPoset.inl_inj {S : Multiset ℕ} {i₁ i₂ : Fin S.sup} :
    TrivialUpperPoset.inl i₁ = TrivialUpperPoset.inl i₂ ↔ i₁ = i₂ :=
  TrivialUpperPoset.inl_injective.eq_iff

@[simp]
theorem TrivialUpperPoset.inr_inj {S : Multiset ℕ}
    {p₁ p₂ : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))} :
    TrivialUpperPoset.inr p₁ = TrivialUpperPoset.inr p₂ ↔ p₁ = p₂ :=
  TrivialUpperPoset.inr_injective.eq_iff

/-- Cardinality of `TrivialUpperPoset S`: for `S ≠ 0`,
`|TrivialUpperPoset S| = S.sup + S.card - 1`. -/
theorem card_trivialUpperPoset {S : Multiset ℕ} (hS : S ≠ 0) :
    Fintype.card (TrivialUpperPoset S) = S.sup + S.card - 1 := by
  let S' := S.erase S.sup
  have hsum :
      ∑ j : {j : ℕ // j ∈ S'}, Multiset.count j.1 S' = S'.card := by
    rw [← Finset.sum_subtype S'.toFinset (fun _ ↦ Multiset.mem_toFinset)
      (fun j ↦ Multiset.count j S'), Multiset.toFinset_sum_count_eq]
  have hcardS' : S'.card = S.card - 1 :=
    Multiset.card_erase_of_mem (sup_mem_of_ne_zero hS)
  have hpos : 1 ≤ S.card :=
    Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hS)
  rw [Fintype.card_congr (TrivialUpperPoset.equiv S), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [hsum, hcardS']
  omega

private def trivialUpperSpine (S : Multiset ℕ) : Finset (TrivialUpperPoset S) :=
  Finset.univ.map ⟨TrivialUpperPoset.inl, TrivialUpperPoset.inl_injective⟩

private def trivialUpperLeaf {S : Multiset ℕ}
    (p : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))) :
    Finset (TrivialUpperPoset S) :=
  insert (TrivialUpperPoset.inr p)
    ((Finset.univ.filter fun i : Fin S.sup ↦ i.1 + 1 < p.1.1).map
      ⟨TrivialUpperPoset.inl, TrivialUpperPoset.inl_injective⟩)

private theorem trivialUpperSpine_card (S : Multiset ℕ) :
    (trivialUpperSpine S).card = S.sup := by
  simp [trivialUpperSpine]

private theorem trivialUpperLeaf_card {S : Multiset ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (p : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))) :
    (trivialUpperLeaf p).card = p.1.1 := by
  have hpS : p.1.1 ∈ S := Multiset.mem_of_mem_erase p.1.2
  have hj_pos : 0 < p.1.1 := hpos p.1.1 hpS
  have hj_le : p.1.1 ≤ S.sup := Multiset.le_sup hpS
  have hnotmem :
      TrivialUpperPoset.inr p ∉
        (Finset.univ.filter fun i : Fin S.sup ↦ i.1 + 1 < p.1.1).map
          ⟨TrivialUpperPoset.inl, TrivialUpperPoset.inl_injective⟩ := by
    simp
  have hfilt :
      (Finset.univ.filter fun i : Fin S.sup ↦ i.1 + 1 < p.1.1).card = p.1.1 - 1 := by
    symm
    rw [← Fintype.card_fin (p.1.1 - 1)]
    refine Finset.card_bij
      (fun (b : Fin (p.1.1 - 1)) _ ↦ (⟨b.1, by omega⟩ : Fin S.sup)) ?_ ?_ ?_
    · intro b _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro b₁ _ b₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin S.sup → ℕ) h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [trivialUpperLeaf, Finset.card_insert_of_notMem hnotmem, Finset.card_map, hfilt]
  omega

private theorem trivialUpperSpine_mem_maximalChains {S : Multiset ℕ} (hS : S ≠ 0)
    (hpos : ∀ x ∈ S, 0 < x) :
    trivialUpperSpine S ∈ maximalChains (TrivialUpperPoset S) := by
  rw [mem_maximalChains_iff]
  have hchain :
      IsChain (· ≤ ·) (trivialUpperSpine S : Set (TrivialUpperPoset S)) := by
    intro x hx y hy _
    rw [Finset.mem_coe, trivialUpperSpine, Finset.mem_map] at hx hy
    rcases hx with ⟨i₁, -, rfl⟩
    rcases hy with ⟨i₂, -, rfl⟩
    exact (le_total i₁ i₂).imp TrivialUpperPoset.inl_le_inl_iff.mpr
      TrivialUpperPoset.inl_le_inl_iff.mpr
  refine ⟨hchain, fun s hs hsub ↦ Set.Subset.antisymm hsub fun x hx ↦ ?_⟩
  rcases x with ⟨i | p⟩
  · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · exfalso
    change TrivialUpperPoset.inr p ∈ s at hx
    have hm_pos : 0 < S.sup := hpos S.sup (sup_mem_of_ne_zero hS)
    have hp_le : p.1.1 ≤ S.sup := Multiset.le_sup (Multiset.mem_of_mem_erase p.1.2)
    let imax : Fin S.sup := ⟨S.sup - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
    have himax : TrivialUpperPoset.inl imax ∈ s :=
      hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨imax, Finset.mem_univ imax, rfl⟩))
    rcases hs himax hx TrivialUpperPoset.inl_ne_inr with hle | hge
    · rw [TrivialUpperPoset.inl_le_inr_iff] at hle
      dsimp [imax] at hle
      omega
    · exact TrivialUpperPoset.not_inr_le_inl hge

private theorem trivialUpperLeaf_mem_maximalChains {S : Multiset ℕ}
    (p : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))) :
    trivialUpperLeaf p ∈ maximalChains (TrivialUpperPoset S) := by
  rw [mem_maximalChains_iff]
  have hchain :
      IsChain (· ≤ ·) (trivialUpperLeaf p : Set (TrivialUpperPoset S)) := by
    intro x hx y hy _
    rw [Finset.mem_coe, trivialUpperLeaf, Finset.mem_insert, Finset.mem_map] at hx hy
    rcases hx with rfl | ⟨i₁, hi₁, rfl⟩ <;> rcases hy with rfl | ⟨i₂, hi₂, rfl⟩
    · exact Or.inl le_rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₂
      exact Or.inr (TrivialUpperPoset.inl_le_inr_iff.mpr hi₂)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁
      exact Or.inl (TrivialUpperPoset.inl_le_inr_iff.mpr hi₁)
    · exact (le_total i₁ i₂).imp TrivialUpperPoset.inl_le_inl_iff.mpr
        TrivialUpperPoset.inl_le_inl_iff.mpr
  refine ⟨hchain, fun s hs hsub ↦ Set.Subset.antisymm hsub fun x hx ↦ ?_⟩
  have hp_mem : TrivialUpperPoset.inr p ∈ s :=
    hsub (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  rw [Finset.mem_coe, trivialUpperLeaf, Finset.mem_insert, Finset.mem_map]
  rcases x with ⟨i | q⟩
  · right
    rcases hs hx hp_mem TrivialUpperPoset.inl_ne_inr with hle | hge
    · refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact TrivialUpperPoset.inl_le_inr_iff.mp hle
    · exact (TrivialUpperPoset.not_inr_le_inl hge).elim
  · left
    by_cases hqp : q = p
    · exact congrArg TrivialUpperPoset.inr hqp
    · have hne : TrivialUpperPoset.inr q ≠ TrivialUpperPoset.inr p :=
        TrivialUpperPoset.inr_injective.ne hqp
      rcases hs hx hp_mem hne with hle | hge
      · exact congrArg TrivialUpperPoset.inr (TrivialUpperPoset.inr_le_inr_iff.mp hle)
      · exact congrArg TrivialUpperPoset.inr (TrivialUpperPoset.inr_le_inr_iff.mp hge).symm

/-- **Trivial upper bound realization**: for every nonempty finite multiset `S` of positive
integers, `maxChainCardMultiset (TrivialUpperPoset S) = S`. -/
theorem maxChainCardMultiset_trivialUpperPoset {S : Multiset ℕ} (hS : S ≠ 0)
    (hpos : ∀ x ∈ S, 0 < x) :
    maxChainCardMultiset (TrivialUpperPoset S) = S := by
  let S' := S.erase S.sup
  let LeafIdx := Σ j : {j : ℕ // j ∈ S'}, Fin (Multiset.count j.1 S')
  let cand : Unit ⊕ LeafIdx → Finset (TrivialUpperPoset S)
    | .inl () => trivialUpperSpine S
    | .inr p => trivialUpperLeaf p
  have hcand_inj : Function.Injective cand := by
    rintro (_ | p) (_ | q) h
    · rfl
    · exfalso
      have hmem : TrivialUpperPoset.inr q ∈ trivialUpperSpine S := by
        rw [show trivialUpperSpine S = cand (.inl ()) from rfl, h]
        exact Finset.mem_insert_self _ _
      simp [trivialUpperSpine] at hmem
    · exfalso
      have hmem : TrivialUpperPoset.inr p ∈ trivialUpperSpine S := by
        rw [show trivialUpperSpine S = cand (.inl ()) from rfl, ← h]
        exact Finset.mem_insert_self _ _
      simp [trivialUpperSpine] at hmem
    · have hmem : TrivialUpperPoset.inr p ∈ trivialUpperLeaf q := by
        rw [show trivialUpperLeaf q = cand (.inr q) from rfl, ← h]
        exact Finset.mem_insert_self _ _
      simp only [trivialUpperLeaf, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk] at hmem
      rcases hmem with heq | ⟨i, -, hi⟩
      · exact congrArg Sum.inr (TrivialUpperPoset.inr_injective heq)
      · exact (TrivialUpperPoset.inl_ne_inr hi).elim
  have hmc_eq :
      maximalChains (TrivialUpperPoset S) = Finset.univ.map ⟨cand, hcand_inj⟩ := by
    ext C
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    refine ⟨fun hC ↦ ?_, ?_⟩
    · have hmax := isMaxChain_of_mem_maximalChains hC
      by_cases hex : ∃ p : LeafIdx, TrivialUpperPoset.inr p ∈ C
      · obtain ⟨p, hpC⟩ := hex
        refine ⟨.inr p, Finset.coe_injective ?_⟩
        refine (hmax.2
          (isMaxChain_of_mem_maximalChains (trivialUpperLeaf_mem_maximalChains p)).1
          fun x hx ↦ ?_).symm
        rw [Finset.mem_coe, trivialUpperLeaf, Finset.mem_insert, Finset.mem_map]
        rcases x with ⟨i | q⟩
        · right
          rcases hmax.1 hx hpC TrivialUpperPoset.inl_ne_inr with hle | hge
          · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩, rfl⟩
          · exact hge.elim
        · left
          by_cases hqp : q = p
          · exact congrArg TrivialUpperPoset.inr hqp
          · have hne : TrivialUpperPoset.inr q ≠ TrivialUpperPoset.inr p :=
              TrivialUpperPoset.inr_injective.ne hqp
            rcases hmax.1 hx hpC hne with hle | hge
            · exact congrArg TrivialUpperPoset.inr hle
            · exact congrArg TrivialUpperPoset.inr hge.symm
      · push Not at hex
        refine ⟨.inl (), Finset.coe_injective ?_⟩
        refine (hmax.2
          (isMaxChain_of_mem_maximalChains (trivialUpperSpine_mem_maximalChains hS hpos)).1
          fun x hx ↦ ?_).symm
        rcases x with ⟨i | p⟩
        · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        · exact (hex p hx).elim
    · rintro ⟨_ | p, rfl⟩
      · exact trivialUpperSpine_mem_maximalChains hS hpos
      · exact trivialUpperLeaf_mem_maximalChains p
  have hleaves :
      (Finset.univ : Finset LeafIdx).val.map (fun p : LeafIdx ↦ p.1.1) = S' := by
    ext x
    rw [Multiset.count_map]
    have hfilt :
        (Finset.univ : Finset LeafIdx).val.filter (fun p : LeafIdx ↦ x = p.1.1) =
          (Finset.univ.filter fun p : LeafIdx ↦ x = p.1.1).val := by
      rw [Finset.filter_val]
    rw [hfilt, ← Finset.card_def]
    by_cases hx : x ∈ S'
    · symm
      rw [← Fintype.card_fin (Multiset.count x S')]
      refine Finset.card_bij
        (fun (k : Fin (Multiset.count x S')) _ ↦ (⟨⟨x, hx⟩, k⟩ : LeafIdx)) ?_ ?_ ?_
      · intro k _
        simp
      · intro k₁ _ k₂ _ h
        cases h
        rfl
      · rintro ⟨⟨j, hj⟩, k⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        subst hp
        exact ⟨k, Finset.mem_univ k, rfl⟩
    · have hemp : (Finset.univ.filter fun p : LeafIdx ↦ x = p.1.1) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro rfl
        exact hx p.1.2
      rw [hemp, Finset.card_empty, Multiset.count_eq_zero.mpr hx]
  have hsum_map :
      (Finset.univ : Finset (Unit ⊕ LeafIdx)).val.map (fun u ↦ (cand u).card) =
        S.sup ::ₘ (Finset.univ : Finset LeafIdx).val.map (fun p : LeafIdx ↦ p.1.1) := by
    ext n
    rw [Multiset.count_map, Multiset.count_cons, Multiset.count_map,
      ← Finset.filter_val, ← Finset.card_def, ← Finset.filter_val, ← Finset.card_def,
      ← Fintype.card_subtype, ← Fintype.card_subtype,
      Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
    have hleft :
        Fintype.card {u : Unit // n = (cand (.inl u)).card} = if n = S.sup then 1 else 0 := by
      by_cases hn : n = S.sup
      · subst hn
        have : Unique {u : Unit // (cand (.inl u)).card = (cand (.inl ())).card} :=
          { default := ⟨(), rfl⟩
            uniq := fun ⟨(), _⟩ ↦ rfl }
        simp [cand, trivialUpperSpine_card]
      · have : IsEmpty {u : Unit // n = (cand (.inl u)).card} :=
          ⟨fun ⟨(), h⟩ ↦ hn (h.trans (trivialUpperSpine_card S))⟩
        simp [hn]
    have hright :
        Fintype.card {p : LeafIdx // n = (cand (.inr p)).card} =
          Fintype.card {p : LeafIdx // n = p.1.1} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
      simp [cand, trivialUpperLeaf_card hpos p]
    rw [hleft, hright, Nat.add_comm]
  rw [maxChainCardMultiset_def, hmc_eq, Finset.map_val, Multiset.map_map]
  change (Finset.univ : Finset (Unit ⊕ LeafIdx)).val.map (fun u ↦ (cand u).card) = S
  rw [hsum_map, hleaves]
  exact Multiset.cons_erase (sup_mem_of_ne_zero hS)

/-- **Trivial upper bound (existential form)**: for every nonempty finite multiset `S` of
positive integers, there exists a finite partial order `P` realizing `S` with cardinality
`S.sup + S.card - 1`. -/
theorem exists_poset_card_eq_sup_add_card_sub_one {S : Multiset ℕ} (hS : S ≠ 0)
    (hpos : ∀ x ∈ S, 0 < x) :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
      maxChainCardMultiset P = S ∧ Fintype.card P = S.sup + S.card - 1 :=
  ⟨TrivialUpperPoset S, inferInstance, inferInstance,
    maxChainCardMultiset_trivialUpperPoset hS hpos, card_trivialUpperPoset hS⟩

/-- The multiset `{2, 3, 3, 5, 5}` from Figure 1. -/
@[nolint defsWithUnderscore]
def figUBMultiset : Multiset ℕ := {2, 3, 3, 5, 5}

/-- Definitional unfolding of `figUBMultiset`. -/
lemma figUBMultiset_def : figUBMultiset = {2, 3, 3, 5, 5} := by
  rfl

theorem figUBMultiset_ne_zero : figUBMultiset ≠ 0 := by
  decide

theorem pos_of_mem_figUBMultiset : ∀ x ∈ figUBMultiset, 0 < x := by
  decide

/-- Figure 1: `TrivialUpperPoset {2, 3, 3, 5, 5}` has `5 + 5 - 1 = 9` elements.
-/
theorem card_trivialUpperPoset_figUB :
    Fintype.card (TrivialUpperPoset figUBMultiset) = 9 := by
  rw [card_trivialUpperPoset figUBMultiset_ne_zero]
  decide

/-- Figure 1: `TrivialUpperPoset {2, 3, 3, 5, 5}` has maximal chain
cardinalities `{2, 3, 3, 5, 5}`. -/
theorem maxChainCardMultiset_trivialUpperPoset_figUB :
    maxChainCardMultiset (TrivialUpperPoset figUBMultiset) = figUBMultiset :=
  maxChainCardMultiset_trivialUpperPoset figUBMultiset_ne_zero pos_of_mem_figUBMultiset

end TrivialBounds

end Papers.arxiv_2305_17541
