module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Simple proofs for lattice
   coverings and sparse tensors", arXiv:2311.03344, https://arxiv.org/abs/2311.03344v1, DOI:
   https://doi.org/10.1016/j.ejc.2024.103975. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SliceRank.Covering
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Diagonal Sums and Family Meets for Lattice Coverings

This module formalizes the basic structural properties of $M$-covering numbers of finite
lattice subsets: additivity under diagonal sums and exact/submultiplicative bounds for
box subspaces and meets of coordinate-set families.

## Main declarations

- `Papers.arxiv_2311_03344.IsDiagonalSum`: diagonal-sum relation between two finite lattice
  subsets contained in coordinatewise-disjoint boxes, with unfolding lemmas `isDiagonalSum_def`
  and `isDiagonalSum_iff`.
- `Papers.arxiv_2311_03344.coveringNumber_union_of_isDiagonalSum`: additivity of
  `Combinatorics.coveringNumber` over diagonal sums when `Finset.univ ∉ M`.
- `Papers.arxiv_2311_03344.familyMeet`: pairwise intersection family
  $M_1 \wedge M_2 = \{B_1 \cap B_2 \mid B_1 \in M_1,\ B_2 \in M_2\}$.
- `Papers.arxiv_2311_03344.coveringNumber_of_isBoxSubspace` and
  `Papers.arxiv_2311_03344.coveringNumber_of_isBoxSubspace_const_card`: exact formula for the
  $M$-covering number of a $B$-box subspace and its equal-cardinality specialization.
- `Papers.arxiv_2311_03344.coveringNumber_familyMeet_le`: submultiplicativity
  $\mathrm{coveringNumber}(M_1 \wedge M_2, A) \le k_1 k_2$ under bounded $M_1$- and
  $M_2$-covering numbers.

## Source correspondence

Sections 2.1–2.2 of `main.tex` (`arXiv:2311.03344v1`):

- :
  `Papers.arxiv_2311_03344.IsDiagonalSum`,
  `Papers.arxiv_2311_03344.coveringNumber_union_of_isDiagonalSum`.
- :
  `Papers.arxiv_2311_03344.familyMeet`,
  `Papers.arxiv_2311_03344.coveringNumber_of_isBoxSubspace`,
  `Papers.arxiv_2311_03344.coveringNumber_of_isBoxSubspace_const_card`,
  `Papers.arxiv_2311_03344.coveringNumber_familyMeet_le`.

## Formalization Notes

None in Sections 2.1–2.2.
-/

@[expose] public section

namespace Papers.arxiv_2311_03344

open PaperLib.Combinatorics

/-! ### Diagonal Sums of Lattice Subsets -/

section DiagonalSum

variable {ι : Type*} {α : ι → Type*}

/-- Two finite subsets $A_1, A_2 \subseteq \prod_{i \in \iota} \alpha_i$ are in **diagonal sum** if
there exist coordinate subsets $X_i^1, X_i^2 \subseteq \alpha_i$ with $X_i^1 \cap X_i^2 = \emptyset$
for every $i \in \iota$ such that $A_1 \subseteq \prod_i X_i^1$ and
$A_2 \subseteq \prod_i X_i^2$. -/
def IsDiagonalSum (A₁ A₂ : Finset (∀ i, α i)) : Prop :=
  ∃ X₁ X₂ : ∀ i, Finset (α i),
    (∀ x ∈ A₁, ∀ i, x i ∈ X₁ i) ∧
    (∀ x ∈ A₂, ∀ i, x i ∈ X₂ i) ∧
    ∀ i, Disjoint (X₁ i) (X₂ i)

/-- Definitional unfolding of `IsDiagonalSum`. -/
lemma isDiagonalSum_def (A₁ A₂ : Finset (∀ i, α i)) :
    IsDiagonalSum A₁ A₂ =
      (∃ X₁ X₂ : ∀ i, Finset (α i),
        (∀ x ∈ A₁, ∀ i, x i ∈ X₁ i) ∧
        (∀ x ∈ A₂, ∀ i, x i ∈ X₂ i) ∧
        ∀ i, Disjoint (X₁ i) (X₂ i)) := rfl

@[simp, grind =]
lemma isDiagonalSum_iff (A₁ A₂ : Finset (∀ i, α i)) :
    IsDiagonalSum A₁ A₂ ↔
      ∃ X₁ X₂ : ∀ i, Finset (α i),
        (∀ x ∈ A₁, ∀ i, x i ∈ X₁ i) ∧
        (∀ x ∈ A₂, ∀ i, x i ∈ X₂ i) ∧
        ∀ i, Disjoint (X₁ i) (X₂ i) := Iff.rfl

/-- Symmetry of `IsDiagonalSum`. -/
lemma IsDiagonalSum.symm {A₁ A₂ : Finset (∀ i, α i)} (h : IsDiagonalSum A₁ A₂) :
    IsDiagonalSum A₂ A₁ :=
  let ⟨X₁, X₂, h₁, h₂, hdisj⟩ := h
  ⟨X₂, X₁, h₂, h₁, fun i ↦ (hdisj i).symm⟩

/-- Over a nonempty index set, two lattice subsets in diagonal sum are disjoint. -/
lemma IsDiagonalSum.disjoint [Nonempty ι] {A₁ A₂ : Finset (∀ i, α i)}
    (h : IsDiagonalSum A₁ A₂) : Disjoint A₁ A₂ := by
  obtain ⟨X₁, X₂, h₁, h₂, hdisj⟩ := h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    Finset.disjoint_left.mp (hdisj i₀) (h₁ x hx₁ i₀) (h₂ x hx₂ i₀)

/-- If $B \neq \mathrm{univ}$ and $A_1, A_2$ are in diagonal sum, no $B$-box subspace can contain
both an element of $A_1$ and an element of $A_2$. -/
lemma IsDiagonalSum.not_mem_both_of_isBoxSubspace [Fintype ι]
    {A₁ A₂ S : Finset (∀ i, α i)} {B : Finset ι}
    (hdiag : IsDiagonalSum A₁ A₂) (hB : B ≠ Finset.univ) (hS : IsBoxSubspace B S)
    {x y : ∀ i, α i} (hxA : x ∈ A₁) (hyA : y ∈ A₂) (hxS : x ∈ S) (hyS : y ∈ S) : False := by
  obtain ⟨X₁, X₂, h₁, h₂, hdisj⟩ := hdiag
  have hex : ∃ i, i ∉ B := by
    by_contra h
    push Not at h
    exact hB (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨i, hi⟩ := hex
  have hxy : x i = y i :=
    (isCoordConstantOn_iff B S).mp ((isBoxSubspace_iff B S).mp hS).1 x hxS y hyS i hi
  exact Finset.disjoint_left.mp (hdisj i) (h₁ x hxA i) (hxy ▸ h₂ y hyA i)

/-- Additivity of the $M$-covering number over diagonal sums when `Finset.univ ∉ M`. -/
theorem coveringNumber_union_of_isDiagonalSum {d : ℕ} {α : Fin d → Type*}
    (_hd : 1 ≤ d) [∀ i : Fin d, Finite (α i)]
    [DecidableEq (∀ i : Fin d, α i)]
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty) (huniv : Finset.univ ∉ M)
    {A₁ A₂ : Finset (∀ i : Fin d, α i)} (hdiag : IsDiagonalSum A₁ A₂) :
    coveringNumber M (A₁ ∪ A₂) = coveringNumber M A₁ + coveringNumber M A₂ := by
  apply le_antisymm (coveringNumber_union_le hM A₁ A₂)
  set k := coveringNumber M (A₁ ∪ A₂)
  obtain ⟨S, hS, hcov⟩ := (hasCoveringNumberLe_iff M (A₁ ∪ A₂) k).mp
    (hasCoveringNumberLe_coveringNumber hM (A₁ ∪ A₂))
  let I₁ : Finset (Fin k) := Finset.univ.filter fun r ↦ (A₁ ∩ S r).Nonempty
  let I₂ : Finset (Fin k) := Finset.univ.filter fun r ↦ (A₂ ∩ S r).Nonempty
  have hdisjI : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hr₁).2
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hr₂).2
    obtain ⟨B, hBM, hBS⟩ := (isFamilySubspace_iff M (S r)).mp (hS r)
    have hBne : B ≠ Finset.univ := fun hEq ↦ huniv (hEq ▸ hBM)
    exact hdiag.not_mem_both_of_isBoxSubspace hBne hBS
      (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
      (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
  have hle₁ : coveringNumber M A₁ ≤ I₁.card := by
    let e₁ : Fin I₁.card ≃ {r // r ∈ I₁} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe I₁)).symm
    rw [coveringNumber_def]
    refine Nat.sInf_le ((hasCoveringNumberLe_iff M A₁ I₁.card).mpr
      ⟨fun j ↦ S (e₁ j).1, fun j ↦ hS (e₁ j).1, fun x hx ↦ ?_⟩)
    obtain ⟨r, hr⟩ := hcov x (Finset.mem_union_left A₂ hx)
    have hrI : r ∈ I₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨x, Finset.mem_inter.mpr ⟨hx, hr⟩⟩⟩
    refine ⟨e₁.symm ⟨r, hrI⟩, ?_⟩
    have hval : (e₁ (e₁.symm ⟨r, hrI⟩)).1 = r := by simp
    dsimp only
    rw [hval]
    exact hr
  have hle₂ : coveringNumber M A₂ ≤ I₂.card := by
    let e₂ : Fin I₂.card ≃ {r // r ∈ I₂} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe I₂)).symm
    rw [coveringNumber_def]
    refine Nat.sInf_le ((hasCoveringNumberLe_iff M A₂ I₂.card).mpr
      ⟨fun j ↦ S (e₂ j).1, fun j ↦ hS (e₂ j).1, fun x hx ↦ ?_⟩)
    obtain ⟨r, hr⟩ := hcov x (Finset.mem_union_right A₁ hx)
    have hrI : r ∈ I₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨x, Finset.mem_inter.mpr ⟨hx, hr⟩⟩⟩
    refine ⟨e₂.symm ⟨r, hrI⟩, ?_⟩
    have hval : (e₂ (e₂.symm ⟨r, hrI⟩)).1 = r := by simp
    dsimp only
    rw [hval]
    exact hr
  calc
    coveringNumber M A₁ + coveringNumber M A₂ ≤ I₁.card + I₂.card := Nat.add_le_add hle₁ hle₂
    _ = (I₁ ∪ I₂).card := (Finset.card_union_of_disjoint hdisjI).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = k := by simp

end DiagonalSum

/-! ### Family Meets and Box-Subspace Covering Numbers -/

section FamilyMeetAndBoxCovering

/-- The pairwise intersection family
$M_1 \wedge M_2 = \{B_1 \cap B_2 \mid B_1 \in M_1,\ B_2 \in M_2\}$
of two coordinate-set families. -/
def familyMeet {ι : Type*} [DecidableEq ι] (M₁ M₂ : Finset (Finset ι)) : Finset (Finset ι) :=
  M₁.biUnion fun B₁ ↦ M₂.image fun B₂ ↦ B₁ ∩ B₂

/-- Definitional unfolding of `familyMeet`. -/
lemma familyMeet_def {ι : Type*} [DecidableEq ι] (M₁ M₂ : Finset (Finset ι)) :
    familyMeet M₁ M₂ = M₁.biUnion fun B₁ ↦ M₂.image fun B₂ ↦ B₁ ∩ B₂ := rfl

@[simp, grind =]
lemma mem_familyMeet_iff {ι : Type*} [DecidableEq ι] {M₁ M₂ : Finset (Finset ι)}
    {B : Finset ι} :
    B ∈ familyMeet M₁ M₂ ↔ ∃ B₁ ∈ M₁, ∃ B₂ ∈ M₂, B₁ ∩ B₂ = B := by
  simp [familyMeet_def]

/-- The meet of two nonempty coordinate-set families is nonempty. -/
lemma familyMeet_nonempty {ι : Type*} [DecidableEq ι] {M₁ M₂ : Finset (Finset ι)}
    (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty) :
    (familyMeet M₁ M₂).Nonempty := by
  obtain ⟨B₁, hB₁⟩ := hM₁
  obtain ⟨B₂, hB₂⟩ := hM₂
  exact ⟨B₁ ∩ B₂, mem_familyMeet_iff.mpr ⟨B₁, hB₁, B₂, hB₂, rfl⟩⟩

private lemma coveringNumber_boxSubspace_le_prod_sdiff {ι : Type*} [Finite ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {M : Finset (Finset ι)} {B B' : Finset ι} (hB' : B' ∈ M) (c : ∀ i, α i) :
    coveringNumber M (boxSubspace B c) ≤ ∏ j ∈ B \ B', Fintype.card (α j) := by
  classical
  let Q : Finset (∀ i, α i) := boxSubspace (B \ B') c
  have hQcard : Q.card = ∏ j ∈ B \ B', Fintype.card (α j) := card_boxSubspace (B \ B') c
  let e : Fin Q.card ≃ {y // y ∈ Q} := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm
  have hle : coveringNumber M (boxSubspace B c) ≤ Q.card := by
    rw [coveringNumber_def]
    refine Nat.sInf_le ((hasCoveringNumberLe_iff M (boxSubspace B c) Q.card).mpr
      ⟨fun r ↦ boxSubspace B' (e r).1,
        fun r ↦ isFamilySubspace_boxSubspace hB' (e r).1, fun x hx ↦ ?_⟩)
    let q : ∀ i, α i := fun i ↦ if i ∈ B \ B' then x i else c i
    have hqQ : q ∈ Q :=
      mem_boxSubspace_iff.mpr fun i hi ↦ by simp only [q, hi, ↓reduceIte]
    refine ⟨e.symm ⟨q, hqQ⟩, ?_⟩
    have hval : (e (e.symm ⟨q, hqQ⟩)).1 = q := by simp
    dsimp only
    rw [hval]
    refine mem_boxSubspace_iff.mpr fun i hiB' ↦ ?_
    by_cases hiB : i ∈ B
    · have hiDiff : i ∈ B \ B' := Finset.mem_sdiff.mpr ⟨hiB, hiB'⟩
      simp only [q, hiDiff, ↓reduceIte]
    · have hiDiff : i ∉ B \ B' := fun h ↦ hiB (Finset.mem_sdiff.mp h).1
      simp only [q, hiDiff, ↓reduceIte]
      exact mem_boxSubspace_iff.mp hx i hiB
  exact hQcard ▸ hle

/-- Exact formula for the $M$-covering number of any $B$-box subspace $S$:
$\mathrm{coveringNumber}(M, S) = \min_{B' \in M} \prod_{j \in B \setminus B'} |\alpha_j|$. -/
theorem coveringNumber_of_isBoxSubspace {d : ℕ} {α : Fin d → Type*}
    (_hd : 1 ≤ d) [∀ i : Fin d, Fintype (α i)] [∀ i : Fin d, Nonempty (α i)]
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty)
    {B : Finset (Fin d)} {S : Finset (∀ i : Fin d, α i)} (hS : IsBoxSubspace B S) :
    coveringNumber M S =
      (M.image fun B' : Finset (Fin d) ↦ ∏ j ∈ B \ B', Fintype.card (α j)).min'
        (hM.image _) := by
  classical
  obtain ⟨c, rfl⟩ := isBoxSubspace_iff_exists_eq_boxSubspace.mp hS
  let f : Finset (Fin d) → ℕ := fun B' ↦ ∏ j ∈ B \ B', Fintype.card (α j)
  set N := (M.image f).min' (hM.image f)
  apply le_antisymm
  · obtain ⟨B', hB'M, hB'eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hM.image f))
    exact (coveringNumber_boxSubspace_le_prod_sdiff hB'M c).trans (le_of_eq hB'eq)
  · set k := coveringNumber M (boxSubspace B c)
    obtain ⟨T, hT, hcov⟩ := (hasCoveringNumberLe_iff M (boxSubspace B c) k).mp
      (hasCoveringNumberLe_coveringNumber hM (boxSubspace B c))
    have hterm : ∀ r : Fin k, (boxSubspace B c ∩ T r).card * N ≤ (boxSubspace B c).card := by
      intro r
      by_cases hne : (boxSubspace B c ∩ T r).Nonempty
      · obtain ⟨z, hz⟩ := hne
        obtain ⟨hzS, hzT⟩ := Finset.mem_inter.mp hz
        obtain ⟨B', hB'M, hB'T⟩ := (isFamilySubspace_iff M (T r)).mp (hT r)
        obtain ⟨c', hc'⟩ := isBoxSubspace_iff_exists_eq_boxSubspace.mp hB'T
        rw [hc'] at hzT ⊢
        rw [boxSubspace_inter_eq hzS hzT, card_boxSubspace, card_boxSubspace]
        have hNle : N ≤ f B' := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨B', hB'M, rfl⟩)
        calc
          (∏ j ∈ B ∩ B', Fintype.card (α j)) * N
            ≤ (∏ j ∈ B ∩ B', Fintype.card (α j)) * f B' := Nat.mul_le_mul_left _ hNle
          _ = ∏ j ∈ B, Fintype.card (α j) := Finset.prod_inter_mul_prod_sdiff B B' _
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    have hsub : boxSubspace B c ⊆ Finset.univ.biUnion fun r : Fin k ↦ boxSubspace B c ∩ T r := by
      intro x hx
      obtain ⟨r, hr⟩ := hcov x hx
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_inter.mpr ⟨hx, hr⟩⟩
    have hsum : (boxSubspace B c).card ≤ ∑ r : Fin k, (boxSubspace B c ∩ T r).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hmul : N * (boxSubspace B c).card ≤ k * (boxSubspace B c).card := by
      calc
        N * (boxSubspace B c).card = (boxSubspace B c).card * N := Nat.mul_comm _ _
        _ ≤ (∑ r : Fin k, (boxSubspace B c ∩ T r).card) * N := Nat.mul_le_mul_right N hsum
        _ = ∑ r : Fin k, (boxSubspace B c ∩ T r).card * N := Finset.sum_mul _ _ _
        _ ≤ ∑ _r : Fin k, (boxSubspace B c).card := Finset.sum_le_sum fun r _ ↦ hterm r
        _ = k * (boxSubspace B c).card := by simp
    have hpos : 0 < (boxSubspace B c).card := by
      rw [card_boxSubspace]
      exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Fintype.card_ne_zero)
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Equal-cardinality specialization of `coveringNumber_of_isBoxSubspace`: when every fiber has
size $n > 0$, the $M$-covering number of a $B$-box subspace equals
$n^{\min_{B' \in M} |B \setminus B'|}$. -/
theorem coveringNumber_of_isBoxSubspace_const_card {d n : ℕ} {α : Fin d → Type*}
    (hd : 1 ≤ d) (hn : 0 < n) [∀ i : Fin d, Fintype (α i)]
    (hcard : ∀ i : Fin d, Fintype.card (α i) = n)
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty)
    {B : Finset (Fin d)} {S : Finset (∀ i : Fin d, α i)} (hS : IsBoxSubspace B S) :
    coveringNumber M S =
      n ^ ((M.image fun B' : Finset (Fin d) ↦ (B \ B').card).min' (hM.image _)) := by
  have : ∀ i : Fin d, Nonempty (α i) := fun i ↦
    Fintype.card_pos_iff.mp (by rw [hcard i]; exact hn)
  rw [coveringNumber_of_isBoxSubspace hd hM hS]
  let f : Finset (Fin d) → ℕ := fun B' ↦ ∏ j ∈ B \ B', Fintype.card (α j)
  let g : Finset (Fin d) → ℕ := fun B' ↦ (B \ B').card
  have hprod : ∀ B' : Finset (Fin d), f B' = n ^ g B' := fun B' ↦ by simp [f, g, hcard]
  set m₀ := (M.image g).min' (hM.image g)
  apply le_antisymm
  · obtain ⟨B', hB'M, hB'eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hM.image g))
    calc
      (M.image f).min' (hM.image f) ≤ f B' :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨B', hB'M, rfl⟩)
      _ = n ^ g B' := hprod B'
      _ = n ^ m₀ := by rw [hB'eq]
  · obtain ⟨B', hB'M, hB'eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hM.image f))
    rw [← hB'eq, hprod B']
    exact Nat.pow_le_pow_right hn (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨B', hB'M, rfl⟩))

/-- In the equal-cardinality case $n > 0$, a $B$-box subspace has $M$-covering number equal to $1$
whenever $B \subseteq B'$ for some $B' \in M$. -/
lemma coveringNumber_of_isBoxSubspace_const_card_eq_one_of_subset {d n : ℕ} {α : Fin d → Type*}
    (hd : 1 ≤ d) (hn : 0 < n) [∀ i : Fin d, Fintype (α i)]
    (hcard : ∀ i : Fin d, Fintype.card (α i) = n)
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty)
    {B : Finset (Fin d)} {S : Finset (∀ i : Fin d, α i)} (hS : IsBoxSubspace B S)
    (hex : ∃ B' ∈ M, B ⊆ B') :
    coveringNumber M S = 1 := by
  rw [coveringNumber_of_isBoxSubspace_const_card hd hn hcard hM hS]
  obtain ⟨B', hB'M, hBB'⟩ := hex
  let g : Finset (Fin d) → ℕ := fun B'' ↦ (B \ B'').card
  have hgB' : g B' = 0 := by
    simp [g, Finset.sdiff_eq_empty_iff_subset.mpr hBB']
  have hzero : (M.image g).min' (hM.image g) = 0 := by
    apply Nat.eq_zero_of_le_zero
    have hle : (M.image g).min' (hM.image g) ≤ g B' :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨B', hB'M, rfl⟩)
    omega
  rw [hzero, pow_zero]

/-- In the equal-cardinality case $n > 0$, a $B$-box subspace has $M$-covering number at least $n$
whenever $B$ is not contained in any $B' \in M$. -/
lemma le_coveringNumber_of_isBoxSubspace_const_card_of_not_subset {d n : ℕ} {α : Fin d → Type*}
    (hd : 1 ≤ d) (hn : 0 < n) [∀ i : Fin d, Fintype (α i)]
    (hcard : ∀ i : Fin d, Fintype.card (α i) = n)
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty)
    {B : Finset (Fin d)} {S : Finset (∀ i : Fin d, α i)} (hS : IsBoxSubspace B S)
    (hnot : ¬ ∃ B' ∈ M, B ⊆ B') :
    n ≤ coveringNumber M S := by
  rw [coveringNumber_of_isBoxSubspace_const_card hd hn hcard hM hS]
  let g : Finset (Fin d) → ℕ := fun B'' ↦ (B \ B'').card
  obtain ⟨B', hB'M, hB'eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hM.image g))
  have hnsub : ¬ (B ⊆ B') := fun hsub ↦ hnot ⟨B', hB'M, hsub⟩
  have hpos : 1 ≤ g B' :=
    Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hnsub)
  calc
    n = n ^ 1 := (pow_one n).symm
    _ ≤ n ^ ((M.image g).min' (hM.image g)) := by
      rw [← hB'eq]
      exact Nat.pow_le_pow_right hn hpos

/-- Submultiplicativity of covering numbers under family meet: if
$\mathrm{coveringNumber}(M_1, A) \le k_1$ and $\mathrm{coveringNumber}(M_2, A) \le k_2$, then
$\mathrm{coveringNumber}(M_1 \wedge M_2, A) \le k_1 k_2$. -/
theorem coveringNumber_familyMeet_le {ι : Type*} {α : ι → Type*}
    [Finite ι] [DecidableEq ι] [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    {M₁ M₂ : Finset (Finset ι)} (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty)
    {A : Finset (∀ i, α i)} {k₁ k₂ : ℕ}
    (hk₁ : coveringNumber M₁ A ≤ k₁) (hk₂ : coveringNumber M₂ A ≤ k₂) :
    coveringNumber (familyMeet M₁ M₂) A ≤ k₁ * k₂ := by
  classical
  obtain ⟨S₁, hS₁, hcov₁⟩ :=
    (hasCoveringNumberLe_iff M₁ A k₁).mp ((coveringNumber_le_iff hM₁).mp hk₁)
  obtain ⟨S₂, hS₂, hcov₂⟩ :=
    (hasCoveringNumberLe_iff M₂ A k₂).mp ((coveringNumber_le_iff hM₂).mp hk₂)
  choose B₁ hB₁M hB₁S using fun r ↦ (isFamilySubspace_iff M₁ (S₁ r)).mp (hS₁ r)
  choose B₂ hB₂M hB₂S using fun r ↦ (isFamilySubspace_iff M₂ (S₂ r)).mp (hS₂ r)
  choose c₁ hc₁ using fun r₁ ↦ isBoxSubspace_iff_exists_eq_boxSubspace.mp (hB₁S r₁)
  choose c₂ hc₂ using fun r₂ ↦ isBoxSubspace_iff_exists_eq_boxSubspace.mp (hB₂S r₂)
  let e : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂ := finProdFinEquiv.symm
  let c₀ : ∀ i, α i := fun i ↦ Classical.arbitrary (α i)
  rw [coveringNumber_def]
  refine Nat.sInf_le
    ((hasCoveringNumberLe_iff_exists_subsets (familyMeet M₁ M₂) A (k₁ * k₂)).mpr ?_)
  refine ⟨fun r ↦ S₁ (e r).1 ∩ S₂ (e r).2, fun r ↦ ?_, fun x hx ↦ ?_⟩
  · rcases h : e r with ⟨r₁, r₂⟩
    simp only [h]
    have hBmeet : B₁ r₁ ∩ B₂ r₂ ∈ familyMeet M₁ M₂ :=
      mem_familyMeet_iff.mpr ⟨B₁ r₁, hB₁M r₁, B₂ r₂, hB₂M r₂, rfl⟩
    by_cases hne : (S₁ r₁ ∩ S₂ r₂).Nonempty
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
      rw [hc₁ r₁] at hz₁
      rw [hc₂ r₂] at hz₂
      refine ⟨boxSubspace (B₁ r₁ ∩ B₂ r₂) z, isFamilySubspace_boxSubspace hBmeet z, ?_⟩
      rw [hc₁ r₁, hc₂ r₂, boxSubspace_inter_eq hz₁ hz₂]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨boxSubspace (B₁ r₁ ∩ B₂ r₂) c₀, isFamilySubspace_boxSubspace hBmeet c₀, ?_⟩
      rw [hne]
      exact Finset.empty_subset _
  · obtain ⟨r₁, hr₁⟩ := hcov₁ x hx
    obtain ⟨r₂, hr₂⟩ := hcov₂ x hx
    refine ⟨e.symm (r₁, r₂), ?_⟩
    have he : e (e.symm (r₁, r₂)) = (r₁, r₂) := e.apply_symm_apply (r₁, r₂)
    dsimp only
    rw [he]
    exact Finset.mem_inter.mpr ⟨hr₁, hr₂⟩

end FamilyMeetAndBoxCovering

end Papers.arxiv_2311_03344
