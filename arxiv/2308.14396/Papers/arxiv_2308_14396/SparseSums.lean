module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafa{\l} Filip\'ow, Krzysztof Kowitz, Adam
   Kwela, Jacek Tryba, "New Hindman spaces", arXiv:2308.14396 (v1),
   https://arxiv.org/abs/2308.14396 (DOI: https://doi.org/10.1090/proc/15720). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hindman
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Ring

/-!
# Finite Sums, IP-Sets, Very Sparse Sets, and Disjoint-Unions Hindman Theory

This module develops the combinatorial finite-sums and IP-set infrastructure underlying the
construction of Hindman spaces in `paper.tex`:

1. **Finite sums and IP-sets**: The nonempty finite-sums operator `finiteSums`, IP-sets
   `IsIPSet`, sparse finite-sums generators `IsSparseFS` (with unique finite-sum support
   `IsSparseFS.support`), and very sparse finite-sums generators `IsVerySparseFS`.
2. **Existence of very sparse subsets and partition regularity**: Every infinite subset of `ℕ`
   contains a very sparse subset (`Infinite.exists_subset_isVerySparseFS`), and IP-sets are
   partition regular (`Infinite.exists_infinite_finiteSums_subset_or`, `IsIPSet.of_union`,
   `Infinite.exists_infinite_finiteSums_subset_sdiff`) via `Hindman.FS_partition_regular`.
3. **Diagonalization and tail stabilization of finite sums**: Diagonalization along decreasing
   chains of finite-sum sets rooted at a very sparse generator
   (`IsVerySparseFS.exists_infinite_finiteSums_sdiff_subset`), countable avoidance of
   non-IP-sets (`Infinite.exists_infinite_finiteSums_disjoint`), and tail containment inside
   very sparse finite-sum sets (`IsVerySparseFS.exists_finiteSums_sdiff_subset`).
4. **Homogeneity of IP-sets and finitary disjoint-unions Ramsey bound**: Binary-support coding
   yields the homogeneity map for IP-sets (`IsIPSet.exists_homogeneity_map`) and, via Tychonoff
   compactness on `Finset ℕ → Bool`, the finitary monochromatic disjoint-unions theorem with
   strictly increasing block order and cardinalities
   (`exists_fin_disjoint_finsets_mono`).

## Main declarations

- `finiteSums`, `IsIPSet`, `IsSparseFS`, `IsSparseFS.support`,
  `IsVerySparseFS`: finite sums, IP-sets, sparse and very sparse sets, and unique supports.
- `Infinite.exists_subset_isVerySparseFS`: every infinite set in `ℕ` has a very sparse subset.
- `Infinite.exists_infinite_finiteSums_subset_or`, `IsIPSet.of_union`,
  `Infinite.exists_infinite_finiteSums_subset_sdiff`: binary partition regularity of IP-sets.
- `IsVerySparseFS.exists_infinite_finiteSums_sdiff_subset`,
  `Infinite.exists_infinite_finiteSums_disjoint`,
  `IsVerySparseFS.exists_finiteSums_sdiff_subset`: diagonalization and tail inclusion for
  finite sums.
- `IsIPSet.exists_homogeneity_map`: homogeneity map witnessing that every IP-set is
  combinatorially isomorphic to `ℕ` with respect to the Hindman ideal.
- `exists_fin_disjoint_finsets_mono`: finitary Hindman disjoint-unions theorem with
  strictly increasing elements and cardinalities.

## Source correspondence

Corresponds to `paper.tex`:
- Preliminaries (lines 194–205): `finiteSums`, `IsIPSet`,
  `Infinite.exists_infinite_finiteSums_subset_or`, `IsIPSet.of_union`,
  `Infinite.exists_infinite_finiteSums_subset_sdiff`.
- Section 3 definitions (lines 351–353): `IsSparseFS`, `IsSparseFS.support`,
  `IsVerySparseFS`.
- Lemma 2.2 (lines 355–375): `Infinite.exists_subset_isVerySparseFS`.
- Lemma 2.3 (lines 377–391): `IsVerySparseFS.exists_infinite_finiteSums_sdiff_subset`.
- Lemma 2.4 (lines 393–400): `Infinite.exists_infinite_finiteSums_disjoint`.
- Homogeneity of the Hindman ideal (lines 431–434): `IsIPSet.exists_homogeneity_map`.
- Folkman / finite disjoint-unions example (lines 595–600):
  `exists_fin_disjoint_finsets_mono`.
- Lemma 3.1 (lines 630–642):
  `IsVerySparseFS.exists_finiteSums_sdiff_subset`.
-/

public section

namespace Papers.arxiv_2308_14396

/-! ### 1. Finite sums, IP-sets, sparse sets, and very sparse sets -/

/-- The set $\mathrm{FS}(D)$ of all sums of nonempty finite subsets of $D \subseteq \mathbb{N}$. -/
def finiteSums (D : Set ℕ) : Set ℕ :=
  {n : ℕ | ∃ F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ D ∧ ∑ i ∈ F, i = n}

/-- Definitional equality for `finiteSums`. -/
theorem finiteSums_def (D : Set ℕ) :
    finiteSums D = {n : ℕ | ∃ F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ D ∧ ∑ i ∈ F, i = n} := by
  rfl

@[simp, grind =]
theorem mem_finiteSums_iff {D : Set ℕ} {n : ℕ} :
    n ∈ finiteSums D ↔ ∃ F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ D ∧ ∑ i ∈ F, i = n := by
  rfl

@[simp]
theorem finiteSums_empty : finiteSums (∅ : Set ℕ) = ∅ := by
  ext n
  simp only [mem_finiteSums_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨F, ⟨a, ha⟩, hF, -⟩
  exact hF ha

/-- Every set $D \subseteq \mathbb{N}$ is contained in its set of nonempty finite sums
$\mathrm{FS}(D)$ via singleton sums. -/
theorem subset_finiteSums {D : Set ℕ} : D ⊆ finiteSums D := by
  intro x hx
  exact ⟨{x}, Finset.singleton_nonempty x, by simpa using hx, by simp⟩

/-- Monotonicity of `finiteSums` with respect to set inclusion. -/
theorem finiteSums_mono {D₁ D₂ : Set ℕ} (h : D₁ ⊆ D₂) : finiteSums D₁ ⊆ finiteSums D₂ := by
  rintro n ⟨F, hne, hF, rfl⟩
  exact ⟨F, hne, hF.trans h, rfl⟩

/-- Any element of $D$ belongs to $\mathrm{FS}(D)$. -/
theorem mem_finiteSums_of_mem {D : Set ℕ} {x : ℕ} (hx : x ∈ D) : x ∈ finiteSums D :=
  subset_finiteSums hx

/-- Adding $x \in D$ to a finite sum of elements of $D$ strictly exceeding $x$ yields an element of
$\mathrm{FS}(D)$. -/
theorem add_mem_finiteSums_of_gt {D : Set ℕ} {x y : ℕ} (hx : x ∈ D)
    (hy : y ∈ finiteSums (D \ Set.Iic x)) : x + y ∈ finiteSums D := by
  rcases hy with ⟨F, _, hF, rfl⟩
  have hxF : x ∉ F := fun hmem ↦ (hF hmem).2 (Set.mem_Iic.mpr le_rfl)
  refine ⟨insert x F, Finset.insert_nonempty x F, ?_, Finset.sum_insert hxF⟩
  rw [Finset.coe_insert]
  exact Set.insert_subset hx (hF.trans Set.sdiff_subset)

/-- Adding $x \in D$ with $k \le x$ to a finite sum of elements of $D$ strictly exceeding $x$
yields an element of $\mathrm{FS}(D \setminus \{0, \dots, k - 1\})$. -/
theorem add_mem_finiteSums_sdiff_of_gt {D : Set ℕ} {k x y : ℕ} (hk : k ≤ x) (hx : x ∈ D)
    (hy : y ∈ finiteSums (D \ Set.Iic x)) : x + y ∈ finiteSums (D \ Set.Iio k) := by
  have hx' : x ∈ D \ Set.Iio k := ⟨hx, by simp [hk]⟩
  have hsub : D \ Set.Iic x ⊆ (D \ Set.Iio k) \ Set.Iic x := by
    rintro z ⟨hzD, hzIic⟩
    refine ⟨⟨hzD, ?_⟩, hzIic⟩
    simp only [Set.mem_Iic, not_le] at hzIic
    simp only [Set.mem_Iio, not_lt]
    exact hk.trans hzIic.le
  exact add_mem_finiteSums_of_gt hx' (finiteSums_mono hsub hy)

/-- Removing $\{0, \dots, m\}$ before taking finite sums agrees with removing
$\{0, \dots, m + 1 - 1\}$. -/
theorem finiteSums_sdiff_Iic_eq_Iio (D : Set ℕ) (m : ℕ) :
    finiteSums (D \ Set.Iic m) = finiteSums (D \ Set.Iio (m + 1)) := by
  congr 2
  ext x
  simp

/-- A subset $A \subseteq \mathbb{N}$ is an IP-set if it contains $\mathrm{FS}(D)$ for some
infinite subset $D \subseteq \mathbb{N}$. -/
def IsIPSet (A : Set ℕ) : Prop :=
  ∃ D : Set ℕ, D.Infinite ∧ finiteSums D ⊆ A

/-- Definitional equality for `IsIPSet`. -/
theorem isIPSet_def (A : Set ℕ) :
    IsIPSet A = (∃ D : Set ℕ, D.Infinite ∧ finiteSums D ⊆ A) := by
  rfl

@[simp, grind =]
theorem isIPSet_iff {A : Set ℕ} :
    IsIPSet A ↔ ∃ D : Set ℕ, D.Infinite ∧ finiteSums D ⊆ A := by
  rfl

/-- Supersets of IP-sets are IP-sets. -/
theorem IsIPSet.mono {A B : Set ℕ} (hA : IsIPSet A) (hAB : A ⊆ B) : IsIPSet B := by
  rcases hA with ⟨D, hD, hDA⟩
  exact ⟨D, hD, hDA.trans hAB⟩

/-- The full set $\mathbb{N}$ is an IP-set. -/
theorem isIPSet_univ : IsIPSet (Set.univ : Set ℕ) :=
  ⟨Set.univ, Set.infinite_univ, Set.subset_univ _⟩

/-- No finite subset of $\mathbb{N}$ is an IP-set. -/
theorem not_isIPSet_of_finite {A : Set ℕ} (hA : A.Finite) : ¬ IsIPSet A := by
  rintro ⟨D, hD, hDA⟩
  exact hD (hA.subset (subset_finiteSums.trans hDA))

/-- For any infinite subset $D \subseteq \mathbb{N}$, $\mathrm{FS}(D)$ is an IP-set. -/
theorem Infinite.isIPSet_finiteSums {D : Set ℕ} (hD : D.Infinite) : IsIPSet (finiteSums D) :=
  ⟨D, hD, Set.Subset.rfl⟩

/-- An infinite subset $D \subseteq \mathbb{N}$ is sparse if every $x \in \mathrm{FS}(D)$ admits a
unique nonempty finite subset $F \subseteq D$ summing to $x$. -/
@[expose] def IsSparseFS (D : Set ℕ) : Prop :=
  D.Infinite ∧ ∀ x ∈ finiteSums D, ∃! F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ D ∧ ∑ i ∈ F, i = x

/-- Definitional equality for `IsSparseFS`. -/
theorem isSparseFS_def (D : Set ℕ) :
    IsSparseFS D = (D.Infinite ∧
      ∀ x ∈ finiteSums D, ∃! F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ D ∧ ∑ i ∈ F, i = x) := by
  rfl

@[simp, grind =]
theorem isSparseFS_iff {D : Set ℕ} :
    IsSparseFS D ↔ D.Infinite ∧
      ∀ x ∈ finiteSums D, ∃! F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ D ∧ ∑ i ∈ F, i = x := by
  rfl

/-- Every sparse set is infinite. -/
theorem IsSparseFS.infinite {D : Set ℕ} (hD : IsSparseFS D) : D.Infinite :=
  hD.1

/-- The unique nonempty finite subset $F \subseteq D$ summing to $x \in \mathrm{FS}(D)$ when $D$ is
sparse. -/
noncomputable def IsSparseFS.support {D : Set ℕ} (hD : IsSparseFS D) {x : ℕ}
    (hx : x ∈ finiteSums D) : Finset ℕ :=
  (hD.2 x hx).choose

/-- Specification of `IsSparseFS.support`: it is a nonempty finite subset of $D$ summing to
$x$. -/
theorem IsSparseFS.support_spec {D : Set ℕ} (hD : IsSparseFS D) {x : ℕ} (hx : x ∈ finiteSums D) :
    (hD.support hx).Nonempty ∧ (↑(hD.support hx) : Set ℕ) ⊆ D ∧ ∑ i ∈ hD.support hx, i = x :=
  (hD.2 x hx).choose_spec.1

/-- Uniqueness of `IsSparseFS.support`: any nonempty finite subset $F \subseteq D$ summing to
$x \in \mathrm{FS}(D)$ equals `hD.support hx`. -/
theorem IsSparseFS.support_eq {D : Set ℕ} (hD : IsSparseFS D) {x : ℕ} (hx : x ∈ finiteSums D)
    {F : Finset ℕ} (hFne : F.Nonempty) (hFD : (↑F : Set ℕ) ⊆ D) (hFsum : ∑ i ∈ F, i = x) :
    hD.support hx = F :=
  ((hD.2 x hx).choose_spec.2 F ⟨hFne, hFD, hFsum⟩).symm

/-- An infinite set $D \subseteq \mathbb{N}$ is very sparse if it is sparse and whenever two finite
subsets $F, F' \subseteq D$ overlap, the sum $\sum_{i \in F} i + \sum_{i \in F'} i$ does not lie in
$\mathrm{FS}(D)$. -/
@[expose] def IsVerySparseFS (D : Set ℕ) : Prop :=
  IsSparseFS D ∧ ∀ F F' : Finset ℕ, (↑F : Set ℕ) ⊆ D → (↑F' : Set ℕ) ⊆ D →
    (F ∩ F').Nonempty → (∑ i ∈ F, i) + (∑ i ∈ F', i) ∉ finiteSums D

/-- Definitional equality for `IsVerySparseFS`. -/
theorem isVerySparseFS_def (D : Set ℕ) :
    IsVerySparseFS D = (IsSparseFS D ∧ ∀ F F' : Finset ℕ, (↑F : Set ℕ) ⊆ D → (↑F' : Set ℕ) ⊆ D →
      (F ∩ F').Nonempty → (∑ i ∈ F, i) + (∑ i ∈ F', i) ∉ finiteSums D) := by
  rfl

@[simp, grind =]
theorem isVerySparseFS_iff {D : Set ℕ} :
    IsVerySparseFS D ↔ IsSparseFS D ∧ ∀ F F' : Finset ℕ, (↑F : Set ℕ) ⊆ D → (↑F' : Set ℕ) ⊆ D →
      (F ∩ F').Nonempty → (∑ i ∈ F, i) + (∑ i ∈ F', i) ∉ finiteSums D := by
  rfl

/-- Every very sparse set is sparse. -/
theorem IsVerySparseFS.isSparseFS {D : Set ℕ} (hD : IsVerySparseFS D) : IsSparseFS D :=
  hD.1

/-- Every very sparse set is infinite. -/
theorem IsVerySparseFS.infinite {D : Set ℕ} (hD : IsVerySparseFS D) : D.Infinite :=
  hD.1.1

/-- Zero never belongs to a very sparse subset of $\mathbb{N}$. -/
theorem IsVerySparseFS.zero_notMem {D : Set ℕ} (hD : IsVerySparseFS D) : 0 ∉ D := by
  intro h0
  have hsub : (↑({0} : Finset ℕ) : Set ℕ) ⊆ D := by simpa using h0
  have hne : (({0} : Finset ℕ) ∩ {0}).Nonempty := by simp
  have hnot := hD.2 {0} {0} hsub hsub hne
  simpa using hnot (mem_finiteSums_of_mem h0)

/-- Any infinite subset of a very sparse set is itself very sparse. -/
theorem IsVerySparseFS.subset_of_infinite {D E : Set ℕ} (hD : IsVerySparseFS D) (hED : E ⊆ D)
    (hE : E.Infinite) : IsVerySparseFS E := by
  refine ⟨⟨hE, fun x hx ↦ ?_⟩, fun F F' hF hF' hne hmem ↦ ?_⟩
  · rcases hx with ⟨F₀, hne₀, hF₀, hsum₀⟩
    refine ⟨F₀, ⟨hne₀, hF₀, hsum₀⟩, fun F₁ ⟨hne₁, hF₁, hsum₁⟩ ↦ ?_⟩
    have hxD : x ∈ finiteSums D := ⟨F₀, hne₀, hF₀.trans hED, hsum₀⟩
    rw [← hD.1.support_eq hxD hne₀ (hF₀.trans hED) hsum₀,
      ← hD.1.support_eq hxD hne₁ (hF₁.trans hED) hsum₁]
  · exact hD.2 F F' (hF.trans hED) (hF'.trans hED) hne (finiteSums_mono hED hmem)

private lemma zero_notMem_finiteSums_of_isVerySparseFS {D : Set ℕ} (hD : IsVerySparseFS D) :
    0 ∉ finiteSums D := by
  rintro ⟨F, ⟨a, ha⟩, hFD, hsum⟩
  have ha0 : a ≠ 0 := fun h ↦ hD.zero_notMem (h ▸ hFD ha)
  have hle : a ≤ ∑ i ∈ F, i := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) ha
  omega

/-! ### 2. Very sparse subsets, partition regularity, and finite-sum diagonalization -/

private lemma eq_of_sum_eq_of_superincreasing {d : ℕ → ℕ}
    (hgt : ∀ n, ∑ i ∈ Finset.range n, d i < d n) {I₁ I₂ : Finset ℕ}
    (hsum : ∑ i ∈ I₁, d i = ∑ i ∈ I₂, d i) : I₁ = I₂ := by
  classical
  by_contra hne
  have hdiff_sum : ∑ i ∈ I₁ \ I₂, d i = ∑ i ∈ I₂ \ I₁, d i := by
    have h1 : ∑ i ∈ I₁ \ I₂, d i + ∑ i ∈ I₁ ∩ I₂, d i = ∑ i ∈ I₁, d i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I₁ I₂), Finset.sdiff_union_inter]
    have h2 : ∑ i ∈ I₂ \ I₁, d i + ∑ i ∈ I₁ ∩ I₂, d i = ∑ i ∈ I₂, d i := by
      rw [Finset.inter_comm I₁ I₂, ← Finset.sum_union (Finset.disjoint_sdiff_inter I₂ I₁),
        Finset.sdiff_union_inter]
    omega
  have hunion_ne : ((I₁ \ I₂) ∪ (I₂ \ I₁)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hne
    ext x
    have h1 : x ∉ I₁ \ I₂ := fun hx ↦ Finset.notMem_empty x (hemp ▸ Finset.mem_union_left _ hx)
    have h2 : x ∉ I₂ \ I₁ := fun hx ↦ Finset.notMem_empty x (hemp ▸ Finset.mem_union_right _ hx)
    simp only [Finset.mem_sdiff, not_and, Classical.not_not] at h1 h2
    exact ⟨h1, h2⟩
  let m := ((I₁ \ I₂) ∪ (I₂ \ I₁)).max' hunion_ne
  have hm_mem := Finset.max'_mem ((I₁ \ I₂) ∪ (I₂ \ I₁)) hunion_ne
  rcases Finset.mem_union.mp hm_mem with hm1 | hm2
  · have hsub : I₂ \ I₁ ⊆ Finset.range m := by
      intro i hi
      have hle : i ≤ m := Finset.le_max' _ _ (Finset.mem_union_right _ hi)
      have hne_m : i ≠ m := by
        rintro rfl
        exact (Finset.mem_sdiff.mp hm1).2 (Finset.mem_sdiff.mp hi).1
      exact Finset.mem_range.mpr (lt_of_le_of_ne hle hne_m)
    have hle1 : ∑ i ∈ I₂ \ I₁, d i ≤ ∑ i ∈ Finset.range m, d i :=
      Finset.sum_le_sum_of_subset hsub
    have hle2 : d m ≤ ∑ i ∈ I₁ \ I₂, d i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm1
    have hlt := hgt m
    omega
  · have hsub : I₁ \ I₂ ⊆ Finset.range m := by
      intro i hi
      have hle : i ≤ m := Finset.le_max' _ _ (Finset.mem_union_left _ hi)
      have hne_m : i ≠ m := by
        rintro rfl
        exact (Finset.mem_sdiff.mp hm2).2 (Finset.mem_sdiff.mp hi).1
      exact Finset.mem_range.mpr (lt_of_le_of_ne hle hne_m)
    have hle1 : ∑ i ∈ I₁ \ I₂, d i ≤ ∑ i ∈ Finset.range m, d i :=
      Finset.sum_le_sum_of_subset hsub
    have hle2 : d m ≤ ∑ i ∈ I₂ \ I₁, d i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm2
    have hlt := hgt m
    omega

private lemma not_exists_sum_eq_of_inter_nonempty {d : ℕ → ℕ} (hd0 : 0 < d 0)
    (hgt : ∀ n, 2 * ∑ i ∈ Finset.range n, d i < d n) :
    ∀ (n : ℕ) {I I' : Finset ℕ}, I ⊆ Finset.range n → I' ⊆ Finset.range n →
      (I ∩ I').Nonempty → ¬ ∃ K : Finset ℕ, (∑ i ∈ I, d i) + (∑ i ∈ I', d i) = ∑ k ∈ K, d k := by
  have hgt1 : ∀ n, ∑ i ∈ Finset.range n, d i < d n := fun n ↦ by
    rcases n with _ | n
    · simpa using hd0
    · have h := hgt (n + 1)
      omega
  have hmono : StrictMono d := strictMono_nat_of_lt_succ fun n ↦ by
    have hle : d n ≤ ∑ i ∈ Finset.range (n + 1), d i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact lt_of_le_of_lt hle (hgt1 (n + 1))
  intro n
  induction n with
  | zero =>
    rintro I I' hI - ⟨x, hx⟩
    exact absurd (hI (Finset.mem_of_mem_inter_left hx)) (by simp)
  | succ n ih =>
    rintro I I' hI hI' hne ⟨K, hKsum⟩
    have hLHS_lt : (∑ i ∈ I, d i) + (∑ i ∈ I', d i) < d (n + 1) := by
      have h1 : ∑ i ∈ I, d i ≤ ∑ i ∈ Finset.range (n + 1), d i := Finset.sum_le_sum_of_subset hI
      have h2 : ∑ i ∈ I', d i ≤ ∑ i ∈ Finset.range (n + 1), d i := Finset.sum_le_sum_of_subset hI'
      have h3 := hgt (n + 1)
      omega
    have hK_sub : K ⊆ Finset.range (n + 1) := by
      intro k hk
      rw [Finset.mem_range]
      by_contra! hle
      have hdk : d (n + 1) ≤ d k := hmono.monotone hle
      have hk_le : d k ≤ ∑ j ∈ K, d j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
      omega
    by_cases hnI : n ∈ I <;> by_cases hnI' : n ∈ I'
    · have h1 : d n ≤ ∑ i ∈ I, d i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hnI
      have h2 : d n ≤ ∑ i ∈ I', d i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hnI'
      have hK_le : ∑ k ∈ K, d k ≤ ∑ k ∈ Finset.range n, d k + d n := by
        rw [← Finset.sum_range_succ]
        exact Finset.sum_le_sum_of_subset hK_sub
      have h3 := hgt1 n
      omega
    · have hI'_sub : I' ⊆ Finset.range n := fun i hi ↦
        Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hI' hi)))
          (fun h ↦ hnI' (h ▸ hi)))
      have hI_erase_sub : I.erase n ⊆ Finset.range n := fun i hi ↦
        Finset.mem_range.mpr (lt_of_le_of_ne
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hI (Finset.mem_of_mem_erase hi))))
          (Finset.ne_of_mem_erase hi))
      have hnK : n ∈ K := by
        by_contra hnK
        have hK_sub' : K ⊆ Finset.range n := fun k hk ↦
          Finset.mem_range.mpr (lt_of_le_of_ne
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hK_sub hk))) (fun h ↦ hnK (h ▸ hk)))
        have hK_le : ∑ k ∈ K, d k ≤ ∑ k ∈ Finset.range n, d k :=
          Finset.sum_le_sum_of_subset hK_sub'
        have hdI : d n ≤ ∑ i ∈ I, d i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hnI
        have h3 := hgt1 n
        omega
      have hne' : (I.erase n ∩ I').Nonempty := by
        rcases hne with ⟨x, hx⟩
        have hxI : x ∈ I := Finset.mem_of_mem_inter_left hx
        have hxI' : x ∈ I' := Finset.mem_of_mem_inter_right hx
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ hnI' (h ▸ hxI'), hxI⟩, hxI'⟩⟩
      refine ih hI_erase_sub hI'_sub hne' ⟨K.erase n, ?_⟩
      have heI := Finset.sum_erase_add I d hnI
      have heK := Finset.sum_erase_add K d hnK
      omega
    · have hI_sub : I ⊆ Finset.range n := fun i hi ↦
        Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hI hi)))
          (fun h ↦ hnI (h ▸ hi)))
      have hI'_erase_sub : I'.erase n ⊆ Finset.range n := fun i hi ↦
        Finset.mem_range.mpr (lt_of_le_of_ne
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hI' (Finset.mem_of_mem_erase hi))))
          (Finset.ne_of_mem_erase hi))
      have hnK : n ∈ K := by
        by_contra hnK
        have hK_sub' : K ⊆ Finset.range n := fun k hk ↦
          Finset.mem_range.mpr (lt_of_le_of_ne
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hK_sub hk))) (fun h ↦ hnK (h ▸ hk)))
        have hK_le : ∑ k ∈ K, d k ≤ ∑ k ∈ Finset.range n, d k :=
          Finset.sum_le_sum_of_subset hK_sub'
        have hdI' : d n ≤ ∑ i ∈ I', d i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hnI'
        have h3 := hgt1 n
        omega
      have hne' : (I ∩ I'.erase n).Nonempty := by
        rcases hne with ⟨x, hx⟩
        have hxI : x ∈ I := Finset.mem_of_mem_inter_left hx
        have hxI' : x ∈ I' := Finset.mem_of_mem_inter_right hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hxI, Finset.mem_erase.mpr ⟨fun h ↦ hnI (h ▸ hxI), hxI'⟩⟩⟩
      refine ih hI_sub hI'_erase_sub hne' ⟨K.erase n, ?_⟩
      have heI' := Finset.sum_erase_add I' d hnI'
      have heK := Finset.sum_erase_add K d hnK
      omega
    · have hI_sub : I ⊆ Finset.range n := fun i hi ↦
        Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hI hi)))
          (fun h ↦ hnI (h ▸ hi)))
      have hI'_sub : I' ⊆ Finset.range n := fun i hi ↦
        Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hI' hi)))
          (fun h ↦ hnI' (h ▸ hi)))
      exact ih hI_sub hI'_sub hne ⟨K, hKsum⟩

/-- Every infinite subset $D \subseteq \mathbb{N}$ contains a very sparse subset
$D' \subseteq D$. -/
theorem Infinite.exists_subset_isVerySparseFS {D : Set ℕ} (hD : D.Infinite) :
    ∃ D' ⊆ D, IsVerySparseFS D' := by
  classical
  have hD₀ : (D \ {0}).Infinite := hD.sdiff (Set.finite_singleton 0)
  let chooseGt : ℕ → ℕ := fun B ↦ (hD₀.exists_gt B).choose
  have hmem : ∀ B, chooseGt B ∈ D \ {0} := fun B ↦ (hD₀.exists_gt B).choose_spec.1
  have hlt : ∀ B, B < chooseGt B := fun B ↦ (hD₀.exists_gt B).choose_spec.2
  let S : ℕ → ℕ := Nat.rec 0 (fun _ s ↦ s + chooseGt (2 * s))
  let d : ℕ → ℕ := fun n ↦ chooseGt (2 * S n)
  have hS_eq : ∀ n, S n = ∑ i ∈ Finset.range n, d i := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih => simp [S, d, Finset.sum_range_succ, ih]
  have hd0 : 0 < d 0 := hlt 0
  have hd_gt : ∀ n, 2 * ∑ i ∈ Finset.range n, d i < d n := fun n ↦ by
    rw [← hS_eq n]
    exact hlt (2 * S n)
  have hd_gt1 : ∀ n, ∑ i ∈ Finset.range n, d i < d n := fun n ↦ by
    rcases n with _ | n
    · simpa using hd0
    · have h := hd_gt (n + 1)
      omega
  have hmono : StrictMono d := strictMono_nat_of_lt_succ fun n ↦ by
    have hle : d n ≤ ∑ i ∈ Finset.range (n + 1), d i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact lt_of_le_of_lt hle (hd_gt1 (n + 1))
  have hinj : Function.Injective d := hmono.injective
  let D' : Set ℕ := Set.range d
  have hD'sub : D' ⊆ D := by
    rintro _ ⟨n, rfl⟩
    exact (hmem (2 * S n)).1
  have hpre : ∀ {F : Finset ℕ}, (↑F : Set ℕ) ⊆ D' →
      (F.preimage d hinj.injOn).image d = F := by
    intro F hF
    ext x
    simp only [Finset.mem_image, Finset.mem_preimage]
    refine ⟨by rintro ⟨i, hx, rfl⟩; exact hx, fun hx ↦ ?_⟩
    rcases hF hx with ⟨i, rfl⟩
    exact ⟨i, hx, rfl⟩
  have hsum_img : ∀ I : Finset ℕ, ∑ y ∈ I.image d, y = ∑ i ∈ I, d i :=
    fun I ↦ Finset.sum_image (f := id) hinj.injOn
  refine ⟨D', hD'sub, ⟨Set.infinite_range_of_injective hinj, fun x hx ↦ ?_⟩,
    fun F F' hF hF' hne hmem_sum ↦ ?_⟩
  · rcases hx with ⟨F₀, hne₀, hF₀, hsum₀⟩
    refine ⟨F₀, ⟨hne₀, hF₀, hsum₀⟩, fun F₁ ⟨_, hF₁, hsum₁⟩ ↦ ?_⟩
    let I₀ := F₀.preimage d hinj.injOn
    let I₁ := F₁.preimage d hinj.injOn
    have hI₀ : I₀.image d = F₀ := hpre hF₀
    have hI₁ : I₁.image d = F₁ := hpre hF₁
    have hsum_eq : ∑ i ∈ I₁, d i = ∑ i ∈ I₀, d i := by
      rw [← hsum_img I₁, ← hsum_img I₀, hI₁, hI₀, hsum₁, hsum₀]
    rw [← hI₁, ← hI₀, eq_of_sum_eq_of_superincreasing hd_gt1 hsum_eq]
  · rcases hmem_sum with ⟨G, _, hG, hGsum⟩
    let I := F.preimage d hinj.injOn
    let I' := F'.preimage d hinj.injOn
    let K := G.preimage d hinj.injOn
    have hI : I.image d = F := hpre hF
    have hI' : I'.image d = F' := hpre hF'
    have hK : K.image d = G := hpre hG
    have hII'_ne : (I ∩ I').Nonempty := by
      rcases hne with ⟨y, hy⟩
      rcases hF (Finset.mem_of_mem_inter_left hy) with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr (Finset.mem_of_mem_inter_left hy),
        Finset.mem_preimage.mpr (Finset.mem_of_mem_inter_right hy)⟩⟩
    let N := (I ∪ I').sup (· + 1)
    have hI_sub : I ⊆ Finset.range N := fun i hi ↦
      Finset.mem_range.mpr (Finset.le_sup (f := (· + 1)) (Finset.mem_union_left I' hi))
    have hI'_sub : I' ⊆ Finset.range N := fun i hi ↦
      Finset.mem_range.mpr (Finset.le_sup (f := (· + 1)) (Finset.mem_union_right I hi))
    refine not_exists_sum_eq_of_inter_nonempty hd0 hd_gt N hI_sub hI'_sub hII'_ne ⟨K, ?_⟩
    rw [← hsum_img I, ← hsum_img I', ← hsum_img K, hI, hI', hK, hGsum]

private lemma hindmanFS_subset_finiteSums_range {a : Stream' ℕ} (ha : Function.Injective a)
    {m : ℕ} (hm : Hindman.FS a m) : m ∈ finiteSums (Set.range a) := by
  induction hm with
  | head b =>
    exact mem_finiteSums_of_mem ⟨0, rfl⟩
  | of_tail b m _ ih =>
    have htail_inj : Function.Injective b.tail := fun i j hij ↦ Nat.succ.inj (ha hij)
    have htail_sub : Set.range b.tail ⊆ Set.range b := by
      rintro _ ⟨i, rfl⟩
      exact ⟨i + 1, rfl⟩
    exact finiteSums_mono htail_sub (ih htail_inj)
  | cons b m _ ih =>
    have htail_inj : Function.Injective b.tail := fun i j hij ↦ Nat.succ.inj (ha hij)
    rcases ih htail_inj with ⟨F, _, hF, rfl⟩
    have hnot : b.head ∉ F := by
      intro hmem
      rcases hF hmem with ⟨i, hi⟩
      exact Nat.succ_ne_zero i (ha hi)
    refine ⟨insert b.head F, Finset.insert_nonempty _ _, ?_, Finset.sum_insert hnot⟩
    rw [Finset.coe_insert]
    refine Set.insert_subset ⟨0, rfl⟩ (hF.trans ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, rfl⟩

private lemma finiteSums_range_subset_hindmanFS (a : Stream' ℕ) :
    finiteSums (Set.range a) ⊆ {m : ℕ | Hindman.FS a m} := by
  classical
  rintro m ⟨F, hne, hF, rfl⟩
  let idx : ℕ → ℕ := fun x ↦ if hx : x ∈ Set.range a then hx.choose else 0
  have hidx_eq : ∀ x ∈ F, a (idx x) = x := by
    intro x hx
    have hxr : x ∈ Set.range a := hF hx
    simpa [idx, hxr] using hxr.choose_spec
  have hinj : Set.InjOn idx ↑F := by
    intro x hx y hy hxy
    rw [← hidx_eq x hx, ← hidx_eq y hy, hxy]
  have hsum : ∑ x ∈ F, x = (F.image idx).sum (fun i ↦ a.get i) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun x hx ↦ (hidx_eq x hx).symm
  rw [Set.mem_ofPred_eq, hsum]
  exact Hindman.FS.finsetSum a (F.image idx) (hne.image idx)

/-- Binary partition regularity of finite sums: if $\mathrm{FS}(D) \subseteq A_1 \cup A_2$ for an
infinite set $D \subseteq \mathbb{N}$, there exists an infinite set $E \subseteq \mathbb{N}$ with
$\mathrm{FS}(E) \subseteq \mathrm{FS}(D)$ and either $\mathrm{FS}(E) \subseteq A_1$ or
$\mathrm{FS}(E) \subseteq A_2$. -/
theorem Infinite.exists_infinite_finiteSums_subset_or {D : Set ℕ} (hD : D.Infinite)
    {A₁ A₂ : Set ℕ} (hsub : finiteSums D ⊆ A₁ ∪ A₂) :
    ∃ E : Set ℕ, E.Infinite ∧ finiteSums E ⊆ finiteSums D ∧
      (finiteSums E ⊆ A₁ ∨ finiteSums E ⊆ A₂) := by
  obtain ⟨D', hD'sub, hVS⟩ := Infinite.exists_subset_isVerySparseFS hD
  have hD'inf : D'.Infinite := hVS.infinite
  let a : Stream' ℕ := Nat.nth (· ∈ D')
  have ha_inj : Function.Injective a := Nat.nth_injective hD'inf
  have ha_range : Set.range a = D' := Nat.range_nth_of_infinite hD'inf
  let C₁ : Set ℕ := A₁ ∩ finiteSums D'
  let C₂ : Set ℕ := A₂ ∩ finiteSums D'
  have hcov : ∀ m, Hindman.FS a m → m ∈ ⋃₀ ({C₁, C₂} : Set (Set ℕ)) := by
    intro m hm
    have hmD' : m ∈ finiteSums D' := ha_range ▸ hindmanFS_subset_finiteSums_range ha_inj hm
    rcases hsub (finiteSums_mono hD'sub hmD') with hm1 | hm2
    · exact Set.mem_sUnion.mpr ⟨C₁, by simp, hm1, hmD'⟩
    · exact Set.mem_sUnion.mpr ⟨C₂, by simp, hm2, hmD'⟩
  obtain ⟨c, hc_mem, b, hb⟩ :=
    Hindman.FS_partition_regular a {C₁, C₂} (Set.toFinite _) hcov
  have hb_D' : ∀ m, Hindman.FS b m → m ∈ finiteSums D' := by
    intro m hm
    rcases Set.mem_insert_iff.mp hc_mem with rfl | hc2
    · exact (hb m hm).2
    · rw [Set.mem_singleton_iff.mp hc2] at hb
      exact (hb m hm).2
  have hb_inj : Function.Injective b := by
    have hlt_ne : ∀ {i j : ℕ}, i < j → b i ≠ b j := by
      intro i j hij heq
      have hbi : b.get i ∈ finiteSums D' := hb_D' _ (Hindman.FS.singleton b i)
      have hbij : b.get i + b.get j ∈ finiteSums D' := hb_D' _ (Hindman.FS.add_two b i j hij)
      let F := hVS.isSparseFS.support hbi
      obtain ⟨hFne, hFD', hFsum⟩ := hVS.isSparseFS.support_spec hbi
      have hbg : b.get i = b.get j := heq
      have hsum2 : (∑ x ∈ F, x) + (∑ x ∈ F, x) ∈ finiteSums D' := by
        rw [hFsum]
        nth_rw 2 [hbg]
        exact hbij
      exact hVS.2 F F hFD' hFD' (by simpa using hFne) hsum2
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hlt_ne h)
    · rfl
    · exact absurd hij.symm (hlt_ne h)
  refine ⟨Set.range b, Set.infinite_range_of_injective hb_inj, ?_, ?_⟩
  · exact (finiteSums_range_subset_hindmanFS b).trans
      (fun m hm ↦ finiteSums_mono hD'sub (hb_D' m hm))
  · rcases Set.mem_insert_iff.mp hc_mem with rfl | hc2
    · exact Or.inl ((finiteSums_range_subset_hindmanFS b).trans fun m hm ↦ (hb m hm).1)
    · rw [Set.mem_singleton_iff.mp hc2] at hb
      exact Or.inr ((finiteSums_range_subset_hindmanFS b).trans fun m hm ↦ (hb m hm).1)

/-- If the union of two subsets of $\mathbb{N}$ is an IP-set, at least one of them is an IP-set. -/
theorem IsIPSet.of_union {A₁ A₂ : Set ℕ} (h : IsIPSet (A₁ ∪ A₂)) : IsIPSet A₁ ∨ IsIPSet A₂ := by
  rcases h with ⟨D, hD, hsub⟩
  rcases Infinite.exists_infinite_finiteSums_subset_or hD hsub with ⟨E, hE, -, h1 | h2⟩
  · exact Or.inl ⟨E, hE, h1⟩
  · exact Or.inr ⟨E, hE, h2⟩

/-- For any infinite set $D \subseteq \mathbb{N}$ and non-IP-set $A \subseteq \mathbb{N}$, there
exists an infinite set $E \subseteq \mathbb{N}$ with
$\mathrm{FS}(E) \subseteq \mathrm{FS}(D) \setminus A$. -/
theorem Infinite.exists_infinite_finiteSums_subset_sdiff {D A : Set ℕ} (hD : D.Infinite)
    (hA : ¬ IsIPSet A) : ∃ E : Set ℕ, E.Infinite ∧ finiteSums E ⊆ finiteSums D \ A := by
  have hcov : finiteSums D ⊆ A ∪ (finiteSums D \ A) := fun x hx ↦ by
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr ⟨hx, hxA⟩
  rcases Infinite.exists_infinite_finiteSums_subset_or hD hcov with ⟨E, hE, -, h1 | h2⟩
  · exact absurd ⟨E, hE, h1⟩ hA
  · exact ⟨E, hE, h2⟩

private noncomputable def vsSupp {D₀ : Set ℕ} (hVS : IsVerySparseFS D₀) (x : ℕ) : Finset ℕ := by
  classical exact if hx : x ∈ finiteSums D₀ then hVS.isSparseFS.support hx else ∅

private lemma vsSupp_eq_support {D₀ : Set ℕ} (hVS : IsVerySparseFS D₀) {x : ℕ}
    (hx : x ∈ finiteSums D₀) : vsSupp hVS x = hVS.isSparseFS.support hx := by
  simp [vsSupp, hx]

private lemma not_isIPSet_mem_vsSupp {D₀ : Set ℕ} (hVS : IsVerySparseFS D₀) (d : ℕ) :
    ¬ IsIPSet {x : ℕ | d ∈ vsSupp hVS x} := by
  rintro ⟨G, hG, hGsub⟩
  obtain ⟨y, hyG⟩ := hG.nonempty
  obtain ⟨z, hzG⟩ := (hG.sdiff (Set.finite_Iic y)).nonempty
  have hy_mem : y ∈ {x : ℕ | d ∈ vsSupp hVS x} := hGsub (mem_finiteSums_of_mem hyG)
  have hz_mem : z ∈ {x : ℕ | d ∈ vsSupp hVS x} := hGsub (mem_finiteSums_of_mem hzG.1)
  have hyz_mem : y + z ∈ {x : ℕ | d ∈ vsSupp hVS x} :=
    hGsub (add_mem_finiteSums_of_gt hyG (mem_finiteSums_of_mem hzG))
  have hyD : y ∈ finiteSums D₀ := by
    by_contra hnot
    simp [vsSupp, hnot] at hy_mem
  have hzD : z ∈ finiteSums D₀ := by
    by_contra hnot
    simp [vsSupp, hnot] at hz_mem
  have hyzD : y + z ∈ finiteSums D₀ := by
    by_contra hnot
    simp [vsSupp, hnot] at hyz_mem
  rw [Set.mem_ofPred_eq, vsSupp_eq_support hVS hyD] at hy_mem
  rw [Set.mem_ofPred_eq, vsSupp_eq_support hVS hzD] at hz_mem
  obtain ⟨-, hFyD, hFysum⟩ := hVS.isSparseFS.support_spec hyD
  obtain ⟨-, hFzD, hFzsum⟩ := hVS.isSparseFS.support_spec hzD
  refine hVS.2 _ _ hFyD hFzD ⟨d, Finset.mem_inter.mpr ⟨hy_mem, hz_mem⟩⟩ ?_
  simpa [hFysum, hFzsum] using hyzD

private lemma not_isIPSet_biUnion_finset {ι : Type*} {s : Finset ι} {A : ι → Set ℕ}
    (h : ∀ i ∈ s, ¬ IsIPSet (A i)) : ¬ IsIPSet (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using not_isIPSet_of_finite Set.finite_empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    intro hU
    rcases IsIPSet.of_union hU with h1 | h2
    · exact h a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) h2

private lemma sum_mem_and_vsSupp_eq_biUnion {ι : Type*} {D₀ : Set ℕ} (hVS : IsVerySparseFS D₀)
    {I : Finset ι} (hIne : I.Nonempty) {f : ι → ℕ} (hf : ∀ i ∈ I, f i ∈ finiteSums D₀)
    (hdisj : (I : Set ι).PairwiseDisjoint (fun i ↦ vsSupp hVS (f i))) :
    ∑ i ∈ I, f i ∈ finiteSums D₀ ∧
      vsSupp hVS (∑ i ∈ I, f i) = I.biUnion (fun i ↦ vsSupp hVS (f i)) := by
  classical
  let U := I.biUnion (fun i ↦ vsSupp hVS (f i))
  have hUne : U.Nonempty := by
    rcases hIne with ⟨i₀, hi₀⟩
    rw [Finset.biUnion_nonempty]
    refine ⟨i₀, hi₀, ?_⟩
    rw [vsSupp_eq_support hVS (hf i₀ hi₀)]
    exact (hVS.isSparseFS.support_spec (hf i₀ hi₀)).1
  have hUD : (↑U : Set ℕ) ⊆ D₀ := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨i, hi, hu_i⟩
    rw [vsSupp_eq_support hVS (hf i hi)] at hu_i
    exact (hVS.isSparseFS.support_spec (hf i hi)).2.1 hu_i
  have hUsum : ∑ u ∈ U, u = ∑ i ∈ I, f i := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [vsSupp_eq_support hVS (hf i hi)]
    exact (hVS.isSparseFS.support_spec (hf i hi)).2.2
  have hmem : ∑ i ∈ I, f i ∈ finiteSums D₀ := ⟨U, hUne, hUD, hUsum⟩
  exact ⟨hmem, (vsSupp_eq_support hVS hmem).trans (hVS.isSparseFS.support_eq hmem hUne hUD hUsum)⟩

private lemma disjoint_vsSupp_of_mem_finiteSums_subset {D₀ E : Set ℕ} (hVS : IsVerySparseFS D₀)
    (hsub : finiteSums E ⊆ finiteSums D₀) {x y : ℕ} (hx : x ∈ E) (hy : y ∈ E) (hne : x ≠ y) :
    Disjoint (vsSupp hVS x) (vsSupp hVS y) := by
  classical
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  intro hinter
  have hxD : x ∈ finiteSums D₀ := hsub (mem_finiteSums_of_mem hx)
  have hyD : y ∈ finiteSums D₀ := hsub (mem_finiteSums_of_mem hy)
  have hxyE : x + y ∈ finiteSums E := by
    refine ⟨{x, y}, Finset.insert_nonempty _ _, ?_, Finset.sum_pair hne⟩
    rw [Finset.coe_pair]
    exact Set.pair_subset hx hy
  rw [vsSupp_eq_support hVS hxD, vsSupp_eq_support hVS hyD] at hinter
  obtain ⟨-, hFxD, hFxsum⟩ := hVS.isSparseFS.support_spec hxD
  obtain ⟨-, hFyD, hFysum⟩ := hVS.isSparseFS.support_spec hyD
  refine hVS.2 _ _ hFxD hFyD hinter ?_
  simpa [hFxsum, hFysum] using hsub hxyE

/-- Diagonalization of decreasing finite-sum sets below a very sparse generator: if each $D_i$ is
infinite, $D_0$ is very sparse, and $\mathrm{FS}(D_{i + 1}) \subseteq \mathrm{FS}(D_i)$ for all
$i$, there exists an infinite set $E \subseteq \mathbb{N}$ with
$\mathrm{FS}(E) \subseteq \mathrm{FS}(D_0)$ such that for every $n$ there is $k$ satisfying
$\mathrm{FS}(E \setminus \{0, \dots, k - 1\}) \subseteq \mathrm{FS}(D_n)$. -/
theorem IsVerySparseFS.exists_infinite_finiteSums_sdiff_subset {D : ℕ → Set ℕ}
    (hInf : ∀ i, (D i).Infinite) (hVS : IsVerySparseFS (D 0))
    (hAnt : ∀ i, finiteSums (D (i + 1)) ⊆ finiteSums (D i)) :
    ∃ E : Set ℕ, E.Infinite ∧ finiteSums E ⊆ finiteSums (D 0) ∧
      ∀ n : ℕ, ∃ k : ℕ, finiteSums (E \ Set.Iio k) ⊆ finiteSums (D n) := by
  classical
  have hAnt_le : Antitone (fun i ↦ finiteSums (D i)) := antitone_nat_of_succ_le hAnt
  let avoid : Finset ℕ → Set ℕ := fun P ↦
    Set.Iic (P.sup id) ∪ ⋃ d ∈ P.biUnion (vsSupp hVS), {x : ℕ | d ∈ vsSupp hVS x}
  have havoid_not_ip : ∀ P : Finset ℕ, ¬ IsIPSet (avoid P) := by
    intro P hU
    rcases IsIPSet.of_union hU with h1 | h2
    · exact not_isIPSet_of_finite (Set.finite_Iic _) h1
    · exact not_isIPSet_biUnion_finset (fun d _ ↦ not_isIPSet_mem_vsSupp hVS d) h2
  have hex_next : ∀ (n : ℕ) (P : Finset ℕ), (finiteSums (D n) \ avoid P).Nonempty := by
    intro n P
    obtain ⟨G, hG, hGsub⟩ :=
      Infinite.exists_infinite_finiteSums_subset_sdiff (hInf n) (havoid_not_ip P)
    obtain ⟨g, hg⟩ := hG.nonempty
    exact ⟨g, hGsub (mem_finiteSums_of_mem hg)⟩
  let nextE : ℕ → Finset ℕ → ℕ := fun n P ↦ (hex_next n P).choose
  have hnext_mem : ∀ n P, nextE n P ∈ finiteSums (D n) \ avoid P :=
    fun n P ↦ (hex_next n P).choose_spec
  let P : ℕ → Finset ℕ := Nat.rec ∅ (fun n s ↦ insert (nextE n s) s)
  let e : ℕ → ℕ := fun n ↦ nextE n (P n)
  have hP_eq : ∀ n, P n = (Finset.range n).image e := by
    intro n
    induction n with
    | zero => simp [P]
    | succ n ih => simp [P, e, Finset.range_add_one, ih]
  have he_mem : ∀ n, e n ∈ finiteSums (D n) := fun n ↦ (hnext_mem n (P n)).1
  have he_mem0 : ∀ n, e n ∈ finiteSums (D 0) := fun n ↦ hAnt_le (Nat.zero_le n) (he_mem n)
  have he_mono : StrictMono e := by
    intro i n hin
    have hiP : e i ∈ P n := by
      rw [hP_eq n]
      exact Finset.mem_image_of_mem e (Finset.mem_range.mpr hin)
    have hnot : e n ∉ Set.Iic ((P n).sup id) :=
      fun hle ↦ (hnext_mem n (P n)).2 (Or.inl hle)
    simp only [Set.mem_Iic, not_le] at hnot
    exact lt_of_le_of_lt (Finset.le_sup (f := id) hiP) hnot
  have he_disj : (Set.univ : Set ℕ).PairwiseDisjoint (fun i ↦ vsSupp hVS (e i)) := by
    have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (vsSupp hVS (e i)) (vsSupp hVS (e j)) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro d hdi hdj
      have hiP : e i ∈ P j := by
        rw [hP_eq j]
        exact Finset.mem_image_of_mem e (Finset.mem_range.mpr hij)
      have hdU : d ∈ (P j).biUnion (vsSupp hVS) := Finset.mem_biUnion.mpr ⟨e i, hiP, hdi⟩
      exact (hnext_mem j (P j)).2 (Or.inr (Set.mem_biUnion hdU hdj))
    intro i _ j _ hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt_disj h
    · exact absurd rfl hij
    · exact (hlt_disj h).symm
  let E : Set ℕ := Set.range e
  have hpre : ∀ {F : Finset ℕ}, (↑F : Set ℕ) ⊆ E →
      (F.preimage e he_mono.injective.injOn).image e = F := by
    intro F hF
    ext x
    simp only [Finset.mem_image, Finset.mem_preimage]
    refine ⟨by rintro ⟨i, hx, rfl⟩; exact hx, fun hx ↦ ?_⟩
    rcases hF hx with ⟨i, rfl⟩
    exact ⟨i, hx, rfl⟩
  refine ⟨E, Set.infinite_range_of_injective he_mono.injective, ?_, fun n ↦ ⟨e n, ?_⟩⟩
  · rintro x ⟨F, hFne, hFE, rfl⟩
    let I := F.preimage e he_mono.injective.injOn
    have hI : I.image e = F := hpre hFE
    have hIne : I.Nonempty := by
      rcases hFne with ⟨y, hy⟩
      rcases hFE hy with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_preimage.mpr hy⟩
    rw [← hI]
    change ∑ i ∈ I.image e, id i ∈ finiteSums (D 0)
    rw [Finset.sum_image (f := id) (fun _ _ _ _ h ↦ he_mono.injective h)]
    exact (sum_mem_and_vsSupp_eq_biUnion hVS hIne (fun i _ ↦ he_mem0 i)
      (he_disj.subset (Set.subset_univ _))).1
  · rintro x ⟨F, hFne, hFE, rfl⟩
    have hFE' : (↑F : Set ℕ) ⊆ E := hFE.trans Set.sdiff_subset
    let I := F.preimage e he_mono.injective.injOn
    have hI : I.image e = F := hpre hFE'
    have hIne : I.Nonempty := by
      rcases hFne with ⟨y, hy⟩
      rcases hFE' hy with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_preimage.mpr hy⟩
    have hI_ge : ∀ i ∈ I, e i ∈ finiteSums (D n) := by
      intro i hi
      have hei : e i ∈ E \ Set.Iio (e n) := hFE (Finset.mem_preimage.mp hi)
      have hle : e n ≤ e i := not_lt.mp hei.2
      exact hAnt_le (he_mono.le_iff_le.mp hle) (he_mem i)
    let T : ℕ → Finset ℕ := fun i ↦
      if hi : e i ∈ finiteSums (D n) then hi.choose else ∅
    have hT_spec : ∀ i ∈ I, (T i).Nonempty ∧ (↑(T i) : Set ℕ) ⊆ D n ∧ ∑ d ∈ T i, d = e i := by
      intro i hi
      have hei := hI_ge i hi
      dsimp only [T]
      rw [dite_eq_left hei]
      exact hei.choose_spec
    have hDn0 : finiteSums (D n) ⊆ finiteSums (D 0) := hAnt_le (Nat.zero_le n)
    have hT_vsSupp : ∀ i ∈ I, vsSupp hVS (e i) = (T i).biUnion (vsSupp hVS) := by
      intro i hi
      obtain ⟨hTne, hTDn, hTsum⟩ := hT_spec i hi
      have hdisj_Ti : (T i : Set ℕ).PairwiseDisjoint (vsSupp hVS) :=
        fun a ha b hb hab ↦ disjoint_vsSupp_of_mem_finiteSums_subset hVS hDn0
          (hTDn ha) (hTDn hb) hab
      have h := (sum_mem_and_vsSupp_eq_biUnion hVS hTne
        (fun d hd ↦ hDn0 (mem_finiteSums_of_mem (hTDn hd))) hdisj_Ti).2
      rwa [hTsum] at h
    have hT_disj : (I : Set ℕ).PairwiseDisjoint T := by
      intro i hi j hj hij
      change Disjoint (T i) (T j)
      rw [Finset.disjoint_left]
      intro d hdi hdj
      have hd0 : d ∈ finiteSums (D 0) :=
        hDn0 (mem_finiteSums_of_mem ((hT_spec i hi).2.1 hdi))
      obtain ⟨u, hu⟩ := (hVS.isSparseFS.support_spec hd0).1
      rw [← vsSupp_eq_support hVS hd0] at hu
      have hui : u ∈ vsSupp hVS (e i) := by
        rw [hT_vsSupp i hi]
        exact Finset.mem_biUnion.mpr ⟨d, hdi, hu⟩
      have huj : u ∈ vsSupp hVS (e j) := by
        rw [hT_vsSupp j hj]
        exact Finset.mem_biUnion.mpr ⟨d, hdj, hu⟩
      exact Finset.disjoint_left.mp (he_disj (Set.mem_univ i) (Set.mem_univ j) hij) hui huj
    refine ⟨I.biUnion T, ?_, ?_, ?_⟩
    · rcases hIne with ⟨i₀, hi₀⟩
      exact Finset.biUnion_nonempty.mpr ⟨i₀, hi₀, (hT_spec i₀ hi₀).1⟩
    · intro d hd
      rcases Finset.mem_biUnion.mp hd with ⟨i, hi, hdi⟩
      exact (hT_spec i hi).2.1 hdi
    · rw [Finset.sum_biUnion hT_disj, ← hI]
      change ∑ x ∈ I, ∑ i ∈ T x, i = ∑ i ∈ I.image e, id i
      rw [Finset.sum_image (f := id) (fun _ _ _ _ h ↦ he_mono.injective h)]
      exact Finset.sum_congr rfl fun i hi ↦ (hT_spec i hi).2.2

/-- Countable avoidance of non-IP-sets: given an infinite set $D \subseteq \mathbb{N}$ and a
sequence $(A_n)_{n \in \mathbb{N}}$ of non-IP-sets, there exists an infinite set
$D' \subseteq \mathbb{N}$ with $\mathrm{FS}(D') \subseteq \mathrm{FS}(D)$ such that for every $n$
there is $k$ with $\mathrm{FS}(D' \setminus \{0, \dots, k - 1\}) \cap A_n = \emptyset$. -/
theorem Infinite.exists_infinite_finiteSums_disjoint {D : Set ℕ} (hD : D.Infinite)
    {A : ℕ → Set ℕ} (hA : ∀ n, ¬ IsIPSet (A n)) :
    ∃ D' : Set ℕ, D'.Infinite ∧ finiteSums D' ⊆ finiteSums D ∧
      ∀ n : ℕ, ∃ k : ℕ, Disjoint (finiteSums (D' \ Set.Iio k)) (A n) := by
  obtain ⟨D₀, hD₀sub, hVS⟩ := Infinite.exists_subset_isVerySparseFS hD
  let step : ∀ (n : ℕ) (S : {S : Set ℕ // S.Infinite}), {T : Set ℕ // T.Infinite} :=
    fun n S ↦
      let h := Infinite.exists_infinite_finiteSums_subset_sdiff S.2 (hA n)
      ⟨h.choose, h.choose_spec.1⟩
  let seq : ℕ → {S : Set ℕ // S.Infinite} := Nat.rec ⟨D₀, hVS.infinite⟩ step
  have hseq_sub : ∀ n, finiteSums (seq (n + 1)).1 ⊆ finiteSums (seq n).1 \ A n := by
    intro n
    exact (Infinite.exists_infinite_finiteSums_subset_sdiff (seq n).2 (hA n)).choose_spec.2
  have hAnt : ∀ i, finiteSums (seq (i + 1)).1 ⊆ finiteSums (seq i).1 :=
    fun i ↦ (hseq_sub i).trans Set.sdiff_subset
  obtain ⟨D', hD'inf, hD'sub, htail⟩ :=
    IsVerySparseFS.exists_infinite_finiteSums_sdiff_subset (fun i ↦ (seq i).2) hVS hAnt
  refine ⟨D', hD'inf, hD'sub.trans (finiteSums_mono hD₀sub), fun n ↦ ?_⟩
  obtain ⟨k, hk⟩ := htail (n + 1)
  refine ⟨k, Set.disjoint_left.mpr fun x hx hxA ↦ ?_⟩
  exact (hseq_sub n (hk hx)).2 hxA

/-- Tail containment inside a very sparse finite-sum set: if $D$ is very sparse, $E$ is infinite,
and $\mathrm{FS}(E) \subseteq \mathrm{FS}(D)$, then for every $d \in \mathbb{N}$ there exists
$e \in \mathbb{N}$ with
$\mathrm{FS}(E \setminus \{0, \dots, e - 1\}) \subseteq
\mathrm{FS}(D \setminus \{0, \dots, d - 1\})$. -/
theorem IsVerySparseFS.exists_finiteSums_sdiff_subset {D E : Set ℕ} (hD : IsVerySparseFS D)
    (hE : E.Infinite) (hsub : finiteSums E ⊆ finiteSums D) (d : ℕ) :
    ∃ e : ℕ, finiteSums (E \ Set.Iio e) ⊆ finiteSums (D \ Set.Iio d) := by
  classical
  let a : ℕ → ℕ := Nat.nth (· ∈ E)
  have ha_inj : Function.Injective a := Nat.nth_injective hE
  have ha_mem : ∀ n, a n ∈ E := Nat.nth_mem_of_infinite hE
  let badIdx : Set ℕ := {n : ℕ | ¬ (↑(vsSupp hD (a n)) : Set ℕ) ⊆ D \ Set.Iio d}
  have hbad_wit : ∀ n : badIdx, ∃ w : Fin d, (w : ℕ) ∈ vsSupp hD (a n.1) := by
    rintro ⟨n, hn⟩
    have hanD : a n ∈ finiteSums D := hsub (mem_finiteSums_of_mem (ha_mem n))
    have hsuppD : (↑(vsSupp hD (a n)) : Set ℕ) ⊆ D := by
      rw [vsSupp_eq_support hD hanD]
      exact (hD.isSparseFS.support_spec hanD).2.1
    obtain ⟨w, hw_mem, hw_not⟩ := Set.not_subset.mp hn
    have hw_lt : w < d := by
      by_contra hge
      exact hw_not ⟨hsuppD hw_mem, hge⟩
    exact ⟨⟨w, hw_lt⟩, hw_mem⟩
  let wMap : badIdx → Fin d := fun n ↦ (hbad_wit n).choose
  have hw_inj : Function.Injective wMap := by
    rintro ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ heq
    by_contra hne
    have hne_val : n₁ ≠ n₂ := fun h ↦ hne (Subtype.ext h)
    have hdisj := disjoint_vsSupp_of_mem_finiteSums_subset hD hsub
      (ha_mem n₁) (ha_mem n₂) (fun h ↦ hne_val (ha_inj h))
    have hw1 : (wMap ⟨n₁, hn₁⟩ : ℕ) ∈ vsSupp hD (a n₁) := (hbad_wit ⟨n₁, hn₁⟩).choose_spec
    have hw2 : (wMap ⟨n₁, hn₁⟩ : ℕ) ∈ vsSupp hD (a n₂) :=
      heq ▸ (hbad_wit ⟨n₂, hn₂⟩).choose_spec
    exact Finset.disjoint_left.mp hdisj hw1 hw2
  have hbad_fin : badIdx.Finite := Set.finite_coe_iff.mpr (Finite.of_injective wMap hw_inj)
  let N : ℕ := hbad_fin.toFinset.sup (· + 1)
  refine ⟨a N, ?_⟩
  rintro x ⟨G, hGne, hGE, rfl⟩
  have hy_sub : ∀ y ∈ G, (↑(vsSupp hD y) : Set ℕ) ⊆ D \ Set.Iio d := by
    intro y hyG
    have hyE : y ∈ E := (hGE hyG).1
    have hy_ge : a N ≤ y := not_lt.mp (hGE hyG).2
    have hy_range : y ∈ Set.range a := by
      have hrg : Set.range a = E := Nat.range_nth_of_infinite hE
      rwa [hrg]
    rcases hy_range with ⟨n, rfl⟩
    have hNn : N ≤ n := (Nat.nth_le_nth hE).mp hy_ge
    by_contra hnot
    have hn_bad : n ∈ hbad_fin.toFinset := hbad_fin.mem_toFinset.mpr hnot
    have hlt : n < N := Finset.le_sup (f := (· + 1)) hn_bad
    omega
  have hG_disj : (G : Set ℕ).PairwiseDisjoint (vsSupp hD) :=
    fun y₁ hy₁ y₂ hy₂ hne ↦ disjoint_vsSupp_of_mem_finiteSums_subset hD hsub
      (hGE hy₁).1 (hGE hy₂).1 hne
  refine ⟨G.biUnion (vsSupp hD), ?_, ?_, ?_⟩
  · rcases hGne with ⟨y₀, hy₀⟩
    have hy₀D : y₀ ∈ finiteSums D := hsub (mem_finiteSums_of_mem (hGE hy₀).1)
    refine Finset.biUnion_nonempty.mpr ⟨y₀, hy₀, ?_⟩
    rw [vsSupp_eq_support hD hy₀D]
    exact (hD.isSparseFS.support_spec hy₀D).1
  · intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨y, hyG, huy⟩
    exact hy_sub y hyG huy
  · rw [Finset.sum_biUnion hG_disj]
    refine Finset.sum_congr rfl fun y hyG ↦ ?_
    have hyD : y ∈ finiteSums D := hsub (mem_finiteSums_of_mem (hGE hyG).1)
    rw [vsSupp_eq_support hD hyD]
    exact (hD.isSparseFS.support_spec hyD).2.2

/-! ### 3. Binary-support coding and homogeneity of IP-sets -/

/-- Binary support of $m \in \mathbb{N}$: the finite set of exponents $j$ appearing in the base-$2$
expansion $m = \sum_{j \in F} 2^j$. -/
private def binarySupport (m : ℕ) : Finset ℕ :=
  if m = 0 then ∅
  else
    let rest := (binarySupport (m / 2)).map ⟨Nat.succ, Nat.succ_injective⟩
    if m % 2 = 1 then insert 0 rest else rest
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)

private lemma binarySupport_zero : binarySupport 0 = ∅ := by
  rw [binarySupport]
  simp

private lemma sum_two_pow_binarySupport (m : ℕ) : ∑ j ∈ binarySupport m, 2 ^ j = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [binarySupport]
    split_ifs with hm0 hm1
    · subst hm0
      simp
    · have hlt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide)
      have h0_notMem : 0 ∉ (binarySupport (m / 2)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        simp
      rw [Finset.sum_insert h0_notMem, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, pow_zero, pow_succ]
      have hsub : ∑ x ∈ binarySupport (m / 2), 2 ^ x = m / 2 := ih (m / 2) hlt
      change 1 + ∑ x ∈ binarySupport (m / 2), 2 ^ x * 2 = m
      rw [← Finset.sum_mul, hsub]
      omega
    · have hlt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide)
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, pow_succ]
      have hsub : ∑ x ∈ binarySupport (m / 2), 2 ^ x = m / 2 := ih (m / 2) hlt
      change ∑ x ∈ binarySupport (m / 2), 2 ^ x * 2 = m
      rw [← Finset.sum_mul, hsub]
      omega

private lemma binarySupport_nonempty {m : ℕ} (hm : 0 < m) : (binarySupport m).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h := sum_two_pow_binarySupport m
  rw [hemp, Finset.sum_empty] at h
  omega

private lemma sum_two_pow_range_lt (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma eq_of_sum_two_pow_eq {F₁ F₂ : Finset ℕ}
    (h : ∑ j ∈ F₁, 2 ^ j = ∑ j ∈ F₂, 2 ^ j) : F₁ = F₂ :=
  eq_of_sum_eq_of_superincreasing sum_two_pow_range_lt h

private lemma lt_of_mem_binarySupport_of_lt_two_pow {a M : ℕ} (ha : a < 2 ^ M)
    {j : ℕ} (hj : j ∈ binarySupport a) : j < M := by
  have hj_le : 2 ^ j ≤ ∑ i ∈ binarySupport a, 2 ^ i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
  rw [sum_two_pow_binarySupport] at hj_le
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hj_le ha)

private lemma le_of_mem_binarySupport_of_two_pow_dvd {b M : ℕ} (hb : 2 ^ M ∣ b)
    {j : ℕ} (hj : j ∈ binarySupport b) : M ≤ j := by
  rcases hb with ⟨q, rfl⟩
  let shifted : Finset ℕ := (binarySupport q).map ⟨(· + M), add_left_injective M⟩
  have hsum : ∑ i ∈ shifted, 2 ^ i = ∑ i ∈ binarySupport (2 ^ M * q), 2 ^ i := by
    rw [sum_two_pow_binarySupport, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, pow_add, ← Finset.sum_mul]
    rw [sum_two_pow_binarySupport]
    ring
  rw [← eq_of_sum_two_pow_eq hsum] at hj
  rcases Finset.mem_map.mp hj with ⟨k, -, rfl⟩
  exact Nat.le_add_left M k

private lemma binarySupport_sum_eq_biUnion {ι : Type*} {S : Finset ι} {b : ι → ℕ}
    (hdisj : (S : Set ι).PairwiseDisjoint (fun k ↦ binarySupport (b k))) :
    binarySupport (∑ k ∈ S, b k) = S.biUnion (fun k ↦ binarySupport (b k)) := by
  classical
  apply eq_of_sum_two_pow_eq
  rw [sum_two_pow_binarySupport, Finset.sum_biUnion hdisj]
  exact (Finset.sum_congr rfl fun k _ ↦ sum_two_pow_binarySupport (b k)).symm

private lemma exists_finset_subset_two_pow_dvd_sum {E : Set ℕ} (hE : E.Infinite) (h0 : 0 ∉ E)
    (M : ℕ) :
    ∃ G : Finset ℕ, G.Nonempty ∧ (↑G : Set ℕ) ⊆ E ∧ 0 < ∑ x ∈ G, x ∧ 2 ^ M ∣ ∑ x ∈ G, x := by
  let N := 2 ^ M
  have hN_pos : 0 < N := Nat.two_pow_pos M
  have hex_rem : ∃ r ∈ Finset.range N, {x ∈ E | x % N = r}.Infinite := by
    by_contra! hfin
    have hE_sub : E ⊆ ⋃ r ∈ Finset.range N, {x ∈ E | x % N = r} := fun x hx ↦
      Set.mem_biUnion (Finset.mem_range.mpr (Nat.mod_lt x hN_pos)) ⟨hx, rfl⟩
    exact hE ((Set.Finite.biUnion (Finset.finite_toSet _) hfin).subset hE_sub)
  rcases hex_rem with ⟨r, -, hr_inf⟩
  obtain ⟨G, hGsub, hGcard⟩ := hr_inf.exists_subset_card_eq N
  have hGne : G.Nonempty := Finset.card_pos.mp (hGcard ▸ hN_pos)
  have hGE : (↑G : Set ℕ) ⊆ E := fun x hx ↦ (hGsub hx).1
  refine ⟨G, hGne, hGE, ?_, ?_⟩
  · rcases hGne with ⟨x₀, hx₀⟩
    have hx₀_pos : 0 < x₀ := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hGE hx₀)
    have hle : x₀ ≤ ∑ x ∈ G, x := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx₀
    omega
  · rw [Nat.dvd_iff_mod_eq_zero, Finset.sum_nat_mod]
    have hcongr : ∑ x ∈ G, x % N = ∑ _x ∈ G, r :=
      Finset.sum_congr rfl fun x hx ↦ (hGsub hx).2
    rw [hcongr, Finset.sum_const, Nat.nsmul_eq_mul, hGcard, Nat.mul_mod_right]

/-- From any infinite subset $E \subseteq \mathbb{N} \setminus \{0\}$, extract a sequence
$(b_k)_{k \in \mathbb{N}}$ of positive sums in $\mathrm{FS}(E)$ whose binary supports grow strictly
block-by-block and whose finite sums remain inside $\mathrm{FS}(E)$. -/
private lemma exists_binaryBlock_seq {E : Set ℕ} (hE : E.Infinite) (h0 : 0 ∉ E) :
    ∃ b : ℕ → ℕ, (∀ k, 0 < b k) ∧
      (∀ k₁ k₂, k₁ < k₂ → ∀ x ∈ binarySupport (b k₁), ∀ y ∈ binarySupport (b k₂), x < y) ∧
      finiteSums (Set.range b) ⊆ finiteSums E := by
  classical
  have hstep : ∀ (U : Finset ℕ) (M : ℕ), ∃ G : Finset ℕ,
      G.Nonempty ∧ (↑G : Set ℕ) ⊆ E \ (↑U : Set ℕ) ∧ 0 < ∑ x ∈ G, x ∧ 2 ^ M ∣ ∑ x ∈ G, x := by
    intro U M
    have hEU_inf : (E \ (↑U : Set ℕ)).Infinite := hE.sdiff U.finite_toSet
    have hEU_0 : 0 ∉ E \ (↑U : Set ℕ) := fun h ↦ h0 h.1
    exact exists_finset_subset_two_pow_dvd_sum hEU_inf hEU_0 M
  let pickG : Finset ℕ → ℕ → Finset ℕ := fun U M ↦ (hstep U M).choose
  let state : ℕ → Finset ℕ × ℕ :=
    Nat.rec (∅, 0) fun _ p ↦
      let G := pickG p.1 p.2
      (p.1 ∪ G, p.2 + ∑ x ∈ G, x)
  let G : ℕ → Finset ℕ := fun k ↦ pickG (state k).1 (state k).2
  let b : ℕ → ℕ := fun k ↦ ∑ x ∈ G k, x
  have hG_spec : ∀ k, (G k).Nonempty ∧ (↑(G k) : Set ℕ) ⊆ E \ (↑(state k).1 : Set ℕ) ∧
      0 < b k ∧ 2 ^ (state k).2 ∣ b k := fun k ↦ (hstep (state k).1 (state k).2).choose_spec
  have hstate_succ : ∀ k, state (k + 1) = ((state k).1 ∪ G k, (state k).2 + b k) :=
    fun _ ↦ rfl
  have hstate_eq : ∀ k, (state k).1 = (Finset.range k).biUnion G ∧
      (state k).2 = ∑ i ∈ Finset.range k, b i := by
    intro k
    induction k with
    | zero => simp [state]
    | succ k ih =>
      rw [hstate_succ k, Finset.range_add_one, Finset.biUnion_insert,
        Finset.sum_insert Finset.notMem_range_self]
      refine ⟨?_, ?_⟩
      · rw [ih.1, Finset.union_comm]
      · simp [ih.2, add_comm]
  have hG_disj : (Set.univ : Set ℕ).PairwiseDisjoint G := by
    have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (G i) (G j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hx_st : x ∈ (state j).1 := by
        rw [(hstate_eq j).1]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hij, hxi⟩
      exact ((hG_spec j).2.1 hxj).2 hx_st
    intro i _ j _ hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt_disj h
    · exact absurd rfl hij
    · exact (hlt_disj h).symm
  refine ⟨b, fun k ↦ (hG_spec k).2.2.1, fun k₁ k₂ hk x hx y hy ↦ ?_, ?_⟩
  · have hbk₁_lt : b k₁ < 2 ^ (state k₂).2 := by
      have hle : b k₁ ≤ (state k₂).2 := by
        rw [(hstate_eq k₂).2]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)
      exact lt_of_le_of_lt hle (Nat.lt_two_pow_self)
    exact lt_of_lt_of_le (lt_of_mem_binarySupport_of_lt_two_pow hbk₁_lt hx)
      (le_of_mem_binarySupport_of_two_pow_dvd (hG_spec k₂).2.2.2 hy)
  · rintro z ⟨F, hFne, hFb, rfl⟩
    let idx : ℕ → ℕ := fun v ↦ if hv : v ∈ Set.range b then hv.choose else 0
    have hidx_eq : ∀ v ∈ F, b (idx v) = v := by
      intro v hv
      have hvr : v ∈ Set.range b := hFb hv
      dsimp only [idx]
      rw [dite_eq_left hvr]
      exact hvr.choose_spec
    have hinj : Set.InjOn idx ↑F := by
      intro v₁ hv₁ v₂ hv₂ heq
      rw [← hidx_eq v₁ hv₁, ← hidx_eq v₂ hv₂, heq]
    let I := F.image idx
    have hIne : I.Nonempty := hFne.image idx
    refine ⟨I.biUnion G, ?_, ?_, ?_⟩
    · rcases hIne with ⟨k₀, hk₀⟩
      exact Finset.biUnion_nonempty.mpr ⟨k₀, hk₀, (hG_spec k₀).1⟩
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨k, -, hxk⟩
      exact ((hG_spec k).2.1 hxk).1
    · rw [Finset.sum_biUnion (hG_disj.subset (Set.subset_univ _))]
      have hsum_I : ∑ k ∈ I, b k = ∑ v ∈ F, b (idx v) :=
        Finset.sum_image (f := b) hinj
      rw [show (∑ k ∈ I, ∑ i ∈ G k, i) = ∑ k ∈ I, b k from rfl, hsum_I]
      exact Finset.sum_congr rfl fun v hv ↦ hidx_eq v hv

/-- Homogeneity of IP-sets: for every IP-set $H \subseteq \mathbb{N}$ there exists a map
$\psi : \mathbb{N} \to \mathbb{N}$ with $\mathrm{range}(\psi) \subseteq H$ such that for every
$B \subseteq \mathbb{N}$, if $\psi^{-1}(B)$ is an IP-set then there exists a very sparse set
$D \subseteq \mathbb{N}$ with $\mathrm{FS}(D) \subseteq H \cap B$. -/
theorem IsIPSet.exists_homogeneity_map {H : Set ℕ} (hH : IsIPSet H) :
    ∃ ψ : ℕ → ℕ, Set.range ψ ⊆ H ∧
      ∀ B : Set ℕ, IsIPSet (ψ ⁻¹' B) → ∃ D : Set ℕ, IsVerySparseFS D ∧ finiteSums D ⊆ H ∩ B := by
  classical
  rcases hH with ⟨D₁, hD₁, hD₁H⟩
  obtain ⟨D₀, hD₀sub, hVS₀⟩ := Infinite.exists_subset_isVerySparseFS hD₁
  have hD₀H : finiteSums D₀ ⊆ H := (finiteSums_mono hD₀sub).trans hD₁H
  let d : ℕ → ℕ := Nat.nth (· ∈ D₀)
  have hd_inj : Function.Injective d := Nat.nth_injective hVS₀.infinite
  have hd_mem : ∀ j, d j ∈ D₀ := Nat.nth_mem_of_infinite hVS₀.infinite
  let ψ : ℕ → ℕ := fun m ↦ if m = 0 then d 0 else ∑ j ∈ binarySupport m, d j
  have hψ_range : Set.range ψ ⊆ H := by
    rintro _ ⟨m, rfl⟩
    by_cases hm : m = 0
    · simpa [ψ, hm] using hD₀H (mem_finiteSums_of_mem (hd_mem 0))
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hmem : ∑ j ∈ binarySupport m, d j ∈ finiteSums D₀ := by
        refine ⟨(binarySupport m).image d, (binarySupport_nonempty hm_pos).image d, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
          exact hd_mem j
        · exact Finset.sum_image (f := id) hd_inj.injOn
      simpa [ψ, hm] using hD₀H hmem
  refine ⟨ψ, hψ_range, fun B hB ↦ ?_⟩
  rcases hB with ⟨E₀, hE₀, hE₀B⟩
  let E : Set ℕ := E₀ \ {0}
  have hE : E.Infinite := hE₀.sdiff (Set.finite_singleton 0)
  obtain ⟨b, hb_pos, hb_ord, hb_sub⟩ := exists_binaryBlock_seq hE (by simp [E])
  let g : ℕ → ℕ := fun k ↦ ψ (b k)
  have hg_eq : ∀ k, g k = ∑ j ∈ binarySupport (b k), d j := fun k ↦ by
    simp [g, ψ, (hb_pos k).ne']
  have hg_inj : Function.Injective g := by
    have hlt_ne : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → g k₁ ≠ g k₂ := by
      intro k₁ k₂ hk heq
      let F₁ := (binarySupport (b k₁)).image d
      let F₂ := (binarySupport (b k₂)).image d
      have hF₁ne : F₁.Nonempty := (binarySupport_nonempty (hb_pos k₁)).image d
      have hF₂ne : F₂.Nonempty := (binarySupport_nonempty (hb_pos k₂)).image d
      have hF₁D₀ : (↑F₁ : Set ℕ) ⊆ D₀ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
        exact hd_mem j
      have hF₂D₀ : (↑F₂ : Set ℕ) ⊆ D₀ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
        exact hd_mem j
      have hF₁sum : ∑ x ∈ F₁, x = g k₁ := by
        change ∑ x ∈ (binarySupport (b k₁)).image d, id x = g k₁
        rw [Finset.sum_image (f := id) (fun _ _ _ _ h ↦ hd_inj h)]
        exact (hg_eq k₁).symm
      have hF₂sum : ∑ x ∈ F₂, x = g k₁ := by
        change ∑ x ∈ (binarySupport (b k₂)).image d, id x = g k₁
        rw [Finset.sum_image (f := id) (fun _ _ _ _ h ↦ hd_inj h)]
        exact (hg_eq k₂).symm.trans heq.symm
      have hgk₁_mem : g k₁ ∈ finiteSums D₀ := ⟨F₁, hF₁ne, hF₁D₀, hF₁sum⟩
      have hF_eq : F₁ = F₂ := by
        rw [← hVS₀.isSparseFS.support_eq hgk₁_mem hF₁ne hF₁D₀ hF₁sum,
          ← hVS₀.isSparseFS.support_eq hgk₁_mem hF₂ne hF₂D₀ hF₂sum]
      obtain ⟨u, hu₁⟩ := binarySupport_nonempty (hb_pos k₁)
      have hdu : d u ∈ F₂ := hF_eq ▸ Finset.mem_image_of_mem d hu₁
      rcases Finset.mem_image.mp hdu with ⟨v, hv₂, hduv⟩
      have huv : u = v := hd_inj hduv.symm
      exact lt_irrefl u (huv ▸ hb_ord k₁ k₂ hk u hu₁ v hv₂)
    intro k₁ k₂ heq
    rcases lt_trichotomy k₁ k₂ with h | rfl | h
    · exact absurd heq (hlt_ne h)
    · rfl
    · exact absurd heq.symm (hlt_ne h)
  have hb_inj : Function.Injective b := fun k₁ k₂ heq ↦ hg_inj (congrArg ψ heq)
  have hb_disj : (Set.univ : Set ℕ).PairwiseDisjoint (fun k ↦ binarySupport (b k)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (binarySupport (b k₁)) (binarySupport (b k₂))
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_trichotomy k₁ k₂ with h | rfl | h
    · exact lt_irrefl x (hb_ord k₁ k₂ h x hx₁ x hx₂)
    · exact hne rfl
    · exact lt_irrefl x (hb_ord k₂ k₁ h x hx₂ x hx₁)
  have hg_fs : finiteSums (Set.range g) ⊆ H ∩ B := by
    rintro z ⟨F, hFne, hFg, rfl⟩
    let S := F.preimage g hg_inj.injOn
    have hS_img : S.image g = F := by
      ext y
      simp only [Finset.mem_image]
      refine ⟨by rintro ⟨k, hy, rfl⟩; exact (Finset.mem_preimage.mp hy), fun hy ↦ ?_⟩
      rcases hFg hy with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_preimage.mpr hy, rfl⟩
    have hSne : S.Nonempty := by
      rcases hFne with ⟨y, hy⟩
      rcases hFg hy with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_preimage.mpr hy⟩
    let m := ∑ k ∈ S, b k
    have hm_pos : 0 < m := by
      rcases hSne with ⟨k₀, hk₀⟩
      have hle : b k₀ ≤ m := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk₀
      exact lt_of_lt_of_le (hb_pos k₀) hle
    have hm_fs : m ∈ finiteSums (Set.range b) := by
      refine ⟨S.image b, hSne.image b, ?_, Finset.sum_image (f := id) hb_inj.injOn⟩
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
    have hmB : ψ m ∈ B := hE₀B (finiteSums_mono Set.sdiff_subset (hb_sub hm_fs))
    have hψm_eq : ψ m = ∑ y ∈ F, y := by
      rw [← hS_img]
      change ψ m = ∑ y ∈ S.image g, id y
      rw [Finset.sum_image (f := id) (fun _ _ _ _ h ↦ hg_inj h)]
      simp only [ψ, hm_pos.ne', ↓reduceIte]
      rw [binarySupport_sum_eq_biUnion (hb_disj.subset (Set.subset_univ _)),
        Finset.sum_biUnion (hb_disj.subset (Set.subset_univ _))]
      exact Finset.sum_congr rfl fun k _ ↦ (hg_eq k).symm
    rw [← hψm_eq]
    exact ⟨hψ_range ⟨m, rfl⟩, hmB⟩
  obtain ⟨D, hDsub, hDvs⟩ :=
    Infinite.exists_subset_isVerySparseFS (Set.infinite_range_of_injective hg_inj)
  exact ⟨D, hDvs, (finiteSums_mono hDsub).trans hg_fs⟩

/-! ### 4. Finitary disjoint-unions Hindman theorem -/

private lemma exists_nat_disjoint_finsets_mono (k : ℕ) (c : Finset ℕ → Bool) :
    ∃ F : Fin k → Finset ℕ, (∀ m, (F m).Nonempty) ∧
      (∀ m₁ m₂, m₁ < m₂ → (∀ x ∈ F m₁, ∀ y ∈ F m₂, x < y) ∧ (F m₁).card < (F m₂).card) ∧
      ∃ b : Bool, ∀ S : Finset (Fin k), S.Nonempty → c (S.biUnion F) = b := by
  classical
  let D_pow : Set ℕ := Set.range (fun n : ℕ ↦ 2 ^ n)
  have hpow_mono : StrictMono (fun n : ℕ ↦ 2 ^ n) :=
    fun _ _ h ↦ Nat.pow_lt_pow_right (by decide : 1 < 2) h
  have hD_pow : D_pow.Infinite := Set.infinite_range_of_injective hpow_mono.injective
  have h0_notMem : 0 ∉ finiteSums D_pow := by
    rintro ⟨G, ⟨a, ha⟩, hGD, hsum⟩
    rcases hGD ha with ⟨n, rfl⟩
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hle : 2 ^ n ≤ ∑ i ∈ G, i := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) ha
    omega
  let A_true : Set ℕ := {m : ℕ | c (binarySupport m) = true}
  let A_false : Set ℕ := {m : ℕ | c (binarySupport m) = false}
  have hcov : finiteSums D_pow ⊆ A_true ∪ A_false := by
    intro m _
    cases hc : c (binarySupport m)
    · exact Or.inr hc
    · exact Or.inl hc
  obtain ⟨E, hE, hEsub, hmono_or⟩ := Infinite.exists_infinite_finiteSums_subset_or hD_pow hcov
  have h0E : 0 ∉ E := fun h0 ↦ h0_notMem (hEsub (mem_finiteSums_of_mem h0))
  obtain ⟨b_seq, hb_pos, hb_ord, hb_sub⟩ := exists_binaryBlock_seq hE h0E
  have hb_disj : (Set.univ : Set ℕ).PairwiseDisjoint (fun i ↦ binarySupport (b_seq i)) := by
    intro i₁ _ i₂ _ hne
    change Disjoint (binarySupport (b_seq i₁)) (binarySupport (b_seq i₂))
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_trichotomy i₁ i₂ with h | rfl | h
    · exact lt_irrefl x (hb_ord i₁ i₂ h x hx₁ x hx₂)
    · exact hne rfl
    · exact lt_irrefl x (hb_ord i₂ i₁ h x hx₂ x hx₁)
  have hb_inj : Function.Injective b_seq := by
    intro i₁ i₂ heq
    by_contra hne
    obtain ⟨x, hx⟩ := binarySupport_nonempty (hb_pos i₁)
    have hx₂ : x ∈ binarySupport (b_seq i₂) := by rwa [← heq]
    exact Finset.disjoint_left.mp (hb_disj (Set.mem_univ i₁) (Set.mem_univ i₂) hne) hx hx₂
  let block : ℕ → ℕ → Finset ℕ := fun a L ↦
    (Finset.Ico a (a + L)).biUnion (fun i ↦ binarySupport (b_seq i))
  let st : ℕ → ℕ × ℕ := Nat.rec (0, 1) fun _ p ↦
    (p.1 + p.2, (block p.1 p.2).card + 1)
  let J : ℕ → Finset ℕ := fun m ↦ Finset.Ico (st m).1 ((st m).1 + (st m).2)
  let F_nat : ℕ → Finset ℕ := fun m ↦ block (st m).1 (st m).2
  have hst_len_pos : ∀ m, 0 < (st m).2 := by
    intro m
    rcases m with _ | m <;> simp [st]
  have hst_fst_mono : StrictMono (fun m ↦ (st m).1) :=
    strictMono_nat_of_lt_succ fun m ↦ by
      have h := hst_len_pos m
      change (st m).1 < (st m).1 + (st m).2
      omega
  have hF_ne : ∀ m, (F_nat m).Nonempty := by
    intro m
    refine Finset.biUnion_nonempty.mpr ⟨(st m).1, ?_, binarySupport_nonempty (hb_pos _)⟩
    simp [hst_len_pos m]
  have hcard_mono : StrictMono (fun m ↦ (F_nat m).card) := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hcard_J : (J (m + 1)).card = (F_nat m).card + 1 := by
      simp [J, st, F_nat]
    have hle : (J (m + 1)).card ≤ (F_nat (m + 1)).card := by
      change (J (m + 1)).card ≤ ((J (m + 1)).biUnion (fun i ↦ binarySupport (b_seq i))).card
      rw [Finset.card_biUnion (hb_disj.subset (Set.subset_univ _)), Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Finset.card_pos.mpr (binarySupport_nonempty (hb_pos i))
    omega
  let F : Fin k → Finset ℕ := fun m ↦ F_nat m.1
  refine ⟨F, fun m ↦ hF_ne m.1, fun m₁ m₂ hm ↦ ⟨?_, hcard_mono hm⟩, ?_⟩
  · intro x hx y hy
    rcases Finset.mem_biUnion.mp hx with ⟨i₁, hi₁, hxi₁⟩
    rcases Finset.mem_biUnion.mp hy with ⟨i₂, hi₂, hyi₂⟩
    have hi₁_lt : i₁ < (st (m₁.1 + 1)).1 := (Finset.mem_Ico.mp hi₁).2
    have hi₂_ge : (st m₂.1).1 ≤ i₂ := (Finset.mem_Ico.mp hi₂).1
    have hm_le : (st (m₁.1 + 1)).1 ≤ (st m₂.1).1 := hst_fst_mono.monotone (Nat.succ_le_of_lt hm)
    exact hb_ord i₁ i₂ (lt_of_lt_of_le (lt_of_lt_of_le hi₁_lt hm_le) hi₂_ge) x hxi₁ y hyi₂
  · have hb_col : ∃ b_val : Bool, ∀ m ∈ finiteSums E, c (binarySupport m) = b_val := by
      rcases hmono_or with h1 | h2
      · exact ⟨true, fun m hm ↦ h1 hm⟩
      · exact ⟨false, fun m hm ↦ h2 hm⟩
    rcases hb_col with ⟨b_val, hb_val⟩
    refine ⟨b_val, fun S hSne ↦ ?_⟩
    let K : Finset ℕ := S.biUnion (fun m : Fin k ↦ J m.1)
    have hKne : K.Nonempty := by
      rcases hSne with ⟨m₀, hm₀⟩
      refine Finset.biUnion_nonempty.mpr ⟨m₀, hm₀, ?_⟩
      exact ⟨(st m₀.1).1, by simp [J, hst_len_pos m₀.1]⟩
    have hbiU_eq : S.biUnion F = K.biUnion (fun i ↦ binarySupport (b_seq i)) := by
      simp [K, F, F_nat, block, J, Finset.biUnion_biUnion]
    have hsum_mem : ∑ i ∈ K, b_seq i ∈ finiteSums E := by
      refine hb_sub ⟨K.image b_seq, hKne.image b_seq, ?_,
        Finset.sum_image (f := id) hb_inj.injOn⟩
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩
    rw [hbiU_eq, ← binarySupport_sum_eq_biUnion (hb_disj.subset (Set.subset_univ _))]
    exact hb_val _ hsum_mem

/-- Finitary disjoint-unions Hindman theorem with strictly increasing block order and
cardinalities: for every $k \in \mathbb{N}$ there exists $R \in \mathbb{N}$ such that every
$2$-coloring $c : \mathrm{Finset}(\mathrm{Fin}\, R) \to \mathrm{Bool}$ admits $k$ nonempty subsets
$F_0, \dots, F_{k - 1} \subseteq \mathrm{Fin}\, R$ with strictly increasing elements across blocks,
strictly increasing cardinalities $|F_{m_1}| < |F_{m_2}|$ for $m_1 < m_2$, and monochromatic
nonempty unions $\bigcup_{m \in S} F_m$. -/
theorem exists_fin_disjoint_finsets_mono (k : ℕ) :
    ∃ R : ℕ, ∀ c : Finset (Fin R) → Bool,
      ∃ F : Fin k → Finset (Fin R), (∀ m, (F m).Nonempty) ∧
        (∀ m₁ m₂, m₁ < m₂ → (∀ x ∈ F m₁, ∀ y ∈ F m₂, x < y) ∧ (F m₁).card < (F m₂).card) ∧
        ∃ b : Bool, ∀ S : Finset (Fin k), S.Nonempty → c (S.biUnion F) = b := by
  classical
  let Valid := {F : Fin k → Finset ℕ // (∀ m, (F m).Nonempty) ∧
    ∀ m₁ m₂, m₁ < m₂ → (∀ x ∈ F m₁, ∀ y ∈ F m₂, x < y) ∧ (F m₁).card < (F m₂).card}
  let NeSub := {S : Finset (Fin k) // S.Nonempty}
  let Good : Valid → Set (Finset ℕ → Bool) := fun F ↦
    ⋃ b : Bool, ⋂ S : NeSub, (fun c : Finset ℕ → Bool ↦ c (S.1.biUnion F.1)) ⁻¹' {b}
  have hGood_open : ∀ F : Valid, IsOpen (Good F) := fun F ↦
    isOpen_iUnion fun b ↦ isOpen_iInter_of_finite fun S ↦
      IsOpen.preimage (continuous_apply (S.1.biUnion F.1)) (isOpen_discrete ({b} : Set Bool))
  have hcov : (Set.univ : Set (Finset ℕ → Bool)) ⊆ ⋃ F : Valid, Good F := by
    intro c _
    obtain ⟨F, hne, hord, b, hb⟩ := exists_nat_disjoint_finsets_mono k c
    refine Set.mem_iUnion.mpr ⟨⟨F, hne, hord⟩, Set.mem_iUnion.mpr ⟨b, Set.mem_iInter.mpr ?_⟩⟩
    intro S
    exact hb S.1 S.2
  obtain ⟨ℐ, hℐ⟩ := isCompact_univ.elim_finite_subcover Good hGood_open hcov
  let R : ℕ := (ℐ.biUnion fun F ↦ Finset.univ.biUnion fun m ↦ F.1 m).sup (· + 1)
  have hlt_R : ∀ F ∈ ℐ, ∀ (m : Fin k), ∀ x ∈ F.1 m, x < R := by
    intro F hF m x hx
    refine Finset.le_sup (f := (· + 1)) ?_
    exact Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hx⟩⟩
  refine ⟨R, fun c ↦ ?_⟩
  let pull : Finset ℕ → Finset (Fin R) := fun A ↦
    Finset.univ.filter (fun j : Fin R ↦ (j : ℕ) ∈ A)
  let emb : Fin R ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hpull_map : ∀ {A : Finset ℕ}, (∀ x ∈ A, x < R) → (pull A).map emb = A := by
    intro A hA
    ext x
    simp only [pull, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hx ↦ ⟨⟨x, hA x hx⟩, hx, rfl⟩⟩
  let c' : Finset ℕ → Bool := fun A ↦ c (pull A)
  have hc'_mem : c' ∈ ⋃ F ∈ ℐ, Good F := hℐ (Set.mem_univ c')
  rcases Set.mem_iUnion₂.mp hc'_mem with ⟨F, hFℐ, hFgood⟩
  rcases Set.mem_iUnion.mp hFgood with ⟨b, hb⟩
  let F_fin : Fin k → Finset (Fin R) := fun m ↦ pull (F.1 m)
  have hF_map : ∀ m, (F_fin m).map emb = F.1 m := fun m ↦ hpull_map (hlt_R F hFℐ m)
  refine ⟨F_fin, fun m ↦ ?_, fun m₁ m₂ hm ↦ ⟨?_, ?_⟩, b, fun S hSne ↦ ?_⟩
  · have hne := F.2.1 m
    rw [← hF_map m] at hne
    exact Finset.map_nonempty.mp hne
  · intro x hx y hy
    have hx' : (x : ℕ) ∈ F.1 m₁ := by
      rw [← hF_map m₁]
      exact Finset.mem_map_of_mem emb hx
    have hy' : (y : ℕ) ∈ F.1 m₂ := by
      rw [← hF_map m₂]
      exact Finset.mem_map_of_mem emb hy
    exact (F.2.2 m₁ m₂ hm).1 (x : ℕ) hx' (y : ℕ) hy'
  · have hc1 : (F_fin m₁).card = (F.1 m₁).card := by rw [← hF_map m₁, Finset.card_map]
    have hc2 : (F_fin m₂).card = (F.1 m₂).card := by rw [← hF_map m₂, Finset.card_map]
    rw [hc1, hc2]
    exact (F.2.2 m₁ m₂ hm).2
  · have hS_eq : S.biUnion F_fin = pull (S.biUnion F.1) := by
      ext j
      simp [F_fin, pull]
    rw [hS_eq]
    exact Set.mem_iInter.mp hb ⟨S, hSne⟩

end Papers.arxiv_2308_14396
