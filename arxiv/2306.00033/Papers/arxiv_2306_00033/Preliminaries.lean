module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, Pengfei Guo, "Sign-Balanced
   Pattern-Avoiding Permutation Classes", arXiv:2306.00033 (v1), https://arxiv.org/abs/2306.00033.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import PaperLib.Combinatorics.PermutationPattern.SkewSum
public import PaperLib.Order.Monotone.ErdosSzekeres
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Perm.Inversion

/-!
# Preliminaries for Sign-Balanced Pattern-Avoiding Permutation Classes

Introductory definitions, concrete examples, algebraic combinators, and preliminary lemmas for
sign-balanced pattern-avoiding permutation classes from Sections 1 and 2 of Junyao Pan and Pengfei
Guo, *Sign-Balanced Pattern-Avoiding Permutation Classes* (`arXiv:2306.00033v1`), formalized in
standard Lean axioms.

## Main declarations

- **Inversions, noninversions, and parity**: `inversionCount`, `noninversionCount`,
  `noninversionCount_add_inversionCount`, `sign_eq_neg_one_pow_inversionCount`,
  `even_inversionCount_iff_sign_eq_one`, `odd_inversionCount_iff_sign_eq_neg_one`,
  `even_inversionCount_iff_mem_alternatingGroup`, `even_inversionCount_inv_iff`,
  `odd_inversionCount_inv_iff`.
- **Sign-balanced sets and combinators**: `IsSignBalanced`, `isSignBalanced_iff_sum_sign_eq_zero`,
  `IsSignBalanced.union_of_disjoint`, `isSignBalanced_biUnion`, `IsSignBalanced.sdiff`,
  `isSignBalanced_iff_of_bij_sign_mul`, `isSignBalanced_of_sign_reversing_involution`,
  `isSignBalanced_univ`, `IsSignBalanced.card_even`, `IsSignBalancedPatterns`.
- **Multi-pattern avoidance sets and examples**: `avoidsAllFinset`,
  `avoidsAllFinset_eq_sdiff_of_forall_size_eq`, `avoidsPermFinset`,
  `avoidsPermFinset_eq_avoidsAllFinset`, `avoidsAllSet`, `avoidsSetFinset`, `perm24153`,
  `perm53412`, `perm132_le_perm24153`, `perm53412_avoids_perm132`.
- **Direct sum, skew sum, and dihedral operations**: `permDirectSum`, `permSkewSum`, `permReverse`,
  `permComplement`, `patternFinsetInv`, `patternFinsetComplement`, `patternFinsetReverse`,
  `patternSetInv`, `patternSetComplement`, `patternSetReverse`, `permFinsetInv`,
  `permFinsetComplement`, `permFinsetReverse`.
- **Preliminary lemmas and corollaries**: transposition parity (`sign_mul_swap`,
  `even_inversionCount_mul_swap_iff_odd`), maximum insertion and fibers (`inversionCount_insertMax`,
  `sign_insertMax`, `fiberMaxPos`, `isSignBalanced_of_forall_fiberMaxPos`), dihedral avoidance and
  parity (`avoidsAllFinset_complement`, `avoidsAllFinset_reverse`, `avoidsAllFinset_inv`,
  `inversionCount_permComplement`, `inversionCount_permReverse`,
  `IsSignBalanced.avoidsAllFinset_complement`, `IsSignBalanced.avoidsAllFinset_reverse`,
  `IsSignBalanced.avoidsAllFinset_inv`), direct/skew sum inversions (`inversionCount_permDirectSum`,
  `inversionCount_permSkewSum`), and Erdős–Szekeres monotone pattern containment
  (`erdos_szekeres_real`, `containsPattern_increasingPerm_or_decreasingPerm`).

## Source correspondence

Sections 1–2 of `main.tex` (`arXiv:2306.00033v1`):
- Section 1 (lines 80–98, 199): `inversionCount`, `noninversionCount`, `IsSignBalanced`,
  `IsSignBalancedPatterns`, `avoidsAllFinset`, `avoidsAllFinset_eq_sdiff_of_forall_size_eq`,
  `avoidsPermFinset`, `avoidsAllSet`, `avoidsSetFinset`, `perm24153`, `perm53412`,
  `perm132_le_perm24153`, `perm24153_occurrence_perm132`, `perm53412_avoids_perm132`.
- Section 2 definitions (lines 118–138): `permDirectSum`, `permSkewSum`, `permReverse`,
  `permComplement`, `patternFinsetInv`, `patternFinsetComplement`, `patternFinsetReverse`.
- `\label{pan2-3}`: `sign_mul_swap`, `sign_swap_mul`, `even_inversionCount_mul_swap_iff_odd`,
  `odd_inversionCount_mul_swap_iff_even`, `even_inversionCount_swap_mul_iff_odd`,
  `odd_inversionCount_swap_mul_iff_even`.
- `\label{pan2-5}`: `inversionCount_insertMax`, `insertMax_zero_apply_zero`,
  `inversionCount_insertMax_zero`, `sign_insertMax`, `even_inversionCount_insertMax_iff_of_even`,
  `odd_inversionCount_insertMax_iff_of_even`, `even_inversionCount_insertMax_iff_of_odd`,
  `odd_inversionCount_insertMax_iff_of_odd`, `isSignBalanced_image_insertMax_iff`, `fiberMaxPos`,
  `isSignBalanced_of_forall_fiberMaxPos`.
- `\label{pan2-7}`: `avoidsAllFinset_complement`, `avoidsAllFinset_reverse`, `avoidsAllFinset_inv`,
  `avoidsSetFinset_complement`, `avoidsSetFinset_reverse`, `avoidsSetFinset_inv`,
  `avoidsAllSet_complement`, `avoidsAllSet_reverse`, `avoidsAllSet_inv`.
- `\label{pan2-6}`: `inversionCount_permComplement`, `inversionCount_permReverse`,
  `sign_permComplement`, `sign_permReverse`, `even_inversionCount_permComplement_iff_of_even`,
  `even_inversionCount_permReverse_iff_of_even`, `even_inversionCount_permComplement_iff_of_odd`,
  `even_inversionCount_permReverse_iff_of_odd`.
- `\label{pan2-55}`: `IsSignBalanced.avoidsAllFinset_complement`,
  `IsSignBalanced.avoidsAllFinset_reverse`, `IsSignBalanced.avoidsAllFinset_inv`,
  `isSignBalanced_avoidsAllFinset_complement_iff`, `isSignBalanced_avoidsAllFinset_reverse_iff`,
  `isSignBalanced_avoidsAllFinset_inv_iff`, `IsSignBalanced.avoidsSetFinset_complement`,
  `IsSignBalanced.avoidsSetFinset_reverse`, `IsSignBalanced.avoidsSetFinset_inv`.
- `\label{pan2-66}`: `inversionCount_permDirectSum`, `inversionCount_permSkewSum`,
  `sign_permDirectSum`, `sign_permSkewSum`, `even_inversionCount_permSkewSum_iff_of_even`,
  `odd_inversionCount_permSkewSum_iff_of_even`, `even_inversionCount_permSkewSum_iff_of_odd`,
  `odd_inversionCount_permSkewSum_iff_of_odd`, `inversionCount_patternPerm_skewSum`.
- `\label{pan2-6666}`: `erdos_szekeres_real`, `containsPattern_increasingPerm_or_decreasingPerm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00033

open Finset

/-! ### 1. Inversions, Noninversions, and Parity -/

section InversionsAndParity

/-- The number of inversions $\tau(\pi)$ of $\pi \in S_n$ (`i < j` with `π j < π i`). -/
def inversionCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := #(Finset.univ.inversions π)

theorem inversionCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    inversionCount π = #(Finset.univ.inversions π) := rfl

/-- Filter-cardinality characterization of `inversionCount π`. -/
theorem inversionCount_eq_card_filter {n : ℕ} (π : Equiv.Perm (Fin n)) :
    inversionCount π = #{p : Fin n × Fin n | p.1 < p.2 ∧ π p.2 < π p.1} := by
  rw [inversionCount_def, Finset.inversions_univ]

@[simp, grind =] theorem inversionCount_one (n : ℕ) :
    inversionCount (1 : Equiv.Perm (Fin n)) = 0 := by
  rw [inversionCount_def, Equiv.Perm.coe_one, Finset.inversions_id, Finset.card_empty]

/-- The number of noninversions $\theta(\pi)$ of $\pi \in S_n$ (`i < j` with `π i < π j`). -/
def noninversionCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ π p.1 < π p.2}

theorem noninversionCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    noninversionCount π = #{p : Fin n × Fin n | p.1 < p.2 ∧ π p.1 < π p.2} := rfl

@[simp, grind =] theorem noninversionCount_one (n : ℕ) :
    noninversionCount (1 : Equiv.Perm (Fin n)) = n.choose 2 := by
  rw [noninversionCount_def]
  have h : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ (1 : Equiv.Perm (Fin n)) p.1 < (1 : Equiv.Perm (Fin n)) p.2) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
    Finset.filter_congr fun _ _ ↦ by simp only [Equiv.Perm.coe_one, id_eq, and_self]
  rw [h, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- For every $\pi \in S_n$, $\theta(\pi) + \tau(\pi) = \binom{n}{2}$. -/
theorem noninversionCount_add_inversionCount {n : ℕ} (π : Equiv.Perm (Fin n)) :
    noninversionCount π + inversionCount π = n.choose 2 := by
  rw [noninversionCount_def, inversionCount_eq_card_filter]
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π p.1 < π p.2) =
      S.filter fun p ↦ π p.1 < π p.2 := by rw [Finset.filter_filter]
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π p.2 < π p.1) =
      S.filter fun p ↦ ¬ π p.1 < π p.2 := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun p _ ↦ ⟨fun ⟨hlt, hgt⟩ ↦ ⟨hlt, not_lt.mpr hgt.le⟩,
      fun ⟨hlt, hnot⟩ ↦ ⟨hlt, lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hlt.ne (π.injective h.symm)⟩⟩
  rw [h1, h2, Finset.card_filter_add_card_filter_not,
    Fintype.card_product_filter_lt, Fintype.card_fin]

/-- The sign of $\pi \in S_n$ equals $(-1)^{\tau(\pi)}$. -/
theorem sign_eq_neg_one_pow_inversionCount {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign π = (-1 : ℤˣ) ^ inversionCount π := by
  rw [inversionCount_def]; exact TauCeti.sign_eq_neg_one_pow_card_inversion π

/-- A permutation $\pi \in S_n$ has even inversion count iff its sign is `1`. -/
theorem even_inversionCount_iff_sign_eq_one {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Even (inversionCount π) ↔ Equiv.Perm.sign π = 1 := by
  rw [sign_eq_neg_one_pow_inversionCount]
  rcases Nat.even_or_odd (inversionCount π) with h | h <;>
    simp [h, Nat.not_even_iff_odd]

/-- A permutation $\pi \in S_n$ has odd inversion count iff its sign is `-1`. -/
theorem odd_inversionCount_iff_sign_eq_neg_one {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Odd (inversionCount π) ↔ Equiv.Perm.sign π = -1 := by
  rw [sign_eq_neg_one_pow_inversionCount]
  rcases Nat.even_or_odd (inversionCount π) with h | h <;>
    simp [h, Nat.not_odd_iff_even]

/-- A permutation $\pi \in S_n$ has even inversion count iff $\pi \in A_n$. -/
theorem even_inversionCount_iff_mem_alternatingGroup {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Even (inversionCount π) ↔ π ∈ alternatingGroup (Fin n) := by
  rw [even_inversionCount_iff_sign_eq_one, Equiv.Perm.mem_alternatingGroup]

@[simp, grind =] theorem inversionCount_inv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    inversionCount π⁻¹ = inversionCount π := by
  rw [inversionCount_eq_card_filter, inversionCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (π⁻¹ p.2, π⁻¹ p.1))
    (fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2,
      by simpa using (Finset.mem_filter.mp hp).2.1⟩)
    (fun _ _ _ _ h ↦ Prod.ext (π⁻¹.injective (Prod.mk.inj h).2) (π⁻¹.injective (Prod.mk.inj h).1))
    (fun q hq ↦ ⟨(π q.2, π q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hq).2.2, by simpa using (Finset.mem_filter.mp hq).2.1⟩, by simp⟩)

@[grind =] theorem even_inversionCount_inv_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Even (inversionCount π⁻¹) ↔ Even (inversionCount π) := by rw [inversionCount_inv]

@[grind =] theorem odd_inversionCount_inv_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Odd (inversionCount π⁻¹) ↔ Odd (inversionCount π) := by rw [inversionCount_inv]

end InversionsAndParity

/-! ### 2. Sign-Balanced Sets and Algebraic Combinators -/

section SignBalanced

private lemma sum_sign_eq_card_sub_card {α : Type*} (s : Finset α) (g : α → ℤˣ) :
    (∑ x ∈ s, (g x : ℤ)) = (#{x ∈ s | g x = 1} : ℤ) - (#{x ∈ s | g x = -1} : ℤ) := by
  classical
  have hpart : s = {x ∈ s | g x = 1} ∪ {x ∈ s | g x = -1} := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ (Int.units_eq_one_or (g x)).imp (⟨hx, ·⟩) (⟨hx, ·⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint {x ∈ s | g x = 1} {x ∈ s | g x = -1} :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd (h1.symm.trans h2) (by decide)
  have h1 : (∑ x ∈ {x ∈ s | g x = 1}, (g x : ℤ)) = (#{x ∈ s | g x = 1} : ℤ) := by
    rw [Finset.sum_congr rfl fun _ hx ↦ congrArg Units.val (Finset.mem_filter.mp hx).2]; simp
  have h2 : (∑ x ∈ {x ∈ s | g x = -1}, (g x : ℤ)) = -(#{x ∈ s | g x = -1} : ℤ) := by
    rw [Finset.sum_congr rfl fun _ hx ↦ congrArg Units.val (Finset.mem_filter.mp hx).2]; simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj, h1, h2, sub_eq_add_neg]

/-- A finite set $A \subseteq S_n$ is *sign-balanced* when it contains equally many even and odd
permutations. -/
def IsSignBalanced {n : ℕ} (A : Finset (Equiv.Perm (Fin n))) : Prop :=
  #{π ∈ A | Even (inversionCount π)} = #{π ∈ A | Odd (inversionCount π)}

theorem isSignBalanced_def {n : ℕ} (A : Finset (Equiv.Perm (Fin n))) :
    IsSignBalanced A ↔
      #{π ∈ A | Even (inversionCount π)} = #{π ∈ A | Odd (inversionCount π)} := Iff.rfl

/-- Computable decidability of `IsSignBalanced`. -/
instance instDecidableIsSignBalanced {n : ℕ} (A : Finset (Equiv.Perm (Fin n))) :
    Decidable (IsSignBalanced A) :=
  inferInstanceAs (Decidable (#{π ∈ A | Even (inversionCount π)} = _))

@[simp] theorem isSignBalanced_empty (n : ℕ) :
    IsSignBalanced (∅ : Finset (Equiv.Perm (Fin n))) := by simp [IsSignBalanced]

/-- Sign-balance characterized via `+1` and `-1` sign fibers. -/
theorem isSignBalanced_iff_card_sign {n : ℕ} (A : Finset (Equiv.Perm (Fin n))) :
    IsSignBalanced A ↔
      #{π ∈ A | Equiv.Perm.sign π = 1} = #{π ∈ A | Equiv.Perm.sign π = -1} := by
  rw [isSignBalanced_def,
    congrArg Finset.card (Finset.filter_congr (s := A) fun π _ ↦
      even_inversionCount_iff_sign_eq_one π),
    congrArg Finset.card (Finset.filter_congr (s := A) fun π _ ↦
      odd_inversionCount_iff_sign_eq_neg_one π)]

/-- Sign-balance characterized via `alternatingGroup (Fin n)` intersection and complement. -/
theorem isSignBalanced_iff_card_set_alternatingGroup {n : ℕ} (A : Finset (Equiv.Perm (Fin n))) :
    IsSignBalanced A ↔
      Nat.card {π : Equiv.Perm (Fin n) | π ∈ A ∧ π ∈ alternatingGroup (Fin n)} =
        Nat.card {π : Equiv.Perm (Fin n) | π ∈ A ∧ π ∉ alternatingGroup (Fin n)} := by
  classical
  rw [isSignBalanced_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 : Fintype.card {π : Equiv.Perm (Fin n) | π ∈ A ∧ π ∈ alternatingGroup (Fin n)} =
      #{π ∈ A | Even (inversionCount π)} := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
      simp [even_inversionCount_iff_mem_alternatingGroup])
  have h2 : Fintype.card {π : Equiv.Perm (Fin n) | π ∈ A ∧ π ∉ alternatingGroup (Fin n)} =
      #{π ∈ A | Odd (inversionCount π)} := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
      simp [← Nat.not_even_iff_odd, even_inversionCount_iff_mem_alternatingGroup])
  rw [h1, h2]

/-- Signed-sum characterization: $A \subseteq S_n$ is sign-balanced iff
$\sum_{\pi \in A} \mathrm{sign}(\pi) = 0$ in `ℤ`. -/
theorem isSignBalanced_iff_sum_sign_eq_zero {n : ℕ} (A : Finset (Equiv.Perm (Fin n))) :
    IsSignBalanced A ↔ (∑ π ∈ A, (Equiv.Perm.sign π : ℤ)) = 0 := by
  rw [isSignBalanced_iff_card_sign, sum_sign_eq_card_sub_card, sub_eq_zero, Nat.cast_inj]

/-- Every sign-balanced finite set of permutations has even cardinality. -/
theorem IsSignBalanced.card_even {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    (h : IsSignBalanced A) : Even A.card := by
  have hodd : {π ∈ A | Odd (inversionCount π)} = {π ∈ A | ¬ Even (inversionCount π)} :=
    Finset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd.symm
  have hsum := Finset.card_filter_add_card_filter_not (s := A) (fun π ↦ Even (inversionCount π))
  have heq : #{π ∈ A | Even (inversionCount π)} = #{π ∈ A | Odd (inversionCount π)} := h
  rw [← hodd, ← heq] at hsum; exact ⟨#{π ∈ A | Even (inversionCount π)}, by omega⟩

/-- The disjoint union of two sign-balanced sets is sign-balanced. -/
theorem IsSignBalanced.union_of_disjoint {n : ℕ} {A B : Finset (Equiv.Perm (Fin n))}
    (hAB : Disjoint A B) (hA : IsSignBalanced A) (hB : IsSignBalanced B) :
    IsSignBalanced (A ∪ B) := by
  rw [isSignBalanced_iff_sum_sign_eq_zero] at hA hB ⊢; rw [Finset.sum_union hAB, hA, hB, add_zero]

/-- A pairwise-disjoint indexed union of sign-balanced sets is sign-balanced. -/
theorem isSignBalanced_biUnion {ι : Type*} {n : ℕ} {I : Finset ι}
    {F : ι → Finset (Equiv.Perm (Fin n))} (hdisj : (I : Set ι).PairwiseDisjoint F)
    (hF : ∀ i ∈ I, IsSignBalanced (F i)) : IsSignBalanced (I.biUnion F) := by
  classical
  rw [isSignBalanced_iff_sum_sign_eq_zero, Finset.sum_biUnion hdisj]
  exact Finset.sum_eq_zero fun i hi ↦ (isSignBalanced_iff_sum_sign_eq_zero (F i)).mp (hF i hi)

/-- Removing a sign-balanced subset from a sign-balanced set yields a sign-balanced set. -/
theorem IsSignBalanced.sdiff {n : ℕ} {A B : Finset (Equiv.Perm (Fin n))}
    (hBA : B ⊆ A) (hA : IsSignBalanced A) (hB : IsSignBalanced B) : IsSignBalanced (A \ B) := by
  rw [isSignBalanced_iff_sum_sign_eq_zero] at hA hB ⊢
  have := Finset.sum_sdiff hBA (f := fun π : Equiv.Perm (Fin n) ↦ (Equiv.Perm.sign π : ℤ)); omega

/-- Bijection invariance of `IsSignBalanced` when signs scale by a constant unit `c : ℤˣ`. -/
theorem isSignBalanced_iff_of_bij_sign_mul {m n : ℕ} {A : Finset (Equiv.Perm (Fin m))}
    {B : Finset (Equiv.Perm (Fin n))} (c : ℤˣ)
    (i : (π : Equiv.Perm (Fin m)) → π ∈ A → Equiv.Perm (Fin n))
    (hi : ∀ π (hπ : π ∈ A), i π hπ ∈ B)
    (hinj : ∀ π₁ (h₁ : π₁ ∈ A) π₂ (h₂ : π₂ ∈ A), i π₁ h₁ = i π₂ h₂ → π₁ = π₂)
    (hsurj : ∀ μ ∈ B, ∃ (π : Equiv.Perm (Fin m)) (hπ : π ∈ A), i π hπ = μ)
    (hsign : ∀ π (hπ : π ∈ A), Equiv.Perm.sign (i π hπ) = c * Equiv.Perm.sign π) :
    IsSignBalanced A ↔ IsSignBalanced B := by
  rw [isSignBalanced_iff_sum_sign_eq_zero, isSignBalanced_iff_sum_sign_eq_zero]
  have hbij : (∑ μ ∈ B, (Equiv.Perm.sign μ : ℤ)) =
      ∑ π ∈ A.attach, (Equiv.Perm.sign (i π.1 π.2) : ℤ) :=
    (Finset.sum_bij (fun x _ ↦ i x.1 x.2) (fun x _ ↦ hi x.1 x.2)
      (fun x₁ _ x₂ _ h ↦ Subtype.ext (hinj x₁.1 x₁.2 x₂.1 x₂.2 h))
      (fun y hy ↦ by obtain ⟨π, hπ, rfl⟩ := hsurj y hy; exact ⟨⟨π, hπ⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hsum : (∑ π ∈ A.attach, (Equiv.Perm.sign (i π.1 π.2) : ℤ)) =
      (c : ℤ) * ∑ π ∈ A, (Equiv.Perm.sign π : ℤ) := by
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [hsign x.1 x.2, Units.val_mul],
      ← Finset.mul_sum, Finset.sum_attach A fun π ↦ (Equiv.Perm.sign π : ℤ)]
  rw [hbij, hsum, mul_eq_zero, or_iff_right (Units.ne_zero c)]

/-- Sign-preserving bijection invariance of `IsSignBalanced`. -/
theorem isSignBalanced_iff_of_bij_sign_eq {m n : ℕ} {A : Finset (Equiv.Perm (Fin m))}
    {B : Finset (Equiv.Perm (Fin n))} (i : (π : Equiv.Perm (Fin m)) → π ∈ A → Equiv.Perm (Fin n))
    (hi : ∀ π (hπ : π ∈ A), i π hπ ∈ B)
    (hinj : ∀ π₁ (h₁ : π₁ ∈ A) π₂ (h₂ : π₂ ∈ A), i π₁ h₁ = i π₂ h₂ → π₁ = π₂)
    (hsurj : ∀ μ ∈ B, ∃ (π : Equiv.Perm (Fin m)) (hπ : π ∈ A), i π hπ = μ)
    (hsign : ∀ π (hπ : π ∈ A), Equiv.Perm.sign (i π hπ) = Equiv.Perm.sign π) :
    IsSignBalanced A ↔ IsSignBalanced B :=
  isSignBalanced_iff_of_bij_sign_mul 1 i hi hinj hsurj fun π hπ ↦ by simp [hsign π hπ]

/-- Sign-reversing bijection invariance of `IsSignBalanced`. -/
theorem isSignBalanced_iff_of_bij_sign_neg {m n : ℕ} {A : Finset (Equiv.Perm (Fin m))}
    {B : Finset (Equiv.Perm (Fin n))} (i : (π : Equiv.Perm (Fin m)) → π ∈ A → Equiv.Perm (Fin n))
    (hi : ∀ π (hπ : π ∈ A), i π hπ ∈ B)
    (hinj : ∀ π₁ (h₁ : π₁ ∈ A) π₂ (h₂ : π₂ ∈ A), i π₁ h₁ = i π₂ h₂ → π₁ = π₂)
    (hsurj : ∀ μ ∈ B, ∃ (π : Equiv.Perm (Fin m)) (hπ : π ∈ A), i π hπ = μ)
    (hsign : ∀ π (hπ : π ∈ A), Equiv.Perm.sign (i π hπ) = -Equiv.Perm.sign π) :
    IsSignBalanced A ↔ IsSignBalanced B :=
  isSignBalanced_iff_of_bij_sign_mul (-1) i hi hinj hsurj fun π hπ ↦ by simp [hsign π hπ]

/-- Image invariance of `IsSignBalanced` along an injective map multiplying `sign` by `c : ℤˣ`. -/
theorem isSignBalanced_image_iff_of_sign_mul {m n : ℕ} {A : Finset (Equiv.Perm (Fin m))}
    {f : Equiv.Perm (Fin m) → Equiv.Perm (Fin n)} (c : ℤˣ) (hf : Set.InjOn f A)
    (hsign : ∀ π ∈ A, Equiv.Perm.sign (f π) = c * Equiv.Perm.sign π) :
    IsSignBalanced (A.image f) ↔ IsSignBalanced A :=
  (isSignBalanced_iff_of_bij_sign_mul c (fun π _ ↦ f π) (fun _ hπ ↦ Finset.mem_image_of_mem f hπ)
    (fun _ h₁ _ h₂ h ↦ hf h₁ h₂ h)
    (fun μ hμ ↦ by obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hμ; exact ⟨π, hπ, rfl⟩) hsign).symm

/-- A finite set $A \subseteq S_n$ admitting a sign-reversing involution is sign-balanced. -/
theorem isSignBalanced_of_sign_reversing_involution {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (hmaps : ∀ π ∈ A, f π ∈ A) (hinv : ∀ π ∈ A, f (f π) = π)
    (hsign : ∀ π ∈ A, Equiv.Perm.sign (f π) = -Equiv.Perm.sign π) :
    IsSignBalanced A := by
  rw [isSignBalanced_iff_sum_sign_eq_zero]
  have hsum : (∑ π ∈ A, (Equiv.Perm.sign π : ℤ)) = ∑ π ∈ A, (Equiv.Perm.sign (f π) : ℤ) :=
    (Finset.sum_bij (fun π _ ↦ f π) hmaps
      (fun π₁ h₁ π₂ h₂ heq ↦ by rw [← hinv π₁ h₁, heq, hinv π₂ h₂])
      (fun π hπ ↦ ⟨f π, hmaps π hπ, hinv π hπ⟩) (fun _ _ ↦ rfl)).symm
  have hneg : (∑ π ∈ A, (Equiv.Perm.sign (f π) : ℤ)) = -(∑ π ∈ A, (Equiv.Perm.sign π : ℤ)) := by
    rw [Finset.sum_congr rfl fun π hπ ↦ by rw [hsign π hπ, Units.val_neg], Finset.sum_neg_distrib]
  omega

/-- For every integer `n > 1`, the full symmetric group $S_n$ is sign-balanced. -/
theorem isSignBalanced_univ {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (Finset.univ : Finset (Equiv.Perm (Fin n))) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, hn⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  exact isSignBalanced_of_sign_reversing_involution (fun π ↦ π * Equiv.swap i₀ i₁)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by rw [mul_assoc, Equiv.swap_mul_self, mul_one])
    (fun _ _ ↦ by rw [map_mul, Equiv.Perm.sign_swap hne, mul_neg_one])

/-- A finite set of nonempty patterns `R : Finset PatternPerm` is *sign-balanced* when equally
many patterns in `R` have even and odd underlying permutations. -/
def IsSignBalancedPatterns (R : Finset PatternPerm) : Prop :=
  #{σ ∈ R | Even (inversionCount σ.perm)} = #{σ ∈ R | Odd (inversionCount σ.perm)}

theorem isSignBalancedPatterns_def (R : Finset PatternPerm) :
    IsSignBalancedPatterns R ↔
      #{σ ∈ R | Even (inversionCount σ.perm)} = #{σ ∈ R | Odd (inversionCount σ.perm)} := Iff.rfl

/-- Computable decidability of `IsSignBalancedPatterns`. -/
instance instDecidableIsSignBalancedPatterns (R : Finset PatternPerm) :
    Decidable (IsSignBalancedPatterns R) :=
  inferInstanceAs (Decidable (#{σ ∈ R | Even (inversionCount σ.perm)} = _))

@[simp] theorem isSignBalancedPatterns_empty :
    IsSignBalancedPatterns (∅ : Finset PatternPerm) := by simp [IsSignBalancedPatterns]

/-- Pattern-set sign-balance characterized via vanishing signed sum. -/
theorem isSignBalancedPatterns_iff_sum_sign_eq_zero (R : Finset PatternPerm) :
    IsSignBalancedPatterns R ↔ (∑ σ ∈ R, (Equiv.Perm.sign σ.perm : ℤ)) = 0 := by
  rw [isSignBalancedPatterns_def,
    congrArg Finset.card (Finset.filter_congr (s := R) fun σ _ ↦
      even_inversionCount_iff_sign_eq_one σ.perm),
    congrArg Finset.card (Finset.filter_congr (s := R) fun σ _ ↦
      odd_inversionCount_iff_sign_eq_neg_one σ.perm),
    sum_sign_eq_card_sub_card, sub_eq_zero, Nat.cast_inj]

/-- Every sign-balanced finite set of patterns has even cardinality. -/
theorem IsSignBalancedPatterns.card_even {R : Finset PatternPerm}
    (h : IsSignBalancedPatterns R) : Even R.card := by
  have hodd : {σ ∈ R | Odd (inversionCount σ.perm)} = {σ ∈ R | ¬ Even (inversionCount σ.perm)} :=
    Finset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd.symm
  have hsum :=
    Finset.card_filter_add_card_filter_not (s := R) (fun σ ↦ Even (inversionCount σ.perm))
  have heq : #{σ ∈ R | Even (inversionCount σ.perm)} = #{σ ∈ R | Odd (inversionCount σ.perm)} := h
  rw [← hodd, ← heq] at hsum; exact ⟨#{σ ∈ R | Even (inversionCount σ.perm)}, by omega⟩

@[simp, grind =] theorem isSignBalancedPatterns_image_ofPerm_iff {k : ℕ} (hk : 0 < k)
    (S : Finset (Equiv.Perm (Fin k))) :
    IsSignBalancedPatterns (S.image (PatternPerm.ofPerm hk)) ↔ IsSignBalanced S := by
  rw [isSignBalancedPatterns_iff_sum_sign_eq_zero, isSignBalanced_iff_sum_sign_eq_zero,
    Finset.sum_image (PatternPerm.ofPerm_injective hk).injOn]; rfl

end SignBalanced

/-! ### 3. Multi-Pattern Avoidance Sets and Concrete Section 1 Examples -/

section MultiPatternAvoidance

/-- The finite set $S_n(R)$ of permutations in $S_n$ avoiding all patterns in `R`. -/
def avoidsAllFinset (n : ℕ) (R : Finset PatternPerm) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ ∀ σ ∈ R, π.AvoidsPattern σ

theorem avoidsAllFinset_def (n : ℕ) (R : Finset PatternPerm) :
    avoidsAllFinset n R = Finset.univ.filter fun π ↦ ∀ σ ∈ R, π.AvoidsPattern σ := rfl

@[simp, grind =] theorem mem_avoidsAllFinset {n : ℕ} {R : Finset PatternPerm}
    {π : Equiv.Perm (Fin n)} : π ∈ avoidsAllFinset n R ↔ ∀ σ ∈ R, π.AvoidsPattern σ := by
  simp [avoidsAllFinset]

@[simp, grind =] theorem avoidsAllFinset_empty (n : ℕ) : avoidsAllFinset n ∅ = Finset.univ := by
  ext π; simp

@[simp, grind =] theorem avoidsAllFinset_singleton (n : ℕ) (σ : PatternPerm) :
    avoidsAllFinset n {σ} = Equiv.Perm.avoidsFinset n σ := by ext π; simp

/-- Inserting a pattern into `R` intersects $S_n(R)$ with `Equiv.Perm.avoidsFinset n σ`. -/
theorem avoidsAllFinset_insert (n : ℕ) (σ : PatternPerm) (R : Finset PatternPerm) :
    avoidsAllFinset n (insert σ R) = Equiv.Perm.avoidsFinset n σ ∩ avoidsAllFinset n R := by
  ext π; simp

/-- Multi-pattern avoidance turns unions of pattern sets into intersections of avoidance sets. -/
theorem avoidsAllFinset_union (n : ℕ) (R₁ R₂ : Finset PatternPerm) :
    avoidsAllFinset n (R₁ ∪ R₂) = avoidsAllFinset n R₁ ∩ avoidsAllFinset n R₂ := by
  ext π; simp only [mem_avoidsAllFinset, Finset.mem_union, Finset.mem_inter]
  exact ⟨fun h ↦ ⟨fun σ hσ ↦ h σ (Or.inl hσ), fun σ hσ ↦ h σ (Or.inr hσ)⟩,
    fun ⟨h₁, h₂⟩ σ hσ ↦ hσ.elim (h₁ σ) (h₂ σ)⟩

/-- `avoidsAllFinset n` is antitone in the forbidden pattern set `R`. -/
theorem avoidsAllFinset_anti {n : ℕ} {R₁ R₂ : Finset PatternPerm} (h : R₁ ⊆ R₂) :
    avoidsAllFinset n R₂ ⊆ avoidsAllFinset n R₁ := fun _ hπ ↦
  mem_avoidsAllFinset.mpr fun σ hσ ↦ (mem_avoidsAllFinset.mp hπ) σ (h hσ)

/-- When `n` is strictly smaller than every pattern in `R`, $S_n(R) = S_n$. -/
theorem avoidsAllFinset_of_lt {n : ℕ} {R : Finset PatternPerm} (h : ∀ σ ∈ R, n < σ.size) :
    avoidsAllFinset n R = Finset.univ := by
  ext π; simp only [mem_avoidsAllFinset, Finset.mem_univ, iff_true]
  exact fun σ hσ ↦ Equiv.Perm.avoidsPattern_of_lt π (h σ hσ)

@[simp, grind =] theorem avoidsAllFinset_zero (R : Finset PatternPerm) :
    avoidsAllFinset 0 R = {1} := by
  rw [avoidsAllFinset_of_lt (fun σ _ ↦ σ.size_pos)]; ext π; simp [Subsingleton.elim π 1]

/-- For patterns of uniform size `n > 0`, $S_n(\sigma_1, \ldots, \sigma_r) =
S_n \setminus \{\sigma_1, \ldots, \sigma_r\}$. -/
theorem avoidsAllFinset_eq_sdiff_of_forall_size_eq {n : ℕ} (hn : 0 < n)
    {R : Finset PatternPerm} (hsz : ∀ σ ∈ R, σ.size = n) :
    avoidsAllFinset n R =
      Finset.univ \ R.attach.image (fun σ ↦ PatternPerm.sizeEquiv n hn ⟨σ.1, hsz σ.1 σ.2⟩) := by
  ext π
  simp only [mem_avoidsAllFinset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_attach, true_and, Subtype.exists, not_exists]
  refine ⟨fun hav σ hσ heq ↦ hav σ hσ ?_, fun hnot σ hσ ↦ ?_⟩
  · rw [Equiv.Perm.containsPattern_iff_le_ofPerm hn, ← heq]
    have hσ_eq : PatternPerm.ofPerm hn (PatternPerm.sizeEquiv n hn ⟨σ, hsz σ hσ⟩) = σ :=
      congrArg Subtype.val ((PatternPerm.sizeEquiv n hn).symm_apply_apply ⟨σ, hsz σ hσ⟩)
    rw [hσ_eq]
  · rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_le_ofPerm hn]; intro hle
    have heq := PatternPerm.eq_of_le_of_size_le hle (by rw [PatternPerm.size_ofPerm, hsz σ hσ])
    have hsub : (⟨σ, hsz σ hσ⟩ : {τ : PatternPerm // τ.size = n}) =
        ⟨PatternPerm.ofPerm hn π, rfl⟩ := Subtype.ext heq
    exact hnot σ hσ (by rw [hsub, PatternPerm.sizeEquiv_ofPerm])

/-- Fixed-degree pattern-set avoidance $S_n(S)$ for $S \subseteq S_k$ (for all `k : ℕ`). -/
def avoidsPermFinset {k : ℕ} (n : ℕ) (S : Finset (Equiv.Perm (Fin k))) :
    Finset (Equiv.Perm (Fin n)) :=
  if hk : 0 < k then avoidsAllFinset n (S.image (PatternPerm.ofPerm hk))
  else if S.Nonempty then ∅ else Finset.univ

theorem avoidsPermFinset_def {k : ℕ} (n : ℕ) (S : Finset (Equiv.Perm (Fin k))) :
    avoidsPermFinset n S =
      if hk : 0 < k then avoidsAllFinset n (S.image (PatternPerm.ofPerm hk))
      else if S.Nonempty then ∅ else Finset.univ := rfl

@[simp, grind =] theorem avoidsPermFinset_eq_avoidsAllFinset {k : ℕ} (hk : 0 < k) (n : ℕ)
    (S : Finset (Equiv.Perm (Fin k))) :
    avoidsPermFinset n S = avoidsAllFinset n (S.image (PatternPerm.ofPerm hk)) := by
  rw [avoidsPermFinset_def, dite_eq_left hk]

@[simp, grind =] theorem mem_avoidsPermFinset {k n : ℕ} {S : Finset (Equiv.Perm (Fin k))}
    {π : Equiv.Perm (Fin n)} :
    π ∈ avoidsPermFinset n S ↔
      ∀ σ ∈ S, ¬ ∃ e : Fin k ↪o Fin n, IsOrderIsomorphic (fun i ↦ π (e i)) σ := by
  rw [avoidsPermFinset_def]; split_ifs with hk hne
  · rw [mem_avoidsAllFinset]
    have hiff : ∀ σ : Equiv.Perm (Fin k), π.AvoidsPattern (PatternPerm.ofPerm hk σ) ↔
        ¬ ∃ e : Fin k ↪o Fin n, IsOrderIsomorphic (fun i ↦ π (e i)) σ := fun _ ↦ by
      rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]; rfl
    exact ⟨fun h σ hσ ↦ (hiff σ).mp (h _ (Finset.mem_image_of_mem _ hσ)),
      fun h _ hτ ↦ by obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ; exact (hiff σ).mpr (h σ hσ)⟩
  · obtain ⟨rfl⟩ : k = 0 := by omega
    obtain ⟨σ₀, hσ₀⟩ := hne; simp only [Finset.notMem_empty, false_iff, not_forall]
    exact ⟨σ₀, hσ₀, fun hnot ↦ hnot ⟨OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ i.elim0,
      fun i ↦ i.elim0⟩⟩
  · obtain ⟨rfl⟩ : k = 0 := by omega
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Avoiding a subset `S` of `S_k` inside `S_k` itself yields `S_k \ S`. -/
@[grind =] theorem avoidsPermFinset_self {k : ℕ} (hk : 0 < k)
    (S : Finset (Equiv.Perm (Fin k))) : avoidsPermFinset k S = Finset.univ \ S := by
  have hsz : ∀ σ ∈ S.image (PatternPerm.ofPerm hk), σ.size = k := fun σ hσ ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hσ; rfl
  rw [avoidsPermFinset_eq_avoidsAllFinset hk, avoidsAllFinset_eq_sdiff_of_forall_size_eq hk hsz]
  congr 1; ext π; rw [Finset.mem_image]
  exact ⟨fun ⟨⟨_, hσ⟩, _, h⟩ ↦ by
      obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hσ; simpa [← h] using hμ,
    fun hπ ↦ ⟨⟨PatternPerm.ofPerm hk π, Finset.mem_image_of_mem _ hπ⟩, Finset.mem_attach _ _,
      PatternPerm.sizeEquiv_ofPerm hk π⟩⟩

/-- Transfer sign-balance from a 2-pattern `avoidsAllFinset` to a 2-element `avoidsPermFinset`. -/
theorem isSignBalanced_avoidsPermFinset_pair {k n : ℕ} (hk : 0 < k) (a b : Equiv.Perm (Fin k))
    {σ₁ σ₂ : PatternPerm} (h₁ : PatternPerm.ofPerm hk a = σ₁) (h₂ : PatternPerm.ofPerm hk b = σ₂)
    (h : IsSignBalanced (avoidsAllFinset n {σ₁, σ₂})) :
    IsSignBalanced (avoidsPermFinset n ({a, b} : Finset (Equiv.Perm (Fin k)))) := by
  rw [avoidsPermFinset_eq_avoidsAllFinset hk, show ({a, b} : Finset _).image
    (PatternPerm.ofPerm hk) = {σ₁, σ₂} by ext y; simp [h₁, h₂]]; exact h

/-- The set $S_n(R)$ of permutations in $S_n$ avoiding every pattern in `R : Set PatternPerm`. -/
def avoidsAllSet (n : ℕ) (R : Set PatternPerm) : Set (Equiv.Perm (Fin n)) :=
  {π | ∀ σ ∈ R, π.AvoidsPattern σ}

theorem avoidsAllSet_def (n : ℕ) (R : Set PatternPerm) :
    avoidsAllSet n R = {π | ∀ σ ∈ R, π.AvoidsPattern σ} := rfl

@[simp, grind =] theorem mem_avoidsAllSet {n : ℕ} {R : Set PatternPerm} {π : Equiv.Perm (Fin n)} :
    π ∈ avoidsAllSet n R ↔ ∀ σ ∈ R, π.AvoidsPattern σ := Iff.rfl

/-- `Finset` version of $S_n(R)$ for an arbitrary `R : Set PatternPerm`. -/
noncomputable def avoidsSetFinset (n : ℕ) (R : Set PatternPerm) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter fun π ↦ ∀ σ ∈ R, π.AvoidsPattern σ

@[simp, grind =] theorem mem_avoidsSetFinset {n : ℕ} {R : Set PatternPerm}
    {π : Equiv.Perm (Fin n)} : π ∈ avoidsSetFinset n R ↔ ∀ σ ∈ R, π.AvoidsPattern σ := by
  classical change π ∈ Finset.univ.filter (fun μ ↦ ∀ σ ∈ R, μ.AvoidsPattern σ) ↔ _; simp

@[simp, grind =] theorem coe_avoidsSetFinset (n : ℕ) (R : Set PatternPerm) :
    (avoidsSetFinset n R : Set (Equiv.Perm (Fin n))) = avoidsAllSet n R := by ext π; simp

@[simp, grind =] theorem avoidsSetFinset_coe (n : ℕ) (R : Finset PatternPerm) :
    avoidsSetFinset n (R : Set PatternPerm) = avoidsAllFinset n R := by ext π; simp

/-- The permutation `24153` in $S_5$ (`0 ↦ 1, 1 ↦ 3, 2 ↦ 0, 3 ↦ 4, 4 ↦ 2`). -/
def perm24153 : PatternPerm :=
  PatternPerm.ofList [2, 4, 1, 5, 3] (by decide) (by decide) (by decide)

/-- The permutation `53412` in $S_5$ (`0 ↦ 4, 1 ↦ 2, 2 ↦ 3, 3 ↦ 0, 4 ↦ 1`). -/
def perm53412 : PatternPerm :=
  PatternPerm.ofList [5, 3, 4, 1, 2] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm24153 : perm24153.size = 5 := rfl
@[simp, grind =] theorem size_perm53412 : perm53412.size = 5 := rfl

/-- `132 ≤ 24153`. -/
theorem perm132_le_perm24153 : PatternPerm.perm132 ≤ perm24153 := by decide

/-- In `24153`, the 0-indexed positions `(0, 3, 4)` carry 1-indexed values `(2, 5, 3)`, forming an
occurrence of `132`. -/
theorem perm24153_occurrence_perm132 :
    let i₀ : Fin perm24153.size := ⟨0, by decide⟩
    let i₁ : Fin perm24153.size := ⟨3, by decide⟩
    let i₂ : Fin perm24153.size := ⟨4, by decide⟩
    (perm24153.perm i₀).val + 1 = 2 ∧ (perm24153.perm i₁).val + 1 = 5 ∧
      (perm24153.perm i₂).val + 1 = 3 ∧
      perm24153.perm i₀ < perm24153.perm i₂ ∧ perm24153.perm i₂ < perm24153.perm i₁ := by decide

/-- `53412` avoids `132`. -/
theorem perm53412_avoids_perm132 : perm53412.Avoids PatternPerm.perm132 := by decide

end MultiPatternAvoidance

/-! ### 4. Direct Sum, Skew Sum, and Dihedral Operations -/

section SumsAndDihedral

/-- The direct sum $\sigma \oplus \pi \in S_{l+m}$ of $\sigma \in S_l$ and $\pi \in S_m$. -/
def permDirectSum {l m : ℕ} (σ : Equiv.Perm (Fin l)) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (l + m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ π).trans finSumFinEquiv)

theorem permDirectSum_def {l m : ℕ} (σ : Equiv.Perm (Fin l)) (π : Equiv.Perm (Fin m)) :
    permDirectSum σ π =
      finSumFinEquiv.symm.trans ((Equiv.sumCongr σ π).trans finSumFinEquiv) := rfl

@[simp, grind =] theorem permDirectSum_castAdd {l m : ℕ} (σ : Equiv.Perm (Fin l))
    (π : Equiv.Perm (Fin m)) (i : Fin l) :
    permDirectSum σ π (Fin.castAdd m i) = Fin.castAdd m (σ i) := by
  change finSumFinEquiv (Equiv.sumCongr σ π (finSumFinEquiv.symm (Fin.castAdd m i))) = _
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; rfl

@[simp, grind =] theorem permDirectSum_natAdd {l m : ℕ} (σ : Equiv.Perm (Fin l))
    (π : Equiv.Perm (Fin m)) (j : Fin m) :
    permDirectSum σ π (Fin.natAdd l j) = Fin.natAdd l (π j) := by
  change finSumFinEquiv (Equiv.sumCongr σ π (finSumFinEquiv.symm (Fin.natAdd l j))) = _
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; rfl

/-- Piecewise 0-indexed value formula for `permDirectSum σ π`. -/
theorem val_permDirectSum {l m : ℕ} (σ : Equiv.Perm (Fin l)) (π : Equiv.Perm (Fin m))
    (x : Fin (l + m)) :
    (permDirectSum σ π x).val =
      if h : x.val < l then (σ ⟨x.val, h⟩).val else l + (π ⟨x.val - l, by omega⟩).val := by
  split_ifs with h
  · exact congrArg Fin.val ((congrArg (permDirectSum σ π)
      (Fin.ext rfl : x = Fin.castAdd m ⟨x.val, h⟩)).trans (permDirectSum_castAdd σ π _))
  · exact congrArg Fin.val ((congrArg (permDirectSum σ π)
      (Fin.ext (by simp; omega) : x = Fin.natAdd l ⟨x.val - l, by omega⟩)).trans
      (permDirectSum_natAdd σ π _))

/-- Joint injectivity of `permDirectSum` in `(σ, π)`. -/
theorem permDirectSum_injective {l m : ℕ} : Function.Injective2 (@permDirectSum l m) := by
  intro σ₁ σ₂ π₁ π₂ h
  refine ⟨?_, ?_⟩
  · ext i
    have hi := congrArg Fin.val (DFunLike.congr_fun h (Fin.castAdd m i))
    simpa [permDirectSum_castAdd] using hi
  · ext j
    have hj := congrArg Fin.val (DFunLike.congr_fun h (Fin.natAdd l j))
    simp only [permDirectSum_natAdd, Fin.val_natAdd] at hj; omega

@[simp, grind =] theorem ofPerm_directSum {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    (σ : Equiv.Perm (Fin l)) (π : Equiv.Perm (Fin m)) :
    (PatternPerm.ofPerm hl σ).directSum (PatternPerm.ofPerm hm π) =
      PatternPerm.ofPerm (Nat.add_pos_left hl m) (permDirectSum σ π) :=
  PatternPerm.eq_of_size_eq rfl fun x ↦
    (PatternPerm.val_perm_directSum (PatternPerm.ofPerm hl σ) (PatternPerm.ofPerm hm π) x).trans
      (val_permDirectSum σ π x).symm

/-- The skew sum $\sigma \ominus \pi \in S_{l+m}$ of $\sigma \in S_l$ and $\pi \in S_m$. -/
def permSkewSum {l m : ℕ} (σ : Equiv.Perm (Fin l)) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (l + m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ π).trans
    ((Equiv.sumComm (Fin l) (Fin m)).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm m l)))))

theorem permSkewSum_def {l m : ℕ} (σ : Equiv.Perm (Fin l)) (π : Equiv.Perm (Fin m)) :
    permSkewSum σ π =
      finSumFinEquiv.symm.trans ((Equiv.sumCongr σ π).trans
        ((Equiv.sumComm (Fin l) (Fin m)).trans
          (finSumFinEquiv.trans (finCongr (Nat.add_comm m l))))) := rfl

@[simp, grind =] theorem permSkewSum_castAdd {l m : ℕ} (σ : Equiv.Perm (Fin l))
    (π : Equiv.Perm (Fin m)) (i : Fin l) :
    permSkewSum σ π (Fin.castAdd m i) = Fin.addNat (σ i) m := by
  apply Fin.ext
  change (finCongr (Nat.add_comm m l) (finSumFinEquiv (Equiv.sumComm _ _
    (Equiv.sumCongr σ π (finSumFinEquiv.symm (Fin.castAdd m i)))))).val = (σ i).val + m
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; simp [Nat.add_comm]

@[simp, grind =] theorem permSkewSum_natAdd {l m : ℕ} (σ : Equiv.Perm (Fin l))
    (π : Equiv.Perm (Fin m)) (j : Fin m) :
    permSkewSum σ π (Fin.natAdd l j) = Fin.castLE (Nat.le_add_left m l) (π j) := by
  apply Fin.ext
  change (finCongr (Nat.add_comm m l) (finSumFinEquiv (Equiv.sumComm _ _
    (Equiv.sumCongr σ π (finSumFinEquiv.symm (Fin.natAdd l j)))))).val = (π j).val
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; simp

/-- Piecewise 0-indexed value formula for `permSkewSum σ π`. -/
theorem val_permSkewSum {l m : ℕ} (σ : Equiv.Perm (Fin l)) (π : Equiv.Perm (Fin m))
    (x : Fin (l + m)) :
    (permSkewSum σ π x).val =
      if h : x.val < l then (σ ⟨x.val, h⟩).val + m else (π ⟨x.val - l, by omega⟩).val := by
  split_ifs with h
  · exact (congrArg Fin.val ((congrArg (permSkewSum σ π)
      (Fin.ext rfl : x = Fin.castAdd m ⟨x.val, h⟩)).trans
      (permSkewSum_castAdd σ π _))).trans (Fin.val_addNat _ _)
  · exact (congrArg Fin.val ((congrArg (permSkewSum σ π)
      (Fin.ext (by simp; omega) : x = Fin.natAdd l ⟨x.val - l, by omega⟩)).trans
      (permSkewSum_natAdd σ π _))).trans (Fin.val_castLE _ _)

/-- Joint injectivity of `permSkewSum` in `(σ, π)`. -/
theorem permSkewSum_injective {l m : ℕ} : Function.Injective2 (@permSkewSum l m) := by
  intro σ₁ σ₂ π₁ π₂ h
  refine ⟨?_, ?_⟩
  · ext i
    have hi := congrArg Fin.val (DFunLike.congr_fun h (Fin.castAdd m i))
    simp only [permSkewSum_castAdd, Fin.val_addNat] at hi; omega
  · ext j
    have hj := congrArg Fin.val (DFunLike.congr_fun h (Fin.natAdd l j))
    simpa [permSkewSum_natAdd] using hj

@[simp, grind =] theorem ofPerm_skewSum {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    (σ : Equiv.Perm (Fin l)) (π : Equiv.Perm (Fin m)) :
    (PatternPerm.ofPerm hl σ).skewSum (PatternPerm.ofPerm hm π) =
      PatternPerm.ofPerm (Nat.add_pos_left hl m) (permSkewSum σ π) :=
  PatternPerm.eq_of_size_eq rfl fun x ↦
    (PatternPerm.val_perm_skewSum (PatternPerm.ofPerm hl σ) (PatternPerm.ofPerm hm π) x).trans
      (val_permSkewSum σ π x).symm

/-- The reversal $\overline{\sigma} \in S_n$ (`σ * Fin.revPerm`). -/
def permReverse {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := σ * Fin.revPerm
theorem permReverse_def {n : ℕ} (σ : Equiv.Perm (Fin n)) : permReverse σ = σ * Fin.revPerm := rfl
@[simp, grind =] theorem permReverse_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permReverse σ i = σ i.rev := rfl
@[simp, grind =] theorem permReverse_permReverse {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permReverse (permReverse σ) = σ := by ext i; simp

/-- Injectivity of `permReverse` on `Equiv.Perm (Fin n)`. -/
theorem permReverse_injective (n : ℕ) : Function.Injective (@permReverse n) :=
  Function.Involutive.injective permReverse_permReverse

/-- Reversal as an involutive equivalence on `Equiv.Perm (Fin n)`. -/
def permReverseEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun := permReverse; invFun := permReverse
  left_inv := permReverse_permReverse; right_inv := permReverse_permReverse
@[simp, grind =] theorem permReverseEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permReverseEquiv n σ = permReverse σ := rfl
@[simp, grind =] theorem permReverseEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permReverseEquiv n).symm σ = permReverse σ := rfl
@[simp, grind =] theorem ofPerm_permReverse {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    PatternPerm.ofPerm hn (permReverse σ) = (PatternPerm.ofPerm hn σ).reverse :=
  PatternPerm.eq_of_size_eq rfl fun _ ↦ rfl
@[simp, grind =] theorem perm_reverse_eq_permReverse (σ : PatternPerm) :
    σ.reverse.perm = permReverse σ.perm := by ext _; rfl

/-- The complement $\sigma^* \in S_n$ (`Fin.revPerm * σ`). -/
def permComplement {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm * σ
theorem permComplement_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permComplement σ = Fin.revPerm * σ := rfl
@[simp, grind =] theorem permComplement_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permComplement σ i = (σ i).rev := rfl
@[simp, grind =] theorem permComplement_permComplement {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permComplement (permComplement σ) = σ := by ext i; simp

/-- Injectivity of `permComplement` on `Equiv.Perm (Fin n)`. -/
theorem permComplement_injective (n : ℕ) : Function.Injective (@permComplement n) :=
  Function.Involutive.injective permComplement_permComplement

/-- Complement as an involutive equivalence on `Equiv.Perm (Fin n)`. -/
def permComplementEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun := permComplement; invFun := permComplement
  left_inv := permComplement_permComplement; right_inv := permComplement_permComplement
@[simp, grind =] theorem permComplementEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permComplementEquiv n σ = permComplement σ := rfl
@[simp, grind =] theorem permComplementEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permComplementEquiv n).symm σ = permComplement σ := rfl
@[simp, grind =] theorem ofPerm_permComplement {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    PatternPerm.ofPerm hn (permComplement σ) = (PatternPerm.ofPerm hn σ).complement :=
  PatternPerm.eq_of_size_eq rfl fun _ ↦ rfl
@[simp, grind =] theorem perm_complement_eq_permComplement (σ : PatternPerm) :
    σ.complement.perm = permComplement σ.perm := by ext _; rfl
@[grind =] theorem avoidsPattern_permReverse_iff {n : ℕ} (ω : Equiv.Perm (Fin n))
    (π : PatternPerm) : (permReverse ω).AvoidsPattern π ↔ ω.AvoidsPattern π.reverse :=
  Equiv.Perm.avoidsPattern_mul_revPerm_iff ω π
@[grind =] theorem avoidsPattern_permComplement_iff {n : ℕ} (ω : Equiv.Perm (Fin n))
    (π : PatternPerm) : (permComplement ω).AvoidsPattern π ↔ ω.AvoidsPattern π.complement :=
  Equiv.Perm.avoidsPattern_revPerm_mul_iff ω π

/-- The inverse pattern set $R^{-1}$ on `Finset PatternPerm`. -/
def patternFinsetInv (R : Finset PatternPerm) : Finset PatternPerm := R.image PatternPerm.inv
/-- The complement pattern set $R^*$ on `Finset PatternPerm`. -/
def patternFinsetComplement (R : Finset PatternPerm) : Finset PatternPerm :=
  R.image PatternPerm.complement
/-- The reversal pattern set $\overline{R}$ on `Finset PatternPerm`. -/
def patternFinsetReverse (R : Finset PatternPerm) : Finset PatternPerm :=
  R.image PatternPerm.reverse
theorem patternFinsetInv_def (R : Finset PatternPerm) :
    patternFinsetInv R = R.image PatternPerm.inv := rfl
theorem patternFinsetComplement_def (R : Finset PatternPerm) :
    patternFinsetComplement R = R.image PatternPerm.complement := rfl
theorem patternFinsetReverse_def (R : Finset PatternPerm) :
    patternFinsetReverse R = R.image PatternPerm.reverse := rfl

@[simp, grind =] theorem mem_patternFinsetInv {R : Finset PatternPerm} {σ : PatternPerm} :
    σ ∈ patternFinsetInv R ↔ σ.inv ∈ R := by
  simp only [patternFinsetInv, Finset.mem_image]
  exact ⟨fun ⟨_, hτ, h⟩ ↦ by simpa [← h] using hτ, fun h ↦ ⟨σ.inv, h, σ.inv_inv⟩⟩

@[simp, grind =] theorem mem_patternFinsetComplement {R : Finset PatternPerm} {σ : PatternPerm} :
    σ ∈ patternFinsetComplement R ↔ σ.complement ∈ R := by
  simp only [patternFinsetComplement, Finset.mem_image]
  exact ⟨fun ⟨_, hτ, h⟩ ↦ by simpa [← h] using hτ,
    fun h ↦ ⟨σ.complement, h, σ.complement_complement⟩⟩

@[simp, grind =] theorem mem_patternFinsetReverse {R : Finset PatternPerm} {σ : PatternPerm} :
    σ ∈ patternFinsetReverse R ↔ σ.reverse ∈ R := by
  simp only [patternFinsetReverse, Finset.mem_image]
  exact ⟨fun ⟨_, hτ, h⟩ ↦ by simpa [← h] using hτ, fun h ↦ ⟨σ.reverse, h, σ.reverse_reverse⟩⟩

@[simp, grind =] theorem patternFinsetInv_inv (R : Finset PatternPerm) :
    patternFinsetInv (patternFinsetInv R) = R := by ext σ; simp
@[simp, grind =] theorem patternFinsetComplement_complement (R : Finset PatternPerm) :
    patternFinsetComplement (patternFinsetComplement R) = R := by ext σ; simp
@[simp, grind =] theorem patternFinsetReverse_reverse (R : Finset PatternPerm) :
    patternFinsetReverse (patternFinsetReverse R) = R := by ext σ; simp

/-- Elementwise inverse $R^{-1}$ on `Set PatternPerm`. -/
def patternSetInv (R : Set PatternPerm) : Set PatternPerm := PatternPerm.inv '' R
/-- Elementwise complement $R^*$ on `Set PatternPerm`. -/
def patternSetComplement (R : Set PatternPerm) : Set PatternPerm := PatternPerm.complement '' R
/-- Elementwise reversal $\overline{R}$ on `Set PatternPerm`. -/
def patternSetReverse (R : Set PatternPerm) : Set PatternPerm := PatternPerm.reverse '' R

@[simp, grind =] theorem mem_patternSetInv {R : Set PatternPerm} {σ : PatternPerm} :
    σ ∈ patternSetInv R ↔ σ.inv ∈ R := by
  simp only [patternSetInv, Set.mem_image]
  exact ⟨fun ⟨_, hτ, h⟩ ↦ by simpa [← h] using hτ, fun h ↦ ⟨σ.inv, h, σ.inv_inv⟩⟩

@[simp, grind =] theorem mem_patternSetComplement {R : Set PatternPerm} {σ : PatternPerm} :
    σ ∈ patternSetComplement R ↔ σ.complement ∈ R := by
  simp only [patternSetComplement, Set.mem_image]
  exact ⟨fun ⟨_, hτ, h⟩ ↦ by simpa [← h] using hτ,
    fun h ↦ ⟨σ.complement, h, σ.complement_complement⟩⟩

@[simp, grind =] theorem mem_patternSetReverse {R : Set PatternPerm} {σ : PatternPerm} :
    σ ∈ patternSetReverse R ↔ σ.reverse ∈ R := by
  simp only [patternSetReverse, Set.mem_image]
  exact ⟨fun ⟨_, hτ, h⟩ ↦ by simpa [← h] using hτ, fun h ↦ ⟨σ.reverse, h, σ.reverse_reverse⟩⟩

/-- Elementwise inverse $A^{-1}$ on `Finset (Equiv.Perm (Fin n))`. -/
def permFinsetInv {n : ℕ} (A : Finset (Equiv.Perm (Fin n))) : Finset (Equiv.Perm (Fin n)) :=
  A.image (·⁻¹)
/-- Elementwise complement $A^*$ on `Finset (Equiv.Perm (Fin n))`. -/
def permFinsetComplement {n : ℕ} (A : Finset (Equiv.Perm (Fin n))) :
    Finset (Equiv.Perm (Fin n)) := A.image permComplement
/-- Elementwise reversal $\overline{A}$ on `Finset (Equiv.Perm (Fin n))`. -/
def permFinsetReverse {n : ℕ} (A : Finset (Equiv.Perm (Fin n))) :
    Finset (Equiv.Perm (Fin n)) := A.image permReverse

@[simp, grind =] theorem mem_permFinsetInv {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    {π : Equiv.Perm (Fin n)} : π ∈ permFinsetInv A ↔ π⁻¹ ∈ A := by
  simp only [permFinsetInv, Finset.mem_image]
  exact ⟨fun ⟨_, hμ, h⟩ ↦ by simpa [← h] using hμ, fun h ↦ ⟨π⁻¹, h, inv_inv π⟩⟩

@[simp, grind =] theorem mem_permFinsetComplement {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    {π : Equiv.Perm (Fin n)} : π ∈ permFinsetComplement A ↔ permComplement π ∈ A := by
  simp only [permFinsetComplement, Finset.mem_image]
  exact ⟨fun ⟨_, hμ, h⟩ ↦ by simpa [← h] using hμ,
    fun h ↦ ⟨permComplement π, h, permComplement_permComplement π⟩⟩

@[simp, grind =] theorem mem_permFinsetReverse {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    {π : Equiv.Perm (Fin n)} : π ∈ permFinsetReverse A ↔ permReverse π ∈ A := by
  simp only [permFinsetReverse, Finset.mem_image]
  exact ⟨fun ⟨_, hμ, h⟩ ↦ by simpa [← h] using hμ,
    fun h ↦ ⟨permReverse π, h, permReverse_permReverse π⟩⟩

end SumsAndDihedral

/-! ### 5. Section 2 Lemmas and Corollaries -/

section TranspositionParity

/-- Exchanging entries at two distinct positions `i ≠ j` of $\pi \in S_n$ negates its sign. -/
theorem sign_mul_swap {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    Equiv.Perm.sign (π * Equiv.swap i j) = -Equiv.Perm.sign π := by
  rw [map_mul, Equiv.Perm.sign_swap hij, mul_neg_one]

/-- Exchanging two distinct values `a ≠ b` in $\pi \in S_n$ negates its sign. -/
theorem sign_swap_mul {n : ℕ} (π : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    Equiv.Perm.sign (Equiv.swap a b * π) = -Equiv.Perm.sign π := by
  rw [map_mul, Equiv.Perm.sign_swap hab, neg_one_mul]

/-- Exchanging two distinct positions `i ≠ j` reverses parity (`Even ↔ Odd`). -/
theorem even_inversionCount_mul_swap_iff_odd {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i ≠ j) : Even (inversionCount (π * Equiv.swap i j)) ↔ Odd (inversionCount π) := by
  rw [even_inversionCount_iff_sign_eq_one, odd_inversionCount_iff_sign_eq_neg_one,
    sign_mul_swap π hij, neg_eq_iff_eq_neg]

/-- Exchanging two distinct positions `i ≠ j` reverses parity (`Odd ↔ Even`). -/
theorem odd_inversionCount_mul_swap_iff_even {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i ≠ j) : Odd (inversionCount (π * Equiv.swap i j)) ↔ Even (inversionCount π) := by
  rw [odd_inversionCount_iff_sign_eq_neg_one, even_inversionCount_iff_sign_eq_one,
    sign_mul_swap π hij, neg_inj]

/-- Exchanging two distinct values `a ≠ b` reverses parity (`Even ↔ Odd`). -/
theorem even_inversionCount_swap_mul_iff_odd {n : ℕ} (π : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : a ≠ b) : Even (inversionCount (Equiv.swap a b * π)) ↔ Odd (inversionCount π) := by
  rw [even_inversionCount_iff_sign_eq_one, odd_inversionCount_iff_sign_eq_neg_one,
    sign_swap_mul π hab, neg_eq_iff_eq_neg]

/-- Exchanging two distinct values `a ≠ b` reverses parity (`Odd ↔ Even`). -/
theorem odd_inversionCount_swap_mul_iff_even {n : ℕ} (π : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : a ≠ b) : Odd (inversionCount (Equiv.swap a b * π)) ↔ Even (inversionCount π) := by
  rw [odd_inversionCount_iff_sign_eq_neg_one, even_inversionCount_iff_sign_eq_one,
    sign_swap_mul π hab, neg_inj]

end TranspositionParity

section InsertMaxAndFibers

private lemma even_add_of_odd {a b : ℕ} (hb : Odd b) : Even (a + b) ↔ Odd a := by
  rcases hb with ⟨k, rfl⟩; rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨fun ⟨c, hc⟩ ↦ by omega, fun ⟨c, hc⟩ ↦ by omega⟩
  · exact ⟨fun _ ↦ ⟨m, rfl⟩, fun _ ↦ ⟨m + k + 1, by omega⟩⟩

/-- Inserting `Fin.last n` at 0-indexed position `i : Fin (n + 1)` into $\pi \in S_n$ increases
the inversion count by `n - i.val`. -/
@[simp, grind =] theorem inversionCount_insertMax {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : Fin (n + 1)) :
    inversionCount (Equiv.Perm.insertMax π i) = inversionCount π + (n - i.val) := by
  rw [inversionCount_def, Finset.card_univ_inversions_eq_comp_succAbove _ i]
  have hcomp : Finset.univ.inversions (Equiv.Perm.insertMax π i ∘ i.succAbove) =
      Finset.univ.inversions π := by ext p; simp [Finset.mem_inversions]
  have hleft : #{k : Fin (n + 1) |
      k < i ∧ Equiv.Perm.insertMax π i i < Equiv.Perm.insertMax π i k} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ ⟨_, hlt⟩; rw [Equiv.Perm.insertMax_apply_self] at hlt
    exact not_lt_of_ge (Fin.le_last _) hlt
  have hright : #{j : Fin (n + 1) |
      i < j ∧ Equiv.Perm.insertMax π i j < Equiv.Perm.insertMax π i i} = n - i.val := by
    have hf : (Finset.univ.filter fun j : Fin (n + 1) ↦
        i < j ∧ Equiv.Perm.insertMax π i j < Equiv.Perm.insertMax π i i) = Finset.Ioi i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi,
        and_iff_left_iff_imp]; intro hij; rw [Equiv.Perm.insertMax_apply_self]
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.ne'
      rw [Equiv.Perm.insertMax_apply_succAbove]; exact Fin.castSucc_lt_last _
    rw [hf, Fin.card_Ioi, Nat.add_sub_cancel]
  rw [hcomp, hleft, hright, add_zero, inversionCount_def]

/-- At `i = 0`, `insertMax π 0` places `Fin.last n` at position `0`. -/
theorem insertMax_zero_apply_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.insertMax π 0 0 = Fin.last n := Equiv.Perm.insertMax_apply_self π 0

/-- At `i = 0`, inserting the maximum at the front adds `n` inversions. -/
theorem inversionCount_insertMax_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    inversionCount (Equiv.Perm.insertMax π 0) = inversionCount π + n := by simp

/-- Sign formula for inserting the maximum element at 0-indexed position `i : Fin (n + 1)`. -/
theorem sign_insertMax {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    Equiv.Perm.sign (Equiv.Perm.insertMax π i) = (-1 : ℤˣ) ^ (n - i.val) * Equiv.Perm.sign π := by
  rw [sign_eq_neg_one_pow_inversionCount, sign_eq_neg_one_pow_inversionCount,
    inversionCount_insertMax, pow_add, mul_comm]

/-- When `n - i.val` is even, `insertMax π i` and `π` have the same evenness parity. -/
theorem even_inversionCount_insertMax_iff_of_even {n : ℕ} (π : Equiv.Perm (Fin n))
    {i : Fin (n + 1)} (hi : Even (n - i.val)) :
    Even (inversionCount (Equiv.Perm.insertMax π i)) ↔ Even (inversionCount π) := by
  rw [inversionCount_insertMax, Nat.even_add]
  exact ⟨fun h ↦ h.mpr hi, fun h ↦ ⟨fun _ ↦ hi, fun _ ↦ h⟩⟩

/-- When `n - i.val` is even, `insertMax π i` and `π` have the same oddness parity. -/
theorem odd_inversionCount_insertMax_iff_of_even {n : ℕ} (π : Equiv.Perm (Fin n))
    {i : Fin (n + 1)} (hi : Even (n - i.val)) :
    Odd (inversionCount (Equiv.Perm.insertMax π i)) ↔ Odd (inversionCount π) := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd,
    even_inversionCount_insertMax_iff_of_even π hi]

/-- When `n - i.val` is odd, `insertMax π i` is even iff `π` is odd. -/
theorem even_inversionCount_insertMax_iff_of_odd {n : ℕ} (π : Equiv.Perm (Fin n))
    {i : Fin (n + 1)} (hi : Odd (n - i.val)) :
    Even (inversionCount (Equiv.Perm.insertMax π i)) ↔ Odd (inversionCount π) := by
  rw [inversionCount_insertMax]; exact even_add_of_odd hi

/-- When `n - i.val` is odd, `insertMax π i` is odd iff `π` is even. -/
theorem odd_inversionCount_insertMax_iff_of_odd {n : ℕ} (π : Equiv.Perm (Fin n))
    {i : Fin (n + 1)} (hi : Odd (n - i.val)) :
    Odd (inversionCount (Equiv.Perm.insertMax π i)) ↔ Even (inversionCount π) := by
  rw [← Nat.not_even_iff_odd, even_inversionCount_insertMax_iff_of_odd π hi, Nat.not_odd_iff_even]

/-- Injectivity of `insertMax · i` on `Equiv.Perm (Fin n)`. -/
theorem insertMax_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (fun π : Equiv.Perm (Fin n) ↦ Equiv.Perm.insertMax π i) :=
  fun _ _ h ↦ by simpa using congrArg Equiv.Perm.deleteMax h

/-- Mapping a finite set $A \subseteq S_n$ by `insertMax · i` preserves sign-balance. -/
@[simp] theorem isSignBalanced_image_insertMax_iff {n : ℕ} (i : Fin (n + 1))
    (A : Finset (Equiv.Perm (Fin n))) :
    IsSignBalanced (A.image fun π ↦ Equiv.Perm.insertMax π i) ↔ IsSignBalanced A :=
  isSignBalanced_image_iff_of_sign_mul ((-1 : ℤˣ) ^ (n - i.val))
    (insertMax_injective i).injOn (fun π _ ↦ sign_insertMax π i)

/-- Inserting the maximum at position `0` coincides with `1 ⊖ π` up to `Fin (1 + n) ≃ Fin (n + 1)`.
-/
theorem insertMax_zero_eq_permSkewSum {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.insertMax π 0 =
      Equiv.permCongr (finCongr (Nat.one_add n)) (permSkewSum (1 : Equiv.Perm (Fin 1)) π) := by
  ext x; refine Fin.succAboveCases 0 ?_ (fun k ↦ ?_) x
  · rw [Equiv.Perm.insertMax_apply_self, Equiv.permCongr_apply]
    rw [show (finCongr (Nat.one_add n)).symm 0 = Fin.castAdd n (0 : Fin 1) from Fin.ext rfl,
      permSkewSum_castAdd]; simp
  · rw [Equiv.Perm.insertMax_apply_succAbove, Fin.zero_succAbove, Equiv.permCongr_apply]
    rw [show (finCongr (Nat.one_add n)).symm k.succ = Fin.natAdd 1 k from
      Fin.ext (by simp [Nat.add_comm]), permSkewSum_natAdd]; simp

/-- Inserting the maximum at `Fin.last n` coincides with `π ⊕ 1`. -/
theorem insertMax_last_eq_permDirectSum {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.insertMax π (Fin.last n) = permDirectSum π (1 : Equiv.Perm (Fin 1)) := by
  ext x; refine Fin.succAboveCases (Fin.last n) ?_ (fun k ↦ ?_) x
  · rw [Equiv.Perm.insertMax_apply_self,
      show Fin.last n = Fin.natAdd n (0 : Fin 1) from Fin.ext rfl, permDirectSum_natAdd]; rfl
  · rw [Equiv.Perm.insertMax_apply_succAbove, Fin.succAbove_last,
      show k.castSucc = Fin.castAdd 1 k from Fin.ext rfl, permDirectSum_castAdd]; rfl

/-- The fiber $X^{(i)} = \{\pi \in S \mid \pi(i) = \mathrm{last}\}$ of permutations in `S`
attaining the maximum value at index `i`. -/
def fiberMaxPos {n : ℕ} (S : Finset (Equiv.Perm (Fin (n + 1)))) (i : Fin (n + 1)) :
    Finset (Equiv.Perm (Fin (n + 1))) := S.filter fun π ↦ π i = Fin.last n

theorem fiberMaxPos_def {n : ℕ} (S : Finset (Equiv.Perm (Fin (n + 1)))) (i : Fin (n + 1)) :
    fiberMaxPos S i = S.filter fun π ↦ π i = Fin.last n := rfl

@[simp, grind =] theorem mem_fiberMaxPos {n : ℕ} {S : Finset (Equiv.Perm (Fin (n + 1)))}
    {i : Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} :
    π ∈ fiberMaxPos S i ↔ π ∈ S ∧ π i = Fin.last n := Finset.mem_filter

/-- Every subset $S \subseteq S_{n+1}$ is the union of its fibers `fiberMaxPos S i`. -/
theorem biUnion_fiberMaxPos {n : ℕ} (S : Finset (Equiv.Perm (Fin (n + 1)))) :
    Finset.univ.biUnion (fiberMaxPos S) = S := by
  ext π; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_fiberMaxPos]
  exact ⟨fun ⟨_, hS, _⟩ ↦ hS, fun hS ↦ ⟨π.symm (Fin.last n), hS, π.apply_symm_apply _⟩⟩

/-- The fibers `fiberMaxPos S i` are pairwise disjoint across `i : Fin (n + 1)`. -/
theorem pairwiseDisjoint_fiberMaxPos {n : ℕ} (S : Finset (Equiv.Perm (Fin (n + 1)))) :
    (Set.univ : Set (Fin (n + 1))).PairwiseDisjoint (fiberMaxPos S) :=
  fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun π hi hj ↦
    hij (π.injective ((mem_fiberMaxPos.mp hi).2.trans (mem_fiberMaxPos.mp hj).2.symm))

/-- If every maximum-position fiber `fiberMaxPos S i` is sign-balanced, then `S` is sign-balanced.
-/
theorem isSignBalanced_of_forall_fiberMaxPos {n : ℕ} {S : Finset (Equiv.Perm (Fin (n + 1)))}
    (h : ∀ i : Fin (n + 1), IsSignBalanced (fiberMaxPos S i)) : IsSignBalanced S := by
  rw [← biUnion_fiberMaxPos S]
  exact isSignBalanced_biUnion (by simpa using pairwiseDisjoint_fiberMaxPos S) fun i _ ↦ h i

/-- When `insertMax π i ∈ S ↔ π ∈ A`, `fiberMaxPos S i` equals `A.image (insertMax · i)`. -/
theorem fiberMaxPos_eq_image_insertMax {n : ℕ} {S : Finset (Equiv.Perm (Fin (n + 1)))}
    {i : Fin (n + 1)} {A : Finset (Equiv.Perm (Fin n))}
    (hiff : ∀ π : Equiv.Perm (Fin n), Equiv.Perm.insertMax π i ∈ S ↔ π ∈ A) :
    fiberMaxPos S i = A.image (fun π ↦ Equiv.Perm.insertMax π i) := by
  ext μ; simp only [mem_fiberMaxPos, Finset.mem_image]
  refine ⟨fun ⟨hμS, hμi⟩ ↦ ?_, fun ⟨π, hπA, hμ⟩ ↦ hμ ▸ ⟨(hiff π).mpr hπA,
    Equiv.Perm.insertMax_apply_self π i⟩⟩
  have hins : Equiv.Perm.insertMax (Equiv.Perm.deleteMax μ) i = μ := by
    simpa [μ.symm_apply_eq.mpr hμi.symm] using Equiv.Perm.insertMax_deleteMax μ
  exact ⟨Equiv.Perm.deleteMax μ, (hiff _).mp (hins.symm ▸ hμS), hins⟩

end InsertMaxAndFibers

section DihedralAvoidanceAndSignBalance

/-- Complement commutes with multi-pattern avoidance on `Finset`: $S_n(R^*) = S_n(R)^*$. -/
theorem avoidsAllFinset_complement (n : ℕ) (R : Finset PatternPerm) :
    avoidsAllFinset n (patternFinsetComplement R) =
      (avoidsAllFinset n R).image permComplement := by
  ext π; simp only [mem_avoidsAllFinset, mem_patternFinsetComplement, Finset.mem_image]
  refine ⟨fun h ↦ ⟨permComplement π, fun σ hσ ↦ ?_, permComplement_permComplement π⟩,
    fun ⟨μ, hμ, hπ⟩ σ hσ ↦ hπ ▸ (avoidsPattern_permComplement_iff μ σ).mpr (hμ σ.complement hσ)⟩
  rw [avoidsPattern_permComplement_iff]; exact h σ.complement (by simpa using hσ)

/-- Reversal commutes with multi-pattern avoidance on `Finset`:
$S_n(\overline{R}) = \overline{S_n(R)}$. -/
theorem avoidsAllFinset_reverse (n : ℕ) (R : Finset PatternPerm) :
    avoidsAllFinset n (patternFinsetReverse R) =
      (avoidsAllFinset n R).image permReverse := by
  ext π; simp only [mem_avoidsAllFinset, mem_patternFinsetReverse, Finset.mem_image]
  refine ⟨fun h ↦ ⟨permReverse π, fun σ hσ ↦ ?_, permReverse_permReverse π⟩,
    fun ⟨μ, hμ, hπ⟩ σ hσ ↦ hπ ▸ (avoidsPattern_permReverse_iff μ σ).mpr (hμ σ.reverse hσ)⟩
  rw [avoidsPattern_permReverse_iff]; exact h σ.reverse (by simpa using hσ)

/-- Group inversion commutes with multi-pattern avoidance on `Finset`:
$S_n(R^{-1}) = S_n(R)^{-1}$. -/
theorem avoidsAllFinset_inv (n : ℕ) (R : Finset PatternPerm) :
    avoidsAllFinset n (patternFinsetInv R) = (avoidsAllFinset n R).image (·⁻¹) := by
  ext π; simp only [mem_avoidsAllFinset, mem_patternFinsetInv, Finset.mem_image]
  refine ⟨fun h ↦ ⟨π⁻¹, fun σ hσ ↦ ?_, inv_inv π⟩,
    fun ⟨μ, hμ, hπ⟩ σ hσ ↦ hπ ▸ (Equiv.Perm.avoidsPattern_inv_iff μ σ).mpr (hμ σ.inv hσ)⟩
  rw [Equiv.Perm.avoidsPattern_inv_iff]; exact h σ.inv (by simpa using hσ)

/-- `Set`-level complement identity $S_n(R^*) = S_n(R)^*$. -/
theorem avoidsAllSet_complement (n : ℕ) (R : Set PatternPerm) :
    avoidsAllSet n (patternSetComplement R) = permComplement '' avoidsAllSet n R := by
  ext π; simp only [mem_avoidsAllSet, mem_patternSetComplement, Set.mem_image]
  refine ⟨fun h ↦ ⟨permComplement π, fun σ hσ ↦ ?_, permComplement_permComplement π⟩,
    fun ⟨μ, hμ, hπ⟩ σ hσ ↦ hπ ▸ (avoidsPattern_permComplement_iff μ σ).mpr (hμ σ.complement hσ)⟩
  rw [avoidsPattern_permComplement_iff]; exact h σ.complement (by simpa using hσ)

/-- `Set`-level reversal identity $S_n(\overline{R}) = \overline{S_n(R)}$. -/
theorem avoidsAllSet_reverse (n : ℕ) (R : Set PatternPerm) :
    avoidsAllSet n (patternSetReverse R) = permReverse '' avoidsAllSet n R := by
  ext π; simp only [mem_avoidsAllSet, mem_patternSetReverse, Set.mem_image]
  refine ⟨fun h ↦ ⟨permReverse π, fun σ hσ ↦ ?_, permReverse_permReverse π⟩,
    fun ⟨μ, hμ, hπ⟩ σ hσ ↦ hπ ▸ (avoidsPattern_permReverse_iff μ σ).mpr (hμ σ.reverse hσ)⟩
  rw [avoidsPattern_permReverse_iff]; exact h σ.reverse (by simpa using hσ)

/-- `Set`-level inverse identity $S_n(R^{-1}) = S_n(R)^{-1}$. -/
theorem avoidsAllSet_inv (n : ℕ) (R : Set PatternPerm) :
    avoidsAllSet n (patternSetInv R) = (·⁻¹) '' avoidsAllSet n R := by
  ext π; simp only [mem_avoidsAllSet, mem_patternSetInv, Set.mem_image]
  refine ⟨fun h ↦ ⟨π⁻¹, fun σ hσ ↦ ?_, inv_inv π⟩,
    fun ⟨μ, hμ, hπ⟩ σ hσ ↦ hπ ▸ (Equiv.Perm.avoidsPattern_inv_iff μ σ).mpr (hμ σ.inv hσ)⟩
  rw [Equiv.Perm.avoidsPattern_inv_iff]; exact h σ.inv (by simpa using hσ)

/-- `Finset`-valued avoidance identity $S_n(R^*) = S_n(R)^*$ for `R : Set PatternPerm`. -/
theorem avoidsSetFinset_complement (n : ℕ) (R : Set PatternPerm) :
    avoidsSetFinset n (patternSetComplement R) = (avoidsSetFinset n R).image permComplement := by
  rw [← Finset.coe_inj, Finset.coe_image, coe_avoidsSetFinset, coe_avoidsSetFinset,
    avoidsAllSet_complement]

/-- `Finset`-valued avoidance identity $S_n(\overline{R}) = \overline{S_n(R)}$ for
`R : Set PatternPerm`. -/
theorem avoidsSetFinset_reverse (n : ℕ) (R : Set PatternPerm) :
    avoidsSetFinset n (patternSetReverse R) = (avoidsSetFinset n R).image permReverse := by
  rw [← Finset.coe_inj, Finset.coe_image, coe_avoidsSetFinset, coe_avoidsSetFinset,
    avoidsAllSet_reverse]

/-- `Finset`-valued avoidance identity $S_n(R^{-1}) = S_n(R)^{-1}$ for `R : Set PatternPerm`. -/
theorem avoidsSetFinset_inv (n : ℕ) (R : Set PatternPerm) :
    avoidsSetFinset n (patternSetInv R) = (avoidsSetFinset n R).image (·⁻¹) := by
  rw [← Finset.coe_inj, Finset.coe_image, coe_avoidsSetFinset, coe_avoidsSetFinset,
    avoidsAllSet_inv]

/-- The inversion count of the complement $\sigma^*$ equals $\theta(\sigma)$. -/
@[simp, grind =] theorem inversionCount_permComplement {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    inversionCount (permComplement σ) = noninversionCount σ := by
  rw [inversionCount_eq_card_filter, noninversionCount_def]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by simp)

/-- The inversion count of the reversal $\overline{\sigma}$ equals $\theta(\sigma)$. -/
@[simp, grind =] theorem inversionCount_permReverse {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    inversionCount (permReverse σ) = noninversionCount σ := by
  rw [inversionCount_eq_card_filter, noninversionCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.2.rev, p.1.rev))
    (fun p hp ↦ by
      obtain ⟨_, hlt, hgt⟩ := Finset.mem_filter.mp hp; simp only [permReverse_apply] at hgt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hlt, hgt⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Fin.rev_injective (Prod.mk.inj h).2)
      (Fin.rev_injective (Prod.mk.inj h).1))
    (fun q hq ↦ ⟨(q.2.rev, q.1.rev), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hq).2.1,
      by simpa [permReverse_apply] using (Finset.mem_filter.mp hq).2.2⟩, by simp⟩)

/-- Sign of the complement: $\mathrm{sign}(\sigma^*) = (-1)^{\binom{n}{2}} \mathrm{sign}(\sigma)$.
-/
theorem sign_permComplement {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (permComplement σ) = (-1 : ℤˣ) ^ n.choose 2 * Equiv.Perm.sign σ := by
  rw [permComplement_def, map_mul, Fin.sign_revPerm]

/-- Sign of the reversal:
$\mathrm{sign}(\overline{\sigma}) = (-1)^{\binom{n}{2}} \mathrm{sign}(\sigma)$. -/
theorem sign_permReverse {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (permReverse σ) = (-1 : ℤˣ) ^ n.choose 2 * Equiv.Perm.sign σ := by
  rw [permReverse_def, map_mul, Fin.sign_revPerm, mul_comm]

/-- When $\binom{n}{2}$ is even, $\sigma^*$ and $\sigma$ have the same parity. -/
theorem even_inversionCount_permComplement_iff_of_even {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hn : Even (n.choose 2)) :
    Even (inversionCount (permComplement σ)) ↔ Even (inversionCount σ) := by
  rw [even_inversionCount_iff_sign_eq_one, even_inversionCount_iff_sign_eq_one,
    sign_permComplement, hn.neg_one_pow, one_mul]

/-- When $\binom{n}{2}$ is even, $\overline{\sigma}$ and $\sigma$ have the same parity. -/
theorem even_inversionCount_permReverse_iff_of_even {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hn : Even (n.choose 2)) :
    Even (inversionCount (permReverse σ)) ↔ Even (inversionCount σ) := by
  rw [even_inversionCount_iff_sign_eq_one, even_inversionCount_iff_sign_eq_one,
    sign_permReverse, hn.neg_one_pow, one_mul]

/-- When $\binom{n}{2}$ is odd, $\sigma^*$ has parity opposite to $\sigma$. -/
theorem even_inversionCount_permComplement_iff_of_odd {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hn : Odd (n.choose 2)) :
    Even (inversionCount (permComplement σ)) ↔ Odd (inversionCount σ) := by
  rw [even_inversionCount_iff_sign_eq_one, odd_inversionCount_iff_sign_eq_neg_one,
    sign_permComplement, hn.neg_one_pow, neg_one_mul, neg_eq_iff_eq_neg]

/-- When $\binom{n}{2}$ is odd, $\overline{\sigma}$ has parity opposite to $\sigma$. -/
theorem even_inversionCount_permReverse_iff_of_odd {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hn : Odd (n.choose 2)) :
    Even (inversionCount (permReverse σ)) ↔ Odd (inversionCount σ) := by
  rw [even_inversionCount_iff_sign_eq_one, odd_inversionCount_iff_sign_eq_neg_one,
    sign_permReverse, hn.neg_one_pow, neg_one_mul, neg_eq_iff_eq_neg]

/-- When $\binom{n}{2}$ is not even, both $\sigma^*$ and $\overline{\sigma}$ flip parity. -/
theorem even_inversionCount_permComplement_and_permReverse_of_not_even {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (hn : ¬ Even (n.choose 2)) :
    (Even (inversionCount (permComplement σ)) ↔ Odd (inversionCount σ)) ∧
      (Even (inversionCount (permReverse σ)) ↔ Odd (inversionCount σ)) :=
  have hodd := Nat.not_even_iff_odd.mp hn
  ⟨even_inversionCount_permComplement_iff_of_odd σ hodd,
    even_inversionCount_permReverse_iff_of_odd σ hodd⟩

@[simp, grind =] theorem isSignBalanced_permFinsetComplement_iff {n : ℕ}
    (A : Finset (Equiv.Perm (Fin n))) :
    IsSignBalanced (permFinsetComplement A) ↔ IsSignBalanced A :=
  isSignBalanced_image_iff_of_sign_mul ((-1 : ℤˣ) ^ n.choose 2)
    (permComplement_injective n).injOn (fun σ _ ↦ sign_permComplement σ)

@[simp, grind =] theorem isSignBalanced_permFinsetReverse_iff {n : ℕ}
    (A : Finset (Equiv.Perm (Fin n))) :
    IsSignBalanced (permFinsetReverse A) ↔ IsSignBalanced A :=
  isSignBalanced_image_iff_of_sign_mul ((-1 : ℤˣ) ^ n.choose 2)
    (permReverse_injective n).injOn (fun σ _ ↦ sign_permReverse σ)

@[simp, grind =] theorem isSignBalanced_permFinsetInv_iff {n : ℕ}
    (A : Finset (Equiv.Perm (Fin n))) :
    IsSignBalanced (permFinsetInv A) ↔ IsSignBalanced A :=
  isSignBalanced_image_iff_of_sign_mul 1 inv_injective.injOn (fun _ _ ↦ by simp)

/-- Equivalence of sign-balance for $S_n(R^*)$ and $S_n(R)$. -/
@[simp, grind =] theorem isSignBalanced_avoidsAllFinset_complement_iff (n : ℕ)
    (R : Finset PatternPerm) :
    IsSignBalanced (avoidsAllFinset n (patternFinsetComplement R)) ↔
      IsSignBalanced (avoidsAllFinset n R) := by
  rw [avoidsAllFinset_complement]
  exact isSignBalanced_permFinsetComplement_iff (avoidsAllFinset n R)

/-- Equivalence of sign-balance for $S_n(\overline{R})$ and $S_n(R)$. -/
@[simp, grind =] theorem isSignBalanced_avoidsAllFinset_reverse_iff (n : ℕ)
    (R : Finset PatternPerm) :
    IsSignBalanced (avoidsAllFinset n (patternFinsetReverse R)) ↔
      IsSignBalanced (avoidsAllFinset n R) := by
  rw [avoidsAllFinset_reverse]; exact isSignBalanced_permFinsetReverse_iff (avoidsAllFinset n R)

/-- Equivalence of sign-balance for $S_n(R^{-1})$ and $S_n(R)$. -/
@[simp, grind =] theorem isSignBalanced_avoidsAllFinset_inv_iff (n : ℕ)
    (R : Finset PatternPerm) :
    IsSignBalanced (avoidsAllFinset n (patternFinsetInv R)) ↔
      IsSignBalanced (avoidsAllFinset n R) := by
  rw [avoidsAllFinset_inv]; exact isSignBalanced_permFinsetInv_iff (avoidsAllFinset n R)

/-- If $S_n(R)$ is sign-balanced, then $S_n(R^*)$ is sign-balanced. -/
theorem IsSignBalanced.avoidsAllFinset_complement {n : ℕ} {R : Finset PatternPerm}
    (h : IsSignBalanced (avoidsAllFinset n R)) :
    IsSignBalanced (avoidsAllFinset n (patternFinsetComplement R)) :=
  (isSignBalanced_avoidsAllFinset_complement_iff n R).mpr h

/-- If $S_n(R)$ is sign-balanced, then $S_n(\overline{R})$ is sign-balanced. -/
theorem IsSignBalanced.avoidsAllFinset_reverse {n : ℕ} {R : Finset PatternPerm}
    (h : IsSignBalanced (avoidsAllFinset n R)) :
    IsSignBalanced (avoidsAllFinset n (patternFinsetReverse R)) :=
  (isSignBalanced_avoidsAllFinset_reverse_iff n R).mpr h

/-- If $S_n(R)$ is sign-balanced, then $S_n(R^{-1})$ is sign-balanced. -/
theorem IsSignBalanced.avoidsAllFinset_inv {n : ℕ} {R : Finset PatternPerm}
    (h : IsSignBalanced (avoidsAllFinset n R)) :
    IsSignBalanced (avoidsAllFinset n (patternFinsetInv R)) :=
  (isSignBalanced_avoidsAllFinset_inv_iff n R).mpr h

/-- For `R : Set PatternPerm`, if $S_n(R)$ is sign-balanced, then $S_n(R^*)$ is sign-balanced. -/
theorem IsSignBalanced.avoidsSetFinset_complement {n : ℕ} {R : Set PatternPerm}
    (h : IsSignBalanced (avoidsSetFinset n R)) :
    IsSignBalanced (avoidsSetFinset n (patternSetComplement R)) := by
  rw [_root_.Papers.arxiv_2306_00033.avoidsSetFinset_complement]
  exact (isSignBalanced_permFinsetComplement_iff (avoidsSetFinset n R)).mpr h

/-- For `R : Set PatternPerm`, if $S_n(R)$ is sign-balanced, then $S_n(\overline{R})$ is
sign-balanced. -/
theorem IsSignBalanced.avoidsSetFinset_reverse {n : ℕ} {R : Set PatternPerm}
    (h : IsSignBalanced (avoidsSetFinset n R)) :
    IsSignBalanced (avoidsSetFinset n (patternSetReverse R)) := by
  rw [_root_.Papers.arxiv_2306_00033.avoidsSetFinset_reverse]
  exact (isSignBalanced_permFinsetReverse_iff (avoidsSetFinset n R)).mpr h

/-- For `R : Set PatternPerm`, if $S_n(R)$ is sign-balanced, then $S_n(R^{-1})$ is sign-balanced.
-/
theorem IsSignBalanced.avoidsSetFinset_inv {n : ℕ} {R : Set PatternPerm}
    (h : IsSignBalanced (avoidsSetFinset n R)) :
    IsSignBalanced (avoidsSetFinset n (patternSetInv R)) := by
  rw [_root_.Papers.arxiv_2306_00033.avoidsSetFinset_inv]
  exact (isSignBalanced_permFinsetInv_iff (avoidsSetFinset n R)).mpr h

end DihedralAvoidanceAndSignBalance

section SumInversionAndParity

private lemma card_filter_inversions_right {l m : ℕ} {F : Equiv.Perm (Fin (l + m))}
    {π : Equiv.Perm (Fin m)}
    (hF : ∀ x y : Fin m, F (Fin.natAdd l y) < F (Fin.natAdd l x) ↔ π y < π x) :
    #{q ∈ {p : Fin (l + m) × Fin (l + m) | p.1 < p.2 ∧ F p.2 < F p.1} | ¬ q.1.val < l} =
      inversionCount π := by
  rw [inversionCount_eq_card_filter]; symm
  refine Finset.card_bij (fun p _ ↦ (Fin.natAdd l p.1, Fin.natAdd l p.2))
    (fun p hp ↦ by
      obtain ⟨_, hlt, hgt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Fin.natAdd_lt_natAdd_iff l).mpr hlt, (hF p.1 p.2).mpr hgt⟩, by simp⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Fin.natAdd_injective m l (Prod.mk.inj h).1)
      (Fin.natAdd_injective m l (Prod.mk.inj h).2))
    (fun q hq ↦ ?_)
  obtain ⟨hqS, hq1⟩ := Finset.mem_filter.mp hq
  obtain ⟨_, hlt, hgt⟩ := Finset.mem_filter.mp hqS
  have hge1 : l ≤ q.1.val := not_lt.mp hq1; have hge2 : l ≤ q.2.val := hge1.trans hlt.le
  have h1 : q.1 = Fin.natAdd l ⟨q.1.val - l, by omega⟩ := Fin.ext (by simp; omega)
  have h2 : q.2 = Fin.natAdd l ⟨q.2.val - l, by omega⟩ := Fin.ext (by simp; omega)
  exact ⟨(⟨q.1.val - l, by omega⟩, ⟨q.2.val - l, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega),
      (hF _ _).mp (h1 ▸ h2 ▸ hgt)⟩, Prod.ext h1.symm h2.symm⟩

private lemma card_filter_inversions_left {l m : ℕ} {F : Equiv.Perm (Fin (l + m))}
    {σ : Equiv.Perm (Fin l)}
    (hF : ∀ x y : Fin l, F (Fin.castAdd m y) < F (Fin.castAdd m x) ↔ σ y < σ x) :
    #{q ∈ {p : Fin (l + m) × Fin (l + m) | p.1 < p.2 ∧ F p.2 < F p.1} |
      q.1.val < l ∧ q.2.val < l} = inversionCount σ := by
  rw [inversionCount_eq_card_filter]; symm
  refine Finset.card_bij (fun p _ ↦ (Fin.castAdd m p.1, Fin.castAdd m p.2))
    (fun p hp ↦ by
      obtain ⟨_, hlt, hgt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Fin.strictMono_castAdd m) hlt, (hF p.1 p.2).mpr hgt⟩, p.1.isLt, p.2.isLt⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Fin.castAdd_injective l m (Prod.mk.inj h).1)
      (Fin.castAdd_injective l m (Prod.mk.inj h).2))
    (fun q hq ↦ ?_)
  obtain ⟨hqS, hq1, hq2⟩ := Finset.mem_filter.mp hq
  obtain ⟨_, hlt, hgt⟩ := Finset.mem_filter.mp hqS
  have h1 : q.1 = Fin.castAdd m ⟨q.1.val, hq1⟩ := Fin.ext rfl
  have h2 : q.2 = Fin.castAdd m ⟨q.2.val, hq2⟩ := Fin.ext rfl
  exact ⟨(⟨q.1.val, hq1⟩, ⟨q.2.val, hq2⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (hF _ _).mp (h1 ▸ h2 ▸ hgt)⟩,
    Prod.ext h1.symm h2.symm⟩

/-- Additivity of inversion count on direct sums:
$\tau(\sigma \oplus \pi) = \tau(\sigma) + \tau(\pi)$. -/
@[simp, grind =] theorem inversionCount_permDirectSum {l m : ℕ} (σ : Equiv.Perm (Fin l))
    (π : Equiv.Perm (Fin m)) :
    inversionCount (permDirectSum σ π) = inversionCount σ + inversionCount π := by
  rw [inversionCount_eq_card_filter]
  let S : Finset (Fin (l + m) × Fin (l + m)) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ permDirectSum σ π p.2 < permDirectSum σ π p.1
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun p ↦ p.1.val < l)]
  congr 1
  · have heq : (S.filter fun q ↦ q.1.val < l) = S.filter fun q ↦ q.1.val < l ∧ q.2.val < l := by
      refine Finset.filter_congr fun q hq ↦ ⟨fun hq1 ↦ ⟨hq1, ?_⟩, And.left⟩
      by_contra hge
      have hgt := (Finset.mem_filter.mp hq).2.2
      rw [show q.1 = Fin.castAdd m ⟨q.1.val, hq1⟩ from Fin.ext rfl,
        show q.2 = Fin.natAdd l ⟨q.2.val - l, by omega⟩ from Fin.ext (by simp; omega),
        permDirectSum_castAdd, permDirectSum_natAdd, Fin.lt_def] at hgt
      have := (σ ⟨q.1.val, hq1⟩).isLt; simp only [Fin.val_castAdd, Fin.val_natAdd] at hgt; omega
    rw [heq]
    exact card_filter_inversions_left fun x y ↦ by
      rw [permDirectSum_castAdd, permDirectSum_castAdd]; exact (Fin.strictMono_castAdd m).lt_iff_lt
  · exact card_filter_inversions_right fun x y ↦ by
      rw [permDirectSum_natAdd, permDirectSum_natAdd]; exact Fin.natAdd_lt_natAdd_iff l

/-- Inversion count of a skew sum: $\tau(\sigma \ominus \pi) = \tau(\sigma) + \tau(\pi) + ml$ for
$\sigma \in S_l$ and $\pi \in S_m$. -/
@[simp, grind =] theorem inversionCount_permSkewSum {l m : ℕ} (σ : Equiv.Perm (Fin l))
    (π : Equiv.Perm (Fin m)) :
    inversionCount (permSkewSum σ π) = inversionCount σ + inversionCount π + m * l := by
  rw [inversionCount_eq_card_filter]
  let S : Finset (Fin (l + m) × Fin (l + m)) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ permSkewSum σ π p.2 < permSkewSum σ π p.1
  have hpart1 := Finset.card_filter_add_card_filter_not (s := S) (fun p ↦ p.1.val < l)
  have hpart2 := Finset.card_filter_add_card_filter_not
    (s := S.filter fun p ↦ p.1.val < l) (fun p ↦ p.2.val < l)
  have hf1 : ((S.filter fun p ↦ p.1.val < l).filter fun p ↦ p.2.val < l) =
      S.filter fun p ↦ p.1.val < l ∧ p.2.val < l := Finset.filter_filter _ _ _
  have hf2 : ((S.filter fun p ↦ p.1.val < l).filter fun p ↦ ¬ p.2.val < l) =
      S.filter fun p ↦ p.1.val < l ∧ ¬ p.2.val < l := Finset.filter_filter _ _ _
  rw [hf1, hf2] at hpart2
  have hc1 : #{p ∈ S | p.1.val < l ∧ p.2.val < l} = inversionCount σ :=
    card_filter_inversions_left fun x y ↦ by
      rw [permSkewSum_castAdd, permSkewSum_castAdd, Fin.lt_def, Fin.lt_def]; simp
  have hc3 : #{p ∈ S | ¬ p.1.val < l} = inversionCount π :=
    card_filter_inversions_right fun x y ↦ by
      rw [permSkewSum_natAdd, permSkewSum_natAdd, Fin.lt_def, Fin.lt_def]; rfl
  have hc2 : #{p ∈ S | p.1.val < l ∧ ¬ p.2.val < l} = m * l := by
    have hcard : #(Finset.univ : Finset (Fin m × Fin l)) = m * l := by simp
    rw [← hcard]; symm
    refine Finset.card_bij (fun p _ ↦ (Fin.castAdd m p.2, Fin.natAdd l p.1))
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.lt_def.mpr (by simp only [Fin.val_castAdd, Fin.val_natAdd]; have := p.2.isLt; omega),
        Fin.lt_def.mpr (by
          rw [permSkewSum_castAdd, permSkewSum_natAdd]
          have := (π p.1).isLt; simp only [Fin.val_addNat, Fin.val_castLE]; omega)⟩,
        p.2.isLt, by simp⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Fin.natAdd_injective m l (Prod.mk.inj h).2)
        (Fin.castAdd_injective l m (Prod.mk.inj h).1))
      (fun q hq ↦ ⟨(⟨q.2.val - l, by have := (Finset.mem_filter.mp hq).2; omega⟩,
        ⟨q.1.val, (Finset.mem_filter.mp hq).2.1⟩), Finset.mem_univ _,
        Prod.ext (Fin.ext rfl) (Fin.ext (by have := (Finset.mem_filter.mp hq).2; simp; omega))⟩)
  change #S = _
  omega

/-- Sign of a direct sum:
$\mathrm{sign}(\sigma \oplus \pi) = \mathrm{sign}(\sigma)\mathrm{sign}(\pi)$. -/
theorem sign_permDirectSum {l m : ℕ} (σ : Equiv.Perm (Fin l)) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (permDirectSum σ π) = Equiv.Perm.sign σ * Equiv.Perm.sign π := by
  rw [sign_eq_neg_one_pow_inversionCount, sign_eq_neg_one_pow_inversionCount,
    sign_eq_neg_one_pow_inversionCount, inversionCount_permDirectSum, pow_add]

/-- Sign of a skew sum:
$\mathrm{sign}(\sigma \ominus \pi) = (-1)^{ml} \mathrm{sign}(\sigma)\mathrm{sign}(\pi)$. -/
theorem sign_permSkewSum {l m : ℕ} (σ : Equiv.Perm (Fin l)) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (permSkewSum σ π) =
      (-1 : ℤˣ) ^ (m * l) * (Equiv.Perm.sign σ * Equiv.Perm.sign π) := by
  rw [sign_eq_neg_one_pow_inversionCount, sign_eq_neg_one_pow_inversionCount,
    sign_eq_neg_one_pow_inversionCount, inversionCount_permSkewSum, pow_add, pow_add, mul_comm]

/-- When `m * l` is even, $\tau(\sigma \ominus \pi)$ and $\tau(\sigma) + \tau(\pi)$ have the same
evenness parity. -/
theorem even_inversionCount_permSkewSum_iff_of_even {l m : ℕ} (σ : Equiv.Perm (Fin l))
    (π : Equiv.Perm (Fin m)) (hml : Even (m * l)) :
    Even (inversionCount (permSkewSum σ π)) ↔ Even (inversionCount σ + inversionCount π) := by
  rw [inversionCount_permSkewSum, Nat.even_add]
  exact ⟨fun h ↦ h.mpr hml, fun h ↦ ⟨fun _ ↦ hml, fun _ ↦ h⟩⟩

/-- When `m * l` is even, $\tau(\sigma \ominus \pi)$ and $\tau(\sigma) + \tau(\pi)$ have the same
oddness parity. -/
theorem odd_inversionCount_permSkewSum_iff_of_even {l m : ℕ} (σ : Equiv.Perm (Fin l))
    (π : Equiv.Perm (Fin m)) (hml : Even (m * l)) :
    Odd (inversionCount (permSkewSum σ π)) ↔ Odd (inversionCount σ + inversionCount π) := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd,
    even_inversionCount_permSkewSum_iff_of_even σ π hml]

/-- When `m * l` is odd, $\tau(\sigma \ominus \pi)$ is even iff $\tau(\sigma) + \tau(\pi)$ is odd.
-/
theorem even_inversionCount_permSkewSum_iff_of_odd {l m : ℕ} (σ : Equiv.Perm (Fin l))
    (π : Equiv.Perm (Fin m)) (hml : Odd (m * l)) :
    Even (inversionCount (permSkewSum σ π)) ↔ Odd (inversionCount σ + inversionCount π) := by
  rw [inversionCount_permSkewSum]; exact even_add_of_odd hml

/-- When `m * l` is odd, $\tau(\sigma \ominus \pi)$ is odd iff $\tau(\sigma) + \tau(\pi)$ is even.
-/
theorem odd_inversionCount_permSkewSum_iff_of_odd {l m : ℕ} (σ : Equiv.Perm (Fin l))
    (π : Equiv.Perm (Fin m)) (hml : Odd (m * l)) :
    Odd (inversionCount (permSkewSum σ π)) ↔ Even (inversionCount σ + inversionCount π) := by
  rw [← Nat.not_even_iff_odd, even_inversionCount_permSkewSum_iff_of_odd σ π hml,
    Nat.not_odd_iff_even]

/-- `PatternPerm`-level inversion count of a skew sum. -/
@[simp, grind =] theorem inversionCount_patternPerm_skewSum (σ π : PatternPerm) :
    inversionCount (σ.skewSum π).perm =
      inversionCount σ.perm + inversionCount π.perm + π.size * σ.size := by
  have heq : σ.skewSum π =
      PatternPerm.ofPerm (Nat.add_pos_left σ.size_pos π.size) (permSkewSum σ.perm π.perm) := by
    simpa only [PatternPerm.ofPerm_perm] using ofPerm_skewSum σ.size_pos π.size_pos σ.perm π.perm
  have hcongr : ∀ τ : PatternPerm,
      τ = PatternPerm.ofPerm (Nat.add_pos_left σ.size_pos π.size) (permSkewSum σ.perm π.perm) →
      inversionCount τ.perm = inversionCount (permSkewSum σ.perm π.perm) := by
    rintro _ rfl; rfl
  rw [hcongr _ heq, inversionCount_permSkewSum]

/-- Parity of `(σ.skewSum π).perm` when `π.size * σ.size` is even. -/
theorem even_inversionCount_patternPerm_skewSum_iff_of_even (σ π : PatternPerm)
    (h : Even (π.size * σ.size)) :
    Even (inversionCount (σ.skewSum π).perm) ↔
      Even (inversionCount σ.perm + inversionCount π.perm) := by
  rw [inversionCount_patternPerm_skewSum, Nat.even_add]
  exact ⟨fun hev ↦ hev.mpr h, fun hev ↦ ⟨fun _ ↦ h, fun _ ↦ hev⟩⟩

/-- Parity of `(σ.skewSum π).perm` when `π.size * σ.size` is odd. -/
theorem even_inversionCount_patternPerm_skewSum_iff_of_odd (σ π : PatternPerm)
    (h : Odd (π.size * σ.size)) :
    Even (inversionCount (σ.skewSum π).perm) ↔
      Odd (inversionCount σ.perm + inversionCount π.perm) := by
  rw [inversionCount_patternPerm_skewSum]; exact even_add_of_odd h

end SumInversionAndParity

section ErdosSzekeresBridge

/-- **Erdős–Szekeres theorem on real sequences**: any sequence of `m * k + 1` distinct real numbers
contains either a strictly increasing subsequence of `m + 1` terms or a strictly decreasing
subsequence of `k + 1` terms. -/
theorem erdos_szekeres_real {m k : ℕ} {f : Fin (m * k + 1) → ℝ} (hf : Function.Injective f) :
    (∃ g : Fin (m + 1) ↪o Fin (m * k + 1), StrictMono (f ∘ g)) ∨
      (∃ h : Fin (k + 1) ↪o Fin (m * k + 1), StrictAnti (f ∘ h)) :=
  exists_strictMono_or_strictAnti_succ_of_injective_of_le le_rfl hf

/-- Every permutation $\pi \in S_n$ with `m * k + 1 ≤ n` contains either the increasing pattern
`12...(m + 1)` or the decreasing pattern `(k + 1)...21`. -/
theorem containsPattern_increasingPerm_or_decreasingPerm {m k n : ℕ} (hn : m * k + 1 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    π.ContainsPattern (PatternPerm.increasingPerm (m + 1) (Nat.succ_pos m)) ∨
      π.ContainsPattern (PatternPerm.decreasingPerm (k + 1) (Nat.succ_pos k)) := by
  rcases exists_strictMono_or_strictAnti_succ_of_injective_of_le hn π.injective with
    ⟨g, hg⟩ | ⟨h, hh⟩
  · left; rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    refine ⟨g, fun i j ↦ ?_⟩
    rw [PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
    exact hg.lt_iff_lt (a := i) (b := j)
  · right; rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    refine ⟨h, fun i j ↦ ?_⟩
    rw [PatternPerm.perm_decreasingPerm, Fin.revPerm_apply, Fin.revPerm_apply]
    exact (hh.lt_iff_gt (a := i) (b := j)).trans (Fin.rev_lt_rev (i := i) (j := j)).symm

end ErdosSzekeresBridge

end Papers.arxiv_2306_00033
