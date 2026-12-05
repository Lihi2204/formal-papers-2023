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

public import PaperLib.Combinatorics.Additive.SliceRank.Basic
public import PaperLib.Combinatorics.Additive.SliceRank.Covering
public import PaperLib.Combinatorics.Additive.SliceRank.SawinTao
public import Papers.arxiv_2311_03344.IndependentSubsets

import Mathlib.Data.Fin.VecNotation
import Papers.arxiv_2311_03344.SameCovering

/-!
# Slice Rank of Sparse Tensors Supported Inside an Antichain

This module formalizes the paper bridge for the Sawin--Tao antichain identity (Proposition 1.3 of
`arXiv:2311.03344`) and derives all three parts of Corollary 2.8 on bounded-size and
pairwise-disjoint coordinate restrictions preserving the slice rank of tensors supported inside an
antichain, together with a concrete joint realization witness over `ℚ`.

## Main declarations

- `Papers.arxiv_2311_03344.sliceRank_eq_sliceCoveringNumber_of_subset_antichain`: for $d \ge 2$
  and a tensor $T$ over a field $F$ whose support is contained in an antichain,
  $\mathrm{sr}(T) = \mathrm{sc}(\mathrm{supp}(T))$.
- `Papers.arxiv_2311_03344.exists_boxRestrict_sliceRank_ge`: Corollary 2.8(i) (linear-size
  coordinate restriction preserving $\mathrm{sr} \ge l$ from $\mathrm{sr}(T) \ge d l$).
- `Papers.arxiv_2311_03344.exists_pairwiseDisjoint_boxRestrict_sliceRank_ge`: Corollary 2.8(ii)
  (pairwise-disjoint coordinate restriction preserving $\mathrm{sr} \ge l$ from
  $\mathrm{sr}(T - V) \ge d^{d+1} l$ for all $V$ supported inside $E$).
- `Papers.arxiv_2311_03344.exists_boxRestrict_same_sliceRank_ge`: Corollary 2.8(iii)
  (coordinate restriction of size at most $C_d d^{d l}$ preserving $\mathrm{sr} \ge l$ from
  $\mathrm{sr}(T) \ge l$, with $C_d$ uniform in $l$, $n$, $F$, $T$, and $A$).
- `Papers.arxiv_2311_03344.exists_witness_corollary_2_8_antichain`: concrete realization on
  `Fin 2 → Fin 16` over `ℚ` jointly satisfying Proposition 1.3 and all hypotheses of
  Corollary 2.8(i)–(iii).

## Source correspondence

Sections 1 and 2.3 of `main.tex` (`arXiv:2311.03344v1`):

- :
  `Papers.arxiv_2311_03344.sliceRank_eq_sliceCoveringNumber_of_subset_antichain`.
- :
  `Papers.arxiv_2311_03344.exists_boxRestrict_sliceRank_ge`,
  `Papers.arxiv_2311_03344.exists_pairwiseDisjoint_boxRestrict_sliceRank_ge`,
  `Papers.arxiv_2311_03344.exists_boxRestrict_same_sliceRank_ge`.

## Formalization Notes

None in Proposition 1.3 or Corollary 2.8 (in Corollary 2.8(iii), the slice covering family
$M_{\mathrm{slice}}$ has $|M_{\mathrm{slice}}| = d$, so $\max(|M|, d)^{d l} = d^{d l}$).
-/

public section

namespace Papers.arxiv_2311_03344

open PaperLib.Combinatorics

/-! ### Sawin--Tao Connection (Proposition 1.3) -/

section SawinTaoBridge

/-- **Proposition 1.3** (Sawin--Tao connection): for $d \ge 2$ and an order-$d$ tensor $T$ over a
field $F$ whose support is contained in an antichain $A$, the slice rank of $T$ equals the slice
covering number of $\mathrm{supp}(T)$. -/
theorem sliceRank_eq_sliceCoveringNumber_of_subset_antichain {d : ℕ} {α : Fin d → Type*}
    {F : Type*} (hd : 2 ≤ d) [∀ i : Fin d, Fintype (α i)] [∀ i : Fin d, Nonempty (α i)]
    [∀ i : Fin d, LinearOrder (α i)] [Field F]
    {T : (∀ i : Fin d, α i) → F} {A : Set (∀ i : Fin d, α i)}
    (hsub : (tensorSupport T : Set (∀ i : Fin d, α i)) ⊆ A)
    (hantichain : IsAntichain (· ≤ ·) A) :
    sliceRank T = sliceCoveringNumber (tensorSupport T) :=
  sliceRank_eq_sliceCoveringNumber_tensorSupport_of_subset_antichain
    (by simpa using hd) hsub hantichain

private lemma tensorSupport_tensorRestrict_eq {d : ℕ} {α : Fin d → Type*} {F : Type*}
    [∀ i : Fin d, Fintype (α i)] [Zero F]
    (T : (∀ i : Fin d, α i) → F) (X : ∀ i : Fin d, Finset (α i)) :
    tensorSupport (tensorRestrict T X) = boxRestrictSubtype (tensorSupport T) X := by
  ext y
  simp only [mem_tensorSupport, tensorRestrict_apply, mem_boxRestrictSubtype_iff]

private lemma nonempty_coord_of_one_le_sliceCoveringNumber {d : ℕ} {α : Fin d → Type*}
    {B : Finset (∀ i : Fin d, α i)} {X : ∀ i : Fin d, Finset (α i)}
    (hcov : 1 ≤ sliceCoveringNumber (boxRestrict B X)) :
    ∀ i : Fin d, Nonempty (X i) := by
  intro i
  by_contra hnot
  have hemp : boxRestrict B X = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact hnot ⟨⟨x i, (mem_boxRestrict_iff.mp hx).2 i⟩⟩
  have hzero : sliceCoveringNumber (boxRestrict B X) = 0 := by
    rw [hemp, sliceCoveringNumber_empty]
  omega

private lemma isAntichain_tensorSupport_tensorRestrict {d : ℕ} {α : Fin d → Type*} {F : Type*}
    [∀ i : Fin d, Fintype (α i)] [∀ i : Fin d, LinearOrder (α i)] [Zero F]
    {T : (∀ i : Fin d, α i) → F} {A : Set (∀ i : Fin d, α i)}
    (hsub : (tensorSupport T : Set (∀ i : Fin d, α i)) ⊆ A)
    (hantichain : IsAntichain (· ≤ ·) A) (X : ∀ i : Fin d, Finset (α i)) :
    IsAntichain (· ≤ ·) (tensorSupport (tensorRestrict T X) : Set (∀ i : Fin d, X i)) := by
  intro y₁ hy₁ y₂ hy₂ hne hle
  rw [Finset.mem_coe, mem_tensorSupport, tensorRestrict_apply] at hy₁ hy₂
  have hx₁ : (fun i ↦ (y₁ i).1) ∈ A := hsub (mem_tensorSupport.mpr hy₁)
  have hx₂ : (fun i ↦ (y₂ i).1) ∈ A := hsub (mem_tensorSupport.mpr hy₂)
  have hxle : (fun i ↦ (y₁ i).1) ≤ (fun i ↦ (y₂ i).1) := fun i ↦ hle i
  have hxeq : (fun i ↦ (y₁ i).1) = (fun i ↦ (y₂ i).1) := hantichain.eq hx₁ hx₂ hxle
  exact hne (funext fun i ↦ Subtype.ext (congrFun hxeq i))

private lemma sliceRank_tensorRestrict_eq_sliceCoveringNumber {d : ℕ} {α : Fin d → Type*}
    {F : Type*} (hd : 2 ≤ d) [∀ i : Fin d, Fintype (α i)] [∀ i : Fin d, Nonempty (α i)]
    [∀ i : Fin d, LinearOrder (α i)] [Field F]
    {T : (∀ i : Fin d, α i) → F} {A : Set (∀ i : Fin d, α i)}
    (hsub : (tensorSupport T : Set (∀ i : Fin d, α i)) ⊆ A)
    (hantichain : IsAntichain (· ≤ ·) A) (X : ∀ i : Fin d, Finset (α i))
    (hcov : 1 ≤ sliceCoveringNumber (boxRestrict (tensorSupport T) X)) :
    sliceRank (tensorRestrict T X) = sliceCoveringNumber (boxRestrict (tensorSupport T) X) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hXne : ∀ i : Fin d, Nonempty (X i) :=
    nonempty_coord_of_one_le_sliceCoveringNumber hcov
  have hantiX :
      IsAntichain (· ≤ ·) (tensorSupport (tensorRestrict T X) : Set (∀ i : Fin d, X i)) :=
    isAntichain_tensorSupport_tensorRestrict hsub hantichain X
  rw [sliceRank_eq_sliceCoveringNumber_tensorSupport (by simpa using hd) hantiX,
    tensorSupport_tensorRestrict_eq, sliceCoveringNumber_def,
    coveringNumber_boxRestrictSubtype_eq (sliceFamily_nonempty (Fin d)) (tensorSupport T) X,
    ← sliceCoveringNumber_def]

end SawinTaoBridge

/-! ### Sparse-Tensor Slice-Rank Corollaries (Corollary 2.8) -/

section Corollary28

/-- **Corollary 2.8(i)**: if $d \ge 2$, $l \ge 1$, $T$ is supported inside an antichain, and
$\mathrm{sr}(T) \ge d l$, then there exist coordinate subsets $X_i$ of size at most $l$ such
that $\mathrm{sr}(T(X)) \ge l$. -/
theorem exists_boxRestrict_sliceRank_ge {d l : ℕ} {α : Fin d → Type*} {F : Type*}
    (hd : 2 ≤ d) (hl : 1 ≤ l)
    [∀ i : Fin d, Fintype (α i)] [∀ i : Fin d, Nonempty (α i)]
    [∀ i : Fin d, LinearOrder (α i)] [Field F]
    {T : (∀ i : Fin d, α i) → F} {A : Set (∀ i : Fin d, α i)}
    (hsub : (tensorSupport T : Set (∀ i : Fin d, α i)) ⊆ A)
    (hantichain : IsAntichain (· ≤ ·) A)
    (hsr : d * l ≤ sliceRank T) :
    ∃ X : ∀ i : Fin d, Finset (α i),
      (∀ i, (X i).card ≤ l) ∧ l ≤ sliceRank (tensorRestrict T X) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hcov : (sliceFamily (Fin d)).card * l ≤
      coveringNumber (sliceFamily (Fin d)) (tensorSupport T) := by
    rw [card_sliceFamily, Fintype.card_fin, ← sliceCoveringNumber_def,
      ← sliceRank_eq_sliceCoveringNumber_of_subset_antichain hd hsub hantichain]
    exact hsr
  obtain ⟨X, hXcard, hXcov⟩ := exists_boxRestrict_coveringNumber_ge
    (by omega : 1 ≤ d) hl (sliceFamily_nonempty (Fin d)) hcov
  refine ⟨X, hXcard, ?_⟩
  rw [← sliceCoveringNumber_def] at hXcov
  rwa [sliceRank_tensorRestrict_eq_sliceCoveringNumber hd hsub hantichain X (hl.trans hXcov)]

/-- **Corollary 2.8(ii)**: if $d \ge 2$, $l \ge 1$, $T$ is supported inside an antichain, and
$\mathrm{sr}(T - V) \ge d^{d+1} l$ for every tensor $V$ supported inside $E$, then there exist
pairwise-disjoint coordinate subsets $X_i$ such that $\mathrm{sr}(T(X)) \ge l$. -/
theorem exists_pairwiseDisjoint_boxRestrict_sliceRank_ge {d l : ℕ} {n : Fin d → ℕ}
    {F : Type*} (hd : 2 ≤ d) (hl : 1 ≤ l) (hn : ∀ i, 0 < n i) [Field F]
    {T : (∀ i : Fin d, Fin (n i)) → F} {A : Set (∀ i : Fin d, Fin (n i))}
    (hsub : (tensorSupport T : Set (∀ i : Fin d, Fin (n i))) ⊆ A)
    (hantichain : IsAntichain (· ≤ ·) A)
    (hsr : ∀ V : (∀ i : Fin d, Fin (n i)) → F,
      tensorSupport V ⊆ offDiagonalSet n → d ^ (d + 1) * l ≤ sliceRank (T - V)) :
    ∃ X : ∀ i : Fin d, Finset (Fin (n i)),
      (Pairwise fun i j ↦ Disjoint ((X i).image Fin.val) ((X j).image Fin.val)) ∧
      l ≤ sliceRank (tensorRestrict T X) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : ∀ i : Fin d, Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
  let V : (∀ i : Fin d, Fin (n i)) → F := fun x ↦ if x ∈ offDiagonalSet n then T x else 0
  have hVsupp : tensorSupport V ⊆ offDiagonalSet n := by
    intro x hx
    rw [mem_tensorSupport] at hx
    by_contra hnot
    dsimp only [V] at hx
    split_ifs at hx
    exact hx rfl
  have hsupp_sub : tensorSupport (T - V) = tensorSupport T \ offDiagonalSet n := by
    ext x
    simp only [mem_tensorSupport, Pi.sub_apply, Finset.mem_sdiff, V]
    by_cases hxE : x ∈ offDiagonalSet n
    · simp [hxE]
    · simp [hxE]
  have hsub_TV : (tensorSupport (T - V) : Set (∀ i : Fin d, Fin (n i))) ⊆ A := by
    rw [hsupp_sub]
    exact fun x hx ↦ hsub (Finset.sdiff_subset hx)
  have hsrV := hsr V hVsupp
  rw [sliceRank_eq_sliceCoveringNumber_of_subset_antichain hd hsub_TV hantichain,
    hsupp_sub, sliceCoveringNumber_def] at hsrV
  have hcov : d ^ d * (sliceFamily (Fin d)).card * l ≤
      coveringNumber (sliceFamily (Fin d)) (tensorSupport T \ offDiagonalSet n) := by
    rw [card_sliceFamily, Fintype.card_fin, ← pow_succ]
    exact hsrV
  obtain ⟨X, hdisj, hXcov⟩ := exists_pairwiseDisjoint_boxRestrict_coveringNumber_ge
    (by omega : 1 ≤ d) hl hn (sliceFamily_nonempty (Fin d)) hcov
  refine ⟨X, hdisj, ?_⟩
  rw [← sliceCoveringNumber_def] at hXcov
  rwa [sliceRank_tensorRestrict_eq_sliceCoveringNumber hd hsub hantichain X (hl.trans hXcov)]

/-- **Corollary 2.8(iii)**: for $d \ge 2$, there exists a constant $C_d$ (uniform in $l$, $n$, the
field $F$, $T$, and $A$) such that every order-$d$ tensor $T$ supported inside an antichain with
$\mathrm{sr}(T) \ge l \ge 1$ admits coordinate subsets $X_i$ of size at most $C_d d^{d l}$
satisfying $\mathrm{sr}(T(X)) \ge l$. Here $|M_{\mathrm{slice}}| = d$, so
$\max(|M_{\mathrm{slice}}|, d)^{d l} = d^{d l}$. -/
theorem exists_boxRestrict_same_sliceRank_ge {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℕ, ∀ (l : ℕ) (_hl : 1 ≤ l) (n : Fin d → ℕ) (_hn : ∀ i, 0 < n i)
      {F : Type*} [Field F] (T : (∀ i : Fin d, Fin (n i)) → F)
      (A : Set (∀ i : Fin d, Fin (n i))),
      (tensorSupport T : Set (∀ i : Fin d, Fin (n i))) ⊆ A →
      IsAntichain (· ≤ ·) A →
      l ≤ sliceRank T →
      ∃ X : ∀ i : Fin d, Finset (Fin (n i)),
        (∀ i, (X i).card ≤ C * d ^ (d * l)) ∧
        l ≤ sliceRank (tensorRestrict T X) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C, hC⟩ := exists_boxRestrict_same_coveringNumber_ge hd
  refine ⟨C, fun l hl n hn F _ T A hsub hantichain hsr ↦ ?_⟩
  have : ∀ i : Fin d, Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
  have hcov : l ≤ coveringNumber (sliceFamily (Fin d)) (tensorSupport T) := by
    rw [← sliceCoveringNumber_def,
      ← sliceRank_eq_sliceCoveringNumber_of_subset_antichain hd hsub hantichain]
    exact hsr
  obtain ⟨X, hXcard, hXcov⟩ := hC l hl n hn (sliceFamily (Fin d)) (sliceFamily_nonempty (Fin d))
    (tensorSupport T) hcov
  have hmax : max (sliceFamily (Fin d)).card d = d := by
    rw [card_sliceFamily, Fintype.card_fin, max_self]
  refine ⟨X, fun i ↦ (hXcard i).trans_eq (by rw [hmax]), ?_⟩
  rw [← sliceCoveringNumber_def] at hXcov
  rwa [sliceRank_tensorRestrict_eq_sliceCoveringNumber hd hsub hantichain X (hl.trans hXcov)]

end Corollary28

/-! ### Joint Realization Witness on `Fin 2 → Fin 16` over `ℚ` -/

section Witness

private def evenAntiDiagWitness : (Fin 2 → Fin 16) → ℚ := fun x ↦
  if (x 0).1 % 2 = 0 ∧ (x 0).1 + (x 1).1 = 15 then 1 else 0

private lemma isAntichain_tensorSupport_evenAntiDiagWitness :
    IsAntichain (· ≤ ·) (tensorSupport evenAntiDiagWitness : Set (Fin 2 → Fin 16)) := by
  intro x hx y hy hxy hle
  rw [Finset.mem_coe, mem_tensorSupport, evenAntiDiagWitness] at hx hy
  split_ifs at hx with hxc
  · split_ifs at hy with hyc
    · have h0 : (x 0).1 ≤ (y 0).1 := hle 0
      have h1 : (x 1).1 ≤ (y 1).1 := hle 1
      have h0eq : (x 0).1 = (y 0).1 := by omega
      have h1eq : (x 1).1 = (y 1).1 := by omega
      exact hxy (funext fun i ↦ by fin_cases i <;> exact Fin.ext (by assumption))
    · exact hy rfl
  · exact hx rfl

private lemma sliceRank_sub_ge_eight_evenAntiDiagWitness
    (V : (Fin 2 → Fin 16) → ℚ) (hV : tensorSupport V ⊆ offDiagonalSet (fun _ ↦ 16)) :
    2 ^ (2 + 1) * 1 ≤ sliceRank (evenAntiDiagWitness - V) := by
  let X : ∀ _ : Fin 2, Finset (Fin 16) := fun i ↦
    if i = 0 then Finset.univ.filter fun a : Fin 16 ↦ a.1 % 2 = 0
    else Finset.univ.filter fun b : Fin 16 ↦ b.1 % 2 = 1
  have hanti_sub : IsAntichain (· ≤ ·)
      (tensorSupport (tensorRestrict (evenAntiDiagWitness - V) X) : Set (∀ i, X i)) := by
    intro y₁ hy₁ y₂ hy₂ hne hle
    have hy1_mem : (fun i ↦ (y₁ i).1) ∈ tensorSupport (evenAntiDiagWitness - V) := by
      simpa [mem_tensorSupport] using hy₁
    have hy2_mem : (fun i ↦ (y₂ i).1) ∈ tensorSupport (evenAntiDiagWitness - V) := by
      simpa [mem_tensorSupport] using hy₂
    have hnotE : ∀ y : ∀ i : Fin 2, X i,
        (fun i ↦ (y i).1) ∉ offDiagonalSet (fun _ ↦ 16) := by
      intro y hmem
      rw [mem_offDiagonalSet_iff] at hmem
      apply hmem
      intro i j hij
      match i, j with
      | 0, 0 => rfl
      | 0, 1 =>
        dsimp only at hij
        have hy0 := (y 0).2
        have hy1 := (y 1).2
        dsimp only [X] at hy0 hy1
        simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hy0
        split_ifs at hy1 with h10
        · exact absurd h10 (by decide)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1
          omega
      | 1, 0 =>
        dsimp only at hij
        have hy1 := (y 1).2
        have hy0 := (y 0).2
        dsimp only [X] at hy1 hy0
        simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hy0
        split_ifs at hy1 with h10
        · exact absurd h10 (by decide)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1
          omega
      | 1, 1 => rfl
    have hV1 : V (fun i ↦ (y₁ i).1) = 0 := by
      by_contra h0
      exact hnotE y₁ (hV (mem_tensorSupport.mpr h0))
    have hV2 : V (fun i ↦ (y₂ i).1) = 0 := by
      by_contra h0
      exact hnotE y₂ (hV (mem_tensorSupport.mpr h0))
    rw [mem_tensorSupport, Pi.sub_apply, hV1, sub_zero] at hy1_mem
    rw [mem_tensorSupport, Pi.sub_apply, hV2, sub_zero] at hy2_mem
    have hxeq := isAntichain_tensorSupport_evenAntiDiagWitness.eq
      (Finset.mem_coe.mpr (mem_tensorSupport.mpr hy1_mem))
      (Finset.mem_coe.mpr (mem_tensorSupport.mpr hy2_mem)) (fun i ↦ hle i)
    exact hne (funext fun i ↦ Subtype.ext (congrFun hxeq i))
  have hXne : ∀ i : Fin 2, Nonempty (X i) := fun i ↦ by
    fin_cases i
    · exact ⟨⟨0, by simp [X]⟩⟩
    · exact ⟨⟨1, by simp [X]⟩⟩
  have hsr_res : 8 ≤ sliceRank (tensorRestrict (evenAntiDiagWitness - V) X) := by
    rw [sliceRank_eq_sliceCoveringNumber_tensorSupport (by decide : 2 ≤ Fintype.card (Fin 2))
      hanti_sub, le_sliceCoveringNumber_iff]
    intro m ⟨f, a, hcov⟩
    let pt : Fin 8 → ∀ i : Fin 2, X i := fun k i ↦ match i with
      | 0 => ⟨⟨2 * k.1, by omega⟩, by simp [X, Nat.mul_mod_right]⟩
      | 1 => ⟨⟨15 - 2 * k.1, by omega⟩, by simp [X]; omega⟩
    have hpt_supp : ∀ k : Fin 8,
        pt k ∈ tensorSupport (tensorRestrict (evenAntiDiagWitness - V) X) := by
      intro k
      have hnotE : (fun i ↦ (pt k i).1) ∉ offDiagonalSet (fun _ ↦ 16) := by
        rw [mem_offDiagonalSet_iff, not_not]
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [pt] at hij <;> first | rfl | omega
      have hVk : V (fun i ↦ (pt k i).1) = 0 := by
        by_contra h0
        exact hnotE (hV (mem_tensorSupport.mpr h0))
      rw [mem_tensorSupport, tensorRestrict_apply, Pi.sub_apply, hVk, sub_zero, evenAntiDiagWitness]
      have h0 : ((pt k 0).1 : Fin 16).1 = 2 * k.1 := rfl
      have h1 : ((pt k 1).1 : Fin 16).1 = 15 - 2 * k.1 := rfl
      have hc : (pt k 0).1.1 % 2 = 0 ∧ (pt k 0).1.1 + (pt k 1).1.1 = 15 := by
        rw [h0, h1]; omega
      simp [hc]
    choose g hg using fun k : Fin 8 ↦ hcov (pt k) (hpt_supp k)
    have hinj : Function.Injective g := by
      intro k₁ k₂ hEq
      have h1 := hg k₁
      have h2 := hEq ▸ hg k₂
      have h12 : pt k₁ (f (g k₁)) = pt k₂ (f (g k₁)) := h1.trans h2.symm
      by_cases hj : f (g k₁) = 0
      · have h12' : pt k₁ 0 = pt k₂ 0 := hj ▸ h12
        have hv := congrArg (fun z : X 0 ↦ z.1.1) h12'
        simp only [pt] at hv
        exact Fin.ext (by omega)
      · have hj1 : f (g k₁) = 1 := Fin.ext (by
          have hlt := (f (g k₁)).2
          have hne0 : (f (g k₁)).1 ≠ 0 := fun h ↦ hj (Fin.ext h)
          omega)
        have h12' : pt k₁ 1 = pt k₂ 1 := hj1 ▸ h12
        have hv := congrArg (fun z : X 1 ↦ z.1.1) h12'
        simp only [pt] at hv
        exact Fin.ext (by omega)
    simpa using Fintype.card_le_of_injective g hinj
  exact (by decide : 2 ^ (2 + 1) * 1 = 8).symm ▸
    hsr_res.trans (sliceRank_restrict_le (evenAntiDiagWitness - V) X)

/-- Concrete non-vacuity witness on `Fin 2 → Fin 16` over `ℚ`: `evenAntiDiagWitness` is supported
inside an antichain, has `sliceRank = 8`, and satisfies all hypotheses of Corollary 2.8(i)
(with $l = 4$), (ii) (with $l = 1$), and (iii) (with $l = 8$). -/
theorem exists_witness_corollary_2_8_antichain :
    ∃ (T : (Fin 2 → Fin 16) → ℚ),
      IsAntichain (· ≤ ·) (tensorSupport T : Set (Fin 2 → Fin 16)) ∧
      sliceRank T = sliceCoveringNumber (tensorSupport T) ∧
      2 * 4 ≤ sliceRank T ∧
      (∀ V : (Fin 2 → Fin 16) → ℚ,
        tensorSupport V ⊆ offDiagonalSet (fun _ ↦ 16) →
        2 ^ (2 + 1) * 1 ≤ sliceRank (T - V)) ∧
      8 ≤ sliceRank T := by
  refine ⟨evenAntiDiagWitness, isAntichain_tensorSupport_evenAntiDiagWitness, ?_, ?_,
    sliceRank_sub_ge_eight_evenAntiDiagWitness, ?_⟩
  · exact sliceRank_eq_sliceCoveringNumber_of_subset_antichain (by decide) Set.Subset.rfl
      isAntichain_tensorSupport_evenAntiDiagWitness
  · have h0 := sliceRank_sub_ge_eight_evenAntiDiagWitness 0 (by simp)
    rw [sub_zero] at h0
    omega
  · have h0 := sliceRank_sub_ge_eight_evenAntiDiagWitness 0 (by simp)
    rw [sub_zero] at h0
    omega

end Witness

end Papers.arxiv_2311_03344
