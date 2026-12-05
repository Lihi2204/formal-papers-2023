module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bartnicki, Sebastian Czerwiński,
   Jarosław Grytczuk, Zofia Miechowicz, "Cooperative coloring of matroids", arXiv:2303.08776,
   https://arxiv.org/abs/2303.08776v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Coloring

import Mathlib.Combinatorics.Matroid.Map
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# System List Coloring and Cooperative Coloring of Matroids

This module formalizes Sections 1 and 2 of Tomasz Bartnicki, Sebastian Czerwiński, Jarosław
Grytczuk, and Zofia Miechowicz, *Cooperative coloring of matroids* (`arXiv:2303.08776v1`), on
canonical `Matroid α`, `Matroid.finUnion`, `Graph.ofSimpleGraph`, and `SimpleGraph V` carriers
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_08776.chromaticNumber_cycleMatroid_eq_arboricity`,
  `Papers.arxiv_2303_08776.isGreatest_ceil_div_rk_chromaticNumber`,
  `Papers.arxiv_2303_08776.exists_nat_isGreatest_ceil_div_rk_chromaticNumber`,
  `Papers.arxiv_2303_08776.chromaticNumber_eq_sSup_ceil_div_rk`,
  `Papers.arxiv_2303_08776.listChromaticNumber_eq_chromaticNumber`: introductory equivalences for
  graphic cycle matroid arboricity, Edmonds' min--max formula, and Seymour's list-coloring
  equality.
- `Papers.arxiv_2303_08776.matroid_union_rk_isLeast`,
  `Papers.arxiv_2303_08776.matroid_union_rk_eq`: the Matroid Union Theorem in both `IsLeast`
  attainment and `sInf` forms for subsets `A ⊆ ⋃ i, (M i).E`.
- `Papers.arxiv_2303_08776.chromaticNumber_le_iff_ncard_le_mul_rk`,
  `Papers.arxiv_2303_08776.chromaticNumber_le_iff_inv_mul_ncard_le_rk`: the matroid
  `k`-colorability rank criterion derived directly from the Matroid Union Theorem on `k` copies of
  `M`.
- `Papers.arxiv_2303_08776.IsSystemListColoring`,
  `Papers.arxiv_2303_08776.exists_system_list_coloring`,
  `Papers.arxiv_2303_08776.exists_systemListColoring`,
  `Papers.arxiv_2303_08776.exists_system_list_coloring_of_pos`,
  `Papers.arxiv_2303_08776.exists_system_list_coloring_ambient`: list coloring of a system of
  `t` matroids on a common ground set `E` with chromatic numbers at most `k` from arbitrary lists
  of size `k`.
- `Papers.arxiv_2303_08776.hasCooperativeColoring_of_colorable`,
  `Papers.arxiv_2303_08776.hasCooperativeColoring_of_chromaticNumber_le`,
  `Papers.arxiv_2303_08776.hasCooperativeColoring_of_colorable_or_eq_empty`: existence of a
  cooperative coloring for any system of `k` `k`-colorable matroids on a common ground set `E`.
- `Papers.arxiv_2303_08776.exists_acyclic_compl_perm_of_arboricity_le_two`,
  `Papers.arxiv_2303_08776.exists_acyclic_compl_perm_of_arboricity_eq_two`,
  `Papers.arxiv_2303_08776.exists_acyclic_edgePartition_of_arboricity_le`,
  `Papers.arxiv_2303_08776.exists_acyclic_edgePartition_of_arboricity_eq`,
  `Papers.arxiv_2303_08776.exists_acyclic_edgePartition_of_arboricity_le_fin`: edge-permutation
  forest decompositions of graphs of arboricity `2` and `k ≥ 2`.
- `Papers.arxiv_2303_08776.exists_heterogeneous_system_list_coloring_fin_four`,
  `Papers.arxiv_2303_08776.exists_completeGraph_fin_four_arboricity_perm_witness`,
  `Papers.arxiv_2303_08776.exists_zero_colors_not_system_list_coloring`,
  `Papers.arxiv_2303_08776.exists_colorable_succ_not_hasCooperativeColoring`: intended-domain
  joint non-vacuity and parameter-sharpness witnesses.

## Source correspondence

In `main.tex` (`arXiv:2303.08776v1`):

- Section 1 (`main.tex` lines 88--96, equation (1.1)):
  `chromaticNumber_cycleMatroid_eq_arboricity`, `isGreatest_ceil_div_rk_chromaticNumber`,
  `exists_nat_isGreatest_ceil_div_rk_chromaticNumber`, `chromaticNumber_eq_sSup_ceil_div_rk`,
  `listChromaticNumber_eq_chromaticNumber`.
- Section 2, `\label{Theorem MUT}` (`main.tex` lines 106--109):
  `matroid_union_rk_isLeast`, `matroid_union_rk_eq`.
- Section 2, `\label{Corollary MUT}` (`main.tex` lines 112--117, equation (2.1)):
  `chromaticNumber_le_iff_ncard_le_mul_rk`, `chromaticNumber_le_iff_inv_mul_ncard_le_rk`.
- Section 2, `\label{Theorem Matorid System}` (`main.tex` lines 121--149, equations (2.2)--(2.6)):
  `IsSystemListColoring`, `isSystemListColoring_def`, `isSystemListColoring_iff`,
  `exists_system_list_coloring`, `exists_systemListColoring`,
  `exists_system_list_coloring_of_pos`, `exists_system_list_coloring_ambient`.
- Section 2, `\label{Corollary Matroid System}` (`main.tex` lines 151--156):
  `hasCooperativeColoring_of_colorable`, `hasCooperativeColoring_of_chromaticNumber_le`,
  `hasCooperativeColoring_of_colorable_or_eq_empty`.
- Section 2, arboricity and edge-permutation application (`main.tex` line 157):
  `exists_acyclic_compl_perm_of_arboricity_le_two`,
  `exists_acyclic_compl_perm_of_arboricity_eq_two`,
  `exists_acyclic_edgePartition_of_arboricity_le`,
  `exists_acyclic_edgePartition_of_arboricity_eq`,
  `exists_acyclic_edgePartition_of_arboricity_le_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08776

open Set Function Matroid
open PaperLib.SimpleGraph (arboricity)
open scoped BigOperators SimpleGraph

/-! ### 1. Introductory Background Results (`main.tex` lines 88–96, eq. (1.1)) -/

section IntroductoryResults

/-- For any finite simple graph `G`, the chromatic number of its graphic cycle matroid equals the
arboricity `(arboricity G : ℕ∞)` of `G`. -/
theorem chromaticNumber_cycleMatroid_eq_arboricity {V : Type*} [Finite V] (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).cycleMatroid.chromaticNumber = (arboricity G : ℕ∞) :=
  SimpleGraph.chromaticNumber_cycleMatroid_eq_arboricity G

/-- **Edmonds' Min--Max Formula (`IsGreatest` form in `ℕ∞`)**: on any nonempty finite loopless
matroid `M`, `M.chromaticNumber` is the greatest element of `{⌈|A| / r(A)⌉ | ∅ ≠ A ⊆ M.E}`. -/
theorem isGreatest_ceil_div_rk_chromaticNumber {α : Type*} (M : Matroid α) [M.Finite]
    [M.Loopless] (hE : M.E.Nonempty) :
    IsGreatest
      ((fun A : Set α ↦ (Nat.ceil ((A.ncard : ℝ) / (M.rk A : ℝ)) : ℕ∞)) ''
        {A : Set α | A ⊆ M.E ∧ A.Nonempty})
      M.chromaticNumber := by
  obtain ⟨k, A, hAE, hAne, hχ, hk, hmax⟩ :=
    Matroid.exists_isGreatest_ceil_div_rk_eq_chromaticNumber M hE
  refine ⟨⟨A, ⟨hAE, hAne⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [← hk, hχ]
  · rintro _ ⟨B, ⟨hBE, hBne⟩, rfl⟩
    rw [hχ, Nat.cast_le]
    exact hmax B hBE hBne

/-- **Edmonds' Min--Max Formula (`ℕ` attainment form)**: on any nonempty finite loopless matroid
`M`, `M.chromaticNumber` equals `(k : ℕ∞)` where `k : ℕ` is the greatest element of
`{⌈|A| / r(A)⌉ | ∅ ≠ A ⊆ M.E}`. -/
theorem exists_nat_isGreatest_ceil_div_rk_chromaticNumber {α : Type*} (M : Matroid α) [M.Finite]
    [M.Loopless] (hE : M.E.Nonempty) :
    ∃ k : ℕ,
      M.chromaticNumber = (k : ℕ∞) ∧
      IsGreatest
        ((fun A : Set α ↦ Nat.ceil ((A.ncard : ℝ) / (M.rk A : ℝ))) ''
          {A : Set α | A ⊆ M.E ∧ A.Nonempty})
        k := by
  obtain ⟨k, A, hAE, hAne, hχ, hk, hmax⟩ :=
    Matroid.exists_isGreatest_ceil_div_rk_eq_chromaticNumber M hE
  refine ⟨k, hχ, ⟨A, ⟨hAE, hAne⟩, hk.symm⟩, ?_⟩
  rintro _ ⟨B, ⟨hBE, hBne⟩, rfl⟩
  exact hmax B hBE hBne

/-- **Edmonds' Min--Max Formula (`sSup` form)**: for any finite loopless matroid `M`,
`M.chromaticNumber` equals the supremum of `⌈|A| / r(A)⌉` over nonempty subsets `A ⊆ M.E`. -/
theorem chromaticNumber_eq_sSup_ceil_div_rk {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] :
    M.chromaticNumber =
      ((sSup ((fun A : Set α ↦ Nat.ceil ((A.ncard : ℝ) / (M.rk A : ℝ))) ''
        {A : Set α | A ⊆ M.E ∧ A.Nonempty}) : ℕ) : ℕ∞) :=
  Matroid.chromaticNumber_eq_sSup_ceil_div_rk M

/-- **Seymour's Matroid List-Coloring Equality**: every finite matroid `M` satisfies
`M.listChromaticNumber = M.chromaticNumber`. -/
theorem listChromaticNumber_eq_chromaticNumber {α : Type*} (M : Matroid α) [M.Finite] :
    M.listChromaticNumber = M.chromaticNumber :=
  Matroid.listChromaticNumber_eq_chromaticNumber M

end IntroductoryResults

/-! ### 2. Matroid Union Theorem (`\label{Theorem MUT}`, `main.tex` lines 106–109) -/

section MatroidUnionTheorem

/-- **Matroid Union Theorem (`IsLeast` attainment form)**: for a finite family
`M : Fin t → Matroid α` of finite matroids and any subset `A ⊆ ⋃ i, (M i).E`, the rank
`(Matroid.finUnion M).rk A` is the least value of `(∑ i, (M i).rk (X ∩ (M i).E)) + (A \ X).ncard`
over all subsets `X ⊆ A`. -/
theorem matroid_union_rk_isLeast {α : Type*} {t : ℕ} (M : Fin t → Matroid α)
    [∀ i, (M i).Finite] {A : Set α} (hA : A ⊆ ⋃ i, (M i).E) :
    IsLeast
      ((fun X : Set α ↦ (∑ i : Fin t, (M i).rk (X ∩ (M i).E)) + (A \ X).ncard) ''
        {X : Set α | X ⊆ A})
      ((Matroid.finUnion M).rk A) := by
  have hAE : A ∩ ⋃ i, (M i).E = A := inter_eq_self_of_subset_left hA
  have hrk_inter : ∀ (X : Set α) (i : Fin t), (M i).rk (X ∩ (M i).E) = (M i).rk X :=
    fun X i ↦ (M i).rk_inter_ground X
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hX, hXeq⟩ := Matroid.exists_finUnion_rk_eq M A
    rw [hAE] at hX hXeq
    refine ⟨X, hX, ?_⟩
    simp_rw [hrk_inter]
    exact hXeq.symm
  · rintro _ ⟨X, hXA : X ⊆ A, rfl⟩
    have hXsub : X ⊆ A ∩ ⋃ i, (M i).E := by
      rw [hAE]; exact hXA
    have hle := Matroid.finUnion_rk_le M hXsub
    rw [hAE] at hle
    simp_rw [hrk_inter]
    exact hle

/-- **Matroid Union Theorem (`sInf` form)**: for `M : Fin t → Matroid α` with each `M i` finite and
any subset `A ⊆ ⋃ i, (M i).E`, `(Matroid.finUnion M).rk A` equals the infimum of
`(∑ i, (M i).rk (X ∩ (M i).E)) + (A \ X).ncard` over `X ⊆ A`. -/
theorem matroid_union_rk_eq {α : Type*} {t : ℕ} (M : Fin t → Matroid α)
    [∀ i, (M i).Finite] {A : Set α} (hA : A ⊆ ⋃ i, (M i).E) :
    (Matroid.finUnion M).rk A =
      sInf ((fun X : Set α ↦ (∑ i : Fin t, (M i).rk (X ∩ (M i).E)) + (A \ X).ncard) ''
        {X : Set α | X ⊆ A}) := by
  have hLeast := matroid_union_rk_isLeast M hA
  let S : Set ℕ :=
    (fun X : Set α ↦ (∑ i : Fin t, (M i).rk (X ∩ (M i).E)) + (A \ X).ncard) ''
      {X : Set α | X ⊆ A}
  have hne : S.Nonempty := ⟨_, hLeast.1⟩
  have hbdd : BddBelow S := ⟨(Matroid.finUnion M).rk A, hLeast.2⟩
  exact le_antisymm (le_csInf hne hLeast.2) (csInf_le hbdd hLeast.1)

end MatroidUnionTheorem

/-! ### 3. Matroid Colorability Rank Criterion (`\label{Corollary MUT}`, `main.tex` lines 111–117)
-/

section ColorabilityRankCriterion

/-- **Matroid Colorability Rank Criterion (`ℕ`-multiplicative form)**: for any finite matroid `M`
and `k : ℕ`, `M.chromaticNumber ≤ k` if and only if `X.ncard ≤ k * M.rk X` for every subset
`X ⊆ M.E`, proved directly by specializing `matroid_union_rk_isLeast` to `k` copies of `M`. -/
theorem chromaticNumber_le_iff_ncard_le_mul_rk {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ) :
    M.chromaticNumber ≤ (k : ℕ∞) ↔ ∀ X ⊆ M.E, X.ncard ≤ k * M.rk X := by
  rw [Matroid.chromaticNumber_le_iff_colorable]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Matroid.colorable_zero_iff]
    refine ⟨fun hE X hXE ↦ ?_, fun h ↦ ?_⟩
    · have hX0 : X = ∅ := subset_empty_iff.mp (hE ▸ hXE)
      rw [hX0, ncard_empty, zero_mul]
    · have h0 := h M.E Subset.rfl
      rw [zero_mul, Nat.le_zero] at h0
      exact (ncard_eq_zero (s := M.E) M.ground_finite).mp h0
  · let Mk : Fin k → Matroid α := fun _ ↦ M
    have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hUE : (⋃ i : Fin k, (Mk i).E) = M.E := iUnion_const M.E
    have hME : M.E ⊆ ⋃ i : Fin k, (Mk i).E := hUE.symm.subset
    have hLeast := matroid_union_rk_isLeast Mk hME
    rw [Matroid.colorable_iff]
    have hIndep_iff :
        (∃ Is : Fin k → Set α, (∀ i : Fin k, M.Indep (Is i)) ∧ ⋃ i, Is i = M.E) ↔
          (Matroid.finUnion Mk).Indep M.E := by
      rw [Matroid.finUnion_indep_iff]
      exact ⟨fun ⟨Is, hIs, hEq⟩ ↦ ⟨Is, hIs, hEq.symm⟩,
        fun ⟨Is, hIs, hEq⟩ ↦ ⟨Is, hIs, hEq.symm⟩⟩
    rw [hIndep_iff]
    constructor
    · intro hIndep X hXE
      have hrkE : (Matroid.finUnion Mk).rk M.E = M.E.ncard := hIndep.rk_eq_ncard
      have hlb := hLeast.2 ⟨X, hXE, rfl⟩
      dsimp only at hlb
      have hsum : (∑ i : Fin k, (Mk i).rk (X ∩ (Mk i).E)) = k * M.rk X := by
        simp only [Mk, inter_eq_self_of_subset_left hXE, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      rw [hsum, hrkE] at hlb
      have hsplit := Set.ncard_sdiff_add_ncard_of_subset hXE M.ground_finite
      omega
    · intro hall
      obtain ⟨X, hXE : X ⊆ M.E, hXeq⟩ := hLeast.1
      dsimp only at hXeq
      have hsum : (∑ i : Fin k, (Mk i).rk (X ∩ (Mk i).E)) = k * M.rk X := by
        simp only [Mk, inter_eq_self_of_subset_left hXE, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      rw [hsum] at hXeq
      have hXle : X.ncard ≤ k * M.rk X := hall X hXE
      have hsplit := Set.ncard_sdiff_add_ncard_of_subset hXE M.ground_finite
      have hE_le : M.E.ncard ≤ (Matroid.finUnion Mk).rk M.E := by omega
      obtain ⟨B, hB⟩ := (Matroid.finUnion Mk).exists_isBasis' M.E
      have hBeq : B = M.E :=
        eq_of_subset_of_ncard_le hB.subset (hB.rk_eq_ncard ▸ hE_le) M.ground_finite
      exact hBeq ▸ hB.indep

/-- **Matroid Colorability Fractional Rank Criterion**: for any finite matroid `M` and `0 < k`,
`M.chromaticNumber ≤ k` if and only if every subset `X ⊆ M.E` satisfies
`(1 / k) * |X| ≤ r(X)`. -/
theorem chromaticNumber_le_iff_inv_mul_ncard_le_rk {α : Type*} (M : Matroid α) [M.Finite]
    {k : ℕ} (hk : 0 < k) :
    M.chromaticNumber ≤ (k : ℕ∞) ↔
      ∀ X ⊆ M.E, (1 / (k : ℝ)) * (X.ncard : ℝ) ≤ (M.rk X : ℝ) := by
  rw [chromaticNumber_le_iff_ncard_le_mul_rk]
  refine forall₂_congr fun X _ ↦ ?_
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [one_div, inv_mul_le_iff₀ hkpos]
  exact_mod_cast Iff.rfl

end ColorabilityRankCriterion

/-! ### 4. System List-Coloring Theorem -/

section SystemListColoring

/-- A map `f : E → C` is a **system list coloring** of a `C`-indexed matroid system `N` on ground
set `E` from list assignment `L : E → Finset C` if `f e ∈ L e` for every `e : E` and each color
class `{e ∈ E | f e = c}` is independent in `N c`. -/
def IsSystemListColoring {α C : Type*} (N : C → Matroid α) (E : Set α)
    (L : E → Finset C) (f : E → C) : Prop :=
  (∀ e : E, f e ∈ L e) ∧ ∀ c : C, (N c).Indep {e : α | ∃ h : e ∈ E, f ⟨e, h⟩ = c}

/-- Unfolding equivalence for `IsSystemListColoring`. -/
theorem isSystemListColoring_def {α C : Type*} (N : C → Matroid α) (E : Set α)
    (L : E → Finset C) (f : E → C) :
    IsSystemListColoring N E L f ↔
      (∀ e : E, f e ∈ L e) ∧ ∀ c : C, (N c).Indep {e : α | ∃ h : e ∈ E, f ⟨e, h⟩ = c} :=
  Iff.rfl

/-- Simp unfolding equivalence for `IsSystemListColoring`. -/
@[simp, grind =]
theorem isSystemListColoring_iff {α C : Type*} (N : C → Matroid α) (E : Set α)
    (L : E → Finset C) (f : E → C) :
    IsSystemListColoring N E L f ↔
      (∀ e : E, f e ∈ L e) ∧ ∀ c : C, (N c).Indep {e : α | ∃ h : e ∈ E, f ⟨e, h⟩ = c} :=
  Iff.rfl

/-- A system list coloring `f` is equivalently a cooperative coloring of `N` on `E` satisfying
`∀ e : E, f e ∈ L e`. -/
theorem isSystemListColoring_iff_isCooperativeColoring {α C : Type*} (N : C → Matroid α)
    (E : Set α) (L : E → Finset C) (f : E → C) :
    IsSystemListColoring N E L f ↔ (∀ e : E, f e ∈ L e) ∧ Matroid.IsCooperativeColoring N E f := by
  rw [isSystemListColoring_iff, Matroid.isCooperativeColoring_iff]

/-- Double-counting identity for size-`k` lists on a finite ground set `E`: for any `X ⊆ E` and
`E_i = {e ∈ E | i ∈ L e}`, `∑ i : Fin t, |X ∩ E_i| = k * |X|`. -/
private lemma sum_inter_list_ncard_eq_mul_ncard {α : Type*} {t k : ℕ} {E X : Set α}
    (hE_fin : E.Finite) (hXE : X ⊆ E) (L : E → Finset (Fin t))
    (hL : ∀ e : E, (L e).card = k) :
    ∑ i : Fin t, (X ∩ {e : α | ∃ he : e ∈ E, i ∈ L ⟨e, he⟩}).ncard = k * X.ncard := by
  classical
  let _ : Fintype E := hE_fin.fintype
  let Xf : Finset E := Finset.univ.filter (fun e : E ↦ e.1 ∈ X)
  have hX_eq : X = Subtype.val '' (Xf : Set E) := by
    ext x
    simp only [Xf, Finset.coe_filter, Finset.mem_univ, true_and, mem_image, mem_ofPred_eq,
      Subtype.exists]
    exact ⟨fun hx ↦ ⟨x, hXE hx, hx, rfl⟩, fun ⟨_, _, hx, rfl⟩ ↦ hx⟩
  have hX_ncard : X.ncard = Xf.card := by
    rw [hX_eq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hXi_eq : ∀ i : Fin t,
      X ∩ {e : α | ∃ he : e ∈ E, i ∈ L ⟨e, he⟩} =
        Subtype.val '' ((Xf.filter (fun e : E ↦ i ∈ L e) : Finset E) : Set E) := by
    intro i
    ext x
    simp only [Xf, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, mem_inter_iff,
      mem_ofPred_eq, mem_image, Subtype.exists]
    exact ⟨fun ⟨hx, hxE, hi⟩ ↦ ⟨x, hxE, ⟨hx, hi⟩, rfl⟩,
      fun ⟨_, hxE, ⟨hx, hi⟩, rfl⟩ ↦ ⟨hx, hxE, hi⟩⟩
  have hXi_ncard : ∀ i : Fin t,
      (X ∩ {e : α | ∃ he : e ∈ E, i ∈ L ⟨e, he⟩}).ncard =
        ∑ e ∈ Xf, if i ∈ L e then 1 else 0 := fun i ↦ by
    rw [hXi_eq i, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
      Finset.card_filter]
  simp_rw [hXi_ncard]
  rw [Finset.sum_comm]
  calc
    ∑ e ∈ Xf, ∑ i : Fin t, (if i ∈ L e then 1 else 0)
        = ∑ e ∈ Xf, (L e).card := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ _e ∈ Xf, k := Finset.sum_congr rfl fun e _ ↦ hL e
    _ = k * X.ncard := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, hX_ncard]

/-- **Matroid-System List-Coloring Theorem**: let `0 < t` and let `N : Fin t → Matroid α` be finite
matroids on a common ground set `E` with `(N i).chromaticNumber ≤ k` for every `i : Fin t`. For any
list assignment `L : E → Finset (Fin t)` with `(L e).card = k` for all `e : E`, there exists a
coloring `f : E → Fin t` such that `f e ∈ L e` for all `e : E` and `{e ∈ E | f e = i}` is
independent in `N i` for every `i : Fin t`. -/
theorem exists_system_list_coloring {α : Type*} {t k : ℕ} (ht : 0 < t)
    {E : Set α} (N : Fin t → Matroid α) [∀ i, (N i).Finite]
    (hE : ∀ i : Fin t, (N i).E = E)
    (hχ : ∀ i : Fin t, (N i).chromaticNumber ≤ (k : ℕ∞))
    (L : E → Finset (Fin t)) (hL : ∀ e : E, (L e).card = k) :
    ∃ f : E → Fin t,
      (∀ e : E, f e ∈ L e) ∧
      ∀ i : Fin t, (N i).Indep {e : α | ∃ h : e ∈ E, f ⟨e, h⟩ = i} := by
  classical
  let i₀ : Fin t := ⟨0, ht⟩
  have hE_fin : E.Finite := hE i₀ ▸ (N i₀).ground_finite
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcol0 : (N i₀).Colorable 0 :=
      (Matroid.chromaticNumber_le_iff_colorable (N i₀)).mp (hχ i₀)
    have hE_empty : E = ∅ := hE i₀ ▸ (Matroid.colorable_zero_iff (N i₀)).mp hcol0
    refine ⟨fun e ↦ False.elim (by rw [hE_empty] at e; exact notMem_empty e.1 e.2),
      fun e ↦ False.elim (by rw [hE_empty] at e; exact notMem_empty e.1 e.2), fun i ↦ ?_⟩
    have hemp :
        {e : α | ∃ h : e ∈ E,
          (False.elim (by rw [hE_empty] at h; exact notMem_empty e h) : Fin t) = i} = ∅ := by
      ext e; simp [hE_empty]
    rw [hemp]
    exact (N i).empty_indep
  · -- Step 1: Restrict each `N i` to `E_i = {e ∈ E | i ∈ L e}`.
    let Ei : Fin t → Set α := fun i ↦ {e : α | ∃ he : e ∈ E, i ∈ L ⟨e, he⟩}
    let Mi : Fin t → Matroid α := fun i ↦ (N i) ↾ Ei i
    have hEi_sub : ∀ i : Fin t, Ei i ⊆ E := fun _ _ h ↦ h.1
    have _ : ∀ i : Fin t, (Mi i).Finite := fun i ↦
      Matroid.restrict_finite (hE_fin.subset (hEi_sub i))
    have hMi_χ : ∀ i : Fin t, (Mi i).chromaticNumber ≤ (k : ℕ∞) := fun i ↦ by
      have hsub_ground : Ei i ⊆ (N i).E := hE i ▸ hEi_sub i
      exact (Matroid.chromaticNumber_restrict_le hsub_ground).trans (hχ i)
    have hUnion_ground : (⋃ i : Fin t, (Mi i).E) = E := by
      ext e
      simp only [Mi, Ei, restrict_ground_eq, mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ?_⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hL ⟨e, he⟩]; exact hk)
      exact ⟨i, he, hi⟩
    -- Step 2 (eq. (2.2)): Apply the Matroid Union Theorem to `M = finUnion Mi` on `E`.
    let M : Matroid α := Matroid.finUnion Mi
    obtain ⟨X, hXE : X ⊆ E, h_eq_2_2⟩ :=
      (matroid_union_rk_isLeast Mi hUnion_ground.symm.subset).1
    have h_eq_2_2' : M.rk E = (∑ i : Fin t, (Mi i).rk (X ∩ Ei i)) + (E \ X).ncard := by
      simpa only [M, Mi, restrict_ground_eq] using h_eq_2_2.symm
    -- Step 3 (eq. (2.3)): Apply the fractional colorability rank criterion to each `Mi i`.
    have h_eq_2_3 : ∀ i : Fin t,
        (1 / (k : ℝ)) * ((X ∩ Ei i).ncard : ℝ) ≤ ((Mi i).rk (X ∩ Ei i) : ℝ) := fun i ↦ by
      have hsub : X ∩ Ei i ⊆ (Mi i).E := by
        rw [show (Mi i).E = Ei i from restrict_ground_eq]
        exact inter_subset_right
      exact (chromaticNumber_le_iff_inv_mul_ncard_le_rk (Mi i) hk).mp (hMi_χ i) (X ∩ Ei i) hsub
    -- Step 4 (eq. (2.4)): Sum over `i = 1, ..., t`.
    have h_eq_2_4 :
        (1 / (k : ℝ)) * (∑ i : Fin t, ((X ∩ Ei i).ncard : ℝ)) + ((E \ X).ncard : ℝ) ≤
          (M.rk E : ℝ) := by
      have hsum_le :
          (1 / (k : ℝ)) * (∑ i : Fin t, ((X ∩ Ei i).ncard : ℝ)) ≤
            ∑ i : Fin t, ((Mi i).rk (X ∩ Ei i) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ h_eq_2_3 i
      have h_eq_real :
          (M.rk E : ℝ) =
            (∑ i : Fin t, ((Mi i).rk (X ∩ Ei i) : ℝ)) + ((E \ X).ncard : ℝ) := by
        exact_mod_cast h_eq_2_2'
      linarith
    -- Step 5 (eq. (2.5)): Double-count element-color incidences across `L`.
    have h_eq_2_5 : ∑ i : Fin t, (X ∩ Ei i).ncard = k * X.ncard :=
      sum_inter_list_ncard_eq_mul_ncard hE_fin hXE L hL
    -- Step 6 (eq. (2.6)): Deduce `(E.ncard : ℝ) ≤ (M.rk E : ℝ)`, hence `M.Indep E`.
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hsplit_nat : (E \ X).ncard + X.ncard = E.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hXE hE_fin
    have h_eq_2_6 : (E.ncard : ℝ) ≤ (M.rk E : ℝ) := by
      have hsum_real :
          (∑ i : Fin t, ((X ∩ Ei i).ncard : ℝ)) = (k : ℝ) * (X.ncard : ℝ) := by
        exact_mod_cast h_eq_2_5
      have hsplit_real : (X.ncard : ℝ) + ((E \ X).ncard : ℝ) = (E.ncard : ℝ) := by
        have h' : ((E \ X).ncard : ℝ) + (X.ncard : ℝ) = (E.ncard : ℝ) := by
          exact_mod_cast hsplit_nat
        linarith
      calc
        (E.ncard : ℝ) = (X.ncard : ℝ) + ((E \ X).ncard : ℝ) := hsplit_real.symm
        _ = (1 / (k : ℝ)) * ((k : ℝ) * (X.ncard : ℝ)) + ((E \ X).ncard : ℝ) := by
              rw [one_div, inv_mul_cancel_left₀ hk_ne]
        _ = (1 / (k : ℝ)) * (∑ i : Fin t, ((X ∩ Ei i).ncard : ℝ)) + ((E \ X).ncard : ℝ) := by
              rw [hsum_real]
        _ ≤ (M.rk E : ℝ) := h_eq_2_4
    have hE_le_rk : E.ncard ≤ M.rk E := Nat.cast_le.mp h_eq_2_6
    obtain ⟨B, hB⟩ := M.exists_isBasis' E
    have hB_eq : B = E :=
      eq_of_subset_of_ncard_le hB.subset (hB.rk_eq_ncard ▸ hE_le_rk) hE_fin
    have hM_indep : M.Indep E := hB_eq ▸ hB.indep
    -- Step 7: Partition `E` into pairwise disjoint sets `A i` independent in `Mi i = (N i) ↾ Ei i`
    -- and set `f(e) = i` whenever `e ∈ A i`.
    obtain ⟨A, hA_indep, hA_disj, hA_union⟩ :=
      (Matroid.finUnion_indep_iff_pairwiseDisjoint Mi).mp hM_indep
    have hmem : ∀ e : E, ∃ i : Fin t, e.1 ∈ A i := fun e ↦
      mem_iUnion.mp (hA_union ▸ e.2)
    let f : E → Fin t := fun e ↦ Classical.choose (hmem e)
    have hf_mem : ∀ e : E, e.1 ∈ A (f e) := fun e ↦
      Classical.choose_spec (hmem e)
    have hf_eq_iff : ∀ (e : E) (i : Fin t), f e = i ↔ e.1 ∈ A i := by
      intro e i
      refine ⟨fun h ↦ h ▸ hf_mem e, fun hei ↦ ?_⟩
      by_contra hne
      exact disjoint_left.mp (hA_disj hne) (hf_mem e) hei
    refine ⟨f, fun e ↦ ?_, fun i ↦ ?_⟩
    · have heEi : e.1 ∈ Ei (f e) :=
        (restrict_indep_iff.mp (hA_indep (f e))).2 (hf_mem e)
      obtain ⟨he', hiL⟩ := heEi
      exact hiL
    · have hclass_eq : {e : α | ∃ h : e ∈ E, f ⟨e, h⟩ = i} = A i := by
        ext e
        simp only [mem_ofPred_eq]
        refine ⟨fun ⟨he, hfe⟩ ↦ (hf_eq_iff ⟨e, he⟩ i).mp hfe, fun hei ↦ ?_⟩
        have heE : e ∈ E := hEi_sub i ((restrict_indep_iff.mp (hA_indep i)).2 hei)
        exact ⟨heE, (hf_eq_iff ⟨e, heE⟩ i).mpr hei⟩
      rw [hclass_eq]
      exact (restrict_indep_iff.mp (hA_indep i)).1

/-- Bundled `IsSystemListColoring` form of `exists_system_list_coloring`. -/
theorem exists_systemListColoring {α : Type*} {t k : ℕ} (ht : 0 < t)
    {E : Set α} (N : Fin t → Matroid α) [∀ i, (N i).Finite]
    (hE : ∀ i : Fin t, (N i).E = E)
    (hχ : ∀ i : Fin t, (N i).chromaticNumber ≤ (k : ℕ∞))
    (L : E → Finset (Fin t)) (hL : ∀ e : E, (L e).card = k) :
    ∃ f : E → Fin t, IsSystemListColoring N E L f :=
  exists_system_list_coloring ht N hE hχ L hL

/-- Positive-`k` specialization of `exists_system_list_coloring` under `0 < k` and `k ≤ t`
(deriving `0 < t` automatically). -/
theorem exists_system_list_coloring_of_pos {α : Type*} {t k : ℕ} (hk : 0 < k) (hkt : k ≤ t)
    {E : Set α} (N : Fin t → Matroid α) [∀ i, (N i).Finite]
    (hE : ∀ i : Fin t, (N i).E = E)
    (hχ : ∀ i : Fin t, (N i).chromaticNumber ≤ (k : ℕ∞))
    (L : E → Finset (Fin t)) (hL : ∀ e : E, (L e).card = k) :
    ∃ f : E → Fin t, IsSystemListColoring N E L f :=
  exists_system_list_coloring (Nat.lt_of_lt_of_le hk hkt) N hE hχ L hL

/-- Ambient-list variant of `exists_system_list_coloring` for list assignments
`L : α → Finset (Fin t)` satisfying `(L e).card = k` on `E`. -/
theorem exists_system_list_coloring_ambient {α : Type*} {t k : ℕ} (ht : 0 < t)
    {E : Set α} (N : Fin t → Matroid α) [∀ i, (N i).Finite]
    (hE : ∀ i : Fin t, (N i).E = E)
    (hχ : ∀ i : Fin t, (N i).chromaticNumber ≤ (k : ℕ∞))
    (L : α → Finset (Fin t)) (hL : ∀ e ∈ E, (L e).card = k) :
    ∃ f : E → Fin t,
      (∀ e : E, f e ∈ L e.1) ∧
      ∀ i : Fin t, (N i).Indep {e : α | ∃ h : e ∈ E, f ⟨e, h⟩ = i} :=
  exists_system_list_coloring ht N hE hχ (fun e ↦ L e.1) fun e ↦ hL e.1 e.2

end SystemListColoring

/-! ### 5. Cooperative Coloring of Matroid Systems -/

section CooperativeColoringCorollary

/-- **Cooperative Coloring Theorem for Matroid Systems**: for `0 < k`, every system of `k` finite
`k`-colorable matroids `M : Fin k → Matroid α` on a common ground set `E` admits a cooperative
coloring, obtained by taking `t = k` and `L e = Finset.univ` in `exists_system_list_coloring`. -/
theorem hasCooperativeColoring_of_colorable {α : Type*} {k : ℕ} (hk : 0 < k)
    {E : Set α} (M : Fin k → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin k, (M i).E = E)
    (hcol : ∀ i : Fin k, (M i).Colorable k) :
    Matroid.HasCooperativeColoring M E := by
  have hχ : ∀ i : Fin k, (M i).chromaticNumber ≤ (k : ℕ∞) := fun i ↦
    (hcol i).chromaticNumber_le
  let L : E → Finset (Fin k) := fun _ ↦ Finset.univ
  have hL : ∀ e : E, (L e).card = k := fun _ ↦ Finset.card_fin k
  obtain ⟨f, -, hf_indep⟩ := exists_system_list_coloring hk M hE hχ L hL
  rw [Matroid.hasCooperativeColoring_iff]
  exact ⟨f, (Matroid.isCooperativeColoring_iff M E f).mpr hf_indep⟩

/-- Chromatic-number form of `hasCooperativeColoring_of_colorable`: for `0 < k`, any `k` finite
matroids on `E` each with chromatic number at most `k` admit a cooperative coloring. -/
theorem hasCooperativeColoring_of_chromaticNumber_le {α : Type*} {k : ℕ} (hk : 0 < k)
    {E : Set α} (M : Fin k → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin k, (M i).E = E)
    (hχ : ∀ i : Fin k, (M i).chromaticNumber ≤ (k : ℕ∞)) :
    Matroid.HasCooperativeColoring M E :=
  hasCooperativeColoring_of_colorable hk M hE fun i ↦
    (Matroid.chromaticNumber_le_iff_colorable (M i)).mp (hχ i)

/-- Extended cooperative coloring criterion covering `k = 0` when `E = ∅`. -/
theorem hasCooperativeColoring_of_colorable_or_eq_empty {α : Type*} {k : ℕ} {E : Set α}
    (hk : 0 < k ∨ E = ∅)
    (M : Fin k → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin k, (M i).E = E)
    (hcol : ∀ i : Fin k, (M i).Colorable k) :
    Matroid.HasCooperativeColoring M E := by
  rcases hk with hkpos | rfl
  · exact hasCooperativeColoring_of_colorable hkpos M hE hcol
  · rw [Matroid.hasCooperativeColoring_iff]
    refine ⟨fun e ↦ False.elim (notMem_empty e.1 e.2), ?_⟩
    rw [Matroid.isCooperativeColoring_iff]
    intro i
    have hemp :
        {e : α | ∃ h : e ∈ (∅ : Set α), False.elim (notMem_empty e h) = i} = ∅ := by
      ext e; simp
    rw [hemp]
    exact (M i).empty_indep

end CooperativeColoringCorollary

/-! ### 6. Arboricity and Edge-Permutation Forest Decompositions (`main.tex` line 157) -/

section ArboricityEdgePermutations

private lemma restrict_ofSimpleGraph_eq_fromEdgeSet {V : Type*} {G : SimpleGraph V}
    {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).restrict A = Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet A) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink,
    SimpleGraph.edgeSet_fromEdgeSet_of_subset hA]
  exact ⟨fun ⟨heA, he_eq, _⟩ ↦ ⟨he_eq, heA⟩, fun ⟨he_eq, heA⟩ ↦ ⟨heA, he_eq, hA heA⟩⟩

private lemma cycleMatroid_indep_iff_fromEdgeSet_isAcyclic {V : Type*} {G : SimpleGraph V}
    {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).cycleMatroid.Indep A ↔ (SimpleGraph.fromEdgeSet A).IsAcyclic := by
  rw [Graph.cycleMatroid_indep_iff, Graph.edgeSet_ofSimpleGraph,
    restrict_ofSimpleGraph_eq_fromEdgeSet hA, Graph.isForest_ofSimpleGraph_iff]
  exact and_iff_right hA

private def cycleMatroidEdgeEquiv {V : Type*} (G : SimpleGraph V)
    (π : Equiv.Perm G.edgeSet) :
    (Graph.ofSimpleGraph G).cycleMatroid.E ≃ G.edgeSet where
  toFun := fun ⟨e, he⟩ ↦ π.symm ⟨e, by
    rwa [Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph] at he⟩
  invFun y := ⟨(π y).1, by
    rw [Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph]
    exact (π y).2⟩
  left_inv := fun ⟨_, _⟩ ↦ by ext; simp
  right_inv y := by simp

/-- Pullback of the graphic cycle matroid of `G` along an edge-set permutation `π`, whose
independent subsets `J ⊆ G.edgeSet` are precisely those whose `π`-image forms a forest in `G`. -/
private noncomputable def permutedCycleMatroid {V : Type*} (G : SimpleGraph V)
    (π : Equiv.Perm G.edgeSet) : Matroid (Sym2 V) :=
  (Graph.ofSimpleGraph G).cycleMatroid.mapSetEquiv (cycleMatroidEdgeEquiv G π)

private lemma permutedCycleMatroid_ground {V : Type*} (G : SimpleGraph V)
    (π : Equiv.Perm G.edgeSet) :
    (permutedCycleMatroid G π).E = G.edgeSet :=
  Matroid.mapSetEquiv.ground _ _

private lemma permutedCycleMatroid_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    (π : Equiv.Perm G.edgeSet) :
    (permutedCycleMatroid G π).Finite :=
  ⟨by rw [permutedCycleMatroid_ground]; exact Set.toFinite G.edgeSet⟩

private noncomputable def cycleMatroidIsoPermuted {V : Type*} (G : SimpleGraph V)
    (π : Equiv.Perm G.edgeSet) :
    (Graph.ofSimpleGraph G).cycleMatroid.Iso (permutedCycleMatroid G π) := by
  refine Matroid.Iso.ofForallIndep (cycleMatroidEdgeEquiv G π) fun I ↦ ?_
  change (Graph.ofSimpleGraph G).cycleMatroid.Indep (Subtype.val '' I) ↔
    ((Graph.ofSimpleGraph G).cycleMatroid.mapSetEquiv (cycleMatroidEdgeEquiv G π)).Indep
      (Subtype.val '' (cycleMatroidEdgeEquiv G π '' I))
  rw [Matroid.mapSetEquiv_indep_iff]
  have hsub : Subtype.val '' (cycleMatroidEdgeEquiv G π '' I) ⊆ G.edgeSet := by
    rintro _ ⟨y, _, rfl⟩; exact y.2
  have hpre :
      (Subtype.val ⁻¹' (Subtype.val '' (cycleMatroidEdgeEquiv G π '' I)) : Set G.edgeSet) =
        cycleMatroidEdgeEquiv G π '' I :=
    Set.preimage_image_eq _ Subtype.val_injective
  change _ ↔
    (Graph.ofSimpleGraph G).cycleMatroid.Indep
      (Subtype.val '' ((cycleMatroidEdgeEquiv G π).symm ''
        (Subtype.val ⁻¹' (Subtype.val '' (cycleMatroidEdgeEquiv G π '' I))))) ∧ _
  rw [hpre, (cycleMatroidEdgeEquiv G π).symm_image_image]
  exact (and_iff_left hsub).symm

private lemma permutedCycleMatroid_colorable {V : Type*} (G : SimpleGraph V)
    (π : Equiv.Perm G.edgeSet) {k : ℕ}
    (hcol : (Graph.ofSimpleGraph G).cycleMatroid.Colorable k) :
    (permutedCycleMatroid G π).Colorable k :=
  (Matroid.IsIso.colorable_iff ⟨cycleMatroidIsoPermuted G π⟩ k).mp hcol

private lemma permutedCycleMatroid_indep_isAcyclic {V : Type*} {G : SimpleGraph V}
    {π : Equiv.Perm G.edgeSet} {J : Set (Sym2 V)}
    (hJ : (permutedCycleMatroid G π).Indep J) :
    J ⊆ G.edgeSet ∧
      (SimpleGraph.fromEdgeSet
        (Subtype.val '' (π '' {e : G.edgeSet | e.1 ∈ J}))).IsAcyclic := by
  have hJ' :
      ((Graph.ofSimpleGraph G).cycleMatroid.mapSetEquiv (cycleMatroidEdgeEquiv G π)).Indep J :=
    hJ
  obtain ⟨hM₀_ind, hJsub⟩ := (Matroid.mapSetEquiv_indep_iff _ _).mp hJ'
  refine ⟨hJsub, ?_⟩
  have himg_eq :
      Subtype.val '' ((cycleMatroidEdgeEquiv G π).symm ''
          ({e : G.edgeSet | e.1 ∈ J})) =
        Subtype.val '' (π '' {e : G.edgeSet | e.1 ∈ J}) := by
    ext x
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨π z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(cycleMatroidEdgeEquiv G π).symm z, ⟨z, hz, rfl⟩, rfl⟩
  change (Graph.ofSimpleGraph G).cycleMatroid.Indep
    (Subtype.val '' ((cycleMatroidEdgeEquiv G π).symm '' {e : G.edgeSet | e.1 ∈ J})) at hM₀_ind
  rw [himg_eq] at hM₀_ind
  have himg_sub : Subtype.val '' (π '' {e : G.edgeSet | e.1 ∈ J}) ⊆ G.edgeSet := by
    rintro _ ⟨y, _, rfl⟩; exact y.2
  exact (cycleMatroid_indep_iff_fromEdgeSet_isAcyclic himg_sub).mp hM₀_ind

/-- **Symmetric `k`-Permutation Forest Partition Theorem**: for any finite simple graph `G` with
`arboricity G ≤ k` (`0 < k`) and any `k` permutations `π : Fin k → Equiv.Perm G.edgeSet`,
`G.edgeSet` partitions into `k` subsets `F i` such that `π i (F i)` is acyclic in `G` for every
`i : Fin k`. -/
theorem exists_acyclic_edgePartition_of_arboricity_le_fin {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) (hG : arboricity G ≤ k)
    (π : Fin k → Equiv.Perm G.edgeSet) :
    ∃ F : Fin k → Set (Sym2 V),
      (∀ i : Fin k, F i ⊆ G.edgeSet) ∧
      Pairwise (Disjoint on F) ∧
      (⋃ i : Fin k, F i = G.edgeSet) ∧
      ∀ i : Fin k,
        (SimpleGraph.fromEdgeSet
          (Subtype.val '' (π i '' {e : G.edgeSet | e.1 ∈ F i}))).IsAcyclic := by
  have hcol₀ : (Graph.ofSimpleGraph G).cycleMatroid.Colorable k :=
    SimpleGraph.arboricity_le_iff_cycleMatroid_colorable.mp hG
  let M : Fin k → Matroid (Sym2 V) := fun i ↦ permutedCycleMatroid G (π i)
  have _ : ∀ i : Fin k, (M i).Finite := fun i ↦ permutedCycleMatroid_finite G (π i)
  have hME : ∀ i : Fin k, (M i).E = G.edgeSet := fun i ↦ permutedCycleMatroid_ground G (π i)
  have hMcol : ∀ i : Fin k, (M i).Colorable k := fun i ↦
    permutedCycleMatroid_colorable G (π i) hcol₀
  obtain ⟨f, hf⟩ :=
    (Matroid.hasCooperativeColoring_iff M G.edgeSet).mp
      (hasCooperativeColoring_of_colorable hk M hME hMcol)
  rw [Matroid.isCooperativeColoring_iff] at hf
  let F : Fin k → Set (Sym2 V) := fun i ↦ {e : Sym2 V | ∃ h : e ∈ G.edgeSet, f ⟨e, h⟩ = i}
  refine ⟨F, fun i ↦ (permutedCycleMatroid_indep_isAcyclic (hf i)).1, ?_, ?_,
    fun i ↦ (permutedCycleMatroid_indep_isAcyclic (hf i)).2⟩
  · intro i j hij
    refine disjoint_left.mpr fun e ⟨_, hei⟩ ⟨_, hej⟩ ↦ hij ?_
    rw [← hei, ← hej]
  · ext e
    simp only [F, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨f ⟨e, he⟩, he, rfl⟩⟩

/-- **Arboricity `k ≥ 2` and `(k - 1)`-Permutations Forest Partition Theorem**: for any finite
simple graph `G` with `arboricity G ≤ k` (`2 ≤ k`) and any `k - 1` edge permutations
`π : Fin (k - 1) → Equiv.Perm G.edgeSet`, `G.edgeSet` partitions into `k` subsets
`F 0, ..., F (k - 1)` such that `F 0` is a forest in `G` and `π j (F (j + 1))` is a forest in `G`
for every `j : Fin (k - 1)`. -/
theorem exists_acyclic_edgePartition_of_arboricity_le {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) (hG : arboricity G ≤ k)
    (π : Fin (k - 1) → Equiv.Perm G.edgeSet) :
    ∃ F : Fin k → Set (Sym2 V),
      (∀ i : Fin k, F i ⊆ G.edgeSet) ∧
      Pairwise (Disjoint on F) ∧
      (⋃ i : Fin k, F i = G.edgeSet) ∧
      (SimpleGraph.fromEdgeSet (F ⟨0, by omega⟩)).IsAcyclic ∧
      ∀ j : Fin (k - 1),
        (SimpleGraph.fromEdgeSet
          (Subtype.val '' (π j '' {e : G.edgeSet | e.1 ∈ F ⟨j.1 + 1, by omega⟩}))).IsAcyclic := by
  let π' : Fin k → Equiv.Perm G.edgeSet := fun i ↦
    if hi : i.1 = 0 then Equiv.refl G.edgeSet else π ⟨i.1 - 1, by omega⟩
  obtain ⟨F, hF_sub, hF_disj, hF_union, hF_acyc⟩ :=
    exists_acyclic_edgePartition_of_arboricity_le_fin G (by omega : 0 < k) hG π'
  refine ⟨F, hF_sub, hF_disj, hF_union, ?_, fun j ↦ ?_⟩
  · have h0 := hF_acyc ⟨0, by omega⟩
    have hπ0 : π' ⟨0, by omega⟩ = Equiv.refl G.edgeSet := by simp [π']
    rw [hπ0] at h0
    have himg0 :
        Subtype.val ''
            (Equiv.refl G.edgeSet '' {e : G.edgeSet | e.1 ∈ F ⟨0, by omega⟩}) =
          F ⟨0, by omega⟩ := by
      have hrefl :
          Equiv.refl G.edgeSet '' {e : G.edgeSet | e.1 ∈ F ⟨0, by omega⟩} =
            {e : G.edgeSet | e.1 ∈ F ⟨0, by omega⟩} := by simp
      rw [hrefl]
      ext x
      simp only [mem_image, mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨_, _, hxF, rfl⟩ ↦ hxF,
        fun hxF ↦ ⟨x, hF_sub ⟨0, by omega⟩ hxF, hxF, rfl⟩⟩
    rwa [himg0] at h0
  · have hj := hF_acyc ⟨j.1 + 1, by omega⟩
    have hπj : π' ⟨j.1 + 1, by omega⟩ = π j := by simp [π']
    rwa [hπj] at hj

/-- Exact `arboricity G = k` specialization of `exists_acyclic_edgePartition_of_arboricity_le` for
`2 ≤ k` and `k - 1` edge permutations. -/
theorem exists_acyclic_edgePartition_of_arboricity_eq {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) (hG : arboricity G = k)
    (π : Fin (k - 1) → Equiv.Perm G.edgeSet) :
    ∃ F : Fin k → Set (Sym2 V),
      (∀ i : Fin k, F i ⊆ G.edgeSet) ∧
      Pairwise (Disjoint on F) ∧
      (⋃ i : Fin k, F i = G.edgeSet) ∧
      (SimpleGraph.fromEdgeSet (F ⟨0, by omega⟩)).IsAcyclic ∧
      ∀ j : Fin (k - 1),
        (SimpleGraph.fromEdgeSet
          (Subtype.val '' (π j '' {e : G.edgeSet | e.1 ∈ F ⟨j.1 + 1, by omega⟩}))).IsAcyclic :=
  exists_acyclic_edgePartition_of_arboricity_le G hk (le_of_eq hG) π

/-- **Arboricity `≤ 2` Single-Permutation Forest Decomposition**: for any finite simple graph `G`
with `arboricity G ≤ 2` and any permutation `π : Equiv.Perm G.edgeSet`, there exists a forest edge
set `F ⊆ G.edgeSet` such that `π(G.edgeSet \ F)` is also a forest in `G`. -/
theorem exists_acyclic_compl_perm_of_arboricity_le_two {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : arboricity G ≤ 2) (π : Equiv.Perm G.edgeSet) :
    ∃ F ⊆ G.edgeSet,
      (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
      (SimpleGraph.fromEdgeSet
        (Subtype.val '' (π '' {e : G.edgeSet | e.1 ∈ G.edgeSet \ F}))).IsAcyclic := by
  obtain ⟨P, hP_sub, hP_disj, hP_union, hP0_acyc, hP1_acyc⟩ :=
    exists_acyclic_edgePartition_of_arboricity_le G (le_rfl : 2 ≤ 2) hG (fun _ ↦ π)
  have hP1_eq : P 1 = G.edgeSet \ P 0 := by
    ext e
    simp only [mem_sdiff]
    refine ⟨fun he1 ↦ ⟨hP_sub 1 he1, disjoint_right.mp (hP_disj (by decide : (0 : Fin 2) ≠ 1)) he1⟩,
      fun ⟨heE, he0⟩ ↦ ?_⟩
    have heU : e ∈ ⋃ i : Fin 2, P i := hP_union.symm ▸ heE
    rw [mem_iUnion, Fin.exists_fin_two] at heU
    exact heU.resolve_left he0
  refine ⟨P 0, hP_sub 0, hP0_acyc, ?_⟩
  have h1 := hP1_acyc 0
  have hidx : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
  rw [hidx, hP1_eq] at h1
  exact h1

/-- **Arboricity `2` Single-Permutation Forest Decomposition**: if `G` is a finite simple graph with
`arboricity G = 2` and `π` is any permutation of `G.edgeSet`, then there is a forest
`F ⊆ G.edgeSet` in `G` such that `π(G.edgeSet \ F)` is also a forest in `G`. -/
theorem exists_acyclic_compl_perm_of_arboricity_eq_two {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : arboricity G = 2) (π : Equiv.Perm G.edgeSet) :
    ∃ F ⊆ G.edgeSet,
      (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
      (SimpleGraph.fromEdgeSet
        (Subtype.val '' (π '' {e : G.edgeSet | e.1 ∈ G.edgeSet \ F}))).IsAcyclic :=
  exists_acyclic_compl_perm_of_arboricity_le_two G (le_of_eq hG) π

end ArboricityEdgePermutations

/-! ### 7. Intended-Domain Joint Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Direct sum on `Fin 4` of a rank-`1` uniform matroid on `{a, b}` (`a ≠ b`) with the free matroid
on `{a, b}ᶜ`, having ground set `Set.univ` and unique circuit `{a, b}`. -/
private noncomputable def twoCircuitFreeOn (a b : Fin 4) : Matroid (Fin 4) :=
  (Matroid.unifOn ({a, b} : Set (Fin 4)) 1).disjointSum (Matroid.freeOn ({a, b} : Set (Fin 4))ᶜ)
    (by
      rw [Matroid.unifOn_ground, Matroid.freeOn_ground]
      exact disjoint_compl_right)

private lemma twoCircuitFreeOn_ground (a b : Fin 4) :
    (twoCircuitFreeOn a b).E = Set.univ := by
  change ((Matroid.unifOn ({a, b} : Set (Fin 4)) 1).disjointSum
    (Matroid.freeOn ({a, b} : Set (Fin 4))ᶜ) _).E = Set.univ
  rw [Matroid.disjointSum_ground_eq, Matroid.unifOn_ground, Matroid.freeOn_ground,
    union_compl_self]

private lemma twoCircuitFreeOn_indep_iff (a b : Fin 4) {I : Set (Fin 4)} :
    (twoCircuitFreeOn a b).Indep I ↔ (I ∩ {a, b}).encard ≤ 1 := by
  change ((Matroid.unifOn ({a, b} : Set (Fin 4)) 1).disjointSum
    (Matroid.freeOn ({a, b} : Set (Fin 4))ᶜ) _).Indep I ↔ _
  rw [Matroid.disjointSum_indep_iff, Matroid.unifOn_ground, Matroid.freeOn_ground,
    Matroid.unifOn_indep_iff, Matroid.freeOn_indep_iff, union_compl_self]
  exact ⟨fun h ↦ h.1.2,
    fun h ↦ ⟨⟨inter_subset_right, h⟩, inter_subset_right, subset_univ I⟩⟩

private lemma twoCircuitFreeOn_chromaticNumber {a b : Fin 4} (hab : a ≠ b) :
    (twoCircuitFreeOn a b).chromaticNumber = 2 := by
  have hcol2 : (twoCircuitFreeOn a b).Colorable 2 := by
    rw [Matroid.colorable_iff, twoCircuitFreeOn_ground]
    refine ⟨![({a} : Set (Fin 4))ᶜ, {a}], fun j ↦ ?_, ?_⟩
    · fin_cases j
      · change (twoCircuitFreeOn a b).Indep ({a} : Set (Fin 4))ᶜ
        rw [twoCircuitFreeOn_indep_iff]
        have hsub : ({a} : Set (Fin 4))ᶜ ∩ {a, b} ⊆ {b} := by
          intro x ⟨hxa, hxab⟩
          rcases hxab with rfl | hxb
          · exact (hxa rfl).elim
          · exact hxb
        exact (encard_le_encard hsub).trans (by rw [encard_singleton])
      · change (twoCircuitFreeOn a b).Indep {a}
        rw [twoCircuitFreeOn_indep_iff]
        exact (encard_le_encard inter_subset_left).trans (by rw [encard_singleton])
    · ext x
      simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← mem_union, compl_union_self]
  have hnot1 : ¬ (twoCircuitFreeOn a b).Colorable 1 := by
    rw [Matroid.colorable_one_iff, twoCircuitFreeOn_ground, twoCircuitFreeOn_indep_iff, univ_inter,
      encard_pair hab]
    norm_num
  let _ : (twoCircuitFreeOn a b).Finite := ⟨by rw [twoCircuitFreeOn_ground]; exact toFinite _⟩
  refine le_antisymm hcol2.chromaticNumber_le ?_
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Matroid.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra! hm2
  exact hnot1 (hm.mono (by omega : m ≤ 1))

/-- Concrete heterogeneous non-vacuity witness on `Fin 4` (`t = 3`, `k = 2`): three pairwise
distinct finite matroids `N 0, N 1, N 2` on `Set.univ : Set (Fin 4)`, each with exact chromatic
number `2`, together with a non-constant assignment `L` of size-`2` lists in `Fin 3`, jointly
satisfy all hypotheses of `exists_systemListColoring` and admit a valid system list coloring. -/
theorem exists_heterogeneous_system_list_coloring_fin_four :
    ∃ (N : Fin 3 → Matroid (Fin 4)) (_ : ∀ i, (N i).Finite)
      (L : ↥(Set.univ : Set (Fin 4)) → Finset (Fin 3)),
      (∀ i : Fin 3, (N i).E = Set.univ) ∧
      Pairwise (fun i j ↦ N i ≠ N j) ∧
      (∀ i : Fin 3, (N i).chromaticNumber = 2) ∧
      (∀ e : ↥(Set.univ : Set (Fin 4)), (L e).card = 2) ∧
      L ⟨0, trivial⟩ ≠ L ⟨1, trivial⟩ ∧
      ∃ f : ↥(Set.univ : Set (Fin 4)) → Fin 3, IsSystemListColoring N Set.univ L f := by
  let N : Fin 3 → Matroid (Fin 4) :=
    ![twoCircuitFreeOn 0 1, twoCircuitFreeOn 1 2, twoCircuitFreeOn 2 3]
  have hN_ground : ∀ i : Fin 3, (N i).E = Set.univ := fun i ↦ by
    fin_cases i <;> exact twoCircuitFreeOn_ground _ _
  have hN_fin : ∀ i : Fin 3, (N i).Finite := fun i ↦ ⟨by rw [hN_ground i]; exact toFinite _⟩
  have hN_χ : ∀ i : Fin 3, (N i).chromaticNumber = 2 := fun i ↦ by
    fin_cases i
    · exact twoCircuitFreeOn_chromaticNumber (by decide : (0 : Fin 4) ≠ 1)
    · exact twoCircuitFreeOn_chromaticNumber (by decide : (1 : Fin 4) ≠ 2)
    · exact twoCircuitFreeOn_chromaticNumber (by decide : (2 : Fin 4) ≠ 3)
  have h01_dep0 : ¬ (N 0).Indep {0, 1} := by
    change ¬ (twoCircuitFreeOn 0 1).Indep {0, 1}
    rw [twoCircuitFreeOn_indep_iff, inter_self, encard_pair (by decide : (0 : Fin 4) ≠ 1)]
    norm_num
  have h01_ind1 : (N 1).Indep {0, 1} := by
    change (twoCircuitFreeOn 1 2).Indep {0, 1}
    rw [twoCircuitFreeOn_indep_iff]
    have hsub : ({0, 1} ∩ {1, 2} : Set (Fin 4)) ⊆ {1} := by
      intro x ⟨hx1, hx2⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hx1 hx2 ⊢
      omega
    exact (encard_le_encard hsub).trans (by rw [encard_singleton])
  have h01_ind2 : (N 2).Indep {0, 1} := by
    change (twoCircuitFreeOn 2 3).Indep {0, 1}
    rw [twoCircuitFreeOn_indep_iff]
    have hemp : ({0, 1} ∩ {2, 3} : Set (Fin 4)) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      omega
    rw [hemp, encard_empty]
    exact zero_le
  have h12_dep1 : ¬ (N 1).Indep {1, 2} := by
    change ¬ (twoCircuitFreeOn 1 2).Indep {1, 2}
    rw [twoCircuitFreeOn_indep_iff, inter_self, encard_pair (by decide : (1 : Fin 4) ≠ 2)]
    norm_num
  have h12_ind2 : (N 2).Indep {1, 2} := by
    change (twoCircuitFreeOn 2 3).Indep {1, 2}
    rw [twoCircuitFreeOn_indep_iff]
    have hsub : ({1, 2} ∩ {2, 3} : Set (Fin 4)) ⊆ {2} := by
      intro x ⟨hx1, hx2⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hx1 hx2 ⊢
      omega
    exact (encard_le_encard hsub).trans (by rw [encard_singleton])
  have hN_pw : Pairwise (fun i j ↦ N i ≠ N j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact fun h ↦ h01_dep0 (h ▸ h01_ind1)
    · exact fun h ↦ h01_dep0 (h ▸ h01_ind2)
    · exact fun h ↦ h01_dep0 (h.symm ▸ h01_ind1)
    · exact (hij rfl).elim
    · exact fun h ↦ h12_dep1 (h ▸ h12_ind2)
    · exact fun h ↦ h01_dep0 (h.symm ▸ h01_ind2)
    · exact fun h ↦ h12_dep1 (h.symm ▸ h12_ind2)
    · exact (hij rfl).elim
  let L : ↥(Set.univ : Set (Fin 4)) → Finset (Fin 3) := fun e ↦
    if e.1 = 0 then {0, 1} else if e.1 = 1 then {1, 2} else {0, 2}
  have hL_card : ∀ e : ↥(Set.univ : Set (Fin 4)), (L e).card = 2 := by
    intro e
    dsimp only [L]
    split_ifs <;> decide
  have hL_ne : L ⟨0, trivial⟩ ≠ L ⟨1, trivial⟩ := by decide
  have hex := exists_systemListColoring (by decide : 0 < 3) N hN_ground
    (fun i ↦ le_of_eq (hN_χ i)) L hL_card
  exact ⟨N, hN_fin, L, hN_ground, hN_pw, hN_χ, hL_card, hL_ne, hex⟩

/-- Concrete non-degenerate arboricity-`2` witness on `K₄`: `K₄` has exact arboricity `2`, and for
an explicit non-identity edge permutation `π ≠ Equiv.refl _`, `K₄.edgeSet` splits into a forest `F`
whose complement's `π`-image is also a forest in `K₄`. -/
theorem exists_completeGraph_fin_four_arboricity_perm_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    ∃ π : Equiv.Perm G.edgeSet,
      arboricity G = 2 ∧
      π ≠ Equiv.refl G.edgeSet ∧
      ∃ F ⊆ G.edgeSet,
        (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
        (SimpleGraph.fromEdgeSet
          (Subtype.val '' (π '' {e : G.edgeSet | e.1 ∈ G.edgeSet \ F}))).IsAcyclic := by
  classical
  intro G
  have hArb2 : arboricity G = 2 :=
    Matroid.exists_chromaticNumber_completeGraph_fin_four.2.2.1
  let e₀₁ : G.edgeSet := ⟨s(0, 1), by simp [G]⟩
  let e₂₃ : G.edgeSet := ⟨s(2, 3), by simp [G]⟩
  let π : Equiv.Perm G.edgeSet := Equiv.swap e₀₁ e₂₃
  have hπ_ne : π ≠ Equiv.refl G.edgeSet := by
    intro h
    have heq : π e₀₁ = Equiv.refl G.edgeSet e₀₁ := congrFun (congrArg DFunLike.coe h) e₀₁
    simp only [π, Equiv.swap_apply_left, Equiv.refl_apply] at heq
    have hval : (s(2, 3) : Sym2 (Fin 4)) = s(0, 1) := congrArg Subtype.val heq
    exact absurd hval (by decide)
  exact ⟨π, hArb2, hπ_ne, exists_acyclic_compl_perm_of_arboricity_eq_two G hArb2 π⟩

/-- Sharpness of `0 < t` in `exists_system_list_coloring`: when `t = 0` and `k = 0` on a nonempty
ground set `E = Set.univ : Set (Fin 1)`, the empty matroid family `Fin.elim0` and empty list
assignment `fun _ ↦ ∅` satisfy every other hypothesis vacuously, yet no coloring `E → Fin 0`
exists. -/
theorem exists_zero_colors_not_system_list_coloring :
    let E : Set (Fin 1) := Set.univ
    let N : Fin 0 → Matroid (Fin 1) := Fin.elim0
    let L : E → Finset (Fin 0) := fun _ ↦ ∅
    (∀ i : Fin 0, (N i).E = E) ∧
      (∀ i : Fin 0, (N i).chromaticNumber ≤ (0 : ℕ∞)) ∧
      (∀ e : E, (L e).card = 0) ∧
      ¬ ∃ f : E → Fin 0, IsSystemListColoring N E L f := by
  refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ rfl, ?_⟩
  rintro ⟨f, -⟩
  exact (f ⟨0, mem_univ 0⟩).elim0

/-- Sharpness of the `k`-colorability bound in `hasCooperativeColoring_of_colorable`: on `Fin 3`
with `k = 2`, two copies of the rank-`1` uniform matroid `U_{1, 3}` are `(k + 1)`-colorable
(`chromaticNumber = 3`), yet admit no cooperative `2`-coloring on `Set.univ`. -/
theorem exists_colorable_succ_not_hasCooperativeColoring :
    let M : Fin 2 → Matroid (Fin 3) := fun _ ↦ Matroid.unifOn Set.univ 1
    (∀ i : Fin 2, (M i).E = Set.univ) ∧
      (∀ i : Fin 2, (M i).Colorable 3) ∧
      ¬ Matroid.HasCooperativeColoring M Set.univ := by
  intro M
  have hE : ∀ i : Fin 2, (M i).E = Set.univ := fun _ ↦ Matroid.unifOn_ground Set.univ 1
  have hsing : ∀ x : Fin 3, (Matroid.unifOn (Set.univ : Set (Fin 3)) 1).Indep {x} := fun x ↦ by
    rw [Matroid.unifOn_indep_iff]
    exact ⟨subset_univ _, (encard_singleton x).trans_le le_rfl⟩
  have hcol3 : ∀ i : Fin 2, (M i).Colorable 3 := fun _ ↦ by
    rw [Matroid.colorable_iff, Matroid.unifOn_ground]
    refine ⟨![{0}, {1}, {2}], fun j ↦ ?_, ?_⟩
    · fin_cases j
      · exact hsing 0
      · exact hsing 1
      · exact hsing 2
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      fin_cases x
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
  have hnot_coop : ¬ Matroid.HasCooperativeColoring M Set.univ := by
    rw [Matroid.hasCooperativeColoring_iff_finUnion_indep]
    intro hind
    have hcard : (Set.univ : Set (Fin 3)).ncard ≤ (Matroid.finUnion M).rank := by
      rw [← hind.rk_eq_ncard]
      exact (Matroid.finUnion M).rk_le_rank Set.univ
    have hrk_le : (Matroid.finUnion M).rank ≤ ∑ i : Fin 2, (M i).rank :=
      Matroid.finUnion_rank_le_sum M
    have hrk_1 : (Matroid.unifOn (Set.univ : Set (Fin 3)) 1).rank = 1 := by
      rw [← rk_ground, Matroid.unifOn_ground, Matroid.unifOn_rk_eq (toFinite _), inter_self]
      have hc : (Set.univ : Set (Fin 3)).ncard = 3 := by
        rw [ncard_univ, Nat.card_fin]
      rw [hc]
      decide
    have huniv : (Set.univ : Set (Fin 3)).ncard = 3 := by
      rw [ncard_univ, Nat.card_fin]
    have hsum : ∑ i : Fin 2, (M i).rank = 2 := by
      rw [Fin.sum_univ_two]
      change (Matroid.unifOn (Set.univ : Set (Fin 3)) 1).rank +
        (Matroid.unifOn (Set.univ : Set (Fin 3)) 1).rank = 2
      rw [hrk_1]
    omega
  exact ⟨hE, hcol3, hnot_coop⟩

end Witnesses

end Papers.arxiv_2303_08776
