module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rian Febrian Umbara, A. N. M. Salman,
   Pritta Etriana Putri, "The Rainbow Connection Number of The Commuting Graph of a Finite
   Nonabelian Group", arXiv:2311.10308v1, https://arxiv.org/abs/2311.10308v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2311_10308.AtMostThree
public import Papers.arxiv_2311_10308.Defs

/-!
# Pairwise-Intersecting Maximal Abelian Subgroups, Repairs, Errata Counterexample, and Examples

This module formalizes Section 3 (Theorems 3.3 and 3.4, Corollary 3.5, and concrete group examples)
of R. F. Umbara, A. N. M. Salman, and P. E. Putri, *"The Rainbow Connection Number of The
Commuting Graph of a Finite Non-abelian Group"* (`arXiv:2311.10308v1`).

## Main declarations

* `Papers.arxiv_2311_10308.thm5_two_le_rainbowConnectionNumber_subsetCommutingGraph`,
  `Papers.arxiv_2311_10308.thm5_rainbowConnectionNumber_subsetCommutingGraph_eq_two_of_le`,
  `Papers.arxiv_2311_10308.thm5_rainbowConnectionNumber_subsetCommutingGraph_le_three`:
  the unconditional parts of Theorem 3.3 (`\label{Thm:5}`, `main.tex:204-273`).
* `Papers.arxiv_2311_10308.thm5_repaired_rainbowConnectionNumber_subsetCommutingGraph`:
  sharp repaired Theorem 3.3 under the separation hypothesis (`main.tex:215`).
* `Papers.arxiv_2311_10308.not_commute_of_mem_diff_of_pairwise_inter_eq`,
  `Papers.arxiv_2311_10308.cor1_rainbowConnectionNumber_fullCommutingGraph`:
  Corollary 3.5 (`\label{Corr:1}`, `main.tex:288-294`), proved unconditionally as literally stated.
* `Papers.arxiv_2311_10308.thm6_repaired_rainbowConnectionNumber_eq_three`,
  `Papers.arxiv_2311_10308.thm6_of_all_maximalAbelianSubgroups`:
  sharp repaired Theorem 3.4 (`\label{Thm:6}`, `main.tex:276-284`) and its unconditional
  full-collection specialization.
* `Papers.arxiv_2311_10308.counterexample_thm5_literal`,
  `Papers.arxiv_2311_10308.not_thm5_literal_unrepaired`,
  `Papers.arxiv_2311_10308.counterexample_thm6_literal`,
  `Papers.arxiv_2311_10308.not_thm6_literal_unrepaired`:
  explicit counterexamples on `ExtraspecialPlus 2 2` (order 32) refuting the literal un-repaired
  statements of Theorems 3.3 and 3.4 (`README.md#formalization-notes`).
* `Papers.arxiv_2311_10308.rainbowConnectionNumber_fullCommutingGraph_dihedralGroup_three`,
  `Papers.arxiv_2311_10308.rainbowConnectionNumber_fullCommutingGraph_dihedralGroup_four`,
  `Papers.arxiv_2311_10308.rainbowConnectionNumber_fullCommutingGraph_quaternionGroup_four`,
  `Papers.arxiv_2311_10308.rainbowConnectionNumber_fullCommutingGraph_dihedralGroup_five`:
  concrete intended-domain group examples (`D_6`, `D_8`, `Q_{16}`, `D_{10}`; `main.tex:296, 304,
  319-346`).
-/

public section

namespace Papers.arxiv_2311_10308

open SimpleGraph

/-! ### 1. Theorem 3.3 (`\label{Thm:5}`, `main.tex:204-273`) -/

section SubsetCommuting

variable {Γ : Type*} [Group Γ]

private lemma not_isKRainbowConnected_two_of_common_adj_subset {V ι : Type*} {G : SimpleGraph V}
    [Finite ι] {H : Set V} [Finite H] (w : ι → V)
    (hw_adj : ∀ i : ι, ∀ h ∈ H, G.Adj (w i) h)
    (hw_nadj : ∀ i j : ι, i ≠ j → w i ≠ w j ∧ ¬ G.Adj (w i) (w j))
    (hcommon : ∀ i j : ι, i ≠ j → ∀ z : V, G.Adj (w i) z → G.Adj z (w j) → z ∈ H)
    (hlt : 2 ^ H.ncard < Nat.card ι) :
    ¬ G.IsKRainbowConnected 2 := by
  classical
  rintro ⟨c, hc⟩
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype H := Fintype.ofFinite H
  let sig : ι → (H → Fin 2) := fun i h ↦ c ⟨s(w i, h.1), hw_adj i h.1 h.2⟩
  have hinj : Function.Injective sig := by
    intro i j hsig
    by_contra hne
    obtain ⟨hne_w, hnadj⟩ := hw_nadj i j hne
    obtain ⟨z, h1, h2, hcol⟩ := hc.exists_common_adj_of_fin_two hne_w hnadj
    have hzH : z ∈ H := hcommon i j hne z h1 h2
    have hleft : c ⟨s(w i, z), h1⟩ = sig i ⟨z, hzH⟩ := rfl
    have hright : c ⟨s(z, w j), h2⟩ = sig j ⟨z, hzH⟩ :=
      congrArg c (Subtype.ext Sym2.eq_swap)
    exact hcol (hleft.trans ((congrFun hsig ⟨z, hzH⟩).trans hright.symm))
  have hcard : Fintype.card ι ≤ Fintype.card (H → Fin 2) :=
    Fintype.card_le_of_injective sig hinj
  rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard
  omega

private lemma subset_of_mem_of_pairwise_inter_eq [Finite Γ] {H : Set Γ} {T : Set (Subgroup Γ)}
    (hT2 : 2 ≤ T.ncard)
    (hinter : ∀ Θ₁ ∈ T, ∀ Θ₂ ∈ T, Θ₁ ≠ Θ₂ → (Θ₁ : Set Γ) ∩ (Θ₂ : Set Γ) = H)
    {Θ : Subgroup Γ} (hΘ : Θ ∈ T) :
    H ⊆ (Θ : Set Γ) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := (Set.one_lt_ncard_iff (s := T)).mp (by omega)
  by_cases hΘA : Θ = A
  · subst hΘA
    rw [← hinter Θ hA B hB hAB]
    exact Set.inter_subset_left
  · rw [← hinter Θ hΘ A hA hΘA]
    exact Set.inter_subset_left

private lemma commute_of_mem_of_pairwise_inter_eq [Finite Γ] {H : Set Γ} {T : Set (Subgroup Γ)}
    (hT : T ⊆ maximalAbelianSubgroups Γ) (hT2 : 2 ≤ T.ncard)
    (hinter : ∀ Θ₁ ∈ T, ∀ Θ₂ ∈ T, Θ₁ ≠ Θ₂ → (Θ₁ : Set Γ) ∩ (Θ₂ : Set Γ) = H)
    {h x : Γ} (hh : h ∈ H) (hx : x ∈ ⋃ Θ ∈ T, (Θ : Set Γ)) :
    Commute h x := by
  rcases Set.mem_iUnion₂.mp hx with ⟨Θ, hΘ, hxΘ⟩
  have hhΘ : h ∈ Θ := subset_of_mem_of_pairwise_inter_eq hT2 hinter hΘ hh
  exact isAbelianSubgroup_iff.mp
    (isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp (hT hΘ))).1 hhΘ hxΘ

private lemma exists_not_commute_of_mem_maximalAbelianSubgroups_ne {Θ₁ Θ₂ : Subgroup Γ}
    (hΘ₁ : Θ₁ ∈ maximalAbelianSubgroups Γ) (hΘ₂ : Θ₂ ∈ maximalAbelianSubgroups Γ)
    (hne : Θ₁ ≠ Θ₂) :
    ∃ a ∈ Θ₁, ∃ b ∈ Θ₂, ¬ Commute a b := by
  by_contra hall
  push Not at hall
  have hle : Θ₂ ≤ Θ₁ := fun b hb ↦
    (mem_maximalAbelianSubgroups_iff.mp hΘ₁).mem_iff_forall_commute.mpr fun a ha ↦
      (hall a ha b hb).symm
  have hΘ₁ab := (isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp hΘ₁)).1
  exact hne ((isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp hΘ₂)).2
    Θ₁ hΘ₁ab hle)

/-- Theorem 3.3 (`\label{Thm:5}`, `main.tex:215`), lower bound: if `T` is a collection of at least
two maximal abelian subgroups of a finite group `Γ` and `X = ⋃ Θ ∈ T, Θ`, then `CG(Γ, X)` is not
complete and satisfies `2 ≤ rc(CG(Γ, X))` (nonabelianness of `Γ` follows automatically from
`2 ≤ |T|`). -/
theorem thm5_two_le_rainbowConnectionNumber_subsetCommutingGraph [Finite Γ]
    {T : Set (Subgroup Γ)}
    (hT : T ⊆ maximalAbelianSubgroups Γ) (hT2 : 2 ≤ T.ncard) :
    2 ≤ (subsetCommutingGraph Γ (⋃ Θ ∈ T, (Θ : Set Γ))).rainbowConnectionNumber := by
  obtain ⟨Θ₁, Θ₂, hΘ₁, hΘ₂, hne⟩ := (Set.one_lt_ncard_iff (s := T)).mp (by omega)
  obtain ⟨a, ha, b, hb, hnc⟩ :=
    exists_not_commute_of_mem_maximalAbelianSubgroups_ne (hT hΘ₁) (hT hΘ₂) hne
  have haX : a ∈ ⋃ Θ ∈ T, (Θ : Set Γ) := Set.mem_iUnion₂.mpr ⟨Θ₁, hΘ₁, ha⟩
  have hbX : b ∈ ⋃ Θ ∈ T, (Θ : Set Γ) := Set.mem_iUnion₂.mpr ⟨Θ₂, hΘ₂, hb⟩
  refine add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected ?_
  rw [isKRainbowConnected_one_iff]
  intro htop
  have hab : (⟨a, haX⟩ : ↥(⋃ Θ ∈ T, (Θ : Set Γ))) ≠ ⟨b, hbX⟩ := fun heq ↦
    hnc (Subtype.mk.inj heq ▸ Commute.refl a)
  have hadj : (subsetCommutingGraph Γ (⋃ Θ ∈ T, (Θ : Set Γ))).Adj ⟨a, haX⟩ ⟨b, hbX⟩ := by
    rw [htop]; exact (top_adj _ _).mpr hab
  exact hnc (subsetCommutingGraph_adj.mp hadj).2

/-- Theorem 3.3 (`\label{Thm:5}`, `main.tex:219-221, 255-261`), `rc = 2` sufficient condition:
if `T` is a collection of at least two maximal abelian subgroups of a finite group `Γ` with constant
pairwise intersection `H` and `|T| ≤ 2 ^ |H|`, then `rc(CG(Γ, ⋃ Θ ∈ T, Θ)) = 2`. -/
theorem thm5_rainbowConnectionNumber_subsetCommutingGraph_eq_two_of_le [Finite Γ]
    {H : Set Γ} {T : Set (Subgroup Γ)}
    (hT : T ⊆ maximalAbelianSubgroups Γ) (hT2 : 2 ≤ T.ncard)
    (hinter : ∀ Θ₁ ∈ T, ∀ Θ₂ ∈ T, Θ₁ ≠ Θ₂ → (Θ₁ : Set Γ) ∩ (Θ₂ : Set Γ) = H)
    (hle : T.ncard ≤ 2 ^ H.ncard) :
    (subsetCommutingGraph Γ (⋃ Θ ∈ T, (Θ : Set Γ))).rainbowConnectionNumber = 2 := by
  classical
  set X : Set Γ := ⋃ Θ ∈ T, (Θ : Set Γ)
  have hlow := thm5_two_le_rainbowConnectionNumber_subsetCommutingGraph hT hT2
  have : Fintype T := Fintype.ofFinite T
  have : Fintype H := Fintype.ofFinite H
  have hcard_le : Fintype.card T ≤ Fintype.card (H → Fin 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact hle
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  have howner : ∀ x : X, ∃ Θ : T, x.1 ∈ Θ.1 := fun x ↦ by
    rcases Set.mem_iUnion₂.mp x.2 with ⟨Θ, hΘ, hxΘ⟩
    exact ⟨⟨Θ, hΘ⟩, hxΘ⟩
  let owner : X → T := fun x ↦ (howner x).choose
  have owner_mem : ∀ x : X, x.1 ∈ (owner x).1 := fun x ↦ (howner x).choose_spec
  let pairCol : X → X → Fin 2 := fun x y ↦
    if hx : x.1 ∈ H then if y.1 ∈ H then 0 else code (owner y) ⟨x.1, hx⟩
    else if hy : y.1 ∈ H then code (owner x) ⟨y.1, hy⟩ else 0
  have hsymm : ∀ x y : X, pairCol x y = pairCol y x := fun x y ↦ by
    by_cases hx : x.1 ∈ H <;> by_cases hy : y.1 ∈ H <;> simp [pairCol, hx, hy]
  let c : (subsetCommutingGraph Γ X).EdgeLabeling (Fin 2) :=
    EdgeLabeling.ofSym2 _ (Sym2.lift ⟨pairCol, hsymm⟩)
  have hc : (subsetCommutingGraph Γ X).IsRainbowConnectedColoring c := by
    rw [isRainbowConnectedColoring_iff]
    intro u v huv
    by_cases hadj : (subsetCommutingGraph Γ X).Adj u v
    · exact ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj c⟩
    · have hnc : ¬ Commute u.1 v.1 := fun hcm ↦ hadj (subsetCommutingGraph_adj.mpr ⟨huv, hcm⟩)
      have huH : u.1 ∉ H := fun hu ↦
        hnc (commute_of_mem_of_pairwise_inter_eq hT hT2 hinter hu v.2)
      have hvH : v.1 ∉ H := fun hv ↦
        hnc (commute_of_mem_of_pairwise_inter_eq hT hT2 hinter hv u.2).symm
      have hne_ow : owner u ≠ owner v := fun heq ↦ hnc (isAbelianSubgroup_iff.mp
        (isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp (hT (owner u).2))).1
        (owner_mem u) (heq ▸ owner_mem v))
      obtain ⟨h, hcol_ne⟩ := Function.ne_iff.mp (fun h ↦ hne_ow (code.injective h))
      let z : X := ⟨h.1, Set.mem_iUnion₂.mpr
        ⟨(owner u).1, (owner u).2,
          subset_of_mem_of_pairwise_inter_eq hT2 hinter (owner u).2 h.2⟩⟩
      have h1 : (subsetCommutingGraph Γ X).Adj u z := subsetCommutingGraph_adj.mpr
        ⟨fun heq ↦ huH (congrArg Subtype.val heq ▸ h.2),
          (commute_of_mem_of_pairwise_inter_eq hT hT2 hinter h.2 u.2).symm⟩
      have h2 : (subsetCommutingGraph Γ X).Adj z v := subsetCommutingGraph_adj.mpr
        ⟨fun heq ↦ hvH (congrArg Subtype.val heq.symm ▸ h.2),
          commute_of_mem_of_pairwise_inter_eq hT hT2 hinter h.2 v.2⟩
      refine ⟨Walk.cons h1 h2.toWalk, (Walk.isRainbow_cons_toWalk_iff h1 h2 c).mpr ?_⟩
      simpa [c, EdgeLabeling.ofSym2_apply, pairCol, huH, hvH, z, h.2] using hcol_ne
  exact le_antisymm (isKRainbowConnected_iff.mpr ⟨c, hc⟩).rainbowConnectionNumber_le hlow

/-- Theorem 3.3 (`\label{Thm:5}`, `main.tex:229-247, 263-269`), upper bound `rc ≤ 3`:
if `T` is a collection of at least two maximal abelian subgroups of a finite group `Γ` with constant
pairwise intersection `H` satisfying `2 ≤ |H|`, then `rc(CG(Γ, ⋃ Θ ∈ T, Θ)) ≤ 3`. -/
theorem thm5_rainbowConnectionNumber_subsetCommutingGraph_le_three [Finite Γ]
    {H : Set Γ} (hH : 2 ≤ H.ncard) {T : Set (Subgroup Γ)}
    (hT : T ⊆ maximalAbelianSubgroups Γ) (hT2 : 2 ≤ T.ncard)
    (hinter : ∀ Θ₁ ∈ T, ∀ Θ₂ ∈ T, Θ₁ ≠ Θ₂ → (Θ₁ : Set Γ) ∩ (Θ₂ : Set Γ) = H) :
    (subsetCommutingGraph Γ (⋃ Θ ∈ T, (Θ : Set Γ))).rainbowConnectionNumber ≤ 3 := by
  classical
  set X : Set Γ := ⋃ Θ ∈ T, (Θ : Set Γ)
  obtain ⟨h₁, h₂, hh₁, hh₂, hh12⟩ := (Set.one_lt_ncard_iff (s := H)).mp (by omega)
  obtain ⟨Θ₀, _, hΘ₀, _, _⟩ := (Set.one_lt_ncard_iff (s := T)).mp (by omega)
  let z₁ : X := ⟨h₁, Set.mem_iUnion₂.mpr
    ⟨Θ₀, hΘ₀, subset_of_mem_of_pairwise_inter_eq hT2 hinter hΘ₀ hh₁⟩⟩
  let z₂ : X := ⟨h₂, Set.mem_iUnion₂.mpr
    ⟨Θ₀, hΘ₀, subset_of_mem_of_pairwise_inter_eq hT2 hinter hΘ₀ hh₂⟩⟩
  have hz12 : z₁ ≠ z₂ := fun heq ↦ hh12 (congrArg Subtype.val heq)
  let pairCol : X → X → Fin 3 := fun x y ↦
    if (x.1 ∉ H ∧ y = z₁) ∨ (y.1 ∉ H ∧ x = z₁) then 1
    else if (x.1 ∉ H ∧ y = z₂) ∨ (y.1 ∉ H ∧ x = z₂) then 2
    else 0
  have hsymm : ∀ x y : X, pairCol x y = pairCol y x := fun x y ↦ by simp only [pairCol, or_comm]
  let c : (subsetCommutingGraph Γ X).EdgeLabeling (Fin 3) :=
    EdgeLabeling.ofSym2 _ (Sym2.lift ⟨pairCol, hsymm⟩)
  have hc : (subsetCommutingGraph Γ X).IsRainbowConnectedColoring c := by
    rw [isRainbowConnectedColoring_iff]
    intro u v huv
    by_cases hadj : (subsetCommutingGraph Γ X).Adj u v
    · exact ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj c⟩
    · have hnc : ¬ Commute u.1 v.1 := fun hcm ↦ hadj (subsetCommutingGraph_adj.mpr ⟨huv, hcm⟩)
      have huH : u.1 ∉ H := fun hu ↦
        hnc (commute_of_mem_of_pairwise_inter_eq hT hT2 hinter hu v.2)
      have hvH : v.1 ∉ H := fun hv ↦
        hnc (commute_of_mem_of_pairwise_inter_eq hT hT2 hinter hv u.2).symm
      have h1 : (subsetCommutingGraph Γ X).Adj u z₁ := subsetCommutingGraph_adj.mpr
        ⟨fun heq ↦ huH (congrArg Subtype.val heq ▸ hh₁),
          (commute_of_mem_of_pairwise_inter_eq hT hT2 hinter hh₁ u.2).symm⟩
      have h2 : (subsetCommutingGraph Γ X).Adj z₁ z₂ := subsetCommutingGraph_adj.mpr
        ⟨hz12, commute_of_mem_of_pairwise_inter_eq hT hT2 hinter hh₁ z₂.2⟩
      have h3 : (subsetCommutingGraph Γ X).Adj z₂ v := subsetCommutingGraph_adj.mpr
        ⟨fun heq ↦ hvH (congrArg Subtype.val heq.symm ▸ hh₂),
          commute_of_mem_of_pairwise_inter_eq hT hT2 hinter hh₂ v.2⟩
      refine ⟨Walk.cons h1 (Walk.cons h2 h3.toWalk), ?_⟩
      have hc1 : c ⟨s(u, z₁), h1⟩ = 1 := by simp [c, EdgeLabeling.ofSym2_apply, pairCol, huH]
      have hc2 : c ⟨s(z₁, z₂), h2⟩ = 0 := by
        simp [c, EdgeLabeling.ofSym2_apply, pairCol, z₁, z₂, hh₁, hh₂]
      have hc3 : c ⟨s(z₂, v), h3⟩ = 2 := by
        simp [c, EdgeLabeling.ofSym2_apply, pairCol, hvH, hh₂, z₂, hz12.symm]
      rw [Walk.isRainbow_iff, Walk.edgeList_cons, Walk.edgeList_cons, Walk.edgeList_cons,
        Walk.edgeList_nil]
      simp [hc1, hc2, hc3]
  exact (isKRainbowConnected_iff.mpr ⟨c, hc⟩).rainbowConnectionNumber_le

/-- Sharp repaired Theorem 3.3 (`\label{Thm:5}`, `main.tex:204-273`): for a finite group `Γ` and a
collection `T` of at least two maximal abelian subgroups with constant pairwise intersection `H`
(`2 ≤ |H|`), under the separation hypothesis `hsep` asserted at `main.tex:215` (which holds
automatically when `T = maximalAbelianSubgroups Γ`), `rc(CG(Γ, X)) = 2 ↔ |T| ≤ 2 ^ |H|` and
`rc(CG(Γ, X)) = 3 ↔ 2 ^ |H| < |T|` (nonabelianness of `Γ` follows automatically from `2 ≤ |T|`). -/
theorem thm5_repaired_rainbowConnectionNumber_subsetCommutingGraph [Finite Γ]
    {H : Set Γ} (hH : 2 ≤ H.ncard) {T : Set (Subgroup Γ)}
    (hT : T ⊆ maximalAbelianSubgroups Γ) (hT2 : 2 ≤ T.ncard)
    (hinter : ∀ Θ₁ ∈ T, ∀ Θ₂ ∈ T, Θ₁ ≠ Θ₂ → (Θ₁ : Set Γ) ∩ (Θ₂ : Set Γ) = H)
    (hsep : ∀ Θ ∈ T, ∃ w ∈ (Θ : Set Γ) \ H,
      ∀ Θ' ∈ T, Θ' ≠ Θ → ∀ u ∈ (Θ' : Set Γ) \ H, ¬ Commute w u) :
    ((subsetCommutingGraph Γ (⋃ Θ ∈ T, (Θ : Set Γ))).rainbowConnectionNumber = 2 ↔
        T.ncard ≤ 2 ^ H.ncard) ∧
    ((subsetCommutingGraph Γ (⋃ Θ ∈ T, (Θ : Set Γ))).rainbowConnectionNumber = 3 ↔
        2 ^ H.ncard < T.ncard) := by
  set X : Set Γ := ⋃ Θ ∈ T, (Θ : Set Γ)
  have hle3 := thm5_rainbowConnectionNumber_subsetCommutingGraph_le_three hH hT hT2 hinter
  have h2_of_le := thm5_rainbowConnectionNumber_subsetCommutingGraph_eq_two_of_le hT hT2 hinter
  have h3_of_lt : 2 ^ H.ncard < T.ncard →
      (subsetCommutingGraph Γ X).rainbowConnectionNumber = 3 := by
    intro hlt
    choose w hw using fun Θ : T ↦ hsep Θ.1 Θ.2
    let wX : T → X := fun Θ ↦ ⟨w Θ, Set.mem_iUnion₂.mpr ⟨Θ.1, Θ.2, (hw Θ).1.1⟩⟩
    let HX : Set X := {z : X | z.1 ∈ H}
    have hHX_card : HX.ncard = H.ncard := by
      obtain ⟨Θ₀, _, hΘ₀, _, _⟩ := (Set.one_lt_ncard_iff (s := T)).mp (by omega)
      let e : HX ≃ H :=
        { toFun := fun z ↦ ⟨z.1.1, z.2⟩
          invFun := fun h ↦ ⟨⟨h.1, Set.mem_iUnion₂.mpr
            ⟨Θ₀, hΘ₀, subset_of_mem_of_pairwise_inter_eq hT2 hinter hΘ₀ h.2⟩⟩, h.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr e
    have hnot2 : ¬ (subsetCommutingGraph Γ X).IsKRainbowConnected 2 := by
      refine not_isKRainbowConnected_two_of_common_adj_subset (H := HX) wX ?_ ?_ ?_ ?_
      · intro Θ z hz
        exact subsetCommutingGraph_adj.mpr
          ⟨fun heq ↦ (hw Θ).1.2 (by have h : w Θ = z.1 := congrArg Subtype.val heq; rwa [h]),
            (commute_of_mem_of_pairwise_inter_eq hT hT2 hinter hz (wX Θ).2).symm⟩
      · intro Θ₁ Θ₂ hne
        have hnc : ¬ Commute (w Θ₁) (w Θ₂) :=
          (hw Θ₁).2 Θ₂.1 Θ₂.2 (fun h ↦ hne (Subtype.ext h.symm)) (w Θ₂) (hw Θ₂).1
        exact ⟨fun heq ↦ hnc (by have h : w Θ₁ = w Θ₂ := congrArg Subtype.val heq; rw [h]),
          fun h ↦ hnc (subsetCommutingGraph_adj.mp h).2⟩
      · intro Θ₁ Θ₂ hne z h1 h2
        by_contra hznotH
        rcases Set.mem_iUnion₂.mp z.2 with ⟨Θ₃, hΘ₃, hzΘ₃⟩
        have h31 : Θ₃ = Θ₁.1 := by
          by_contra h31ne
          exact (hw Θ₁).2 Θ₃ hΘ₃ h31ne z.1 ⟨hzΘ₃, hznotH⟩ (subsetCommutingGraph_adj.mp h1).2
        have h32 : Θ₃ = Θ₂.1 := by
          by_contra h32ne
          exact (hw Θ₂).2 Θ₃ hΘ₃ h32ne z.1 ⟨hzΘ₃, hznotH⟩
            (subsetCommutingGraph_adj.mp h2).2.symm
        exact hne (Subtype.ext (h31.symm.trans h32))
      · rwa [hHX_card, Nat.card_coe_set_eq]
    exact le_antisymm hle3 (add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected hnot2)
  refine ⟨⟨fun h2 ↦ ?_, h2_of_le⟩, ⟨fun h3 ↦ ?_, h3_of_lt⟩⟩
  · by_contra hnot
    have h3 := h3_of_lt (Nat.lt_of_not_ge hnot)
    rw [h2] at h3; norm_num at h3
  · by_contra hnot
    have h2 := h2_of_le (Nat.le_of_not_lt hnot)
    rw [h3] at h2; norm_num at h2

end SubsetCommuting

/-! ### 2. Corollary 3.5 (`\label{Corr:1}`, `main.tex:288-294`) -/

section Corollary35

variable {Γ : Type*} [Group Γ]

/-- If every two distinct maximal abelian subgroups of a finite group `Γ` intersect in `H`, then
elements of distinct `Θ₁ \ H` and `Θ₂ \ H` never commute. -/
theorem not_commute_of_mem_diff_of_pairwise_inter_eq [Finite Γ] {H : Set Γ}
    (hinter : ∀ M₁ ∈ maximalAbelianSubgroups Γ, ∀ M₂ ∈ maximalAbelianSubgroups Γ,
      M₁ ≠ M₂ → (M₁ : Set Γ) ∩ (M₂ : Set Γ) = H)
    {Θ₁ Θ₂ : Subgroup Γ} (hΘ₁ : Θ₁ ∈ maximalAbelianSubgroups Γ)
    (hΘ₂ : Θ₂ ∈ maximalAbelianSubgroups Γ) (hne : Θ₁ ≠ Θ₂)
    {a b : Γ} (ha : a ∈ (Θ₁ : Set Γ) \ H) (hb : b ∈ (Θ₂ : Set Γ) \ H) :
    ¬ Commute a b := by
  intro hcm
  obtain ⟨M, hM, haM, hbM⟩ := Commute.exists_mem_maximalAbelianSubgroups hcm
  have hM1 : M = Θ₁ := by
    by_contra hne1
    exact ha.2 (hinter M hM Θ₁ hΘ₁ hne1 ▸ ⟨haM, ha.1⟩)
  have hM2 : M = Θ₂ := by
    by_contra hne2
    exact hb.2 (hinter M hM Θ₂ hΘ₂ hne2 ▸ ⟨hbM, hb.1⟩)
  exact hne (hM1.symm.trans hM2)

private lemma exists_mem_diff_of_all_pairwise_inter_eq [Finite Γ] (hΓ : ¬ IsMulCommutative Γ)
    {H : Set Γ}
    (hinter : ∀ M₁ ∈ maximalAbelianSubgroups Γ, ∀ M₂ ∈ maximalAbelianSubgroups Γ,
      M₁ ≠ M₂ → (M₁ : Set Γ) ∩ (M₂ : Set Γ) = H)
    {Θ : Subgroup Γ} (hΘ : Θ ∈ maximalAbelianSubgroups Γ) :
    ∃ w, w ∈ (Θ : Set Γ) \ H := by
  have h3 := three_le_ncard_maximalAbelianSubgroups hΓ
  obtain ⟨A, B, hA, hB, hAB⟩ :=
    (Set.one_lt_ncard_iff (s := maximalAbelianSubgroups Γ)).mp (by omega)
  have hex : ∃ Θ' ∈ maximalAbelianSubgroups Γ, Θ' ≠ Θ := by
    by_cases hΘA : Θ = A
    · exact ⟨B, hB, hΘA ▸ hAB.symm⟩
    · exact ⟨A, hA, Ne.symm hΘA⟩
  obtain ⟨Θ', hΘ', hne⟩ := hex
  by_contra hnone
  push Not at hnone
  have hle : Θ ≤ Θ' := fun g hg ↦ by
    have hgH : g ∈ H := by_contra fun hnot ↦ hnone g ⟨hg, hnot⟩
    exact (hinter Θ hΘ Θ' hΘ' hne.symm ▸ hgH).2
  have hΘ'ab := (isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp hΘ')).1
  exact hne ((isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp hΘ)).2
    Θ' hΘ'ab hle)

variable (Γ) in
private def subsetCommutingGraphUnivIso :
    subsetCommutingGraph Γ (Set.univ : Set Γ) ≃g fullCommutingGraph Γ where
  toFun x := x.1
  invFun x := ⟨x, Set.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b; simp [subsetCommutingGraph_adj, fullCommutingGraph_adj, Subtype.ext_iff]

variable (Γ) in
private lemma rainbowConnectionNumber_subsetCommutingGraph_univ :
    (subsetCommutingGraph Γ (Set.univ : Set Γ)).rainbowConnectionNumber =
      (fullCommutingGraph Γ).rainbowConnectionNumber :=
  (subsetCommutingGraphUnivIso Γ).rainbowConnectionNumber_eq

/-- Corollary 3.5 (`\label{Corr:1}`, `main.tex:288-294`), unconditionally true as literally stated:
for a finite nonabelian group `Γ` with nontrivial center `Z(Γ)` in which any two distinct maximal
abelian subgroups intersect in `Z(Γ)`, `rc(CG(Γ)) = 2 ↔ |C| ≤ 2 ^ |Z(Γ)|` and
`rc(CG(Γ)) = 3 ↔ 2 ^ |Z(Γ)| < |C|`. -/
theorem cor1_rainbowConnectionNumber_fullCommutingGraph [Finite Γ]
    (hΓ : ¬ IsMulCommutative Γ) (hZ : 2 ≤ Nat.card (Subgroup.center Γ))
    (hinter : ∀ Θ₁ ∈ maximalAbelianSubgroups Γ, ∀ Θ₂ ∈ maximalAbelianSubgroups Γ,
      Θ₁ ≠ Θ₂ → Θ₁ ⊓ Θ₂ = Subgroup.center Γ) :
    ((fullCommutingGraph Γ).rainbowConnectionNumber = 2 ↔
        (maximalAbelianSubgroups Γ).ncard ≤ 2 ^ Nat.card (Subgroup.center Γ)) ∧
    ((fullCommutingGraph Γ).rainbowConnectionNumber = 3 ↔
        2 ^ Nat.card (Subgroup.center Γ) < (maximalAbelianSubgroups Γ).ncard) := by
  have hinter_set : ∀ Θ₁ ∈ maximalAbelianSubgroups Γ, ∀ Θ₂ ∈ maximalAbelianSubgroups Γ,
      Θ₁ ≠ Θ₂ → (Θ₁ : Set Γ) ∩ (Θ₂ : Set Γ) = (Subgroup.center Γ : Set Γ) := by
    intro Θ₁ hΘ₁ Θ₂ hΘ₂ hne
    rw [← Subgroup.coe_inf, hinter Θ₁ hΘ₁ Θ₂ hΘ₂ hne]
  have hH : 2 ≤ (Subgroup.center Γ : Set Γ).ncard := by
    rwa [← Nat.card_coe_set_eq]
  have hT2 : 2 ≤ (maximalAbelianSubgroups Γ).ncard := by
    have := three_le_ncard_maximalAbelianSubgroups hΓ; omega
  have hsep : ∀ Θ ∈ maximalAbelianSubgroups Γ,
      ∃ w ∈ (Θ : Set Γ) \ (Subgroup.center Γ : Set Γ),
        ∀ Θ' ∈ maximalAbelianSubgroups Γ, Θ' ≠ Θ →
          ∀ u ∈ (Θ' : Set Γ) \ (Subgroup.center Γ : Set Γ), ¬ Commute w u := by
    intro Θ hΘ
    obtain ⟨w, hw⟩ := exists_mem_diff_of_all_pairwise_inter_eq hΓ hinter_set hΘ
    exact ⟨w, hw, fun Θ' hΘ' hne u hu ↦
      not_commute_of_mem_diff_of_pairwise_inter_eq hinter_set hΘ hΘ' hne.symm hw hu⟩
  have hmain := thm5_repaired_rainbowConnectionNumber_subsetCommutingGraph hH
    (subset_rfl : maximalAbelianSubgroups Γ ⊆ maximalAbelianSubgroups Γ) hT2 hinter_set hsep
  rw [biUnion_maximalAbelianSubgroups_eq_univ,
    rainbowConnectionNumber_subsetCommutingGraph_univ, ← Nat.card_coe_set_eq] at hmain
  exact hmain

end Corollary35

/-! ### 3. Theorem 3.4 (`\label{Thm:6}`, `main.tex:276-284`) -/

section Theorem34

variable {Γ : Type*} [Group Γ]

private lemma rainbowConnectionNumber_fullCommutingGraph_le_three_of_orderTwo_le_three [Finite Γ]
    (hord2 : (maximalAbelianSubgroupsOfOrderTwo Γ).ncard ≤ 3) :
    (fullCommutingGraph Γ).rainbowConnectionNumber ≤ 3 := by
  have h := rainbowConnectionNumber_fullCommutingGraph_le_max_three_orderTwo (Γ := Γ)
  rw [max_eq_left hord2] at h
  exact_mod_cast h

/-- Sharp repaired Theorem 3.4 (`\label{Thm:6}`, `main.tex:276-284`): if `Γ` is a finite group with
at most 3 maximal abelian subgroups of order 2 and `T` is a collection of more than `2 ^ |H|`
maximal abelian subgroups with constant pairwise intersection `H` (`|H| ≥ 1`) such that each
`Θ ∈ T` contains an element `w ∈ Θ \ H` whose centralizer in `Γ` is `Θ`, then `rc(CG(Γ)) = 3`
(nonabelianness of `Γ` follows automatically from `2 ^ |H| < |T|` and `1 ≤ |H|`). -/
theorem thm6_repaired_rainbowConnectionNumber_eq_three [Finite Γ]
    (hord2 : (maximalAbelianSubgroupsOfOrderTwo Γ).ncard ≤ 3)
    {H : Set Γ} (hH : 1 ≤ H.ncard) {T : Set (Subgroup Γ)}
    (hT : T ⊆ maximalAbelianSubgroups Γ) (hlt : 2 ^ H.ncard < T.ncard)
    (hinter : ∀ Θ₁ ∈ T, ∀ Θ₂ ∈ T, Θ₁ ≠ Θ₂ → (Θ₁ : Set Γ) ∩ (Θ₂ : Set Γ) = H)
    (hcent : ∀ Θ ∈ T, ∃ w ∈ (Θ : Set Γ) \ H, ∀ g : Γ, Commute w g → g ∈ Θ) :
    (fullCommutingGraph Γ).rainbowConnectionNumber = 3 := by
  have hle3 := rainbowConnectionNumber_fullCommutingGraph_le_three_of_orderTwo_le_three hord2
  have hpow2 : 2 ≤ 2 ^ H.ncard := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ H.ncard := Nat.pow_le_pow_right (by norm_num) hH
  have hT2 : 2 ≤ T.ncard := by omega
  choose w hw using fun Θ : T ↦ hcent Θ.1 Θ.2
  have hnot2 : ¬ (fullCommutingGraph Γ).IsKRainbowConnected 2 := by
    refine not_isKRainbowConnected_two_of_common_adj_subset (H := H) w ?_ ?_ ?_ ?_
    · intro Θ h hh
      have hhΘ := subset_of_mem_of_pairwise_inter_eq hT2 hinter Θ.2 hh
      have hmax := mem_maximalAbelianSubgroups_iff.mp (hT Θ.2)
      exact fullCommutingGraph_adj.mpr ⟨fun heq ↦ (hw Θ).1.2 (heq ▸ hh),
        isAbelianSubgroup_iff.mp (isMaximalAbelianSubgroup_iff.mp hmax).1 (hw Θ).1.1 hhΘ⟩
    · intro Θ₁ Θ₂ hne
      have hnc : ¬ Commute (w Θ₁) (w Θ₂) := fun hcm ↦ (hw Θ₂).1.2 <| by
        rw [← hinter Θ₁.1 Θ₁.2 Θ₂.1 Θ₂.2 (fun h ↦ hne (Subtype.ext h))]
        exact ⟨(hw Θ₁).2 (w Θ₂) hcm, (hw Θ₂).1.1⟩
      exact ⟨fun heq ↦ hnc (by rw [heq]), fun h ↦ hnc (fullCommutingGraph_adj.mp h).2⟩
    · intro Θ₁ Θ₂ hne z h1 h2
      rw [← hinter Θ₁.1 Θ₁.2 Θ₂.1 Θ₂.2 (fun h ↦ hne (Subtype.ext h))]
      exact ⟨(hw Θ₁).2 z (fullCommutingGraph_adj.mp h1).2,
        (hw Θ₂).2 z (fullCommutingGraph_adj.mp h2).2.symm⟩
    · rwa [Nat.card_coe_set_eq]
  exact le_antisymm hle3 (add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected hnot2)

/-- Unconditional full-collection specialization of Theorem 3.4 (`\label{Thm:6}`,
`main.tex:276-284`): if `Γ` is a finite nonabelian group with at most 3 maximal abelian subgroups
of order 2 whose maximal abelian subgroups have constant pairwise intersection `H` and
`2 ^ |H| < |C|`, then `rc(CG(Γ)) = 3`. Covers both trivial-center groups (`D_6`, `A_4`) and
nontrivial-center groups (`Q_{4n}`, `n ≥ 4`). -/
theorem thm6_of_all_maximalAbelianSubgroups [Finite Γ]
    (hΓ : ¬ IsMulCommutative Γ)
    (hord2 : (maximalAbelianSubgroupsOfOrderTwo Γ).ncard ≤ 3)
    {H : Set Γ}
    (hinter : ∀ Θ₁ ∈ maximalAbelianSubgroups Γ, ∀ Θ₂ ∈ maximalAbelianSubgroups Γ,
      Θ₁ ≠ Θ₂ → (Θ₁ : Set Γ) ∩ (Θ₂ : Set Γ) = H)
    (hlt : 2 ^ H.ncard < (maximalAbelianSubgroups Γ).ncard) :
    (fullCommutingGraph Γ).rainbowConnectionNumber = 3 := by
  have h3 := three_le_ncard_maximalAbelianSubgroups hΓ
  obtain ⟨A, B, hA, hB, hAB⟩ :=
    (Set.one_lt_ncard_iff (s := maximalAbelianSubgroups Γ)).mp (by omega)
  have hH1 : 1 ≤ H.ncard := by
    have h1H : (1 : Γ) ∈ H := hinter A hA B hB hAB ▸ ⟨Subgroup.one_mem A, Subgroup.one_mem B⟩
    exact Nat.succ_le_of_lt ((Set.ncard_pos (s := H)).mpr ⟨1, h1H⟩)
  have hcent : ∀ Θ ∈ maximalAbelianSubgroups Γ,
      ∃ w ∈ (Θ : Set Γ) \ H, ∀ g : Γ, Commute w g → g ∈ Θ := by
    intro Θ hΘ
    obtain ⟨w, hw⟩ := exists_mem_diff_of_all_pairwise_inter_eq hΓ hinter hΘ
    refine ⟨w, hw, fun g hcm ↦ ?_⟩
    obtain ⟨M, hM, hwM, hgM⟩ := Commute.exists_mem_maximalAbelianSubgroups hcm
    have hMΘ : M = Θ := by
      by_contra hne
      exact hw.2 (hinter M hM Θ hΘ hne ▸ ⟨hwM, hw.1⟩)
    rwa [← hMΘ]
  exact thm6_repaired_rainbowConnectionNumber_eq_three hord2 hH1 subset_rfl hlt hinter hcent

end Theorem34

/-! ### 4. Counterexample to Literal Un-Repaired Theorems 3.3 and 3.4 (`ExtraspecialPlus 2 2`) -/

section Counterexample

private abbrev Vec4 := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

private def toVec4 (v : Fin 2 → ZMod 2 × ZMod 2) : Vec4 :=
  ((v 0).1, (v 0).2, (v 1).1, (v 1).2)

private def ofVec4 (x : Vec4) : Fin 2 → ZMod 2 × ZMod 2
  | 0 => (x.1, x.2.1)
  | 1 => (x.2.2.1, x.2.2.2)

private lemma toVec4_ofVec4 (x : Vec4) : toVec4 (ofVec4 x) = x := rfl

private lemma ofVec4_toVec4 (v : Fin 2 → ZMod 2 × ZMod 2) : ofVec4 (toVec4 v) = v := by
  ext i <;> fin_cases i <;> rfl

private lemma toVec4_eq_zero_iff (v : Fin 2 → ZMod 2 × ZMod 2) : toVec4 v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, toVec4]⟩
  rw [← ofVec4_toVec4 v, h]; ext i <;> fin_cases i <;> rfl

private lemma toVec4_add (u v : Fin 2 → ZMod 2 × ZMod 2) :
    toVec4 (u + v) = toVec4 u + toVec4 v := rfl

private lemma toVec4_neg (u : Fin 2 → ZMod 2 × ZMod 2) : toVec4 (-u) = -toVec4 u := rfl

private def bilin4 (u v : Vec4) : ZMod 2 :=
  (u.1 * v.2.1 - v.1 * u.2.1) + (u.2.2.1 * v.2.2.2 - v.2.2.1 * u.2.2.2)

private lemma stdSympBilin_eq_bilin4 (u v : Fin 2 → ZMod 2 × ZMod 2) :
    stdSympBilin 2 2 u v = bilin4 (toVec4 u) (toVec4 v) := by
  simp [stdSympBilin_apply, Fin.sum_univ_two, bilin4, toVec4]
  ring

private def spreadMem4 (i : Fin 5) (x : Vec4) : Bool :=
  match i with
  | 0 => decide (x.2.1 = 0 ∧ x.2.2.2 = 0)
  | 1 => decide (x.1 = 0 ∧ x.2.2.1 = 0)
  | 2 => decide (x.1 = x.2.1 ∧ x.2.2.1 = x.2.2.2)
  | 3 => decide (x.2.1 = x.2.2.1 ∧ x.2.2.2 = x.1 + x.2.2.1)
  | 4 => decide (x.1 = x.2.2.2 ∧ x.2.1 = x.2.2.1 + x.2.2.2)

private lemma spreadMem4_props :
    (∀ i : Fin 5, spreadMem4 i 0 = true) ∧
    (∀ i : Fin 5, ∀ u v : Vec4, spreadMem4 i u = true → spreadMem4 i v = true →
      spreadMem4 i (u + v) = true ∧ spreadMem4 i (-u) = true ∧ bilin4 u v = 0) ∧
    (∀ i : Fin 5, ∀ u : Vec4,
      (∀ v : Vec4, spreadMem4 i v = true → bilin4 u v = 0) → spreadMem4 i u = true) ∧
    (∀ i j : Fin 5, i ≠ j → ∀ u : Vec4,
      (spreadMem4 i u = true ∧ spreadMem4 j u = true) ↔ u = 0) ∧
    (∀ i j : Fin 5, i ≠ j → ∃ u : Vec4, spreadMem4 i u = true ∧ spreadMem4 j u = false) ∧
    (∀ u : Vec4, ∃ i : Fin 5, spreadMem4 i u = true) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private def spreadSubgroup (i : Fin 5) : Subgroup (ExtraspecialPlus 2 2) where
  carrier := {g : ExtraspecialPlus 2 2 | spreadMem4 i (toVec4 g.vec) = true}
  mul_mem' ha hb := (spreadMem4_props.2.1 i _ _ ha hb).1
  one_mem' := spreadMem4_props.1 i
  inv_mem' ha := (spreadMem4_props.2.1 i _ _ ha ha).2.1

private lemma spreadSubgroup_mem_maximalAbelianSubgroups (i : Fin 5) :
    spreadSubgroup i ∈ maximalAbelianSubgroups (ExtraspecialPlus 2 2) := by
  rw [mem_maximalAbelianSubgroups_iff, isMaximalAbelianSubgroup_iff]
  refine ⟨isAbelianSubgroup_iff.mpr fun a ha b hb ↦ ?_, fun K hKab hle ↦ le_antisymm ?_ hle⟩
  · rw [ExtraspecialPlus.commute_iff, stdSympBilin_eq_bilin4]
    exact (spreadMem4_props.2.1 i _ _ ha hb).2.2
  · intro g hg
    refine spreadMem4_props.2.2.1 i (toVec4 g.vec) fun v hv ↦ ?_
    have hvmem : (⟨ofVec4 v, 0⟩ : ExtraspecialPlus 2 2) ∈ K :=
      hle (by change spreadMem4 i (toVec4 (ofVec4 v)) = true; rwa [toVec4_ofVec4])
    have hcm := (ExtraspecialPlus.commute_iff g ⟨ofVec4 v, 0⟩).mp
      (isAbelianSubgroup_iff.mp hKab hg hvmem)
    rwa [stdSympBilin_eq_bilin4, toVec4_ofVec4] at hcm

private lemma spreadSubgroup_injective : Function.Injective spreadSubgroup := by
  intro i j hij
  by_contra hne
  obtain ⟨u, hui, huj⟩ := spreadMem4_props.2.2.2.2.1 i j hne
  have hmem : (⟨ofVec4 u, 0⟩ : ExtraspecialPlus 2 2) ∈ spreadSubgroup i := by
    change spreadMem4 i (toVec4 (ofVec4 u)) = true
    rwa [toVec4_ofVec4]
  rw [hij] at hmem
  exact Bool.noConfusion (huj.symm.trans hmem)

private lemma spreadSubgroup_inter_eq_center {i j : Fin 5} (hij : i ≠ j) :
    (spreadSubgroup i : Set (ExtraspecialPlus 2 2)) ∩
      (spreadSubgroup j : Set (ExtraspecialPlus 2 2)) =
      (Subgroup.center (ExtraspecialPlus 2 2) : Set (ExtraspecialPlus 2 2)) := by
  ext g
  simp only [Set.mem_inter_iff, SetLike.mem_coe, ExtraspecialPlus.mem_center_iff,
    ← toVec4_eq_zero_iff]
  exact spreadMem4_props.2.2.2.1 i j hij (toVec4 g.vec)

private lemma extraspecialTwoTwo_not_comm : ¬ IsMulCommutative (ExtraspecialPlus 2 2) := by
  intro hcomm
  have h0 := (ExtraspecialPlus.commute_iff _ _).mp
    (hcomm.is_comm.comm (ExtraspecialPlus.xGen 2 (0 : Fin 2)) (ExtraspecialPlus.yGen 2 (0 : Fin 2)))
  revert h0; decide

private lemma natCard_center_extraspecialTwoTwo :
    Nat.card (Subgroup.center (ExtraspecialPlus 2 2)) = 2 := by
  let e : Subgroup.center (ExtraspecialPlus 2 2) ≃ ZMod 2 :=
    { toFun := fun g ↦ g.1.z
      invFun := fun z ↦ ⟨⟨0, z⟩, (ExtraspecialPlus.mem_center_iff _).mpr rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hv⟩ ↦
        Subtype.ext (ExtraspecialPlus.ext ((ExtraspecialPlus.mem_center_iff _).mp hv).symm rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

private lemma maximalAbelianSubgroupsOfOrderTwo_extraspecialTwoTwo_eq_empty :
    maximalAbelianSubgroupsOfOrderTwo (ExtraspecialPlus 2 2) = ∅ := by
  ext Λ
  simp only [mem_maximalAbelianSubgroupsOfOrderTwo_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hmax hcard
  have hceq : Subgroup.center (ExtraspecialPlus 2 2) = Λ :=
    Subgroup.eq_of_le_of_card_ge hmax.center_le (by rw [natCard_center_extraspecialTwoTwo, hcard])
  have hx : ExtraspecialPlus.xGen 2 (0 : Fin 2) ∈ Λ :=
    hmax.mem_iff_forall_commute.mpr fun z hz ↦ Subgroup.mem_center_iff.mp (hceq ▸ hz) _
  rw [← hceq, ExtraspecialPlus.mem_center_iff] at hx
  revert hx; decide

private def spreadCenterColor4 (x : Vec4) (z : ZMod 2) : Fin 2 :=
  if spreadMem4 0 x then 0
  else if spreadMem4 1 x then if z = 0 then 0 else 1
  else if spreadMem4 2 x then if z = 0 then 1 else 0
  else if spreadMem4 3 x then 1
  else 0

private def pairColor4 (u : Vec4) (zu : ZMod 2) (v : Vec4) (zv : ZMod 2) : Fin 2 :=
  if u = 0 then spreadCenterColor4 v zu
  else if v = 0 then spreadCenterColor4 u zv
  else if (spreadMem4 4 u && !spreadMem4 0 v && !spreadMem4 4 v) ||
          (spreadMem4 4 v && !spreadMem4 0 u && !spreadMem4 4 u) then 1
  else 0

private lemma pairColor4_symm (u : Vec4) (zu : ZMod 2) (v : Vec4) (zv : ZMod 2) :
    pairColor4 u zu v zv = pairColor4 v zv u zu := by
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · simp [pairColor4, hu, hv, spreadCenterColor4, spreadMem4]
    · simp [pairColor4, hu, hv]
  · by_cases hv : v = 0
    · simp [pairColor4, hu, hv]
    · simp only [pairColor4, hu, hv, ↓reduceIte, Bool.or_comm]

private def midWitness4 (u v : Vec4) : Vec4 × ZMod 2 :=
  if spreadCenterColor4 u 0 ≠ spreadCenterColor4 v 0 then (0, 0)
  else if spreadCenterColor4 u 1 ≠ spreadCenterColor4 v 1 then (0, 1)
  else
    let p := if spreadMem4 0 u then (u, v) else (v, u)
    if p = ((1, 0, 0, 0), (1, 1, 0, 1)) then ((0, 0, 0, 1), 0)
    else if p = ((1, 0, 0, 0), (0, 1, 1, 0)) then ((1, 0, 0, 1), 0)
    else if p = ((0, 0, 1, 0), (1, 1, 0, 1)) then ((1, 1, 0, 0), 0)
    else if p = ((0, 0, 1, 0), (1, 0, 1, 1)) then ((1, 1, 1, 0), 0)
    else if p = ((1, 0, 1, 0), (0, 1, 1, 0)) then ((1, 1, 1, 1), 0)
    else ((0, 1, 0, 1), 0)

private lemma midWitness4_spec :
    ∀ u v : Vec4, bilin4 u v ≠ 0 →
      let m := midWitness4 u v
      u ≠ m.1 ∧ bilin4 u m.1 = 0 ∧ m.1 ≠ v ∧ bilin4 m.1 v = 0 ∧
      pairColor4 u 0 m.1 m.2 ≠ pairColor4 m.1 m.2 v 0 := by
  decide

private lemma rainbowConnectionNumber_fullCommutingGraph_extraspecialTwoTwo :
    (fullCommutingGraph (ExtraspecialPlus 2 2)).rainbowConnectionNumber = 2 := by
  have hlow := two_le_rainbowConnectionNumber_fullCommutingGraph extraspecialTwoTwo_not_comm
  let pairCol : ExtraspecialPlus 2 2 → ExtraspecialPlus 2 2 → Fin 2 :=
    fun a b ↦ pairColor4 (toVec4 a.vec) a.z (toVec4 b.vec) b.z
  have hsymm : ∀ a b, pairCol a b = pairCol b a := fun a b ↦
    pairColor4_symm (toVec4 a.vec) a.z (toVec4 b.vec) b.z
  let c : (fullCommutingGraph (ExtraspecialPlus 2 2)).EdgeLabeling (Fin 2) :=
    EdgeLabeling.ofSym2 _ (Sym2.lift ⟨pairCol, hsymm⟩)
  have hc : (fullCommutingGraph (ExtraspecialPlus 2 2)).IsRainbowConnectedColoring c := by
    rw [isRainbowConnectedColoring_iff]
    intro a b hab
    by_cases hadj : (fullCommutingGraph (ExtraspecialPlus 2 2)).Adj a b
    · exact ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj c⟩
    · have hnc : bilin4 (toVec4 a.vec) (toVec4 b.vec) ≠ 0 := by
        intro h0
        apply hadj
        refine fullCommutingGraph_adj.mpr ⟨hab, (ExtraspecialPlus.commute_iff a b).mpr ?_⟩
        rwa [stdSympBilin_eq_bilin4]
      have ha0 : toVec4 a.vec ≠ 0 := fun h ↦ hnc (by simp [h, bilin4])
      have hb0 : toVec4 b.vec ≠ 0 := fun h ↦ hnc (by simp [h, bilin4])
      have hspec := midWitness4_spec (toVec4 a.vec) (toVec4 b.vec) hnc
      rcases hspec with ⟨ham, hcm1, hmb, hcm2, hcol⟩
      let m : ExtraspecialPlus 2 2 :=
        ⟨ofVec4 (midWitness4 (toVec4 a.vec) (toVec4 b.vec)).1,
          (midWitness4 (toVec4 a.vec) (toVec4 b.vec)).2⟩
      have h1 : (fullCommutingGraph (ExtraspecialPlus 2 2)).Adj a m :=
        fullCommutingGraph_adj.mpr
          ⟨fun h ↦ ham (by
              have h' := congrArg (fun g : ExtraspecialPlus 2 2 ↦ toVec4 g.vec) h
              simpa [m, toVec4_ofVec4] using h'),
            (ExtraspecialPlus.commute_iff a m).mpr (by
              rw [stdSympBilin_eq_bilin4, toVec4_ofVec4]; exact hcm1)⟩
      have h2 : (fullCommutingGraph (ExtraspecialPlus 2 2)).Adj m b :=
        fullCommutingGraph_adj.mpr
          ⟨fun h ↦ hmb (by
              have h' := congrArg (fun g : ExtraspecialPlus 2 2 ↦ toVec4 g.vec) h
              simpa [m, toVec4_ofVec4] using h'),
            (ExtraspecialPlus.commute_iff m b).mpr (by
              rw [stdSympBilin_eq_bilin4, toVec4_ofVec4]; exact hcm2)⟩
      refine ⟨Walk.cons h1 h2.toWalk, (Walk.isRainbow_cons_toWalk_iff h1 h2 c).mpr ?_⟩
      change pairColor4 (toVec4 a.vec) a.z (toVec4 m.vec) m.z ≠
        pairColor4 (toVec4 m.vec) m.z (toVec4 b.vec) b.z
      have hl : pairColor4 (toVec4 a.vec) a.z (toVec4 m.vec) m.z =
          pairColor4 (toVec4 a.vec) 0 (midWitness4 (toVec4 a.vec) (toVec4 b.vec)).1 m.z := by
        simp [pairColor4, ha0, m, toVec4_ofVec4]
      have hr : pairColor4 (toVec4 m.vec) m.z (toVec4 b.vec) b.z =
          pairColor4 (midWitness4 (toVec4 a.vec) (toVec4 b.vec)).1 m.z (toVec4 b.vec) 0 := by
        rw [pairColor4_symm, pairColor4_symm _ _ (toVec4 b.vec) 0]
        simp [pairColor4, hb0, m, toVec4_ofVec4]
      rw [hl, hr]
      exact hcol
  exact le_antisymm (isKRainbowConnected_iff.mpr ⟨c, hc⟩).rainbowConnectionNumber_le hlow

/-- Counterexample to the literal un-repaired statement of Theorem 3.3 (`\label{Thm:5}`,
`main.tex:204-212`, logged in `README.md#formalization-notes`): in `ExtraspecialPlus 2 2` (order 32,
center `H` of
order 2), five maximal abelian subgroups forming a symplectic spread satisfy all literal
hypotheses of Theorem 3.3 with `2 ^ |H| = 4 < 5 = |T|`, yet `rc(CG(Γ, X)) = 2 ≠ 3`. -/
theorem counterexample_thm5_literal :
    ∃ (H : Set (ExtraspecialPlus 2 2)) (T : Set (Subgroup (ExtraspecialPlus 2 2))),
      ¬ IsMulCommutative (ExtraspecialPlus 2 2) ∧
      2 ≤ H.ncard ∧
      T ⊆ maximalAbelianSubgroups (ExtraspecialPlus 2 2) ∧
      2 ≤ T.ncard ∧
      (∀ Θ₁ ∈ T, ∀ Θ₂ ∈ T, Θ₁ ≠ Θ₂ →
        (Θ₁ : Set (ExtraspecialPlus 2 2)) ∩ (Θ₂ : Set (ExtraspecialPlus 2 2)) = H) ∧
      2 ^ H.ncard < T.ncard ∧
      (subsetCommutingGraph (ExtraspecialPlus 2 2)
        (⋃ Θ ∈ T, (Θ : Set (ExtraspecialPlus 2 2)))).rainbowConnectionNumber = 2 := by
  let H : Set (ExtraspecialPlus 2 2) := (Subgroup.center (ExtraspecialPlus 2 2) : Set _)
  let T : Set (Subgroup (ExtraspecialPlus 2 2)) := Set.range spreadSubgroup
  have hHcard : H.ncard = 2 := by
    rw [← Nat.card_coe_set_eq]; exact natCard_center_extraspecialTwoTwo
  have hTcard : T.ncard = 5 := by
    rw [Set.ncard_range_of_injective spreadSubgroup_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hunion : (⋃ Θ ∈ T, (Θ : Set (ExtraspecialPlus 2 2))) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, SetLike.mem_coe, exists_prop]
    obtain ⟨i, hi⟩ := spreadMem4_props.2.2.2.2.2 (toVec4 g.vec)
    exact ⟨spreadSubgroup i, ⟨i, rfl⟩, hi⟩
  refine ⟨H, T, extraspecialTwoTwo_not_comm, by omega, ?_, by omega, ?_,
    by rw [hHcard, hTcard]; norm_num, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact spreadSubgroup_mem_maximalAbelianSubgroups i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact spreadSubgroup_inter_eq_center fun hij ↦ hne (congrArg spreadSubgroup hij)
  · rw [hunion, rainbowConnectionNumber_subsetCommutingGraph_univ]
    exact rainbowConnectionNumber_fullCommutingGraph_extraspecialTwoTwo

/-- Negation of the literal un-repaired statement of Theorem 3.3 (`\label{Thm:5}`,
`main.tex:204-212`, `README.md#formalization-notes`). -/
theorem not_thm5_literal_unrepaired :
    ¬ ∀ (Γ : Type) [Group Γ] [Finite Γ], ¬ IsMulCommutative Γ →
        ∀ (H : Set Γ), 2 ≤ H.ncard → ∀ (T : Set (Subgroup Γ)),
        T ⊆ maximalAbelianSubgroups Γ → 2 ≤ T.ncard →
        (∀ Θ₁ ∈ T, ∀ Θ₂ ∈ T, Θ₁ ≠ Θ₂ → (Θ₁ : Set Γ) ∩ (Θ₂ : Set Γ) = H) →
        ((subsetCommutingGraph Γ (⋃ Θ ∈ T, (Θ : Set Γ))).rainbowConnectionNumber = 2 ↔
          T.ncard ≤ 2 ^ H.ncard) ∧
        ((subsetCommutingGraph Γ (⋃ Θ ∈ T, (Θ : Set Γ))).rainbowConnectionNumber = 3 ↔
          2 ^ H.ncard < T.ncard) := by
  intro hall
  obtain ⟨H, T, hΓ, hH, hT, hT2, hinter, hlt, hrc2⟩ := counterexample_thm5_literal
  have hbad := (hall (ExtraspecialPlus 2 2) hΓ H hH T hT hT2 hinter).1.mp hrc2
  omega

/-- Counterexample to the literal un-repaired statement of Theorem 3.4 (`\label{Thm:6}`,
`main.tex:276-278`, logged in `README.md#formalization-notes`): in `ExtraspecialPlus 2 2` (order 32,
zero maximal
abelian subgroups of order 2), five maximal abelian subgroups with pairwise intersection `H`
(`|H| = 2`, `2 ^ |H| = 4 < 5 = |T|`) satisfy all literal hypotheses of Theorem 3.4, yet
`rc(CG(Γ)) = 2 ≠ 3`. -/
theorem counterexample_thm6_literal :
    ∃ (H : Set (ExtraspecialPlus 2 2)) (T : Set (Subgroup (ExtraspecialPlus 2 2))),
      ¬ IsMulCommutative (ExtraspecialPlus 2 2) ∧
      (maximalAbelianSubgroupsOfOrderTwo (ExtraspecialPlus 2 2)).ncard ≤ 3 ∧
      1 ≤ H.ncard ∧
      T ⊆ maximalAbelianSubgroups (ExtraspecialPlus 2 2) ∧
      2 ≤ T.ncard ∧
      (∀ Θ₁ ∈ T, ∀ Θ₂ ∈ T, Θ₁ ≠ Θ₂ →
        (Θ₁ : Set (ExtraspecialPlus 2 2)) ∩ (Θ₂ : Set (ExtraspecialPlus 2 2)) = H) ∧
      2 ^ H.ncard < T.ncard ∧
      (fullCommutingGraph (ExtraspecialPlus 2 2)).rainbowConnectionNumber = 2 := by
  obtain ⟨H, T, hΓ, hH, hT, hT2, hinter, hlt, _⟩ := counterexample_thm5_literal
  refine ⟨H, T, hΓ, ?_, by omega, hT, hT2, hinter, hlt,
    rainbowConnectionNumber_fullCommutingGraph_extraspecialTwoTwo⟩
  rw [maximalAbelianSubgroupsOfOrderTwo_extraspecialTwoTwo_eq_empty, Set.ncard_empty]
  norm_num

/-- Negation of the literal un-repaired statement of Theorem 3.4 (`\label{Thm:6}`,
`main.tex:276-278`, `README.md#formalization-notes`). -/
theorem not_thm6_literal_unrepaired :
    ¬ ∀ (Γ : Type) [Group Γ] [Finite Γ], ¬ IsMulCommutative Γ →
        (maximalAbelianSubgroupsOfOrderTwo Γ).ncard ≤ 3 →
        ∀ (H : Set Γ), 1 ≤ H.ncard → ∀ (T : Set (Subgroup Γ)),
        T ⊆ maximalAbelianSubgroups Γ → 2 ≤ T.ncard →
        (∀ Θ₁ ∈ T, ∀ Θ₂ ∈ T, Θ₁ ≠ Θ₂ → (Θ₁ : Set Γ) ∩ (Θ₂ : Set Γ) = H) →
        2 ^ H.ncard < T.ncard →
        (fullCommutingGraph Γ).rainbowConnectionNumber = 3 := by
  intro hall
  obtain ⟨H, T, hΓ, hord2, hH, hT, hT2, hinter, hlt, hrc2⟩ := counterexample_thm6_literal
  have hrc3 := hall (ExtraspecialPlus 2 2) hΓ hord2 H hH T hT hT2 hinter hlt
  rw [hrc2] at hrc3
  norm_num at hrc3

end Counterexample

/-! ### 5. Concrete Intended-Domain Group Examples (`D_6`, `D_8`, `Q_{16}`, `D_{10}`) -/

section Examples

private lemma ca_group_maximalAbelianSubgroups {Γ : Type*} [Group Γ] {k : ℕ}
    (hΓ : ¬ IsMulCommutative Γ)
    (hca : ∀ g x y : Γ, (∃ z : Γ, g * z ≠ z * g) → g * x = x * g → g * y = y * g → x * y = y * x)
    (reps : Fin k → Γ)
    (hnoncent : ∀ i : Fin k, ∃ z : Γ, reps i * z ≠ z * reps i)
    (hnoncomm : ∀ i j : Fin k, i ≠ j → reps i * reps j ≠ reps j * reps i)
    (hcov : ∀ g : Γ, (∃ z : Γ, g * z ≠ z * g) → ∃ i : Fin k, g * reps i = reps i * g) :
    (maximalAbelianSubgroups Γ).ncard = k ∧
    (∀ Θ₁ ∈ maximalAbelianSubgroups Γ, ∀ Θ₂ ∈ maximalAbelianSubgroups Γ,
      Θ₁ ≠ Θ₂ → Θ₁ ⊓ Θ₂ = Subgroup.center Γ) := by
  have hcent_ab : ∀ g : Γ, (∃ z : Γ, g * z ≠ z * g) →
      IsAbelianSubgroup (Subgroup.centralizer ({g} : Set Γ)) := fun g hg ↦
    isAbelianSubgroup_iff.mpr fun x hx y hy ↦
      hca g x y hg (Subgroup.mem_centralizer_iff.mp hx g rfl)
        (Subgroup.mem_centralizer_iff.mp hy g rfl)
  have hcent_max : ∀ g : Γ, (∃ z : Γ, g * z ≠ z * g) →
      Subgroup.centralizer ({g} : Set Γ) ∈ maximalAbelianSubgroups Γ := fun g hg ↦ by
    rw [mem_maximalAbelianSubgroups_iff, isMaximalAbelianSubgroup_iff]
    refine ⟨hcent_ab g hg, fun K hKab hle ↦ le_antisymm (fun x hx ↦ ?_) hle⟩
    refine Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ ?_
    exact isAbelianSubgroup_iff.mp hKab
      (hle (Subgroup.mem_centralizer_iff.mpr fun _ h' ↦ h' ▸ rfl)) hx
  have hmax_eq : ∀ M ∈ maximalAbelianSubgroups Γ,
      ∃ i : Fin k, M = Subgroup.centralizer ({reps i} : Set Γ) := by
    intro M hM
    have hnot_le : ¬ M ≤ Subgroup.center Γ := fun hle ↦ by
      have hnotall : ¬ ∀ a b : Γ, Commute a b := fun hall ↦ hΓ ⟨⟨hall⟩⟩
      push Not at hnotall
      rcases hnotall with ⟨a, b, hab⟩
      have haM : a ∈ M := (mem_maximalAbelianSubgroups_iff.mp hM).mem_iff_forall_commute.mpr
        fun z hz ↦ Subgroup.mem_center_iff.mp (hle hz) a
      exact hab (Subgroup.mem_center_iff.mp (hle haM) b).symm
    obtain ⟨g, hgM, hgC⟩ : ∃ g ∈ M, g ∉ Subgroup.center Γ := by
      by_contra hall; push Not at hall; exact hnot_le hall
    have hgn : ∃ z : Γ, g * z ≠ z * g := by
      by_contra hall; push Not at hall
      exact hgC (Subgroup.mem_center_iff.mpr fun z ↦ (hall z).symm)
    obtain ⟨i, hgi⟩ := hcov g hgn
    have hMle : M ≤ Subgroup.centralizer ({g} : Set Γ) := fun x hx ↦
      Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸
        isAbelianSubgroup_iff.mp
          (isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp hM)).1 hgM hx
    have hMg : M = Subgroup.centralizer ({g} : Set Γ) :=
      ((isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp hM)).2 _
        (hcent_ab g hgn) hMle).symm
    have hgle : Subgroup.centralizer ({g} : Set Γ) ≤ Subgroup.centralizer ({reps i} : Set Γ) :=
      fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸
        (hca g x (reps i) hgn (Subgroup.mem_centralizer_iff.mp hx g rfl) hgi).symm
    have hgi_eq := ((isMaximalAbelianSubgroup_iff.mp
      (mem_maximalAbelianSubgroups_iff.mp (hcent_max g hgn))).2 _
      (hcent_ab (reps i) (hnoncent i)) hgle).symm
    exact ⟨i, hMg.trans hgi_eq⟩
  have hrange : maximalAbelianSubgroups Γ =
      Set.range (fun i : Fin k ↦ Subgroup.centralizer ({reps i} : Set Γ)) := by
    ext M
    exact ⟨fun hM ↦ by obtain ⟨i, rfl⟩ := hmax_eq M hM; exact ⟨i, rfl⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ hcent_max (reps i) (hnoncent i)⟩
  have hinj : Function.Injective (fun i : Fin k ↦ Subgroup.centralizer ({reps i} : Set Γ)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hmem : reps j ∈ Subgroup.centralizer ({reps j} : Set Γ) :=
      Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ rfl
    rw [← hij, Subgroup.mem_centralizer_iff] at hmem
    exact hnoncomm i j hne (hmem (reps i) rfl)
  refine ⟨by rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fin], fun Θ₁ hΘ₁ Θ₂ hΘ₂ hne ↦ le_antisymm ?_
      (le_inf (mem_maximalAbelianSubgroups_iff.mp hΘ₁).center_le
        (mem_maximalAbelianSubgroups_iff.mp hΘ₂).center_le)⟩
  intro g ⟨hg1, hg2⟩
  by_contra hgC
  have hgn : ∃ z : Γ, g * z ≠ z * g := by
    by_contra hall; push Not at hall
    exact hgC (Subgroup.mem_center_iff.mpr fun z ↦ (hall z).symm)
  have hle1 : Θ₁ ≤ Subgroup.centralizer ({g} : Set Γ) := fun x hx ↦
    Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸
      isAbelianSubgroup_iff.mp
        (isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp hΘ₁)).1 hg1 hx
  have hle2 : Θ₂ ≤ Subgroup.centralizer ({g} : Set Γ) := fun x hx ↦
    Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸
      isAbelianSubgroup_iff.mp
        (isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp hΘ₂)).1 hg2 hx
  have heq1 := (isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp hΘ₁)).2 _
    (hcent_ab g hgn) hle1
  have heq2 := (isMaximalAbelianSubgroup_iff.mp (mem_maximalAbelianSubgroups_iff.mp hΘ₂)).2 _
    (hcent_ab g hgn) hle2
  exact hne (heq1.symm.trans heq2)

private lemma natCard_center_eq_card_finset {Γ : Type*} [Group Γ]
    (S : Finset Γ) (hS : ∀ g : Γ, (∀ x : Γ, x * g = g * x) ↔ g ∈ S) :
    Nat.card (Subgroup.center Γ) = S.card := by
  have hcoe : (Subgroup.center Γ : Set Γ) = (S : Set Γ) := by
    ext g; rw [SetLike.mem_coe, Subgroup.mem_center_iff, Finset.mem_coe, hS]
  rw [← Set.ncard_coe_finset S, ← hcoe, Set.ncard_def]
  rfl

/-- Concrete example (`main.tex:296`, Figure 3b): the dihedral group `D_6` (`DihedralGroup 3`) has
trivial center, 4 maximal abelian subgroups (3 of order 2) with pairwise intersection `{1}`,
witnessing non-vacuity of `thm6_of_all_maximalAbelianSubgroups` and `rc(CG(D_6)) = 3`. -/
theorem rainbowConnectionNumber_fullCommutingGraph_dihedralGroup_three :
    ¬ IsMulCommutative (DihedralGroup 3) ∧
    Nat.card (Subgroup.center (DihedralGroup 3)) = 1 ∧
    (maximalAbelianSubgroups (DihedralGroup 3)).ncard = 4 ∧
    (maximalAbelianSubgroupsOfOrderTwo (DihedralGroup 3)).ncard ≤ 3 ∧
    (fullCommutingGraph (DihedralGroup 3)).rainbowConnectionNumber = 3 := by
  have hnc : ¬ IsMulCommutative (DihedralGroup 3) := fun h ↦ by
    have hcm := h.is_comm.comm (DihedralGroup.r (1 : ZMod 3)) (DihedralGroup.sr (0 : ZMod 3))
    revert hcm; decide
  have hZ : Nat.card (Subgroup.center (DihedralGroup 3)) = 1 :=
    natCard_center_eq_card_finset {DihedralGroup.r 0} (by decide)
  let reps : Fin 4 → DihedralGroup 3 :=
    ![DihedralGroup.r 1, DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2]
  obtain ⟨hcard, hinter⟩ := ca_group_maximalAbelianSubgroups hnc (by decide) reps
    (by decide) (by decide) (by decide)
  have hiso_le : (isolatedInvolutions (DihedralGroup 3)).ncard ≤ 3 := by
    have hsub : isolatedInvolutions (DihedralGroup 3) ⊆
        ({DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2} :
          Finset (DihedralGroup 3)) := fun a ha ↦ by
      rw [mem_isolatedInvolutions_iff, isIsolatedInvolution_iff, Group.isInvolution_iff] at ha
      have ha' : (a ^ 2 = 1 ∧ a ≠ 1) ∧ ∀ b : DihedralGroup 3, b ≠ 1 → a * b = b * a → b = a := ha
      clear ha
      revert a ha'; decide
    calc (isolatedInvolutions (DihedralGroup 3)).ncard
        ≤ (({DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2} :
            Finset (DihedralGroup 3)) : Set (DihedralGroup 3)).ncard := Set.ncard_le_ncard hsub
      _ = ({DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2} :
            Finset (DihedralGroup 3)).card := Set.ncard_coe_finset _
      _ ≤ 3 := by decide
  have hord2 : (maximalAbelianSubgroupsOfOrderTwo (DihedralGroup 3)).ncard ≤ 3 := by
    rwa [ncard_maximalAbelianSubgroupsOfOrderTwo_eq_ncard_isolatedInvolutions]
  have hinter_set : ∀ Θ₁ ∈ maximalAbelianSubgroups (DihedralGroup 3),
      ∀ Θ₂ ∈ maximalAbelianSubgroups (DihedralGroup 3),
      Θ₁ ≠ Θ₂ → (Θ₁ : Set (DihedralGroup 3)) ∩ (Θ₂ : Set (DihedralGroup 3)) =
        (Subgroup.center (DihedralGroup 3) : Set (DihedralGroup 3)) := fun Θ₁ h₁ Θ₂ h₂ hne ↦ by
    rw [← Subgroup.coe_inf, hinter Θ₁ h₁ Θ₂ h₂ hne]
  have hlt : 2 ^ (Subgroup.center (DihedralGroup 3) : Set (DihedralGroup 3)).ncard <
      (maximalAbelianSubgroups (DihedralGroup 3)).ncard := by
    rw [Set.ncard_def, hcard]
    change 2 ^ Nat.card (Subgroup.center (DihedralGroup 3)) < 4
    rw [hZ]; norm_num
  exact ⟨hnc, hZ, hcard, hord2, thm6_of_all_maximalAbelianSubgroups hnc hord2 hinter_set hlt⟩

/-- Concrete example (`main.tex:179, 291`): the dihedral group `D_8` (`DihedralGroup 4`) has
center of order 2 and 3 maximal abelian subgroups (`3 ≤ 2 ^ 2`) with pairwise intersection equal
to the center, witnessing the `rc = 2` branch of Corollary 3.5 (`cor1`). -/
theorem rainbowConnectionNumber_fullCommutingGraph_dihedralGroup_four :
    ¬ IsMulCommutative (DihedralGroup 4) ∧
    Nat.card (Subgroup.center (DihedralGroup 4)) = 2 ∧
    (maximalAbelianSubgroups (DihedralGroup 4)).ncard = 3 ∧
    (fullCommutingGraph (DihedralGroup 4)).rainbowConnectionNumber = 2 := by
  have hnc : ¬ IsMulCommutative (DihedralGroup 4) := fun h ↦ by
    have hcm := h.is_comm.comm (DihedralGroup.r (1 : ZMod 4)) (DihedralGroup.sr (0 : ZMod 4))
    revert hcm; decide
  have hZ : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 :=
    natCard_center_eq_card_finset {DihedralGroup.r 0, DihedralGroup.r 2} (by decide)
  let reps : Fin 3 → DihedralGroup 4 :=
    ![DihedralGroup.r 1, DihedralGroup.sr 0, DihedralGroup.sr 1]
  obtain ⟨hcard, hinter⟩ := ca_group_maximalAbelianSubgroups hnc (by decide) reps
    (by decide) (by decide) (by decide)
  refine ⟨hnc, hZ, hcard, (cor1_rainbowConnectionNumber_fullCommutingGraph hnc (by omega)
    hinter).1.mpr (by rw [hcard, hZ]; norm_num)⟩

/-- Concrete example (`main.tex:304`, Figure 4): the generalized quaternion group `Q_{16}`
(`QuaternionGroup 4`) has center of order 2 and 5 maximal abelian subgroups (`2 ^ 2 < 5`) with
pairwise intersection equal to the center, witnessing the `rc = 3` branch of Corollary 3.5 and
Theorem 3.4 with `rc(CG(Q_{16})) = 3`. -/
theorem rainbowConnectionNumber_fullCommutingGraph_quaternionGroup_four :
    ¬ IsMulCommutative (QuaternionGroup 4) ∧
    Nat.card (Subgroup.center (QuaternionGroup 4)) = 2 ∧
    (maximalAbelianSubgroups (QuaternionGroup 4)).ncard = 5 ∧
    (fullCommutingGraph (QuaternionGroup 4)).rainbowConnectionNumber = 3 := by
  have hnc : ¬ IsMulCommutative (QuaternionGroup 4) := fun h ↦ by
    have hcm := h.is_comm.comm (QuaternionGroup.a (1 : ZMod 8)) (QuaternionGroup.xa (0 : ZMod 8))
    revert hcm; decide
  have hZ : Nat.card (Subgroup.center (QuaternionGroup 4)) = 2 :=
    natCard_center_eq_card_finset {QuaternionGroup.a 0, QuaternionGroup.a 4} (by decide)
  let reps : Fin 5 → QuaternionGroup 4 :=
    ![QuaternionGroup.a 1, QuaternionGroup.xa 0, QuaternionGroup.xa 1,
      QuaternionGroup.xa 2, QuaternionGroup.xa 3]
  obtain ⟨hcard, hinter⟩ := ca_group_maximalAbelianSubgroups hnc (by decide) reps
    (by decide) (by decide) (by decide)
  refine ⟨hnc, hZ, hcard, (cor1_rainbowConnectionNumber_fullCommutingGraph hnc (by omega)
    hinter).2.mpr (by rw [hcard, hZ]; norm_num)⟩

/-- Concrete example (`main.tex:319-346`): the dihedral group `D_{10}` (`DihedralGroup 5`) is a
finite nonabelian group with trivial center and 5 isolated involutions (equivalently, 5 maximal
abelian subgroups of order 2), witnessing non-vacuity of Theorem 3.6 and
Corollary 3.7 with `rc(CG(D_{10})) = 5`. -/
theorem rainbowConnectionNumber_fullCommutingGraph_dihedralGroup_five :
    ¬ IsMulCommutative (DihedralGroup 5) ∧
    Subgroup.center (DihedralGroup 5) = ⊥ ∧
    (isolatedInvolutions (DihedralGroup 5)).ncard = 5 ∧
    (fullCommutingGraph (DihedralGroup 5)).rainbowConnectionNumber = 5 := by
  have hnc : ¬ IsMulCommutative (DihedralGroup 5) := fun h ↦ by
    have hcm := h.is_comm.comm (DihedralGroup.r (1 : ZMod 5)) (DihedralGroup.sr (0 : ZMod 5))
    revert hcm; decide
  have hZ : Subgroup.center (DihedralGroup 5) = ⊥ := by
    ext g
    rw [Subgroup.mem_center_iff, Subgroup.mem_bot]
    revert g; decide
  have hiso_eq : isolatedInvolutions (DihedralGroup 5) =
      (({DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2,
          DihedralGroup.sr 3, DihedralGroup.sr 4} : Finset (DihedralGroup 5)) :
        Set (DihedralGroup 5)) := by
    ext a
    rw [mem_isolatedInvolutions_iff, isIsolatedInvolution_iff, Group.isInvolution_iff,
      Finset.mem_coe]
    have hiff : ((a ^ 2 = 1 ∧ a ≠ 1) ∧ ∀ b : DihedralGroup 5, b ≠ 1 → a * b = b * a → b = a) ↔
        a ∈ ({DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2,
              DihedralGroup.sr 3, DihedralGroup.sr 4} : Finset (DihedralGroup 5)) := by
      revert a; decide
    exact hiff
  have hiso : (isolatedInvolutions (DihedralGroup 5)).ncard = 5 := by
    rw [hiso_eq, Set.ncard_coe_finset]
    decide
  exact ⟨hnc, hZ, hiso,
    (cor2_rainbowConnectionNumber_eq_iff_isolatedInvolutions (by decide : 4 ≤ 5)).mpr
      ⟨hnc, hZ, hiso⟩⟩

end Examples

end Papers.arxiv_2311_10308
