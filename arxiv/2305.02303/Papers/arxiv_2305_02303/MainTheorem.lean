module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liran Ron-George, Ariel Yadin, "Groups with
   finitely many Busemann points", arXiv:2305.02303 (v1), https://arxiv.org/abs/2305.02303.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02303.FiniteBusemann
public import Papers.arxiv_2305_02303.LinearGrowth

import PaperLib.GroupTheory.Growth.QuasiIsometry

/-!
# Main Characterization Theorem and Non-Abelian Witness

Main equivalence characterizing virtually `ℤ` groups via finiteness of Cayley Busemann and
horofunction boundaries (Theorem 1.3, `\label{thm:main}`) together with the non-abelian
intended-domain witness on the infinite dihedral group `DihedralGroup 0`, from Liran Ron-George
and Ariel Yadin, *Groups with finitely many Busemann points* (`arXiv:2305.02303v1`,
`finite_Buseman_boundary-arxiv.tex`).

All declarations live strictly in `namespace Papers.«arxiv-2305.02303»` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_02303

open Filter Function Group Set
open scoped Pointwise

/-! ### 1. Main Characterization of Virtually `ℤ` Groups (Theorem 1.3) -/

section MainCharacterization

variable {G : Type*} [Group G]

/-- **Main Equivalence**: for an infinite finitely generated group `G`, the following three
properties are equivalent:
1. `G` is virtually `ℤ` (`IsVirtuallyZ G`);
2. for every finite symmetric generating set `S` of `G`, the Busemann boundary
   `cayleyBusemannBoundary S` is finite;
3. for every finite symmetric generating set `S` of `G`, the horofunction boundary
   `cayleyHoroboundary S` is finite. -/
theorem isVirtuallyZ_tfae [Infinite G] [Group.FG G] :
    List.TFAE
      [IsVirtuallyZ G,
       ∀ S : Set G, IsSymmetricGeneratingSet S → S.Finite → (cayleyBusemannBoundary S).Finite,
       ∀ S : Set G, IsSymmetricGeneratingSet S → S.Finite → (cayleyHoroboundary S).Finite] := by
  tfae_have 1 → 3 := fun hVZ S hS hfin ↦ finite_cayleyHoroboundary_of_isVirtuallyZ hVZ hS hfin
  tfae_have 3 → 2 := fun hH S hS hfin ↦
    (hH S hS hfin).subset (cayleyBusemannBoundary_subset_cayleyHoroboundary hS.closure_eq_top hfin)
  tfae_have 2 → 1 := by
    intro hB
    obtain ⟨S₀, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp ‹Group.FG G›
    let S : Set G := S₀ ∪ S₀⁻¹
    have hS_symm : IsSymmetricGeneratingSet S := by
      rw [isSymmetricGeneratingSet_iff]
      refine ⟨by ext g; simp [S, or_comm],
        eq_top_iff.mpr (hS₀_gen ▸ Subgroup.closure_mono Set.subset_union_left)⟩
    have hS_fin : S.Finite := hS₀_fin.union hS₀_fin.inv
    exact isVirtuallyZ_of_forall_cayleyBusemannBoundary_finite hS_symm hS_fin fun x ↦
      hB (S ∪ {x, x⁻¹}) (IsSymmetricGeneratingSet.union_pair hS_symm x)
        (hS_fin.union ((Set.finite_singleton x⁻¹).insert x))
  tfae_finish

/-- An infinite finitely generated group `G` is virtually `ℤ` if and only if every Cayley graph of
`G` has finite Busemann boundary. -/
theorem isVirtuallyZ_iff_forall_cayleyBusemannBoundary_finite [Infinite G] [Group.FG G] :
    IsVirtuallyZ G ↔
      ∀ S : Set G, IsSymmetricGeneratingSet S → S.Finite → (cayleyBusemannBoundary S).Finite :=
  isVirtuallyZ_tfae.out 1 2

/-- An infinite finitely generated group `G` is virtually `ℤ` if and only if every Cayley graph of
`G` has finite horofunction boundary. -/
theorem isVirtuallyZ_iff_forall_cayleyHoroboundary_finite [Infinite G] [Group.FG G] :
    IsVirtuallyZ G ↔
      ∀ S : Set G, IsSymmetricGeneratingSet S → S.Finite → (cayleyHoroboundary S).Finite :=
  isVirtuallyZ_tfae.out 1 3

end MainCharacterization

/-! ### 2. Non-Abelian Intended-Domain Witness (`DihedralGroup 0`) -/

/-- The reflection pair `{sr 0, sr 1}` is a finite symmetric generating set of the non-abelian
virtually `ℤ` group `DihedralGroup 0` whose Cayley graph has finite horofunction boundary equal to
its Busemann points. -/
theorem isSymmetricGeneratingSet_dihedralGroup_zero_sr_pair :
    let S : Set (DihedralGroup 0) := {DihedralGroup.sr 0, DihedralGroup.sr 1}
    IsSymmetricGeneratingSet S ∧ S.Finite ∧
      (cayleyHoroboundary S).Finite ∧
      cayleyHoroboundary S = cayleyBusemannPoints S := by
  let S : Set (DihedralGroup 0) := {DihedralGroup.sr 0, DihedralGroup.sr 1}
  have hS : IsSymmetricGeneratingSet S := by
    rw [isSymmetricGeneratingSet_iff]
    refine ⟨?_, closure_dihedralGroup_zero_sr_pair⟩
    ext g
    simp only [S, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨by rintro (hg | hg) <;> [exact Or.inl (inv_eq_iff_eq_inv.mp hg ▸ by simp);
      exact Or.inr (inv_eq_iff_eq_inv.mp hg ▸ by simp)],
      by rintro (rfl | rfl) <;> simp⟩
  have hfin : S.Finite := (Set.finite_singleton _).insert _
  exact ⟨hS, hfin,
    finite_cayleyHoroboundary_of_isVirtuallyZ isVirtuallyZ_dihedralGroup_zero hS hfin,
    cayleyHoroboundary_eq_cayleyBusemannPoints_of_isVirtuallyZ
      isVirtuallyZ_dihedralGroup_zero hS hfin⟩

end Papers.arxiv_2305_02303

end
