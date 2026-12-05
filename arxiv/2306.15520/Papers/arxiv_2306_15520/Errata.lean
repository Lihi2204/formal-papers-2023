module

/- Source paper attribution (adapted work):
Petr Kiyashko, "Bases for counting functions on free monoids and groups",
arXiv:2306.15520 (2023-06-27), https://arxiv.org/abs/2306.15520.
Copyright © 2023 Petr Kiyashko.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_15520.MainTheorems

/-!
# Compiled-Source Statement Discrepancies and Sharp Repairs

Formal counterexamples on genuine rank-2 free monoids and groups over `ℝ` (`ℚ`, `ℝ`, `ℂ`), together
with sharp repaired statements, for the two compiled-source discrepancies documented in
`Papers/arxiv_2306_15520/README.md` (`## Formalization Notes`):

1. **Depth-representation uniqueness (`main.tex`, lines 118–119)**: representations allowing `1`
   are not unique at non-zero depth because `elemCountFun 𝕜 α 1 = ∑ s, elemCountFun 𝕜 α (of s)`
   (`FreeMonoid`) and `= ∑ s, elemCountFun 𝕜 α (mk [s])` (`FreeGroup`); uniqueness holds for all
   elements of `countingSubmodule 𝕜 α` once representations are restricted to non-identity words.
2. **Preimage of `ker σ₂` (`main.tex`, lines 881–883, 901–902)**: `{symExt 𝕜 w | w}` spans
   `ker σ₂ ⊆ Br(F)` (when embedded into `countingSubmodule 𝕜 α`), not its preimage
   `σ₁⁻¹(ker σ₂) = ker σ₁ ⊔ span {symExt 𝕜 w | w}` (which contains `symRel 𝕜 (of a) ∉ span symExt`).

## Main declarations

- `Papers.arxiv_2306_15520.FreeMonoid.repDepth`,
  `Papers.arxiv_2306_15520.FreeMonoid.HasMinimalDepth`,
  `Papers.arxiv_2306_15520.FreeMonoid.exists_two_minimal_depth_one_reps`,
  `Papers.arxiv_2306_15520.FreeMonoid.nonunique_minimal_depth_finTwo_real`,
  `Papers.arxiv_2306_15520.FreeMonoid.not_forall_unique_minimal_depth_rep`,
  `Papers.arxiv_2306_15520.FreeMonoid.existsUnique_nonempty_rep`.
- `Papers.arxiv_2306_15520.FreeGroup.repDepth`,
  `Papers.arxiv_2306_15520.FreeGroup.HasMinimalDepth`,
  `Papers.arxiv_2306_15520.FreeGroup.exists_two_minimal_depth_one_reps`,
  `Papers.arxiv_2306_15520.FreeGroup.nonunique_minimal_depth_finTwo_real`,
  `Papers.arxiv_2306_15520.FreeGroup.not_forall_unique_minimal_depth_rep`,
  `Papers.arxiv_2306_15520.FreeGroup.existsUnique_nonempty_rep`,
  `Papers.arxiv_2306_15520.FreeGroup.symRel_mem_comap_ker_sigma2`,
  `Papers.arxiv_2306_15520.FreeGroup.symRel_of_mem_comap_ker_sigma2_and_notMem_span_symExt`,
  `Papers.arxiv_2306_15520.FreeGroup.symRel_notMem_span_symExt_finTwo_real`,
  `Papers.arxiv_2306_15520.FreeGroup.comap_ker_sigma2_ne_span_symExt`,
  `Papers.arxiv_2306_15520.FreeGroup.map_inclusion_ker_sigma2`,
  `Papers.arxiv_2306_15520.FreeGroup.comap_ker_sigma2_eq_ker_sigma1_sup_span_symExt`,
  `Papers.arxiv_2306_15520.FreeGroup.comap_ker_sigma2_eq_span_symRel_symExt`.

## Source correspondence

- Section 1 (`main.tex`, lines 104–120):
  `Papers.arxiv_2306_15520.FreeMonoid.repDepth`,
  `Papers.arxiv_2306_15520.FreeMonoid.HasMinimalDepth`,
  `Papers.arxiv_2306_15520.FreeMonoid.exists_two_minimal_depth_one_reps`,
  `Papers.arxiv_2306_15520.FreeMonoid.nonunique_minimal_depth_finTwo_real`,
  `Papers.arxiv_2306_15520.FreeMonoid.not_forall_unique_minimal_depth_rep`,
  `Papers.arxiv_2306_15520.FreeMonoid.existsUnique_nonempty_rep`,
  `Papers.arxiv_2306_15520.FreeGroup.repDepth`,
  `Papers.arxiv_2306_15520.FreeGroup.HasMinimalDepth`,
  `Papers.arxiv_2306_15520.FreeGroup.exists_two_minimal_depth_one_reps`,
  `Papers.arxiv_2306_15520.FreeGroup.nonunique_minimal_depth_finTwo_real`,
  `Papers.arxiv_2306_15520.FreeGroup.not_forall_unique_minimal_depth_rep`,
  `Papers.arxiv_2306_15520.FreeGroup.existsUnique_nonempty_rep`.
- Section 4 (`main.tex`, lines 881–883, 901–902):
  `Papers.arxiv_2306_15520.FreeGroup.symRel_mem_comap_ker_sigma2`,
  `Papers.arxiv_2306_15520.FreeGroup.symRel_of_mem_comap_ker_sigma2_and_notMem_span_symExt`,
  `Papers.arxiv_2306_15520.FreeGroup.symRel_notMem_span_symExt_finTwo_real`,
  `Papers.arxiv_2306_15520.FreeGroup.comap_ker_sigma2_ne_span_symExt`,
  `Papers.arxiv_2306_15520.FreeGroup.map_inclusion_ker_sigma2`,
  `Papers.arxiv_2306_15520.FreeGroup.comap_ker_sigma2_eq_ker_sigma1_sup_span_symExt`,
  `Papers.arxiv_2306_15520.FreeGroup.comap_ker_sigma2_eq_span_symRel_symExt`.

## Formalization Notes

See `Papers/arxiv_2306_15520/README.md` (`## Formalization Notes`) for full prose descriptions and
citations.
-/

public section

namespace Papers.arxiv_2306_15520

namespace FreeMonoid

section Errata

/-- Depth of a finite linear-combination representation `c : _root_.FreeMonoid α →₀ 𝕜`, given by
the maximum word length in `c.support` (and `0` for the empty combination). -/
noncomputable def repDepth {𝕜 α : Type*} [Zero 𝕜] (c : _root_.FreeMonoid α →₀ 𝕜) : ℕ :=
  c.support.sup fun w ↦ w.toList.length

/-- Definitional unfolding of `Papers.arxiv_2306_15520.FreeMonoid.repDepth`. -/
theorem repDepth_def {𝕜 α : Type*} [Zero 𝕜] (c : _root_.FreeMonoid α →₀ 𝕜) :
    repDepth c = c.support.sup fun w ↦ w.toList.length := by rfl

/-- Predicate stating that `d` is the minimal depth among all finite linear-combination
representations of `f ∈ countingSubmodule 𝕜 α` (allowing `1`). -/
def HasMinimalDepth {𝕜 α : Type*} [Field 𝕜] (f : countingSubmodule 𝕜 α) (d : ℕ) : Prop :=
  (∃ c : _root_.FreeMonoid α →₀ 𝕜,
      Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f ∧ repDepth c = d) ∧
    ∀ c : _root_.FreeMonoid α →₀ 𝕜,
      Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f → d ≤ repDepth c

/-- Definitional unfolding of `Papers.arxiv_2306_15520.FreeMonoid.HasMinimalDepth`. -/
theorem hasMinimalDepth_def {𝕜 α : Type*} [Field 𝕜] (f : countingSubmodule 𝕜 α) (d : ℕ) :
    HasMinimalDepth f d =
      ((∃ c : _root_.FreeMonoid α →₀ 𝕜,
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f ∧ repDepth c = d) ∧
        ∀ c : _root_.FreeMonoid α →₀ 𝕜,
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f → d ≤ repDepth c) := by rfl

@[simp, grind =] theorem hasMinimalDepth_iff {𝕜 α : Type*} [Field 𝕜]
    (f : countingSubmodule 𝕜 α) (d : ℕ) :
    HasMinimalDepth f d ↔
      (∃ c : _root_.FreeMonoid α →₀ 𝕜,
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f ∧ repDepth c = d) ∧
        ∀ c : _root_.FreeMonoid α →₀ 𝕜,
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f → d ≤ repDepth c := by
  exact Iff.rfl

/-- Over any field `𝕜` and finite alphabet `α` with distinct letters `a₁ ≠ a₂`, the generator
count `elemCountFun 𝕜 α (_root_.FreeMonoid.of a₁)` has minimal representation depth `1` (nonzero)
yet admits two distinct representations of depth `1`. -/
theorem exists_two_minimal_depth_one_reps {𝕜 α : Type*} [Field 𝕜] [Finite α]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) :
    HasMinimalDepth (elemCountFun 𝕜 α (_root_.FreeMonoid.of a₁)) 1 ∧
      ∃ c₁ c₂ : _root_.FreeMonoid α →₀ 𝕜,
        c₁ ≠ c₂ ∧
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c₁ =
            elemCountFun 𝕜 α (_root_.FreeMonoid.of a₁) ∧
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c₂ =
            elemCountFun 𝕜 α (_root_.FreeMonoid.of a₁) ∧
          repDepth c₁ = 1 ∧ repDepth c₂ = 1 := by
  classical
  have := Fintype.ofFinite α
  let c₁ : _root_.FreeMonoid α →₀ 𝕜 := Finsupp.single (_root_.FreeMonoid.of a₁) 1
  let c₂ : _root_.FreeMonoid α →₀ 𝕜 :=
    Finsupp.single 1 1 -
      ∑ s ∈ Finset.univ.erase a₁, Finsupp.single (_root_.FreeMonoid.of s) 1
  have hc₁_eq : Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c₁ =
      elemCountFun 𝕜 α (_root_.FreeMonoid.of a₁) := by
    simp [c₁]
  have hc₁_dep : repDepth c₁ = 1 := by
    rw [repDepth_def]
    simp [c₁, one_ne_zero]
  have hmin_ge : ∀ c : _root_.FreeMonoid α →₀ 𝕜,
      Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c =
        elemCountFun 𝕜 α (_root_.FreeMonoid.of a₁) →
        1 ≤ repDepth c := by
    intro c hc
    by_contra hlt
    have hd0 : repDepth c = 0 := by omega
    rw [repDepth_def] at hd0
    have hsupp : ∀ w ∈ c.support, w = 1 := fun w hw ↦ by
      have hle : w.toList.length ≤ 0 :=
        hd0 ▸ Finset.le_sup (f := fun w : _root_.FreeMonoid α ↦ w.toList.length) hw
      exact _root_.FreeMonoid.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle))
    have hc_eq : Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c =
        c 1 • elemCountFun 𝕜 α 1 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      by_cases h1 : (1 : _root_.FreeMonoid α) ∈ c.support
      · have hsub : c.support = {1} := Finset.Subset.antisymm
          (fun w hw ↦ Finset.mem_singleton.mpr (hsupp w hw)) (Finset.singleton_subset_iff.mpr h1)
        rw [hsub, Finset.sum_singleton]
      · have hemp : c.support = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦
          h1 (hsupp w hw ▸ hw)
        rw [hemp, Finset.sum_empty, Finsupp.notMem_support_iff.mp h1, zero_smul]
    have hfun := hc_eq.symm.trans hc
    have hval1 := congrArg (fun g : countingSubmodule 𝕜 α ↦ g.1 (_root_.FreeMonoid.of a₁)) hfun
    have hval2 := congrArg (fun g : countingSubmodule 𝕜 α ↦ g.1 (_root_.FreeMonoid.of a₂)) hfun
    have he1 : elemCount 𝕜 (_root_.FreeMonoid.of a₁) (_root_.FreeMonoid.of a₁) = 1 :=
      elemCount_self fun h ↦ by
        simpa using congrArg _root_.FreeMonoid.toList h
    have he2 : elemCount 𝕜 (_root_.FreeMonoid.of a₁) (_root_.FreeMonoid.of a₂) = 0 :=
      elemCount_eq_zero_of_length_le_of_ne (by simp) fun h ↦
        ha (by simpa using congrArg _root_.FreeMonoid.toList h)
    simp only [SetLike.val_smul, Pi.smul_apply, coe_elemCountFun, elemCount_one_left,
      _root_.FreeMonoid.toList_of, List.length_singleton, Nat.cast_one, smul_eq_mul, mul_one,
      he1, he2] at hval1 hval2
    exact one_ne_zero (hval1.symm.trans hval2)
  have hc₂_eq : Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c₂ =
      elemCountFun 𝕜 α (_root_.FreeMonoid.of a₁) := by
    simp only [c₂, map_sub, map_sum, Finsupp.linearCombination_single, one_smul]
    rw [elemCountFun_one_eq_sum, ← Finset.add_sum_erase Finset.univ
      (fun s : α ↦ elemCountFun 𝕜 α (_root_.FreeMonoid.of s)) (Finset.mem_univ a₁)]
    abel
  have hc₂_dep_le : repDepth c₂ ≤ 1 := by
    rw [repDepth_def, Finset.sup_le_iff]
    intro w hw
    by_contra hlt
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hlt
    have hwof : ∀ s : α, w ≠ _root_.FreeMonoid.of s := fun s h ↦ by simp [h] at hlt
    have hcz : c₂ w = 0 := by
      simp [c₂, hw1.symm, fun s ↦ (hwof s).symm]
    exact (Finsupp.mem_support_iff.mp hw) hcz
  have hc₂_dep : repDepth c₂ = 1 := le_antisymm hc₂_dep_le (hmin_ge c₂ hc₂_eq)
  have hne : c₁ ≠ c₂ := by
    intro h
    have h1 := congrArg (fun f : _root_.FreeMonoid α →₀ 𝕜 ↦ f 1) h
    have hc1_at_1 : c₁ 1 = 0 := by simp [c₁]
    have hc2_at_1 : c₂ 1 = 1 := by simp [c₂]
    rw [hc1_at_1, hc2_at_1] at h1
    exact zero_ne_one h1
  exact ⟨⟨⟨c₁, hc₁_eq, hc₁_dep⟩, hmin_ge⟩, c₁, c₂, hne, hc₁_eq, hc₂_eq, hc₁_dep, hc₂_dep⟩

/-- Concrete counterexample to unrestricted depth-representation uniqueness on
`_root_.FreeMonoid (Fin 2)` over `ℝ`. -/
theorem nonunique_minimal_depth_finTwo_real :
    HasMinimalDepth (elemCountFun ℝ (Fin 2) (_root_.FreeMonoid.of 0)) 1 ∧
      ∃ c₁ c₂ : _root_.FreeMonoid (Fin 2) →₀ ℝ,
        c₁ ≠ c₂ ∧
          Finsupp.linearCombination ℝ (elemCountFun ℝ (Fin 2)) c₁ =
            elemCountFun ℝ (Fin 2) (_root_.FreeMonoid.of 0) ∧
          Finsupp.linearCombination ℝ (elemCountFun ℝ (Fin 2)) c₂ =
            elemCountFun ℝ (Fin 2) (_root_.FreeMonoid.of 0) ∧
          repDepth c₁ = 1 ∧ repDepth c₂ = 1 := by
  exact exists_two_minimal_depth_one_reps (by decide : (0 : Fin 2) ≠ 1)

/-- Direct negation of unrestricted depth-representation uniqueness on `_root_.FreeMonoid (Fin 2)`
over `ℝ`. -/
theorem not_forall_unique_minimal_depth_rep :
    ¬ ∀ (f : countingSubmodule ℝ (Fin 2)) (d : ℕ), d ≠ 0 → HasMinimalDepth f d →
      ∃! c : _root_.FreeMonoid (Fin 2) →₀ ℝ,
        Finsupp.linearCombination ℝ (elemCountFun ℝ (Fin 2)) c = f ∧ repDepth c = d := by
  intro h
  obtain ⟨hmin, c₁, c₂, hne, hc₁_eq, hc₂_eq, hc₁_dep, hc₂_dep⟩ :=
    nonunique_minimal_depth_finTwo_real
  have hex := h (elemCountFun ℝ (Fin 2) (_root_.FreeMonoid.of 0)) 1 one_ne_zero hmin
  exact hne (hex.unique ⟨hc₁_eq, hc₁_dep⟩ ⟨hc₂_eq, hc₂_dep⟩)

/-- Sharp repair for representation uniqueness on `_root_.FreeMonoid`: every
`f ∈ countingSubmodule 𝕜 α` has a unique finite linear combination representation over
non-identity words `w ≠ 1`. -/
theorem existsUnique_nonempty_rep {𝕜 α : Type*} [Field 𝕜] [Finite α]
    (f : countingSubmodule 𝕜 α) :
    ∃! c : {w : _root_.FreeMonoid α // w ≠ 1} →₀ 𝕜,
      Finsupp.linearCombination 𝕜 (fun w : {w : _root_.FreeMonoid α // w ≠ 1} ↦
        elemCountFun 𝕜 α w.1) c = f := by
  have := Fintype.ofFinite α
  have hfun : (fun w : {w : _root_.FreeMonoid α // w ≠ 1} ↦ elemCountFun 𝕜 α w.1) =
      ⇑(countingBasis 𝕜 α) := funext fun w ↦ (countingBasis_apply 𝕜 α w).symm
  rw [hfun]
  refine ⟨(countingBasis 𝕜 α).repr f, (countingBasis 𝕜 α).linearCombination_repr f, fun c hc ↦ ?_⟩
  exact (countingBasis 𝕜 α).linearIndependent
    (hc.trans ((countingBasis 𝕜 α).linearCombination_repr f).symm)

end Errata

end FreeMonoid

namespace FreeGroup

section Errata

/-- Depth of a finite linear-combination representation `c : _root_.FreeGroup α →₀ 𝕜`, given by
the maximum reduced word length in `c.support` (and `0` for the empty combination). -/
noncomputable def repDepth {𝕜 α : Type*} [Zero 𝕜] (c : _root_.FreeGroup α →₀ 𝕜) : ℕ := by
  classical exact c.support.sup fun w ↦ w.toWord.length

/-- Definitional unfolding of `Papers.arxiv_2306_15520.FreeGroup.repDepth`. -/
theorem repDepth_def {𝕜 α : Type*} [Zero 𝕜] (c : _root_.FreeGroup α →₀ 𝕜) :
    repDepth c = by classical exact c.support.sup fun w ↦ w.toWord.length := by rfl

/-- Predicate stating that `d` is the minimal depth among all finite linear-combination
representations of `f ∈ countingSubmodule 𝕜 α` (allowing `1`). -/
def HasMinimalDepth {𝕜 α : Type*} [Field 𝕜] (f : countingSubmodule 𝕜 α) (d : ℕ) : Prop :=
  (∃ c : _root_.FreeGroup α →₀ 𝕜,
      Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f ∧ repDepth c = d) ∧
    ∀ c : _root_.FreeGroup α →₀ 𝕜,
      Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f → d ≤ repDepth c

/-- Definitional unfolding of `Papers.arxiv_2306_15520.FreeGroup.HasMinimalDepth`. -/
theorem hasMinimalDepth_def {𝕜 α : Type*} [Field 𝕜] (f : countingSubmodule 𝕜 α) (d : ℕ) :
    HasMinimalDepth f d =
      ((∃ c : _root_.FreeGroup α →₀ 𝕜,
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f ∧ repDepth c = d) ∧
        ∀ c : _root_.FreeGroup α →₀ 𝕜,
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f → d ≤ repDepth c) := by rfl

@[simp, grind =] theorem hasMinimalDepth_iff {𝕜 α : Type*} [Field 𝕜]
    (f : countingSubmodule 𝕜 α) (d : ℕ) :
    HasMinimalDepth f d ↔
      (∃ c : _root_.FreeGroup α →₀ 𝕜,
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f ∧ repDepth c = d) ∧
        ∀ c : _root_.FreeGroup α →₀ 𝕜,
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c = f → d ≤ repDepth c := by
  exact Iff.rfl

/-- Over any field `𝕜` and finite alphabet `α` with distinct letters `a₁ ≠ a₂`, the generator
count `elemCountFun 𝕜 α (_root_.FreeGroup.of a₁)` has minimal representation depth `1` (nonzero)
yet admits two distinct representations of depth `1`. -/
theorem exists_two_minimal_depth_one_reps {𝕜 α : Type*} [Field 𝕜] [Finite α]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) :
    HasMinimalDepth (elemCountFun 𝕜 α (_root_.FreeGroup.of a₁)) 1 ∧
      ∃ c₁ c₂ : _root_.FreeGroup α →₀ 𝕜,
        c₁ ≠ c₂ ∧
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c₁ =
            elemCountFun 𝕜 α (_root_.FreeGroup.of a₁) ∧
          Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c₂ =
            elemCountFun 𝕜 α (_root_.FreeGroup.of a₁) ∧
          repDepth c₁ = 1 ∧ repDepth c₂ = 1 := by
  classical
  have := Fintype.ofFinite α
  let c₁ : _root_.FreeGroup α →₀ 𝕜 := Finsupp.single (_root_.FreeGroup.of a₁) 1
  let c₂ : _root_.FreeGroup α →₀ 𝕜 :=
    Finsupp.single 1 1 -
      ∑ s ∈ Finset.univ.erase (a₁, true), Finsupp.single (_root_.FreeGroup.mk [s]) 1
  have hrep_eq : ∀ c : _root_.FreeGroup α →₀ 𝕜,
      repDepth c = c.support.sup fun w ↦ w.toWord.length := fun c ↦ by
    rw [repDepth_def]
  have hc₁_eq : Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c₁ =
      elemCountFun 𝕜 α (_root_.FreeGroup.of a₁) := by
    simp [c₁]
  have hc₁_dep : repDepth c₁ = 1 := by
    rw [hrep_eq]
    simp [c₁, one_ne_zero]
  have hmin_ge : ∀ c : _root_.FreeGroup α →₀ 𝕜,
      Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c =
        elemCountFun 𝕜 α (_root_.FreeGroup.of a₁) →
        1 ≤ repDepth c := by
    intro c hc
    by_contra hlt
    have hd0 : repDepth c = 0 := by omega
    rw [hrep_eq] at hd0
    have hsupp : ∀ w ∈ c.support, w = 1 := fun w hw ↦ by
      have hle : w.toWord.length ≤ 0 :=
        hd0 ▸ Finset.le_sup (f := fun w : _root_.FreeGroup α ↦ w.toWord.length) hw
      exact _root_.FreeGroup.toWord_eq_nil_iff.mp
        (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle))
    have hc_eq : Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c =
        c 1 • elemCountFun 𝕜 α 1 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      by_cases h1 : (1 : _root_.FreeGroup α) ∈ c.support
      · have hsub : c.support = {1} := Finset.Subset.antisymm
          (fun w hw ↦ Finset.mem_singleton.mpr (hsupp w hw)) (Finset.singleton_subset_iff.mpr h1)
        rw [hsub, Finset.sum_singleton]
      · have hemp : c.support = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦
          h1 (hsupp w hw ▸ hw)
        rw [hemp, Finset.sum_empty, Finsupp.notMem_support_iff.mp h1, zero_smul]
    have hfun := hc_eq.symm.trans hc
    have hval1 := congrArg (fun g : countingSubmodule 𝕜 α ↦ g.1 (_root_.FreeGroup.of a₁)) hfun
    have hval2 := congrArg (fun g : countingSubmodule 𝕜 α ↦ g.1 (_root_.FreeGroup.of a₂)) hfun
    have he1 : elemCount 𝕜 (_root_.FreeGroup.of a₁) (_root_.FreeGroup.of a₁) = 1 :=
      elemCount_self (_root_.FreeGroup.of_ne_one a₁)
    have he2 : elemCount 𝕜 (_root_.FreeGroup.of a₁) (_root_.FreeGroup.of a₂) = 0 :=
      elemCount_eq_zero_of_length_le_of_ne (by simp) fun h ↦
        ha (_root_.FreeGroup.of_injective h)
    simp only [SetLike.val_smul, Pi.smul_apply, coe_elemCountFun, elemCount_one_left,
      _root_.FreeGroup.toWord_of, List.length_singleton, Nat.cast_one, smul_eq_mul, mul_one,
      he1, he2] at hval1 hval2
    exact one_ne_zero (hval1.symm.trans hval2)
  have hc₂_eq : Finsupp.linearCombination 𝕜 (elemCountFun 𝕜 α) c₂ =
      elemCountFun 𝕜 α (_root_.FreeGroup.of a₁) := by
    simp only [c₂, map_sub, map_sum, Finsupp.linearCombination_single, one_smul]
    rw [elemCountFun_one_eq_sum, ← Finset.add_sum_erase Finset.univ
      (fun s : α × Bool ↦ elemCountFun 𝕜 α (_root_.FreeGroup.mk [s])) (Finset.mem_univ (a₁, true))]
    change elemCountFun 𝕜 α (_root_.FreeGroup.of a₁) + _ - _ = _
    abel
  have hc₂_dep_le : repDepth c₂ ≤ 1 := by
    rw [hrep_eq, Finset.sup_le_iff]
    intro w hw
    by_contra hlt
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hlt
    have hwmk : ∀ s : α × Bool, w ≠ _root_.FreeGroup.mk [s] := fun s h ↦ by
      rw [h, _root_.FreeGroup.toWord_mk, _root_.FreeGroup.reduce_singleton, List.length_singleton]
        at hlt
      omega
    have hcz : c₂ w = 0 := by
      simp [c₂, hw1.symm, fun s ↦ (hwmk s).symm]
    exact (Finsupp.mem_support_iff.mp hw) hcz
  have hc₂_dep : repDepth c₂ = 1 := le_antisymm hc₂_dep_le (hmin_ge c₂ hc₂_eq)
  have hne : c₁ ≠ c₂ := by
    intro h
    have h1 := congrArg (fun f : _root_.FreeGroup α →₀ 𝕜 ↦ f 1) h
    have hne_mk : ∀ s : α × Bool, (_root_.FreeGroup.mk [s] : _root_.FreeGroup α) ≠ 1 :=
      fun s heq ↦ by
        have := congrArg _root_.FreeGroup.toWord heq
        simp at this
    have hc1_at_1 : c₁ 1 = 0 := by simp [c₁, (_root_.FreeGroup.of_ne_one a₁).symm]
    have hc2_at_1 : c₂ 1 = 1 := by simp [c₂, hne_mk]
    rw [hc1_at_1, hc2_at_1] at h1
    exact zero_ne_one h1
  exact ⟨⟨⟨c₁, hc₁_eq, hc₁_dep⟩, hmin_ge⟩, c₁, c₂, hne, hc₁_eq, hc₂_eq, hc₁_dep, hc₂_dep⟩

/-- Concrete counterexample to unrestricted depth-representation uniqueness on
`_root_.FreeGroup (Fin 2)` over `ℝ`. -/
theorem nonunique_minimal_depth_finTwo_real :
    HasMinimalDepth (elemCountFun ℝ (Fin 2) (_root_.FreeGroup.of 0)) 1 ∧
      ∃ c₁ c₂ : _root_.FreeGroup (Fin 2) →₀ ℝ,
        c₁ ≠ c₂ ∧
          Finsupp.linearCombination ℝ (elemCountFun ℝ (Fin 2)) c₁ =
            elemCountFun ℝ (Fin 2) (_root_.FreeGroup.of 0) ∧
          Finsupp.linearCombination ℝ (elemCountFun ℝ (Fin 2)) c₂ =
            elemCountFun ℝ (Fin 2) (_root_.FreeGroup.of 0) ∧
          repDepth c₁ = 1 ∧ repDepth c₂ = 1 := by
  exact exists_two_minimal_depth_one_reps (by decide : (0 : Fin 2) ≠ 1)

/-- Direct negation of unrestricted depth-representation uniqueness on `_root_.FreeGroup (Fin 2)`
over `ℝ`. -/
theorem not_forall_unique_minimal_depth_rep :
    ¬ ∀ (f : countingSubmodule ℝ (Fin 2)) (d : ℕ), d ≠ 0 → HasMinimalDepth f d →
      ∃! c : _root_.FreeGroup (Fin 2) →₀ ℝ,
        Finsupp.linearCombination ℝ (elemCountFun ℝ (Fin 2)) c = f ∧ repDepth c = d := by
  intro h
  obtain ⟨hmin, c₁, c₂, hne, hc₁_eq, hc₂_eq, hc₁_dep, hc₂_dep⟩ :=
    nonunique_minimal_depth_finTwo_real
  have hex := h (elemCountFun ℝ (Fin 2) (_root_.FreeGroup.of 0)) 1 one_ne_zero hmin
  exact hne (hex.unique ⟨hc₁_eq, hc₁_dep⟩ ⟨hc₂_eq, hc₂_dep⟩)

/-- Sharp repair for representation uniqueness on `_root_.FreeGroup`: every
`f ∈ countingSubmodule 𝕜 α` has a unique finite linear combination representation over
non-identity elements `w ≠ 1`. -/
theorem existsUnique_nonempty_rep {𝕜 α : Type*} [Field 𝕜] [Finite α]
    (f : countingSubmodule 𝕜 α) :
    ∃! c : {w : _root_.FreeGroup α // w ≠ 1} →₀ 𝕜,
      Finsupp.linearCombination 𝕜 (fun w : {w : _root_.FreeGroup α // w ≠ 1} ↦
        elemCountFun 𝕜 α w.1) c = f := by
  have := Fintype.ofFinite α
  have hfun : (fun w : {w : _root_.FreeGroup α // w ≠ 1} ↦ elemCountFun 𝕜 α w.1) =
      ⇑(countingBasis 𝕜 α) := funext fun w ↦ (countingBasis_apply 𝕜 α w).symm
  rw [hfun]
  refine ⟨(countingBasis 𝕜 α).repr f, (countingBasis 𝕜 α).linearCombination_repr f, fun c hc ↦ ?_⟩
  exact (countingBasis 𝕜 α).linearIndependent
    (hc.trans ((countingBasis 𝕜 α).linearCombination_repr f).symm)

/-- Every symmetry relation `symRel 𝕜 w` lies in the preimage `σ₁⁻¹(ker σ₂)`. -/
theorem symRel_mem_comap_ker_sigma2 (𝕜 α : Type*) [NormedField 𝕜] (w : _root_.FreeGroup α) :
    symRel 𝕜 w ∈ (LinearMap.ker (sigma2 𝕜 α)).comap (sigma1 𝕜 α) := by
  simp [Submodule.mem_comap]

private lemma sigma1_eq_two_smul_of_mem_span_symExt {𝕜 α : Type*} [Field 𝕜] [Fintype α]
    {g : countingSubmodule 𝕜 α} (hg : g ∈ Submodule.span 𝕜 (Set.range (symExt 𝕜 (α := α)))) :
    Submodule.inclusion (brooksSubmodule_le_countingSubmodule 𝕜 α) (sigma1 𝕜 α g) =
      (2 : 𝕜) • g := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨w, rfl⟩; exact sigma1_symExt_eq_two_smul 𝕜 w
  · simp
  · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, smul_add]
  · intro c x _ hx; rw [map_smul, map_smul, hx, smul_comm]

/-- For any letter `a : α` over a non-ultrametric normed field `𝕜`,
`symRel 𝕜 (_root_.FreeGroup.of a)` lies in `σ₁⁻¹(ker σ₂)` but not in `span {symExt 𝕜 w | w}`,
refuting the intermediate Section 4 claim that `{se_w}` spans `σ₁⁻¹(ker σ₂)`. -/
theorem symRel_of_mem_comap_ker_sigma2_and_notMem_span_symExt {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) [Fintype α] (a : α) :
    symRel 𝕜 (_root_.FreeGroup.of a) ∈ (LinearMap.ker (sigma2 𝕜 α)).comap (sigma1 𝕜 α) ∧
      symRel 𝕜 (_root_.FreeGroup.of a) ∉
        Submodule.span 𝕜 (Set.range (symExt 𝕜 (α := α))) := by
  classical
  refine ⟨symRel_mem_comap_ker_sigma2 𝕜 α (_root_.FreeGroup.of a), fun hmem ↦ ?_⟩
  have h2eq := sigma1_eq_two_smul_of_mem_span_symExt hmem
  rw [sigma1_symRel_eq_zero, map_zero] at h2eq
  have hval := congrArg (fun f : countingSubmodule 𝕜 α ↦ f.1 (_root_.FreeGroup.of a)) h2eq
  have hchar : CharZero 𝕜 := NormedField.charZero_of_not_isUltrametricDist hArch
  have h2ne : (2 : 𝕜) ≠ 0 := by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)
  have hinv0 : elemCount 𝕜 (_root_.FreeGroup.of a)⁻¹ (_root_.FreeGroup.of a) = 0 :=
    elemCount_eq_zero_of_length_le_of_ne (by simp) fun h ↦ by
      have := congrArg _root_.FreeGroup.toWord h
      simp [_root_.FreeGroup.invRev] at this
  have hs1 : (symRel 𝕜 (_root_.FreeGroup.of a)).1 (_root_.FreeGroup.of a) = 1 := by
    rw [coe_symRel, symRelFun_def, Pi.add_apply, elemCount_self (_root_.FreeGroup.of_ne_one a),
      hinv0, add_zero]
  simp only [Submodule.coe_zero, Pi.zero_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
    hs1, mul_one] at hval
  exact h2ne hval.symm

/-- Concrete witness on `_root_.FreeGroup (Fin 2)` over `ℝ` that `symRel ℝ (_root_.FreeGroup.of 0)`
belongs to `σ₁⁻¹(ker σ₂)` without belonging to `span {symExt ℝ w | w}`. -/
theorem symRel_notMem_span_symExt_finTwo_real :
    symRel ℝ (_root_.FreeGroup.of (0 : Fin 2)) ∈
        (LinearMap.ker (sigma2 ℝ (Fin 2))).comap (sigma1 ℝ (Fin 2)) ∧
      symRel ℝ (_root_.FreeGroup.of (0 : Fin 2)) ∉
        Submodule.span ℝ (Set.range (symExt ℝ (α := Fin 2))) := by
  exact symRel_of_mem_comap_ker_sigma2_and_notMem_span_symExt
    (NormedField.not_isUltrametricDist_of_rcLike ℝ) 0

/-- Direct negation of the intermediate Section 4 claim that `{se_w}` spans `σ₁⁻¹(ker σ₂)` on
`_root_.FreeGroup (Fin 2)` over `ℝ`. -/
theorem comap_ker_sigma2_ne_span_symExt :
    (LinearMap.ker (sigma2 ℝ (Fin 2))).comap (sigma1 ℝ (Fin 2)) ≠
      Submodule.span ℝ (Set.range (symExt ℝ (α := Fin 2))) := by
  intro h
  obtain ⟨hmem, hnot⟩ := symRel_notMem_span_symExt_finTwo_real
  exact hnot (h ▸ hmem)

/-- Sharp repair for the intermediate step in Section 4: embedded into `countingSubmodule 𝕜 α`,
`ker σ₂` (rather than its preimage `σ₁⁻¹(ker σ₂)`) is spanned by `{symExt 𝕜 w | w}`. -/
theorem map_inclusion_ker_sigma2 {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) [Fintype α] [Nontrivial α] :
    Submodule.map (Submodule.inclusion (brooksSubmodule_le_countingSubmodule 𝕜 α))
        (LinearMap.ker (sigma2 𝕜 α)) =
      Submodule.span 𝕜 (Set.range (symExt 𝕜 (α := α))) := by
  rw [ker_sigma2_eq_span_sigma1_leftExt hArch, map_inclusion_brooksSymExtSpan]

/-- Sharp repair for the preimage `σ₁⁻¹(ker σ₂)`: it equals `ker σ₁ ⊔ span {symExt 𝕜 w | w}`. -/
theorem comap_ker_sigma2_eq_ker_sigma1_sup_span_symExt {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) [Fintype α] [Nontrivial α] :
    (LinearMap.ker (sigma2 𝕜 α)).comap (sigma1 𝕜 α) =
      LinearMap.ker (sigma1 𝕜 α) ⊔ Submodule.span 𝕜 (Set.range (symExt 𝕜 (α := α))) := by
  rw [← LinearMap.ker_comp, ← sigma_def, ← brooksCountingKernel_def,
    brooksCountingKernel_eq_span_symRel_symExt hArch, Submodule.span_union,
    ← ker_sigma1_eq_span_symRel]

/-- The preimage `σ₁⁻¹(ker σ₂)` is spanned jointly by `{symRel 𝕜 w | w}` and `{symExt 𝕜 w | w}`
(and equals `brooksCountingKernel 𝕜 α`). -/
theorem comap_ker_sigma2_eq_span_symRel_symExt {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) [Fintype α] [Nontrivial α] :
    (LinearMap.ker (sigma2 𝕜 α)).comap (sigma1 𝕜 α) =
      Submodule.span 𝕜 (Set.range (symRel 𝕜 (α := α)) ∪ Set.range (symExt 𝕜 (α := α))) := by
  rw [comap_ker_sigma2_eq_ker_sigma1_sup_span_symExt hArch, Submodule.span_union,
    ker_sigma1_eq_span_symRel]

end Errata

end FreeGroup

end Papers.arxiv_2306_15520
