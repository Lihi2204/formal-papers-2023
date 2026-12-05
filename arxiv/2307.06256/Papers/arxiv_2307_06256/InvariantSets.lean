module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel S. Gevorgyan, "Groups of Binary
   Operations and Binary $G$-Spaces", arXiv:2307.06256v1, https://arxiv.org/abs/2307.06256v1, DOI:
   https://doi.org/10.1016/j.topol.2015.12.024. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06256.BinaryActions

import Mathlib.Topology.Algebra.Module.LocallyConvex
import Papers.arxiv_2307_06256.InvertibleGroup

/-!
# Invariant Sets, Binary Orbits, and Distributive Binary Actions

This module formalizes Section 5 (*Invariant Sets*) of Pavel S. Gevorgyan, *Groups of Binary
Operations and Binary $G$-Spaces*, `arXiv:2307.06256v1`, under standard Lean axioms.

For a continuous binary action `α : BinaryAction G X` of a topological monoid or group `G` on a
topological space `X`, a subset `A : Set X` is *invariant* (`BinaryAction.IsInvariant α A`) if
`α.groupImageSet A = A` (equivalently `α.groupImageSet A ⊆ A`, or `α g a a' ∈ A` for all `g : G`
and `a, a' ∈ A`). Arbitrary intersections of invariant subsets are invariant, whereas unions of
invariant subsets need not be invariant: under the affine binary action `BinaryAction.affineGL n`
of `GL(n, ℝ)` on `ℝⁿ`, every singleton `{x}` is invariant, yet for any distinct `x ≠ y`, the
two-point image `(BinaryAction.affineGL n).groupImageSet {x, y}` equals all of `ℝⁿ`, so `{x} ∪ {y}`
is not invariant.

The *binary orbit* `α.orbit x` (`[x]`) of `x : X` is the least invariant subset containing `x`,
defined as the intersection of all invariant subsets containing `x`. It always contains the
*diagonal set* `α.diagSet x = {y | ∃ g : G, α g x x = y}` (`G(x, x)`), and equals `α.diagSet x`
whenever `α.diagSet x` is invariant. A binary action `α` is *distributive*
(`BinaryAction.IsDistributive α`) if `α g (α h x x') (α h x x'') = α h x (α g x' x'')` for all
`g, h : G` and `x, x', x'' : X`. The twisted conjugation-multiplication binary action
`BinaryAction.conjMul G` of any topological group `G` on itself is distributive, whereas
`BinaryAction.affineGL` is distributive in dimension `1` and fails to be distributive in dimension
`2`. For any distributive binary action of a topological group `G` on `X`, every diagonal set
`α.diagSet x` is invariant and therefore coincides with the binary orbit `α.orbit x`.

## Main declarations

- `BinaryAction.IsInvariant`, `BinaryAction.isInvariant_def`,
  `BinaryAction.isInvariant_iff_subset`, `BinaryAction.isInvariant_iff_forall`,
  `BinaryAction.IsInvariant.apply_mem`, `BinaryAction.isInvariant_empty`,
  `BinaryAction.isInvariant_univ`, `BinaryAction.IsInvariant.inter`,
  `BinaryAction.isInvariant_sInter`, `BinaryAction.isInvariant_iInter`:
  invariant subsets `GA = A` and closure under binary and arbitrary intersections.
- `BinaryAction.isInvariant_singleton_affineGL`, `BinaryAction.groupImageSet_pair_affineGL`,
  `BinaryAction.groupImageSet_union_singleton_affineGL`,
  `BinaryAction.not_isInvariant_pair_affineGL`,
  `BinaryAction.not_isInvariant_union_singleton_affineGL`:
  singleton invariance, full-space two-point image `GL(n, ℝ){x, y} = ℝⁿ`, and union non-invariance
  for `BinaryAction.affineGL n`.
- `BinaryAction.orbit`, `BinaryAction.orbit_def`, `BinaryAction.diagSet`,
  `BinaryAction.diagSet_def`, `BinaryAction.mem_diagSet_iff`,
  `BinaryAction.apply_self_mem_diagSet`, `BinaryAction.diagSet_eq_groupImageSet_singleton`,
  `BinaryAction.isInvariant_orbit`, `BinaryAction.mem_orbit_self`,
  `BinaryAction.orbit_subset_of_isInvariant`, `BinaryAction.isLeast_orbit`,
  `BinaryAction.mem_diagSet_self`, `BinaryAction.diagSet_subset_orbit`,
  `BinaryAction.diagSet_eq_orbit_of_isInvariant`:
  binary orbits `[x]`, diagonal sets `G(x, x)`, minimality, and equality under invariance.
- `BinaryAction.IsDistributive`, `BinaryAction.isDistributive_def`,
  `BinaryAction.isDistributive_iff`, `BinaryAction.isDistributive_conjMul`,
  `BinaryAction.isDistributive_affineGL_one`, `BinaryAction.not_isDistributive_affineGL_two`,
  `BinaryAction.IsDistributive.isInvariant_diagSet`,
  `BinaryAction.IsDistributive.diagSet_eq_orbit`:
  distributive binary actions, Example 4, sharpness witnesses on `GL(1, ℝ)` and `GL(2, ℝ)`, and
  invariance of `G(x, x)` (with `G(x, x) = [x]`).
- `BinaryAction.isTopologicalGroup_invertibleBinaryOp_fin_two_real`,
  `BinaryAction.nontrivial_invertibleBinaryOp_fin_two_real`,
  `BinaryAction.intendedDomain_affineGL_two`, `BinaryAction.diagSet_conjMul`,
  `BinaryAction.orbit_conjMul`, `BinaryAction.natCard_invertibleBinaryOp_perm_fin_three`,
  `BinaryAction.intendedDomain_conjMul_perm_fin_three`:
  concrete non-degenerate intended-domain sanity checks on `Fin 2 → ℝ` and discrete
  `Equiv.Perm (Fin 3)`.

## Source correspondence

Formalizes Section 5 of `arXiv:2307.06256v1` (compiled equation numbers):

- Section 5, Definition 4 and intersection closure:
  `BinaryAction.IsInvariant`, `BinaryAction.isInvariant_def`,
  `BinaryAction.isInvariant_iff_subset`, `BinaryAction.isInvariant_iff_forall`,
  `BinaryAction.IsInvariant.apply_mem`, `BinaryAction.isInvariant_empty`,
  `BinaryAction.isInvariant_univ`, `BinaryAction.IsInvariant.inter`,
  `BinaryAction.isInvariant_sInter`, `BinaryAction.isInvariant_iInter`.
- Section 5, singleton invariance, two-point span `GL(n, ℝ){x, y} = ℝⁿ`, and union non-invariance:
  `BinaryAction.isInvariant_singleton_affineGL`,
  `BinaryAction.groupImageSet_pair_affineGL`,
  `BinaryAction.groupImageSet_union_singleton_affineGL`,
  `BinaryAction.not_isInvariant_pair_affineGL`,
  `BinaryAction.not_isInvariant_union_singleton_affineGL`.
- Section 5, Definition 5 and diagonal set inclusion/equality:
  `BinaryAction.orbit`, `BinaryAction.diagSet`, `BinaryAction.isLeast_orbit`,
  `BinaryAction.mem_diagSet_self`, `BinaryAction.diagSet_subset_orbit`,
  `BinaryAction.diagSet_eq_orbit_of_isInvariant`.
- Section 5, Definition 6 (Eq. (20)):
  `BinaryAction.IsDistributive`, `BinaryAction.isDistributive_def`,
  `BinaryAction.isDistributive_iff`.
- Section 5, Example 4: `BinaryAction.isDistributive_conjMul`.
- Section 5, Theorem 9:
  `BinaryAction.IsDistributive.isInvariant_diagSet`,
  `BinaryAction.IsDistributive.diagSet_eq_orbit`.
-/

public section

open Set
open scoped Matrix

namespace Papers.arxiv_2307_06256

namespace BinaryAction

/-! ### 1. Invariant subsets and intersection closure -/

section InvariantSubsets
variable {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]

/-- A subset `A : Set X` is *invariant* with respect to a binary action `α : BinaryAction G X` if
its full monoid/group image satisfies `α.groupImageSet A = A` (`GA = A`). -/
def IsInvariant (α : BinaryAction G X) (A : Set X) : Prop :=
  α.groupImageSet A = A

/-- Definitional formula for `BinaryAction.IsInvariant`. -/
theorem isInvariant_def (α : BinaryAction G X) (A : Set X) :
    α.IsInvariant A = (α.groupImageSet A = A) := by rfl

/-- Because `A ⊆ α.groupImageSet A` holds unconditionally, `A` is invariant if and only if
`α.groupImageSet A ⊆ A`. -/
@[grind =]
theorem isInvariant_iff_subset {α : BinaryAction G X} {A : Set X} :
    α.IsInvariant A ↔ α.groupImageSet A ⊆ A := by
  rw [isInvariant_def]
  exact ⟨fun h ↦ h.subset, fun h ↦ Subset.antisymm h (α.subset_groupImageSet A)⟩

/-- Pointwise characterization of invariance: `A` is invariant under `α` if and only if
`α g a a' ∈ A` for all `g : G` and all `a, a' ∈ A`. -/
theorem isInvariant_iff_forall {α : BinaryAction G X} {A : Set X} :
    α.IsInvariant A ↔ ∀ (g : G) ⦃a a' : X⦄, a ∈ A → a' ∈ A → α g a a' ∈ A := by
  rw [isInvariant_iff_subset, subset_def]
  constructor
  · intro h g a a' ha ha'
    exact h (α g a a') (α.apply_mem_groupImageSet g ha ha')
  · intro h y hy
    rcases mem_groupImageSet_iff.mp hy with ⟨g, a, ha, a', ha', rfl⟩
    exact h g ha ha'

/-- An invariant subset `A` satisfies `α.groupImageSet A = A`. -/
theorem IsInvariant.groupImageSet_eq {α : BinaryAction G X} {A : Set X} (hA : α.IsInvariant A) :
    α.groupImageSet A = A :=
  hA

/-- An invariant subset `A` is closed under applying `α g` to any pair of elements `a, a' ∈ A`. -/
theorem IsInvariant.apply_mem {α : BinaryAction G X} {A : Set X} (hA : α.IsInvariant A) (g : G)
    {a a' : X} (ha : a ∈ A) (ha' : a' ∈ A) : α g a a' ∈ A :=
  isInvariant_iff_forall.mp hA g ha ha'

/-- The empty subset `∅` is invariant under every binary action. -/
@[simp]
theorem isInvariant_empty (α : BinaryAction G X) : α.IsInvariant (∅ : Set X) := by
  rw [isInvariant_def, groupImageSet_empty]

/-- The whole space `Set.univ` is invariant under every binary action. -/
@[simp]
theorem isInvariant_univ (α : BinaryAction G X) : α.IsInvariant (Set.univ : Set X) := by
  rw [isInvariant_def, groupImageSet_univ]

/-- The intersection `A ∩ B` of two invariant subsets is invariant. -/
theorem IsInvariant.inter {α : BinaryAction G X} {A B : Set X} (hA : α.IsInvariant A)
    (hB : α.IsInvariant B) : α.IsInvariant (A ∩ B) := by
  rw [isInvariant_iff_forall]
  intro g a a' ha ha'
  exact ⟨hA.apply_mem g ha.1 ha'.1, hB.apply_mem g ha.2 ha'.2⟩

/-- The intersection `⋂₀ S` of any family `S` of invariant subsets is invariant. -/
theorem isInvariant_sInter {α : BinaryAction G X} {S : Set (Set X)}
    (hS : ∀ A ∈ S, α.IsInvariant A) : α.IsInvariant (⋂₀ S) := by
  rw [isInvariant_iff_forall]
  intro g a a' ha ha' A hAS
  exact (hS A hAS).apply_mem g (ha A hAS) (ha' A hAS)

/-- An indexed intersection `⋂ i, f i` of invariant subsets is invariant. -/
theorem isInvariant_iInter {ι : Sort*} {α : BinaryAction G X} {f : ι → Set X}
    (hf : ∀ i, α.IsInvariant (f i)) : α.IsInvariant (⋂ i, f i) := by
  rw [isInvariant_iff_forall]
  intro g a a' ha ha'
  exact mem_iInter.mpr fun i ↦ (hf i).apply_mem g (mem_iInter.mp ha i) (mem_iInter.mp ha' i)

end InvariantSubsets

/-! ### 2. Singleton invariance and union non-invariance for `GL(n, ℝ)` on `ℝⁿ` -/

section AffineGLInvariant

/-- Every singleton `{x}` in `Fin n → ℝ` is invariant under the affine binary action
`BinaryAction.affineGL n` of `GL(n, ℝ)`. -/
theorem isInvariant_singleton_affineGL (n : ℕ) (x : Fin n → ℝ) :
    (affineGL n).IsInvariant ({x} : Set (Fin n → ℝ)) := by
  rw [isInvariant_iff_forall]
  rintro A a a' ha ha'
  rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp ha']
  exact affineGL_self n A x

/-- `GL(n, ℝ)` acts transitively on nonzero vectors in `Fin n → ℝ`. -/
private theorem exists_gl_mulVec_eq {n : ℕ} {v w : Fin n → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ A : Matrix.GeneralLinearGroup (Fin n) ℝ, A.val *ᵥ v = w := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (ℝ ∙ v)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ℝ ∙ w)
  have hfinU : Module.finrank ℝ (ℝ ∙ v) + Module.finrank ℝ U = Module.finrank ℝ (Fin n → ℝ) :=
    Submodule.finrank_add_eq_of_isCompl hU
  have hfinW : Module.finrank ℝ (ℝ ∙ w) + Module.finrank ℝ W = Module.finrank ℝ (Fin n → ℝ) :=
    Submodule.finrank_add_eq_of_isCompl hW
  rw [finrank_span_singleton hv] at hfinU
  rw [finrank_span_singleton hw] at hfinW
  have hfin : Module.finrank ℝ U = Module.finrank ℝ W := by omega
  let eLine : (ℝ ∙ v) ≃ₗ[ℝ] (ℝ ∙ w) :=
    (LinearEquiv.toSpanNonzeroSingleton ℝ (Fin n → ℝ) v hv).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton ℝ (Fin n → ℝ) w hw)
  let eComp : U ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq U W hfin
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    (Submodule.prodEquivOfIsCompl (ℝ ∙ v) U hU).symm.trans
      ((eLine.prodCongr eComp).trans (Submodule.prodEquivOfIsCompl (ℝ ∙ w) W hW))
  let A : Matrix.GeneralLinearGroup (Fin n) ℝ :=
    Matrix.GeneralLinearGroup.toLin.symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin n → ℝ)).symm e)
  refine ⟨A, ?_⟩
  have hev : e v = w := by
    have hv_eq :
        (Submodule.prodEquivOfIsCompl (ℝ ∙ v) U hU).symm v =
          (⟨v, Submodule.mem_span_singleton_self v⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left (ℝ ∙ v) U hU
        ⟨v, Submodule.mem_span_singleton_self v⟩
    have hline_v : eLine ⟨v, Submodule.mem_span_singleton_self v⟩ =
        ⟨w, Submodule.mem_span_singleton_self w⟩ := by
      have hv1 :
          (LinearEquiv.toSpanNonzeroSingleton ℝ (Fin n → ℝ) v hv) 1 =
            ⟨v, Submodule.mem_span_singleton_self v⟩ := by
        ext i
        simp [LinearEquiv.toSpanNonzeroSingleton]
      have hw1 :
          (LinearEquiv.toSpanNonzeroSingleton ℝ (Fin n → ℝ) w hw) 1 =
            ⟨w, Submodule.mem_span_singleton_self w⟩ := by
        ext i
        simp [LinearEquiv.toSpanNonzeroSingleton]
      dsimp only [eLine]
      rw [LinearEquiv.trans_apply, ← hv1, LinearEquiv.symm_apply_apply, hw1]
    change Submodule.prodEquivOfIsCompl (ℝ ∙ w) W hW
      ((eLine.prodCongr eComp) ((Submodule.prodEquivOfIsCompl (ℝ ∙ v) U hU).symm v)) = w
    rw [hv_eq, LinearEquiv.prodCongr_apply, hline_v, map_zero, Submodule.coe_prodEquivOfIsCompl']
    simp
  have hA_apply : A.val *ᵥ v = e v := by
    have hlin : Matrix.GeneralLinearGroup.toLin A =
        (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin n → ℝ)).symm e :=
      Matrix.GeneralLinearGroup.toLin.apply_symm_apply _
    have hval : (Matrix.GeneralLinearGroup.toLin A).val v = e v := by
      rw [hlin]
      rfl
    simpa [Matrix.GeneralLinearGroup.toLin, Matrix.toLin'_apply] using hval
  exact hA_apply.trans hev

/-- For any two distinct points `x ≠ y` in `Fin n → ℝ`, the full `GL(n, ℝ)`-image of `{x, y}` under
`BinaryAction.affineGL n` is all of `Fin n → ℝ` (`GL(n, ℝ){x, y} = ℝⁿ`). -/
theorem groupImageSet_pair_affineGL {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y) :
    (affineGL n).groupImageSet ({x, y} : Set (Fin n → ℝ)) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ ?_
  by_cases hzx : z = x
  · subst hzx
    exact (affineGL n).subset_groupImageSet {z, y} (mem_insert z {y})
  · obtain ⟨A, hA⟩ := exists_gl_mulVec_eq (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hzx)
    refine mem_groupImageSet_iff.mpr ⟨A, x, mem_insert x {y}, y, mem_insert_of_mem x rfl, ?_⟩
    rw [affineGL_eq_add_mulVec_sub, hA, add_sub_cancel]

/-- For any two distinct points `x ≠ y` in `Fin n → ℝ`, the full `GL(n, ℝ)`-image of the union
`{x} ∪ {y}` under `BinaryAction.affineGL n` is all of `Fin n → ℝ`. -/
theorem groupImageSet_union_singleton_affineGL {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y) :
    (affineGL n).groupImageSet ({x} ∪ {y} : Set (Fin n → ℝ)) = Set.univ := by
  have hpair : ({x} ∪ {y} : Set (Fin n → ℝ)) = {x, y} := by
    ext z
    simp [or_comm]
  rw [hpair]
  exact groupImageSet_pair_affineGL hxy

/-- For any two distinct points `x ≠ y` in `Fin n → ℝ`, the two-point set `{x, y}` is not invariant
under `BinaryAction.affineGL n`. -/
theorem not_isInvariant_pair_affineGL {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y) :
    ¬ (affineGL n).IsInvariant ({x, y} : Set (Fin n → ℝ)) := by
  intro hinv
  have huniv : ({x, y} : Set (Fin n → ℝ)) = Set.univ :=
    hinv.groupImageSet_eq.symm.trans (groupImageSet_pair_affineGL hxy)
  have hmem : (2 : ℝ) • y - x ∈ ({x, y} : Set (Fin n → ℝ)) := by
    rw [huniv]
    exact mem_univ _
  rcases hmem with hx | hy
  · apply hxy
    have h2 : (2 : ℝ) • y = (2 : ℝ) • x := by
      have h := congrArg (fun v ↦ v + x) hx
      simpa [two_smul, add_assoc] using h
    exact (smul_right_injective (Fin n → ℝ) (by norm_num : (2 : ℝ) ≠ 0) h2).symm
  · apply hxy
    have h := congrArg (fun v ↦ v + x - y) hy
    simpa [two_smul, add_assoc] using h.symm

/-- For any two distinct points `x ≠ y` in `Fin n → ℝ`, the union `{x} ∪ {y}` of two invariant
singletons is not invariant under `BinaryAction.affineGL n`, demonstrating that unions of invariant
sets need not be invariant. -/
theorem not_isInvariant_union_singleton_affineGL {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y) :
    ¬ (affineGL n).IsInvariant ({x} ∪ {y} : Set (Fin n → ℝ)) := by
  have hpair : ({x} ∪ {y} : Set (Fin n → ℝ)) = {x, y} := by
    ext z
    simp [or_comm]
  rw [hpair]
  exact not_isInvariant_pair_affineGL hxy

end AffineGLInvariant

/-! ### 3. Binary orbits `[x]` and diagonal sets `G(x, x)` -/

section OrbitAndDiagSet
variable {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]

/-- The *binary orbit* `[x]` of an element `x : X` under a binary action `α : BinaryAction G X`,
defined as the intersection of all invariant subsets of `X` containing `x`. -/
def orbit (α : BinaryAction G X) (x : X) : Set X :=
  ⋂₀ {A : Set X | α.IsInvariant A ∧ x ∈ A}

/-- Definitional formula for `BinaryAction.orbit`. -/
theorem orbit_def (α : BinaryAction G X) (x : X) :
    α.orbit x = ⋂₀ {A : Set X | α.IsInvariant A ∧ x ∈ A} := by rfl

/-- The *diagonal set* `G(x, x) = {α g x x | g : G}` of an element `x : X` under a binary action
`α : BinaryAction G X`. -/
def diagSet (α : BinaryAction G X) (x : X) : Set X :=
  {y : X | ∃ g : G, α g x x = y}

/-- Definitional formula for `BinaryAction.diagSet`. -/
theorem diagSet_def (α : BinaryAction G X) (x : X) :
    α.diagSet x = {y : X | ∃ g : G, α g x x = y} := by rfl

@[simp, grind =]
theorem mem_diagSet_iff {α : BinaryAction G X} {x y : X} :
    y ∈ α.diagSet x ↔ ∃ g : G, α g x x = y := Iff.rfl

/-- Every value `α g x x` belongs to the diagonal set `α.diagSet x`. -/
theorem apply_self_mem_diagSet (α : BinaryAction G X) (g : G) (x : X) :
    α g x x ∈ α.diagSet x :=
  ⟨g, rfl⟩

/-- The diagonal set `α.diagSet x` coincides with the full monoid/group image of the singleton
`{x}`. -/
theorem diagSet_eq_groupImageSet_singleton (α : BinaryAction G X) (x : X) :
    α.diagSet x = α.groupImageSet {x} := by
  ext y
  simp

/-- The binary orbit `α.orbit x` is invariant under `α`. -/
theorem isInvariant_orbit (α : BinaryAction G X) (x : X) :
    α.IsInvariant (α.orbit x) := by
  rw [orbit_def]
  exact isInvariant_sInter fun _ hA ↦ hA.1

/-- Every point `x : X` belongs to its own binary orbit `α.orbit x`. -/
theorem mem_orbit_self (α : BinaryAction G X) (x : X) :
    x ∈ α.orbit x := by
  rw [orbit_def]
  exact mem_sInter.mpr fun _ hA ↦ hA.2

/-- Every invariant subset containing `x` contains the binary orbit `α.orbit x`. -/
theorem orbit_subset_of_isInvariant {α : BinaryAction G X} {A : Set X} {x : X}
    (hA : α.IsInvariant A) (hx : x ∈ A) : α.orbit x ⊆ A := by
  rw [orbit_def]
  exact sInter_subset_of_mem ⟨hA, hx⟩

/-- The binary orbit `α.orbit x` is the least (hence unique minimal) invariant subset of `X`
containing `x`. -/
theorem isLeast_orbit (α : BinaryAction G X) (x : X) :
    IsLeast {A : Set X | α.IsInvariant A ∧ x ∈ A} (α.orbit x) :=
  ⟨⟨α.isInvariant_orbit x, α.mem_orbit_self x⟩, fun _ hA ↦ α.orbit_subset_of_isInvariant hA.1 hA.2⟩

/-- Every point `x : X` belongs to its diagonal set `α.diagSet x`. -/
theorem mem_diagSet_self (α : BinaryAction G X) (x : X) :
    x ∈ α.diagSet x :=
  ⟨1, α.one_apply x x⟩

/-- The diagonal set `α.diagSet x` (`G(x, x)`) is always contained in the binary orbit
`α.orbit x` (`[x]`). -/
theorem diagSet_subset_orbit (α : BinaryAction G X) (x : X) :
    α.diagSet x ⊆ α.orbit x := by
  rintro y ⟨g, rfl⟩
  exact (α.isInvariant_orbit x).apply_mem g (α.mem_orbit_self x) (α.mem_orbit_self x)

/-- Whenever the diagonal set `α.diagSet x` is invariant, it coincides with the binary orbit
`α.orbit x`. -/
theorem diagSet_eq_orbit_of_isInvariant {α : BinaryAction G X} {x : X}
    (h : α.IsInvariant (α.diagSet x)) : α.diagSet x = α.orbit x :=
  Subset.antisymm (α.diagSet_subset_orbit x)
    (α.orbit_subset_of_isInvariant h (α.mem_diagSet_self x))

end OrbitAndDiagSet

/-! ### 4. Distributive binary actions, examples, and invariance of `G(x, x)` -/

section DistributivityMonoid
variable {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]

/-- A binary action `α : BinaryAction G X` is *distributive* if
`α g (α h x x') (α h x x'') = α h x (α g x' x'')` for all `g, h : G` and `x, x', x'' : X`. -/
def IsDistributive (α : BinaryAction G X) : Prop :=
  ∀ (g h : G) (x x' x'' : X), α g (α h x x') (α h x x'') = α h x (α g x' x'')

/-- Definitional formula for `BinaryAction.IsDistributive`. -/
theorem isDistributive_def (α : BinaryAction G X) :
    α.IsDistributive =
      (∀ (g h : G) (x x' x'' : X), α g (α h x x') (α h x x'') = α h x (α g x' x'')) := by rfl

/-- Unfolded characterization of `BinaryAction.IsDistributive`. -/
theorem isDistributive_iff {α : BinaryAction G X} :
    α.IsDistributive ↔
      ∀ (g h : G) (x x' x'' : X), α g (α h x x') (α h x x'') = α h x (α g x' x'') := Iff.rfl

end DistributivityMonoid

section DistributivityExamples

/-- Every topological group `G` equipped with its twisted conjugation-multiplication binary action
`BinaryAction.conjMul G` is distributive. -/
theorem isDistributive_conjMul (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (conjMul G).IsDistributive := by
  intro g h k k₁ k₂
  simp only [conjMul_apply]
  group

/-- The one-dimensional affine binary action `BinaryAction.affineGL 1` of `GL(1, ℝ)` on `ℝ¹` is
distributive. -/
theorem isDistributive_affineGL_one : (affineGL 1).IsDistributive := by
  intro A B x x' x''
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [affineGL_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.sub_apply, Matrix.one_apply_eq]
  ring

/-- Swap matrix `[[0, 1], [1, 0]]` as an element of `GL(2, ℝ)`. -/
private def swapGL2 : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Units.mk
    (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Diagonal matrix `[[2, 0], [0, 1]]` as an element of `GL(2, ℝ)`. -/
private noncomputable def diagTwoGL2 : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Units.mk
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (2 : ℝ) else 1) else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (2⁻¹ : ℝ) else 1) else 0)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply])

/-- The two-dimensional affine binary action `BinaryAction.affineGL 2` of `GL(2, ℝ)` on `ℝ²` is not
distributive, witnessed by the non-commuting matrices `[[0, 1], [1, 0]]` and `[[2, 0], [0, 1]]`. -/
theorem not_isDistributive_affineGL_two : ¬ (affineGL 2).IsDistributive := by
  intro hdist
  let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have heq := hdist swapGL2 diagTwoGL2 0 0 e0
  have h1 := congrFun heq 1
  simp only [affineGL_zero_apply, Matrix.mulVec_zero, swapGL2, diagTwoGL2, e0, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply] at h1
  norm_num at h1

end DistributivityExamples

section DistributivityGroup
variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]

/-- If `α : BinaryAction G X` is a distributive binary action of a topological group `G` on `X`,
then the diagonal set `α.diagSet x` (`G(x, x)`) is invariant for every `x : X`. -/
theorem IsDistributive.isInvariant_diagSet {α : BinaryAction G X} (hα : α.IsDistributive) (x : X) :
    α.IsInvariant (α.diagSet x) := by
  rw [isInvariant_iff_forall]
  rintro g _ _ ⟨h, rfl⟩ ⟨k, rfl⟩
  refine ⟨h * g * h⁻¹ * k, ?_⟩
  calc
    α (h * g * h⁻¹ * k) x x
        = α h x (α g x (α (h⁻¹ * k) x x)) := by
          simp only [mul_assoc, mul_apply]
    _ = α g (α h x x) (α h x (α (h⁻¹ * k) x x)) := (hα g h x x (α (h⁻¹ * k) x x)).symm
    _ = α g (α h x x) (α k x x) := by
          rw [← mul_apply, mul_inv_cancel_left]

/-- For a distributive binary action `α : BinaryAction G X` of a topological group `G` on `X`, the
diagonal set `α.diagSet x` (`G(x, x)`) equals the binary orbit `α.orbit x` (`[x]`) for every
`x : X`. -/
theorem IsDistributive.diagSet_eq_orbit {α : BinaryAction G X} (hα : α.IsDistributive) (x : X) :
    α.diagSet x = α.orbit x :=
  α.diagSet_eq_orbit_of_isInvariant (hα.isInvariant_diagSet x)

end DistributivityGroup

/-! ### 5. Concrete non-degenerate intended-domain sanity checks -/

section IntendedDomain

/-- `InvertibleBinaryOp (Fin 2 → ℝ)` is a topological group (since `ℝ²` is locally compact, locally
connected, and Hausdorff). -/
theorem isTopologicalGroup_invertibleBinaryOp_fin_two_real :
    IsTopologicalGroup (InvertibleBinaryOp (Fin 2 → ℝ)) :=
  InvertibleBinaryOp.isTopologicalGroup_of_locallyConnected

/-- `InvertibleBinaryOp (Fin 2 → ℝ)` is nontrivial, witnessed by the identity and coordinate-swap
elements coming from `BinaryAction.affineGL 2`. -/
theorem nontrivial_invertibleBinaryOp_fin_two_real :
    Nontrivial (InvertibleBinaryOp (Fin 2 → ℝ)) := by
  refine ⟨(affineGL 2).toInvertibleBinaryOp 1, (affineGL 2).toInvertibleBinaryOp swapGL2, ?_⟩
  intro heq
  let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hval := congrFun
    (congrArg (fun φ : InvertibleBinaryOp (Fin 2 → ℝ) ↦ φ (0, e0)) heq) 0
  simp only [toInvertibleBinaryOp_apply, one_apply, affineGL_zero_apply, swapGL2, e0, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply] at hval
  norm_num at hval

/-- Joint intended-domain check on `Fin 2 → ℝ`: `InvertibleBinaryOp (Fin 2 → ℝ)` is a nontrivial
topological group, `GL(2, ℝ)` is non-abelian, `affineGL 2` is not distributive, the singletons
`{0}` and `{e₀}` are invariant, and their union `{0} ∪ {e₀}` is not invariant (spanning all of
`ℝ²`). -/
theorem intendedDomain_affineGL_two :
    IsTopologicalGroup (InvertibleBinaryOp (Fin 2 → ℝ)) ∧
      Nontrivial (InvertibleBinaryOp (Fin 2 → ℝ)) ∧
      (∃ A B : Matrix.GeneralLinearGroup (Fin 2) ℝ, A * B ≠ B * A) ∧
      ¬ (affineGL 2).IsDistributive ∧
      (affineGL 2).IsInvariant ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) ∧
      (affineGL 2).IsInvariant ({fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0} :
        Set (Fin 2 → ℝ)) ∧
      ¬ (affineGL 2).IsInvariant
          ({(0 : Fin 2 → ℝ)} ∪ {fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0}) := by
  let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have h0e : (0 : Fin 2 → ℝ) ≠ e0 := by
    intro h
    have h0 := congrFun h 0
    simp only [Pi.zero_apply, e0, ↓reduceIte] at h0
    norm_num at h0
  refine ⟨isTopologicalGroup_invertibleBinaryOp_fin_two_real,
    nontrivial_invertibleBinaryOp_fin_two_real,
    ⟨swapGL2, diagTwoGL2, ?_⟩,
    not_isDistributive_affineGL_two,
    isInvariant_singleton_affineGL 2 0,
    isInvariant_singleton_affineGL 2 e0,
    not_isInvariant_union_singleton_affineGL h0e⟩
  intro hcomm
  have hval : (swapGL2 * diagTwoGL2).val = (diagTwoGL2 * swapGL2).val := congrArg Units.val hcomm
  rw [Units.val_mul, Units.val_mul] at hval
  have h10 := congrFun (congrFun hval 1) 0
  simp only [swapGL2, diagTwoGL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h10
  norm_num at h10

/-- For the twisted conjugation-multiplication action `BinaryAction.conjMul G` of any topological
group `G` on itself, the diagonal set `(conjMul G).diagSet x` equals `Set.univ` for every `x : G`.
-/
theorem diagSet_conjMul (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (x : G) :
    (conjMul G).diagSet x = Set.univ := by
  refine eq_univ_iff_forall.mpr fun y ↦ ⟨x⁻¹ * y, ?_⟩
  simp only [conjMul_apply]
  group

/-- For `BinaryAction.conjMul G` on any topological group `G`, the binary orbit `(conjMul G).orbit
x` equals `Set.univ` for every `x : G`. -/
theorem orbit_conjMul (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (x : G) :
    (conjMul G).orbit x = Set.univ := by
  rw [← (isDistributive_conjMul G).diagSet_eq_orbit x, diagSet_conjMul]

open scoped PermFin3Discrete

/-- On the discrete symmetric group `Equiv.Perm (Fin 3)` (of order `6`), the group
`InvertibleBinaryOp (Equiv.Perm (Fin 3))` has cardinality `(6!)^6`. -/
theorem natCard_invertibleBinaryOp_perm_fin_three :
    Nat.card (InvertibleBinaryOp (Equiv.Perm (Fin 3))) = (Nat.factorial 6) ^ 6 := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Equiv.Perm.natCard_eq_factorial (Nat.card_fin 3)]
    rfl
  exact InvertibleBinaryOp.natCard_eq_factorial_pow hcard

/-- Joint intended-domain check on the compact Hausdorff discrete non-abelian topological group
`Equiv.Perm (Fin 3)`: `conjMul (Equiv.Perm (Fin 3))` is distributive, its diagonal set and binary
orbit at `1` equal `Set.univ`, `Equiv.Perm (Fin 3)` is non-abelian, and
`Nat.card (InvertibleBinaryOp (Equiv.Perm (Fin 3))) = (6!)^6`. -/
theorem intendedDomain_conjMul_perm_fin_three :
    (conjMul (Equiv.Perm (Fin 3))).IsDistributive ∧
      (conjMul (Equiv.Perm (Fin 3))).diagSet 1 = Set.univ ∧
      (conjMul (Equiv.Perm (Fin 3))).orbit 1 = Set.univ ∧
      (∃ g h : Equiv.Perm (Fin 3), g * h ≠ h * g) ∧
      Nat.card (InvertibleBinaryOp (Equiv.Perm (Fin 3))) = (Nat.factorial 6) ^ 6 := by
  refine ⟨isDistributive_conjMul (Equiv.Perm (Fin 3)),
    diagSet_conjMul (Equiv.Perm (Fin 3)) 1,
    orbit_conjMul (Equiv.Perm (Fin 3)) 1,
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩,
    natCard_invertibleBinaryOp_perm_fin_three⟩
  intro hcomm
  have h0 := Equiv.congr_fun hcomm 0
  revert h0
  decide

end IntendedDomain

end BinaryAction

end Papers.arxiv_2307_06256
