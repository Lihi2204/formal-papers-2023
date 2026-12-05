module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjeza Krakulli, Elton Pasku, "Fuzzy
   semigroups via semigroups", arXiv:2310.06728 (v1), https://arxiv.org/abs/2310.06728v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_06728/README.md.
-/

public import Papers.arxiv_2310_06728.Defs
public import PaperLib.GroupTheory.Semigroup.SemilatticeDecomposition
public import Mathlib.Data.List.TFAE

/-!
# Fuzzy Semilattice Decompositions of Semigroups

Formalization of Section 5 (*Semilattice decompositions*) of Anjeza Krakulli and Elton Pasku,
*Fuzzy semigroups via semigroups* (`main.tex`,
`arXiv:2310.06728v1`), proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2310_06728`:

- `IsFuzzySemilatticeFamily`, `IsFuzzySemilatticeOfSubsemigroups`, `HasFullSemilatticeDecomp`:
  fuzzy and crisp full semilattice decompositions of a semigroup $S$.
- `isFuzzySemilatticeFamily_fuzzyChar_of_semilatticePartition`,
  `isFuzzySemilatticeOfSubsemigroups_of_hasFullSemilatticeDecomp`: every full semilattice
  decomposition induces a fuzzy semilattice decomposition via characteristic functions.
- `posHypograph`, `levelSlice`, `levelSlice_mulEquiv`, `posHypograph_eq_iUnion_levelSlice`,
  `disjoint_posHypograph_of_isFuzzySemilatticeFamily`, `isSemilatticePartition_levelSlice`,
  `hasFullSemilatticeDecomp_prodPosUnit_of_fuzzy`: positive-level hypographs
  $\mathfrak{S}^*(f, S)$, slice subsemigroups $f_{(\alpha, t)} = (f_\alpha)_t \times \{t\}$, and
  the induced full semilattice decomposition of $S \times I^*$.
- `IsLeftSimpleFuzzySubsemigroup`, `isLeftSimpleFuzzySubsemigroup_fuzzyChar_iff`,
  `IsFuzzySemilatticeOfLeftSimple`,
  `isFuzzySemilatticeOfLeftSimple_iff_isSemilatticeOfLeftSimple`, `saito_fuzzy_tfae`: fuzzy Saito
  theorem equating fuzzy semilattices of left simple fuzzy subsemigroups with semilattices of left
  simple semigroups.
- `IsCompletelySimpleFuzzySubsemigroup`, `isCompletelySimpleFuzzySubsemigroup_fuzzyChar_iff`,
  `IsFuzzySemilatticeOfCompletelySimple`,
  `isUnionOfGroups_iff_isFuzzySemilatticeOfCompletelySimple`,
  `isFuzzySemilatticeOfCompletelySimple_of_isUnionOfGroups`,
  `isFuzzySemilatticeOfCompletelySimple_iff_isSemilatticeOfCompletelySimple`: fuzzy
  Clifford–Howie theorem for completely regular semigroups.
- `leftZero_prod_inf_fuzzy_witness`, `not_isFuzzySemilattice_multiplicative_nat`: intended-domain
  positive and negative non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2310.06728v1`), Section 5:
  - Definition 5.1 (`\label{fsl}`, lines 407–413): `IsFuzzySemilatticeFamily`,
    `IsFuzzySemilatticeOfSubsemigroups`, `HasFullSemilatticeDecomp`.
  - Proposition 5.1 (`\label{sd-fsd}`, lines 414–424):
    `isFuzzySemilatticeFamily_fuzzyChar_of_semilatticePartition`,
    `isFuzzySemilatticeOfSubsemigroups_of_hasFullSemilatticeDecomp`.
  - Proposition 5.2 (`\label{f2s}`, lines 426–452) and equation `\label{prelu}` (line 438):
    `posHypograph`, `levelSlice`, `levelSlice_mulEquiv`, `posHypograph_eq_iUnion_levelSlice`,
    `isSemilatticePartition_levelSlice`, `hasFullSemilatticeDecomp_prodPosUnit_of_fuzzy`.
  - Definition 5.2 (`\label{flsimp}`, lines 453–456): `IsLeftSimpleFuzzySubsemigroup`,
    `isLeftSimpleFuzzySubsemigroup_fuzzyChar_iff`.
  - Theorem 5.1 (`\label{tsaito+fuzzy}`, lines 457–473): `IsFuzzySemilatticeOfLeftSimple`,
    `isFuzzySemilatticeOfLeftSimple_iff_isSemilatticeOfLeftSimple`, `saito_fuzzy_tfae`.
  - Definition 5.3 (`\label{fcs}`, lines 477–480): `IsCompletelySimpleFuzzySubsemigroup`,
    `isCompletelySimpleFuzzySubsemigroup_fuzzyChar_iff`.
  - Theorem 5.2 (lines 482–488): `IsFuzzySemilatticeOfCompletelySimple`,
    `isUnionOfGroups_iff_isFuzzySemilatticeOfCompletelySimple`,
    `isFuzzySemilatticeOfCompletelySimple_of_isUnionOfGroups`,
    `isFuzzySemilatticeOfCompletelySimple_iff_isSemilatticeOfCompletelySimple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06728

open scoped Pointwise

universe u

/-! ### 1. Fuzzy Semilattice Families and Crisp-to-Fuzzy Bridge -/

section FuzzySemilatticeDefs

/-- A family `f : Y → FuzzySubsemigroup S` indexed by a meet-semilattice `Y` forms a *fuzzy
semilattice of fuzzy subsemigroups* of `S` if distinct members have pointwise meet `0`, fuzzy
composition respects the semilattice meet (`f α ∘ f β ≤ f (α ⊓ β)`), every positive level cut
`(f α)_t` is nonempty, and every `(a, t) ∈ S × I*` lies in `(f α)_t` for some `α ∈ Y`. -/
def IsFuzzySemilatticeFamily {S Y : Type*} [Semigroup S] [SemilatticeInf Y]
    (f : Y → FuzzySubsemigroup S) : Prop :=
  (∀ (a : S) (α β : Y), α ≠ β → f α a ⊓ f β a = 0) ∧
    (∀ α β : Y, fuzzyComp (f α) (f β) ≤ f (α ⊓ β)) ∧
    (∀ (α : Y) (t : PosUnitInterval), (levelCut (f α) t.val).Nonempty) ∧
    (∀ (a : S) (t : PosUnitInterval), ∃ α : Y, a ∈ levelCut (f α) t.val)

/-- Definitional unfolding of `IsFuzzySemilatticeFamily`. -/
lemma isFuzzySemilatticeFamily_def {S Y : Type*} [Semigroup S] [SemilatticeInf Y]
    (f : Y → FuzzySubsemigroup S) :
    IsFuzzySemilatticeFamily f =
      ((∀ (a : S) (α β : Y), α ≠ β → f α a ⊓ f β a = 0) ∧
        (∀ α β : Y, fuzzyComp (f α) (f β) ≤ f (α ⊓ β)) ∧
        (∀ (α : Y) (t : PosUnitInterval), (levelCut (f α) t.val).Nonempty) ∧
        (∀ (a : S) (t : PosUnitInterval), ∃ α : Y, a ∈ levelCut (f α) t.val)) := (rfl)

/-- Simp characterization of `IsFuzzySemilatticeFamily`. -/
@[simp] theorem isFuzzySemilatticeFamily_iff {S Y : Type*} [Semigroup S] [SemilatticeInf Y]
    {f : Y → FuzzySubsemigroup S} :
    IsFuzzySemilatticeFamily f ↔
      (∀ (a : S) (α β : Y), α ≠ β → f α a ⊓ f β a = 0) ∧
        (∀ α β : Y, fuzzyComp (f α) (f β) ≤ f (α ⊓ β)) ∧
        (∀ (α : Y) (t : PosUnitInterval), (levelCut (f α) t.val).Nonempty) ∧
        (∀ (a : S) (t : PosUnitInterval), ∃ α : Y, a ∈ levelCut (f α) t.val) := Iff.rfl

/-- A semigroup `S` is a *fuzzy semilattice of fuzzy subsemigroups* if there exists a
meet-semilattice `Y` in the same universe and a fuzzy semilattice family `Y → FuzzySubsemigroup S`.
-/
def IsFuzzySemilatticeOfSubsemigroups (S : Type u) [Semigroup S] : Prop :=
  ∃ (Y : Type u) (_ : SemilatticeInf Y) (f : Y → FuzzySubsemigroup S), IsFuzzySemilatticeFamily f

/-- Definitional unfolding of `IsFuzzySemilatticeOfSubsemigroups`. -/
lemma isFuzzySemilatticeOfSubsemigroups_def (S : Type u) [Semigroup S] :
    IsFuzzySemilatticeOfSubsemigroups S =
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (f : Y → FuzzySubsemigroup S),
        IsFuzzySemilatticeFamily f := (rfl)

/-- Simp characterization of `IsFuzzySemilatticeOfSubsemigroups`. -/
@[simp] theorem isFuzzySemilatticeOfSubsemigroups_iff {S : Type u} [Semigroup S] :
    IsFuzzySemilatticeOfSubsemigroups S ↔
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (f : Y → FuzzySubsemigroup S),
        IsFuzzySemilatticeFamily f := Iff.rfl

/-- A semigroup `S` admits a *full semilattice decomposition* if it has a semilattice partition into
nonempty subsemigroups indexed by a meet-semilattice in the same universe. -/
def HasFullSemilatticeDecomp (S : Type u) [Semigroup S] : Prop :=
  ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Subsemigroup S),
    Semigroup.IsSemilatticePartition F ∧ ∀ α : Y, (F α : Set S).Nonempty

/-- Definitional unfolding of `HasFullSemilatticeDecomp`. -/
lemma hasFullSemilatticeDecomp_def (S : Type u) [Semigroup S] :
    HasFullSemilatticeDecomp S =
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Subsemigroup S),
        Semigroup.IsSemilatticePartition F ∧ ∀ α : Y, (F α : Set S).Nonempty := (rfl)

/-- Simp characterization of `HasFullSemilatticeDecomp`. -/
@[simp] theorem hasFullSemilatticeDecomp_iff {S : Type u} [Semigroup S] :
    HasFullSemilatticeDecomp S ↔
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Subsemigroup S),
        Semigroup.IsSemilatticePartition F ∧ ∀ α : Y, (F α : Set S).Nonempty := Iff.rfl

private lemma fuzzyComp_fuzzyChar_eq {S : Type*} [Semigroup S] (A B : Set S) :
    fuzzyComp (fuzzyChar A) (fuzzyChar B) = fuzzyChar (A * B) := by
  funext a
  by_cases ha : a ∈ A * B
  · rcases Set.mem_mul.mp ha with ⟨b, hb, c, hc, hbc⟩
    rw [fuzzyChar_apply_of_mem ha]
    refine le_antisymm unitInterval.le_one' ?_
    have hle := le_fuzzyComp_of_mul_eq (fuzzyChar A) (fuzzyChar B) hbc
    simpa [fuzzyChar_apply_of_mem hb, fuzzyChar_apply_of_mem hc] using hle
  · rw [fuzzyChar_apply_of_notMem ha]
    refine le_antisymm ?_ unitInterval.nonneg'
    refine fuzzyComp_le_iff.mpr fun b c hbc ↦ ?_
    by_cases hb : b ∈ A
    · have hc : c ∉ B := fun hcB ↦ ha (Set.mem_mul.mpr ⟨b, hb, c, hcB, hbc⟩)
      simp [fuzzyChar_apply_of_mem hb, fuzzyChar_apply_of_notMem hc]
    · simp [fuzzyChar_apply_of_notMem hb]

/-- The characteristic fuzzy subsemigroups of a full semilattice partition form a fuzzy semilattice
family of fuzzy subsemigroups. -/
theorem isFuzzySemilatticeFamily_fuzzyChar_of_semilatticePartition
    {S Y : Type*} [Semigroup S] [SemilatticeInf Y] {F : Y → Subsemigroup S}
    (hF : Semigroup.IsSemilatticePartition F) (hne : ∀ α : Y, (F α : Set S).Nonempty) :
    IsFuzzySemilatticeFamily (fun α ↦ fuzzySubsemigroupChar (F α)) := by
  refine isFuzzySemilatticeFamily_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro a α β hαβ
    rw [fuzzySubsemigroupChar_apply, fuzzySubsemigroupChar_apply]
    by_cases ha : a ∈ (F α : Set S)
    · have hnb : a ∉ (F β : Set S) := Set.disjoint_left.mp (hF.disjoint hαβ) ha
      simp [fuzzyChar_apply_of_mem ha, fuzzyChar_apply_of_notMem hnb]
    · simp [fuzzyChar_apply_of_notMem ha]
  · intro α β
    rw [coe_fuzzySubsemigroupChar, coe_fuzzySubsemigroupChar, coe_fuzzySubsemigroupChar,
      fuzzyComp_fuzzyChar_eq, fuzzyChar_le_iff]
    rintro _ hx
    rcases Set.mem_mul.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact hF.mul_mem ha hb
  · intro α t
    rw [coe_fuzzySubsemigroupChar, levelCut_fuzzyChar_of_pos (F α : Set S) t.val_pos]
    exact hne α
  · intro a t
    obtain ⟨α, ha⟩ := hF.exists_mem a
    refine ⟨α, ?_⟩
    rw [coe_fuzzySubsemigroupChar, levelCut_fuzzyChar_of_pos (F α : Set S) t.val_pos]
    exact ha

/-- Every semigroup admitting a full semilattice decomposition is a fuzzy semilattice of fuzzy
subsemigroups. -/
theorem isFuzzySemilatticeOfSubsemigroups_of_hasFullSemilatticeDecomp
    {S : Type u} [Semigroup S] (h : HasFullSemilatticeDecomp S) :
    IsFuzzySemilatticeOfSubsemigroups S := by
  rcases hasFullSemilatticeDecomp_iff.mp h with ⟨Y, instY, F, hF, hne⟩
  exact isFuzzySemilatticeOfSubsemigroups_iff.mpr
    ⟨Y, instY, fun α ↦ fuzzySubsemigroupChar (F α),
      isFuzzySemilatticeFamily_fuzzyChar_of_semilatticePartition hF hne⟩

end FuzzySemilatticeDefs

/-! ### 2. Positive Hypographs, Level Slices, and Fuzzy-to-Crisp Decomposition -/

section PositiveHypographAndSlices

/-- The positive-level hypograph $\mathfrak{S}^*(f, S) = \{(a, t) \in S \times I^* : t \le f(a)\}$
as a subsemigroup of $S \times \mathrm{InfSemigroup}(I^*)$. -/
def posHypograph {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S) :
    Subsemigroup (S × Semigroup.InfSemigroup PosUnitInterval) where
  carrier := {p | p.2.val.val ≤ f p.1}
  mul_mem' {a b} ha hb := by
    change (a.2 * b.2).val.val ≤ f (a.1 * b.1)
    rw [Semigroup.InfSemigroup.mul_val, PosUnitInterval.val_inf]
    exact (inf_le_inf ha hb).trans (f.min_le_mul a.1 b.1)

/-- Definitional carrier equality for `posHypograph`. -/
lemma coe_posHypograph {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S) :
    (posHypograph f : Set (S × Semigroup.InfSemigroup PosUnitInterval)) =
      {p | p.2.val.val ≤ f p.1} := (rfl)

/-- Simp membership characterization for `posHypograph`. -/
@[simp] theorem mem_posHypograph_iff {S : Type*} [Semigroup S] {f : FuzzySubsemigroup S}
    {p : S × Semigroup.InfSemigroup PosUnitInterval} :
    p ∈ posHypograph f ↔ p.2.val.val ≤ f p.1 := Iff.rfl

/-- The level slice $f_{(\alpha, t)} = f_t \times \{t\}$ as a subsemigroup of
$S \times \mathrm{InfSemigroup}(I^*)$. -/
def levelSlice {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S) (t : PosUnitInterval) :
    Subsemigroup (S × Semigroup.InfSemigroup PosUnitInterval) where
  carrier := {p | t.val ≤ f p.1 ∧ p.2 = ⟨t⟩}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · exact (le_inf ha.1 hb.1).trans (f.min_le_mul a.1 b.1)
    · change a.2 * b.2 = ⟨t⟩
      rw [ha.2, hb.2]
      exact Semigroup.InfSemigroup.ext (inf_idem t)

/-- Simp membership characterization for `levelSlice`. -/
@[simp] theorem mem_levelSlice_iff {S : Type*} [Semigroup S] {f : FuzzySubsemigroup S}
    {t : PosUnitInterval} {p : S × Semigroup.InfSemigroup PosUnitInterval} :
    p ∈ levelSlice f t ↔ t.val ≤ f p.1 ∧ p.2 = ⟨t⟩ := Iff.rfl

/-- Definitional carrier equality expressing `levelSlice f t` as $f_t \times \{\langle t \rangle\}$.
-/
lemma coe_levelSlice {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S) (t : PosUnitInterval) :
    (levelSlice f t : Set (S × Semigroup.InfSemigroup PosUnitInterval)) =
      levelCut f t.val ×ˢ ({⟨t⟩} : Set (Semigroup.InfSemigroup PosUnitInterval)) := by
  ext ⟨a, u⟩
  simp only [SetLike.mem_coe, mem_levelSlice_iff, Set.mem_prod, mem_levelCut_iff,
    Set.mem_singleton_iff]

/-- Multiplicative isomorphism between the slice $f_t \times \{t\}$ and the level subsemigroup
$f_t$. -/
def levelSlice_mulEquiv {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S)
    (t : PosUnitInterval) : levelSlice f t ≃* levelSubsemigroup f t.val where
  toFun p := ⟨p.1.1, (mem_levelSubsemigroup_iff f t.val p.1.1).mpr (mem_levelSlice_iff.mp p.2).1⟩
  invFun a := ⟨(a.1, ⟨t⟩),
    mem_levelSlice_iff.mpr ⟨(mem_levelSubsemigroup_iff f t.val a.1).mp a.2, rfl⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (mem_levelSlice_iff.mp p.2).2.symm)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl

/-- Evaluation of `levelSlice_mulEquiv`. -/
@[simp] theorem levelSlice_mulEquiv_apply {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S)
    (t : PosUnitInterval) (p : levelSlice f t) :
    (levelSlice_mulEquiv f t p : S) = p.1.1 := (rfl)

/-- Evaluation of `(levelSlice_mulEquiv f t).symm`. -/
@[simp] theorem levelSlice_mulEquiv_symm_apply {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S)
    (t : PosUnitInterval) (a : levelSubsemigroup f t.val) :
    ((levelSlice_mulEquiv f t).symm a : S × Semigroup.InfSemigroup PosUnitInterval) = (a.1, ⟨t⟩) :=
  (rfl)

/-- Decomposition of the positive hypograph $\mathfrak{S}^*(f, S)$ as the union of its level slices
$f_t \times \{t\}$ over $t \in I^*$. -/
theorem posHypograph_eq_iUnion_levelSlice {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S) :
    (posHypograph f : Set (S × Semigroup.InfSemigroup PosUnitInterval)) =
      ⋃ t : PosUnitInterval,
        (levelSlice f t : Set (S × Semigroup.InfSemigroup PosUnitInterval)) := by
  ext ⟨a, ⟨u⟩⟩
  simp only [SetLike.mem_coe, mem_posHypograph_iff, Set.mem_iUnion, mem_levelSlice_iff]
  refine ⟨fun h ↦ ⟨u, h, rfl⟩, ?_⟩
  rintro ⟨t, ht, hut⟩
  have hEq : u = t := congrArg Semigroup.InfSemigroup.val hut
  rwa [hEq]

/-- Distinct members of a fuzzy semilattice family have disjoint positive hypographs. -/
theorem disjoint_posHypograph_of_isFuzzySemilatticeFamily {S Y : Type*} [Semigroup S]
    [SemilatticeInf Y] {f : Y → FuzzySubsemigroup S} (hf : IsFuzzySemilatticeFamily f)
    {α β : Y} (hαβ : α ≠ β) :
    Disjoint (posHypograph (f α) : Set (S × Semigroup.InfSemigroup PosUnitInterval))
      (posHypograph (f β) : Set (S × Semigroup.InfSemigroup PosUnitInterval)) := by
  refine Set.disjoint_left.mpr fun ⟨a, ⟨t⟩⟩ hα hβ ↦ ?_
  rw [SetLike.mem_coe, mem_posHypograph_iff] at hα hβ
  have hle : t.val ≤ f α a ⊓ f β a := le_inf hα hβ
  rw [(isFuzzySemilatticeFamily_iff.mp hf).1 a α β hαβ] at hle
  exact (not_le.mpr t.val_pos) hle

/-- The level slices $f_{(\alpha, t)} = (f_\alpha)_t \times \{t\}$ of a fuzzy semilattice family
form a full semilattice partition of $S \times \mathrm{InfSemigroup}(I^*)$ over $Y \times I^*$. -/
theorem isSemilatticePartition_levelSlice {S Y : Type*} [Semigroup S] [SemilatticeInf Y]
    {f : Y → FuzzySubsemigroup S} (hf : IsFuzzySemilatticeFamily f) :
    Semigroup.IsSemilatticePartition (fun p : Y × PosUnitInterval ↦ levelSlice (f p.1) p.2) ∧
      ∀ p : Y × PosUnitInterval,
        (levelSlice (f p.1) p.2 : Set (S × Semigroup.InfSemigroup PosUnitInterval)).Nonempty := by
  rcases isFuzzySemilatticeFamily_iff.mp hf with ⟨hdisj, hcomp, hne, hcov⟩
  refine ⟨Semigroup.isSemilatticePartition_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro ⟨α, t⟩ ⟨β, t'⟩ hne_pair
    by_cases hαβ : α = β
    · subst hαβ
      have htt' : t ≠ t' := fun ht ↦ hne_pair (Prod.ext rfl ht)
      refine Set.disjoint_left.mpr fun x h₁ h₂ ↦ htt' ?_
      rw [SetLike.mem_coe, mem_levelSlice_iff] at h₁ h₂
      exact congrArg Semigroup.InfSemigroup.val (h₁.2.symm.trans h₂.2)
    · have hsub₁ :
          (levelSlice (f α) t : Set (S × Semigroup.InfSemigroup PosUnitInterval)) ⊆
            (posHypograph (f α) : Set (S × Semigroup.InfSemigroup PosUnitInterval)) := by
        rw [posHypograph_eq_iUnion_levelSlice]
        exact Set.subset_iUnion
          (fun u : PosUnitInterval ↦
            (levelSlice (f α) u : Set (S × Semigroup.InfSemigroup PosUnitInterval))) t
      have hsub₂ :
          (levelSlice (f β) t' : Set (S × Semigroup.InfSemigroup PosUnitInterval)) ⊆
            (posHypograph (f β) : Set (S × Semigroup.InfSemigroup PosUnitInterval)) := by
        rw [posHypograph_eq_iUnion_levelSlice]
        exact Set.subset_iUnion
          (fun u : PosUnitInterval ↦
            (levelSlice (f β) u : Set (S × Semigroup.InfSemigroup PosUnitInterval))) t'
      exact (disjoint_posHypograph_of_isFuzzySemilatticeFamily hf hαβ).mono hsub₁ hsub₂
  · rintro ⟨a, ⟨t⟩⟩
    obtain ⟨α, ha⟩ := hcov a t
    exact ⟨(α, t), mem_levelSlice_iff.mpr ⟨(mem_levelCut_iff).mp ha, rfl⟩⟩
  · rintro ⟨α, t⟩ ⟨β, t'⟩ ⟨a, u⟩ ⟨b, v⟩ ha hb
    rw [mem_levelSlice_iff] at ha hb ⊢
    dsimp only at ha hb
    refine ⟨?_, ?_⟩
    · change (t ⊓ t').val ≤ f (α ⊓ β) (a * b)
      rw [PosUnitInterval.val_inf]
      exact ((inf_le_inf ha.1 hb.1).trans (le_fuzzyComp_of_mul_eq (f α) (f β) rfl)).trans
        (hcomp α β (a * b))
    · change u * v = ⟨t ⊓ t'⟩
      rw [ha.2, hb.2]
      exact Semigroup.InfSemigroup.ext rfl
  · rintro ⟨α, t⟩
    obtain ⟨a, ha⟩ := hne α t
    exact ⟨(a, ⟨t⟩), mem_levelSlice_iff.mpr ⟨(mem_levelCut_iff).mp ha, rfl⟩⟩

/-- If `S` is a fuzzy semilattice of fuzzy subsemigroups, then
$S \times \mathrm{InfSemigroup}(I^*)$ admits a full semilattice decomposition. -/
theorem hasFullSemilatticeDecomp_prodPosUnit_of_fuzzy {S : Type u} [Semigroup S]
    (h : IsFuzzySemilatticeOfSubsemigroups S) :
    HasFullSemilatticeDecomp (S × Semigroup.InfSemigroup PosUnitInterval) := by
  rcases isFuzzySemilatticeOfSubsemigroups_iff.mp h with ⟨Y, instY, f, hf⟩
  have ⟨hpart, hne⟩ := isSemilatticePartition_levelSlice hf
  exact hasFullSemilatticeDecomp_iff.mpr
    ⟨Y × PosUnitInterval, inferInstance, fun p ↦ levelSlice (f p.1) p.2, hpart, hne⟩

end PositiveHypographAndSlices

/-! ### 3. Left Simple Fuzzy Subsemigroups and the Fuzzy Saito Theorem -/

section LeftSimpleFuzzyAndSaito

/-- A fuzzy subsemigroup `f` of `S` is *left simple* if for every positive threshold `t ∈ I*`, the
level subsemigroup `f_t` is nonempty and left simple. -/
def IsLeftSimpleFuzzySubsemigroup {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S) : Prop :=
  ∀ t : PosUnitInterval,
    (levelSubsemigroup f t.val : Set S).Nonempty ∧
      Semigroup.IsLeftSimple (levelSubsemigroup f t.val)

/-- Definitional unfolding of `IsLeftSimpleFuzzySubsemigroup`. -/
lemma isLeftSimpleFuzzySubsemigroup_def {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S) :
    IsLeftSimpleFuzzySubsemigroup f =
      ∀ t : PosUnitInterval,
        (levelSubsemigroup f t.val : Set S).Nonempty ∧
          Semigroup.IsLeftSimple (levelSubsemigroup f t.val) := (rfl)

/-- Simp characterization of `IsLeftSimpleFuzzySubsemigroup`. -/
@[simp] theorem isLeftSimpleFuzzySubsemigroup_iff {S : Type*} [Semigroup S]
    {f : FuzzySubsemigroup S} :
    IsLeftSimpleFuzzySubsemigroup f ↔
      ∀ t : PosUnitInterval,
        (levelSubsemigroup f t.val : Set S).Nonempty ∧
          Semigroup.IsLeftSimple (levelSubsemigroup f t.val) := Iff.rfl

/-- Consistency with crisp left simple subsemigroups: the characteristic fuzzy subsemigroup
$\chi_A$ is left simple if and only if $A$ is nonempty and left simple. -/
theorem isLeftSimpleFuzzySubsemigroup_fuzzyChar_iff {S : Type*} [Semigroup S]
    (A : Subsemigroup S) :
    IsLeftSimpleFuzzySubsemigroup (fuzzySubsemigroupChar A) ↔
      (A : Set S).Nonempty ∧ Semigroup.IsLeftSimple A := by
  rw [isLeftSimpleFuzzySubsemigroup_iff]
  refine ⟨fun h ↦ ?_, fun h t ↦ ?_⟩
  · have h1 := h PosUnitInterval.one
    rwa [levelSubsemigroup_fuzzySubsemigroupChar_of_pos A PosUnitInterval.one.val_pos] at h1
  · rwa [levelSubsemigroup_fuzzySubsemigroupChar_of_pos A t.val_pos]

/-- A semigroup `S` is a *fuzzy semilattice of left simple fuzzy subsemigroups* if it admits a
fuzzy semilattice family whose members are all left simple fuzzy subsemigroups. -/
def IsFuzzySemilatticeOfLeftSimple (S : Type u) [Semigroup S] : Prop :=
  ∃ (Y : Type u) (_ : SemilatticeInf Y) (f : Y → FuzzySubsemigroup S),
    IsFuzzySemilatticeFamily f ∧ ∀ α : Y, IsLeftSimpleFuzzySubsemigroup (f α)

/-- Definitional unfolding of `IsFuzzySemilatticeOfLeftSimple`. -/
lemma isFuzzySemilatticeOfLeftSimple_def (S : Type u) [Semigroup S] :
    IsFuzzySemilatticeOfLeftSimple S =
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (f : Y → FuzzySubsemigroup S),
        IsFuzzySemilatticeFamily f ∧ ∀ α : Y, IsLeftSimpleFuzzySubsemigroup (f α) := (rfl)

/-- Simp characterization of `IsFuzzySemilatticeOfLeftSimple`. -/
@[simp] theorem isFuzzySemilatticeOfLeftSimple_iff {S : Type u} [Semigroup S] :
    IsFuzzySemilatticeOfLeftSimple S ↔
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (f : Y → FuzzySubsemigroup S),
        IsFuzzySemilatticeFamily f ∧ ∀ α : Y, IsLeftSimpleFuzzySubsemigroup (f α) := Iff.rfl

/-- A semigroup `S` is a fuzzy semilattice of left simple fuzzy subsemigroups if and only if
`S` is a semilattice of left simple semigroups. -/
theorem isFuzzySemilatticeOfLeftSimple_iff_isSemilatticeOfLeftSimple (S : Type u) [Semigroup S] :
    IsFuzzySemilatticeOfLeftSimple S ↔ Semigroup.IsSemilatticeOfLeftSimple S := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases isFuzzySemilatticeOfLeftSimple_iff.mp h with ⟨Y, instY, f, hf, hLS⟩
    have ⟨hpart, hne⟩ := isSemilatticePartition_levelSlice hf
    have hL_slice :
        ∀ p : Y × PosUnitInterval, Semigroup.IsLeftSimple (levelSlice (f p.1) p.2) := fun p ↦
      (levelSlice_mulEquiv (f p.1) p.2).isLeftSimple_iff.mpr
        ((isLeftSimpleFuzzySubsemigroup_iff.mp (hLS p.1)) p.2).2
    have hSL_prod :
        Semigroup.IsSemilatticeOfLeftSimple (S × Semigroup.InfSemigroup PosUnitInterval) :=
      Semigroup.isSemilatticeOfLeftSimple_of_partition hpart hne hL_slice
    have hprod :=
      ((Semigroup.saito_tfae (S × Semigroup.InfSemigroup PosUnitInterval)).out 1 4).mp hSL_prod
    have hLR : Semigroup.IsLeftRegularSemigroup S :=
      Semigroup.isLeftRegularSemigroup_iff.mpr fun a ↦ by
        obtain ⟨x, hx⟩ :=
          Semigroup.isLeftRegularSemigroup_iff.mp hprod.1 (a, ⟨PosUnitInterval.one⟩)
        exact ⟨x.1, congrArg Prod.fst hx⟩
    have hTS : ∀ L : Set S, Semigroup.IsLeftIdealSet L → Semigroup.IsTwoSidedIdeal L := by
      intro L hL
      let t : PosUnitInterval := PosUnitInterval.one
      let L' : Set (S × Semigroup.InfSemigroup PosUnitInterval) :=
        L ×ˢ {u : Semigroup.InfSemigroup PosUnitInterval | u.val ≤ t}
      have hL' : Semigroup.IsLeftIdealSet L' := by
        refine Semigroup.isLeftIdealSet_iff.mpr fun s x hx ↦ ⟨?_, ?_⟩
        · exact (Semigroup.isLeftIdealSet_iff.mp hL) s.1 x.1 hx.1
        · change (s.2 * x.2).val ≤ t
          rw [Semigroup.InfSemigroup.mul_val]
          exact inf_le_right.trans hx.2
      have hL'_two := hprod.2 L' hL'
      have hL'_right :=
        (Semigroup.isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet.mp hL'_two).2
      refine Semigroup.isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet.mpr ⟨hL, ?_⟩
      refine Semigroup.isRightIdealSet_iff.mpr fun a s ha ↦ ?_
      have hmem : (a, (⟨t⟩ : Semigroup.InfSemigroup PosUnitInterval)) * (s, ⟨t⟩) ∈ L' :=
        (Semigroup.isRightIdealSet_iff.mp hL'_right) (a, ⟨t⟩) (s, ⟨t⟩)
          ⟨ha, show t ≤ t from le_rfl⟩
      exact hmem.1
    exact ((Semigroup.saito_tfae S).out 1 4).mpr (And.intro hLR hTS)
  · rcases Semigroup.isSemilatticeOfLeftSimple_iff.mp h with ⟨Y, instY, F, hF, hne, hLS⟩
    refine isFuzzySemilatticeOfLeftSimple_iff.mpr
      ⟨Y, instY, fun α ↦ fuzzySubsemigroupChar (F α),
        isFuzzySemilatticeFamily_fuzzyChar_of_semilatticePartition hF hne, fun α ↦ ?_⟩
    exact (isLeftSimpleFuzzySubsemigroup_fuzzyChar_iff (F α)).mpr ⟨hne α, hLS α⟩

/-- Five-way fuzzy Saito characterization extending `Semigroup.saito_tfae` with fuzzy
semilattices of left simple fuzzy subsemigroups. -/
theorem saito_fuzzy_tfae (S : Type u) [Semigroup S] :
    List.TFAE
      [IsFuzzySemilatticeOfLeftSimple S,
       Semigroup.IsSemilatticeOfLeftSimple S,
       ∀ L₁ L₂ : Set S,
         Semigroup.IsLeftIdealSet L₁ → Semigroup.IsLeftIdealSet L₂ → L₁ ∩ L₂ = L₁ * L₂,
       (∀ L₁ L₂ : Set S,
         Semigroup.IsLeftIdealSet L₁ → Semigroup.IsLeftIdealSet L₂ →
           Semigroup.IsLeftIdealSet (L₁ * L₂)) ∧
         (∀ L : Set S, Semigroup.IsLeftIdealSet L → L * L = L) ∧
         (∀ L₁ L₂ : Set S,
           Semigroup.IsLeftIdealSet L₁ → Semigroup.IsLeftIdealSet L₂ → L₁ * L₂ = L₂ * L₁),
       Semigroup.IsLeftRegularSemigroup S ∧
         ∀ L : Set S, Semigroup.IsLeftIdealSet L → Semigroup.IsTwoSidedIdeal L] := by
  have hs := Semigroup.saito_tfae S
  tfae_have 1 ↔ 2 := isFuzzySemilatticeOfLeftSimple_iff_isSemilatticeOfLeftSimple S
  tfae_have 2 ↔ 3 := hs.out 1 2
  tfae_have 2 ↔ 4 := hs.out 1 3
  tfae_have 2 ↔ 5 := hs.out 1 4
  tfae_finish

end LeftSimpleFuzzyAndSaito

/-! ### 4. Completely Simple Fuzzy Subsemigroups and Completely Regular Semigroups -/

section CompletelySimpleFuzzy

/-- A fuzzy subsemigroup `f` of `S` is *completely simple* if for every positive threshold
`t ∈ I*`, the level subsemigroup `f_t` is nonempty and completely simple. -/
def IsCompletelySimpleFuzzySubsemigroup {S : Type*} [Semigroup S]
    (f : FuzzySubsemigroup S) : Prop :=
  ∀ t : PosUnitInterval,
    (levelSubsemigroup f t.val : Set S).Nonempty ∧
      Semigroup.IsCompletelySimple (levelSubsemigroup f t.val)

/-- Definitional unfolding of `IsCompletelySimpleFuzzySubsemigroup`. -/
lemma isCompletelySimpleFuzzySubsemigroup_def {S : Type*} [Semigroup S]
    (f : FuzzySubsemigroup S) :
    IsCompletelySimpleFuzzySubsemigroup f =
      ∀ t : PosUnitInterval,
        (levelSubsemigroup f t.val : Set S).Nonempty ∧
          Semigroup.IsCompletelySimple (levelSubsemigroup f t.val) := (rfl)

/-- Simp characterization of `IsCompletelySimpleFuzzySubsemigroup`. -/
@[simp] theorem isCompletelySimpleFuzzySubsemigroup_iff {S : Type*} [Semigroup S]
    {f : FuzzySubsemigroup S} :
    IsCompletelySimpleFuzzySubsemigroup f ↔
      ∀ t : PosUnitInterval,
        (levelSubsemigroup f t.val : Set S).Nonempty ∧
          Semigroup.IsCompletelySimple (levelSubsemigroup f t.val) := Iff.rfl

/-- Consistency with crisp completely simple subsemigroups: the characteristic fuzzy subsemigroup
$\chi_A$ is completely simple if and only if $A$ is completely simple. -/
theorem isCompletelySimpleFuzzySubsemigroup_fuzzyChar_iff {S : Type*} [Semigroup S]
    (A : Subsemigroup S) :
    IsCompletelySimpleFuzzySubsemigroup (fuzzySubsemigroupChar A) ↔
      Semigroup.IsCompletelySimple A := by
  rw [isCompletelySimpleFuzzySubsemigroup_iff]
  refine ⟨fun h ↦ ?_, fun hCS t ↦ ?_⟩
  · have h1 := (h PosUnitInterval.one).2
    rwa [levelSubsemigroup_fuzzySubsemigroupChar_of_pos A PosUnitInterval.one.val_pos] at h1
  · rw [levelSubsemigroup_fuzzySubsemigroupChar_of_pos A t.val_pos]
    have hNe : (A : Set S).Nonempty :=
      Set.nonempty_coe_sort.mp (Semigroup.isCompletelySimple_iff.mp hCS).1
    exact ⟨hNe, hCS⟩

/-- A semigroup `S` is a *fuzzy semilattice of completely simple fuzzy subsemigroups* if it admits a
fuzzy semilattice family whose members are all completely simple fuzzy subsemigroups. -/
def IsFuzzySemilatticeOfCompletelySimple (S : Type u) [Semigroup S] : Prop :=
  ∃ (Y : Type u) (_ : SemilatticeInf Y) (f : Y → FuzzySubsemigroup S),
    IsFuzzySemilatticeFamily f ∧ ∀ α : Y, IsCompletelySimpleFuzzySubsemigroup (f α)

/-- Definitional unfolding of `IsFuzzySemilatticeOfCompletelySimple`. -/
lemma isFuzzySemilatticeOfCompletelySimple_def (S : Type u) [Semigroup S] :
    IsFuzzySemilatticeOfCompletelySimple S =
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (f : Y → FuzzySubsemigroup S),
        IsFuzzySemilatticeFamily f ∧ ∀ α : Y, IsCompletelySimpleFuzzySubsemigroup (f α) := (rfl)

/-- Simp characterization of `IsFuzzySemilatticeOfCompletelySimple`. -/
@[simp] theorem isFuzzySemilatticeOfCompletelySimple_iff {S : Type u} [Semigroup S] :
    IsFuzzySemilatticeOfCompletelySimple S ↔
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (f : Y → FuzzySubsemigroup S),
        IsFuzzySemilatticeFamily f ∧ ∀ α : Y, IsCompletelySimpleFuzzySubsemigroup (f α) := Iff.rfl

private lemma isCompletelySimple_of_mulEquiv {T₁ T₂ : Type*} [Semigroup T₁] [Semigroup T₂]
    (e : T₁ ≃* T₂) (hCS : Semigroup.IsCompletelySimple T₂) :
    Semigroup.IsCompletelySimple T₁ := by
  obtain ⟨⟨a₀⟩, hSimp, e₀, he₀⟩ := Semigroup.isCompletelySimple_iff.mp hCS
  refine Semigroup.isCompletelySimple_iff.mpr
    ⟨⟨e.symm a₀⟩, hSimp.of_surjective e.symm.toMulHom e.symm.surjective, e.symm e₀, ?_⟩
  refine Semigroup.isPrimitiveIdempotent_iff.mpr ⟨?_, fun f hf hfe hef ↦ ?_⟩
  · change e.symm e₀ * e.symm e₀ = e.symm e₀
    rw [← map_mul, he₀.1.eq]
  · have hef_idem : IsIdempotentElem (e f) := by
      change e f * e f = e f
      rw [← map_mul, hf.eq]
    have h1 : e f * e₀ = e f := by
      calc e f * e₀ = e f * e (e.symm e₀) := by rw [e.apply_symm_apply]
        _ = e (f * e.symm e₀) := (map_mul e f (e.symm e₀)).symm
        _ = e f := by rw [hfe]
    have h2 : e₀ * e f = e f := by
      calc e₀ * e f = e (e.symm e₀) * e f := by rw [e.apply_symm_apply]
        _ = e (e.symm e₀ * f) := (map_mul e (e.symm e₀) f).symm
        _ = e f := by rw [hef]
    exact e.injective ((he₀.2 hef_idem h1 h2).trans (e.apply_symm_apply e₀).symm)

/-- A semigroup `S` is completely regular (`Semigroup.IsUnionOfGroups S`) if and only if `S` is a
fuzzy semilattice of completely simple fuzzy subsemigroups. -/
theorem isUnionOfGroups_iff_isFuzzySemilatticeOfCompletelySimple (S : Type u) [Semigroup S] :
    Semigroup.IsUnionOfGroups S ↔ IsFuzzySemilatticeOfCompletelySimple S := by
  refine ⟨fun hU ↦ ?_, fun hF ↦ ?_⟩
  · rcases Semigroup.isSemilatticeOfCompletelySimple_iff.mp
      ((Semigroup.isUnionOfGroups_iff_isSemilatticeOfCompletelySimple S).mp hU) with
      ⟨Y, instY, F, hpart, hCS⟩
    have hne : ∀ α : Y, (F α : Set S).Nonempty := fun α ↦
      Set.nonempty_coe_sort.mp (Semigroup.isCompletelySimple_iff.mp (hCS α)).1
    refine isFuzzySemilatticeOfCompletelySimple_iff.mpr
      ⟨Y, instY, fun α ↦ fuzzySubsemigroupChar (F α),
        isFuzzySemilatticeFamily_fuzzyChar_of_semilatticePartition hpart hne, fun α ↦ ?_⟩
    exact (isCompletelySimpleFuzzySubsemigroup_fuzzyChar_iff (F α)).mpr (hCS α)
  · rcases isFuzzySemilatticeOfCompletelySimple_iff.mp hF with ⟨Y, instY, f, hf, hCS⟩
    have hpart_slice := (isSemilatticePartition_levelSlice hf).1
    have hslice_cs :
        ∀ p : Y × PosUnitInterval, Semigroup.IsCompletelySimple (levelSlice (f p.1) p.2) :=
      fun p ↦ isCompletelySimple_of_mulEquiv (levelSlice_mulEquiv (f p.1) p.2)
        ((isCompletelySimpleFuzzySubsemigroup_iff.mp (hCS p.1)) p.2).2
    have hslice_cr :
        ∀ p : Y × PosUnitInterval, Semigroup.IsUnionOfGroups (levelSlice (f p.1) p.2) :=
      fun p ↦ (hslice_cs p).isUnionOfGroups
    refine Semigroup.isUnionOfGroups_iff.mpr fun a ↦ ?_
    obtain ⟨⟨α, t⟩, ha_slice⟩ :=
      hpart_slice.exists_mem (a, (⟨PosUnitInterval.one⟩ : Semigroup.InfSemigroup PosUnitInterval))
    have hmem_sub :
        Semigroup.MemSubgroup (⟨(a, ⟨PosUnitInterval.one⟩), ha_slice⟩ : levelSlice (f α) t) :=
      Semigroup.isUnionOfGroups_iff.mp (hslice_cr (α, t)) ⟨(a, ⟨PosUnitInterval.one⟩), ha_slice⟩
    obtain ⟨x, hx₁, hx₂, hx₃⟩ :=
      Semigroup.memSubgroup_iff_exists_comm_semigroup_inverse.mp hmem_sub
    exact Semigroup.memSubgroup_iff_exists_comm_semigroup_inverse.mpr
      ⟨x.1.1,
        congrArg (fun p : levelSlice (f α) t ↦ p.1.1) hx₁,
        congrArg (fun p : levelSlice (f α) t ↦ p.1.1) hx₂,
        congrArg (fun p : levelSlice (f α) t ↦ p.1.1) hx₃⟩

/-- Every completely regular semigroup is a fuzzy semilattice of completely simple fuzzy
subsemigroups. -/
theorem isFuzzySemilatticeOfCompletelySimple_of_isUnionOfGroups {S : Type u} [Semigroup S]
    (hS : Semigroup.IsUnionOfGroups S) : IsFuzzySemilatticeOfCompletelySimple S :=
  (isUnionOfGroups_iff_isFuzzySemilatticeOfCompletelySimple S).mp hS

/-- A semigroup `S` is a fuzzy semilattice of completely simple fuzzy subsemigroups if and only if
`S` is a semilattice of completely simple semigroups. -/
theorem isFuzzySemilatticeOfCompletelySimple_iff_isSemilatticeOfCompletelySimple
    (S : Type u) [Semigroup S] :
    IsFuzzySemilatticeOfCompletelySimple S ↔ Semigroup.IsSemilatticeOfCompletelySimple S :=
  (isUnionOfGroups_iff_isFuzzySemilatticeOfCompletelySimple S).symm.trans
    (Semigroup.isUnionOfGroups_iff_isSemilatticeOfCompletelySimple S)

end CompletelySimpleFuzzy

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Positive intended-domain witness: `Semigroup.LeftZeroSemigroup Bool × Semigroup.InfSemigroup
Bool` is nontrivial, non-commutative, non-group, and simultaneously satisfies
`HasFullSemilatticeDecomp`, `IsFuzzySemilatticeOfSubsemigroups`, `IsFuzzySemilatticeOfLeftSimple`,
`IsFuzzySemilatticeOfCompletelySimple`, and `Semigroup.IsUnionOfGroups`. -/
theorem leftZero_prod_inf_fuzzy_witness :
    let S := Semigroup.LeftZeroSemigroup Bool × Semigroup.InfSemigroup Bool
    Nontrivial S ∧ HasFullSemilatticeDecomp S ∧ IsFuzzySemilatticeOfSubsemigroups S ∧
      IsFuzzySemilatticeOfLeftSimple S ∧ IsFuzzySemilatticeOfCompletelySimple S ∧
      Semigroup.IsUnionOfGroups S ∧ (¬ ∀ a b : S, a * b = b * a) ∧
      (¬ ∀ a b : S, Semigroup.GreenH a b) := by
  let S := Semigroup.LeftZeroSemigroup Bool × Semigroup.InfSemigroup Bool
  obtain ⟨hNt, hSL, hU, _, _, _, hNonComm, hNonGrp⟩ := Semigroup.leftZero_prod_inf_witness
  have hFSL : IsFuzzySemilatticeOfLeftSimple S :=
    (isFuzzySemilatticeOfLeftSimple_iff_isSemilatticeOfLeftSimple S).mpr hSL
  have hFCS : IsFuzzySemilatticeOfCompletelySimple S :=
    isFuzzySemilatticeOfCompletelySimple_of_isUnionOfGroups hU
  have hFull : HasFullSemilatticeDecomp S := by
    rcases Semigroup.isSemilatticeOfLeftSimple_iff.mp hSL with ⟨Y, instY, F, hpart, hne, _⟩
    exact hasFullSemilatticeDecomp_iff.mpr ⟨Y, instY, F, hpart, hne⟩
  exact ⟨hNt, hFull, isFuzzySemilatticeOfSubsemigroups_of_hasFullSemilatticeDecomp hFull,
    hFSL, hFCS, hU, hNonComm, hNonGrp⟩

/-- Negative witness: `Multiplicative ℕ` is neither a fuzzy semilattice of left simple fuzzy
subsemigroups nor a fuzzy semilattice of completely simple fuzzy subsemigroups. -/
theorem not_isFuzzySemilattice_multiplicative_nat :
    ¬ IsFuzzySemilatticeOfLeftSimple (Multiplicative ℕ) ∧
      ¬ IsFuzzySemilatticeOfCompletelySimple (Multiplicative ℕ) := by
  obtain ⟨_, hnotU, hnotSL, _⟩ := Semigroup.not_isLeftRegularSemigroup_multiplicative_nat
  exact ⟨fun h ↦ hnotSL ((isFuzzySemilatticeOfLeftSimple_iff_isSemilatticeOfLeftSimple _).mp h),
    fun h ↦ hnotU ((isUnionOfGroups_iff_isFuzzySemilatticeOfCompletelySimple _).mpr h)⟩

end NonVacuityWitnesses

end Papers.arxiv_2310_06728
