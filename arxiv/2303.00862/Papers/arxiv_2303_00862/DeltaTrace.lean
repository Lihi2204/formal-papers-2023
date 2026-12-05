module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.DeltaIndex
public import Papers.arxiv_2303_00862.RankOneOrder

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-!
# The `Δ`-Trace and Isomorphism Invariance

Formalization of the `Δ`-trace invariant `Δ(A)` of a finite-dimensional non-degenerate evolution
algebra, its isomorphism invariance, and the five-dimensional worked example
`Δ(A) = (E₂, E₂, O₁)` (together with its characteristic-`3` specialization) from Calderón Martín,
Fernández Ouaridi, and Kaygorodov, *Non-degenerate evolution algebras* (`arXiv:2303.00862v1`),
proved under standard Lean axioms.

## Main declarations

- **`Δ`-trace invariant**: `decompDeltaTrace`, `decompDeltaTrace_def`, `decompDeltaTrace_sorted`,
  `decompDeltaTrace_length`, `decompDeltaTrace_map_dim`, `deltaTrace`, `deltaTrace_def`,
  `deltaTrace_eq_decompDeltaTrace`, `deltaTrace_sorted`, `deltaTrace_map_dim`,
  `isValid_of_mem_deltaTrace`, `exists_antitone_trace_isStandardDecomp`
- **Isomorphism invariance**: `deltaTrace_congr`
- **Worked example**: `deltaTrace_ex1Matrix`, `deltaTrace_ex1Matrix_char_three`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`, Section 1.2, lines 538–593):
  - Definition of `Δ`-trace (lines 538–542): `decompDeltaTrace`, `deltaTrace`,
    `deltaTrace_map_dim`.
  - Worked example `Δ(A) = (E₂, E₂, O₁)` (lines 545–564): `deltaTrace_ex1Matrix`,
    `deltaTrace_ex1Matrix_char_three`.
  - Theorem `\label{theo2}` (lines 571–593): `deltaTrace_congr`.

## Formalization Notes

- In the worked example (`arXiv:2303.00862v1`, lines 545–564), the first associated algebra `A₁`
  has structure matrix `[[1, -1], [2, -2]]`, for which `(e₀ + 2 e₁)² = -3 (e₀ + 2 e₁)`. Over
  fields of characteristic `3`, `(A₁²)² = 0` so `A₁ ≅ I₂` and `Δ(A) = (E₂, I₂, O₁)`
  (`deltaTrace_ex1Matrix_char_three`), whereas `Δ(A) = (E₂, E₂, O₁)` holds when `ringChar F ≠ 2`
  and `ringChar F ≠ 3` (`deltaTrace_ex1Matrix`).
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### The `Δ`-trace, worked example, and isomorphism invariance -/

section DeltaTrace

/-- The `Δ`-trace of an internal direct sum `E`, obtained by sorting the canonical rank-one tags
of its associated algebras in `rankOneTypeGE`-descending order. -/
noncomputable def decompDeltaTrace (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E) :
    List CanonicalRankOneType :=
  ((List.ofFn fun i ↦ canonicalRankOneType F (AssocAlg hInt i) :
      Multiset CanonicalRankOneType)).sort rankOneTypeGE

theorem decompDeltaTrace_def (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E) :
    decompDeltaTrace F hInt =
      ((List.ofFn fun i ↦ canonicalRankOneType F (AssocAlg hInt i) :
          Multiset CanonicalRankOneType)).sort rankOneTypeGE := (rfl)

theorem decompDeltaTrace_sorted (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E) :
    (decompDeltaTrace F hInt).Pairwise rankOneTypeGE :=
  Multiset.pairwise_sort _ rankOneTypeGE

@[simp, grind =] theorem decompDeltaTrace_length (F : Type*) {A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hInt : DirectSum.IsInternal E) : (decompDeltaTrace F hInt).length = r := by
  rw [decompDeltaTrace_def, Multiset.length_sort, Multiset.coe_card, List.length_ofFn]

/-- Taking dimensions entrywise recovers `decompDeltaIndex F E` from `decompDeltaTrace F hInt`. -/
theorem decompDeltaTrace_map_dim (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E) :
    (decompDeltaTrace F hInt).map CanonicalRankOneType.dim = decompDeltaIndex F E := by
  have hperm1 : List.Perm (decompDeltaTrace F hInt)
      (List.ofFn fun i ↦ canonicalRankOneType F (AssocAlg hInt i)) := by
    rw [decompDeltaTrace_def]; exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  have hperm_dim : List.Perm ((decompDeltaTrace F hInt).map CanonicalRankOneType.dim)
      (decompDeltaIndex F E) := by
    have hmap := hperm1.map CanonicalRankOneType.dim
    rw [List.map_ofFn] at hmap
    have hfn : (CanonicalRankOneType.dim ∘ fun i ↦ canonicalRankOneType F (AssocAlg hInt i)) =
        fun i ↦ Module.finrank F (E i) := funext fun i ↦ by
      simp [Function.comp, finrank_assocAlg]
    rw [hfn] at hmap
    rw [decompDeltaIndex_def]
    exact hmap.trans (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _).symm)
  refine hperm_dim.eq_of_pairwise' ?_ (decompDeltaIndex_sorted F E)
  rw [List.pairwise_map]
  exact (decompDeltaTrace_sorted F hInt).imp fun h ↦ by
    rcases (rankOneTypeGE_iff).mp h with hgt | ⟨heq, _⟩ <;> omega

/-- The `Δ`-trace `Δ(A)` of a finite-dimensional non-degenerate evolution algebra `A` over `F`
(and `[]` outside that class). -/
noncomputable def deltaTrace (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A] :
    List CanonicalRankOneType :=
  @dite _ (EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A)
    (Classical.propDecidable _)
    (fun h ↦ decompDeltaTrace F
      (exists_isStandardDecomp h.1 h.2).choose_spec.choose_spec.isInternal)
    (fun _ ↦ [])

theorem deltaTrace_def (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A] :
    deltaTrace F A =
      @dite _ (EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A)
        (Classical.propDecidable _)
        (fun h ↦ decompDeltaTrace F
          (exists_isStandardDecomp h.1 h.2).choose_spec.choose_spec.isInternal)
        (fun _ ↦ []) := (rfl)

private theorem decompDeltaTrace_eq_of_perm_equiv {F A A' : Type*} [Field F]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing A'] [Module F A] [Module F A']
    {r s : ℕ} {E : Fin r → Submodule F A} {E' : Fin s → Submodule F A'}
    (hInt : DirectSum.IsInternal E) (hInt' : DirectSum.IsInternal E')
    (σ : Fin r ≃ Fin s)
    (hEq : ∀ i : Fin r, Nonempty (AssocAlg hInt i ≃ₙₐ[F] AssocAlg hInt' (σ i))) :
    decompDeltaTrace F hInt = decompDeltaTrace F hInt' := by
  obtain rfl : r = s := by simpa only [Fintype.card_fin] using Fintype.card_congr σ
  rw [decompDeltaTrace_def, decompDeltaTrace_def]
  have hfn : (fun i : Fin r ↦ canonicalRankOneType F (AssocAlg hInt i)) =
      (fun j : Fin r ↦ canonicalRankOneType F (AssocAlg hInt' j)) ∘ σ :=
    funext fun i ↦ canonicalRankOneType_congr (hEq i).some
  rw [hfn, Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ _)]

/-- `deltaTrace F A` agrees with `decompDeltaTrace F hE.isInternal` for every standard
decomposition `E` of `A`. -/
theorem deltaTrace_eq_decompDeltaTrace {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r : ℕ} {E : Fin r → Submodule F A} (hE : IsStandardDecomp F A E) :
    deltaTrace F A = decompDeltaTrace F hE.isInternal := by
  have hcond : EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A :=
    ⟨hEvo, hnd⟩
  rw [deltaTrace_def, dite_eq_left_of_eq_true (eq_true hcond)]
  have hE₀ := (exists_isStandardDecomp hcond.1 hcond.2).choose_spec.choose_spec
  obtain ⟨σ, hσ⟩ := exists_perm_assocAlgEquiv hEvo hnd hE₀ hE (NonUnitalAlgEquiv.refl F A)
  exact decompDeltaTrace_eq_of_perm_equiv hE₀.isInternal hE.isInternal σ hσ

/-- `deltaTrace F A` is sorted in `rankOneTypeGE`-descending order. -/
theorem deltaTrace_sorted (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A] :
    (deltaTrace F A).Pairwise rankOneTypeGE := by
  rw [deltaTrace_def]; split_ifs
  · exact decompDeltaTrace_sorted F _
  · exact List.Pairwise.nil

/-- Mapping `CanonicalRankOneType.dim` across `deltaTrace F A` yields `deltaIndex F A`. -/
theorem deltaTrace_map_dim (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A] :
    (deltaTrace F A).map CanonicalRankOneType.dim = deltaIndex F A := by
  by_cases h : EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A
  · obtain ⟨_, E, hE⟩ := exists_isStandardDecomp h.1 h.2
    rw [deltaTrace_eq_decompDeltaTrace h.1 h.2 hE, deltaIndex_eq_decompDeltaIndex h.1 h.2 hE]
    exact decompDeltaTrace_map_dim F hE.isInternal
  · rw [deltaTrace_def, deltaIndex_def, dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false h), List.map_nil]

/-- Every entry of `deltaTrace F A` is a valid canonical rank-one tag. -/
theorem isValid_of_mem_deltaTrace {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    {t : CanonicalRankOneType} (ht : t ∈ deltaTrace F A) : t.IsValid := by
  rw [deltaTrace_def] at ht; split_ifs at ht with h
  · rw [decompDeltaTrace_def, Multiset.mem_sort, Multiset.mem_coe, List.mem_ofFn] at ht
    rcases ht with ⟨k, rfl⟩
    exact isValid_canonicalRankOneType_assocAlg h.2
      (exists_isStandardDecomp h.1 h.2).choose_spec.choose_spec k
  · simp at ht

/-- Every finite-dimensional non-degenerate evolution algebra admits a standard decomposition whose
associated-algebra tags are ordered `≥_*`-descendingly and realize `deltaTrace F A` directly via
`List.ofFn`. -/
theorem exists_antitone_trace_isStandardDecomp {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) :
    ∃ (r : ℕ) (E : Fin r → Submodule F A) (hE : IsStandardDecomp F A E),
      Antitone (fun i ↦ canonicalRankOneType F (AssocAlg hE.isInternal i)) ∧
      List.ofFn (fun i ↦ canonicalRankOneType F (AssocAlg hE.isInternal i)) = deltaTrace F A := by
  obtain ⟨r, E₀, hE₀⟩ := exists_isStandardDecomp hEvo hnd
  let f : Fin r → CanonicalRankOneType := fun i ↦ canonicalRankOneType F (AssocAlg hE₀.isInternal i)
  let σ : Equiv.Perm (Fin r) := Tuple.sortDesc f
  let E : Fin r → Submodule F A := E₀ ∘ σ
  have hE : IsStandardDecomp F A E := hE₀.comp_equiv σ
  have htag : ∀ i : Fin r, canonicalRankOneType F (AssocAlg hE.isInternal i) = f (σ i) := fun i ↦
    canonicalRankOneType_congr <|
      assocAlgEquivOfMap hE.isInternal hE₀.isInternal (NonUnitalAlgEquiv.refl F A) σ
        (fun k ↦ by ext x; simp [E]) i
  have hanti : Antitone (fun i ↦ canonicalRankOneType F (AssocAlg hE.isInternal i)) := by
    rw [show (fun i ↦ canonicalRankOneType F (AssocAlg hE.isInternal i)) = f ∘ σ from
      funext htag]
    exact Tuple.antitone_sortDesc f
  refine ⟨r, E, hE, hanti, ?_⟩
  rw [deltaTrace_eq_decompDeltaTrace hEvo hnd hE, decompDeltaTrace_def]
  have hp : (List.ofFn fun i ↦ canonicalRankOneType F (AssocAlg hE.isInternal i)).Pairwise
      rankOneTypeGE :=
    hanti.sortedGE_ofFn.pairwise.imp fun h ↦ (rankOneTypeGE_iff_ge _ _).mpr h
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _).symm).eq_of_pairwise'
    hp (Multiset.pairwise_sort _ _)

/-- Theorem: isomorphic finite-dimensional evolution algebras have the same
`Δ`-trace. -/
theorem deltaTrace_congr {F A A' : Type*} [Field F]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing A'] [Module F A] [Module F A']
    [IsScalarTower F A A] [SMulCommClass F A A] [IsScalarTower F A' A'] [SMulCommClass F A' A']
    [FiniteDimensional F A] [FiniteDimensional F A'] (φ : A ≃ₙₐ[F] A') :
    deltaTrace F A = deltaTrace F A' := by
  by_cases h : EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A
  · have h' : EvolutionAlgebra.IsEvolutionAlgebra F A' ∧ NonAssocAlgebra.IsNonDegenerate F A' :=
      ⟨(EvolutionAlgebra.isEvolutionAlgebra_congr φ).mp h.1,
        (NonAssocAlgebra.isNonDegenerate_congr φ).mp h.2⟩
    obtain ⟨r, E, hE⟩ := exists_isStandardDecomp h.1 h.2
    have hE' := isStandardDecomp_map hE φ
    rw [deltaTrace_eq_decompDeltaTrace h.1 h.2 hE, deltaTrace_eq_decompDeltaTrace h'.1 h'.2 hE']
    exact decompDeltaTrace_eq_of_perm_equiv hE.isInternal hE'.isInternal (Equiv.refl (Fin r))
      fun i ↦ ⟨assocAlgEquivOfMap hE.isInternal hE'.isInternal φ (Equiv.refl (Fin r))
        (fun _ ↦ rfl) i⟩
  · have h' : ¬(EvolutionAlgebra.IsEvolutionAlgebra F A' ∧
        NonAssocAlgebra.IsNonDegenerate F A') := fun hA' ↦
      h ⟨(EvolutionAlgebra.isEvolutionAlgebra_congr φ).mpr hA'.1,
        (NonAssocAlgebra.isNonDegenerate_congr φ).mpr hA'.2⟩
    rw [deltaTrace_def, deltaTrace_def, dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false h')]

private theorem ex1Assoc_tag_zero_aux {F : Type*} [Field F] :
    ((3 : F) ≠ 0 →
      canonicalRankOneType F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 0) = .E 2) ∧
    ((3 : F) = 0 →
      canonicalRankOneType F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 0) = .I 2) := by
  let b := ex1AssocBasis₀ F
  have hb := isNaturalBasis_ex1AssocBasis₀ F
  have hM := colStructureMatrix_ex1AssocBasis₀ F
  have hdim : Module.finrank F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 0) = 2 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsq0 : b 0 * b 0 = b 0 + (2 : F) • b 1 := by
    rw [mul_self_eq_sum_colStructureMatrix b 0, hM, Fin.sum_univ_two]; simp
  have hsq1 : b 1 * b 1 = -(b 0 + (2 : F) • b 1) := by
    rw [mul_self_eq_sum_colStructureMatrix b 1, hM, Fin.sum_univ_two]; simp; abel
  let v := b 0 + (2 : F) • b 1
  have hv_nz : v ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun x ↦ b.repr x 0) h0; simp [v] at h
  have hmem_v : v ∈ NonAssocAlgebra.squareSubmodule F
      (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 0) := by
    rw [show v = b 0 * b 0 from hsq0.symm]
    exact NonAssocAlgebra.mul_mem_squareSubmodule (b 0) (b 0)
  have hspan : NonAssocAlgebra.squareSubmodule F
      (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 0) = Submodule.span F {v} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem_v))
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]; intro x _ y _
    rw [hb.mul_eq_sum_repr, Finset.sum_subset (Finset.subset_univ _)]
    · rw [Fin.sum_univ_two, hsq0, hsq1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
        (Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.mem_span_singleton_self v)))
    · intro j _ hj; rw [Finsupp.notMem_support_iff.mp hj, zero_mul, zero_smul]
  have hne : NonAssocAlgebra.squareSubmodule F
      (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 0) ≠ ⊥ := fun h ↦
    hv_nz ((Submodule.mem_bot F).mp (h ▸ (hspan ▸ Submodule.mem_span_singleton_self v)))
  have hvv : v * v = (-3 : F) • v := by
    have h01 : b 0 * b 1 = 0 := hb 0 1 (by decide)
    have h10 : b 1 * b 0 = 0 := hb 1 0 (by decide)
    calc v * v = b 0 * b 0 + (2 : F) • (b 0 * b 1) + (2 : F) • (b 1 * b 0) +
          ((2 : F) * 2) • (b 1 * b 1) := by
            simp only [v, mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
            abel
      _ = (1 : F) • v - ((2 : F) * 2) • v := by
          rw [hsq0, hsq1, h01, h10, smul_zero, add_zero, add_zero, one_smul, smul_neg,
            sub_eq_add_neg]
      _ = (1 - (2 : F) * 2) • v := (sub_smul _ _ _).symm
      _ = (-3 : F) • v := by rw [show (1 - (2 : F) * 2) = -3 by norm_num]
  have hsq2_bot (h3 : (3 : F) = 0) : NonAssocAlgebra.mulSubmodule F
      (NonAssocAlgebra.squareSubmodule F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 0))
      (NonAssocAlgebra.squareSubmodule F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 0)) =
      ⊥ := by
    rw [le_bot_iff.mp (NonAssocAlgebra.mulSubmodule_le_iff.mpr fun x hx y hy ↦ ?_)]
    obtain ⟨rx, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx)
    obtain ⟨ry, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hy)
    rw [smul_mul_assoc, mul_smul_comm, hvv, show (-3 : F) = -((3 : F)) by ring, h3, neg_zero,
      zero_smul, smul_zero, smul_zero]; exact Submodule.zero_mem _
  have hsq2_ne (h3 : (3 : F) ≠ 0) : NonAssocAlgebra.mulSubmodule F
      (NonAssocAlgebra.squareSubmodule F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 0))
      (NonAssocAlgebra.squareSubmodule F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 0)) ≠
      ⊥ := fun hbot ↦ by
    have hmem := NonAssocAlgebra.mul_mem_mulSubmodule
      (hspan ▸ Submodule.mem_span_singleton_self v)
      (hspan ▸ Submodule.mem_span_singleton_self v)
    rw [hbot, Submodule.mem_bot, hvv, smul_eq_zero] at hmem
    exact hmem.elim (fun h ↦ h3 (neg_eq_zero.mp (by linear_combination h))) hv_nz
  exact ⟨fun h3 ↦ by rw [canonicalRankOneType_eq_E hne (hsq2_ne h3), hdim],
    fun h3 ↦ by rw [canonicalRankOneType_eq_I hne (hsq2_bot h3), hdim]⟩

private theorem ex1Assoc_tag_one {F : Type*} [Field F] (hchar2 : ringChar F ≠ 2) :
    canonicalRankOneType F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 1) = .E 2 := by
  let b := ex1AssocBasis₁ F
  have hM := colStructureMatrix_ex1AssocBasis₁ F
  have hdim : Module.finrank F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 1) = 2 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsq0 : b 0 * b 0 = (2 : F) • b 0 := by
    rw [mul_self_eq_sum_colStructureMatrix b 0, hM, Fin.sum_univ_two]; simp
  have hsq1 : b 1 * b 1 = b 0 := by
    rw [mul_self_eq_sum_colStructureMatrix b 1, hM, Fin.sum_univ_two]; simp
  have hb0_mem : b 0 ∈ NonAssocAlgebra.squareSubmodule F
      (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 1) :=
    hsq1 ▸ NonAssocAlgebra.mul_mem_squareSubmodule (b 1) (b 1)
  have hne : NonAssocAlgebra.squareSubmodule F
      (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 1) ≠ ⊥ := fun h ↦
    b.ne_zero 0 ((Submodule.mem_bot F).mp (h ▸ hb0_mem))
  have hne2 : NonAssocAlgebra.mulSubmodule F
      (NonAssocAlgebra.squareSubmodule F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 1))
      (NonAssocAlgebra.squareSubmodule F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 1)) ≠
      ⊥ := fun h ↦ by
    have hmem := NonAssocAlgebra.mul_mem_mulSubmodule hb0_mem hb0_mem
    rw [h, Submodule.mem_bot, hsq0, smul_eq_zero] at hmem
    exact hmem.elim (Ring.two_ne_zero hchar2) (b.ne_zero 0)
  rw [canonicalRankOneType_eq_E hne hne2, hdim]

private theorem ex1Assoc_tag_two {F : Type*} [Field F] :
    canonicalRankOneType F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 2) = .O 1 := by
  let b := ex1AssocBasis₂ F
  have hb := isNaturalBasis_ex1AssocBasis₂ F
  have hM := colStructureMatrix_ex1AssocBasis₂ F
  have hdim : Module.finrank F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 2) = 1 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hbot : NonAssocAlgebra.squareSubmodule F
      (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 2) = ⊥ := by
    rw [NonAssocAlgebra.squareSubmodule_def, le_bot_iff.mp (NonAssocAlgebra.mulSubmodule_le_iff.mpr
      fun x _ y _ ↦ ?_)]
    rw [hb.mul_eq_sum_repr, Submodule.mem_bot]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [mul_self_eq_sum_colStructureMatrix b j, hM]; simp
  rw [canonicalRankOneType_eq_O hbot, hdim]

/-- Worked example (lines 545–564): over any field `F` with `ringChar F ≠ 2` and `ringChar F ≠ 3`,
`Δ(colOfMatrix (ex1Matrix F)) = [E₂, E₂, O₁]`. -/
theorem deltaTrace_ex1Matrix {F : Type*} [Field F] (hchar2 : ringChar F ≠ 2)
    (hchar3 : ringChar F ≠ 3) :
    deltaTrace F (colOfMatrix (ex1Matrix F)) = [.E 2, .E 2, .O 1] := by
  have h3 : (3 : F) ≠ 0 := fun h0 ↦ by
    have hdvd : ringChar F ∣ 3 := (ringChar.spec F 3).mp (by simpa using h0)
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
    · exact hchar3 ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hdvd).symm
    · rw [hz] at hdvd; exact absurd (Nat.zero_dvd.mp hdvd) (by decide)
  rw [deltaTrace_eq_decompDeltaTrace (isEvolutionAlgebra_colOfMatrix _)
    (isNonDegenerate_ex1Matrix hchar2) (isStandardDecomp_ex1Decomp F), decompDeltaTrace_def]
  rw [show List.ofFn (fun i : Fin 3 ↦
      canonicalRankOneType F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal i)) =
      [.E 2, .E 2, .O 1] by
    simp [List.ofFn_succ, ex1Assoc_tag_zero_aux.1 h3, ex1Assoc_tag_one hchar2, ex1Assoc_tag_two]]
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) (by decide)

/-- Characteristic-`3` behavior of the worked example (lines 545–564): when `ringChar F = 3`,
`A₁` has `(A₁²)² = 0` (`A₁ ≅ I₂`), so `Δ(colOfMatrix (ex1Matrix F)) = [E₂, I₂, O₁]`. -/
theorem deltaTrace_ex1Matrix_char_three {F : Type*} [Field F] (hchar3 : ringChar F = 3) :
    deltaTrace F (colOfMatrix (ex1Matrix F)) = [.E 2, .I 2, .O 1] := by
  have hchar2 : ringChar F ≠ 2 := by omega
  have h3 : (3 : F) = 0 := by
    simpa using (ringChar.spec F 3).mpr (hchar3 ▸ dvd_rfl)
  rw [deltaTrace_eq_decompDeltaTrace (isEvolutionAlgebra_colOfMatrix _)
    (isNonDegenerate_ex1Matrix hchar2) (isStandardDecomp_ex1Decomp F), decompDeltaTrace_def]
  rw [show List.ofFn (fun i : Fin 3 ↦
      canonicalRankOneType F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal i)) =
      [.I 2, .E 2, .O 1] by
    simp [List.ofFn_succ, ex1Assoc_tag_zero_aux.2 h3, ex1Assoc_tag_one hchar2, ex1Assoc_tag_two]]
  have hperm : List.Perm ([.I 2, .E 2, .O 1] : List CanonicalRankOneType)
      [.E 2, .I 2, .O 1] :=
    List.Perm.swap (CanonicalRankOneType.E 2) (CanonicalRankOneType.I 2)
      [CanonicalRankOneType.O 1]
  exact ((Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).trans hperm).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) (by decide)

end DeltaTrace

end Papers.arxiv_2303_00862
