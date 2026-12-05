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
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Multiset.Sort

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The `\delta`-Index, Basis Renormalization, and Associated Algebras

Formalization of Subsections 1.1 and 1.2 (up to the rank-one classification) of Calderón Martín,
Fernández Ouaridi, and Kaygorodov, *Non-degenerate evolution algebras* (`arXiv:2303.00862v1`,
lines 275–445).

## Main declarations

- **Transport of standard decompositions and `\delta`-index**: `IsStandardDecomp.isInternal`,
  `IsStandardDecomp.conditions`, `IsStandardDecomp.comp_equiv`, `isStandardDecomp_map`,
  `exists_perm_map_eq_of_isStandardDecomp`, `decompDeltaIndex`, `deltaIndex`,
  `deltaIndex_eq_decompDeltaIndex`, `exists_antitone_isStandardDecomp`, `deltaIndex_congr`,
  `deltaIndex_eq_replicate_one_of_isPerfect`,
  `deltaIndex_eq_singleton_of_finrank_squareSubmodule_eq_one`
- **Non-sufficiency of the `\delta`-index**: `exampleRMatrixA`, `exampleRMatrixB`,
  `deltaIndex_exampleRMatrixA`, `deltaIndex_exampleRMatrixB`, `isEmpty_nonUnitalAlgEquiv_exampleR`
- **Adapted change-of-basis shape and basis renormalization**:
  `existsUnique_mem_of_isStandardDecomp`, `exists_blockDiagonal_mul_permMatrix_toMatrix`,
  `exists_blockRepeated_naturalBasis`
- **Associated evolution algebras**: `decompProj`, `AssocAlg`, `assocAlgLinearEquiv`,
  `assocAlgEquivOfMap`, `exists_perm_assocAlgEquiv`, `isEvolutionAlgebra_assocAlg`,
  `finrank_squareSubmodule_assocAlg_le_one`, `exists_col_proportional_assocAlg`,
  `assocAlg_zero_or_isNonDegenerate`
- **Five-dimensional worked example**: `ex1Matrix`, `ex1Decomp`, `isStandardDecomp_ex1Decomp`,
  `deltaIndex_ex1Matrix`, `colStructureMatrix_ex1AssocBasis₀`,
  `colStructureMatrix_ex1AssocBasis₁`, `colStructureMatrix_ex1AssocBasis₂`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`, lines 275–445):
  - `\label{princi}` (lines 279–287): `isStandardDecomp_map`,
    `exists_perm_map_eq_of_isStandardDecomp`.
  - Lines 291–302 and line 321: `decompDeltaIndex`, `deltaIndex`,
    `deltaIndex_eq_decompDeltaIndex`, `exists_antitone_isStandardDecomp`, `deltaIndex_congr`,
    `deltaIndex_eq_replicate_one_of_isPerfect`.
  - `\label{exampler}` (lines 315–319): `exampleRMatrixA`, `exampleRMatrixB`,
    `isNonDegenerate_exampleRMatrixA`, `isNonDegenerate_exampleRMatrixB`,
    `deltaIndex_exampleRMatrixA`, `deltaIndex_exampleRMatrixB`,
    `isEmpty_nonUnitalAlgEquiv_exampleR`.
  - `\label{baseshape}` (lines 325–336): `existsUnique_mem_of_isStandardDecomp`,
    `exists_blockDiagonal_mul_permMatrix_toMatrix`.
  - `\label{teo100}` / `\label{renorm}` (lines 344–369): `exists_blockRepeated_naturalBasis`.
  - Lines 376–403: `decompProj`, `AssocAlg`, `assocAlgLinearEquiv`,
    `exists_perm_assocAlgEquiv`, `isEvolutionAlgebra_assocAlg`,
    `finrank_squareSubmodule_assocAlg_le_one`, `exists_col_proportional_assocAlg`,
    `assocAlg_zero_or_isNonDegenerate`.
  - `\label{ex1}` (lines 405–432): `ex1Matrix`, `ex1Decomp`, `isNonDegenerate_ex1Matrix`,
    `isStandardDecomp_ex1Decomp`, `deltaIndex_ex1Matrix`, `colStructureMatrix_ex1AssocBasis₀`,
    `colStructureMatrix_ex1AssocBasis₁`, `colStructureMatrix_ex1AssocBasis₂`.
  - Lines 442–445: `deltaIndex_eq_singleton_of_finrank_squareSubmodule_eq_one`,
    `exists_col_proportional_of_finrank_squareSubmodule_eq_one`.

## Formalization Notes

- In Example `\ref{exampler}` (`arXiv:2303.00862v1`, lines 315–319), the two-dimensional
  non-degenerate evolution algebras `A : e₁² = e₁, e₂² = e₂` and `A' : e₁² = e₂, e₂² = e₁` are
  stated to have `\delta(A) = \delta(A') = (2, 1)`. Since `\dim(A) = \dim(A') = 2` and the
  squares `e₁², e₂²` are linearly independent in both algebras, each decomposes into two
  one-dimensional extending evolution subspaces `\langle e₁ \rangle \oplus \langle e₂ \rangle`, so
  the actual `\delta`-index is `(1, 1)` rather than `(2, 1)` (`deltaIndex_exampleRMatrixA` and
  `deltaIndex_exampleRMatrixB`). The conclusion that `A` and `A'` have the same `\delta`-index
  yet are non-isomorphic holds (`isEmpty_nonUnitalAlgEquiv_exampleR`).
-/

public section

namespace Papers.arxiv_2303_00862

/-- Every `colOfMatrix M` over a finite index type is a finite module. -/
scoped instance instModuleFiniteColOfMatrix {ι R : Type*} [Finite ι] [CommRing R]
    (M : Matrix ι ι R) : Module.Finite R (colOfMatrix M) := by
  have := Fintype.ofFinite ι; exact Module.Finite.of_basis (colStdBasis M)

/-! ### 1. Transport of standard decompositions and the `\delta`-index -/

section DeltaIndex

/-- Extract the internal direct-sum witness from `IsStandardDecomp`. -/
theorem IsStandardDecomp.isInternal {F A : Type*} [CommSemiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) : DirectSum.IsInternal E :=
  ((isStandardDecomp_iff E).mp hE).1

/-- Extract the structural conditions from `IsStandardDecomp`. -/
theorem IsStandardDecomp.conditions {F A : Type*} [CommSemiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) : IsStandardDecompConditions F A E :=
  ((isStandardDecomp_iff E).mp hE).2

private theorem mulSubmodule_bot_bot' {F A : Type*} [CommSemiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] :
    NonAssocAlgebra.mulSubmodule F (⊥ : Submodule F A) ⊥ = ⊥ := by
  rw [NonAssocAlgebra.mulSubmodule_def, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, _, _, rfl⟩; rw [(Submodule.mem_bot F).mp hx, zero_mul]

private theorem finrank_pos_of_isStandardDecomp {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [FiniteDimensional F A] {r : ℕ}
    {E : Fin r → Submodule F A} (hE : IsStandardDecomp F A E) (i : Fin r) :
    0 < Module.finrank F (E i) := Nat.pos_of_ne_zero fun h0 ↦ by
  have hdim := hE.conditions.finrank_sq_eq_one i
  rw [Submodule.finrank_eq_zero.mp h0, mulSubmodule_bot_bot', finrank_bot] at hdim; omega

private theorem finrank_span_pair_of_linearIndependent {ι F A : Type*} [Field F] [AddCommGroup A]
    [Module F A] {v : ι → A} (hli : LinearIndependent F v) {i j : ι} (hij : i ≠ j) :
    Module.finrank F (Submodule.span F {v i, v j}) = 2 := by
  have hpair : LinearIndependent F ![v i, v j] := by
    rw [show ![v i, v j] = v ∘ ![i, j] by ext m; fin_cases m <;> rfl]
    exact hli.comp ![i, j] fun m₁ m₂ hm ↦ by
      fin_cases m₁ <;> fin_cases m₂ <;> first
        | rfl | exact (hij hm).elim | exact (hij hm.symm).elim
  have hrange : Set.range ![v i, v j] = {v i, v j} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨m, hm⟩ ↦ by fin_cases m <;> simp [← hm],
      fun h ↦ h.elim (fun hx ↦ ⟨0, hx.symm⟩) (fun hx ↦ ⟨1, hx.symm⟩)⟩
  rw [← hrange, finrank_span_eq_card hpair, Fintype.card_fin]

private theorem mulSubmodule_span_basis_image {ι F A : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (b : Module.Basis ι F A) (hb : EvolutionAlgebra.IsNaturalBasis b) (T : Set ι) :
    NonAssocAlgebra.mulSubmodule F (Submodule.span F (b '' T)) (Submodule.span F (b '' T)) =
      Submodule.span F ((fun i : ι ↦ b i * b i) '' T) := by
  refine le_antisymm (NonAssocAlgebra.mulSubmodule_le_iff.mpr fun x hx _ _ ↦ ?_)
    (Submodule.span_le.mpr fun _ ⟨i, hiT, h⟩ ↦ h ▸ NonAssocAlgebra.mul_mem_mulSubmodule
      (Submodule.subset_span ⟨i, hiT, rfl⟩) (Submodule.subset_span ⟨i, hiT, rfl⟩))
  rw [hb.mul_eq_sum_support]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨i, (EvolutionAlgebra.mem_span_image_iff_support_subset b T x).mp hx hi, rfl⟩)

private theorem mulSubmodule_span_basis_image_of_disjoint {ι F A : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (b : Module.Basis ι F A) (hb : EvolutionAlgebra.IsNaturalBasis b) {T₁ T₂ : Set ι}
    (hdisj : Disjoint T₁ T₂) :
    NonAssocAlgebra.mulSubmodule F (Submodule.span F (b '' T₁)) (Submodule.span F (b '' T₂)) =
      ⊥ := by
  rw [← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy; rw [Submodule.mem_bot]
  exact hb.mul_eq_zero_of_disjoint_support (Finset.disjoint_left.mpr fun i hix hiy ↦
    Set.disjoint_left.mp hdisj
      ((EvolutionAlgebra.mem_span_image_iff_support_subset b T₁ x).mp hx hix)
      ((EvolutionAlgebra.mem_span_image_iff_support_subset b T₂ y).mp hy hiy))

private theorem isInternal_span_basis_partition {ι κ F A : Type*} [DecidableEq κ] [Field F]
    [AddCommGroup A] [Module F A] (b : Module.Basis ι F A) (P : κ → Set ι)
    (hdisj : ∀ k₁ k₂ : κ, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂))
    (hcover : ∀ i : ι, ∃ k : κ, i ∈ P k) :
    DirectSum.IsInternal (fun k : κ ↦ Submodule.span F (b '' P k)) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro k; rw [disjoint_iff, Submodule.eq_bot_iff]; intro x hx
    have h1 := (EvolutionAlgebra.mem_span_image_iff_support_subset b (P k) x).mp hx.1
    have hle : (⨆ l ≠ k, Submodule.span F (b '' P l)) ≤
        Submodule.span F (b '' (⋃ l ≠ k, P l)) :=
      iSup₂_le fun l hlk ↦ Submodule.span_mono (Set.image_mono fun _ h ↦
        Set.mem_iUnion₂.mpr ⟨l, hlk, h⟩)
    have h2 := (EvolutionAlgebra.mem_span_image_iff_support_subset b _ x).mp (hle hx.2)
    rw [← EvolutionAlgebra.support_eq_empty_iff (b := b), Finset.eq_empty_iff_forall_notMem]
    intro i hi; obtain ⟨l, hlk, hil⟩ := Set.mem_iUnion₂.mp (h2 hi)
    exact Set.disjoint_left.mp (hdisj l k hlk) hil (h1 hi)
  · rw [eq_top_iff]; intro x _; rw [← EvolutionAlgebra.sum_support_smul_basis b x]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨k, hik⟩ := hcover i
    exact Submodule.mem_iSup_of_mem k (Submodule.subset_span ⟨i, hik, rfl⟩)

/-- Standard decompositions are invariant under reindexing the summands along an equivalence. -/
theorem IsStandardDecomp.comp_equiv {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [Module F A] {r s : ℕ} {E : Fin r → Submodule F A} (hE : IsStandardDecomp F A E)
    (σ : Fin s ≃ Fin r) : IsStandardDecomp F A (E ∘ σ) := by
  rw [isStandardDecomp_iff, isStandardDecompConditions_iff] at hE ⊢
  rcases hE with ⟨hInt, hExt, hsq1, hmul0, hsq2⟩
  refine ⟨?_, ⟨fun i ↦ hExt (σ i), fun i ↦ hsq1 (σ i),
    fun i j hij ↦ hmul0 (σ i) (σ j) (σ.injective.ne hij),
    fun i j hij ↦ hsq2 (σ i) (σ j) (σ.injective.ne hij)⟩⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hInt ⊢
  exact ⟨hInt.1.comp σ.injective, σ.iSup_comp.trans hInt.2⟩

/-- Transporting a standard decomposition along a non-unital algebra isomorphism yields a
standard decomposition of the target algebra. -/
theorem isStandardDecomp_map {F A B : Type*} [Field F] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (φ : A ≃ₙₐ[F] B) :
    IsStandardDecomp F B (fun i ↦ (E i).map (NonAssocAlgebra.toLinearEquiv φ).toLinearMap) := by
  let e := NonAssocAlgebra.toLinearEquiv φ
  rw [isStandardDecomp_iff, isStandardDecompConditions_iff] at hE ⊢
  rcases hE with ⟨hInt, hExt, hsq1, hmul0, hsq2⟩
  refine ⟨?_, ⟨fun i ↦ (hExt i).map φ, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hInt ⊢
    refine ⟨?_, by rw [← Submodule.map_iSup, hInt.2, Submodule.map_top]; exact e.range⟩
    rw [iSupIndep_def]; intro i; rw [disjoint_iff, Submodule.eq_bot_iff]; intro y hy
    have hsup : (⨆ j ≠ i, (E j).map e.toLinearMap) = (⨆ j ≠ i, E j).map e.toLinearMap := by
      rw [Submodule.map_iSup]; exact iSup_congr fun _ ↦ (Submodule.map_iSup _ _).symm
    obtain ⟨x₁, hx₁, rfl⟩ := Submodule.mem_map.mp hy.1
    obtain ⟨x₂, hx₂, hx₂eq⟩ := Submodule.mem_map.mp (hsup ▸ hy.2)
    obtain rfl : x₂ = x₁ := e.injective hx₂eq
    have hmem : x₂ ∈ E i ⊓ ⨆ j ≠ i, E j := ⟨hx₁, hx₂⟩
    rw [(hInt.1 i).eq_bot, Submodule.mem_bot] at hmem; simp [hmem]
  · rw [← NonAssocAlgebra.mulSubmodule_map φ (E i) (E i),
      ← (e.submoduleMap (NonAssocAlgebra.mulSubmodule F (E i) (E i))).finrank_eq]; exact hsq1 i
  · rw [← NonAssocAlgebra.mulSubmodule_map φ (E i) (E j), hmul0 i j hij, Submodule.map_bot]
  · rw [← NonAssocAlgebra.mulSubmodule_map φ (E i) (E i),
      ← NonAssocAlgebra.mulSubmodule_map φ (E j) (E j), ← Submodule.map_sup,
      ← (e.submoduleMap _).finrank_eq]; exact hsq2 i j hij

/-- Any isomorphism between two non-degenerate evolution algebras permutes the summands of their
standard extending evolution decompositions, preserving the number of summands. -/
theorem exists_perm_map_eq_of_isStandardDecomp {F A A' : Type*} [Field F]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing A'] [Module F A] [Module F A']
    [IsScalarTower F A A] [SMulCommClass F A A] [IsScalarTower F A' A'] [SMulCommClass F A' A']
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r s : ℕ} {E : Fin r → Submodule F A} {E' : Fin s → Submodule F A'}
    (hE : IsStandardDecomp F A E) (hE' : IsStandardDecomp F A' E')
    (φ : A ≃ₙₐ[F] A') :
    r = s ∧ ∃ σ : Fin r ≃ Fin s,
      ∀ i : Fin r, (E i).map (NonAssocAlgebra.toLinearEquiv φ).toLinearMap = E' (σ i) := by
  obtain ⟨σ, hσ⟩ := isStandardDecomp_unique
    ((EvolutionAlgebra.isEvolutionAlgebra_congr φ).mp hEvo)
    ((NonAssocAlgebra.isNonDegenerate_congr φ).mp hnd) (isStandardDecomp_map hE φ) hE'
  exact ⟨by simpa only [Fintype.card_fin] using Fintype.card_congr σ, σ, hσ⟩

/-- Non-increasing sorted list of `F`-dimensions of an indexed family `E : Fin r → Submodule F A`
of submodules. -/
noncomputable def decompDeltaIndex (F : Type*) {A : Type*} [Semiring F] [AddCommMonoid A]
    [Module F A] {r : ℕ} (E : Fin r → Submodule F A) : List ℕ :=
  ((List.ofFn fun i ↦ Module.finrank F (E i) : Multiset ℕ)).sort (· ≥ ·)

theorem decompDeltaIndex_def (F : Type*) {A : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    {r : ℕ} (E : Fin r → Submodule F A) :
    decompDeltaIndex F E =
      ((List.ofFn fun i ↦ Module.finrank F (E i) : Multiset ℕ)).sort (· ≥ ·) := (rfl)

/-- The entries of `decompDeltaIndex F E` are sorted in non-increasing order. -/
theorem decompDeltaIndex_sorted (F : Type*) {A : Type*} [Semiring F] [AddCommMonoid A]
    [Module F A] {r : ℕ} (E : Fin r → Submodule F A) :
    (decompDeltaIndex F E).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ (· ≥ ·)

/-- The length of `decompDeltaIndex F E` equals the number `r` of summands. -/
@[simp, grind =] theorem decompDeltaIndex_length (F : Type*) {A : Type*} [Semiring F]
    [AddCommMonoid A] [Module F A] {r : ℕ} (E : Fin r → Submodule F A) :
    (decompDeltaIndex F E).length = r := by
  rw [decompDeltaIndex_def, Multiset.length_sort, Multiset.coe_card, List.length_ofFn]

/-- Reindexing the summands of `E` along an equivalence preserves `decompDeltaIndex`. -/
theorem decompDeltaIndex_comp_equiv (F : Type*) {A : Type*} [Semiring F] [AddCommMonoid A]
    [Module F A] {r s : ℕ} (E : Fin r → Submodule F A) (σ : Fin s ≃ Fin r) :
    decompDeltaIndex F (E ∘ σ) = decompDeltaIndex F E := by
  obtain rfl : s = r := by simpa only [Fintype.card_fin] using Fintype.card_congr σ
  rw [decompDeltaIndex_def, decompDeltaIndex_def]
  let f : Fin s → ℕ := fun i ↦ Module.finrank F (E i)
  change ((List.ofFn (f ∘ σ) : Multiset ℕ)).sort (· ≥ ·) =
    ((List.ofFn f : Multiset ℕ)).sort (· ≥ ·)
  rw [Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ f)]

/-- For an internal direct sum of a finite-dimensional space `A`, the entries of
`decompDeltaIndex F E` sum to `Module.finrank F A`. -/
theorem decompDeltaIndex_sum_eq_finrank {F A : Type*} [DivisionRing F] [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hInt : DirectSum.IsInternal E) :
    (decompDeltaIndex F E).sum = Module.finrank F A := by
  have hperm : List.Perm (decompDeltaIndex F E) (List.ofFn fun i ↦ Module.finrank F (E i)) := by
    rw [decompDeltaIndex_def]; exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  rw [hperm.sum_eq, List.sum_ofFn,
    ← (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt).finrank_eq,
    (DirectSum.linearEquivFunOnFintype F (Fin r) (fun i ↦ ↥(E i))).finrank_eq,
    Module.finrank_pi_fintype F]

/-- Every entry of `decompDeltaIndex F E` for a standard decomposition of a finite-dimensional
algebra is strictly positive. -/
theorem pos_of_mem_decompDeltaIndex {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [FiniteDimensional F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) {d : ℕ} (hd : d ∈ decompDeltaIndex F E) : 0 < d := by
  rw [decompDeltaIndex_def, Multiset.mem_sort, Multiset.mem_coe, List.mem_ofFn] at hd
  rcases hd with ⟨i, rfl⟩; exact finrank_pos_of_isStandardDecomp hE i

/-- The `\delta`-index `\delta(A)` of a finite-dimensional non-degenerate evolution algebra `A`
over `F`, defined as the non-increasing list of summand dimensions in its standard extending
evolution decomposition (and `[]` outside that class). -/
noncomputable def deltaIndex (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A] : List ℕ :=
  @dite _ (EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A)
    (Classical.propDecidable _)
    (fun h ↦ decompDeltaIndex F (exists_isStandardDecomp h.1 h.2).choose_spec.choose)
    (fun _ ↦ [])

theorem deltaIndex_def (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A] :
    deltaIndex F A =
      @dite _ (EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A)
        (Classical.propDecidable _)
        (fun h ↦ decompDeltaIndex F (exists_isStandardDecomp h.1 h.2).choose_spec.choose)
        (fun _ ↦ []) := (rfl)

/-- The `\delta`-index of `A` coincides with `decompDeltaIndex F E` for any standard extending
evolution decomposition `E` of `A`. -/
theorem deltaIndex_eq_decompDeltaIndex {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r : ℕ} {E : Fin r → Submodule F A} (hE : IsStandardDecomp F A E) :
    deltaIndex F A = decompDeltaIndex F E := by
  have hcond : EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A :=
    ⟨hEvo, hnd⟩
  rw [deltaIndex_def, dite_eq_left_of_eq_true (eq_true hcond)]
  let r₀ := (exists_isStandardDecomp hcond.1 hcond.2).choose
  let E₀ : Fin r₀ → Submodule F A := (exists_isStandardDecomp hcond.1 hcond.2).choose_spec.choose
  have hE₀ : IsStandardDecomp F A E₀ :=
    (exists_isStandardDecomp hcond.1 hcond.2).choose_spec.choose_spec
  obtain ⟨σ, hσ⟩ := isStandardDecomp_unique hEvo hnd hE hE₀
  change decompDeltaIndex F E₀ = decompDeltaIndex F E
  rw [show E = E₀ ∘ σ from funext hσ, decompDeltaIndex_comp_equiv]

/-- The entries of `deltaIndex F A` are sorted in non-increasing order. -/
theorem deltaIndex_sorted (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A] :
    (deltaIndex F A).Pairwise (· ≥ ·) := by
  rw [deltaIndex_def]; split_ifs
  · exact decompDeltaIndex_sorted F _
  · exact List.Pairwise.nil

/-- For any finite-dimensional non-degenerate evolution algebra `A`, the entries of
`deltaIndex F A` sum to `Module.finrank F A`. -/
theorem deltaIndex_sum_eq_finrank {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) :
    (deltaIndex F A).sum = Module.finrank F A := by
  obtain ⟨_, E, hE⟩ := exists_isStandardDecomp hEvo hnd
  rw [deltaIndex_eq_decompDeltaIndex hEvo hnd hE]
  exact decompDeltaIndex_sum_eq_finrank hE.isInternal

/-- Every entry of `deltaIndex F A` is strictly positive. -/
theorem pos_of_mem_deltaIndex {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    {d : ℕ} (hd : d ∈ deltaIndex F A) : 0 < d := by
  rw [deltaIndex_def] at hd; split_ifs at hd with h
  · exact pos_of_mem_decompDeltaIndex
      (exists_isStandardDecomp h.1 h.2).choose_spec.choose_spec hd
  · simp at hd

/-- Every finite-dimensional non-degenerate evolution algebra admits a standard decomposition
whose summand dimensions are ordered non-increasingly and realize `deltaIndex F A` directly via
`List.ofFn`. -/
theorem exists_antitone_isStandardDecomp {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) :
    ∃ (r : ℕ) (E : Fin r → Submodule F A),
      IsStandardDecomp F A E ∧
      Antitone (fun i ↦ Module.finrank F (E i)) ∧
      List.ofFn (fun i ↦ Module.finrank F (E i)) = deltaIndex F A := by
  obtain ⟨r, E₀, hE₀⟩ := exists_isStandardDecomp hEvo hnd
  let f : Fin r → ℕ := fun i ↦ Module.finrank F (E₀ i)
  let E : Fin r → Submodule F A := E₀ ∘ Tuple.sortDesc f
  have hE : IsStandardDecomp F A E := hE₀.comp_equiv (Tuple.sortDesc f)
  have hanti : Antitone (fun i ↦ Module.finrank F (E i)) := Tuple.antitone_sortDesc f
  refine ⟨r, E, hE, hanti, ?_⟩
  rw [deltaIndex_eq_decompDeltaIndex hEvo hnd hE, decompDeltaIndex_def]
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _).symm).eq_of_pairwise'
    hanti.sortedGE_ofFn.pairwise (Multiset.pairwise_sort _ _)

/-- Isomorphic finite-dimensional evolution algebras have the same `\delta`-index. -/
theorem deltaIndex_congr {F A A' : Type*} [Field F]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing A'] [Module F A] [Module F A']
    [IsScalarTower F A A] [SMulCommClass F A A] [IsScalarTower F A' A'] [SMulCommClass F A' A']
    [FiniteDimensional F A] [FiniteDimensional F A'] (φ : A ≃ₙₐ[F] A') :
    deltaIndex F A = deltaIndex F A' := by
  by_cases h : EvolutionAlgebra.IsEvolutionAlgebra F A ∧ NonAssocAlgebra.IsNonDegenerate F A
  · have h' : EvolutionAlgebra.IsEvolutionAlgebra F A' ∧ NonAssocAlgebra.IsNonDegenerate F A' :=
      ⟨(EvolutionAlgebra.isEvolutionAlgebra_congr φ).mp h.1,
        (NonAssocAlgebra.isNonDegenerate_congr φ).mp h.2⟩
    obtain ⟨r, E, hE⟩ := exists_isStandardDecomp h.1 h.2
    rw [deltaIndex_eq_decompDeltaIndex h.1 h.2 hE,
      deltaIndex_eq_decompDeltaIndex h'.1 h'.2 (isStandardDecomp_map hE φ),
      decompDeltaIndex_def, decompDeltaIndex_def, show (fun i : Fin r ↦ Module.finrank F
        ↥((E i).map (NonAssocAlgebra.toLinearEquiv φ).toLinearMap)) =
        fun i : Fin r ↦ Module.finrank F ↥(E i) from funext fun i ↦
          ((NonAssocAlgebra.toLinearEquiv φ).submoduleMap (E i)).finrank_eq.symm]
  · have h' : ¬(EvolutionAlgebra.IsEvolutionAlgebra F A' ∧
        NonAssocAlgebra.IsNonDegenerate F A') := fun hA' ↦
      h ⟨(EvolutionAlgebra.isEvolutionAlgebra_congr φ).mpr hA'.1,
        (NonAssocAlgebra.isNonDegenerate_congr φ).mpr hA'.2⟩
    rw [deltaIndex_def, deltaIndex_def, dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false h')]

/-- Every finite-dimensional perfect evolution algebra has `\delta`-index `(1, …, 1)` of length
`Module.finrank F A`. -/
theorem deltaIndex_eq_replicate_one_of_isPerfect {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hperf : NonAssocAlgebra.IsPerfect F A) :
    deltaIndex F A = List.replicate (Module.finrank F A) 1 := by
  classical
  obtain ⟨s, b₀, hb₀⟩ := EvolutionAlgebra.isEvolutionAlgebra_iff_exists_basis.mp hEvo
  have := Module.Finite.finite_basis b₀; have := Fintype.ofFinite s
  let n := Module.finrank F A
  let b := b₀.reindex (Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b₀]))
  have hb : EvolutionAlgebra.IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.reindex_apply]; exact hb₀ _ _ (Equiv.injective _ |>.ne hij)
  have hnd := EvolutionAlgebra.IsPerfect.isNonDegenerate b hb hperf
  have hsurj : Function.Surjective (EvolutionAlgebra.evolutionOp b) := by
    rw [← LinearMap.range_eq_top, EvolutionAlgebra.range_evolutionOp_eq_squareSubmodule b hb]
    exact (NonAssocAlgebra.isPerfect_iff F A).mp hperf
  have hli_sq : LinearIndependent F (fun i : Fin n ↦ b i * b i) := by
    rw [show (fun i : Fin n ↦ b i * b i) = EvolutionAlgebra.evolutionOp b ∘ b from
      funext fun i ↦ (EvolutionAlgebra.evolutionOp_basis b i).symm]
    exact b.linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr hsurj))
  let E : Fin n → Submodule F A := fun i ↦ Submodule.span F (b '' ({i} : Set (Fin n)))
  have hInt := isInternal_span_basis_partition b (fun i ↦ ({i} : Set (Fin n)))
    (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij) (fun i ↦ ⟨i, rfl⟩)
  have hE : IsStandardDecomp F A E := by
    rw [isStandardDecomp_iff, isStandardDecompConditions_iff]
    refine ⟨hInt, fun i ↦ IsExtendingEvolutionSubspace.of_basis_image b hb {i},
      fun i ↦ ?_, fun i j hij ↦ mulSubmodule_span_basis_image_of_disjoint b hb
        (Set.disjoint_singleton.mpr hij), fun i j hij ↦ ?_⟩
    · rw [mulSubmodule_span_basis_image b hb {i}, Set.image_singleton]
      exact finrank_span_singleton (hli_sq.ne_zero i)
    · rw [mulSubmodule_span_basis_image b hb {i}, mulSubmodule_span_basis_image b hb {j},
        Set.image_singleton, Set.image_singleton, ← Submodule.span_union, Set.singleton_union]
      exact finrank_span_pair_of_linearIndependent hli_sq hij
  rw [deltaIndex_eq_decompDeltaIndex hEvo hnd hE, decompDeltaIndex_def]
  have hdim : (fun i : Fin n ↦ Module.finrank F (E i)) = fun _ : Fin n ↦ 1 := funext fun i ↦ by
    change Module.finrank F (Submodule.span F (b '' ({i} : Set (Fin n)))) = 1
    rw [Set.image_singleton]; exact finrank_span_singleton (b.ne_zero i)
  rw [hdim, List.ofFn_const]
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) (List.pairwise_replicate.mpr (Or.inr le_rfl))

end DeltaIndex

/-! ### 2. Non-sufficiency of the `\delta`-index -/

section ExampleR

/-- Structure matrix of the two-dimensional evolution algebra `A` with `e₀² = e₀` and
`e₁² = e₁`. -/
def exampleRMatrixA (F : Type*) [Zero F] [One F] : Matrix (Fin 2) (Fin 2) F := 1

theorem exampleRMatrixA_def (F : Type*) [Zero F] [One F] :
    exampleRMatrixA F = (1 : Matrix (Fin 2) (Fin 2) F) := (rfl)

@[simp, grind =] theorem exampleRMatrixA_apply {F : Type*} [Zero F] [One F] (i j : Fin 2) :
    exampleRMatrixA F i j = if i = j then 1 else 0 := Matrix.one_apply

/-- Structure matrix of the two-dimensional evolution algebra `A'` with `e₀² = e₁` and
`e₁² = e₀`. -/
def exampleRMatrixB (F : Type*) [Zero F] [One F] : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0

theorem exampleRMatrixB_def (F : Type*) [Zero F] [One F] :
    exampleRMatrixB F = Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0 := (rfl)

@[simp, grind =] theorem exampleRMatrixB_apply {F : Type*} [Zero F] [One F] (i j : Fin 2) :
    exampleRMatrixB F i j = if i ≠ j then 1 else 0 := (rfl)

private theorem isPerfect_exampleRMatrixA (F : Type*) [Field F] :
    NonAssocAlgebra.IsPerfect F (colOfMatrix (exampleRMatrixA F)) := by
  rw [NonAssocAlgebra.isPerfect_congr (colOfMatrixEquiv (exampleRMatrixA F)),
    EvolutionAlgebra.isPerfect_ofMatrix_iff_det_ne_zero, exampleRMatrixA_def,
    Matrix.transpose_one, Matrix.det_one]
  exact one_ne_zero

private theorem isPerfect_exampleRMatrixB (F : Type*) [Field F] :
    NonAssocAlgebra.IsPerfect F (colOfMatrix (exampleRMatrixB F)) := by
  rw [NonAssocAlgebra.isPerfect_congr (colOfMatrixEquiv (exampleRMatrixB F)),
    EvolutionAlgebra.isPerfect_ofMatrix_iff_det_ne_zero, Matrix.det_fin_two]; simp

/-- The evolution algebra `colOfMatrix (exampleRMatrixA F)` is non-degenerate over any field
`F`. -/
theorem isNonDegenerate_exampleRMatrixA (F : Type*) [Field F] :
    NonAssocAlgebra.IsNonDegenerate F (colOfMatrix (exampleRMatrixA F)) :=
  EvolutionAlgebra.IsPerfect.isNonDegenerate (colStdBasis _) (isNaturalBasis_colStdBasis _)
    (isPerfect_exampleRMatrixA F)

/-- The evolution algebra `colOfMatrix (exampleRMatrixB F)` is non-degenerate over any field
`F`. -/
theorem isNonDegenerate_exampleRMatrixB (F : Type*) [Field F] :
    NonAssocAlgebra.IsNonDegenerate F (colOfMatrix (exampleRMatrixB F)) :=
  EvolutionAlgebra.IsPerfect.isNonDegenerate (colStdBasis _) (isNaturalBasis_colStdBasis _)
    (isPerfect_exampleRMatrixB F)

/-- The `\delta`-index of `colOfMatrix (exampleRMatrixA F)` is `[1, 1]`. -/
theorem deltaIndex_exampleRMatrixA (F : Type*) [Field F] :
    deltaIndex F (colOfMatrix (exampleRMatrixA F)) = [1, 1] := by
  rw [deltaIndex_eq_replicate_one_of_isPerfect (isEvolutionAlgebra_colOfMatrix _)
    (isPerfect_exampleRMatrixA F), finrank_colOfMatrix, Fintype.card_fin]; rfl

/-- The `\delta`-index of `colOfMatrix (exampleRMatrixB F)` is `[1, 1]`. -/
theorem deltaIndex_exampleRMatrixB (F : Type*) [Field F] :
    deltaIndex F (colOfMatrix (exampleRMatrixB F)) = [1, 1] := by
  rw [deltaIndex_eq_replicate_one_of_isPerfect (isEvolutionAlgebra_colOfMatrix _)
    (isPerfect_exampleRMatrixB F), finrank_colOfMatrix, Fintype.card_fin]; rfl

private theorem mul_self_mem_span_of_isNaturalVector_exampleRA {F : Type*} [Field F]
    {u : colOfMatrix (exampleRMatrixA F)}
    (hu : IsNaturalVector F (colOfMatrix (exampleRMatrixA F)) u) :
    u * u ∈ Submodule.span F {u} := by
  rw [isNaturalVector_iff] at hu; rcases hu with ⟨s, b, hb, i, rfl⟩
  have := Module.Finite.finite_basis b; have := Fintype.ofFinite s
  have hcard : Fintype.card s = 2 := by
    rw [← Module.finrank_eq_card_basis b, finrank_colOfMatrix, Fintype.card_fin]
  have hex : ∃ j : s, j ≠ i := by
    by_contra hall; push Not at hall
    have hle := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
    omega
  obtain ⟨j, hji⟩ := hex
  have hcoord : ∀ k : Fin 2, b i k * b j k = 0 := fun k ↦ by
    have hk : (b i * b j) k = 0 := congrFun (hb i j hji.symm) k
    rw [colOfMatrix_mul_apply, Fin.sum_univ_two, exampleRMatrixA_apply,
      exampleRMatrixA_apply] at hk
    fin_cases k <;> simpa using hk
  have hzero : b i 0 = 0 ∨ b i 1 = 0 := by
    by_contra hboth; push Not at hboth
    refine b.ne_zero j (funext fun k ↦ ?_); fin_cases k
    · exact (mul_eq_zero.mp (hcoord 0)).resolve_left hboth.1
    · exact (mul_eq_zero.mp (hcoord 1)).resolve_left hboth.2
  rw [Submodule.mem_span_singleton]
  rcases hzero with h0 | h1
  · refine ⟨b i 1, funext fun k ↦ ?_⟩; change b i 1 * b i k = (b i * b i) k
    rw [colOfMatrix_mul_apply, Fin.sum_univ_two, exampleRMatrixA_apply, exampleRMatrixA_apply]
    fin_cases k <;> simp [h0]
  · refine ⟨b i 0, funext fun k ↦ ?_⟩; change b i 0 * b i k = (b i * b i) k
    rw [colOfMatrix_mul_apply, Fin.sum_univ_two, exampleRMatrixA_apply, exampleRMatrixA_apply]
    fin_cases k <;> simp [h1]

/-- Despite sharing `\delta`-index `[1, 1]`, `colOfMatrix (exampleRMatrixA F)` and
`colOfMatrix (exampleRMatrixB F)` are non-isomorphic over every field `F`. -/
theorem isEmpty_nonUnitalAlgEquiv_exampleR (F : Type*) [Field F] :
    IsEmpty (colOfMatrix (exampleRMatrixA F) ≃ₙₐ[F] colOfMatrix (exampleRMatrixB F)) := by
  refine ⟨fun φ ↦ ?_⟩
  let w := colStdBasis (exampleRMatrixB F) (0 : Fin 2)
  have hw := IsNaturalVector.of_basis (colStdBasis (exampleRMatrixB F))
    (isNaturalBasis_colStdBasis (exampleRMatrixB F)) (0 : Fin 2)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (mul_self_mem_span_of_isNaturalVector_exampleRA (hw.map φ.symm))
  have hφ := congrArg φ hc; rw [map_smul, map_mul, φ.apply_symm_apply] at hφ
  have hk1 := congrFun hφ 1
  change c * colStdBasis (exampleRMatrixB F) 0 1 =
    (colStdBasis (exampleRMatrixB F) 0 * colStdBasis (exampleRMatrixB F) 0) 1 at hk1
  rw [colStdBasis_mul_self_apply, colStdBasis_apply] at hk1; simp at hk1

end ExampleR

/-! ### 3. Direct-sum projections, adapted basis shape, and basis renormalization -/

section ProjectionsAndRenorm

/-- Canonical linear projection `A →ₗ[F] E i` onto the `i`-th summand of an internal direct sum
`hInt : DirectSum.IsInternal E`. -/
noncomputable def decompProj {F A : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E) (i : Fin r) :
    A →ₗ[F] E i :=
  (DirectSum.component F (Fin r) (fun k ↦ ↥(E k)) i).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt).symm.toLinearMap

theorem decompProj_def {F A : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E) (i : Fin r) :
    decompProj hInt i =
      (DirectSum.component F (Fin r) (fun k ↦ ↥(E k)) i).comp
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt).symm.toLinearMap := (rfl)

/-- Projecting an element `x ∈ E i` onto `E i` recovers `⟨x, hx⟩`. -/
@[simp, grind =] theorem decompProj_mem_self {F A : Type*} [Semiring F] [AddCommMonoid A]
    [Module F A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E)
    {i : Fin r} {x : A} (hx : x ∈ E i) : decompProj hInt i x = ⟨x, hx⟩ := by
  rw [decompProj_def, LinearMap.comp_apply]
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt
  have hsymm : e.symm x = DirectSum.lof F (Fin r) (fun k ↦ ↥(E k)) i ⟨x, hx⟩ :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of E i ⟨x, hx⟩).symm
  change DirectSum.component F (Fin r) (fun k ↦ ↥(E k)) i (e.symm x) = ⟨x, hx⟩
  rw [hsymm, DirectSum.component.lof_self]

/-- Projecting an element `x ∈ E j` onto `E i` for `j ≠ i` yields `0`. -/
theorem decompProj_mem_of_ne {F A : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E)
    {i j : Fin r} (hji : j ≠ i) {x : A} (hx : x ∈ E j) : decompProj hInt i x = 0 := by
  rw [decompProj_def, LinearMap.comp_apply]
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt
  have hsymm : e.symm x = DirectSum.lof F (Fin r) (fun k ↦ ↥(E k)) j ⟨x, hx⟩ :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of E j ⟨x, hx⟩).symm
  change DirectSum.component F (Fin r) (fun k ↦ ↥(E k)) i (e.symm x) = 0
  rw [hsymm, DirectSum.component.of, dite_eq_right_iff.mpr fun h ↦ (hji h).elim]

/-- Projecting the coercion of `x : E j` onto `E i` vanishes for `j ≠ i`. -/
@[simp, grind =] theorem decompProj_coe_of_ne {F A : Type*} [Semiring F] [AddCommMonoid A]
    [Module F A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E)
    {i j : Fin r} (hji : j ≠ i) (x : E j) : decompProj hInt i (x : A) = 0 :=
  decompProj_mem_of_ne hInt hji x.2

/-- Every vector `x : A` equals the sum of its projections `decompProj hInt i x` in `A`. -/
theorem sum_coe_decompProj {F A : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E) (x : A) :
    ∑ i : Fin r, (decompProj hInt i x : A) = x := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt
  have hx : e.symm x = ∑ i : Fin r, DirectSum.of (fun k ↦ ↥(E k)) i (e.symm x i) := by
    ext j; rw [DirectSum.sum_apply]; simp [DirectSum.of_apply]
  have happ := e.apply_symm_apply x; change DirectSum.coeLinearMap E (e.symm x) = x at happ
  rw [hx, map_sum] at happ
  exact (Finset.sum_congr rfl fun i _ ↦ (DirectSum.coeLinearMap_of E i (e.symm x i)).symm).trans
    happ

/-- Every natural vector in a non-degenerate evolution algebra belongs to a unique summand of any
standard extending evolution decomposition. -/
theorem existsUnique_mem_of_isStandardDecomp {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r : ℕ} {E : Fin r → Submodule F A} (hE : IsStandardDecomp F A E)
    {u : A} (hu : IsNaturalVector F A u) :
    ∃! i : Fin r, u ∈ E i := by
  classical
  obtain ⟨_, b₀, hb₀⟩ := EvolutionAlgebra.isEvolutionAlgebra_iff_exists_basis.mp hEvo
  have hu_nz : u ≠ 0 := hu.ne_zero
  have hu2 : u * u ≠ 0 := hu.mul_self_ne_zero hnd
  have hInt := hE.isInternal; have hcond := hE.conditions
  let c : Fin r → A := fun i ↦ (decompProj hInt i u : A)
  have hcu : ∀ i, c i ∈ E i := fun i ↦ (decompProj hInt i u).2
  have hsum_u : ∑ i : Fin r, c i = u := sum_coe_decompProj hInt u
  have hcomp_sq : ∀ i : Fin r, c i ≠ 0 →
      Submodule.span F {u * u} = NonAssocAlgebra.mulSubmodule F (E i) (E i) := fun i hci ↦ by
    have hnot_ann : c i ∉ NonAssocAlgebra.annihilator F A := by
      rw [(NonAssocAlgebra.isNonDegenerate_iff F A).mp hnd, Submodule.mem_bot]; exact hci
    rw [NonAssocAlgebra.mem_annihilator_iff] at hnot_ann; push Not at hnot_ann
    obtain ⟨y, hy⟩ := hnot_ann
    have hci_y : c i * y ≠ 0 := by by_cases h0 : c i * y = 0; exacts [hb₀.comm _ _ ▸ hy h0, h0]
    let cy : Fin r → A := fun j ↦ (decompProj hInt j y : A)
    have hcy : ∀ j, cy j ∈ E j := fun j ↦ (decompProj hInt j y).2
    have hmul_ci : c i * y = c i * cy i := by
      conv_lhs => rw [← sum_coe_decompProj hInt y]
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · intro j _ hji
        have hmem := NonAssocAlgebra.mul_mem_mulSubmodule (hcu i) (hcy j)
        rwa [hcond.mul_eq_bot i j hji.symm, Submodule.mem_bot] at hmem
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hmul_u : u * cy i = c i * cy i := by
      conv_lhs => rw [← hsum_u]
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · intro j _ hji
        have hmem := NonAssocAlgebra.mul_mem_mulSubmodule (hcu j) (hcy i)
        rwa [hcond.mul_eq_bot j i hji, Submodule.mem_bot] at hmem
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hnz : c i * cy i ≠ 0 := hmul_ci ▸ hci_y
    exact (eq_span_singleton_of_mem_of_finrank_eq_one (finrank_span_singleton hu2)
      (hmul_u ▸ hu.mul_mem_span_mul_self (cy i)) hnz).trans
      (eq_span_singleton_of_mem_of_finrank_eq_one (hcond.finrank_sq_eq_one i)
        (NonAssocAlgebra.mul_mem_mulSubmodule (hcu i) (hcy i)) hnz).symm
  have hex : ∃ i : Fin r, c i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hu_nz (hsum_u ▸ Finset.sum_eq_zero fun i _ ↦ hall i)
  obtain ⟨i, hci⟩ := hex
  have hunique_c : ∀ j : Fin r, j ≠ i → c j = 0 := fun j hji ↦ by
    by_contra hcj
    have heq_sq := (hcomp_sq i hci).symm.trans (hcomp_sq j hcj)
    have hdim := hcond.finrank_sq_sup_eq_two i j hji.symm
    rw [← heq_sq, sup_idem, hcond.finrank_sq_eq_one i] at hdim; omega
  have hui : u = c i := by
    rw [← hsum_u, Finset.sum_eq_single i]
    · intro j _ hji; exact hunique_c j hji
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  refine ⟨i, hui ▸ hcu i, fun j huj ↦ ?_⟩
  by_contra hji
  have hmem : u ∈ E j ⊓ E i := ⟨huj, hui ▸ hcu i⟩
  rw [(hInt.submodule_iSupIndep.pairwiseDisjoint hji).eq_bot, Submodule.mem_bot] at hmem
  exact hu_nz hmem

/-- Block-monomial shape of the change-of-basis matrix between two natural bases `b, b'` adapted
to standard extending evolution decompositions `E, E'` with matching block sizes `δ`: there exist
a block permutation `σ` with `E' k = E (σ k)` and a factorization
`b.toMatrix b' = Matrix.blockDiagonal' D * τ.permMatrix F` whose block columns represent natural
vectors of `A`. -/
theorem exists_blockDiagonal_mul_permMatrix_toMatrix {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r : ℕ} {δ : Fin r → ℕ} {E E' : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (hE' : IsStandardDecomp F A E')
    (b b' : Module.Basis (Σ k : Fin r, Fin (δ k)) F A)
    (hb' : EvolutionAlgebra.IsNaturalBasis b')
    (hadapt : ∀ k : Fin r, Submodule.span F (Set.range fun j : Fin (δ k) ↦ b ⟨k, j⟩) = E k)
    (hadapt' : ∀ k : Fin r, Submodule.span F (Set.range fun j : Fin (δ k) ↦ b' ⟨k, j⟩) = E' k) :
    ∃ (σ : Equiv.Perm (Fin r))
      (D : ∀ k : Fin r, Matrix (Fin (δ k)) (Fin (δ k)) F)
      (τ : Equiv.Perm (Σ k : Fin r, Fin (δ k))),
      (∀ k : Fin r, E' k = E (σ k)) ∧
      (∀ (k₁ k₂ : Fin r) (j₁ : Fin (δ k₁)) (j₂ : Fin (δ k₂)),
        k₁ ≠ σ k₂ → b.toMatrix b' ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ = 0) ∧
      b.toMatrix b' = Matrix.blockDiagonal' D * τ.permMatrix F ∧
      (∀ (k : Fin r) (j : Fin (δ k)),
        IsNaturalVector F A (∑ i : Fin (δ k), D k i j • b ⟨k, i⟩)) := by
  obtain ⟨σ, hσ⟩ := isStandardDecomp_unique hEvo hnd hE' hE
  have hfin_E : ∀ k : Fin r, Module.finrank F (E k) = δ k := fun k ↦ by
    rw [← hadapt k]
    have hli : LinearIndependent F (fun j : Fin (δ k) ↦ b ⟨k, j⟩) :=
      b.linearIndependent.comp (fun j ↦ ⟨k, j⟩) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfin_E' : ∀ k : Fin r, Module.finrank F (E' k) = δ k := fun k ↦ by
    rw [← hadapt' k]
    have hli : LinearIndependent F (fun j : Fin (δ k) ↦ b' ⟨k, j⟩) :=
      b'.linearIndependent.comp (fun j ↦ ⟨k, j⟩) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hδ : ∀ k : Fin r, δ k = δ (σ k) := fun k ↦ by rw [← hfin_E' k, hσ k, hfin_E (σ k)]
  have hδ_symm : ∀ k : Fin r, δ k = δ (σ.symm k) := fun k ↦ by
    have hk := hδ (σ.symm k); rw [σ.apply_symm_apply] at hk; exact hk.symm
  have hzero : ∀ (k₁ k₂ : Fin r) (j₁ : Fin (δ k₁)) (j₂ : Fin (δ k₂)),
      k₁ ≠ σ k₂ → b.toMatrix b' ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ = 0 := by
    intro k₁ k₂ j₁ j₂ hne
    have hmem' : b' ⟨k₂, j₂⟩ ∈ E (σ k₂) := hσ k₂ ▸ hadapt' k₂ ▸ Submodule.subset_span ⟨j₂, rfl⟩
    have hsupp : (EvolutionAlgebra.support b (b' ⟨k₂, j₂⟩) : Set (Σ k : Fin r, Fin (δ k))) ⊆
        Set.range (fun j : Fin (δ (σ k₂)) ↦ (⟨σ k₂, j⟩ : Σ k : Fin r, Fin (δ k))) := by
      have himg : b '' Set.range (fun j : Fin (δ (σ k₂)) ↦ (⟨σ k₂, j⟩ : Σ k, Fin (δ k))) =
          Set.range (fun j : Fin (δ (σ k₂)) ↦ b ⟨σ k₂, j⟩) := by ext x; simp
      rw [← EvolutionAlgebra.mem_span_image_iff_support_subset, himg, hadapt (σ k₂)]
      exact hmem'
    rw [Module.Basis.toMatrix_apply]; by_contra hnz
    obtain ⟨j, hj⟩ := hsupp ((EvolutionAlgebra.mem_support_iff).mpr hnz)
    exact hne (Sigma.mk.inj hj).1.symm
  let τ : Equiv.Perm (Σ k : Fin r, Fin (δ k)) :=
    { toFun := fun p ↦ ⟨σ.symm p.1, Fin.cast (hδ_symm p.1) p.2⟩
      invFun := fun p ↦ ⟨σ p.1, Fin.cast (hδ p.1) p.2⟩
      left_inv := fun ⟨k, _⟩ ↦ by
        refine Sigma.ext (σ.apply_symm_apply k) ?_; simp [Fin.heq_ext_iff]
      right_inv := fun ⟨k, _⟩ ↦ by
        refine Sigma.ext (σ.symm_apply_apply k) ?_; simp [Fin.heq_ext_iff] }
  let D : ∀ k : Fin r, Matrix (Fin (δ k)) (Fin (δ k)) F := fun k ↦
    Matrix.of fun j₁ j₂ ↦ b.toMatrix b' ⟨k, j₁⟩ (τ ⟨k, j₂⟩)
  have hmat : b.toMatrix b' = Matrix.blockDiagonal' D * τ.permMatrix F := by
    ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
    rw [Matrix.mul_apply, Fintype.sum_eq_single (τ.symm ⟨k₂, j₂⟩)]
    · have hperm1 : (τ.permMatrix F) (τ.symm ⟨k₂, j₂⟩) ⟨k₂, j₂⟩ = 1 := by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix]
      rw [hperm1, mul_one]
      change b.toMatrix b' ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ =
        Matrix.blockDiagonal' D ⟨k₁, j₁⟩ ⟨σ k₂, Fin.cast (hδ k₂) j₂⟩
      by_cases hk : k₁ = σ k₂
      · subst hk; rw [Matrix.blockDiagonal'_apply_eq]
        change b.toMatrix b' ⟨σ k₂, j₁⟩ ⟨k₂, j₂⟩ =
          b.toMatrix b' ⟨σ k₂, j₁⟩ (τ ⟨σ k₂, Fin.cast (hδ k₂) j₂⟩)
        rw [show τ ⟨σ k₂, Fin.cast (hδ k₂) j₂⟩ = ⟨k₂, j₂⟩ from τ.apply_symm_apply ⟨k₂, j₂⟩]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk]; exact hzero k₁ k₂ j₁ j₂ hk
    · intro p hp
      have hne_tp : τ p ≠ ⟨k₂, j₂⟩ := fun h ↦ hp (τ.eq_symm_apply.mpr h)
      have hperm0 : (τ.permMatrix F) p ⟨k₂, j₂⟩ = 0 := by
        rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
        exact ite_eq_right_iff.mpr fun h ↦ (hne_tp (Option.some.inj (Option.mem_def.mp h))).elim
      rw [hperm0, mul_zero]
  refine ⟨σ, D, τ, hσ, hzero, hmat, fun k j ↦ ?_⟩
  have hvec : ∑ i : Fin (δ k), D k i j • b ⟨k, i⟩ = b' (τ ⟨k, j⟩) := by
    rw [(b.sum_toMatrix_smul_self b' (τ ⟨k, j⟩)).symm, ← Finset.univ_sigma_univ, Finset.sum_sigma,
      Fintype.sum_eq_single k]
    · rfl
    · intro k' hk'; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hk_ne : k' ≠ σ (σ.symm k) := by rwa [σ.apply_symm_apply]
      have hz : b.toMatrix b' ⟨k', i⟩ (τ ⟨k, j⟩) = 0 :=
        hzero k' (σ.symm k) i (Fin.cast (hδ_symm k) j) hk_ne
      change b.toMatrix b' ⟨k', i⟩ (τ ⟨k, j⟩) • b ⟨k', i⟩ = 0; rw [hz, zero_smul]
  rw [hvec]; exact IsNaturalVector.of_basis b' hb' (τ ⟨k, j⟩)

private theorem exists_extending_finBasis {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [FiniteDimensional F A] {W : Submodule F A}
    (hExt : IsExtendingEvolutionSubspace F A W) :
    ∃ bW : Module.Basis (Fin (Module.finrank F W)) F W,
      (∀ j, IsNaturalVector F A (bW j : A)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → (bW j₁ : A) * (bW j₂ : A) = 0) := by
  classical
  obtain ⟨S, hS⟩ := (isExtendingEvolutionSubspace_iff W).mp hExt
  rw [isExtendingNaturalBasis_iff] at hS; rcases hS with ⟨hNat, rfl⟩
  let v : S → ↥(Submodule.span F S) := fun x ↦ ⟨x.1, Submodule.subset_span x.2⟩
  have hli : LinearIndependent F v :=
    LinearIndependent.of_comp (Submodule.span F S).subtype (((isNaturalSet_iff S).mp hNat).1)
  have htop : ⊤ ≤ Submodule.span F (Set.range v) := fun y _ ↦ by
    have hmap : (Submodule.span F (Set.range v)).map (Submodule.span F S).subtype =
        Submodule.span F S := by
      rw [Submodule.map_span]; congr 1; ext z; simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ hx ▸ x.2,
        fun hz ↦ ⟨⟨z, Submodule.subset_span hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩⟩
    have hy : (y : A) ∈ (Submodule.span F (Set.range v)).map (Submodule.span F S).subtype := by
      rw [hmap]; exact y.2
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hy
    exact (Subtype.ext hweq : w = y) ▸ hw
  let b₀ : Module.Basis S F ↥(Submodule.span F S) := Module.Basis.mk hli htop
  have := Module.Finite.finite_basis b₀; have := Fintype.ofFinite S
  let e : S ≃ Fin (Module.finrank F ↥(Submodule.span F S)) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b₀])
  let bW := b₀.reindex e
  refine ⟨bW, fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
  · have hbj : (bW j : A) = (e.symm j).1 := by simp [bW, b₀, v]
    rw [hbj]; exact hNat.isNaturalVector_of_mem (e.symm j).2
  · have hbj1 : (bW j₁ : A) = (e.symm j₁).1 := by simp [bW, b₀, v]
    have hbj2 : (bW j₂ : A) = (e.symm j₂).1 := by simp [bW, b₀, v]
    rw [hbj1, hbj2]
    exact hNat.mul_eq_zero_of_ne (e.symm j₁).2 (e.symm j₂).2 fun h ↦
      hj (e.symm.injective (Subtype.ext h))

private theorem exists_adapted_naturalBasis {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [FiniteDimensional F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) :
    ∃ b : Module.Basis (Σ k : Fin r, Fin (Module.finrank F (E k))) F A,
      EvolutionAlgebra.IsNaturalBasis b ∧
      ∀ k : Fin r, Submodule.span F (Set.range fun j ↦ b ⟨k, j⟩) = E k := by
  have hInt := hE.isInternal; have hcond := hE.conditions
  choose bSub _ hbOrtho using fun k ↦ exists_extending_finBasis (hcond.isExtending k)
  let v : (Σ k : Fin r, Fin (Module.finrank F (E k))) → A := fun p ↦ (bSub p.1 p.2 : A)
  have hspan_k : ∀ k : Fin r, Submodule.span F (Set.range fun j ↦ v ⟨k, j⟩) = E k := fun k ↦ by
    have hrange : Set.range (fun j ↦ v ⟨k, j⟩) = (E k).subtype '' Set.range (bSub k) := by
      ext x; simp [v]
    rw [hrange, ← Submodule.map_span, (bSub k).span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]; intro g hg ⟨k₀, j₀⟩
    have hproj := congrArg (decompProj hInt k₀) hg
    rw [map_zero, ← Finset.univ_sigma_univ, Finset.sum_sigma, map_sum,
      Fintype.sum_eq_single k₀] at hproj
    · have hsum_k₀ : decompProj hInt k₀
          (∑ j : Fin (Module.finrank F (E k₀)), g ⟨k₀, j⟩ • (bSub k₀ j : A)) =
          ∑ j : Fin (Module.finrank F (E k₀)), g ⟨k₀, j⟩ • bSub k₀ j := by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, decompProj_mem_self hInt (bSub k₀ j).2]
      rw [hsum_k₀] at hproj
      exact Fintype.linearIndependent_iff.mp (bSub k₀).linearIndependent
        (fun j ↦ g ⟨k₀, j⟩) hproj j₀
    · intro k hk; rw [map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, decompProj_coe_of_ne hInt hk (bSub k j), smul_zero]
  have htop : ⊤ ≤ Submodule.span F (Set.range v) := by
    rw [← hInt.submodule_iSup_eq_top]
    exact iSup_le fun k ↦ hspan_k k ▸ Submodule.span_mono fun _ ⟨j, hj⟩ ↦ ⟨⟨k, j⟩, hj⟩
  let b := Module.Basis.mk hli htop
  have hb_apply : ∀ p, b p = v p := Module.Basis.mk_apply hli htop
  refine ⟨b, fun ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hp ↦ ?_, fun k ↦ ?_⟩
  · rw [hb_apply, hb_apply]; by_cases hk : k₁ = k₂
    · subst hk; exact hbOrtho k₁ j₁ j₂ fun hj ↦ hp (congrArg (Sigma.mk k₁) hj)
    · have hmem := NonAssocAlgebra.mul_mem_mulSubmodule (bSub k₁ j₁).2 (bSub k₂ j₂).2
      rwa [hcond.mul_eq_bot k₁ k₂ hk, Submodule.mem_bot] at hmem
  · simp_rw [hb_apply]; exact hspan_k k

/-- Over an algebraically closed field `F`, any finite-dimensional non-degenerate evolution
algebra `A` with standard decomposition `E` admits an adapted natural basis `b` and nonzero
vectors `v : Fin r → A` such that `b ⟨k, j⟩ * b ⟨k, j⟩ = v k` is constant along each block `k`
(giving repeated-column blocks in `colStructureMatrix b`) and `dim(span {v k₁, v k₂}) = 2` for
`k₁ ≠ k₂`. -/
theorem exists_blockRepeated_naturalBasis {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r : ℕ} {E : Fin r → Submodule F A} (hE : IsStandardDecomp F A E) :
    ∃ (b : Module.Basis (Σ k : Fin r, Fin (Module.finrank F (E k))) F A) (v : Fin r → A),
      EvolutionAlgebra.IsNaturalBasis b ∧ (∀ k : Fin r, v k ≠ 0) ∧
      (∀ k : Fin r, Submodule.span F (Set.range fun j ↦ b ⟨k, j⟩) = E k) ∧
      (∀ (k : Fin r) (j : Fin (Module.finrank F (E k))), b ⟨k, j⟩ * b ⟨k, j⟩ = v k) ∧
      (∀ (p : Σ k : Fin r, Fin (Module.finrank F (E k))) (k : Fin r)
        (j : Fin (Module.finrank F (E k))), colStructureMatrix b p ⟨k, j⟩ = b.repr (v k) p) ∧
      (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Module.finrank F (Submodule.span F {v k₁, v k₂}) = 2) := by
  obtain ⟨b₀, hb₀, hadapt₀⟩ := exists_adapted_naturalBasis hE
  have hδ_pos := finrank_pos_of_isStandardDecomp hE
  have hsq_nz := (EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero b₀ hb₀).mp hnd
  let j₀ : ∀ k : Fin r, Fin (Module.finrank F (E k)) := fun k ↦ ⟨0, hδ_pos k⟩
  let v : Fin r → A := fun k ↦ b₀ ⟨k, j₀ k⟩ * b₀ ⟨k, j₀ k⟩
  have hv_nz : ∀ k : Fin r, v k ≠ 0 := fun k ↦ hsq_nz ⟨k, j₀ k⟩
  have hcond := hE.conditions
  have hmul_eq_span : ∀ k : Fin r,
      NonAssocAlgebra.mulSubmodule F (E k) (E k) = Submodule.span F {v k} := fun k ↦
    eq_span_singleton_of_mem_of_finrank_eq_one (hcond.finrank_sq_eq_one k)
      (NonAssocAlgebra.mul_mem_mulSubmodule (hadapt₀ k ▸ Submodule.subset_span ⟨j₀ k, rfl⟩)
        (hadapt₀ k ▸ Submodule.subset_span ⟨j₀ k, rfl⟩)) (hv_nz k)
  have hex_scale : ∀ (k : Fin r) (j : Fin (Module.finrank F (E k))),
      ∃ s : F, s ≠ 0 ∧ b₀ ⟨k, j⟩ * b₀ ⟨k, j⟩ = (s * s) • v k := fun k j ↦ by
    have hmem_b : b₀ ⟨k, j⟩ ∈ E k := hadapt₀ k ▸ Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hmul_eq_span k ▸ NonAssocAlgebra.mul_mem_mulSubmodule hmem_b hmem_b)
    have hc_nz : c ≠ 0 := fun hc0 ↦ hsq_nz ⟨k, j⟩ (by rw [← hc, hc0, zero_smul])
    obtain ⟨s, rfl⟩ := IsAlgClosed.isSquare c
    exact ⟨s, fun hs0 ↦ hc_nz (by rw [hs0, mul_zero]), hc.symm⟩
  choose s hs_nz hs_sq using hex_scale
  let u : (Σ k : Fin r, Fin (Module.finrank F (E k))) → Fˣ :=
    fun p ↦ Units.mk0 (s p.1 p.2)⁻¹ (inv_ne_zero (hs_nz p.1 p.2))
  let b := b₀.unitsSMul u
  have hb_nat : EvolutionAlgebra.IsNaturalBasis b := fun p₁ p₂ hp ↦ by
    simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def, smul_mul_assoc, mul_smul_comm,
      hb₀ p₁ p₂ hp, smul_zero]
  have hb_sq : ∀ (k : Fin r) (j : Fin (Module.finrank F (E k))),
      b ⟨k, j⟩ * b ⟨k, j⟩ = v k := fun k j ↦ by
    simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def, u, Units.val_mk0]
    rw [smul_mul_assoc, mul_smul_comm, hs_sq k j, smul_smul, smul_smul]
    have h1 : (s k j)⁻¹ * (s k j)⁻¹ * (s k j * s k j) = 1 := by field_simp [hs_nz k j]
    rw [h1, one_smul]
  refine ⟨b, v, hb_nat, hv_nz, fun k ↦ ?_, hb_sq, fun p k j ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
  · refine Eq.trans (le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr ?_)) (hadapt₀ k)
    · rintro _ ⟨j, rfl⟩; simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩; dsimp only
      have heq : b₀ ⟨k, j⟩ = s k j • b ⟨k, j⟩ := by
        simp [b, Module.Basis.unitsSMul_apply, Units.smul_def, u, smul_smul, hs_nz k j]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [colStructureMatrix_apply, hb_sq]
  · rw [← Set.singleton_union, Submodule.span_union, ← hmul_eq_span k₁, ← hmul_eq_span k₂]
    exact hcond.finrank_sq_sup_eq_two k₁ k₂ hk

end ProjectionsAndRenorm

/-! ### 4. Associated evolution algebras -/

section AssociatedAlgebras

/-- The algebra `A_i` associated to the `i`-th summand `E i` of an internal direct sum
`hInt : DirectSum.IsInternal E`, with underlying `F`-module `E i` and product
`x *_{A_i} y = decompProj hInt i (x *_A y)`. -/
@[expose] def AssocAlg {F A : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    {r : ℕ} {E : Fin r → Submodule F A} (_hInt : DirectSum.IsInternal E) (i : Fin r) : Type _ :=
  ↥(E i)

/-- Additive commutative monoid structure on `AssocAlg hInt i`. -/
noncomputable instance instAddCommMonoidAssocAlg {F A : Type*} [Semiring F] [AddCommMonoid A]
    [Module F A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E)
    (i : Fin r) : AddCommMonoid (AssocAlg hInt i) := inferInstanceAs (AddCommMonoid ↥(E i))

/-- Additive commutative group structure on `AssocAlg hInt i`. -/
noncomputable instance instAddCommGroupAssocAlg {F A : Type*} [Ring F] [AddCommGroup A]
    [Module F A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E)
    (i : Fin r) : AddCommGroup (AssocAlg hInt i) := inferInstanceAs (AddCommGroup ↥(E i))

/-- `F`-module structure on `AssocAlg hInt i`. -/
noncomputable instance instModuleAssocAlg {F A : Type*} [Semiring F] [AddCommMonoid A]
    [Module F A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E)
    (i : Fin r) : Module F (AssocAlg hInt i) := inferInstanceAs (Module F ↥(E i))

/-- Finite-dimensionality of `AssocAlg hInt i` inherited from `A`. -/
instance instFiniteDimensionalAssocAlg {F A : Type*} [DivisionRing F] [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hInt : DirectSum.IsInternal E) (i : Fin r) : FiniteDimensional F (AssocAlg hInt i) :=
  inferInstanceAs (FiniteDimensional F ↥(E i))

/-- Canonical `F`-linear equivalence identifying `AssocAlg hInt i` with the submodule `E i`. -/
noncomputable def assocAlgLinearEquiv {F A : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E) (i : Fin r) :
    AssocAlg hInt i ≃ₗ[F] E i := LinearEquiv.refl F ↥(E i)

/-- Projected multiplication `x *_{A_i} y = decompProj hInt i (x * y)` on `AssocAlg hInt i`. -/
noncomputable instance instMulAssocAlg {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E)
    (i : Fin r) : Mul (AssocAlg hInt i) where
  mul x y := (assocAlgLinearEquiv hInt i).symm
    (decompProj hInt i ((assocAlgLinearEquiv hInt i x : A) * (assocAlgLinearEquiv hInt i y : A)))

/-- Evaluation of multiplication in `AssocAlg hInt i` via `assocAlgLinearEquiv` and
`decompProj`. -/
@[simp, grind =] theorem assocAlgLinearEquiv_mul {F A : Type*} [Semiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hInt : DirectSum.IsInternal E) (i : Fin r) (x y : AssocAlg hInt i) :
    assocAlgLinearEquiv hInt i (x * y) =
      decompProj hInt i
        ((assocAlgLinearEquiv hInt i x : A) * (assocAlgLinearEquiv hInt i y : A)) := (rfl)

/-- Non-unital non-associative ring structure on `AssocAlg hInt i`. -/
noncomputable instance instNonUnitalNonAssocRingAssocAlg {F A : Type*} [Ring F]
    [NonUnitalNonAssocRing A] [Module F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hInt : DirectSum.IsInternal E) (i : Fin r) : NonUnitalNonAssocRing (AssocAlg hInt i) where
  left_distrib x y z := (assocAlgLinearEquiv hInt i).injective <| by simp [mul_add]
  right_distrib x y z := (assocAlgLinearEquiv hInt i).injective <| by simp [add_mul]
  zero_mul x := (assocAlgLinearEquiv hInt i).injective <| by simp
  mul_zero x := (assocAlgLinearEquiv hInt i).injective <| by simp

/-- Left scalar-multiplication compatibility on `AssocAlg hInt i`. -/
instance instIsScalarTowerAssocAlg {F A : Type*} [Ring F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E)
    (i : Fin r) : IsScalarTower F (AssocAlg hInt i) (AssocAlg hInt i) where
  smul_assoc c x y := (assocAlgLinearEquiv hInt i).injective <| by simp [smul_mul_assoc]

/-- Right scalar-multiplication commutativity on `AssocAlg hInt i`. -/
instance instSMulCommClassAssocAlg {F A : Type*} [Ring F] [NonUnitalNonAssocRing A] [Module F A]
    [SMulCommClass F A A] {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E)
    (i : Fin r) : SMulCommClass F (AssocAlg hInt i) (AssocAlg hInt i) where
  smul_comm c x y := (assocAlgLinearEquiv hInt i).injective <| by simp [mul_smul_comm]

/-- The `F`-dimension of `AssocAlg hInt i` equals `Module.finrank F (E i)`. -/
theorem finrank_assocAlg {F A : Type*} [Ring F] [AddCommGroup A] [Module F A]
    {r : ℕ} {E : Fin r → Submodule F A} (hInt : DirectSum.IsInternal E) (i : Fin r) :
    Module.finrank F (AssocAlg hInt i) = Module.finrank F (E i) :=
  (assocAlgLinearEquiv hInt i).finrank_eq

/-- Any algebra isomorphism `φ : A ≃ₙₐ[F] A'` carrying a direct-sum decomposition `E` onto `E'`
along `σ : Fin r ≃ Fin s` restricts to non-unital algebra isomorphisms
`AssocAlg hInt i ≃ₙₐ[F] AssocAlg hInt' (σ i)`. -/
noncomputable def assocAlgEquivOfMap {F A A' : Type*} [Ring F]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing A'] [Module F A] [Module F A']
    {r s : ℕ} {E : Fin r → Submodule F A} {E' : Fin s → Submodule F A'}
    (hInt : DirectSum.IsInternal E) (hInt' : DirectSum.IsInternal E')
    (φ : A ≃ₙₐ[F] A') (σ : Fin r ≃ Fin s)
    (hmap : ∀ k : Fin r, (E k).map (NonAssocAlgebra.toLinearEquiv φ).toLinearMap = E' (σ k))
    (i : Fin r) : AssocAlg hInt i ≃ₙₐ[F] AssocAlg hInt' (σ i) := by
  let eSub : ↥(E i) ≃ₗ[F] ↥(E' (σ i)) :=
    ((NonAssocAlgebra.toLinearEquiv φ).submoduleMap (E i)).trans (LinearEquiv.ofEq _ _ (hmap i))
  let eLin : AssocAlg hInt i ≃ₗ[F] AssocAlg hInt' (σ i) :=
    (assocAlgLinearEquiv hInt i).trans (eSub.trans (assocAlgLinearEquiv hInt' (σ i)).symm)
  have hproj : ∀ z : A, eSub (decompProj hInt i z) = decompProj hInt' (σ i) (φ z) := fun z ↦ by
    conv_rhs => rw [← sum_coe_decompProj hInt z]
    rw [map_sum, map_sum, Finset.sum_eq_single i]
    · have hmem' : φ (decompProj hInt i z : A) ∈ E' (σ i) :=
        hmap i ▸ ⟨(decompProj hInt i z : A), (decompProj hInt i z).2, rfl⟩
      rw [decompProj_mem_self hInt' hmem']; rfl
    · intro k _ hki; exact decompProj_mem_of_ne hInt' (σ.injective.ne hki)
        (hmap k ▸ ⟨(decompProj hInt k z : A), (decompProj hInt k z).2, rfl⟩)
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  refine { eLin with map_mul' := fun x y ↦ (assocAlgLinearEquiv hInt' (σ i)).injective ?_ }
  simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe, eLin,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, assocAlgLinearEquiv_mul]
  have heSub_coe : ∀ u : ↥(E i), (eSub u : A') = φ (u : A) := fun _ ↦ rfl
  rw [heSub_coe, heSub_coe, ← map_mul φ]; exact hproj _

/-- Uniqueness up to permutation of the standard sequence of associated algebras for isomorphic
non-degenerate evolution algebras. -/
theorem exists_perm_assocAlgEquiv {F A A' : Type*} [Field F]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing A'] [Module F A] [Module F A']
    [IsScalarTower F A A] [SMulCommClass F A A] [IsScalarTower F A' A'] [SMulCommClass F A' A']
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r s : ℕ} {E : Fin r → Submodule F A} {E' : Fin s → Submodule F A'}
    (hE : IsStandardDecomp F A E) (hE' : IsStandardDecomp F A' E') (φ : A ≃ₙₐ[F] A') :
    ∃ σ : Fin r ≃ Fin s,
      ∀ i : Fin r, Nonempty (AssocAlg hE.isInternal i ≃ₙₐ[F] AssocAlg hE'.isInternal (σ i)) := by
  obtain ⟨_, σ, hσ⟩ := exists_perm_map_eq_of_isStandardDecomp hEvo hnd hE hE' φ
  exact ⟨σ, fun i ↦ ⟨assocAlgEquivOfMap hE.isInternal hE'.isInternal φ σ hσ i⟩⟩

private theorem squareSubmodule_assocAlg_eq_range {F A : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [Module F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hInt : DirectSum.IsInternal E) (i : Fin r) :
    NonAssocAlgebra.squareSubmodule F (AssocAlg hInt i) = LinearMap.range
      ((assocAlgLinearEquiv hInt i).symm.toLinearMap ∘ₗ decompProj hInt i ∘ₗ
        (NonAssocAlgebra.mulSubmodule F (E i) (E i)).subtype) := by
  apply le_antisymm
  · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]; intro x _ y _
    refine ⟨⟨(assocAlgLinearEquiv hInt i x : A) * (assocAlgLinearEquiv hInt i y : A),
      NonAssocAlgebra.mul_mem_mulSubmodule (assocAlgLinearEquiv hInt i x).2
        (assocAlgLinearEquiv hInt i y).2⟩, (assocAlgLinearEquiv hInt i).injective (by simp)⟩
  · rintro _ ⟨⟨z, hz⟩, rfl⟩
    change (assocAlgLinearEquiv hInt i).symm (decompProj hInt i z) ∈
      NonAssocAlgebra.squareSubmodule F (AssocAlg hInt i)
    rw [NonAssocAlgebra.mulSubmodule_def] at hz
    refine Submodule.span_induction ?_ (by rw [map_zero, map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, map_add]; exact Submodule.add_mem _ hu hv)
      (fun c _ _ hu ↦ by rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hu) hz
    rintro _ ⟨x, hx, y, hy, rfl⟩
    let x' : AssocAlg hInt i := (assocAlgLinearEquiv hInt i).symm ⟨x, hx⟩
    let y' : AssocAlg hInt i := (assocAlgLinearEquiv hInt i).symm ⟨y, hy⟩
    rw [show (assocAlgLinearEquiv hInt i).symm (decompProj hInt i (x * y)) = x' * y' from
      (assocAlgLinearEquiv hInt i).injective (by simp [x', y'])]
    exact NonAssocAlgebra.mul_mem_squareSubmodule x' y'

/-- Every associated algebra `AssocAlg hE.isInternal i` of a standard decomposition `E` is an
evolution algebra. -/
theorem isEvolutionAlgebra_assocAlg {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [FiniteDimensional F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (i : Fin r) :
    EvolutionAlgebra.IsEvolutionAlgebra F (AssocAlg hE.isInternal i) := by
  obtain ⟨bW, _, hbOrtho⟩ := exists_extending_finBasis (hE.conditions.isExtending i)
  exact EvolutionAlgebra.IsEvolutionAlgebra.of_basis
    (bW.map (assocAlgLinearEquiv hE.isInternal i).symm) fun j₁ j₂ hj ↦
      (assocAlgLinearEquiv hE.isInternal i).injective (by simp [hbOrtho j₁ j₂ hj])

/-- The square submodule of every associated algebra `AssocAlg hE.isInternal i` has dimension at
most `1`. -/
theorem finrank_squareSubmodule_assocAlg_le_one {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (i : Fin r) :
    Module.finrank F (NonAssocAlgebra.squareSubmodule F (AssocAlg hE.isInternal i)) ≤ 1 := by
  have hsq1 := hE.conditions.finrank_sq_eq_one i
  have : FiniteDimensional F ↥(NonAssocAlgebra.mulSubmodule F (E i) (E i)) :=
    Module.finite_of_finrank_pos (by omega)
  rw [squareSubmodule_assocAlg_eq_range hE.isInternal i]
  exact (LinearMap.finrank_range_le _).trans hsq1.le

/-- In any basis `b_i` of `AssocAlg hE.isInternal i` (in particular any natural basis), all
columns of `colStructureMatrix b_i` are scalar multiples of a single vector `w`. -/
theorem exists_col_proportional_assocAlg {ι F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (i : Fin r)
    (b_i : Module.Basis ι F (AssocAlg hE.isInternal i)) :
    ∃ w : ι → F, ∀ j : ι, ∃ c : F, (fun k : ι ↦ colStructureMatrix b_i k j) = c • w := by
  obtain ⟨u₀, hu₀⟩ := finrank_eq_one_iff'.mp (hE.conditions.finrank_sq_eq_one i)
  let L := (assocAlgLinearEquiv hE.isInternal i).symm.toLinearMap ∘ₗ
    decompProj hE.isInternal i ∘ₗ (NonAssocAlgebra.mulSubmodule F (E i) (E i)).subtype
  refine ⟨fun k ↦ b_i.repr (L u₀) k, fun j ↦ ?_⟩
  have hmem : b_i j * b_i j ∈ LinearMap.range L := by
    rw [← squareSubmodule_assocAlg_eq_range hE.isInternal i]
    exact NonAssocAlgebra.mul_mem_squareSubmodule (b_i j) (b_i j)
  obtain ⟨z, hz⟩ := hmem; obtain ⟨c, rfl⟩ := hu₀.2 z; refine ⟨c, funext fun k ↦ ?_⟩
  rw [colStructureMatrix_apply, ← hz, map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply]

/-- Every associated algebra `AssocAlg hE.isInternal i` of a finite-dimensional non-degenerate
evolution algebra `A` is either isomorphic to the zero-product algebra
`matZeroAlg F (finrank F (E i))` or a non-degenerate evolution algebra with one-dimensional
square submodule. -/
theorem assocAlg_zero_or_isNonDegenerate {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r : ℕ} {E : Fin r → Submodule F A} (hE : IsStandardDecomp F A E) (i : Fin r) :
    Nonempty (AssocAlg hE.isInternal i ≃ₙₐ[F] matZeroAlg F (Module.finrank F (E i))) ∨
      (NonAssocAlgebra.IsNonDegenerate F (AssocAlg hE.isInternal i) ∧
        Module.finrank F (NonAssocAlgebra.squareSubmodule F (AssocAlg hE.isInternal i)) = 1) := by
  have hn_pos := finrank_pos_of_isStandardDecomp hE i
  obtain ⟨bW, hbNat, hbOrtho⟩ := exists_extending_finBasis (hE.conditions.isExtending i)
  let n_i := Module.finrank F (E i); let j₀ : Fin n_i := ⟨0, hn_pos⟩
  let b_i := bW.map (assocAlgLinearEquiv hE.isInternal i).symm
  have hb_i : EvolutionAlgebra.IsNaturalBasis b_i := fun j₁ j₂ hj ↦
    (assocAlgLinearEquiv hE.isInternal i).injective (by simp [b_i, hbOrtho j₁ j₂ hj])
  let u₀ : A := (bW j₀ : A) * (bW j₀ : A)
  have hspan_u₀ : NonAssocAlgebra.mulSubmodule F (E i) (E i) = Submodule.span F {u₀} :=
    eq_span_singleton_of_mem_of_finrank_eq_one (hE.conditions.finrank_sq_eq_one i)
      (NonAssocAlgebra.mul_mem_mulSubmodule (bW j₀).2 (bW j₀).2) ((hbNat j₀).mul_self_ne_zero hnd)
  let w₀ := (assocAlgLinearEquiv hE.isInternal i).symm (decompProj hE.isInternal i u₀)
  have hprop : ∀ j : Fin n_i, ∃ c : F, c ≠ 0 ∧ b_i j * b_i j = c • w₀ := fun j ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan_u₀ ▸ NonAssocAlgebra.mul_mem_mulSubmodule (bW j).2 (bW j).2)
    refine ⟨c, fun hc0 ↦ (hbNat j).mul_self_ne_zero hnd (by rw [← hc, hc0, zero_smul]),
      (assocAlgLinearEquiv hE.isInternal i).injective (by simp [b_i, w₀, ← hc])⟩
  by_cases hw₀ : w₀ = 0
  · left
    have hmul0 : ∀ x y : AssocAlg hE.isInternal i, x * y = 0 := fun x y ↦ by
      rw [hb_i.mul_eq_sum_support x y]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      obtain ⟨c, _, hj⟩ := hprop j; rw [hj, hw₀, smul_zero, smul_zero]
    let eLin : AssocAlg hE.isInternal i ≃ₗ[F] matZeroAlg F n_i :=
      b_i.equivFun.trans (EvolutionAlgebra.ofMatrixEquiv (zeroAlgMatrix F n_i).transpose).symm
    exact ⟨{ eLin with map_mul' := fun x y ↦ by simp [hmul0 x y] }⟩
  · right
    have hnd_i : NonAssocAlgebra.IsNonDegenerate F (AssocAlg hE.isInternal i) := by
      rw [EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero b_i hb_i]; intro j
      obtain ⟨c, hc, hj⟩ := hprop j; rw [hj]; exact smul_ne_zero hc hw₀
    obtain ⟨c, hc, hj₀⟩ := hprop j₀
    have hw_mem : w₀ ∈ NonAssocAlgebra.squareSubmodule F (AssocAlg hE.isInternal i) := by
      have hsmul := Submodule.smul_mem _ c⁻¹
        (NonAssocAlgebra.mul_mem_squareSubmodule (R := F) (b_i j₀) (b_i j₀))
      rwa [hj₀, inv_smul_smul₀ hc] at hsmul
    have hpos_sq : 0 < Module.finrank F
        (NonAssocAlgebra.squareSubmodule F (AssocAlg hE.isInternal i)) :=
      Nat.pos_of_ne_zero fun h0 ↦
        hw₀ ((Submodule.mem_bot F).mp (Submodule.finrank_eq_zero.mp h0 ▸ hw_mem))
    have hle := finrank_squareSubmodule_assocAlg_le_one hE i; exact ⟨hnd_i, by omega⟩

/-- Every finite-dimensional non-degenerate evolution algebra `A` with `dim(A²) = 1` has
`\delta(A) = [finrank F A]`. -/
theorem deltaIndex_eq_singleton_of_finrank_squareSubmodule_eq_one {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hsq : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1) :
    deltaIndex F A = [Module.finrank F A] := by
  let E : Fin 1 → Submodule F A := fun _ ↦ ⊤
  have hInt : DirectSum.IsInternal E := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨iSupIndep_def.mpr fun i ↦ by
      rw [show (⨆ j ≠ i, E j) = ⊥ by simp [Subsingleton.elim _ i]]; exact disjoint_bot_right,
      ciSup_const⟩
  have hExt : IsExtendingEvolutionSubspace F A ⊤ := by
    obtain ⟨_, b, hb⟩ := EvolutionAlgebra.isEvolutionAlgebra_iff_exists_basis.mp hEvo
    rw [← show Submodule.span F (b '' Set.univ) = ⊤ by rw [Set.image_univ, b.span_eq]]
    exact IsExtendingEvolutionSubspace.of_basis_image b hb Set.univ
  have hE : IsStandardDecomp F A E := by
    rw [isStandardDecomp_iff, isStandardDecompConditions_iff]
    exact ⟨hInt, fun _ ↦ hExt, fun _ ↦ by rwa [← NonAssocAlgebra.squareSubmodule_def],
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  rw [deltaIndex_eq_decompDeltaIndex hEvo hnd hE, decompDeltaIndex_def,
    show List.ofFn (fun i : Fin 1 ↦ Module.finrank F (E i)) = [Module.finrank F A] by
      simp [E, finrank_top]]
  exact Multiset.sort_singleton (Module.finrank F A) (· ≥ ·)

/-- In any basis `b` of an algebra `A` with `dim(A²) = 1` (in particular any natural basis), there
exists a nonzero vector `w` such that every column of `colStructureMatrix b` is a scalar multiple
of `w`. -/
theorem exists_col_proportional_of_finrank_squareSubmodule_eq_one {ι F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A]
    (hsq : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1) (b : Module.Basis ι F A) :
    ∃ w : ι → F, w ≠ 0 ∧ ∀ j : ι, ∃ c : F, (fun k : ι ↦ colStructureMatrix b k j) = c • w := by
  obtain ⟨v, hv_nz, hv_span⟩ := finrank_eq_one_iff'.mp hsq
  refine ⟨fun k ↦ b.repr (v : A) k, fun hw0 ↦ hv_nz <| Subtype.ext <| b.repr.injective ?_,
    fun j ↦ ?_⟩
  · rw [Submodule.coe_zero, map_zero]; ext k; exact congrFun hw0 k
  · obtain ⟨c, hc⟩ := hv_span ⟨b j * b j, NonAssocAlgebra.mul_mem_squareSubmodule (b j) (b j)⟩
    refine ⟨c, funext fun k ↦ ?_⟩
    have hval : c • (v : A) = b j * b j := congrArg Subtype.val hc
    rw [colStructureMatrix_apply, ← hval, map_smul, Finsupp.coe_smul, Pi.smul_apply]

end AssociatedAlgebras

/-! ### 5. Five-dimensional worked example -/

section Example1

private noncomputable def assocAlgPartBasis {ι F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] (b : Module.Basis ι F A) {r : ℕ} (P : Fin r → Set ι)
    (hInt : DirectSum.IsInternal (fun k ↦ Submodule.span F (b '' P k)))
    (i : Fin r) {d : ℕ} (emb : Fin d → ι) (hinj : Function.Injective emb)
    (hrange : Set.range emb = P i) : Module.Basis (Fin d) F (AssocAlg hInt i) := by
  let E_i := Submodule.span F (b '' P i)
  let v : Fin d → E_i := fun m ↦
    ⟨b (emb m), Submodule.subset_span ⟨emb m, hrange ▸ ⟨m, rfl⟩, rfl⟩⟩
  have hli := LinearIndependent.of_comp E_i.subtype
    (show LinearIndependent F (E_i.subtype ∘ v) from b.linearIndependent.comp emb hinj)
  have htop : ⊤ ≤ Submodule.span F (Set.range v) := fun y _ ↦ by
    have hmap : (Submodule.span F (Set.range v)).map E_i.subtype =
        Submodule.span F (b '' P i) := by
      rw [Submodule.map_span, ← hrange]; congr 1; ext z; simp [v]
    have hy : (y : A) ∈ (Submodule.span F (Set.range v)).map E_i.subtype := hmap.symm ▸ y.2
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hy
    exact (Subtype.ext (by simpa using hweq) : w = y) ▸ hw
  exact (Module.Basis.mk hli htop).map (assocAlgLinearEquiv hInt i).symm

private theorem isNaturalBasis_assocAlgPartBasis {ι F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] (b : Module.Basis ι F A)
    (hb : EvolutionAlgebra.IsNaturalBasis b) {r : ℕ} (P : Fin r → Set ι)
    (hInt : DirectSum.IsInternal (fun k ↦ Submodule.span F (b '' P k)))
    (i : Fin r) {d : ℕ} (emb : Fin d → ι) (hinj : Function.Injective emb)
    (hrange : Set.range emb = P i) :
    EvolutionAlgebra.IsNaturalBasis (assocAlgPartBasis b P hInt i emb hinj hrange) := by
  intro m₁ m₂ hm; apply (assocAlgLinearEquiv hInt i).injective
  have hcoe : ∀ m, (assocAlgLinearEquiv hInt i
      (assocAlgPartBasis b P hInt i emb hinj hrange m) : A) = b (emb m) := fun m ↦ by
    simp [assocAlgPartBasis]
  rw [map_zero, assocAlgLinearEquiv_mul, hcoe, hcoe, hb (emb m₁) (emb m₂) (hinj.ne hm), map_zero]

private theorem colStructureMatrix_assocAlgPartBasis {ι F A : Type*} [Finite ι] [Field F]
    [NonUnitalNonAssocRing A] [Module F A] (b : Module.Basis ι F A) {r : ℕ} (P : Fin r → Set ι)
    (hcover : ∀ j : ι, ∃ k : Fin r, j ∈ P k)
    (hInt : DirectSum.IsInternal (fun k ↦ Submodule.span F (b '' P k)))
    (i : Fin r) {d : ℕ} (emb : Fin d → ι) (hinj : Function.Injective emb)
    (hrange : Set.range emb = P i) :
    colStructureMatrix (assocAlgPartBasis b P hInt i emb hinj hrange) =
      (colStructureMatrix b).submatrix emb emb := by
  classical
  have := Fintype.ofFinite ι; let b_i := assocAlgPartBasis b P hInt i emb hinj hrange
  have hb_coe : ∀ m : Fin d, (assocAlgLinearEquiv hInt i (b_i m) : A) = b (emb m) := fun m ↦ by
    simp [b_i, assocAlgPartBasis]
  have hproj_b : ∀ j : ι, (assocAlgLinearEquiv hInt i).symm (decompProj hInt i (b j)) =
      ∑ m : Fin d, if j = emb m then b_i m else 0 := fun j ↦ by
    by_cases hj : j ∈ P i
    · obtain ⟨m₀, rfl⟩ := hrange ▸ hj; rw [Fintype.sum_eq_single m₀]
      · simp only [↓reduceIte]; apply (assocAlgLinearEquiv hInt i).injective; apply Subtype.ext
        rw [LinearEquiv.apply_symm_apply, decompProj_mem_self hInt
          (Submodule.subset_span ⟨emb m₀, hj, rfl⟩), hb_coe]
      · intro m hm; exact ite_eq_right_iff.mpr fun h ↦ (hm (hinj h.symm)).elim
    · obtain ⟨k, hjk⟩ := hcover j
      have hne : k ≠ i := fun h ↦ hj (h ▸ hjk)
      rw [decompProj_mem_of_ne hInt hne (Submodule.subset_span ⟨j, hjk, rfl⟩), map_zero]
      refine (Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_).symm
      exact (hj (hrange ▸ ⟨m, h.symm⟩)).elim
  have hsq : ∀ q : Fin d,
      b_i q * b_i q = ∑ m : Fin d, colStructureMatrix b (emb m) (emb q) • b_i m := fun q ↦ by
    have hmul : b_i q * b_i q =
        (assocAlgLinearEquiv hInt i).symm (decompProj hInt i (b (emb q) * b (emb q))) :=
      (assocAlgLinearEquiv hInt i).injective
        (by rw [assocAlgLinearEquiv_mul, hb_coe, LinearEquiv.apply_symm_apply])
    rw [hmul, mul_self_eq_sum_colStructureMatrix b (emb q), map_sum, map_sum]
    simp_rw [map_smul, hproj_b, Finset.smul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [smul_ite]
  ext p q; rw [colStructureMatrix_apply, Matrix.submatrix_apply, hsq q, map_sum]
  change (Finsupp.applyAddHom p)
    (∑ m : Fin d, b_i.repr (colStructureMatrix b (emb m) (emb q) • b_i m)) =
      colStructureMatrix b (emb p) (emb q)
  rw [map_sum]; simp [Finsupp.applyAddHom_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- Five-by-five column-convention structure matrix of the worked evolution algebra example. -/
def ex1Matrix (F : Type*) [Ring F] : Matrix (Fin 5) (Fin 5) F :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1 | 0, 2 => -1 | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => -1 | 1, 4 => 1
    | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => -2 | 2, 4 => 2 | 3, 0 => 2 | 3, 2 => -2
    | 4, 3 => 1 | _, _ => 0

theorem ex1Matrix_def (F : Type*) [Ring F] :
    ex1Matrix F = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => 1 | 0, 2 => -1 | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => -1 | 1, 4 => 1
      | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => -2 | 2, 4 => 2 | 3, 0 => 2 | 3, 2 => -2
      | 4, 3 => 1 | _, _ => 0 := (rfl)

@[simp, grind =] theorem ex1Matrix_apply {F : Type*} [Ring F] (i j : Fin 5) :
    ex1Matrix F i j = match i.val, j.val with
      | 0, 0 => 1 | 0, 2 => -1 | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => -1 | 1, 4 => 1
      | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => -2 | 2, 4 => 2 | 3, 0 => 2 | 3, 2 => -2
      | 4, 3 => 1 | _, _ => 0 := (rfl)

/-- Over any field `F` with `ringChar F ≠ 2`, `colOfMatrix (ex1Matrix F)` is non-degenerate. -/
theorem isNonDegenerate_ex1Matrix {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    NonAssocAlgebra.IsNonDegenerate F (colOfMatrix (ex1Matrix F)) := by
  rw [isNonDegenerate_colOfMatrix_iff]; intro j; fin_cases j
  exacts [⟨0, by simp⟩, ⟨1, by simpa using Ring.two_ne_zero hchar⟩, ⟨0, by simp⟩, ⟨4, by simp⟩,
    ⟨1, by simp⟩]

private def ex1Part : Fin 3 → Set (Fin 5)
  | 0 => {0, 2} | 1 => {1, 4} | 2 => {3}

/-- The three-summand decomposition `⟨e₀, e₂⟩ ⊕ ⟨e₁, e₄⟩ ⊕ ⟨e₃⟩` of
`colOfMatrix (ex1Matrix F)`. -/
noncomputable def ex1Decomp (F : Type*) [CommRing F] :
    Fin 3 → Submodule F (colOfMatrix (ex1Matrix F)) :=
  fun k ↦ Submodule.span F (colStdBasis (ex1Matrix F) '' ex1Part k)

theorem ex1Decomp_def (F : Type*) [CommRing F] (k : Fin 3) :
    ex1Decomp F k = Submodule.span F (colStdBasis (ex1Matrix F) '' match k with
      | 0 => {0, 2} | 1 => {1, 4} | 2 => {3}) := by fin_cases k <;> rfl

private theorem ex1Part_disj : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → Disjoint (ex1Part k₁) (ex1Part k₂) := by
  intro k₁ k₂ hk; rw [Set.disjoint_left]; intro j hj₁ hj₂
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases j <;> simp [ex1Part] at hk hj₁ hj₂

private theorem ex1Part_cover : ∀ j : Fin 5, ∃ k : Fin 3, j ∈ ex1Part k
  | 0 => ⟨0, by simp [ex1Part]⟩ | 1 => ⟨1, by simp [ex1Part]⟩
  | 2 => ⟨0, by simp [ex1Part]⟩ | 3 => ⟨2, by simp [ex1Part]⟩ | 4 => ⟨1, by simp [ex1Part]⟩

/-- `ex1Decomp F` is a standard extending evolution decomposition of
`colOfMatrix (ex1Matrix F)`. -/
theorem isStandardDecomp_ex1Decomp (F : Type*) [Field F] :
    IsStandardDecomp F (colOfMatrix (ex1Matrix F)) (ex1Decomp F) := by
  let b := colStdBasis (ex1Matrix F)
  have hb := isNaturalBasis_colStdBasis (ex1Matrix F)
  have hInt := isInternal_span_basis_partition b ex1Part ex1Part_disj ex1Part_cover
  have hsq0 : NonAssocAlgebra.mulSubmodule F (ex1Decomp F 0) (ex1Decomp F 0) =
      Submodule.span F {b 0 * b 0} := by
    change NonAssocAlgebra.mulSubmodule F (Submodule.span F (b '' {0, 2}))
      (Submodule.span F (b '' {0, 2})) = _
    rw [mulSubmodule_span_basis_image b hb {0, 2}, Set.image_pair]
    have h2 : b 2 * b 2 = -(b 0 * b 0) := eq_neg_of_add_eq_zero_left <| funext fun k ↦ by
      change (b 2 * b 2) k + (b 0 * b 0) k = 0
      rw [colStdBasis_mul_self_apply, colStdBasis_mul_self_apply]; fin_cases k <;> simp
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)))
    rintro _ (rfl | rfl)
    · exact Submodule.mem_span_singleton_self _
    · rw [h2]; exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  have hsq1 : NonAssocAlgebra.mulSubmodule F (ex1Decomp F 1) (ex1Decomp F 1) =
      Submodule.span F {b 4 * b 4} := by
    change NonAssocAlgebra.mulSubmodule F (Submodule.span F (b '' {1, 4}))
      (Submodule.span F (b '' {1, 4})) = _
    rw [mulSubmodule_span_basis_image b hb {1, 4}, Set.image_pair]
    have h1 : b 1 * b 1 = (2 : F) • (b 4 * b 4) := funext fun k ↦ by
      change (b 1 * b 1) k = (2 : F) * (b 4 * b 4) k
      rw [colStdBasis_mul_self_apply, colStdBasis_mul_self_apply]; fin_cases k <;> simp; ring
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (Set.singleton_subset_iff.mpr (Or.inr rfl)))
    rintro _ (rfl | rfl)
    · rw [h1]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_span_singleton_self _
  have hsq2 : NonAssocAlgebra.mulSubmodule F (ex1Decomp F 2) (ex1Decomp F 2) =
      Submodule.span F {b 3 * b 3} := by
    change NonAssocAlgebra.mulSubmodule F (Submodule.span F (b '' {3}))
      (Submodule.span F (b '' {3})) = _
    rw [mulSubmodule_span_basis_image b hb {3}, Set.image_singleton]
  have hli3 : LinearIndependent F ![b 0 * b 0, b 4 * b 4, b 3 * b 3] := by
    rw [Fintype.linearIndependent_iff]; intro g hg m
    have hc (k : Fin 5) : g 0 * ex1Matrix F k 0 + g 1 * ex1Matrix F k 4 +
        g 2 * ex1Matrix F k 3 = 0 := by
      have hk := congrFun hg k; rw [Fin.sum_univ_three] at hk
      change g 0 * (b 0 * b 0) k + g 1 * (b 4 * b 4) k + g 2 * (b 3 * b 3) k = 0 at hk
      simpa [b, colStdBasis_mul_self_apply] using hk
    have hg0 : g 0 = 0 := by simpa using hc 0
    have hg2 : g 2 = 0 := by simpa using hc 4
    have hg1 : g 1 = 0 := by simpa [hg0, hg2] using hc 1
    fin_cases m <;> assumption
  let vec3 : Fin 3 → colOfMatrix (ex1Matrix F) := ![b 0 * b 0, b 4 * b 4, b 3 * b 3]
  have hsq_eq : ∀ i : Fin 3, NonAssocAlgebra.mulSubmodule F (ex1Decomp F i) (ex1Decomp F i) =
      Submodule.span F {vec3 i} := fun i ↦ by fin_cases i; exacts [hsq0, hsq1, hsq2]
  rw [isStandardDecomp_iff, isStandardDecompConditions_iff]
  refine ⟨hInt, fun k ↦ IsExtendingEvolutionSubspace.of_basis_image b hb (ex1Part k),
    fun k ↦ hsq_eq k ▸ finrank_span_singleton (hli3.ne_zero k),
    fun k₁ k₂ hk ↦ mulSubmodule_span_basis_image_of_disjoint b hb (ex1Part_disj k₁ k₂ hk),
    fun k₁ k₂ hk ↦ ?_⟩
  rw [hsq_eq k₁, hsq_eq k₂, ← Submodule.span_union, Set.singleton_union]
  exact finrank_span_pair_of_linearIndependent hli3 hk

/-- Over any field `F` with `ringChar F ≠ 2`, the `\delta`-index of `colOfMatrix (ex1Matrix F)` is
`[2, 2, 1]`. -/
theorem deltaIndex_ex1Matrix {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    deltaIndex F (colOfMatrix (ex1Matrix F)) = [2, 2, 1] := by
  rw [deltaIndex_eq_decompDeltaIndex (isEvolutionAlgebra_colOfMatrix _)
    (isNonDegenerate_ex1Matrix hchar) (isStandardDecomp_ex1Decomp F), decompDeltaIndex_def]
  let b := colStdBasis (ex1Matrix F)
  have hdim0 : Module.finrank F (ex1Decomp F 0) = 2 := by
    rw [ex1Decomp_def, Set.image_pair]
    exact finrank_span_pair_of_linearIndependent b.linearIndependent (by decide)
  have hdim1 : Module.finrank F (ex1Decomp F 1) = 2 := by
    rw [ex1Decomp_def, Set.image_pair]
    exact finrank_span_pair_of_linearIndependent b.linearIndependent (by decide)
  have hdim2 : Module.finrank F (ex1Decomp F 2) = 1 := by
    rw [ex1Decomp_def, Set.image_singleton]; exact finrank_span_singleton (b.ne_zero 3)
  rw [show List.ofFn (fun i : Fin 3 ↦ Module.finrank F (ex1Decomp F i)) = [2, 2, 1] by
    simp [List.ofFn_succ, hdim0, hdim1, hdim2]]
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) (by decide)

private theorem ex1Emb₀_inj : Function.Injective (![0, 2] : Fin 2 → Fin 5) := fun m₁ m₂ hm ↦ by
  fin_cases m₁ <;> fin_cases m₂ <;> simp at hm ⊢
private theorem ex1Emb₀_range : Set.range (![0, 2] : Fin 2 → Fin 5) = ex1Part 0 := by
  ext j; fin_cases j <;> simp [ex1Part]
private theorem ex1Emb₁_inj : Function.Injective (![1, 4] : Fin 2 → Fin 5) := fun m₁ m₂ hm ↦ by
  fin_cases m₁ <;> fin_cases m₂ <;> simp at hm ⊢
private theorem ex1Emb₁_range : Set.range (![1, 4] : Fin 2 → Fin 5) = ex1Part 1 := by
  ext j; fin_cases j <;> simp [ex1Part]
private theorem ex1Emb₂_inj : Function.Injective (![3] : Fin 1 → Fin 5) := fun _ _ _ ↦
  Subsingleton.elim _ _
private theorem ex1Emb₂_range : Set.range (![3] : Fin 1 → Fin 5) = ex1Part 2 := by
  ext j; fin_cases j <;> simp [ex1Part]

/-- Extending natural basis `{e₀, e₂}` of the first associated algebra `A₁`. -/
noncomputable def ex1AssocBasis₀ (F : Type*) [Field F] :
    Module.Basis (Fin 2) F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 0) :=
  assocAlgPartBasis (colStdBasis (ex1Matrix F)) ex1Part _ 0 ![0, 2] ex1Emb₀_inj ex1Emb₀_range

/-- Extending natural basis `{e₁, e₄}` of the second associated algebra `A₂`. -/
noncomputable def ex1AssocBasis₁ (F : Type*) [Field F] :
    Module.Basis (Fin 2) F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 1) :=
  assocAlgPartBasis (colStdBasis (ex1Matrix F)) ex1Part _ 1 ![1, 4] ex1Emb₁_inj ex1Emb₁_range

/-- Extending natural basis `{e₃}` of the third associated algebra `A₃`. -/
noncomputable def ex1AssocBasis₂ (F : Type*) [Field F] :
    Module.Basis (Fin 1) F (AssocAlg (isStandardDecomp_ex1Decomp F).isInternal 2) :=
  assocAlgPartBasis (colStdBasis (ex1Matrix F)) ex1Part _ 2 ![3] ex1Emb₂_inj ex1Emb₂_range

/-- `ex1AssocBasis₀ F` is a natural basis of the first associated algebra. -/
theorem isNaturalBasis_ex1AssocBasis₀ (F : Type*) [Field F] :
    EvolutionAlgebra.IsNaturalBasis (ex1AssocBasis₀ F) :=
  isNaturalBasis_assocAlgPartBasis _ (isNaturalBasis_colStdBasis _) _ _ 0 _ ex1Emb₀_inj
    ex1Emb₀_range

/-- `ex1AssocBasis₁ F` is a natural basis of the second associated algebra. -/
theorem isNaturalBasis_ex1AssocBasis₁ (F : Type*) [Field F] :
    EvolutionAlgebra.IsNaturalBasis (ex1AssocBasis₁ F) :=
  isNaturalBasis_assocAlgPartBasis _ (isNaturalBasis_colStdBasis _) _ _ 1 _ ex1Emb₁_inj
    ex1Emb₁_range

/-- `ex1AssocBasis₂ F` is a natural basis of the third associated algebra. -/
theorem isNaturalBasis_ex1AssocBasis₂ (F : Type*) [Field F] :
    EvolutionAlgebra.IsNaturalBasis (ex1AssocBasis₂ F) :=
  isNaturalBasis_assocAlgPartBasis _ (isNaturalBasis_colStdBasis _) _ _ 2 _ ex1Emb₂_inj
    ex1Emb₂_range

/-- The structure matrix of `A₁` in `ex1AssocBasis₀ F` is `[[1, -1], [2, -2]]`. -/
theorem colStructureMatrix_ex1AssocBasis₀ (F : Type*) [Field F] :
    colStructureMatrix (ex1AssocBasis₀ F) = Matrix.of fun i j : Fin 2 ↦
      match i.val, j.val with | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 2 | _, _ => -2 := by
  have h := colStructureMatrix_assocAlgPartBasis (colStdBasis (ex1Matrix F)) ex1Part
    ex1Part_cover (isStandardDecomp_ex1Decomp F).isInternal 0 ![0, 2] ex1Emb₀_inj ex1Emb₀_range
  rw [show colStructureMatrix (ex1AssocBasis₀ F) = _ from h, colStructureMatrix_stdBasis]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The structure matrix of `A₂` in `ex1AssocBasis₁ F` is `[[2, 1], [0, 0]]`. -/
theorem colStructureMatrix_ex1AssocBasis₁ (F : Type*) [Field F] :
    colStructureMatrix (ex1AssocBasis₁ F) = Matrix.of fun i j : Fin 2 ↦
      match i.val, j.val with | 0, 0 => 2 | 0, 1 => 1 | _, _ => 0 := by
  have h := colStructureMatrix_assocAlgPartBasis (colStdBasis (ex1Matrix F)) ex1Part
    ex1Part_cover (isStandardDecomp_ex1Decomp F).isInternal 1 ![1, 4] ex1Emb₁_inj ex1Emb₁_range
  rw [show colStructureMatrix (ex1AssocBasis₁ F) = _ from h, colStructureMatrix_stdBasis]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The structure matrix of `A₃` in `ex1AssocBasis₂ F` is `[[0]]`. -/
theorem colStructureMatrix_ex1AssocBasis₂ (F : Type*) [Field F] :
    colStructureMatrix (ex1AssocBasis₂ F) = 0 := by
  have h := colStructureMatrix_assocAlgPartBasis (colStdBasis (ex1Matrix F)) ex1Part
    ex1Part_cover (isStandardDecomp_ex1Decomp F).isInternal 2 ![3] ex1Emb₂_inj ex1Emb₂_range
  rw [show colStructureMatrix (ex1AssocBasis₂ F) = _ from h, colStructureMatrix_stdBasis]
  ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]

end Example1

end Papers.arxiv_2303_00862
