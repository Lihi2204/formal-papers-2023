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

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.DeltaIndex
public import Papers.arxiv_2303_00862.DeltaTrace
public import Papers.arxiv_2303_00862.Dim3Case111
public import Papers.arxiv_2303_00862.Dim3Case21EI
public import Papers.arxiv_2303_00862.Dim3Case21O
public import Papers.arxiv_2303_00862.RankOneModels
public import Papers.arxiv_2303_00862.RankOneOrder

import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Classification of Three-Dimensional Non-Degenerate Evolution Algebras

Formalization of Section 4 (`δ = (3)` and the combined 3-dimensional classification theorem) of
Calderón Martín, Fernández Ouaridi, and Kaygorodov, *Non-degenerate evolution algebras*
(`arXiv:2303.00862v1`, Section 4, lines 927–1639), proved under standard Lean axioms.

## Main declarations

- **Invariants for `E₃` and `I₃`**: `deltaTrace_matEAlg_three`, `deltaIndex_matEAlg_three`,
  `deltaTrace_matIAlg_three`, `deltaIndex_matIAlg_three`,
  `nonempty_algEquiv_matEAlg_three_of_deltaTrace`, `nonempty_algEquiv_matIAlg_three_of_deltaTrace`
- **Index and trace partition**: `deltaIndex_dim_three_cases`, `deltaTrace_dim_three_cases`
- **Combined classification**: `dim3_delta21_classification`, `dim3_delta3_classification`,
  `dim3_classification_of_ringChar_ne_two`, `dim3_classification`
- **Cross-trace separation**: `isEmpty_algEquiv_of_deltaTrace_ne`,
  `isEmpty_algEquiv_matEAlg_three_matIAlg_three`

## Source correspondence & errata

- `main.tex` (`arXiv:2303.00862v1`, Section 4):
  - Subcase `δ(A) = (3)` (lines 1434–1436, 1632): `dim3_delta3_classification`,
    `deltaTrace_matEAlg_three`, `deltaTrace_matIAlg_three`,
    `isEmpty_algEquiv_matEAlg_three_matIAlg_three`.
  - Combined 3-dimensional classification theorem (lines 1442–1639):
    `dim3_classification_of_ringChar_ne_two`, `dim3_classification`, together with within-trace
    separations in `Dim3Case111`, `Dim3Case21O`, `Dim3Case21EI` and cross-trace separation via
    `isEmpty_algEquiv_of_deltaTrace_ne`.
- See `Dim3Case111` (`dim3_case111_literal_L1505_false`) for the line 1505 basis-permutation
  erratum and `Dim3Case21EI` (`dim3I2O1_literal_L1346_false`) for the line 1346 group-condition
  typo.
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### 1. Invariants of `E₃` and `I₃` (`δ = (3)`) -/

private noncomputable def assocAlgTopEquiv3 {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] {E : Fin 1 → Submodule F A} (hInt : DirectSum.IsInternal E) :
    AssocAlg hInt 0 ≃ₙₐ[F] A := by
  have htop : E 0 = ⊤ := by have hs := hInt.submodule_iSup_eq_top; rwa [iSup_unique] at hs
  refine { (assocAlgLinearEquiv hInt 0).trans
      ((LinearEquiv.ofEq (E 0) ⊤ htop).trans Submodule.topEquiv) with map_mul' := fun x y ↦ ?_ }
  change (assocAlgLinearEquiv hInt 0 (x * y) : A) =
    (assocAlgLinearEquiv hInt 0 x : A) * (assocAlgLinearEquiv hInt 0 y : A)
  have hmem : (assocAlgLinearEquiv hInt 0 x : A) * (assocAlgLinearEquiv hInt 0 y : A) ∈ E 0 := by
    let S : Submodule F A := E 0; change _ ∈ S; rw [show S = ⊤ from htop]; trivial
  rw [assocAlgLinearEquiv_mul, decompProj_mem_self hInt hmem]

private theorem finrank_sq_eq_one_of_const_mul_self3 {F : Type*} [Field F] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (v : colOfMatrix M) (hv : v ≠ 0)
    (h0 : ∃ j : Fin n, colStdBasis M j * colStdBasis M j = v)
    (hall : ∀ j : Fin n, colStdBasis M j * colStdBasis M j = v) :
    Module.finrank F (NonAssocAlgebra.squareSubmodule F (colOfMatrix M)) = 1 := by
  rw [show NonAssocAlgebra.squareSubmodule F (colOfMatrix M) = Submodule.span F {v} from
    le_antisymm (by rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
                    intro x _ y _; rw [(isNaturalBasis_colStdBasis _).mul_eq_sum_repr]
                    exact Submodule.sum_mem _ fun j _ ↦ by
                      rw [hall j]; exact Submodule.smul_mem _ _ (by simp))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (let ⟨j, hj⟩ := h0; hj ▸ NonAssocAlgebra.mul_mem_squareSubmodule (R := F) _ _))),
    finrank_span_singleton hv]

private theorem deltaTrace_eq_singleton_of_finrank_sq_eq_one3 {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hsq : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1) :
    deltaTrace F A = [canonicalRankOneType F A] := by
  let E : Fin 1 → Submodule F A := fun _ ↦ ⊤
  have hInt : DirectSum.IsInternal E :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_def.mpr fun i ↦ by simp [E, Subsingleton.elim _ i], ciSup_const⟩
  obtain ⟨_, b, hb⟩ := EvolutionAlgebra.isEvolutionAlgebra_iff_exists_basis.mp hEvo
  have hE : IsStandardDecomp F A E := (isStandardDecomp_iff E).mpr ⟨hInt,
    (isStandardDecompConditions_iff E).mpr ⟨fun k ↦ by
        rw [show E k = Submodule.span F (b '' Set.univ) by rw [Set.image_univ, b.span_eq]]
        exact IsExtendingEvolutionSubspace.of_basis_image b hb Set.univ,
      fun _ ↦ by rwa [← NonAssocAlgebra.squareSubmodule_def],
      fun i j h ↦ (h (Subsingleton.elim i j)).elim,
      fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩⟩
  rw [deltaTrace_eq_decompDeltaTrace hEvo hnd hE, decompDeltaTrace_def,
    show List.ofFn (fun i : Fin 1 ↦ canonicalRankOneType F (AssocAlg hE.isInternal i)) =
        [canonicalRankOneType F A] by
      simp [canonicalRankOneType_congr (assocAlgTopEquiv3 hE.isInternal)]]
  exact Multiset.sort_singleton _ _

/-- The `Δ`-trace of `E₃` is `[E₃]`. -/
theorem deltaTrace_matEAlg_three (F : Type*) [Field F] : deltaTrace F (matEAlg F 3) = [.E 3] := by
  have hsq := finrank_sq_eq_one_of_const_mul_self3 (colStdBasis (eAlgMatrix F 3) 0)
    ((colStdBasis (eAlgMatrix F 3)).ne_zero 0) ⟨0, colStdBasis_mul_self_matEAlg (by decide) 0⟩
    fun j ↦ colStdBasis_mul_self_matEAlg (by decide) j
  rw [deltaTrace_eq_singleton_of_finrank_sq_eq_one3 (isEvolutionAlgebra_colOfMatrix _)
    (isNonDegenerate_matEAlg (by decide)) hsq, canonicalRankOneType_matEAlg F (by decide)]

/-- The `δ`-index of `E₃` is `[3]`. -/
theorem deltaIndex_matEAlg_three (F : Type*) [Field F] : deltaIndex F (matEAlg F 3) = [3] := by
  rw [← deltaTrace_map_dim, deltaTrace_matEAlg_three]; rfl

/-- The `Δ`-trace of `I₃` (`iRoot² = -1`) is `[I₃]`. -/
theorem deltaTrace_matIAlg_three {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) :
    deltaTrace F (matIAlg F 3 iRoot) = [.I 3] := by
  let v : matIAlg F 3 iRoot :=
    colStdBasis (iAlgMatrix F 3 iRoot) 0 + iRoot • colStdBasis (iAlgMatrix F 3 iRoot) 1
  have hsq := finrank_sq_eq_one_of_const_mul_self3 v
    (fun h0 ↦ by have h := congrFun h0 0; simp [v, colStdBasis_apply] at h)
    ⟨0, colStdBasis_mul_self_matIAlg (by decide) iRoot 0⟩
    fun j ↦ colStdBasis_mul_self_matIAlg (by decide) iRoot j
  rw [deltaTrace_eq_singleton_of_finrank_sq_eq_one3 (isEvolutionAlgebra_colOfMatrix _)
    (isNonDegenerate_matIAlg (by decide) iRoot) hsq, canonicalRankOneType_matIAlg F (by decide) hi]

/-- The `δ`-index of `I₃` (`iRoot² = -1`) is `[3]`. -/
theorem deltaIndex_matIAlg_three {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) :
    deltaIndex F (matIAlg F 3 iRoot) = [3] := by
  rw [← deltaTrace_map_dim, deltaTrace_matIAlg_three hi]; rfl

/-! ### 2. Index and trace cases for 3-dimensional algebras -/

section DimThreeAlg
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]

private theorem exists_finrank_sq_eq_one_of_deltaTrace_singleton3
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {t : CanonicalRankOneType} (hτ : deltaTrace F A = [t]) :
    Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1 ∧ canonicalRankOneType F A = t := by
  obtain ⟨r, E, hE, _, hof⟩ := exists_antitone_trace_isStandardDecomp hEvo hnd
  rw [hτ] at hof; have hr : r = 1 := by simpa using congrArg List.length hof
  subst hr; have hsq := hE.conditions.finrank_sq_eq_one 0
  rw [show E 0 = ⊤ by have hs := hE.isInternal.submodule_iSup_eq_top; rwa [iSup_unique] at hs,
    ← NonAssocAlgebra.squareSubmodule_def] at hsq
  exact ⟨hsq, (canonicalRankOneType_congr (assocAlgTopEquiv3 hE.isInternal)).symm.trans
    (by simpa using congrArg List.head? hof)⟩

/-- Every 3-dimensional non-degenerate evolution algebra has `δ`-index `[1, 1, 1]`, `[2, 1]`,
or `[3]`. -/
theorem deltaIndex_dim_three_cases (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hdim : Module.finrank F A = 3) :
    deltaIndex F A = [1, 1, 1] ∨ deltaIndex F A = [2, 1] ∨ deltaIndex F A = [3] := by
  have hsum : (deltaIndex F A).sum = 3 := (deltaIndex_sum_eq_finrank hEvo hnd).trans hdim
  have hsort := deltaIndex_sorted F A
  match h : deltaIndex F A with
  | [] => simp [h] at hsum
  | [a] => right; right; simp [h] at hsum; simp [hsum]
  | [a, b] =>
    have ha := pos_of_mem_deltaIndex (by simp [h] : a ∈ deltaIndex F A)
    have hb := pos_of_mem_deltaIndex (by simp [h] : b ∈ deltaIndex F A)
    have hge : a ≥ b := (List.pairwise_cons.mp (h ▸ hsort)).1 b (by simp)
    simp only [h, List.sum_cons, List.sum_nil, add_zero] at hsum
    exact Or.inr (Or.inl (congrArg₂ List.cons (by omega) (congrArg (· :: []) (by omega))))
  | [a, b, c] =>
    have ha := pos_of_mem_deltaIndex (by simp [h] : a ∈ deltaIndex F A)
    have hb := pos_of_mem_deltaIndex (by simp [h] : b ∈ deltaIndex F A)
    have hc := pos_of_mem_deltaIndex (by simp [h] : c ∈ deltaIndex F A)
    simp only [h, List.sum_cons, List.sum_nil, add_zero] at hsum
    exact Or.inl (congrArg₂ List.cons (by omega)
      (congrArg₂ List.cons (by omega) (congrArg (· :: []) (by omega))))
  | a :: b :: c :: d :: _ =>
    have := pos_of_mem_deltaIndex (by simp [h] : a ∈ deltaIndex F A)
    have := pos_of_mem_deltaIndex (by simp [h] : b ∈ deltaIndex F A)
    have := pos_of_mem_deltaIndex (by simp [h] : c ∈ deltaIndex F A)
    have := pos_of_mem_deltaIndex (by simp [h] : d ∈ deltaIndex F A)
    simp only [h, List.sum_cons] at hsum; omega

/-- Every 3-dimensional non-degenerate evolution algebra with `δ(A) = [2, 1]` has `Δ`-trace in
`{[O₂, O₁], [O₂, E₁], [E₂, O₁], [E₂, E₁], [I₂, O₁], [I₂, E₁]}`. -/
theorem deltaTrace_of_deltaIndex_21 (hδ : deltaIndex F A = [2, 1]) :
    deltaTrace F A = [.O 2, .O 1] ∨ deltaTrace F A = [.O 2, .E 1] ∨
    deltaTrace F A = [.E 2, .O 1] ∨ deltaTrace F A = [.E 2, .E 1] ∨
    deltaTrace F A = [.I 2, .O 1] ∨ deltaTrace F A = [.I 2, .E 1] := by
  have hmap := deltaTrace_map_dim F A; rw [hδ] at hmap
  have hval : ∀ t ∈ deltaTrace F A, t.IsValid := fun _ ht ↦ isValid_of_mem_deltaTrace ht
  match h : deltaTrace F A with
  | [] | [_] | _ :: _ :: _ :: _ => simp [h] at hmap
  | [t₀, t₁] =>
    rw [h, List.map_cons, List.map_cons, List.map_nil, List.cons.injEq, List.cons.injEq] at hmap
    rcases hmap with ⟨hd0, hd1, _⟩
    have hv1 := hval t₁ (by simp [h])
    cases t₀ <;> cases t₁ <;>
      simp only [CanonicalRankOneType.dim_O, CanonicalRankOneType.dim_E,
        CanonicalRankOneType.dim_I] at hd0 hd1 <;> subst hd0 <;> subst hd1 <;>
      simp only [CanonicalRankOneType.isValid_I, CanonicalRankOneType.isValid_O,
        CanonicalRankOneType.isValid_E] at hv1 <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr (Or.inl rfl))
            | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) | omega

/-- Every 3-dimensional non-degenerate evolution algebra with `δ(A) = [3]` has `Δ`-trace `[E₃]`
or `[I₃]`. -/
theorem deltaTrace_of_deltaIndex_3 (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hδ : deltaIndex F A = [3]) :
    deltaTrace F A = [.E 3] ∨ deltaTrace F A = [.I 3] := by
  have hmap := deltaTrace_map_dim F A; rw [hδ] at hmap
  match h : deltaTrace F A with
  | [] | _ :: _ :: _ => simp [h] at hmap
  | [t] =>
    rw [h, List.map_cons, List.map_nil, List.cons.injEq] at hmap; cases t with
    | O n =>
      rw [CanonicalRankOneType.dim_O] at hmap; obtain ⟨hd, _⟩ := hmap; subst hd
      obtain ⟨hsq1, htag⟩ := exists_finrank_sq_eq_one_of_deltaTrace_singleton3 hEvo hnd h
      have hne : NonAssocAlgebra.squareSubmodule F A ≠ ⊥ := fun hb ↦ by
        rw [hb, finrank_bot] at hsq1; omega
      by_cases hsq2 : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
          (NonAssocAlgebra.squareSubmodule F A) = ⊥ <;>
        [rw [canonicalRankOneType_eq_I hne hsq2] at htag;
         rw [canonicalRankOneType_eq_E hne hsq2] at htag] <;> exact nomatch htag
    | E n => rw [CanonicalRankOneType.dim_E] at hmap; simp [hmap.1]
    | I n => rw [CanonicalRankOneType.dim_I] at hmap; simp [hmap.1]

/-- Every 3-dimensional non-degenerate evolution algebra has `Δ`-trace in the twelve canonical
3-dimensional trace buckets. -/
theorem deltaTrace_dim_three_cases (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hdim : Module.finrank F A = 3) :
    deltaTrace F A = [.O 1, .O 1, .O 1] ∨ deltaTrace F A = [.O 1, .O 1, .E 1] ∨
    deltaTrace F A = [.O 1, .E 1, .E 1] ∨ deltaTrace F A = [.E 1, .E 1, .E 1] ∨
    deltaTrace F A = [.O 2, .O 1] ∨ deltaTrace F A = [.O 2, .E 1] ∨
    deltaTrace F A = [.E 2, .O 1] ∨ deltaTrace F A = [.E 2, .E 1] ∨
    deltaTrace F A = [.I 2, .O 1] ∨ deltaTrace F A = [.I 2, .E 1] ∨
    deltaTrace F A = [.E 3] ∨ deltaTrace F A = [.I 3] := by
  rcases deltaIndex_dim_three_cases hEvo hnd hdim with h111 | h21 | h3
  · rcases deltaTrace_of_deltaIndex_111 h111 with h | h | h | h <;> simp [h]
  · rcases deltaTrace_of_deltaIndex_21 h21 with h | h | h | h | h | h <;> simp [h]
  · rcases deltaTrace_of_deltaIndex_3 hEvo hnd h3 with h | h <;> simp [h]

end DimThreeAlg

/-! ### 3. Combined 3-dimensional classification theorems -/

section AlgClosedDimThree
variable {F A : Type*} [Field F] [IsAlgClosed F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]

private theorem nonempty_algEquiv_toAlg_of_deltaTrace_singleton3 (hchar : ringChar F ≠ 2)
    {iRoot : F} (hi : iRoot ^ 2 = -1) (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) {t : CanonicalRankOneType}
    (hτ : deltaTrace F A = [t]) : Nonempty (A ≃ₙₐ[F] t.toAlg F iRoot) :=
  let ⟨hsq, htagA⟩ := exists_finrank_sq_eq_one_of_deltaTrace_singleton3 hEvo hnd hτ
  let ⟨φ⟩ := equiv_toAlg_canonicalRankOneType hchar hi hEvo (Or.inr ⟨hnd, hsq⟩)
  ⟨htagA ▸ φ⟩

/-- Case `δ = (3)`, trace `[E₃]`: any algebra with `Δ(A) = [E₃]` is isomorphic to `E₃`. -/
theorem nonempty_algEquiv_matEAlg_three_of_deltaTrace (hchar : ringChar F ≠ 2)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hτ : deltaTrace F A = [.E 3]) : Nonempty (A ≃ₙₐ[F] matEAlg F 3) :=
  let ⟨_, hi⟩ := exists_sq_eq_neg_one (F := F)
  nonempty_algEquiv_toAlg_of_deltaTrace_singleton3 hchar hi hEvo hnd hτ

/-- Case `δ = (3)`, trace `[I₃]`: any algebra with `Δ(A) = [I₃]` is isomorphic to `I₃`. -/
theorem nonempty_algEquiv_matIAlg_three_of_deltaTrace (hchar : ringChar F ≠ 2) {iRoot : F}
    (hi : iRoot ^ 2 = -1) (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hτ : deltaTrace F A = [.I 3]) :
    Nonempty (A ≃ₙₐ[F] matIAlg F 3 iRoot) :=
  nonempty_algEquiv_toAlg_of_deltaTrace_singleton3 hchar hi hEvo hnd hτ

/-- Combined classification of 3-dimensional algebras with `δ(A) = (2, 1)` into the fifteen
families `B_{3,1}`–`B_{3,15}`. -/
theorem dim3_delta21_classification (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hδ : deltaIndex F A = [2, 1]) :
    (deltaTrace F A = [.O 2, .O 1] ∧
      (Nonempty (A ≃ₙₐ[F] dim3B31Alg F) ∨ Nonempty (A ≃ₙₐ[F] dim3B32Alg F iRoot))) ∨
    (deltaTrace F A = [.O 2, .E 1] ∧
      ((∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B33Alg F α)) ∨
        Nonempty (A ≃ₙₐ[F] dim3B34Alg F iRoot))) ∨
    (deltaTrace F A = [.E 2, .O 1] ∧
      ((∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧ Nonempty (A ≃ₙₐ[F] dim3B35Alg F α β)) ∨
       (∃ α : F, Nonempty (A ≃ₙₐ[F] dim3B36Alg F α)))) ∨
    (deltaTrace F A = [.E 2, .E 1] ∧
      ∃ α β γ : F, (γ ≠ 0 ∨ α * β ≠ 1) ∧ Nonempty (A ≃ₙₐ[F] dim3B37Alg F α β γ)) ∨
    (deltaTrace F A = [.I 2, .O 1] ∧
      ((∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B38Alg F iRoot α)) ∨
       (∃ pos : Bool, Nonempty (A ≃ₙₐ[F] dim3B39Alg F iRoot pos)) ∨
       Nonempty (A ≃ₙₐ[F] dim3B310Alg F iRoot) ∨ Nonempty (A ≃ₙₐ[F] dim3B311Alg F iRoot))) ∨
    (deltaTrace F A = [.I 2, .E 1] ∧
      ((∃ α β : F, (α ≠ 1 ∨ β ≠ iRoot) ∧ Nonempty (A ≃ₙₐ[F] dim3B312Alg F iRoot α β)) ∨
       (∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B313Alg F iRoot α)) ∨
       Nonempty (A ≃ₙₐ[F] dim3B314Alg F iRoot) ∨
       (∃ α : F, Nonempty (A ≃ₙₐ[F] dim3B315Alg F iRoot α)))) := by
  rcases deltaTrace_of_deltaIndex_21 hδ with hτ | hτ | hτ | hτ | hτ | hτ
  · exact Or.inl ⟨hτ, nonempty_algEquiv_dim3B31_or_dim3B32_of_deltaTrace hchar hi hEvo hnd hτ⟩
  · exact Or.inr (Or.inl ⟨hτ,
      nonempty_algEquiv_dim3B33_or_dim3B34_of_deltaTrace hchar hi hEvo hnd hτ⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hτ,
      nonempty_algEquiv_dim3B35_or_dim3B36_of_deltaTrace hchar hEvo hnd hτ⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hτ,
      nonempty_algEquiv_dim3B37_of_deltaTrace hchar hEvo hnd hτ⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hτ,
      dim3_case_I2O1_classification hchar hi hEvo hnd hτ⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hτ,
      dim3_case_I2E1_classification hchar hi hEvo hnd hτ⟩))))

/-- Classification of 3-dimensional algebras with `δ(A) = (3)` into `E₃` and `I₃`. -/
theorem dim3_delta3_classification (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hδ : deltaIndex F A = [3]) :
    (deltaTrace F A = [.E 3] ∧ Nonempty (A ≃ₙₐ[F] matEAlg F 3)) ∨
    (deltaTrace F A = [.I 3] ∧ Nonempty (A ≃ₙₐ[F] matIAlg F 3 iRoot)) := by
  rcases deltaTrace_of_deltaIndex_3 hEvo hnd hδ with hτ | hτ
  · exact Or.inl ⟨hτ, nonempty_algEquiv_matEAlg_three_of_deltaTrace hchar hEvo hnd hτ⟩
  · exact Or.inr ⟨hτ, nonempty_algEquiv_matIAlg_three_of_deltaTrace hchar hi hEvo hnd hτ⟩

/-- Classification of 3-dimensional non-degenerate evolution algebras over an algebraically closed
field of characteristic `≠ 2` into the 24 canonical families across the twelve `Δ`-traces. -/
theorem dim3_classification_of_ringChar_ne_two (hchar : ringChar F ≠ 2)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hdim : Module.finrank F A = 3) {iRoot : F} (hi : iRoot ^ 2 = -1) :
    (deltaIndex F A = [1, 1, 1] ∧
      ((deltaTrace F A = [.O 1, .O 1, .O 1] ∧
          ((∃ α β γ : F, Nonempty (A ≃ₙₐ[F] dim3A31Alg F α β γ)) ∨
           (∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3A32Alg F α)))) ∨
       (deltaTrace F A = [.O 1, .O 1, .E 1] ∧
          ((∃ α β γ ε : F, ((α ≠ 0 ∨ γ ≠ 0) ∧ (β ≠ 0 ∨ ε ≠ γ) ∧ (β ≠ α ∨ ε ≠ 0)) ∧
              Nonempty (A ≃ₙₐ[F] dim3A33Alg F α β γ ε)) ∨
           (∃ α β γ : F, (α ≠ β ∨ γ ≠ 0) ∧ Nonempty (A ≃ₙₐ[F] dim3A34Alg F α β γ)) ∨
           (∃ α β : F, Nonempty (A ≃ₙₐ[F] dim3A35Alg F α β)))) ∨
       (deltaTrace F A = [.O 1, .E 1, .E 1] ∧
          ∃ α β γ ε ζ : F, ((α ≠ 0 ∨ ε ≠ ζ) ∧ (β ≠ 0 ∨ γ * ε ≠ 1) ∧ (β ≠ α * γ ∨ γ * ζ ≠ 1)) ∧
            Nonempty (A ≃ₙₐ[F] dim3A36Alg F α β γ ε ζ)) ∨
       (deltaTrace F A = [.E 1, .E 1, .E 1] ∧
          ∃ α β γ ε ζ ξ : F, Dim3A37Valid α β γ ε ζ ξ ∧
            Nonempty (A ≃ₙₐ[F] dim3A37Alg F α β γ ε ζ ξ)))) ∨
    (deltaIndex F A = [2, 1] ∧
      ((deltaTrace F A = [.O 2, .O 1] ∧
          (Nonempty (A ≃ₙₐ[F] dim3B31Alg F) ∨ Nonempty (A ≃ₙₐ[F] dim3B32Alg F iRoot))) ∨
       (deltaTrace F A = [.O 2, .E 1] ∧
          ((∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B33Alg F α)) ∨
            Nonempty (A ≃ₙₐ[F] dim3B34Alg F iRoot))) ∨
       (deltaTrace F A = [.E 2, .O 1] ∧
          ((∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧ Nonempty (A ≃ₙₐ[F] dim3B35Alg F α β)) ∨
           (∃ α : F, Nonempty (A ≃ₙₐ[F] dim3B36Alg F α)))) ∨
       (deltaTrace F A = [.E 2, .E 1] ∧
          ∃ α β γ : F, (γ ≠ 0 ∨ α * β ≠ 1) ∧ Nonempty (A ≃ₙₐ[F] dim3B37Alg F α β γ)) ∨
       (deltaTrace F A = [.I 2, .O 1] ∧
          ((∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B38Alg F iRoot α)) ∨
           (∃ pos : Bool, Nonempty (A ≃ₙₐ[F] dim3B39Alg F iRoot pos)) ∨
           Nonempty (A ≃ₙₐ[F] dim3B310Alg F iRoot) ∨ Nonempty (A ≃ₙₐ[F] dim3B311Alg F iRoot))) ∨
       (deltaTrace F A = [.I 2, .E 1] ∧
          ((∃ α β : F, (α ≠ 1 ∨ β ≠ iRoot) ∧ Nonempty (A ≃ₙₐ[F] dim3B312Alg F iRoot α β)) ∨
           (∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B313Alg F iRoot α)) ∨
           Nonempty (A ≃ₙₐ[F] dim3B314Alg F iRoot) ∨
           (∃ α : F, Nonempty (A ≃ₙₐ[F] dim3B315Alg F iRoot α)))))) ∨
    (deltaIndex F A = [3] ∧
      ((deltaTrace F A = [.E 3] ∧ Nonempty (A ≃ₙₐ[F] matEAlg F 3)) ∨
       (deltaTrace F A = [.I 3] ∧ Nonempty (A ≃ₙₐ[F] matIAlg F 3 iRoot)))) := by
  rcases deltaIndex_dim_three_cases hEvo hnd hdim with h111 | h21 | h3
  · exact Or.inl ⟨h111, dim3_delta111_classification hchar hEvo hnd h111⟩
  · exact Or.inr (Or.inl ⟨h21, dim3_delta21_classification hchar hi hEvo hnd h21⟩)
  · exact Or.inr (Or.inr ⟨h3, dim3_delta3_classification hchar hi hEvo hnd h3⟩)

end AlgClosedDimThree

/-- Main 3-dimensional classification theorem (`arXiv:2303.00862v1`, Section 4, lines 1442–1639)
over an algebraically closed field of characteristic zero. -/
theorem dim3_classification {F A : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hdim : Module.finrank F A = 3)
    {iRoot : F} (hi : iRoot ^ 2 = -1) :
    (deltaIndex F A = [1, 1, 1] ∧
      ((deltaTrace F A = [.O 1, .O 1, .O 1] ∧
          ((∃ α β γ : F, Nonempty (A ≃ₙₐ[F] dim3A31Alg F α β γ)) ∨
           (∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3A32Alg F α)))) ∨
       (deltaTrace F A = [.O 1, .O 1, .E 1] ∧
          ((∃ α β γ ε : F, ((α ≠ 0 ∨ γ ≠ 0) ∧ (β ≠ 0 ∨ ε ≠ γ) ∧ (β ≠ α ∨ ε ≠ 0)) ∧
              Nonempty (A ≃ₙₐ[F] dim3A33Alg F α β γ ε)) ∨
           (∃ α β γ : F, (α ≠ β ∨ γ ≠ 0) ∧ Nonempty (A ≃ₙₐ[F] dim3A34Alg F α β γ)) ∨
           (∃ α β : F, Nonempty (A ≃ₙₐ[F] dim3A35Alg F α β)))) ∨
       (deltaTrace F A = [.O 1, .E 1, .E 1] ∧
          ∃ α β γ ε ζ : F, ((α ≠ 0 ∨ ε ≠ ζ) ∧ (β ≠ 0 ∨ γ * ε ≠ 1) ∧ (β ≠ α * γ ∨ γ * ζ ≠ 1)) ∧
            Nonempty (A ≃ₙₐ[F] dim3A36Alg F α β γ ε ζ)) ∨
       (deltaTrace F A = [.E 1, .E 1, .E 1] ∧
          ∃ α β γ ε ζ ξ : F, Dim3A37Valid α β γ ε ζ ξ ∧
            Nonempty (A ≃ₙₐ[F] dim3A37Alg F α β γ ε ζ ξ)))) ∨
    (deltaIndex F A = [2, 1] ∧
      ((deltaTrace F A = [.O 2, .O 1] ∧
          (Nonempty (A ≃ₙₐ[F] dim3B31Alg F) ∨ Nonempty (A ≃ₙₐ[F] dim3B32Alg F iRoot))) ∨
       (deltaTrace F A = [.O 2, .E 1] ∧
          ((∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B33Alg F α)) ∨
            Nonempty (A ≃ₙₐ[F] dim3B34Alg F iRoot))) ∨
       (deltaTrace F A = [.E 2, .O 1] ∧
          ((∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧ Nonempty (A ≃ₙₐ[F] dim3B35Alg F α β)) ∨
           (∃ α : F, Nonempty (A ≃ₙₐ[F] dim3B36Alg F α)))) ∨
       (deltaTrace F A = [.E 2, .E 1] ∧
          ∃ α β γ : F, (γ ≠ 0 ∨ α * β ≠ 1) ∧ Nonempty (A ≃ₙₐ[F] dim3B37Alg F α β γ)) ∨
       (deltaTrace F A = [.I 2, .O 1] ∧
          ((∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B38Alg F iRoot α)) ∨
           (∃ pos : Bool, Nonempty (A ≃ₙₐ[F] dim3B39Alg F iRoot pos)) ∨
           Nonempty (A ≃ₙₐ[F] dim3B310Alg F iRoot) ∨ Nonempty (A ≃ₙₐ[F] dim3B311Alg F iRoot))) ∨
       (deltaTrace F A = [.I 2, .E 1] ∧
          ((∃ α β : F, (α ≠ 1 ∨ β ≠ iRoot) ∧ Nonempty (A ≃ₙₐ[F] dim3B312Alg F iRoot α β)) ∨
           (∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B313Alg F iRoot α)) ∨
           Nonempty (A ≃ₙₐ[F] dim3B314Alg F iRoot) ∨
           (∃ α : F, Nonempty (A ≃ₙₐ[F] dim3B315Alg F iRoot α)))))) ∨
    (deltaIndex F A = [3] ∧
      ((deltaTrace F A = [.E 3] ∧ Nonempty (A ≃ₙₐ[F] matEAlg F 3)) ∨
       (deltaTrace F A = [.I 3] ∧ Nonempty (A ≃ₙₐ[F] matIAlg F 3 iRoot)))) :=
  dim3_classification_of_ringChar_ne_two (by rw [ringChar.eq_zero]; decide) hEvo hnd hdim hi

/-! ### 4. Cross-trace separation and `E₃` vs `I₃` separation -/

/-- Any two finite-dimensional evolution algebras with distinct `Δ`-traces are non-isomorphic. -/
theorem isEmpty_algEquiv_of_deltaTrace_ne {F A B : Type*} [Field F]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [Module F A] [Module F B]
    [IsScalarTower F A A] [SMulCommClass F A A] [IsScalarTower F B B] [SMulCommClass F B B]
    [FiniteDimensional F A] [FiniteDimensional F B]
    {τ₁ τ₂ : List CanonicalRankOneType} (h₁ : deltaTrace F A = τ₁) (h₂ : deltaTrace F B = τ₂)
    (hne : τ₁ ≠ τ₂) : IsEmpty (A ≃ₙₐ[F] B) :=
  ⟨fun φ ↦ hne (h₁.symm.trans ((deltaTrace_congr φ).trans h₂))⟩

/-- `E₃` and `I₃` (`iRoot² = -1`) are non-isomorphic. -/
theorem isEmpty_algEquiv_matEAlg_three_matIAlg_three {F : Type*} [Field F] {iRoot : F}
    (hi : iRoot ^ 2 = -1) : IsEmpty (matEAlg F 3 ≃ₙₐ[F] matIAlg F 3 iRoot) :=
  isEmpty_algEquiv_matEAlg_matIAlg (by decide) hi

end Papers.arxiv_2303_00862
