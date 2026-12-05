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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.BlockNormalForm
public import Papers.arxiv_2303_00862.DeltaIndex
public import Papers.arxiv_2303_00862.DeltaTrace
public import Papers.arxiv_2303_00862.RankOneDerivations
public import Papers.arxiv_2303_00862.RankOneOrder
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Derivations of Non-Degenerate Evolution Algebras

Formalization of Section 5 (`main.tex`, `arXiv:2303.00862v1`,
lines 1641–1678 and 1730–1776), proved under standard Lean axioms. Main declarations:
`derivation_maps_summand_le`, `restrictDerivation*`, `derMatrix_block_*`, `blockDerMap*`,
`blockDiagDerMap*`, `converse_deri_counterexample`, `nonSingularDerExample*`,
`isUnit_det_nonSingularDerExample`, `deltaTrace_eq_O_of_nonSingular_derivation`,
`IsMersennePrime*`, `cyclicShiftMatrix*`, `cyclicShift_nonzero_derivation`,
`theorem_L1746_literal_false`, `charTwo_nonMersenne_counterexample`,
`derivationLieAlgebra_eq_bot_of_deltaIndex_replicate_one*`,
`mersennePrime_cyclic_nonzero_derivation`.
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### 1. Block-invariance and matrix structure of derivations -/

section BlockStructure

private theorem mem_span_basis_image_apply_eq_zero_s5 {ι F : Type*} [Fintype ι] [Field F]
    {M : Matrix ι ι F} {T : Set ι} {x : colOfMatrix M}
    (hx : x ∈ Submodule.span F (colStdBasis M '' T)) {i : ι} (hi : i ∉ T) : x i = 0 := by
  classical induction hx using Submodule.span_induction with
  | mem _ h => rcases h with ⟨j, hj, rfl⟩; simp [show i ≠ j from fun e ↦ hi (e ▸ hj)]
  | zero => simp | add _ _ _ _ ha hb => simp [ha, hb] | smul _ _ _ ha => simp [ha]

private theorem li_pair_of_det2_s5 {ι F : Type*} [Field F] {M : Matrix ι ι F}
    {u v : colOfMatrix M} (c₁ c₂ : ι) (hdet : u c₁ * v c₂ - u c₂ * v c₁ ≠ 0) :
    LinearIndependent F ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg m
  have h1 := congrFun hg c₁; have h2 := congrFun hg c₂
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, colOfMatrix_add_apply,
    colOfMatrix_smul_apply, colOfMatrix_zero_apply] at h1 h2
  have hg0 : g 0 = 0 := mul_right_cancel₀ hdet (by linear_combination v c₂ * h1 - v c₁ * h2)
  have hg1 : g 1 = 0 := mul_right_cancel₀ hdet (by linear_combination -u c₂ * h1 + u c₁ * h2)
  fin_cases m <;> assumption

private theorem range_vec_two_s5 {α : Type*} (u v : α) : Set.range ![u, v] = {u, v} := by
  ext z; simp; tauto

private theorem isStandardDecomp_colOfMatrix_partition {ι F : Type*} [Fintype ι] [Field F]
    (M : Matrix ι ι F) {r : ℕ} (P : Fin r → Set ι) (rep : Fin r → ι)
    (hdisj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂))
    (hcover : ∀ i : ι, ∃ k : Fin r, i ∈ P k) (hrep : ∀ k, rep k ∈ P k)
    (hsq : ∀ k, ∀ j ∈ P k,
      colStdBasis M j * colStdBasis M j = colStdBasis M (rep k) * colStdBasis M (rep k))
    (hli : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → LinearIndependent F
      ![colStdBasis M (rep k₁) * colStdBasis M (rep k₁),
        colStdBasis M (rep k₂) * colStdBasis M (rep k₂)])
    (hnz : ∀ k : Fin r, colStdBasis M (rep k) * colStdBasis M (rep k) ≠ 0) :
    IsStandardDecomp F (colOfMatrix M) (fun k ↦ Submodule.span F (colStdBasis M '' P k)) := by
  classical let b := colStdBasis M; have hb := isNaturalBasis_colStdBasis M
  have hInt : DirectSum.IsInternal fun k ↦ Submodule.span F (b '' P k) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_def.mpr fun k ↦ Disjoint.mono_right (iSup₂_le fun l hlk ↦ Submodule.span_mono <|
        Set.image_mono fun _ h ↦ Set.mem_iUnion₂.mpr ⟨l, hlk, h⟩)
        (b.linearIndependent.disjoint_span_image (Set.disjoint_left.mpr fun i hik hiU ↦
          let ⟨l, hlk, hil⟩ := Set.mem_iUnion₂.mp hiU; (hdisj l k hlk).notMem_of_mem_left hil hik)))
      (by rw [← Submodule.span_iUnion, ← Set.image_iUnion, show (⋃ k : Fin r, P k) = Set.univ from
        Set.eq_univ_of_forall fun i ↦ let ⟨k, hk⟩ := hcover i; Set.mem_iUnion.mpr ⟨k, hk⟩,
        Set.image_univ, b.span_eq])
  have hmul (k : Fin r) : NonAssocAlgebra.mulSubmodule F (Submodule.span F (b '' P k))
      (Submodule.span F (b '' P k)) = Submodule.span F {b (rep k) * b (rep k)} := by
    refine le_antisymm (NonAssocAlgebra.mulSubmodule_le_iff.mpr fun x hx y _ ↦ ?_)
      (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <| NonAssocAlgebra.mul_mem_mulSubmodule
        (Submodule.subset_span ⟨rep k, hrep k, rfl⟩) (Submodule.subset_span ⟨rep k, hrep k, rfl⟩))
    rw [hb.mul_eq_sum_repr x y]; refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hp : p ∈ P k
    · rw [hsq k p hp]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [colStdBasis_repr_apply, mem_span_basis_image_apply_eq_zero_s5 hx hp, zero_mul,
        zero_smul]; exact Submodule.zero_mem _
  rw [isStandardDecomp_iff, isStandardDecompConditions_iff]
  refine ⟨hInt, fun k ↦ IsExtendingEvolutionSubspace.of_basis_image b hb (P k),
    fun k ↦ by rw [hmul k, finrank_span_singleton (hnz k)], fun k₁ k₂ hne ↦ ?_,
    fun k₁ k₂ hne ↦ by rw [hmul k₁, hmul k₂, ← Submodule.span_union, Set.singleton_union,
      ← range_vec_two_s5, finrank_span_eq_card (hli k₁ k₂ hne), Fintype.card_fin]⟩
  rw [← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy
  rw [Submodule.mem_bot, hb.mul_eq_sum_repr x y]; refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp : p ∈ P k₁
  · rw [colStdBasis_repr_apply, colStdBasis_repr_apply, mem_span_basis_image_apply_eq_zero_s5 hy
      (Set.disjoint_left.mp (hdisj k₁ k₂ hne) hp), mul_zero, zero_smul]
  · rw [colStdBasis_repr_apply, mem_span_basis_image_apply_eq_zero_s5 hx hp, zero_mul, zero_smul]

private theorem isStandardDecomp_singletons_s5 {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F)
    (hli : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → LinearIndependent F
      ![colStdBasis M k₁ * colStdBasis M k₁, colStdBasis M k₂ * colStdBasis M k₂])
    (hnz : ∀ k : Fin n, colStdBasis M k * colStdBasis M k ≠ 0) :
    IsStandardDecomp F (colOfMatrix M) (fun k ↦ Submodule.span F (colStdBasis M '' {k})) :=
  isStandardDecomp_colOfMatrix_partition M (fun k ↦ {k}) id (fun _ _ ↦ Set.disjoint_singleton.mpr)
    (fun i ↦ ⟨i, rfl⟩) (fun _ ↦ rfl) (fun _ _ hj ↦ hj ▸ rfl) hli hnz

private theorem deltaTrace_colOfMatrix_zeroDiag_s5 {ι F : Type*} [Fintype ι] [Field F]
    (M : Matrix ι ι F) (hnd : NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M))
    {r : ℕ} (P : Fin r → Set ι) (hdisj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂))
    (hE : IsStandardDecomp F (colOfMatrix M) (fun k ↦ Submodule.span F (colStdBasis M '' P k)))
    (hdiag : ∀ k, ∀ i ∈ P k, ∀ j ∈ P k, M i j = 0) (l : List CanonicalRankOneType)
    (hl : l.Pairwise rankOneTypeGE) (hof : List.ofFn (fun k : Fin r ↦
      .O (Module.finrank F (Submodule.span F (colStdBasis M '' P k)))) = l) :
    deltaTrace F (colOfMatrix M) = l := by
  classical
  have htag (k : Fin r) : canonicalRankOneType F (AssocAlg hE.isInternal k) =
      .O (Module.finrank F (Submodule.span F (colStdBasis M '' P k))) := by
    let e := assocAlgLinearEquiv hE.isInternal k
    rw [← e.finrank_eq]
    refine canonicalRankOneType_eq_O ?_
    rw [NonAssocAlgebra.squareSubmodule_def,
      le_bot_iff.mp (NonAssocAlgebra.mulSubmodule_le_iff.mpr fun x _ y _ ↦ e.injective
        (Subtype.ext ?_))]
    rw [assocAlgLinearEquiv_mul, map_zero, Submodule.coe_zero]; funext i
    rw [colOfMatrix_zero_apply]; by_cases hi : i ∈ P k
    · have hsum := congrFun (sum_coe_decompProj hE.isInternal
        ((e x : colOfMatrix M) * (e y : colOfMatrix M))) i
      rw [colOfMatrix_sum_apply, Finset.sum_eq_single k (fun m _ hmk ↦
          mem_span_basis_image_apply_eq_zero_s5 (decompProj hE.isInternal m _).2
            (Set.disjoint_left.mp (hdisj k m hmk.symm) hi))
        fun hk ↦ (hk (Finset.mem_univ k)).elim] at hsum
      rw [hsum, colOfMatrix_mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j ∈ P k
      · rw [hdiag k i hi j hj, zero_mul]
      · rw [mem_span_basis_image_apply_eq_zero_s5 (e x).2 hj, zero_mul, mul_zero]
    · exact mem_span_basis_image_apply_eq_zero_s5 (decompProj hE.isInternal k _).2 hi
  rw [deltaTrace_eq_decompDeltaTrace (isEvolutionAlgebra_colOfMatrix M) hnd hE,
    decompDeltaTrace_def, funext htag, hof]
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) hl

section AssocDeriv

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A]
  [SMulCommClass F A A] [FiniteDimensional F A]

/-- Every derivation `D` of a finite-dimensional non-degenerate evolution algebra `A` over `F`
preserves each summand `E k` of any standard extending evolution decomposition `E` of `A`. -/
theorem derivation_maps_summand_le (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (D : TauCeti.derivationLieAlgebra F A) (k : Fin r) :
    ∀ x ∈ E k, D.1 x ∈ E k := by
  classical have hInt := hE.isInternal; have hcond := hE.conditions
  have hcomm :=
    (EvolutionAlgebra.isEvolutionAlgebra_iff_exists_basis.mp hEvo).choose_spec.choose_spec.comm
  have hmp {m : Fin r} (a : A) (hm : a ∈ E m) (w : A) : a * w = a * (decompProj hInt m w : A) := by
    conv_lhs => rw [← sum_coe_decompProj hInt w, Finset.mul_sum]
    refine Finset.sum_eq_single m (fun l _ hlm ↦ ?_) fun hm' ↦ (hm' (Finset.mem_univ m)).elim
    have hmem := NonAssocAlgebra.mul_mem_mulSubmodule hm (decompProj hInt l w).2
    rwa [hcond.mul_eq_bot m l hlm.symm, Submodule.mem_bot] at hmem
  intro x hx
  have hproj0 (j : Fin r) (hjk : j ≠ k) : decompProj hInt j (D.1 x) = 0 := by
    have hinf : NonAssocAlgebra.mulSubmodule F (E j) (E j) ⊓
        NonAssocAlgebra.mulSubmodule F (E k) (E k) = ⊥ := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq
        (NonAssocAlgebra.mulSubmodule F (E j) (E j)) (NonAssocAlgebra.mulSubmodule F (E k) (E k))
      rw [hcond.finrank_sq_sup_eq_two j k hjk, hcond.finrank_sq_eq_one j,
        hcond.finrank_sq_eq_one k] at hs; exact Submodule.finrank_eq_zero.mp (by omega)
    have hmul_Ej (v : A) (hv : v ∈ E j) : (decompProj hInt j (D.1 x) : A) * v = 0 := by
      have hxv0 : x * v = 0 := by
        have hm := NonAssocAlgebra.mul_mem_mulSubmodule hx hv
        rwa [hcond.mul_eq_bot k j hjk.symm, Submodule.mem_bot] at hm
      have hleib := TauCeti.derivationLieAlgebra.leibniz D x v; rw [hxv0, map_zero] at hleib
      have hDx : D.1 x * v = (decompProj hInt j (D.1 x) : A) * v := by
        rw [hcomm (D.1 x) v, hmp v hv (D.1 x), hcomm]
      have hneg : (decompProj hInt j (D.1 x) : A) * v = -(x * (decompProj hInt k (D.1 v) : A)) :=
        eq_neg_of_add_eq_zero_left (by rw [← hDx, ← hmp x hx (D.1 v), ← hleib])
      rw [← Submodule.mem_bot (R := F), ← hinf]
      exact ⟨NonAssocAlgebra.mul_mem_mulSubmodule (decompProj hInt j (D.1 x)).2 hv, hneg ▸
        Submodule.neg_mem _ (NonAssocAlgebra.mul_mem_mulSubmodule hx (decompProj hInt k _).2)⟩
    have hann : (decompProj hInt j (D.1 x) : A) ∈ NonAssocAlgebra.annihilator F A :=
      NonAssocAlgebra.mem_annihilator_iff.mpr fun y ↦
        have hy : (decompProj hInt j (D.1 x) : A) * y = 0 := by
          rw [hmp _ (decompProj hInt j (D.1 x)).2 y]; exact hmul_Ej _ (decompProj hInt j y).2
        ⟨hy, hcomm y _ ▸ hy⟩
    rw [(NonAssocAlgebra.isNonDegenerate_iff F A).mp hnd, Submodule.mem_bot] at hann
    exact Subtype.ext hann
  rw [← sum_coe_decompProj hInt (D.1 x), Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [hproj0 j hjk, Submodule.coe_zero]) (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  exact (decompProj hInt k (D.1 x)).2

private theorem decompProj_derivation (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (D : TauCeti.derivationLieAlgebra F A) (k : Fin r) (z : A) :
    (decompProj hE.isInternal k (D.1 z) : A) = D.1 (decompProj hE.isInternal k z : A) := by
  have hm (j : Fin r) :=
    derivation_maps_summand_le hEvo hnd hE D j _ (decompProj hE.isInternal j z).2
  conv_lhs => rw [← sum_coe_decompProj hE.isInternal z]
  rw [map_sum, map_sum, Finset.sum_eq_single k (fun j _ hjk ↦
      decompProj_mem_of_ne hE.isInternal hjk (hm j)) (fun hk ↦ (hk (Finset.mem_univ k)).elim),
    decompProj_mem_self hE.isInternal (hm k)]

/-- Restriction of a derivation `D` of `A` to `AssocAlg hE.isInternal k`. -/
noncomputable def restrictDerivation (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (D : TauCeti.derivationLieAlgebra F A) (k : Fin r) :
    Module.End F (AssocAlg hE.isInternal k) :=
  (assocAlgLinearEquiv hE.isInternal k).symm.toLinearMap ∘ₗ
    D.1.restrict (derivation_maps_summand_le hEvo hnd hE D k) ∘ₗ
    (assocAlgLinearEquiv hE.isInternal k).toLinearMap

theorem restrictDerivation_def (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (D : TauCeti.derivationLieAlgebra F A) (k : Fin r) :
    restrictDerivation hEvo hnd hE D k = (assocAlgLinearEquiv hE.isInternal k).symm.toLinearMap ∘ₗ
      D.1.restrict (derivation_maps_summand_le hEvo hnd hE D k) ∘ₗ
      (assocAlgLinearEquiv hE.isInternal k).toLinearMap := (rfl)

@[simp, grind =] theorem restrictDerivation_apply (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (D : TauCeti.derivationLieAlgebra F A) (k : Fin r)
    (x : AssocAlg hE.isInternal k) :
    (assocAlgLinearEquiv hE.isInternal k (restrictDerivation hEvo hnd hE D k x) : A) =
      D.1 (assocAlgLinearEquiv hE.isInternal k x : A) := by rw [restrictDerivation_def]; simp

/-- Theorem: the restriction `restrictDerivation hEvo hnd hE D k` is a derivation
of the `k`-th associated algebra `AssocAlg hE.isInternal k`. -/
theorem restrictDerivation_mem_derivationLieAlgebra
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r : ℕ} {E : Fin r → Submodule F A} (hE : IsStandardDecomp F A E)
    (D : TauCeti.derivationLieAlgebra F A) (k : Fin r) :
    restrictDerivation hEvo hnd hE D k ∈
      TauCeti.derivationLieAlgebra F (AssocAlg hE.isInternal k) := by
  rw [TauCeti.mem_derivationLieAlgebra]; intro x y
  refine (assocAlgLinearEquiv hE.isInternal k).injective (Subtype.ext ?_)
  rw [restrictDerivation_apply, map_add, Submodule.coe_add, assocAlgLinearEquiv_mul,
    assocAlgLinearEquiv_mul, assocAlgLinearEquiv_mul, restrictDerivation_apply,
    restrictDerivation_apply, ← decompProj_derivation hEvo hnd hE D k,
    TauCeti.derivationLieAlgebra.leibniz D, map_add, Submodule.coe_add]

private theorem restrictDerivation_isUnit_det (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (D : TauCeti.derivationLieAlgebra F A)
    (hdet : IsUnit (LinearMap.det D.1)) (k : Fin r) :
    IsUnit (LinearMap.det (restrictDerivation hEvo hnd hE D k)) := by
  have hD := (Module.End.isUnit_iff D.1).mp ((LinearMap.isUnit_iff_isUnit_det D.1).mpr hdet)
  refine (LinearMap.isUnit_iff_isUnit_det _).mp ((Module.End.isUnit_iff _).mpr ⟨fun x y hxy ↦ ?_,
    fun y ↦ ?_⟩)
  · refine (assocAlgLinearEquiv hE.isInternal k).injective (Subtype.ext (hD.1 ?_))
    have h := congrArg (fun z ↦ (assocAlgLinearEquiv hE.isInternal k z : A)) hxy
    rwa [restrictDerivation_apply, restrictDerivation_apply] at h
  · obtain ⟨z, hz⟩ := hD.2 (assocAlgLinearEquiv hE.isInternal k y : A)
    have hzp : (decompProj hE.isInternal k z : A) = z := hD.1 <| by
      rw [← decompProj_derivation hEvo hnd hE D k z, hz,
        decompProj_mem_self hE.isInternal (assocAlgLinearEquiv hE.isInternal k y).2]
    refine ⟨(assocAlgLinearEquiv hE.isInternal k).symm ⟨z, hzp ▸ (decompProj hE.isInternal k z).2⟩,
      (assocAlgLinearEquiv hE.isInternal k).injective (Subtype.ext ?_)⟩
    rw [restrictDerivation_apply]; simpa using hz

end AssocDeriv

private theorem colOfMatrix_der_rhs_s5 {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]
    {M : Matrix ι ι F} (D : Module.End F (colOfMatrix M)) (p q r : ι) :
    (D (colStdBasis M p) * colStdBasis M q + colStdBasis M p * D (colStdBasis M q)) r =
      derMatrix D q p * M r q + derMatrix D p q * M r p := by
  rw [colOfMatrix_add_apply, colOfMatrix_mul_apply, colOfMatrix_mul_apply,
    Finset.sum_eq_single q (fun _ _ h ↦ by simp [colStdBasis_apply, h]) (by simp),
    Finset.sum_eq_single p (fun _ _ h ↦ by simp [colStdBasis_apply, h]) (by simp)]
  simp [colStdBasis_apply, mul_comm]

private theorem mem_derivationLieAlgebra_colOfMatrix_iff_s5 {ι F : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing F] {M : Matrix ι ι F} (D : Module.End F (colOfMatrix M)) :
    D ∈ TauCeti.derivationLieAlgebra F (colOfMatrix M) ↔
      (∀ p q : ι, p ≠ q → ∀ r : ι, derMatrix D q p * M r q + derMatrix D p q * M r p = 0) ∧
      (∀ i r : ι, (derMatrix D * M) r i = (2 : F) * derMatrix D i i * M r i) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  have hb : (∀ x y : colOfMatrix M, D (x * y) = D x * y + x * D y) ↔ ∀ p q : ι,
      D (colStdBasis M p * colStdBasis M q) =
        D (colStdBasis M p) * colStdBasis M q + colStdBasis M p * D (colStdBasis M q) := by
    refine ⟨fun h p q ↦ h _ _, fun h x y ↦ ?_⟩; let b := colStdBasis M
    rw [colOfMatrix_mul_eq_sum_basis x y, map_sum]
    conv_rhs => rw [(b.sum_repr x).symm, (b.sum_repr y).symm]
    rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [map_smul, map_smul, map_smul, h p q, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul]
  have hs (i r : ι) : (∑ k : ι, M k i * D (colStdBasis M k) r) = (derMatrix D * M) r i := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← derMatrix_apply]; ring
  rw [hb]; refine ⟨fun h ↦ ⟨fun p q hpq r ↦ ?_, fun i r ↦ ?_⟩, fun ⟨hoff, heig⟩ p q ↦ ?_⟩
  · have h0 := congrFun (h p q) r; rw [isNaturalBasis_colStdBasis _ p q hpq, map_zero,
      colOfMatrix_zero_apply, colOfMatrix_der_rhs_s5] at h0; exact h0.symm
  · have hi := congrFun (h i i) r; rw [mul_self_eq_sum_colStructureMatrix (colStdBasis M) i,
      colStructureMatrix_stdBasis, map_sum, colOfMatrix_sum_apply, colOfMatrix_der_rhs_s5] at hi
    simp only [map_smul, colOfMatrix_smul_apply] at hi; rw [hs] at hi; exact hi.trans (by ring)
  · funext r; rw [colOfMatrix_der_rhs_s5]; by_cases hpq : p = q
    · subst hpq; rw [mul_self_eq_sum_colStructureMatrix (colStdBasis M) p,
        colStructureMatrix_stdBasis, map_sum, colOfMatrix_sum_apply]
      simp only [map_smul, colOfMatrix_smul_apply]; rw [hs, heig p r]; ring
    · rw [isNaturalBasis_colStdBasis _ p q hpq, map_zero, colOfMatrix_zero_apply]
      exact (hoff p q hpq r).symm

private theorem linearIndependent_pair_of_finrank_span_eq_two_s5 {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {u v : V}
    (h : Module.finrank F (Submodule.span F {u, v}) = 2) : LinearIndependent F ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg m
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg; by_contra hm
  have hfin {a b : V} {c d : F} (hc : c ≠ 0) (heq : c • a + d • b = 0) :
      Module.finrank F (Submodule.span F {a, b}) ≤ 1 := by
    have hle : Submodule.span F {a, b} ≤ Submodule.span F {b} := Submodule.span_le.mpr <|
      Set.pair_subset ((show a = -(c⁻¹ * d) • b by
        simpa [smul_smul, hc] using congrArg (c⁻¹ • ·) (eq_neg_of_add_eq_zero_left heq)) ▸
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.mem_span_singleton_self _)
    refine (Submodule.finrank_mono hle).trans ?_
    rcases eq_or_ne b 0 with rfl | hb
    · rw [Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hb).le
  fin_cases m
  · have := hfin hm hg; omega
  · have := Set.pair_comm u v ▸ hfin hm (add_comm (g 0 • u) _ ▸ hg); omega

section BlockMatrix

variable {F : Type*} [Field F]

/-- For a block-trace structure matrix `M`, `derMatrix D` is block-diagonal
(`derMatrix D ⟨k₁, i⟩ ⟨k₂, j⟩ = 0` for `k₁ ≠ k₂`). -/
theorem derMatrix_block_offDiag_eq_zero {iRoot : F} {τ : List CanonicalRankOneType}
    {M : Matrix (BlockIdx τ) (BlockIdx τ) F} (hM : IsBlockTraceMatrix F iRoot τ M)
    (D : TauCeti.derivationLieAlgebra F (colOfMatrix M)) {k₁ k₂ : Fin τ.length} (hk : k₁ ≠ k₂)
    (i : Fin (τ.get k₁).dim) (j : Fin (τ.get k₂).dim) : derMatrix D.1 ⟨k₁, i⟩ ⟨k₂, j⟩ = 0 := by
  have hm := ((mem_derivationLieAlgebra_colOfMatrix_iff_s5 D.1).mp D.2).1 ⟨k₂, j⟩ ⟨k₁, i⟩
    fun h ↦ hk (congrArg Sigma.fst h).symm
  have hli := linearIndependent_pair_of_finrank_span_eq_two_s5
    (((isBlockTraceMatrix_iff).mp hM).2.2.2 k₁ k₂ hk i j)
  have hc : derMatrix D.1 ⟨k₁, i⟩ ⟨k₂, j⟩ • (colStdBasis M ⟨k₁, i⟩ * colStdBasis M ⟨k₁, i⟩) +
      derMatrix D.1 ⟨k₂, j⟩ ⟨k₁, i⟩ • (colStdBasis M ⟨k₂, j⟩ * colStdBasis M ⟨k₂, j⟩) = 0 :=
    funext fun r ↦ by
      change derMatrix D.1 ⟨k₁, i⟩ ⟨k₂, j⟩ * (colStdBasis M ⟨k₁, i⟩ * colStdBasis M ⟨k₁, i⟩) r +
        derMatrix D.1 ⟨k₂, j⟩ ⟨k₁, i⟩ * (colStdBasis M ⟨k₂, j⟩ * colStdBasis M ⟨k₂, j⟩) r = 0
      rw [colStdBasis_mul_self_apply, colStdBasis_mul_self_apply]; exact hm r
  simpa using Fintype.linearIndependent_iff.mp hli
    ![derMatrix D.1 ⟨k₁, i⟩ ⟨k₂, j⟩, derMatrix D.1 ⟨k₂, j⟩ ⟨k₁, i⟩]
    (by simpa [Fin.sum_univ_two] using hc) 0

/-- Over `ringChar F ≠ 2`, for `IsBlockTraceMatrix F iRoot τ M` and any derivation `D`:
(1) diagonal entries are constant per block `k`, (2) off-diagonal entries within each block are
skew-symmetric, and (3) `e_{k, i}²` is an eigenvector of `D` with eigenvalue `2 * d_k`. -/
theorem derMatrix_block_diag_const_and_skew (hchar : ringChar F ≠ 2) {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hM : IsBlockTraceMatrix F iRoot τ M) (D : TauCeti.derivationLieAlgebra F (colOfMatrix M)) :
    (∀ (k : Fin τ.length) (i j : Fin (τ.get k).dim),
      derMatrix D.1 ⟨k, i⟩ ⟨k, i⟩ = derMatrix D.1 ⟨k, j⟩ ⟨k, j⟩) ∧
    (∀ (k : Fin τ.length) (i j : Fin (τ.get k).dim), i ≠ j →
      derMatrix D.1 ⟨k, i⟩ ⟨k, j⟩ = -derMatrix D.1 ⟨k, j⟩ ⟨k, i⟩) ∧
    (∀ (k₁ k₂ : Fin τ.length) (i : Fin (τ.get k₁).dim) (j j₀ : Fin (τ.get k₂).dim),
      (derMatrix D.1 * M) ⟨k₁, i⟩ ⟨k₂, j⟩ =
        2 * derMatrix D.1 ⟨k₂, j₀⟩ ⟨k₂, j₀⟩ * M ⟨k₁, i⟩ ⟨k₂, j⟩) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hiff := (mem_derivationLieAlgebra_colOfMatrix_iff_s5 D.1).mp D.2
  have hM' := (isBlockTraceMatrix_iff).mp hM; have hrep := (hasRepeatedBlockCols_iff).mp hM'.2.1
  have hcol : ∀ p, ∃ r, M r p ≠ 0 := (isNonDegenerate_colOfMatrix_iff M).mp hM'.2.2.1
  have hdiag (k : Fin τ.length) (i j : Fin (τ.get k).dim) :
      derMatrix D.1 ⟨k, i⟩ ⟨k, i⟩ = derMatrix D.1 ⟨k, j⟩ ⟨k, j⟩ := by
    obtain ⟨r, hr⟩ := hcol ⟨k, i⟩
    have hm : (derMatrix D.1 * M) r ⟨k, j⟩ = (derMatrix D.1 * M) r ⟨k, i⟩ := by
      rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hrep]
    have h2' := hiff.2 ⟨k, j⟩ r; rw [hm, hiff.2 ⟨k, i⟩ r, hrep r k j i] at h2'
    exact mul_left_cancel₀ h2 (mul_right_cancel₀ hr h2')
  refine ⟨hdiag, fun k i j hij ↦ ?_,
    fun k₁ k₂ i j j₀ ↦ by rw [hiff.2 ⟨k₂, j⟩ ⟨k₁, i⟩, hdiag k₂ j j₀]⟩
  obtain ⟨r, hr⟩ := hcol ⟨k, i⟩
  have h := hiff.1 ⟨k, j⟩ ⟨k, i⟩ (fun h' ↦ hij (eq_of_heq (Sigma.mk.inj h').2).symm) r
  rw [hrep r k j i] at h; exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp (by linear_combination h : (_ + _) * M r ⟨k, i⟩ = 0)).resolve_right hr)

/-- The `k`-th diagonal block of `derMatrix D` as an endomorphism of `(τ.get k).toAlg F iRoot`. -/
noncomputable def blockDerMap (iRoot : F) {τ : List CanonicalRankOneType}
    {M : Matrix (BlockIdx τ) (BlockIdx τ) F} (D : Module.End F (colOfMatrix M))
    (k : Fin τ.length) : Module.End F ((τ.get k).toAlg F iRoot) :=
  Matrix.toLin (colStdBasis _) (colStdBasis _)
    (Matrix.of fun i j : Fin (τ.get k).dim ↦ derMatrix D ⟨k, i⟩ ⟨k, j⟩)

theorem blockDerMap_def (iRoot : F) {τ : List CanonicalRankOneType}
    {M : Matrix (BlockIdx τ) (BlockIdx τ) F} (D : Module.End F (colOfMatrix M))
    (k : Fin τ.length) : blockDerMap iRoot D k = Matrix.toLin (colStdBasis _) (colStdBasis _)
      (Matrix.of fun i j : Fin (τ.get k).dim ↦ derMatrix D ⟨k, i⟩ ⟨k, j⟩) := (rfl)

theorem blockDerMap_apply (iRoot : F) {τ : List CanonicalRankOneType}
    {M : Matrix (BlockIdx τ) (BlockIdx τ) F} (D : Module.End F (colOfMatrix M))
    (k : Fin τ.length) (i j : Fin (τ.get k).dim) :
    derMatrix (blockDerMap iRoot D k) i j = derMatrix D ⟨k, i⟩ ⟨k, j⟩ := by
  rw [blockDerMap_def, derMatrix_def, LinearMap.toMatrix_toLin]; rfl

/-- Matrix version of Theorem: if `M` satisfies `IsBlockTraceMatrix F iRoot τ M`,
then `blockDerMap iRoot D.1 k` is a derivation of `(τ.get k).toAlg F iRoot`. -/
theorem blockDerMap_mem_derivationLieAlgebra (hchar : ringChar F ≠ 2) {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hM : IsBlockTraceMatrix F iRoot τ M) (D : TauCeti.derivationLieAlgebra F (colOfMatrix M))
    (k : Fin τ.length) :
    blockDerMap iRoot D.1 k ∈ TauCeti.derivationLieAlgebra F ((τ.get k).toAlg F iRoot) := by
  have hM' := (isBlockTraceMatrix_iff).mp hM; have hrep := (hasRepeatedBlockCols_iff).mp hM'.2.1
  rcases derMatrix_block_diag_const_and_skew hchar hM D with ⟨_, hskew, heig⟩
  rw [mem_derivationLieAlgebra_colOfMatrix_iff_s5]; refine ⟨fun p q hpq r ↦ ?_, fun i r ↦ ?_⟩
  · simp only [blockDerMap_apply, ← hM'.1 k r p, ← hM'.1 k r q, hrep ⟨k, r⟩ k p q]
    rw [hskew k p q hpq]; ring
  · have hlhs : (derMatrix (blockDerMap iRoot D.1 k) * (τ.get k).toMatrix F iRoot) r i =
        (derMatrix D.1 * M) ⟨k, r⟩ ⟨k, i⟩ := by
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        Fintype.sum_eq_single k fun k' hk' ↦ Finset.sum_eq_zero fun s _ ↦ by
          rw [derMatrix_block_offDiag_eq_zero hM D hk'.symm r s, zero_mul]]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [blockDerMap_apply, hM'.1 k s i]
    rw [hlhs, heig k k r i i, blockDerMap_apply, hM'.1 k r i]

/-- Endomorphism of `colOfMatrix M` induced by a block-diagonal tuple of block maps `B k`. -/
noncomputable def blockDiagDerMap (iRoot : F) {τ : List CanonicalRankOneType}
    (M : Matrix (BlockIdx τ) (BlockIdx τ) F)
    (B : ∀ k : Fin τ.length, Module.End F ((τ.get k).toAlg F iRoot)) :
    Module.End F (colOfMatrix M) :=
  Matrix.toLin (colStdBasis M) (colStdBasis M) (Matrix.blockDiagonal' fun k ↦ derMatrix (B k))

theorem blockDiagDerMap_def (iRoot : F) {τ : List CanonicalRankOneType}
    (M : Matrix (BlockIdx τ) (BlockIdx τ) F)
    (B : ∀ k : Fin τ.length, Module.End F ((τ.get k).toAlg F iRoot)) :
    blockDiagDerMap iRoot M B = Matrix.toLin (colStdBasis M) (colStdBasis M)
      (Matrix.blockDiagonal' fun k ↦ derMatrix (B k)) := (rfl)

@[simp, grind =] theorem blockDiagDerMap_apply (iRoot : F) {τ : List CanonicalRankOneType}
    (M : Matrix (BlockIdx τ) (BlockIdx τ) F)
    (B : ∀ k : Fin τ.length, Module.End F ((τ.get k).toAlg F iRoot)) :
    derMatrix (blockDiagDerMap iRoot M B) = Matrix.blockDiagonal' fun k ↦ derMatrix (B k) := by
  rw [blockDiagDerMap_def, derMatrix_def, LinearMap.toMatrix_toLin]

/-- Converse characterization (`main.tex:1676`): `blockDiagDerMap iRoot M B` is a derivation iff
each `B k` has constant diagonal `d k`, skew-symmetric off-diagonal, and the eigenvector rule. -/
theorem blockDiagDerMap_mem_derivationLieAlgebra_iff (hchar : ringChar F ≠ 2) {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hM : IsBlockTraceMatrix F iRoot τ M)
    (B : ∀ k : Fin τ.length, Module.End F ((τ.get k).toAlg F iRoot)) :
    blockDiagDerMap iRoot M B ∈ TauCeti.derivationLieAlgebra F (colOfMatrix M) ↔
      (∃ d : Fin τ.length → F,
        (∀ (k : Fin τ.length) (i : Fin (τ.get k).dim), derMatrix (B k) i i = d k) ∧
        (∀ (k : Fin τ.length) (i j : Fin (τ.get k).dim), i ≠ j →
          derMatrix (B k) i j = -derMatrix (B k) j i) ∧
        (∀ (k₁ k₂ : Fin τ.length) (i : Fin (τ.get k₁).dim) (j : Fin (τ.get k₂).dim),
          (derMatrix (blockDiagDerMap iRoot M B) * M) ⟨k₁, i⟩ ⟨k₂, j⟩ =
            2 * d k₂ * M ⟨k₁, i⟩ ⟨k₂, j⟩)) := by
  have hrep := (hasRepeatedBlockCols_iff).mp ((isBlockTraceMatrix_iff).mp hM).2.1
  constructor
  · intro hder
    rcases derMatrix_block_diag_const_and_skew hchar hM ⟨blockDiagDerMap iRoot M B, hder⟩ with
      ⟨hdiag, hskew, heig⟩
    refine ⟨fun k ↦ if h : 0 < (τ.get k).dim then derMatrix (B k) ⟨0, h⟩ ⟨0, h⟩ else 0,
      fun k i ↦ ?_, fun k i j hij ↦ ?_, fun k₁ k₂ i j ↦ ?_⟩
    · have h' := hdiag k i ⟨0, i.pos⟩; rw [blockDiagDerMap_apply,
        Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq] at h'
      dsimp only; split_ifs with h; exacts [h', absurd i.pos h]
    · have h' := hskew k i j hij; rw [blockDiagDerMap_apply,
        Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq] at h'; exact h'
    · have h' := heig k₁ k₂ i j ⟨0, j.pos⟩; rw [blockDiagDerMap_apply,
        Matrix.blockDiagonal'_apply_eq] at h'; rw [blockDiagDerMap_apply]
      dsimp only; split_ifs with h; exacts [h', absurd j.pos h]
  · rintro ⟨d, hdiag, hskew, heig⟩
    rw [mem_derivationLieAlgebra_colOfMatrix_iff_s5, blockDiagDerMap_apply]
    refine ⟨fun ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hpq ⟨kr, ir⟩ ↦ ?_, fun ⟨k, j⟩ ⟨kr, ir⟩ ↦ ?_⟩
    · by_cases hk : k₁ = k₂
      · subst hk; simp only [Matrix.blockDiagonal'_apply_eq]
        rw [hskew k₁ i₂ i₁ fun h ↦ hpq (congrArg (Sigma.mk k₁) h.symm), hrep ⟨kr, ir⟩ k₁ i₂ i₁]
        ring
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk,
          Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk)]
    · have he := heig kr k ir j; rw [blockDiagDerMap_apply] at he
      rw [Matrix.blockDiagonal'_apply_eq, hdiag k j]; exact he

/-- Direct-sum converse (`main.tex:1676`): when `M` is block-diagonal, any tuple of derivations
`B k` of `(τ.get k).toAlg F iRoot` combines via `blockDiagDerMap` into a derivation. -/
theorem blockDiagDerMap_mem_derivationLieAlgebra_of_blockDiagonal (hchar : ringChar F ≠ 2)
    {iRoot : F} {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hM : IsBlockTraceMatrix F iRoot τ M)
    (hblock : ∀ (k₁ k₂ : Fin τ.length), k₁ ≠ k₂ →
      ∀ (i : Fin (τ.get k₁).dim) (j : Fin (τ.get k₂).dim), M ⟨k₁, i⟩ ⟨k₂, j⟩ = 0)
    (B : ∀ k : Fin τ.length, Module.End F ((τ.get k).toAlg F iRoot))
    (hB : ∀ k : Fin τ.length, B k ∈ TauCeti.derivationLieAlgebra F ((τ.get k).toAlg F iRoot)) :
    blockDiagDerMap iRoot M B ∈ TauCeti.derivationLieAlgebra F (colOfMatrix M) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hM' := (isBlockTraceMatrix_iff).mp hM; have hrep := (hasRepeatedBlockCols_iff).mp hM'.2.1
  have hnz (k : Fin τ.length) (j : Fin (τ.get k).dim) :
      ∃ i : Fin (τ.get k).dim, (τ.get k).toMatrix F iRoot i j ≠ 0 := by
    obtain ⟨⟨k', i⟩, hki⟩ := (isNonDegenerate_colOfMatrix_iff M).mp hM'.2.2.1 ⟨k, j⟩
    obtain rfl : k' = k := by by_contra hne; exact hki (hblock k' k hne i j)
    exact ⟨i, by rw [← hM'.1 k' i j]; exact hki⟩
  let d (k : Fin τ.length) : F :=
    if h : 0 < (τ.get k).dim then derMatrix (B k) ⟨0, h⟩ ⟨0, h⟩ else 0
  have hBiff (k : Fin τ.length) := (mem_derivationLieAlgebra_colOfMatrix_iff_s5 (B k)).mp (hB k)
  rw [blockDiagDerMap_mem_derivationLieAlgebra_iff hchar hM]
  have hdiag (k : Fin τ.length) (i : Fin (τ.get k).dim) : derMatrix (B k) i i = d k := by
    obtain ⟨r, hr⟩ := hnz k i
    have hc (s : Fin (τ.get k).dim) : (τ.get k).toMatrix F iRoot s i =
        (τ.get k).toMatrix F iRoot s ⟨0, i.pos⟩ := by
      rw [← hM'.1 k s i, ← hM'.1 k s ⟨0, i.pos⟩]; exact hrep ⟨k, s⟩ k i ⟨0, i.pos⟩
    have hm : (derMatrix (B k) * (τ.get k).toMatrix F iRoot) r i =
        (derMatrix (B k) * (τ.get k).toMatrix F iRoot) r ⟨0, i.pos⟩ := by
      rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hc s]
    have h1 := (hBiff k).2 i r; rw [hm, (hBiff k).2 ⟨0, i.pos⟩ r, ← hc r] at h1
    dsimp only [d]; split_ifs with h
    exacts [mul_left_cancel₀ h2 (mul_right_cancel₀ hr h1.symm), absurd i.pos h]
  refine ⟨d, hdiag, fun k i j hij ↦ ?_, fun k₁ k₂ i j ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hnz k i; have h := (hBiff k).1 j i hij.symm r
    rw [← hM'.1 k r j, ← hM'.1 k r i, hrep ⟨k, r⟩ k j i, hM'.1 k r i] at h
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by linear_combination h :
      (derMatrix (B k) i j + derMatrix (B k) j i) *
        (τ.get k).toMatrix F iRoot r i = 0)).resolve_right hr)
  · rw [blockDiagDerMap_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
      Fintype.sum_eq_single k₁ fun k' hk' ↦ Finset.sum_eq_zero fun s _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk'.symm, zero_mul]]
    by_cases hk : k₁ = k₂
    · subst hk; have hsum : (∑ s : Fin (τ.get k₁).dim, (Matrix.blockDiagonal' fun k ↦
          derMatrix (B k)) ⟨k₁, i⟩ ⟨k₁, s⟩ * M ⟨k₁, s⟩ ⟨k₁, j⟩) =
          (derMatrix (B k₁) * (τ.get k₁).toMatrix F iRoot) i j := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun s _ ↦ by
          rw [Matrix.blockDiagonal'_apply_eq, hM'.1 k₁ s j]
      rw [hsum, (hBiff k₁).2 j i, hdiag k₁ j, hM'.1 k₁ i j]
    · simp only [hblock k₁ k₂ hk i j, mul_zero]; exact Finset.sum_eq_zero fun s _ ↦ by
        change (Matrix.blockDiagonal' fun k ↦ derMatrix (B k)) ⟨k₁, i⟩ ⟨k₁, s⟩ *
          M ⟨k₁, s⟩ ⟨k₂, j⟩ = 0; rw [hblock k₁ k₂ hk s j, mul_zero]

/-- Counterexample (`main.tex:1676`): for `e₀² = e₁, e₁² = e₀`, `D = diag(1, 0)` restricts to
derivations on both `O₁` associated algebras yet is not a derivation of `A`. -/
theorem converse_deri_counterexample :
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let D : Module.End F (colOfMatrix M) := Matrix.toLin (colStdBasis M) (colStdBasis M)
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0)
    NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M) ∧
    deltaTrace F (colOfMatrix M) = [.O 1, .O 1] ∧
    (∀ D₀ : Module.End F (matZeroAlg F 1), D₀ ∈ TauCeti.derivationLieAlgebra F (matZeroAlg F 1)) ∧
    D ∉ TauCeti.derivationLieAlgebra F (colOfMatrix M) := by
  intro M D
  have hnd : NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M) :=
    (isNonDegenerate_colOfMatrix_iff M).mpr fun j ↦ by
      fin_cases j <;> [exact ⟨1, by simp [M]⟩; exact ⟨0, by simp [M]⟩]
  have hE := isStandardDecomp_singletons_s5 M
    (fun k₁ k₂ hne ↦ li_pair_of_det2_s5 0 1
      (by fin_cases k₁ <;> fin_cases k₂ <;> first | exact (hne rfl).elim | simp [M]))
    (fun k ↦ funext_iff.not.mpr (by
      push Not; fin_cases k <;> [exact ⟨1, by simp [M]⟩; exact ⟨0, by simp [M]⟩]))
  have htr : deltaTrace F (colOfMatrix M) = [.O 1, .O 1] := deltaTrace_colOfMatrix_zeroDiag_s5 M
    hnd (fun k ↦ {k}) (fun _ _ ↦ Set.disjoint_singleton.mpr) hE
    (fun k i hi j hj ↦ by rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj]; simp [M])
    [.O 1, .O 1] (by decide) (by
      have hdim (k : Fin 2) : Module.finrank F (Submodule.span F (colStdBasis M '' {k})) = 1 := by
        rw [Set.image_singleton, finrank_span_singleton ((colStdBasis M).ne_zero k)]
      simp [List.ofFn_succ, hdim])
  refine ⟨hnd, htr, fun D₀ ↦ (TauCeti.mem_derivationLieAlgebra).mpr fun x y ↦ by simp,
    fun hmem ↦ ?_⟩
  have hder := ((mem_derivationLieAlgebra_colOfMatrix_iff_s5 D).mp hmem).2 1 0
  rw [show derMatrix D = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : F) else 0 from
    by rw [derMatrix_def, LinearMap.toMatrix_toLin], Matrix.mul_apply, Fin.sum_univ_two] at hder
  simp [M] at hder

end BlockMatrix

end BlockStructure

/-! ### 2. Non-singular 3D derivation example and corollary (`main.tex:1730–1738`) -/

section NonSingularCorollary

/-- Structure matrix `e₀² = e₂, e₁² = e₂, e₂² = e₀ + iRoot • e₁` (`main.tex:1730–1733`). -/
def nonSingularDerExampleMatrix (F : Type*) [Zero F] [One F] (iRoot : F) :
    Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j ↦ match i.val, j.val with
  | 0, 2 => 1 | 1, 2 => iRoot | 2, 0 => 1 | 2, 1 => 1 | _, _ => 0

theorem nonSingularDerExampleMatrix_def (F : Type*) [Zero F] [One F] (iRoot : F) :
    nonSingularDerExampleMatrix F iRoot = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 2 => 1 | 1, 2 => iRoot | 2, 0 => 1 | 2, 1 => 1 | _, _ => 0 := (rfl)

@[simp, grind =] theorem nonSingularDerExampleMatrix_apply {F : Type*} [Zero F] [One F]
    (iRoot : F) (i j : Fin 3) : nonSingularDerExampleMatrix F iRoot i j = match i.val, j.val with
      | 0, 2 => 1 | 1, 2 => iRoot | 2, 0 => 1 | 2, 1 => 1 | _, _ => 0 := (rfl)

/-- Matrix `[[1, -3 * iRoot, 0], [3 * iRoot, 1, 0], [0, 0, 2]]` of a non-singular derivation. -/
def nonSingularDerExampleMatDer (F : Type*) [Ring F] (iRoot : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => -3 * iRoot | 1, 0 => 3 * iRoot | 1, 1 => 1 | 2, 2 => 2 | _, _ => 0

theorem nonSingularDerExampleMatDer_def (F : Type*) [Ring F] (iRoot : F) :
    nonSingularDerExampleMatDer F iRoot = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => -3 * iRoot | 1, 0 => 3 * iRoot | 1, 1 => 1 | 2, 2 => 2 | _, _ => 0 :=
  (rfl)

@[simp, grind =] theorem nonSingularDerExampleMatDer_apply {F : Type*} [Ring F] (iRoot : F)
    (i j : Fin 3) : nonSingularDerExampleMatDer F iRoot i j = match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => -3 * iRoot | 1, 0 => 3 * iRoot | 1, 1 => 1 | 2, 2 => 2 | _, _ => 0 :=
  (rfl)

/-- `colOfMatrix (nonSingularDerExampleMatrix F iRoot)` is non-degenerate over any field `F`. -/
theorem isNonDegenerate_nonSingularDerExample {F : Type*} [Field F] (iRoot : F) :
    NonAssocAlgebra.IsNonDegenerate F (colOfMatrix (nonSingularDerExampleMatrix F iRoot)) :=
  (isNonDegenerate_colOfMatrix_iff _).mpr fun j ↦ by
    fin_cases j <;> [exact ⟨2, by simp⟩; exact ⟨2, by simp⟩; exact ⟨0, by simp⟩]

/-- `colOfMatrix (nonSingularDerExampleMatrix F iRoot)` has `Δ`-trace `[.O 2, .O 1]`. -/
theorem deltaTrace_nonSingularDerExample {F : Type*} [Field F] (iRoot : F) :
    deltaTrace F (colOfMatrix (nonSingularDerExampleMatrix F iRoot)) = [.O 2, .O 1] := by
  let M := nonSingularDerExampleMatrix F iRoot; let b := colStdBasis M
  let P : Fin 2 → Set (Fin 3) := fun k ↦ if k = 0 then {0, 1} else {2}
  let rep : Fin 2 → Fin 3 := fun k ↦ if k = 0 then 0 else 2
  have hdisj : ∀ k₁ k₂ : Fin 2, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂) := fun k₁ k₂ hk ↦
    Set.disjoint_left.mpr fun i h1 h2 ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> first | exact hk rfl | (fin_cases i <;> simp [P] at h1 h2)
  have hE := isStandardDecomp_colOfMatrix_partition M P rep hdisj
    (fun i ↦ by fin_cases i <;> [exact ⟨0, by simp [P]⟩; exact ⟨0, by simp [P]⟩;
      exact ⟨1, by simp [P]⟩])
    (fun k ↦ by fin_cases k <;> simp [P, rep])
    (fun k j hj ↦ by
      fin_cases k <;> fin_cases j <;> simp [P] at hj
      · rfl
      · funext r; fin_cases r <;> simp [M, rep]
      · rfl)
    (fun k₁ k₂ hne ↦ li_pair_of_det2_s5 2 0
      (by fin_cases k₁ <;> fin_cases k₂ <;> first | exact (hne rfl).elim | simp [rep, M]))
    (fun k ↦ funext_iff.not.mpr (by
      push Not; fin_cases k <;> [exact ⟨2, by simp [rep, M]⟩; exact ⟨0, by simp [rep, M]⟩]))
  have hfin (k : Fin 2) :
      Module.finrank F (Submodule.span F (colStdBasis M '' P k)) = if k = 0 then 2 else 1 := by
    fin_cases k
    · have hli : LinearIndependent F ![b 0, b 1] := by
        rw [show ![b 0, b 1] = b ∘ ![0, 1] by ext i; fin_cases i <;> rfl]
        exact b.linearIndependent.comp _ fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all
      change Module.finrank F (Submodule.span F (b '' {0, 1})) = 2
      rw [Set.image_pair, ← range_vec_two_s5, finrank_span_eq_card hli, Fintype.card_fin]
    · change Module.finrank F (Submodule.span F (b '' {2})) = 1
      rw [Set.image_singleton, finrank_span_singleton (b.ne_zero 2)]
  exact deltaTrace_colOfMatrix_zeroDiag_s5 M (isNonDegenerate_nonSingularDerExample iRoot) P hdisj
    hE (fun k i hi j hj ↦ by
      fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [P, M] at hi hj ⊢)
    [.O 2, .O 1] (by decide) (by simp [List.ofFn_succ, hfin])

/-- `nonSingularDerExampleMatDer F iRoot` is a derivation when `iRoot² = -1`. -/
theorem nonSingularDerExample_mem_derivationLieAlgebra {F : Type*} [Field F] {iRoot : F}
    (hi : iRoot ^ 2 = -1) :
    Matrix.toLin (colStdBasis (nonSingularDerExampleMatrix F iRoot))
      (colStdBasis (nonSingularDerExampleMatrix F iRoot)) (nonSingularDerExampleMatDer F iRoot) ∈
      TauCeti.derivationLieAlgebra F (colOfMatrix (nonSingularDerExampleMatrix F iRoot)) := by
  have hi2 : iRoot * iRoot = -1 := by simpa [sq] using hi
  rw [mem_derivationLieAlgebra_colOfMatrix_iff_s5, derMatrix_def, LinearMap.toMatrix_toLin]
  refine ⟨fun p q hpq r ↦ ?_, fun i r ↦ ?_⟩
  · fin_cases p <;> fin_cases q; all_goals first | exact (hpq rfl).elim | (fin_cases r <;> simp)
  · rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases r <;> simp [mul_assoc, hi2] <;> ring

/-- Over `ringChar F ≠ 2` with `iRoot² = -1`, `nonSingularDerExampleMatDer F iRoot` has
determinant `-16 ≠ 0`. -/
theorem isUnit_det_nonSingularDerExample {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {iRoot : F} (hi : iRoot ^ 2 = -1) :
    let D := Matrix.toLin (colStdBasis (nonSingularDerExampleMatrix F iRoot))
      (colStdBasis (nonSingularDerExampleMatrix F iRoot)) (nonSingularDerExampleMatDer F iRoot)
    (nonSingularDerExampleMatDer F iRoot).det = -16 ∧
    LinearMap.det D = -16 ∧ IsUnit (LinearMap.det D) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hdet : (nonSingularDerExampleMatDer F iRoot).det = -16 := by
    rw [Matrix.det_fin_three]; simp; linear_combination 18 * hi
  have h16 : (-16 : F) ≠ 0 := by
    rw [show (-16 : F) = -(2 * 2 * 2 * 2) by ring, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2
  exact ⟨hdet, by rw [LinearMap.det_toLin, hdet],
    isUnit_iff_ne_zero.mpr (by rw [LinearMap.det_toLin, hdet]; exact h16)⟩

/-- Corollary (`main.tex:1736–1738`): over `[Field F] [IsAlgClosed F]` with `ringChar F ≠ 2`, if
`A` admits a non-singular derivation, every entry of `deltaTrace F A` is of the form `.O m`
(`1 ≤ m`). -/
theorem deltaTrace_eq_O_of_nonSingular_derivation {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hchar : ringChar F ≠ 2)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (D : TauCeti.derivationLieAlgebra F A) (hdet : IsUnit (LinearMap.det D.1)) :
    ∀ t ∈ deltaTrace F A, ∃ m : ℕ, 1 ≤ m ∧ t = .O m := by
  obtain ⟨iRoot, hi⟩ := exists_sq_eq_neg_one (F := F)
  obtain ⟨r, E, hE, _, hofFn⟩ := exists_antitone_trace_isStandardDecomp hEvo hnd
  intro t ht; rw [← hofFn, List.mem_ofFn] at ht; rcases ht with ⟨k, rfl⟩
  let Dk := restrictDerivation hEvo hnd hE D k
  have hDk_mem := restrictDerivation_mem_derivationLieAlgebra hEvo hnd hE D k
  have hDk_unit := restrictDerivation_isUnit_det hEvo hnd hE D hdet k
  have hval := isValid_canonicalRankOneType_assocAlg hnd hE k
  have hderiv (t₀ : CanonicalRankOneType) (hneO : ∀ n, t₀ ≠ .O n)
      (ht₀ : canonicalRankOneType F (AssocAlg hE.isInternal k) = t₀) :
      ∃ D' ∈ TauCeti.derivationLieAlgebra F (t₀.toAlg F iRoot), IsUnit (LinearMap.det D') := by
    rcases assocAlg_zero_or_isNonDegenerate hnd hE k with ⟨⟨φ₀⟩⟩ | h1
    · have hbot : NonAssocAlgebra.squareSubmodule F (AssocAlg hE.isInternal k) = ⊥ := by
        rw [NonAssocAlgebra.squareSubmodule_def, le_bot_iff.mp
          (NonAssocAlgebra.mulSubmodule_le_iff.mpr fun x _ y _ ↦ φ₀.injective (by simp))]
      exact absurd (ht₀.symm.trans (canonicalRankOneType_eq_O hbot)) (hneO _)
    · obtain ⟨φ₀⟩ := equiv_toAlg_canonicalRankOneType hchar hi (isEvolutionAlgebra_assocAlg hE k)
        (Or.inr h1)
      let φ : AssocAlg hE.isInternal k ≃ₙₐ[F] t₀.toAlg F iRoot := ht₀ ▸ φ₀
      let eLin := NonAssocAlgebra.toLinearEquiv φ
      refine ⟨eLin.lieConj Dk,
        (TauCeti.lieConj_mem_derivationLieAlgebra_iff (fun x y ↦ map_mul φ x y)).mpr hDk_mem, ?_⟩
      rw [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply]
      exact (LinearMap.det_conj Dk eLin).symm ▸ hDk_unit
  cases ht : canonicalRankOneType F (AssocAlg hE.isInternal k) with
  | O m => exact ⟨m, (CanonicalRankOneType.isValid_O m).mp (ht ▸ hval), rfl⟩
  | E m =>
    obtain ⟨D', hD', hD'u⟩ := hderiv (.E m) (fun _ h ↦ nomatch h) ht
    have h0 := (det_derivation_matEAlg_eq_zero hchar
      ((CanonicalRankOneType.isValid_E m).mp (ht ▸ hval)) ⟨D', hD'⟩).2
    change LinearMap.det D' = 0 at h0; rw [h0] at hD'u
    exact absurd (isUnit_zero_iff.mp hD'u) zero_ne_one
  | I m =>
    obtain ⟨D', hD', hD'u⟩ := hderiv (.I m) (fun _ h ↦ nomatch h) ht
    have h0 := (det_derivation_matIAlg_eq_zero hchar
      ((CanonicalRankOneType.isValid_I m).mp (ht ▸ hval)) hi ⟨D', hD'⟩).2
    change LinearMap.det D' = 0 at h0; rw [h0] at hD'u
    exact absurd (isUnit_zero_iff.mp hD'u) zero_ne_one

end NonSingularCorollary

/-! ### 3. Zero-derivation theorem for `δ = (1,…,1)`, erratum disproof, and Mersenne example -/

section DeltaOneDerivations

/-- A natural number `p` is a Mersenne prime if `p` is prime and `p = 2 ^ n - 1` for some `n`. -/
def IsMersennePrime (p : ℕ) : Prop := Nat.Prime p ∧ ∃ n : ℕ, p = 2 ^ n - 1

theorem isMersennePrime_def (p : ℕ) :
    IsMersennePrime p = (Nat.Prime p ∧ ∃ n : ℕ, p = 2 ^ n - 1) := (rfl)

@[simp, grind =] theorem isMersennePrime_iff (p : ℕ) :
    IsMersennePrime p ↔ Nat.Prime p ∧ ∃ n : ℕ, p = 2 ^ n - 1 := (Iff.rfl)

/-- Structure matrix of the `n`-dimensional cyclic shift algebra `e_j² = e_{(j+1)%n}`. -/
def cyclicShiftMatrix (F : Type*) [Zero F] [One F] (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ if i.val = (j.val + 1) % n then 1 else 0

theorem cyclicShiftMatrix_def (F : Type*) [Zero F] [One F] (n : ℕ) :
    cyclicShiftMatrix F n = Matrix.of fun i j ↦ if i.val = (j.val + 1) % n then 1 else 0 := (rfl)

@[simp, grind =] theorem cyclicShiftMatrix_apply {F : Type*} [Zero F] [One F] (n : ℕ)
    (i j : Fin n) : cyclicShiftMatrix F n i j = if i.val = (j.val + 1) % n then 1 else 0 := (rfl)

/-- For `1 ≤ n`, `colOfMatrix (cyclicShiftMatrix F n)` is non-degenerate over any field `F`. -/
theorem isNonDegenerate_cyclicShiftMatrix {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) :
    NonAssocAlgebra.IsNonDegenerate F (colOfMatrix (cyclicShiftMatrix F n)) :=
  (isNonDegenerate_colOfMatrix_iff _).mpr fun j ↦ ⟨⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩, by simp⟩

/-- For `1 ≤ n`, `colOfMatrix (cyclicShiftMatrix F n)` is perfect over any field `F`. -/
theorem isPerfect_cyclicShiftMatrix {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) :
    NonAssocAlgebra.IsPerfect F (colOfMatrix (cyclicShiftMatrix F n)) := by
  rw [NonAssocAlgebra.isPerfect_congr (colOfMatrixEquiv _),
    EvolutionAlgebra.isPerfect_ofMatrix_iff_det_ne_zero]
  let σ : Equiv.Perm (Fin n) := ⟨fun j ↦ ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩,
    fun i ↦ ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ hn⟩,
    fun j ↦ Fin.ext (by have := j.isLt; dsimp; rw [Nat.mod_add_mod,
      show j.val + 1 + (n - 1) = j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this]),
    fun i ↦ Fin.ext (by have := i.isLt; dsimp; rw [Nat.mod_add_mod,
      show i.val + (n - 1) + 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this])⟩
  have hmat : (cyclicShiftMatrix F n).transpose = σ.permMatrix F := by
    ext j i; simp only [Matrix.transpose_apply, cyclicShiftMatrix_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      Fin.ext_iff, eq_comm]; rfl
  rw [hmat, Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]

/-- For `1 ≤ n`, `deltaIndex F (colOfMatrix (cyclicShiftMatrix F n)) = List.replicate n 1`. -/
theorem deltaIndex_cyclicShiftMatrix {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) :
    deltaIndex F (colOfMatrix (cyclicShiftMatrix F n)) = List.replicate n 1 := by
  rw [deltaIndex_eq_replicate_one_of_isPerfect (isEvolutionAlgebra_colOfMatrix _)
    (isPerfect_cyclicShiftMatrix hn), finrank_colOfMatrix, Fintype.card_fin]

/-- If `1 ≤ n` and `(2 : F) ^ n = 1`, `e_i ↦ (2 : F) ^ i.val • e_i` is a nonzero derivation. -/
theorem cyclicShift_nonzero_derivation {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (h2n : (2 : F) ^ n = 1) :
    ∃ D ∈ TauCeti.derivationLieAlgebra F (colOfMatrix (cyclicShiftMatrix F n)), D ≠ 0 := by
  let b := colStdBasis (cyclicShiftMatrix F n)
  let M : Matrix (Fin n) (Fin n) F := Matrix.diagonal fun i : Fin n ↦ (2 : F) ^ i.val
  let D : Module.End F (colOfMatrix (cyclicShiftMatrix F n)) := Matrix.toLin b b M
  have hderMat : derMatrix D = M := by rw [derMatrix_def, LinearMap.toMatrix_toLin]
  refine ⟨D, ?_, fun h0 ↦ by
    have h := congrArg (fun L ↦ derMatrix L ⟨0, hn⟩ ⟨0, hn⟩) h0
    rw [hderMat, derMatrix_apply, LinearMap.zero_apply, colOfMatrix_zero_apply] at h
    simp [M] at h⟩
  rw [mem_derivationLieAlgebra_colOfMatrix_iff_s5, hderMat]
  refine ⟨fun p q hpq r ↦ by simp [M, hpq, hpq.symm], fun i r ↦ ?_⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single r fun k hkr ↦ by
    simp only [M, Matrix.diagonal_apply_ne _ hkr.symm, zero_mul]]
  simp only [M, Matrix.diagonal_apply_eq, cyclicShiftMatrix_apply]; split_ifs with hr
  · rw [hr]; rcases Nat.lt_or_eq_of_le (show i.val + 1 ≤ n from i.isLt) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt, pow_succ]; ring
    · rw [heq, Nat.mod_self, pow_zero, mul_one, mul_one, ← pow_succ', heq, h2n]
  · simp

/-- Erratum disproof (`main.tex:1746–1748`): `F = AlgebraicClosure (ZMod 5)` has `ringChar F = 5`
(not a Mersenne prime, `≠ 2`), yet `colOfMatrix (cyclicShiftMatrix F 4)` has `δ = [1, 1, 1, 1]` and
a nonzero derivation. -/
theorem theorem_L1746_literal_false :
    have _h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    let F := AlgebraicClosure (ZMod 5)
    let A := colOfMatrix (cyclicShiftMatrix F 4)
    IsAlgClosed F ∧ ringChar F = 5 ∧ ¬ IsMersennePrime (ringChar F) ∧
      deltaIndex F A = [1, 1, 1, 1] ∧ ∃ D ∈ TauCeti.derivationLieAlgebra F A, D ≠ 0 := by
  have _h5 : Fact (Nat.Prime 5) := ⟨by decide⟩; let F := AlgebraicClosure (ZMod 5)
  have hchar : ringChar F = 5 := by rw [← Algebra.ringChar_eq (ZMod 5) F, ZMod.ringChar_zmod_n]
  have hnot : ¬ IsMersennePrime 5 := by rintro ⟨_, n, hn⟩; rcases n with _ | _ | _ | n <;> omega
  have h5 : (5 : F) = 0 := by simpa using (ringChar.spec F 5).mpr (by rw [hchar])
  have h24 : (2 : F) ^ 4 = 1 := by rw [show (2 : F) ^ 4 = 1 + 3 * 5 by ring, h5, mul_zero, add_zero]
  exact ⟨inferInstance, hchar, by rw [hchar]; exact hnot, deltaIndex_cyclicShiftMatrix (by decide),
    cyclicShift_nonzero_derivation (by decide) h24⟩

/-- Characteristic-`2` counterexample: `ringChar F = 2` is not a Mersenne prime, yet
`e₀² = e₀, e₁² = e₁, e₂² = e₀ + e₁` has `δ = [1, 1, 1]` and nonzero derivation `diag(0, 0, 1)`. -/
theorem charTwo_nonMersenne_counterexample {F : Type*} [Field F] (hchar : ringChar F = 2) :
    let M : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => 1 | 1, 1 => 1 | 0, 2 => 1 | 1, 2 => 1 | _, _ => 0
    ¬ IsMersennePrime (ringChar F) ∧ NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M) ∧
    deltaIndex F (colOfMatrix M) = [1, 1, 1] ∧
    ∃ D ∈ TauCeti.derivationLieAlgebra F (colOfMatrix M), D ≠ 0 := by
  intro M; have h2 : (2 : F) = 0 := by simpa using (ringChar.spec F 2).mpr (by rw [hchar])
  have hnot : ¬ IsMersennePrime (ringChar F) := by
    rw [hchar]; rintro ⟨_, n, hn⟩; rcases n with _ | _ | _ | n <;> omega
  have hnd : NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M) := (isNonDegenerate_colOfMatrix_iff
    M).mpr fun j ↦ by fin_cases j <;> [exact ⟨0, by simp [M]⟩; exact ⟨1, by simp [M]⟩;
      exact ⟨0, by simp [M]⟩]
  have hE := isStandardDecomp_singletons_s5 M (fun k₁ k₂ hne ↦ li_pair_of_det2_s5 0 1 <| by
      fin_cases k₁ <;> fin_cases k₂ <;> first | exact (hne rfl).elim | simp [M])
    (fun k ↦ funext_iff.not.mpr <| by push Not; fin_cases k <;>
      [exact ⟨0, by simp [M]⟩; exact ⟨1, by simp [M]⟩; exact ⟨0, by simp [M]⟩])
  have hδ : deltaIndex F (colOfMatrix M) = [1, 1, 1] := by
    have hd (k : Fin 3) : Module.finrank F (Submodule.span F (colStdBasis M '' {k})) = 1 := by
      rw [Set.image_singleton, finrank_span_singleton ((colStdBasis M).ne_zero k)]
    rw [deltaIndex_eq_decompDeltaIndex (isEvolutionAlgebra_colOfMatrix M) hnd hE,
      decompDeltaIndex_def, show List.ofFn (fun k : Fin 3 ↦ Module.finrank F
        (Submodule.span F (colStdBasis M '' {k}))) = [1, 1, 1] by simp [List.ofFn_succ, hd]]
    exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).eq_of_pairwise'
      (Multiset.pairwise_sort _ _) (by decide)
  let D : Module.End F (colOfMatrix M) := Matrix.toLin (colStdBasis M) (colStdBasis M)
    (Matrix.of fun i j : Fin 3 ↦ if i = 2 ∧ j = 2 then 1 else 0)
  refine ⟨hnot, hnd, hδ, D, ?_, fun h0 ↦ by
    have h := congrArg (fun L ↦ derMatrix L 2 2) h0
    rw [derMatrix_def, LinearMap.toMatrix_toLin, derMatrix_apply, LinearMap.zero_apply,
      colOfMatrix_zero_apply] at h; simp at h⟩
  rw [mem_derivationLieAlgebra_colOfMatrix_iff_s5, derMatrix_def, LinearMap.toMatrix_toLin]
  refine ⟨fun p q hpq r ↦ ?_, fun i r ↦ ?_⟩
  · fin_cases p <;> fin_cases q; all_goals first | exact (hpq rfl).elim | (fin_cases r <;> simp [M])
  · rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases r <;> simp [M, h2]

/-- Sharp repair (`main.tex:1746–1765`): over `ringChar F ≠ 2`, if `deltaIndex F A = replicate n 1`
and `(2 : F) ^ s ≠ 1` for `1 ≤ s ≤ Module.finrank F A`, every derivation of `A` is zero. -/
theorem derivationLieAlgebra_eq_bot_of_deltaIndex_replicate_one {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hchar : ringChar F ≠ 2)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hδ : deltaIndex F A = List.replicate (Module.finrank F A) 1)
    (hpow : ∀ s : ℕ, 1 ≤ s → s ≤ Module.finrank F A → (2 : F) ^ s ≠ 1) :
    ∀ D ∈ TauCeti.derivationLieAlgebra F A, D = 0 := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar; intro D hDmem; let n := Module.finrank F A
  obtain ⟨r, E, hE, _, hofFn⟩ := exists_antitone_isStandardDecomp hEvo hnd
  rw [hδ] at hofFn; have hr : r = n := by simpa using congrArg List.length hofFn
  have hdim1 (k : Fin r) : Module.finrank F (E k) = 1 := by
    have hlt : k.val < n := hr ▸ k.isLt
    simpa [n, hlt] using congrArg (fun l ↦ l[k.val]?) hofFn
  obtain ⟨s, b, hb⟩ := EvolutionAlgebra.isEvolutionAlgebra_iff_exists_basis.mp hEvo
  have := Module.Finite.finite_basis b; have := Fintype.ofFinite s
  have hcard : Fintype.card s = n := (Module.finrank_eq_card_basis b).symm
  have hstab (i : s) : ∃ d : F, D (b i) = d • b i := by
    obtain ⟨k, hk, _⟩ := existsUnique_mem_of_isStandardDecomp hEvo hnd hE
      (IsNaturalVector.of_basis b hb i)
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp <|
      (eq_span_singleton_of_mem_of_finrank_eq_one (hdim1 k) hk (b.ne_zero i)) ▸
        derivation_maps_summand_le hEvo hnd hE ⟨D, hDmem⟩ k (b i) hk
    exact ⟨d, hd.symm⟩
  choose d hd using hstab
  have hstep (i j : s) (hnz' : colStructureMatrix b j i ≠ 0) : d j = 2 * d i := by
    have hleib : D (b i * b i) = D (b i) * b i + b i * D (b i) :=
      TauCeti.derivationLieAlgebra.leibniz ⟨D, hDmem⟩ (b i) (b i)
    rw [mul_self_eq_sum_colStructureMatrix b i, map_sum] at hleib
    simp only [map_smul, hd, smul_mul_assoc, mul_smul_comm] at hleib
    rw [mul_self_eq_sum_colStructureMatrix b i, Finset.smul_sum] at hleib
    have hcoord := congrArg (fun x : A ↦ Finsupp.applyAddHom j (b.repr x)) hleib
    simp only [map_sum, map_add, map_smul, Finsupp.applyAddHom_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
    exact mul_right_cancel₀ hnz' (by linear_combination hcoord :
      d j * colStructureMatrix b j i = (2 * d i) * colStructureMatrix b j i)
  choose next hnext using fun i : s ↦ colStructureMatrix_col_ne_zero hnd b hb i
  have hiter (k : ℕ) (i : s) : d (next^[k] i) = (2 : F) ^ k * d i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hstep _ _ (hnext _), ih, pow_succ']; ring
  have hd0 (i : s) : d i = 0 := by
    obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun t : Fin (Fintype.card s + 1) ↦ next^[t.val] i) (by simp)
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ t₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    let len := t₂.val - t₁.val
    have heig : ((2 : F) ^ len - 1) * d (next^[t₁.val] i) = 0 := by
      have h1 := hiter len (next^[t₁.val] i)
      rw [← Function.iterate_add_apply, show len + t₁.val = t₂.val by omega, heq.symm] at h1
      linear_combination -h1
    have hdi0 : d (next^[t₁.val] i) = 0 := (mul_eq_zero.mp heig).resolve_left
      (sub_ne_zero.mpr (hpow len (by omega) (by have := t₂.isLt; change len ≤ n; omega)))
    exact (mul_eq_zero.mp ((hiter t₁.val i).symm.trans hdi0)).resolve_left (pow_ne_zero _ h2)
  exact b.ext fun i ↦ by simp [hd i, hd0 i]

/-- Characteristic-zero specialization of `derivationLieAlgebra_eq_bot_of_deltaIndex_replicate_one`:
every derivation of an algebra with `δ(A) = (1, …, 1)` is zero. -/
theorem derivationLieAlgebra_eq_bot_of_deltaIndex_replicate_one_charZero {F A : Type*} [Field F]
    [CharZero F] [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A]
    [SMulCommClass F A A] [FiniteDimensional F A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hδ : deltaIndex F A = List.replicate (Module.finrank F A) 1) :
    ∀ D ∈ TauCeti.derivationLieAlgebra F A, D = 0 :=
  derivationLieAlgebra_eq_bot_of_deltaIndex_replicate_one
    (by rw [ringChar.eq_zero]; decide) hEvo hnd hδ fun s hs _ hpow ↦ by
      have h2s : 2 ^ s = 1 := Nat.cast_injective (by simpa using hpow : ((2 ^ s : ℕ) : F) = (1 : ℕ))
      have : 2 ≤ 2 ^ s := Nat.le_self_pow (by omega) 2; omega

/-- Mersenne prime example (`main.tex:1769–1776`): if `p = 2 ^ n - 1` is prime and `ringChar F = p`,
then `colOfMatrix (cyclicShiftMatrix F n)` has `δ = [1, …, 1]` and a nonzero derivation. -/
theorem mersennePrime_cyclic_nonzero_derivation {F : Type*} [Field F] {p n : ℕ}
    (hp : Nat.Prime p) (hpn : p = 2 ^ n - 1) (hchar : ringChar F = p) :
    deltaIndex F (colOfMatrix (cyclicShiftMatrix F n)) = List.replicate n 1 ∧
    ∃ D ∈ TauCeti.derivationLieAlgebra F (colOfMatrix (cyclicShiftMatrix F n)), D ≠ 0 := by
  have hn : 1 ≤ n := by
    by_contra h0
    obtain rfl : n = 0 := by omega
    norm_num at hpn
    exact hp.ne_zero hpn
  have hp2 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have h2n : (2 : F) ^ n = 1 := by
    have hp0 : (p : F) = 0 := by simpa using (ringChar.spec F p).mpr (by rw [hchar])
    have hcast : ((p + 1 : ℕ) : F) = (2 : F) ^ n := by
      rw [show p + 1 = 2 ^ n by omega]; push_cast; rfl
    rw [Nat.cast_add, Nat.cast_one, hp0, zero_add] at hcast; exact hcast.symm
  exact ⟨deltaIndex_cyclicShiftMatrix hn, cyclicShift_nonzero_derivation hn h2n⟩

end DeltaOneDerivations

end Papers.arxiv_2303_00862
