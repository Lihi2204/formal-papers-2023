module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salma Kuhlmann, Michele Serra,
   "Automorphisms of valued Hahn groups", arXiv:2302.06290 (v4),
   https://arxiv.org/abs/2302.06290v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Automorphism.HahnGroup.LexOrder
public import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2302_06290.MatrixDecomposition
public import Papers.arxiv_2302_06290.OrderAutDecomposition
public import Papers.arxiv_2302_06290.Skeleton

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

/-!
# Formal Counterexamples for Source Clarifications (`## Formalization Notes`)

Formalizes standard-Lean-axioms counterexample theorems corresponding to source-statement
clarifications in `paper_grp_2026-02-26.tex` (noting that the
counterexamples for `prop:rayner-groups-canonical-stable` live in
`Papers.arxiv_2302_06290.RaynerGroups`; see `Papers/arxiv_2302_06290/README.md`):

1. `neg_id_mem_valAutSubgroup_not_orderPres`: `-id ∈ valAutSubgroup (∐ Unit, ℤ)` induces
   a non-order-preserving component map, refuting the §2 L428–434 requirement that every element
   of `Aut S(G)` preserve component orders.
2. `rowVectorMult_fails_lemma_conrad0`: the literal row-vector formula `(a_γ)(σ_{αβ})` in
   `eq:formula-matrix-multiplication` (L832) fails `lemma:conrad-lemma0` (L852) for lower-
   triangular invertible matrices in `U ⊆ T` on `∐ Fin 2, ℤ`.
3. `naiveDiagReplace_ne_factorization`: replacing diagonal entries of `M ∈ U` by `1` (L881) does
   not yield the unitriangular factor `M¹ = M * (Mᵈ)⁻¹` in `U = U¹ ⋊ Uᵈ` on `∐ Fin 2, ℚ`.
4. `oAut_ne_sup_uToOAut_canonicalLift_nonArchimedean` &
   `thm_DG_semidirect_enhanced_fails_trivial_fibers`: without the Archimedean and nontriviality
   hypotheses on components, `thm:DG-semidirect-enhanced` (L887–897) fails on `∐ ℤ, (ℚ ×ₗ ℚ)`
   and `∐ ℤ, (⊥ : AddSubgroup ℤ)`.
5. `oAut_not_le_valAut_of_trivial_fiber`: without `Nontrivial (A γ)`, `rmk:oAut<vAut` (§2
   L512–516) fails even when all components are Archimedean.
6. `balanced_skeletonAut_not_mulEquiv_prod` & `balanced_orderSkeletonAut_not_mulEquiv_prod`:
   for a balanced Hahn group over `ℤ`, the literal direct-product formula
   `Aut S(G) ≃ Aut Γ × ∏_{γ ∈ Γ} Aut A_γ` (§2 L458–463, specifically L461) fails on
   `∐ ℤ, ℤ` and `∐ ℤ, ℚ`.
-/

public section

namespace Papers.arxiv_2302_06290

open PaperLib HahnProduct
open scoped PaperLib.OrderAddMonoidIso

section ErrataCounterexamples

/-- Clarification 1 (§2 L428–434): `-id` belongs to `valAutSubgroup` on `∐ Unit, ℤ`, yet its induced
component map `ℤ ≃+ ℤ` is `-id`, which is not order-preserving. -/
theorem neg_id_mem_valAutSubgroup_not_orderPres :
    let G := hahnSumSubgroup Unit (fun _ : Unit ↦ ℤ)
    let σ : Multiplicative (AddAut G) := Multiplicative.ofAdd
      { toFun := fun g ↦ -g
        invFun := fun g ↦ -g
        left_inv := neg_neg
        right_inv := neg_neg
        map_add' := neg_add }
    ∃ hσ : σ ∈ valAutSubgroup G,
      ¬ Monotone ((inducedSkeletonAutHom isHahnGroup_hahnSumSubgroup ⟨σ, hσ⟩).comp ()) := by
  intro G σ
  have hval : ∀ g : G, ((σ.toAdd g : G) : HahnProduct Unit (fun _ ↦ ℤ)).val =
      (g : HahnProduct Unit (fun _ ↦ ℤ)).val := by
    intro g
    change ((-g : G) : HahnProduct Unit (fun _ ↦ ℤ)).val = (g : HahnProduct Unit (fun _ ↦ ℤ)).val
    rw [AddSubgroup.coe_neg, val_neg]
  refine ⟨⟨OrderIso.refl Unit, fun g ↦ by simpa using (hval g).symm⟩, ?_⟩
  intro hmono
  have hle : (0 : ℤ) ≤ 1 := by decide
  have himg := hmono hle
  have hr : valAutRankHom isHahnGroup_hahnSumSubgroup
      ⟨σ, ⟨OrderIso.refl Unit, fun g ↦ by simpa using (hval g).symm⟩⟩ = OrderIso.refl Unit :=
    valAutRankHom_eq isHahnGroup_hahnSumSubgroup _ fun g ↦ by simpa using (hval g).symm
  have h0 : (inducedSkeletonAutHom isHahnGroup_hahnSumSubgroup
      ⟨σ, ⟨OrderIso.refl Unit, fun g ↦ by simpa using (hval g).symm⟩⟩).comp () 0 = 0 := by
    rw [inducedSkeletonAutHom_comp, hr]
    change ((-⟨single (Γ := Unit) (A := fun _ ↦ ℤ) () (0 : ℤ),
      single_mem_hahnSumSubgroup () 0⟩ : G) : HahnProduct Unit (fun _ ↦ ℤ)) () = 0
    simp
  have h1 : (inducedSkeletonAutHom isHahnGroup_hahnSumSubgroup
      ⟨σ, ⟨OrderIso.refl Unit, fun g ↦ by simpa using (hval g).symm⟩⟩).comp () 1 = -1 := by
    rw [inducedSkeletonAutHom_comp, hr]
    change ((-⟨single (Γ := Unit) (A := fun _ ↦ ℤ) () (1 : ℤ),
      single_mem_hahnSumSubgroup () 1⟩ : G) : HahnProduct Unit (fun _ ↦ ℤ)) () = -1
    simp
  rw [h0, h1] at himg
  omega

/-- Literal row-vector multiplication `(a_γ)(M_{αβ}) := (∑_{α} M_{αβ}(a_α))_β` written at
`eq:formula-matrix-multiplication` (L832) on a finite-rank homogeneous Hahn sum. -/
noncomputable def rowVectorMult {Γ B : Type*} [PartialOrder Γ] [Fintype Γ] [AddCommGroup B]
    (M : ColFiniteMatrix Γ (fun _ ↦ B)) (a : hahnSumSubgroup Γ (fun _ ↦ B)) :
    HahnProduct Γ (fun _ ↦ B) :=
  mk (fun β ↦ ∑ α ∈ (mem_hahnSumSubgroup_iff.mp a.2).toFinset,
      M.entry α β ((a : HahnProduct Γ (fun _ ↦ B)) α))
    (Set.toFinite _).isPWO

private def fin2LowerMatrix : ColFiniteMatrix (Fin 2) (fun _ ↦ ℤ) where
  entry α β :=
    if α = β then AddMonoidHom.id ℤ
    else if α = 1 ∧ β = 0 then -AddMonoidHom.id ℤ
    else 0
  col_finite _ _ := (Set.toFinite _).subset fun _ _ ↦ Set.mem_univ _

private def fin2LowerMatrixInv : ColFiniteMatrix (Fin 2) (fun _ ↦ ℤ) where
  entry α β :=
    if α = β then AddMonoidHom.id ℤ
    else if α = 1 ∧ β = 0 then AddMonoidHom.id ℤ
    else 0
  col_finite _ _ := (Set.toFinite _).subset fun _ _ ↦ Set.mem_univ _

/-- Clarification 3 (§4 L828–843): under the literal row-vector multiplication formula
`eq:formula-matrix-multiplication` (L832), an invertible lower-triangular matrix in `U ⊆ T`
fails `lemma:conrad-lemma0` (L852): `M ∈ U` and `a = 1₁ > 0`, yet `rowVectorMult M a < 0`. -/
theorem rowVectorMult_fails_lemma_conrad0 :
    ∃ (u : (lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℤ))ˣ)
      (a : hahnSumSubgroup (Fin 2) (fun _ ↦ ℤ)),
      (0 : Lex (HahnProduct (Fin 2) (fun _ ↦ ℤ))) < toLex (a : HahnProduct (Fin 2) (fun _ ↦ ℤ)) ∧
        toLex (rowVectorMult (u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℤ)) a) < 0 := by
  have hT : fin2LowerMatrix ∈ lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℤ) := by
    rw [mem_lowerTriangularOrderSubmonoid_iff]
    refine ⟨fun {α β} hlt ↦ ?_, fun α ↦ ⟨OrderAddMonoidIso.refl ℤ, by
      simp [fin2LowerMatrix]; rfl⟩⟩
    fin_cases α <;> fin_cases β <;> simp_all [fin2LowerMatrix]
  have hTinv : fin2LowerMatrixInv ∈ lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℤ) := by
    rw [mem_lowerTriangularOrderSubmonoid_iff]
    refine ⟨fun {α β} hlt ↦ ?_, fun α ↦ ⟨OrderAddMonoidIso.refl ℤ, by
      simp [fin2LowerMatrixInv]; rfl⟩⟩
    fin_cases α <;> fin_cases β <;> simp_all [fin2LowerMatrixInv]
  have hmul1 : (⟨fin2LowerMatrix, hT⟩ : lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℤ)) *
      ⟨fin2LowerMatrixInv, hTinv⟩ = 1 := by
    refine Subtype.ext <| ColFiniteMatrix.ext fun α β ↦ AddMonoidHom.ext fun c ↦ ?_
    change (fin2LowerMatrix * fin2LowerMatrixInv).entry α β c =
      (1 : ColFiniteMatrix (Fin 2) (fun _ ↦ ℤ)).entry α β c
    rw [mul_entry_apply_of_subset (S := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    fin_cases α <;> fin_cases β <;> simp [fin2LowerMatrix, fin2LowerMatrixInv, Fin.sum_univ_two]
  have hmul2 : (⟨fin2LowerMatrixInv, hTinv⟩ : lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℤ)) *
      ⟨fin2LowerMatrix, hT⟩ = 1 := by
    refine Subtype.ext <| ColFiniteMatrix.ext fun α β ↦ AddMonoidHom.ext fun c ↦ ?_
    change (fin2LowerMatrixInv * fin2LowerMatrix).entry α β c =
      (1 : ColFiniteMatrix (Fin 2) (fun _ ↦ ℤ)).entry α β c
    rw [mul_entry_apply_of_subset (S := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    fin_cases α <;> fin_cases β <;> simp [fin2LowerMatrix, fin2LowerMatrixInv, Fin.sum_univ_two]
  let u : (lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℤ))ˣ :=
    ⟨⟨fin2LowerMatrix, hT⟩, ⟨fin2LowerMatrixInv, hTinv⟩, hmul1, hmul2⟩
  let a : hahnSumSubgroup (Fin 2) (fun _ ↦ ℤ) := ⟨single 1 1, single_mem_hahnSumSubgroup 1 1⟩
  refine ⟨u, a, ?_, ?_⟩
  · rw [lex_lt_iff]
    refine ⟨1, fun δ hδ ↦ ?_, by simp [a]⟩
    fin_cases δ
    · simp [a]
    · simp at hδ
  · rw [lex_lt_iff]
    refine ⟨0, fun δ hδ ↦ absurd hδ (Fin.not_lt_zero δ), ?_⟩
    change (rowVectorMult fin2LowerMatrix a) 0 < (0 : ℤ)
    have h0 : rowVectorMult fin2LowerMatrix a 0 = -1 := by
      dsimp only [rowVectorMult]
      rw [mk_apply, Finset.sum_eq_single (1 : Fin 2)
        (fun α _ hne ↦ by fin_cases α <;> [simp [a]; contradiction])
        (fun hnot ↦ absurd ((mem_hahnSumSubgroup_iff.mp a.2).mem_toFinset.mpr
          (by simp [a])) hnot)]
      simp [a, fin2LowerMatrix]
    rw [h0]
    decide

/-- Matrix obtained from `M : ColFiniteMatrix Γ A` by replacing all diagonal entries with `1`
(as literally described at L881). -/
noncomputable def naiveDiagReplace {Γ : Type*} {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
    (M : ColFiniteMatrix Γ A) : ColFiniteMatrix Γ A where
  entry α β := by
    classical
    exact if h : β = α then (fiberCast A h).toAddMonoidHom else M.entry α β
  col_finite β a := ((Set.finite_singleton β).union (M.col_finite β a)).subset fun α hα ↦ by
    classical
    by_contra hmem
    rw [Set.mem_union, Set.mem_singleton_iff, not_or] at hmem
    have hne : β ≠ α := Ne.symm hmem.1
    change (if h : β = α then (fiberCast A h).toAddMonoidHom else M.entry α β) a ≠ 0 at hα
    rw [dite_eq_right hne] at hα
    exact hmem.2 hα

@[simp]
theorem naiveDiagReplace_entry_self {Γ : Type*} {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
    (M : ColFiniteMatrix Γ A) (α : Γ) :
    (naiveDiagReplace M).entry α α = AddMonoidHom.id (A α) := by
  classical
  ext a
  change (if h : α = α then (fiberCast A h).toAddMonoidHom else M.entry α α) a = a
  simp

@[simp]
theorem naiveDiagReplace_entry_of_ne {Γ : Type*} {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
    (M : ColFiniteMatrix Γ A) {α β : Γ} (h : α ≠ β) :
    (naiveDiagReplace M).entry α β = M.entry α β := by
  classical
  change (if h' : β = α then (fiberCast A h').toAddMonoidHom else M.entry α β) = M.entry α β
  exact dite_eq_right h.symm

private def ratScaleIso (q : ℚ) (hq : 0 < q) : ℚ ≃+o ℚ where
  toFun x := q * x
  invFun x := q⁻¹ * x
  left_inv x := by simp [hq.ne']
  right_inv x := by simp [hq.ne']
  map_add' x y := mul_add q x y
  map_le_map_iff' {x y} := mul_le_mul_iff_right₀ hq

private def fin2RatMatrix : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ) where
  entry α β :=
    if α = 0 ∧ β = 0 then (ratScaleIso 2 (by norm_num)).toAddMonoidHom
    else if α = 1 ∧ β = 1 then (ratScaleIso 3 (by norm_num)).toAddMonoidHom
    else if α = 1 ∧ β = 0 then AddMonoidHom.id ℚ
    else 0
  col_finite _ _ := (Set.toFinite _).subset fun _ _ ↦ Set.mem_univ _

private def fin2RatMatrixInv : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ) where
  entry α β :=
    if α = 0 ∧ β = 0 then (ratScaleIso (1 / 2) (by norm_num)).toAddMonoidHom
    else if α = 1 ∧ β = 1 then (ratScaleIso (1 / 3) (by norm_num)).toAddMonoidHom
    else if α = 1 ∧ β = 0 then -(ratScaleIso (1 / 6) (by norm_num)).toAddMonoidHom
    else 0
  col_finite _ _ := (Set.toFinite _).subset fun _ _ ↦ Set.mem_univ _

/-- Clarification 4 (§4 L881): the unitriangular factor `M¹` in `U = U¹ ⋊ Uᵈ` is `M * (Mᵈ)⁻¹`,
not the matrix obtained by replacing the diagonal entries of `M` by `1`: for `M ∈ U` on
`Fin 2, ℚ` with diagonal `(2, 3)` and `(1, 0)`-entry `1`, neither `naiveDiagReplace M * diagPart M`
nor `diagPart M * naiveDiagReplace M` equals `M`. -/
theorem naiveDiagReplace_ne_factorization :
    ∃ u : (lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℚ))ˣ,
      naiveDiagReplace (u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)) *
          (diagPart u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)) ≠ u ∧
        (diagPart u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)) *
          naiveDiagReplace (u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)) ≠ u := by
  have hT : fin2RatMatrix ∈ lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℚ) := by
    rw [mem_lowerTriangularOrderSubmonoid_iff]
    refine ⟨fun {α β} hlt ↦ ?_, fun α ↦ ?_⟩
    · fin_cases α <;> fin_cases β <;> simp_all [fin2RatMatrix]
    · fin_cases α
      · refine ⟨ratScaleIso 2 (by norm_num), ?_⟩
        simp [fin2RatMatrix]; rfl
      · refine ⟨ratScaleIso 3 (by norm_num), ?_⟩
        simp [fin2RatMatrix]; rfl
  have hTinv : fin2RatMatrixInv ∈ lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℚ) := by
    rw [mem_lowerTriangularOrderSubmonoid_iff]
    refine ⟨fun {α β} hlt ↦ ?_, fun α ↦ ?_⟩
    · fin_cases α <;> fin_cases β <;> simp_all [fin2RatMatrixInv]
    · fin_cases α
      · refine ⟨ratScaleIso (1 / 2) (by norm_num), ?_⟩
        simp [fin2RatMatrixInv]; rfl
      · refine ⟨ratScaleIso (1 / 3) (by norm_num), ?_⟩
        simp [fin2RatMatrixInv]; rfl
  have hmul1 : (⟨fin2RatMatrix, hT⟩ : lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℚ)) *
      ⟨fin2RatMatrixInv, hTinv⟩ = 1 := by
    refine Subtype.ext <| ColFiniteMatrix.ext fun α β ↦ AddMonoidHom.ext fun c ↦ ?_
    change (fin2RatMatrix * fin2RatMatrixInv).entry α β c =
      (1 : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)).entry α β c
    rw [mul_entry_apply_of_subset (S := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    fin_cases α <;> fin_cases β <;> simp [fin2RatMatrix, fin2RatMatrixInv, ratScaleIso,
      Fin.sum_univ_two]; ring
  have hmul2 : (⟨fin2RatMatrixInv, hTinv⟩ : lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℚ)) *
      ⟨fin2RatMatrix, hT⟩ = 1 := by
    refine Subtype.ext <| ColFiniteMatrix.ext fun α β ↦ AddMonoidHom.ext fun c ↦ ?_
    change (fin2RatMatrixInv * fin2RatMatrix).entry α β c =
      (1 : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)).entry α β c
    rw [mul_entry_apply_of_subset (S := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    fin_cases α <;> fin_cases β <;> simp [fin2RatMatrix, fin2RatMatrixInv, ratScaleIso,
      Fin.sum_univ_two]; ring
  let u : (lowerTriangularOrderSubmonoid (Fin 2) (fun _ ↦ ℚ))ˣ :=
    ⟨⟨fin2RatMatrix, hT⟩, ⟨fin2RatMatrixInv, hTinv⟩, hmul1, hmul2⟩
  refine ⟨u, ?_, ?_⟩
  · intro heq
    have h10 := congrArg (fun M : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ) ↦ M.entry 1 0 1) heq
    rw [mul_entry_apply_of_subset (S := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
      Fin.sum_univ_two] at h10
    have hdiag0 : (diagPart u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)).entry 1 0 1 = 0 := by
      rw [diagPart_entry_of_ne u (by decide)]; rfl
    have hdiag00 : (diagPart u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)).entry 0 0 1 = 2 := by
      rw [diagPart_entry_self]; change fin2RatMatrix.entry 0 0 1 = 2
      simp [fin2RatMatrix, ratScaleIso]
    have hrep10 : (naiveDiagReplace (u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ))).entry 1 0 2 =
        2 := by
      rw [naiveDiagReplace_entry_of_ne _ (by decide)]
      change fin2RatMatrix.entry 1 0 2 = 2
      simp [fin2RatMatrix]
    have hu10 : (u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)).entry 1 0 1 = 1 := by
      change fin2RatMatrix.entry 1 0 1 = 1; simp [fin2RatMatrix]
    rw [hdiag00, hdiag0, map_zero, add_zero, hrep10, hu10] at h10
    norm_num at h10
  · intro heq
    have h10 := congrArg (fun M : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ) ↦ M.entry 1 0 1) heq
    rw [mul_entry_apply_of_subset (S := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
      Fin.sum_univ_two] at h10
    have hrep00 : (naiveDiagReplace (u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ))).entry 0 0 1 = 1 := by
      rw [naiveDiagReplace_entry_self]; rfl
    have hrep10 : (naiveDiagReplace (u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ))).entry 1 0 1 =
        1 := by
      rw [naiveDiagReplace_entry_of_ne _ (by decide)]
      change fin2RatMatrix.entry 1 0 1 = 1
      simp [fin2RatMatrix]
    have hdiag10 : (diagPart u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)).entry 1 0 1 = 0 := by
      rw [diagPart_entry_of_ne u (by decide)]; rfl
    have hdiag11 : (diagPart u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)).entry 1 1 1 = 3 := by
      rw [diagPart_entry_self]; change fin2RatMatrix.entry 1 1 1 = 3
      simp [fin2RatMatrix, ratScaleIso]
    have hu10 : (u : ColFiniteMatrix (Fin 2) (fun _ ↦ ℚ)).entry 1 0 1 = 1 := by
      change fin2RatMatrix.entry 1 0 1 = 1; simp [fin2RatMatrix]
    rw [hrep00, hrep10, hdiag10, hdiag11, zero_add, hu10] at h10
    norm_num at h10

/-- Clarification 5a (§4 L821, L887–897): without the Archimedean hypothesis on components, the
matrix units `U` together with the canonical skeleton lifts do not generate `oAut G`: on
`∐ ℤ, (ℚ ×ₗ ℚ)`, `halfStepShiftAut` lies in `oAutSubgroup` outside their join. -/
theorem oAut_ne_sup_uToOAut_canonicalLift_nonArchimedean :
    let G := hahnSumSubgroup ℤ (fun _ : ℤ ↦ ℚ ×ₗ ℚ)
    let hHalf : halfStepShiftAut ∈ oAutSubgroup G := halfStepShift_mem_oAut_notMem_valAut.1
    (⟨halfStepShiftAut, hHalf⟩ : oAutSubgroup G) ∉
      (uToOAut (Γ := ℤ) (A := fun _ ↦ ℚ ×ₗ ℚ)).range ⊔
        (hahnSumOrderSkeletonSection ℤ (fun _ ↦ ℚ ×ₗ ℚ)).range := by
  intro G hHalf hmem
  have hsub :
      (uToOAut (Γ := ℤ) (A := fun _ ↦ ℚ ×ₗ ℚ)).range ⊔
          (hahnSumOrderSkeletonSection ℤ (fun _ ↦ ℚ ×ₗ ℚ)).range ≤
        (valAutSubgroup G).comap (Subgroup.subtype (oAutSubgroup G)) := by
    refine sup_le ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨OrderIso.refl ℤ, fun g ↦ by
        simp only [OrderIso.coe_refl, WithTop.map_id, id_eq]
        change (g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)).val =
          (((uToOAut u).1.toAdd g : G) : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)).val
        rw [uToOAut_apply_coe]
        exact (conrad_lemma0_val u.val.2 g).symm⟩
    · rintro _ ⟨τ, rfl⟩
      exact ⟨τ.rank, fun g ↦ by
        change WithTop.map τ.rank (g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)).val =
          (((hahnSumOrderSkeletonSection ℤ (fun _ ↦ ℚ ×ₗ ℚ) τ).1 g : G) :
            HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)).val
        rw [hahnSumOrderSkeletonSection_apply_coe]
        exact (canonicalSkeletonLiftFun_val τ.toSkeletonIso g.1).symm⟩
  exact halfStepShift_mem_oAut_notMem_valAut.2 (hsub hmem)

/-- Clarification 5b (§4 L821, L887–897): without nontrivial components (`Nontrivial (A γ)`),
`thm:DG-semidirect-enhanced` fails even with Archimedean fibers: on `ℤ` with trivial fiber
`A := fun _ ↦ (⊥ : AddSubgroup ℤ)`, `oAutSubgroup` is `Subsingleton` while every complement `K`
of `orderSkeletonAutRankId ℤ A` is `Nontrivial`, so no isomorphism with `(U¹ ⋊ Uᵈ) ⋊ K` can
exist for any semidirect action. -/
theorem thm_DG_semidirect_enhanced_fails_trivial_fibers :
    let A : ℤ → Type := fun _ ↦ (⊥ : AddSubgroup ℤ)
    Archimedean (⊥ : AddSubgroup ℤ) ∧
      ∀ (K : Subgroup (OrderSkeletonAut ℤ A))
        (_ : (orderSkeletonAutRankId ℤ A).IsComplement' K)
        (φ : K →* MulAut
          ((unitriangularSubgroup ℤ A) ⋊[(unitriangularSubgroup ℤ A).normalizerMonoidHom.comp
            (Subgroup.inclusion ((unitriangularSubgroup ℤ A).normalizer_eq_top ▸ le_top))]
            (diagonalOrderSubgroup ℤ A))),
        IsEmpty (oAutSubgroup (hahnSumSubgroup ℤ A) ≃*
          (((unitriangularSubgroup ℤ A) ⋊[(unitriangularSubgroup ℤ A).normalizerMonoidHom.comp
            (Subgroup.inclusion ((unitriangularSubgroup ℤ A).normalizer_eq_top ▸ le_top))]
            (diagonalOrderSubgroup ℤ A)) ⋊[φ] K)) := by
  refine ⟨inferInstance, fun K hK φ ↦ ⟨fun e ↦ ?_⟩⟩
  let A : ℤ → Type := fun _ ↦ (⊥ : AddSubgroup ℤ)
  have hsubOAut : Subsingleton (oAutSubgroup (hahnSumSubgroup ℤ A)) :=
    ⟨fun σ₁ σ₂ ↦ Subtype.ext (Multiplicative.toAdd.injective
      (AddEquiv.ext fun x ↦ Subsingleton.elim _ _))⟩
  let τ : OrderSkeletonAut ℤ A :=
    { rank := shiftOneOrderIso, comp := fun _ ↦ OrderAddMonoidIso.refl _ }
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique] at hK
  obtain ⟨⟨⟨τ₀, hτ₀⟩, ⟨k, hk⟩⟩, hfac, _⟩ := hK τ
  have hrank : k.rank = shiftOneOrderIso := by
    have h := congrArg OrderSkeletonAut.rankHom hfac
    rw [map_mul, OrderSkeletonAut.rankHom_apply, OrderSkeletonAut.rankHom_apply,
      mem_orderSkeletonAutRankId_iff.mp hτ₀] at h
    change (1 : ℤ ≃o ℤ) * k.rank = shiftOneOrderIso at h
    rwa [one_mul] at h
  have hk_ne : (⟨k, hk⟩ : K) ≠ 1 := by
    intro h1
    have hr1 : k.rank = OrderIso.refl ℤ := congrArg (fun x : K ↦ x.1.rank) h1
    rw [hrank] at hr1
    have h01 := DFunLike.congr_fun hr1 0
    simp [shiftOneOrderIso_apply] at h01
  have hne_pair : (⟨1, ⟨k, hk⟩⟩ : _ ⋊[φ] K) ≠ 1 := by
    intro h1
    exact hk_ne (congrArg SemidirectProduct.right h1)
  have he_inj : e.symm ⟨1, ⟨k, hk⟩⟩ = e.symm 1 := Subsingleton.elim _ _
  exact hne_pair (e.symm.injective he_inj)

private abbrev trivialZeroRatFiber (n : ℤ) : Type :=
  if n = 0 then (⊥ : AddSubgroup ℤ) else ℚ

private instance instAddCommGroupTrivialZeroRatFiber (n : ℤ) :
    AddCommGroup (trivialZeroRatFiber n) :=
  if h : n = 0 then
    Eq.mpr (congrArg AddCommGroup (ite_eq_left h))
      (inferInstance : AddCommGroup (⊥ : AddSubgroup ℤ))
  else
    Eq.mpr (congrArg AddCommGroup (ite_eq_right h))
      (inferInstance : AddCommGroup ℚ)

private instance instLinearOrderTrivialZeroRatFiber (n : ℤ) :
    LinearOrder (trivialZeroRatFiber n) :=
  if h : n = 0 then
    Eq.mpr (congrArg LinearOrder (ite_eq_left h))
      (inferInstance : LinearOrder (⊥ : AddSubgroup ℤ))
  else
    Eq.mpr (congrArg LinearOrder (ite_eq_right h))
      (inferInstance : LinearOrder ℚ)

private lemma isOrderedAddMonoid_of_eq {α β : Type} (h : α = β)
    [instAα : AddCommGroup α] [instLα : LinearOrder α]
    [instAβ : AddCommGroup β] [instLβ : LinearOrder β] [IsOrderedAddMonoid β]
    (hA : instAα = Eq.mpr (congrArg AddCommGroup h) instAβ)
    (hL : instLα = Eq.mpr (congrArg LinearOrder h) instLβ) :
    IsOrderedAddMonoid α := by
  subst h hA hL
  infer_instance

private lemma archimedean_of_eq {α β : Type} (h : α = β)
    [instAα : AddCommGroup α] [instLα : LinearOrder α]
    [instAβ : AddCommGroup β] [instLβ : LinearOrder β] [Archimedean β]
    (hA : instAα = Eq.mpr (congrArg AddCommGroup h) instAβ)
    (hL : instLα = Eq.mpr (congrArg LinearOrder h) instLβ) :
    Archimedean α := by
  subst h hA hL
  infer_instance

private instance instIsOrderedAddMonoidTrivialZeroRatFiber (n : ℤ) :
    IsOrderedAddMonoid (trivialZeroRatFiber n) :=
  if h : n = 0 then
    isOrderedAddMonoid_of_eq (ite_eq_left h) (dite_eq_left h) (dite_eq_left h)
  else
    isOrderedAddMonoid_of_eq (ite_eq_right h) (dite_eq_right h) (dite_eq_right h)

private instance instArchimedeanTrivialZeroRatFiber (n : ℤ) :
    Archimedean (trivialZeroRatFiber n) :=
  if h : n = 0 then
    archimedean_of_eq (ite_eq_left h) (dite_eq_left h) (dite_eq_left h)
  else
    archimedean_of_eq (ite_eq_right h) (dite_eq_right h) (dite_eq_right h)

private def orderIsoOfEq {α β : Type} (h : α = β)
    [instAα : AddCommGroup α] [instLα : LinearOrder α]
    [instAβ : AddCommGroup β] [instLβ : LinearOrder β]
    (hA : instAα = Eq.mpr (congrArg AddCommGroup h) instAβ)
    (hL : instLα = Eq.mpr (congrArg LinearOrder h) instLβ) :
    α ≃+o β := by
  subst h hA hL
  exact OrderAddMonoidIso.refl _

private def fiberIsoBot {k : ℤ} (hk : k = 0) :
    trivialZeroRatFiber k ≃+o (⊥ : AddSubgroup ℤ) :=
  orderIsoOfEq (ite_eq_left hk) (dite_eq_left hk) (dite_eq_left hk)

private def fiberIsoRat {k : ℤ} (hk : k ≠ 0) :
    trivialZeroRatFiber k ≃+o ℚ :=
  orderIsoOfEq (ite_eq_right hk) (dite_eq_right hk) (dite_eq_right hk)

private lemma trivialZeroRatFiber_zero_eq (x : trivialZeroRatFiber 0) : x = 0 :=
  (fiberIsoBot rfl).injective (Subsingleton.elim _ _)

private def trivialZeroRatOrderIso {m n : ℤ} (h : m = 0 ↔ n = 0) :
    trivialZeroRatFiber m ≃+o trivialZeroRatFiber n :=
  if hm : m = 0 then
    (fiberIsoBot hm).trans (fiberIsoBot (h.mp hm)).symm
  else
    (fiberIsoRat hm).trans (fiberIsoRat (mt h.mpr hm)).symm

private lemma trivialZeroRatOrderIso_self (n : ℤ) (h : n = 0 ↔ n = 0)
    (x : trivialZeroRatFiber n) : trivialZeroRatOrderIso h x = x := by
  by_cases hn : n = 0
  · exact (fiberIsoBot hn).injective (Subsingleton.elim _ _)
  · simp [trivialZeroRatOrderIso, dite_eq_right hn]

private lemma trivialZeroRatOrderIso_trans {m n k : ℤ} (h₁ : m = 0 ↔ n = 0)
    (h₂ : n = 0 ↔ k = 0) (x : trivialZeroRatFiber m) :
    trivialZeroRatOrderIso h₂ (trivialZeroRatOrderIso h₁ x) =
      trivialZeroRatOrderIso (h₁.trans h₂) x := by
  by_cases hm : m = 0
  · exact (fiberIsoBot (h₂.mp (h₁.mp hm))).injective (Subsingleton.elim _ _)
  · have hn : n ≠ 0 := mt h₁.mpr hm
    simp [trivialZeroRatOrderIso, dite_eq_right hm, dite_eq_right hn]

private lemma trivialZeroRatOrderIso_apply_eq
    (g : ∀ n, trivialZeroRatFiber n) {k m : ℤ} (hk : k = m) (hk0 : k = 0 ↔ m = 0) :
    trivialZeroRatOrderIso hk0 (g k) = g m := by
  subst hk
  exact trivialZeroRatOrderIso_self _ hk0 (g _)

private def zeroFixingShift (n : ℤ) : ℤ :=
  if n < -1 then n + 1 else if n = -1 then 1 else if n = 0 then 0 else n + 1

private def zeroFixingShiftInv (n : ℤ) : ℤ :=
  if n ≤ -1 then n - 1 else if n = 0 then 0 else if n = 1 then -1 else n - 1

private lemma zeroFixingShiftInv_shift (n : ℤ) :
    zeroFixingShiftInv (zeroFixingShift n) = n := by
  dsimp only [zeroFixingShift, zeroFixingShiftInv]
  split_ifs at * <;> omega

private lemma zeroFixingShift_shiftInv (n : ℤ) :
    zeroFixingShift (zeroFixingShiftInv n) = n := by
  dsimp only [zeroFixingShift, zeroFixingShiftInv]
  split_ifs at * <;> omega

private lemma zeroFixingShift_eq_zero_iff (n : ℤ) :
    zeroFixingShift n = 0 ↔ n = 0 := by
  dsimp only [zeroFixingShift]
  constructor <;> intro h <;> split_ifs at * <;> omega

private lemma zeroFixingShiftInv_eq_zero_iff (n : ℤ) :
    zeroFixingShiftInv n = 0 ↔ n = 0 := by
  dsimp only [zeroFixingShiftInv]
  constructor <;> intro h <;> split_ifs at * <;> omega

private lemma zeroFixingShift_lt_iff {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    m < n ↔ zeroFixingShift m < zeroFixingShift n := by
  dsimp only [zeroFixingShift]
  constructor <;> intro h <;> split_ifs at * <;> omega

private lemma zeroFixingShift_finSupport
    (x : hahnSumSubgroup ℤ trivialZeroRatFiber) :
    { n : ℤ | trivialZeroRatOrderIso (zeroFixingShiftInv_eq_zero_iff n)
      ((x : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShiftInv n)) ≠ 0 }.Finite := by
  refine (x.2.image zeroFixingShift).subset fun n hn ↦ ?_
  have hne : (x : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShiftInv n) ≠ 0 := by
    simpa using hn
  exact ⟨zeroFixingShiftInv n, (mem_support _ _).mpr hne, zeroFixingShift_shiftInv n⟩

private lemma zeroFixingShiftInv_finSupport
    (x : hahnSumSubgroup ℤ trivialZeroRatFiber) :
    { n : ℤ | trivialZeroRatOrderIso (zeroFixingShift_eq_zero_iff n)
      ((x : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShift n)) ≠ 0 }.Finite := by
  refine (x.2.image zeroFixingShiftInv).subset fun n hn ↦ ?_
  have hne : (x : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShift n) ≠ 0 := by
    simpa using hn
  exact ⟨zeroFixingShift n, (mem_support _ _).mpr hne, zeroFixingShiftInv_shift n⟩

private def zeroFixingShiftAut :
    Multiplicative (AddAut (hahnSumSubgroup ℤ trivialZeroRatFiber)) :=
  Multiplicative.ofAdd
    { toFun := fun x ↦
        ⟨HahnProduct.mk
          (fun n ↦ trivialZeroRatOrderIso (zeroFixingShiftInv_eq_zero_iff n)
            ((x : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShiftInv n)))
          (zeroFixingShift_finSupport x).isPWO,
          zeroFixingShift_finSupport x⟩
      invFun := fun x ↦
        ⟨HahnProduct.mk
          (fun n ↦ trivialZeroRatOrderIso (zeroFixingShift_eq_zero_iff n)
            ((x : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShift n)))
          (zeroFixingShiftInv_finSupport x).isPWO,
          zeroFixingShiftInv_finSupport x⟩
      left_inv := fun x ↦ by
        ext n
        dsimp only
        rw [HahnProduct.mk_apply, HahnProduct.mk_apply, trivialZeroRatOrderIso_trans]
        exact trivialZeroRatOrderIso_apply_eq (x : HahnProduct ℤ trivialZeroRatFiber)
          (zeroFixingShiftInv_shift n) _
      right_inv := fun x ↦ by
        ext n
        dsimp only
        rw [HahnProduct.mk_apply, HahnProduct.mk_apply, trivialZeroRatOrderIso_trans]
        exact trivialZeroRatOrderIso_apply_eq (x : HahnProduct ℤ trivialZeroRatFiber)
          (zeroFixingShift_shiftInv n) _
      map_add' := fun x y ↦ by
        ext n
        change trivialZeroRatOrderIso (zeroFixingShiftInv_eq_zero_iff n)
            ((x : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShiftInv n) +
              (y : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShiftInv n)) =
          trivialZeroRatOrderIso (zeroFixingShiftInv_eq_zero_iff n)
            ((x : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShiftInv n)) +
          trivialZeroRatOrderIso (zeroFixingShiftInv_eq_zero_iff n)
            ((y : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShiftInv n))
        exact map_add _ _ _ }

private lemma zeroFixingShiftAut_mem_oAut :
    zeroFixingShiftAut ∈ oAutSubgroup (hahnSumSubgroup ℤ trivialZeroRatFiber) := by
  rw [mem_oAutSubgroup_iff_pos]
  intro g hg
  rw [lex_lt_iff] at hg ⊢
  obtain ⟨n, hlt, hn⟩ := hg
  simp only [ofLex_zero, HahnProduct.zero_apply] at hlt hn
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    have heq : (g : HahnProduct ℤ trivialZeroRatFiber) 0 = 0 :=
      trivialZeroRatFiber_zero_eq _
    change (0 : trivialZeroRatFiber 0) < (g : HahnProduct ℤ trivialZeroRatFiber) 0 at hn
    rw [heq] at hn
    exact lt_irrefl _ hn
  refine ⟨zeroFixingShift n, fun m hm ↦ ?_, ?_⟩
  · by_cases hm0 : m = 0
    · subst hm0
      exact (trivialZeroRatFiber_zero_eq _).symm
    · have hinv0 : zeroFixingShiftInv m ≠ 0 :=
        mt (zeroFixingShiftInv_eq_zero_iff m).mp hm0
      have hfm : zeroFixingShift (zeroFixingShiftInv m) < zeroFixingShift n := by
        rwa [zeroFixingShift_shiftInv m]
      have hkn : zeroFixingShiftInv m < n :=
        (zeroFixingShift_lt_iff hinv0 hn0).mpr hfm
      have hgk : (g : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShiftInv m) = 0 :=
        (hlt (zeroFixingShiftInv m) hkn).symm
      change (0 : trivialZeroRatFiber m) =
        trivialZeroRatOrderIso (zeroFixingShiftInv_eq_zero_iff m)
          ((g : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShiftInv m))
      rw [hgk, map_zero]
  · change (0 : trivialZeroRatFiber (zeroFixingShift n)) <
      trivialZeroRatOrderIso (zeroFixingShiftInv_eq_zero_iff (zeroFixingShift n))
        ((g : HahnProduct ℤ trivialZeroRatFiber) (zeroFixingShiftInv (zeroFixingShift n)))
    rw [← map_zero (trivialZeroRatOrderIso (zeroFixingShiftInv_eq_zero_iff (zeroFixingShift n))),
      map_lt_map_iff]
    have hpos_of_eq : ∀ k : ℤ, k = n →
        (0 : trivialZeroRatFiber k) < (g : HahnProduct ℤ trivialZeroRatFiber) k := by
      rintro k rfl
      exact hn
    exact hpos_of_eq (zeroFixingShiftInv (zeroFixingShift n)) (zeroFixingShiftInv_shift n)

private lemma val_zeroFixingShiftAut_single (m : ℤ) (a : trivialZeroRatFiber m) (ha : a ≠ 0) :
    ((zeroFixingShiftAut.toAdd ⟨single m a, single_mem_hahnSumSubgroup m a⟩ :
      hahnSumSubgroup ℤ trivialZeroRatFiber) :
      HahnProduct ℤ trivialZeroRatFiber).val = (zeroFixingShift m : WithTop ℤ) := by
  let y : HahnProduct ℤ trivialZeroRatFiber :=
    (zeroFixingShiftAut.toAdd ⟨single m a, single_mem_hahnSumSubgroup m a⟩ :
      hahnSumSubgroup ℤ trivialZeroRatFiber)
  have hy_ne : y (zeroFixingShift m) ≠ 0 := by
    change trivialZeroRatOrderIso (zeroFixingShiftInv_eq_zero_iff (zeroFixingShift m))
      (single m a (zeroFixingShiftInv (zeroFixingShift m))) ≠ 0
    have hne_of_eq : ∀ k : ℤ, k = m → single m a k ≠ 0 := by
      rintro k rfl
      simpa using ha
    exact (map_ne_zero_iff _ (trivialZeroRatOrderIso _).injective).mpr
      (hne_of_eq (zeroFixingShiftInv (zeroFixingShift m)) (zeroFixingShiftInv_shift m))
  refine val_eq_of_le ((mem_support y _).mpr hy_ne) fun n hn ↦ ?_
  by_contra! hlt
  have hne_fm : n ≠ zeroFixingShift m := hlt.ne
  have hne_inv : zeroFixingShiftInv n ≠ m := fun h ↦
    hne_fm (by rw [← h, zeroFixingShift_shiftInv])
  have hy0 : y n = 0 := by
    change trivialZeroRatOrderIso (zeroFixingShiftInv_eq_zero_iff n)
      (single m a (zeroFixingShiftInv n)) = 0
    rw [single_apply_of_ne hne_inv, map_zero]
  exact (mem_support y n).mp hn hy0

private lemma zeroFixingShiftAut_notMem_valAut :
    zeroFixingShiftAut ∉ valAutSubgroup (hahnSumSubgroup ℤ trivialZeroRatFiber) := by
  rintro ⟨τ, hτ⟩
  let qNeg : trivialZeroRatFiber (-1) := (fiberIsoRat (by decide : (-1 : ℤ) ≠ 0)).symm 1
  let qPos : trivialZeroRatFiber 1 := (fiberIsoRat (by decide : (1 : ℤ) ≠ 0)).symm 1
  have hqNeg : qNeg ≠ 0 := by simp [qNeg]
  have hqPos : qPos ≠ 0 := by simp [qPos]
  let xNeg : hahnSumSubgroup ℤ trivialZeroRatFiber :=
    ⟨single (-1) qNeg, single_mem_hahnSumSubgroup (-1) qNeg⟩
  let xPos : hahnSumSubgroup ℤ trivialZeroRatFiber :=
    ⟨single 1 qPos, single_mem_hahnSumSubgroup 1 qPos⟩
  have h1 := hτ xNeg
  have hxNeg_val : (xNeg : HahnProduct ℤ trivialZeroRatFiber).val = ((-1 : ℤ) : WithTop ℤ) :=
    val_single hqNeg
  rw [hxNeg_val, WithTop.map_coe, val_zeroFixingShiftAut_single (-1) qNeg hqNeg,
    WithTop.coe_inj] at h1
  have hτNeg : τ (-1) = 1 := by
    have hshift : zeroFixingShift (-1) = 1 := by decide
    omega
  have h2 := hτ xPos
  have hxPos_val : (xPos : HahnProduct ℤ trivialZeroRatFiber).val = ((1 : ℤ) : WithTop ℤ) :=
    val_single hqPos
  rw [hxPos_val, WithTop.map_coe, val_zeroFixingShiftAut_single 1 qPos hqPos,
    WithTop.coe_inj] at h2
  have hτPos : τ 1 = 2 := by
    have hshift : zeroFixingShift 1 = 2 := by decide
    omega
  have hlt1 : τ (-1) < τ 0 := τ.strictMono (by decide)
  have hlt2 : τ 0 < τ 1 := τ.strictMono (by decide)
  omega

/-- Clarification 5c (§2 L512–516, `rmk:oAut<vAut`): without nontrivial components
(`Nontrivial (A γ)`), `oAutSubgroup G ≤ valAutSubgroup G` fails even when all components are
Archimedean: on `ℤ` with `A 0 = ⊥` and `A n = ℚ` for `n ≠ 0`, `G = hahnSumSubgroup ℤ A` is a Hahn
group with Archimedean fibers, yet the `+1` shift on `ℤ \ {0}` lies in `oAutSubgroup G` and not
`valAutSubgroup G`. -/
theorem oAut_not_le_valAut_of_trivial_fiber :
    ∃ (A : ℤ → Type) (_ : ∀ n, AddCommGroup (A n)) (_ : ∀ n, LinearOrder (A n))
      (_ : ∀ n, IsOrderedAddMonoid (A n)),
      (∀ n, Archimedean (A n)) ∧
        ¬ (oAutSubgroup (hahnSumSubgroup ℤ A) ≤ valAutSubgroup (hahnSumSubgroup ℤ A)) := by
  refine ⟨trivialZeroRatFiber, inferInstance, inferInstance, inferInstance, inferInstance,
    fun hle ↦ zeroFixingShiftAut_notMem_valAut (hle zeroFixingShiftAut_mem_oAut)⟩

private lemma intOrderIso_add_one (f : ℤ ≃o ℤ) (n : ℤ) : f (n + 1) = f n + 1 := by
  have hlt : f n < f (n + 1) := f.strictMono (by omega)
  obtain ⟨m, hm⟩ := f.surjective (f n + 1)
  have hnm : n < m := f.lt_iff_lt.mp (hm.symm ▸ (by omega : f n < f n + 1))
  have hle : f (n + 1) ≤ f n + 1 := hm ▸ f.monotone (by omega : n + 1 ≤ m)
  omega

private lemma intOrderIso_apply (f : ℤ ≃o ℤ) (n : ℤ) : f n = f 0 + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have hstep := intOrderIso_add_one f i
    omega
  | pred i ih =>
    have hstep := intOrderIso_add_one f (-(i : ℤ) - 1)
    have hsub : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := by omega
    rw [hsub] at hstep
    omega

private lemma intOrderIso_mul_comm (f g : ℤ ≃o ℤ) : f * g = g * f := by
  ext n
  rw [RelIso.mul_apply, RelIso.mul_apply,
    intOrderIso_apply f (g n), intOrderIso_apply g n,
    intOrderIso_apply g (f n), intOrderIso_apply f n]
  omega

private lemma addAutInt_apply (φ : AddAut ℤ) (x : ℤ) : φ x = x * φ 1 := by
  calc φ x = φ (x • (1 : ℤ)) := by simp
    _ = x • φ 1 := map_zsmul φ x 1
    _ = x * φ 1 := smul_eq_mul x (φ 1)

private lemma multAddAutInt_mul_comm (φ ψ : Multiplicative (AddAut ℤ)) : φ * ψ = ψ * φ := by
  refine Multiplicative.toAdd.injective (AddEquiv.ext fun x ↦ ?_)
  change (φ.toAdd + ψ.toAdd) x = (ψ.toAdd + φ.toAdd) x
  rw [AddAut.add_apply, AddAut.add_apply,
    addAutInt_apply φ.toAdd (ψ.toAdd x), addAutInt_apply ψ.toAdd x,
    addAutInt_apply ψ.toAdd (φ.toAdd x), addAutInt_apply φ.toAdd x]
  ring

private lemma ratOrderAddMonoidIso_apply (f : ℚ ≃+o ℚ) (q : ℚ) : f q = q * f 1 := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q.den : ℕ) • q = q.num • (1 : ℚ) := by
    rw [nsmul_eq_mul, zsmul_eq_mul 1 q.num, mul_one]
    calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
          rw [Rat.num_div_den]
      _ = (q.num : ℚ) := mul_div_cancel₀ _ hden
  have hmap : (q.den : ℚ) * f q = (q.num : ℚ) * f 1 := by
    calc (q.den : ℚ) * f q = (q.den : ℕ) • f q := (nsmul_eq_mul q.den (f q)).symm
      _ = f ((q.den : ℕ) • q) := (map_nsmul f.toAddEquiv q.den q).symm
      _ = f (q.num • (1 : ℚ)) := by rw [hq]
      _ = q.num • f 1 := map_zsmul f.toAddEquiv q.num 1
      _ = (q.num : ℚ) * f 1 := zsmul_eq_mul (f 1) q.num
  calc f q = (q.den : ℚ)⁻¹ * ((q.den : ℚ) * f q) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
    _ = (q.den : ℚ)⁻¹ * ((q.num : ℚ) * f 1) := by rw [hmap]
    _ = ((q.num : ℚ) / (q.den : ℚ)) * f 1 := by ring
    _ = q * f 1 := by rw [Rat.num_div_den]

private lemma ratOrderAddMonoidIso_mul_comm (f g : ℚ ≃+o ℚ) : f * g = g * f := by
  ext q
  rw [OrderAddMonoidIso.mul_apply, OrderAddMonoidIso.mul_apply,
    ratOrderAddMonoidIso_apply f (g q), ratOrderAddMonoidIso_apply g q,
    ratOrderAddMonoidIso_apply g (f q), ratOrderAddMonoidIso_apply f q]
  ring

/-- Clarification 6 (§2 L458–463, specifically L461): for a balanced Hahn group `∐ ℤ, ℤ`,
`SkeletonAut ℤ (fun _ : ℤ ↦ ℤ)` is not isomorphic to the literal direct product
`(ℤ ≃o ℤ) × (∀ _ : ℤ, Multiplicative (AddAut ℤ))`: the direct product is abelian whereas
`shiftOneOrderIso` acts non-trivially by shifting coordinates in the skeleton automorphism group.
-/
theorem balanced_skeletonAut_not_mulEquiv_prod :
    IsEmpty
      (SkeletonAut ℤ (fun _ : ℤ ↦ ℤ) ≃* ((ℤ ≃o ℤ) × (∀ _ : ℤ, Multiplicative (AddAut ℤ)))) := by
  refine ⟨fun e ↦ ?_⟩
  let σ : SkeletonAut ℤ (fun _ : ℤ ↦ ℤ) :=
    ⟨1, fun n ↦ if n = 0 then AddEquiv.neg ℤ else AddEquiv.refl ℤ⟩
  let τ : SkeletonAut ℤ (fun _ : ℤ ↦ ℤ) := ⟨shiftOneOrderIso, fun _ ↦ AddEquiv.refl ℤ⟩
  have hcomm : e σ * e τ = e τ * e σ :=
    Prod.ext (intOrderIso_mul_comm _ _) (funext fun _ ↦ multAddAutInt_mul_comm _ _)
  have hst : σ * τ = τ * σ :=
    e.injective (by rw [map_mul, map_mul, hcomm])
  have hval := congrArg (fun x : SkeletonAut ℤ (fun _ : ℤ ↦ ℤ) ↦ (x.comp (-1) 1 : ℤ)) hst
  have h1 : (σ * τ).comp (-1) 1 = (-1 : ℤ) := by
    rw [SkeletonAut.mul_comp]
    change (if shiftOneOrderIso (-1) = (0 : ℤ) then AddEquiv.neg ℤ else AddEquiv.refl ℤ)
      ((AddEquiv.refl ℤ) 1) = -1
    simp [shiftOneOrderIso_apply]
  have h2 : (τ * σ).comp (-1) 1 = (1 : ℤ) := by
    rw [SkeletonAut.mul_comp]
    change (AddEquiv.refl ℤ)
      ((if (-1 : ℤ) = 0 then AddEquiv.neg ℤ else AddEquiv.refl ℤ) 1) = 1
    simp
  rw [h1, h2] at hval
  omega

/-- Clarification 6 (§2 L458–463, specifically L461): for the ordered balanced Hahn group
`∐ ℤ, ℚ`, `OrderSkeletonAut ℤ (fun _ : ℤ ↦ ℚ)` is not isomorphic to the direct product
`(ℤ ≃o ℤ) × (∀ _ : ℤ, ℚ ≃+o ℚ)`: the direct product is abelian whereas shifting indices fails to
commute with scaling coordinate `0` by `2`. -/
theorem balanced_orderSkeletonAut_not_mulEquiv_prod :
    IsEmpty (OrderSkeletonAut ℤ (fun _ : ℤ ↦ ℚ) ≃* ((ℤ ≃o ℤ) × (∀ _ : ℤ, ℚ ≃+o ℚ))) := by
  refine ⟨fun e ↦ ?_⟩
  let σ : OrderSkeletonAut ℤ (fun _ : ℤ ↦ ℚ) :=
    ⟨1, fun n ↦ if n = 0 then ratScaleIso 2 (by norm_num) else 1⟩
  let τ : OrderSkeletonAut ℤ (fun _ : ℤ ↦ ℚ) := ⟨shiftOneOrderIso, fun _ ↦ 1⟩
  have hcomm : e σ * e τ = e τ * e σ :=
    Prod.ext (intOrderIso_mul_comm _ _) (funext fun _ ↦ ratOrderAddMonoidIso_mul_comm _ _)
  have hst : σ * τ = τ * σ :=
    e.injective (by rw [map_mul, map_mul, hcomm])
  have hval := congrArg (fun x : OrderSkeletonAut ℤ (fun _ : ℤ ↦ ℚ) ↦ (x.comp (-1) 1 : ℚ)) hst
  have h1 : (σ * τ).comp (-1) 1 = (2 : ℚ) := by
    rw [OrderSkeletonAut.mul_comp]
    change (if shiftOneOrderIso (-1) = (0 : ℤ) then ratScaleIso 2 (by norm_num) else 1)
      ((1 : ℚ ≃+o ℚ) 1) = 2
    simp [shiftOneOrderIso_apply, ratScaleIso]
  have h2 : (τ * σ).comp (-1) 1 = (1 : ℚ) := by
    rw [OrderSkeletonAut.mul_comp]
    change (1 : ℚ ≃+o ℚ)
      ((if (-1 : ℤ) = 0 then ratScaleIso 2 (by norm_num) else 1) 1) = 1
    simp
  rw [h1, h2] at hval
  norm_num at hval

end ErrataCounterexamples

end Papers.arxiv_2302_06290
