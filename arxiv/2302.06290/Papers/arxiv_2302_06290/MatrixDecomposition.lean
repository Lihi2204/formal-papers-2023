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
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2302_06290.Skeleton
public import Papers.arxiv_2302_06290.SkeletonLifting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Matrix Representation and Semidirect Decomposition of `oAut_Γ G`

Formalizes Section 4 (Part 1, through `prop:oAutGamma-G-direct product`) of `arXiv:2302.06290`:
`ColFiniteMatrix` (`Δ`), `colFiniteMatrixRingEquivEnd` (`rmk:isom-End-Delta`),
`lowerTriangularOrderSubmonoid` (`T`), Conrad's lemma (`conrad_lemma0`, `uToOAut`,
`uMulEquivOAutRankId`), `U¹`, `Uᵈ`, and `prop_oAutGamma_direct_product_rankId`.
-/

public section
namespace Papers.arxiv_2302_06290
open PaperLib HahnProduct
open scoped PaperLib.OrderAddMonoidIso

section ColFiniteMatrices

/-- Column-finite `Γ × Γ` matrices `M` with entries `M.entry α β : A β →+ A α` (`Δ`). -/
structure ColFiniteMatrix (Γ : Type*) (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)] where
  /-- Matrix entry homomorphism from column `β` to row `α`. -/
  entry : ∀ α β : Γ, A β →+ A α
  /-- Column-finiteness: each column vector `α ↦ entry α β a` has finite support. -/
  col_finite : ∀ (β : Γ) (a : A β), { α : Γ | entry α β a ≠ 0 }.Finite

/-- Extensionality for `ColFiniteMatrix`. -/
@[ext] theorem ColFiniteMatrix.ext {Γ : Type*} {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
    {M N : ColFiniteMatrix Γ A} (h : ∀ α β, M.entry α β = N.entry α β) : M = N := by
  cases M; cases N; simp only [ColFiniteMatrix.mk.injEq]; exact funext₂ h

variable {Γ : Type*} {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]

private noncomputable def diagMatrixOf (d : ∀ α, A α →+ A α) : ColFiniteMatrix Γ A where
  entry α β := by
    classical
    exact if h : β = α then (d α).comp (fiberCast A h).toAddMonoidHom else 0
  col_finite β a := (Set.finite_singleton β).subset fun α hα ↦ by
    classical
    by_contra hne; exact hα (by split_ifs with h <;> [exact absurd h.symm hne; rfl])

private lemma diagMatrixOf_entry_self (d : ∀ α, A α →+ A α) (α : Γ) :
    (diagMatrixOf d).entry α α = d α := by
  classical
  ext a; change (if h : α = α then (d α).comp (fiberCast A h).toAddMonoidHom else 0) a = _; simp

private lemma diagMatrixOf_entry_of_ne (d : ∀ α, A α →+ A α) {α β : Γ} (h : α ≠ β) :
    (diagMatrixOf d).entry α β = 0 := by
  classical
  change (if h' : β = α then (d α).comp (fiberCast A h').toAddMonoidHom else 0) = 0; simp [h.symm]

private lemma finite_binop_col (M N : ColFiniteMatrix Γ A) (f : ∀ α β, A β →+ A α)
    (hf : ∀ α β a, M.entry α β a = 0 → N.entry α β a = 0 → f α β a = 0)
    (β : Γ) (a : A β) : { α : Γ | f α β a ≠ 0 }.Finite :=
  ((M.col_finite β a).union (N.col_finite β a)).subset fun α hα ↦ by_contra fun hm ↦
    hα (hf α β a (not_not.mp fun h ↦ hm (Or.inl h)) (not_not.mp fun h ↦ hm (Or.inr h)))

/-- Zero matrix in `ColFiniteMatrix Γ A`. -/
instance instZeroColFiniteMatrix : Zero (ColFiniteMatrix Γ A) :=
  ⟨{ entry := fun _ _ ↦ 0, col_finite := fun _ _ ↦ by simp }⟩
/-- Identity matrix in `ColFiniteMatrix Γ A`. -/
noncomputable instance instOneColFiniteMatrix : One (ColFiniteMatrix Γ A) := ⟨
  { entry := fun α β ↦ by
      classical
      exact if h : β = α then (fiberCast A h).toAddMonoidHom else 0
    col_finite := fun β _ ↦ (Set.finite_singleton β).subset fun α hα ↦ by
      classical
      by_contra hne; exact hα (by split_ifs with h <;> [exact absurd h.symm hne; rfl]) }⟩
/-- Entrywise addition on `ColFiniteMatrix Γ A`. -/
instance instAddColFiniteMatrix : Add (ColFiniteMatrix Γ A) := ⟨fun M N ↦
  { entry := fun α β ↦ M.entry α β + N.entry α β
    col_finite := fun β a ↦ by
      exact finite_binop_col M N (fun α β ↦ M.entry α β + N.entry α β)
        (fun _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) β a }⟩
/-- Entrywise negation on `ColFiniteMatrix Γ A`. -/
instance instNegColFiniteMatrix : Neg (ColFiniteMatrix Γ A) := ⟨fun M ↦
  { entry := fun α β ↦ -M.entry α β
    col_finite := fun β a ↦ by simpa using M.col_finite β a }⟩
/-- Entrywise subtraction on `ColFiniteMatrix Γ A`. -/
instance instSubColFiniteMatrix : Sub (ColFiniteMatrix Γ A) := ⟨fun M N ↦
  { entry := fun α β ↦ M.entry α β - N.entry α β
    col_finite := fun β a ↦ by
      exact finite_binop_col M N (fun α β ↦ M.entry α β - N.entry α β)
        (fun _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) β a }⟩

private lemma sum_dep_subset {C : Type*} [AddCommMonoid C] (g : ∀ β, A β) (f : ∀ β, A β →+ C)
    {s t : Finset Γ} (hs : ∀ β, g β ≠ 0 → β ∈ s) (hst : s ⊆ t) :
    ∑ β ∈ s, f β (g β) = ∑ β ∈ t, f β (g β) :=
  Finset.sum_subset hst fun β _ hβ ↦ by rw [not_not.mp fun h ↦ hβ (hs β h), map_zero]

private lemma sum_dep_add {C : Type*} [AddCommMonoid C] (f : ∀ β, A β →+ C)
    (g₁ g₂ g₁₂ : ∀ β, A β) {s₁ s₂ s₁₂ : Finset Γ}
    (h₁ : ∀ β, g₁ β ≠ 0 → β ∈ s₁) (h₂ : ∀ β, g₂ β ≠ 0 → β ∈ s₂)
    (h₁₂ : ∀ β, g₁₂ β ≠ 0 → β ∈ s₁₂) (hg : ∀ β, g₁₂ β = g₁ β + g₂ β) :
    ∑ β ∈ s₁₂, f β (g₁₂ β) = (∑ β ∈ s₁, f β (g₁ β)) + ∑ β ∈ s₂, f β (g₂ β) := by
  classical
  rw [sum_dep_subset _ f h₁₂ Finset.subset_union_left,
    sum_dep_subset _ f h₁ (Finset.subset_union_left.trans Finset.subset_union_right),
    sum_dep_subset _ f h₂ (Finset.subset_union_right.trans Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [hg, map_add]

private lemma sum_col_finite (M : ColFiniteMatrix Γ A) (s : Finset Γ) (g : ∀ β, A β) :
    { α : Γ | (∑ β ∈ s, M.entry α β (g β)) ≠ 0 }.Finite :=
  (s.finite_toSet.biUnion fun β _ ↦ M.col_finite β (g β)).subset fun _ hα ↦ by_contra fun hm ↦
    hα (Finset.sum_eq_zero fun _ hβ ↦ not_not.mp fun h ↦ hm (Set.mem_biUnion hβ h))

/-- Column-finite matrix multiplication on `ColFiniteMatrix Γ A`. -/
noncomputable instance instMulColFiniteMatrix : Mul (ColFiniteMatrix Γ A) := ⟨fun M N ↦
  { entry := fun α γ ↦
      { toFun := fun c ↦ ∑ β ∈ (N.col_finite γ c).toFinset, M.entry α β (N.entry β γ c)
        map_zero' := by simp
        map_add' c₁ c₂ := by
          exact sum_dep_add (M.entry α) (fun β ↦ N.entry β γ c₁)
            (fun β ↦ N.entry β γ c₂) (fun β ↦ N.entry β γ (c₁ + c₂))
            (fun _ h ↦ (N.col_finite _ _).mem_toFinset.mpr h)
            (fun _ h ↦ (N.col_finite _ _).mem_toFinset.mpr h)
            (fun _ h ↦ (N.col_finite _ _).mem_toFinset.mpr h) fun _ ↦ map_add _ _ _ }
    col_finite γ c := by
      exact sum_col_finite M (N.col_finite γ c).toFinset fun β ↦ N.entry β γ c }⟩

@[simp] theorem zero_entry (α β : Γ) : (0 : ColFiniteMatrix Γ A).entry α β = 0 := by rfl
@[simp] theorem add_entry (M N : ColFiniteMatrix Γ A) (α β : Γ) :
    (M + N).entry α β = M.entry α β + N.entry α β := by rfl
@[simp] theorem neg_entry (M : ColFiniteMatrix Γ A) (α β : Γ) :
    (-M).entry α β = -M.entry α β := by rfl
@[simp] theorem sub_entry (M N : ColFiniteMatrix Γ A) (α β : Γ) :
    (M - N).entry α β = M.entry α β - N.entry α β := by rfl
@[simp] theorem one_entry_self (α : Γ) :
    (1 : ColFiniteMatrix Γ A).entry α α = AddMonoidHom.id (A α) := by
  classical
  ext a; change (if h : α = α then (fiberCast A h).toAddMonoidHom else 0) a = a; simp
@[simp] theorem one_entry_of_ne {α β : Γ} (h : α ≠ β) :
    (1 : ColFiniteMatrix Γ A).entry α β = 0 := by
  classical
  change (if h' : β = α then (fiberCast A h').toAddMonoidHom else 0) = 0; simp [h.symm]
@[simp] theorem mul_entry_apply (M N : ColFiniteMatrix Γ A) (α γ : Γ) (c : A γ) : (M * N).entry α
    γ c = ∑ β ∈ (N.col_finite γ c).toFinset, M.entry α β (N.entry β γ c) := rfl
/-- Evaluation of `(M * N).entry α γ c` over any finite superset `S`. -/
theorem mul_entry_apply_of_subset {M N : ColFiniteMatrix Γ A} {α γ : Γ} {c : A γ}
    {S : Finset Γ} (hS : ∀ β, N.entry β γ c ≠ 0 → β ∈ S) :
    (M * N).entry α γ c = ∑ β ∈ S, M.entry α β (N.entry β γ c) := by
  classical
  exact (mul_entry_apply M N α γ c).trans ((sum_dep_subset _ (M.entry α) (fun _ h ↦
    (N.col_finite _ _).mem_toFinset.mpr h) Finset.subset_union_left).trans
      (sum_dep_subset _ (M.entry α) hS Finset.subset_union_right).symm)

private lemma diagMatrixOf_mul (d₁ d₂ : ∀ α, A α →+ A α) :
    diagMatrixOf d₁ * diagMatrixOf d₂ = diagMatrixOf fun α ↦ (d₁ α).comp (d₂ α) := by
  refine ColFiniteMatrix.ext fun α γ ↦ AddMonoidHom.ext fun c ↦ ?_
  rw [mul_entry_apply_of_subset (S := {γ}) fun β hβ ↦ by_contra fun hm ↦
    hβ (by rw [diagMatrixOf_entry_of_ne d₂ (Finset.mem_singleton.not.mp hm)]; rfl),
    Finset.sum_singleton]
  rcases eq_or_ne α γ with rfl | hne <;> [simp [diagMatrixOf_entry_self];
    simp [diagMatrixOf_entry_of_ne d₁ hne, diagMatrixOf_entry_of_ne _ hne]]
private lemma diagMatrixOf_mul_eq_one {d₁ d₂ : ∀ α, A α →+ A α}
    (hd : ∀ α a, d₁ α (d₂ α a) = a) : diagMatrixOf d₁ * diagMatrixOf d₂ = 1 := by
  rw [diagMatrixOf_mul]; refine ColFiniteMatrix.ext fun α β ↦ ?_
  rcases eq_or_ne α β with rfl | hne
  · rw [diagMatrixOf_entry_self, one_entry_self]; exact AddMonoidHom.ext (hd α)
  · rw [diagMatrixOf_entry_of_ne _ hne, one_entry_of_ne hne]

section ToEndFun
variable [PartialOrder Γ]
private def coordEv (α : Γ) : hahnSumSubgroup Γ A →+ A α :=
  { toFun := fun y ↦ (y : HahnProduct Γ A) α, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private noncomputable def singleHom (β : Γ) : A β →+ hahnSumSubgroup Γ A where
  toFun a := ⟨single β a, single_mem_hahnSumSubgroup β a⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
private noncomputable def toEndFun (M : ColFiniteMatrix Γ A) :
    AddMonoid.End (hahnSumSubgroup Γ A) where
  toFun x := ⟨HahnProduct.mk (fun α ↦ ∑ β ∈ (mem_hahnSumSubgroup_iff.mp x.2).toFinset,
    M.entry α β ((x : HahnProduct Γ A) β)) (sum_col_finite M _ _).isPWO, sum_col_finite M _ _⟩
  map_zero' := by ext; simp
  map_add' x y := by
    ext α; exact sum_dep_add (M.entry α) (x : HahnProduct Γ A) (y : HahnProduct Γ A)
      ((x + y : hahnSumSubgroup Γ A) : HahnProduct Γ A)
      (fun _ h ↦ (mem_hahnSumSubgroup_iff.mp x.2).mem_toFinset.mpr h)
      (fun _ h ↦ (mem_hahnSumSubgroup_iff.mp y.2).mem_toFinset.mpr h)
      (fun _ h ↦ (mem_hahnSumSubgroup_iff.mp (x + y).2).mem_toFinset.mpr h) fun _ ↦ rfl
private lemma toEndFun_single (M : ColFiniteMatrix Γ A) (γ : Γ) (a : A γ) (α : Γ) :
    ((toEndFun M (singleHom γ a) : hahnSumSubgroup Γ A) : HahnProduct Γ A) α = M.entry α γ a := by
  change ∑ β ∈ _, M.entry α β (single γ a β) = _; rcases eq_or_ne a 0 with rfl | ha; · simp
  rw [Finset.sum_eq_single γ (fun β _ hne ↦ by rw [single_apply_of_ne hne, map_zero])
    (fun h ↦ absurd ((mem_hahnSumSubgroup_iff.mp (singleHom γ a).2).mem_toFinset.mpr
      (by simpa [singleHom] using ha)) h), single_apply_same]
private lemma toEndFun_injective : Function.Injective (toEndFun (Γ := Γ) (A := A)) :=
  fun _ _ h ↦ ColFiniteMatrix.ext fun α β ↦ AddMonoidHom.ext fun a ↦ by
    simpa only [toEndFun_single] using congrArg (fun φ : AddMonoid.End (hahnSumSubgroup Γ A) ↦
      ((φ (singleHom β a) : hahnSumSubgroup Γ A) : HahnProduct Γ A) α) h
private lemma toEndFun_one : toEndFun (1 : ColFiniteMatrix Γ A) = 1 := by
  ext x α; change (∑ β ∈ _, (1 : ColFiniteMatrix Γ A).entry α β ((x : HahnProduct Γ A) β)) = _
  rw [Finset.sum_eq_single α (fun _ _ hne ↦ by simp [hne.symm]) fun h ↦ by
    simp [not_not.mp fun h0 ↦ h ((mem_hahnSumSubgroup_iff.mp x.2).mem_toFinset.mpr h0)]]
  simp
private lemma toEndFun_add (M N : ColFiniteMatrix Γ A) :
    toEndFun (M + N) = toEndFun M + toEndFun N := by ext x α; exact Finset.sum_add_distrib
private lemma toEndFun_mul (M N : ColFiniteMatrix Γ A) :
    toEndFun (M * N) = toEndFun M * toEndFun N := by
  classical
  ext x α; let sx := (mem_hahnSumSubgroup_iff.mp x.2).toFinset
  let f : Γ → Finset Γ := fun γ ↦ (N.col_finite γ ((x : HahnProduct Γ A) γ)).toFinset
  let B := (mem_hahnSumSubgroup_iff.mp (toEndFun N x).2).toFinset ∪ sx.biUnion f
  have hL : ((toEndFun (M * N) x : hahnSumSubgroup Γ A) : HahnProduct Γ A) α =
      ∑ γ ∈ sx, ∑ β ∈ B, M.entry α β (N.entry β γ ((x : HahnProduct Γ A) γ)) :=
    Finset.sum_congr rfl fun γ hγ ↦ sum_dep_subset _ (M.entry α) (fun _ h ↦
      (N.col_finite _ _).mem_toFinset.mpr h) ((Finset.subset_biUnion_of_mem f hγ).trans
        Finset.subset_union_right)
  rw [hL, Finset.sum_comm]; symm
  change ∑ β ∈ _, M.entry α β (((toEndFun N x : hahnSumSubgroup Γ A) : HahnProduct Γ A) β) = _
  rw [Finset.sum_subset Finset.subset_union_left fun β _ hβ ↦ by
    rw [not_not.mp fun h ↦ hβ ((mem_hahnSumSubgroup_iff.mp
      (toEndFun N x).2).mem_toFinset.mpr h), map_zero]]
  exact Finset.sum_congr rfl fun β _ ↦ map_sum (M.entry α β) _ _
end ToEndFun

@[instance_reducible] private def discretePO (Γ : Type*) : PartialOrder Γ where
  le := (· = ·); le_refl _ := rfl; le_trans _ _ _ := Eq.trans; le_antisymm _ _ h _ := h
private lemma eq_end {M N : ColFiniteMatrix Γ A}
    (h : ∀ [PartialOrder Γ], toEndFun M = toEndFun N) : M = N := by
  let _ := discretePO Γ; exact toEndFun_injective h
/-- Ring structure on `ColFiniteMatrix Γ A`. -/
noncomputable instance instRing : Ring (ColFiniteMatrix Γ A) := fast_instance%
  { add_assoc := fun _ _ _ ↦ by ext; exact add_assoc _ _ _
    zero_add := fun _ ↦ by ext; simp, add_zero := fun _ ↦ by ext; simp
    neg_add_cancel := fun _ ↦ by ext; exact neg_add_cancel _
    add_comm := fun _ _ ↦ by ext; exact add_comm _ _
    sub_eq_add_neg := fun _ _ ↦ by ext; exact sub_eq_add_neg _ _
    nsmul := nsmulRec, zsmul := zsmulRec
    mul_assoc := fun _ _ _ ↦ by exact eq_end (by intro _; simp [toEndFun_mul, mul_assoc])
    one_mul := fun _ ↦ by exact eq_end (by intro _; simp [toEndFun_mul, toEndFun_one])
    mul_one := fun _ ↦ by exact eq_end (by intro _; simp [toEndFun_mul, toEndFun_one])
    left_distrib := fun _ _ _ ↦ by
      exact eq_end (by intro _; simp [toEndFun_mul, toEndFun_add, left_distrib])
    right_distrib := fun _ _ _ ↦ by
      exact eq_end (by intro _; simp [toEndFun_mul, toEndFun_add, right_distrib])
    zero_mul := fun _ ↦ by ext; simp, mul_zero := fun _ ↦ by ext; simp }

section EndIso
variable [PartialOrder Γ]
private lemma sum_single_eq (x : hahnSumSubgroup Γ A) : x =
    ∑ β ∈ (mem_hahnSumSubgroup_iff.mp x.2).toFinset, singleHom β ((x : HahnProduct Γ A) β) := by
  ext α; change coordEv α x = coordEv α (∑ β ∈ _, _); rw [map_sum]
  rw [Finset.sum_eq_single α (fun _ _ hne ↦ single_apply_of_ne hne.symm _) fun h ↦ by
    rw [not_not.mp fun h0 ↦ h ((mem_hahnSumSubgroup_iff.mp x.2).mem_toFinset.mpr h0), map_zero,
      map_zero]]
  exact (single_apply_same α _).symm
private noncomputable def endToMatrix (φ : AddMonoid.End (hahnSumSubgroup Γ A)) :
    ColFiniteMatrix Γ A where
  entry α β := (coordEv α).comp (φ.comp (singleHom β))
  col_finite β a := (φ (singleHom β a)).2
/-- Ring isomorphism `Δ ≃+* End (hahnSumSubgroup Γ A)` (`rmk:isom-End-Delta`). -/
noncomputable def colFiniteMatrixRingEquivEnd :
    ColFiniteMatrix Γ A ≃+* AddMonoid.End (hahnSumSubgroup Γ A) where
  toFun := toEndFun; invFun := endToMatrix
  left_inv M := ColFiniteMatrix.ext fun α β ↦ AddMonoidHom.ext fun a ↦ toEndFun_single M β a α
  right_inv φ := by ext x α; have hev := congrArg (coordEv α) (congrArg φ (sum_single_eq x))
                    rw [map_sum, map_sum] at hev; exact hev.symm
  map_mul' := toEndFun_mul; map_add' := toEndFun_add
theorem colFiniteMatrixRingEquivEnd_apply_apply (M : ColFiniteMatrix Γ A)
    (x : hahnSumSubgroup Γ A) (α : Γ) : ((colFiniteMatrixRingEquivEnd M x :
      hahnSumSubgroup Γ A) : HahnProduct Γ A) α = ∑ β ∈ (mem_hahnSumSubgroup_iff.mp x.2).toFinset,
    M.entry α β ((x : HahnProduct Γ A) β) := by rfl
@[simp] theorem colFiniteMatrixRingEquivEnd_single (M : ColFiniteMatrix Γ A) (γ : Γ) (a : A γ)
    (α : Γ) : ((colFiniteMatrixRingEquivEnd M ⟨single γ a, single_mem_hahnSumSubgroup γ a⟩ :
      hahnSumSubgroup Γ A) : HahnProduct Γ A) α = M.entry α γ a := toEndFun_single M γ a α
@[simp] theorem colFiniteMatrixRingEquivEnd_symm_entry (φ : AddMonoid.End (hahnSumSubgroup Γ A))
    (α β : Γ) (a : A β) : (colFiniteMatrixRingEquivEnd.symm φ).entry α β a =
    ((φ ⟨single β a, single_mem_hahnSumSubgroup β a⟩ : hahnSumSubgroup Γ A) :
      HahnProduct Γ A) α := by rfl
/-- Isomorphism `(ColFiniteMatrix Γ A)ˣ ≃* Multiplicative (AddAut G)` (`rmk:isom-End-Delta`). -/
noncomputable def colFiniteUnitsMulEquivAddAut :
    (ColFiniteMatrix Γ A)ˣ ≃* Multiplicative (AddAut (hahnSumSubgroup Γ A)) :=
  (Units.mapEquiv colFiniteMatrixRingEquivEnd.toMulEquiv).trans AddAut.unitsEndMulEquiv
@[simp] theorem colFiniteUnitsMulEquivAddAut_apply_coe (u : (ColFiniteMatrix Γ A)ˣ)
    (x : hahnSumSubgroup Γ A) : (colFiniteUnitsMulEquivAddAut u).toAdd x =
      colFiniteMatrixRingEquivEnd (u : ColFiniteMatrix Γ A) x := by rfl
@[simp] theorem colFiniteUnitsMulEquivAddAut_symm_apply_val
    (σ : Multiplicative (AddAut (hahnSumSubgroup Γ A))) :
    ((colFiniteUnitsMulEquivAddAut.symm σ : (ColFiniteMatrix Γ A)ˣ) : ColFiniteMatrix Γ A) =
      colFiniteMatrixRingEquivEnd.symm (AddAut.unitsEndMulEquiv.symm σ).val := by rfl
end EndIso
end ColFiniteMatrices

section LowerTriangularAndConrad

private lemma mul_entry_diag_of_lower {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] {M N : ColFiniteMatrix Γ A} (hM : ∀ {α β}, α < β → M.entry α β = 0)
    (hN : ∀ {α β}, α < β → N.entry α β = 0) (α : Γ) (a : A α) :
    (M * N).entry α α a = M.entry α α (N.entry α α a) :=
  (mul_entry_apply_of_subset (S := insert α (N.col_finite α a).toFinset) fun _ h ↦
    Finset.mem_insert_of_mem ((N.col_finite α a).mem_toFinset.mpr h)).trans <|
    Finset.sum_eq_single α (fun _ _ hne ↦ by rcases lt_or_gt_of_ne hne with h | h <;>
      [rw [hN h, AddMonoidHom.zero_apply, map_zero]; rw [hM h, AddMonoidHom.zero_apply]]) fun h ↦
      absurd (Finset.mem_insert_self α _) h

section ExplicitLower
variable (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, PartialOrder (A γ)]
/-- Multiplicative submonoid `T` of lower-triangular column-finite matrices with ordered
automorphisms `A α ≃+o A α` on the diagonal. -/
def lowerTriangularOrderSubmonoid : Submonoid (ColFiniteMatrix Γ A) where
  carrier := { M | (∀ {α β}, α < β → M.entry α β = 0) ∧
    (∀ α, ∃ e : A α ≃+o A α, M.entry α α = (e : A α →+ A α)) }
  one_mem' := ⟨fun h ↦ one_entry_of_ne h.ne, fun α ↦ ⟨OrderAddMonoidIso.refl (A α), by ext; simp⟩⟩
  mul_mem' {M N} hM hN := ⟨fun {α γ} hαγ ↦ AddMonoidHom.ext fun c ↦ by
    rw [mul_entry_apply]; exact Finset.sum_eq_zero fun β _ ↦ by
      rcases lt_or_ge β γ with h | h
      · rw [hN.1 h, AddMonoidHom.zero_apply, map_zero]
      · rw [hM.1 (hαγ.trans_le h), AddMonoidHom.zero_apply], fun α ↦ by
    obtain ⟨eM, heM⟩ := hM.2 α; obtain ⟨eN, heN⟩ := hN.2 α
    exact ⟨eN.trans eM, AddMonoidHom.ext fun c ↦ by
      rw [mul_entry_diag_of_lower hM.1 hN.1, heM, heN]; rfl⟩⟩
/-- Definitional characterization of `lowerTriangularOrderSubmonoid`. -/
theorem lowerTriangularOrderSubmonoid_def :
    (lowerTriangularOrderSubmonoid Γ A : Set (ColFiniteMatrix Γ A)) = { M | (∀ {α β}, α < β →
      M.entry α β = 0) ∧ (∀ α, ∃ e : A α ≃+o A α, M.entry α α = (e : A α →+ A α)) } := by rfl
end ExplicitLower

section LowerProps
variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, PartialOrder (A γ)]

@[simp, grind =] theorem mem_lowerTriangularOrderSubmonoid_iff {M : ColFiniteMatrix Γ A} :
    M ∈ lowerTriangularOrderSubmonoid Γ A ↔ (∀ {α β}, α < β → M.entry α β = 0) ∧
      (∀ α, ∃ e : A α ≃+o A α, M.entry α α = (e : A α →+ A α)) := by rfl

omit [∀ γ, PartialOrder (A γ)] in
private lemma apply_of_lower_at_valUntop {M : ColFiniteMatrix Γ A}
    (hM : ∀ {α β}, α < β → M.entry α β = 0) {x : hahnSumSubgroup Γ A}
    (hx : (x : HahnProduct Γ A) ≠ 0) : ((colFiniteMatrixRingEquivEnd M x : hahnSumSubgroup Γ A) :
      HahnProduct Γ A) ((x : HahnProduct Γ A).valUntop hx) = M.entry
      ((x : HahnProduct Γ A).valUntop hx) ((x : HahnProduct Γ A).valUntop hx)
      ((x : HahnProduct Γ A) ((x : HahnProduct Γ A).valUntop hx)) :=
  (colFiniteMatrixRingEquivEnd_apply_apply M x _).trans <| Finset.sum_eq_single _
    (fun _ hβ hne ↦ by rw [hM (lt_of_le_of_ne (valUntop_le_of_apply_ne_zero hx
      ((mem_hahnSumSubgroup_iff.mp x.2).mem_toFinset.mp hβ)) hne.symm), AddMonoidHom.zero_apply])
    fun h ↦ absurd ((mem_hahnSumSubgroup_iff.mp x.2).mem_toFinset.mpr (apply_valUntop_ne_zero hx)) h

/-- Every matrix in `lowerTriangularOrderSubmonoid Γ A` preserves valuations on `hahnSumSubgroup`.
-/
theorem conrad_lemma0_val {M : ColFiniteMatrix Γ A}
    (hM : M ∈ lowerTriangularOrderSubmonoid Γ A) (x : hahnSumSubgroup Γ A) :
    ((colFiniteMatrixRingEquivEnd M x : hahnSumSubgroup Γ A) : HahnProduct Γ A).val =
      (x : HahnProduct Γ A).val := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  have hx' : (x : HahnProduct Γ A) ≠ 0 := mt ZeroMemClass.coe_eq_zero.mp hx
  obtain ⟨e, he⟩ := hM.2 ((x : HahnProduct Γ A).valUntop hx')
  refine (val_eq_of_le ?_ ?_).trans (coe_valUntop hx')
  · rw [mem_support, apply_of_lower_at_valUntop hM.1 hx', he]
    exact fun h0 ↦ apply_valUntop_ne_zero hx' (e.injective (h0.trans (map_zero e).symm))
  · intro δ hδ; by_contra hlt
    refine (mem_support _ _).mp hδ <| (colFiniteMatrixRingEquivEnd_apply_apply M x δ).trans <|
      Finset.sum_eq_zero fun β hβ ↦ by rw [hM.1 (lt_of_lt_of_le (not_le.mp hlt)
        (WithTop.coe_le_coe.mp ((coe_valUntop hx') ▸ val_le_of_apply_ne_zero
          ((mem_hahnSumSubgroup_iff.mp x.2).mem_toFinset.mp hβ)))), AddMonoidHom.zero_apply]

omit [∀ γ, PartialOrder (A γ)] in
private lemma unit_entry_eq_zero_of_val {σ : Multiplicative (AddAut (hahnSumSubgroup Γ A))}
    (hval : ∀ g : hahnSumSubgroup Γ A,
      ((σ.toAdd g : hahnSumSubgroup Γ A) : HahnProduct Γ A).val = (g : HahnProduct Γ A).val)
    {α β : Γ} (hαβ : α < β) : ((colFiniteUnitsMulEquivAddAut.symm σ :
      (ColFiniteMatrix Γ A)ˣ) : ColFiniteMatrix Γ A).entry α β = 0 := by
  ext b; rw [colFiniteUnitsMulEquivAddAut_symm_apply_val, colFiniteMatrixRingEquivEnd_symm_entry]
  refine apply_eq_zero_of_lt_val (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hαβ) ?_)
  simpa [singleHom] using (val_single_le β b).trans_eq (hval (singleHom β b)).symm

/-- The inverse of an invertible matrix in `lowerTriangularOrderSubmonoid Γ A` also lies in
`lowerTriangularOrderSubmonoid Γ A`. -/
theorem inv_mem_lowerTriangular_of_unit (u : (ColFiniteMatrix Γ A)ˣ)
    (hu : (u : ColFiniteMatrix Γ A) ∈ lowerTriangularOrderSubmonoid Γ A) :
    ((u⁻¹ : (ColFiniteMatrix Γ A)ˣ) : ColFiniteMatrix Γ A) ∈
      lowerTriangularOrderSubmonoid Γ A := by
  let σ := colFiniteUnitsMulEquivAddAut u
  have hlow : ∀ {α β}, α < β → ((u⁻¹ : (ColFiniteMatrix Γ A)ˣ) :
      ColFiniteMatrix Γ A).entry α β = 0 := fun hαβ ↦ by
    rw [show (u⁻¹ : (ColFiniteMatrix Γ A)ˣ) = colFiniteUnitsMulEquivAddAut.symm σ⁻¹ by simp [σ]]
    exact unit_entry_eq_zero_of_val (fun y ↦ by
      have hs := conrad_lemma0_val hu (σ⁻¹.toAdd y)
      rwa [← colFiniteUnitsMulEquivAddAut_apply_coe u, show σ.toAdd (σ⁻¹.toAdd y) = y from by
        change (σ * σ⁻¹).toAdd y = y; simp, Eq.comm] at hs) hαβ
  refine ⟨hlow, fun α ↦ ?_⟩; obtain ⟨e, he⟩ := hu.2 α; refine ⟨e.symm, AddMonoidHom.ext fun a ↦ ?_⟩
  have hmul : ((u : ColFiniteMatrix Γ A) * u⁻¹.1).entry α α a = a := by rw [Units.mul_inv]; simp
  rw [mul_entry_diag_of_lower hu.1 hlow, he] at hmul
  exact (OrderAddMonoidIso.symm_apply_apply e _).symm.trans (congrArg e.symm hmul)
end LowerProps

section OrderedLower
variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)]

omit [∀ γ, IsOrderedAddMonoid (A γ)] in
private lemma lex_pos_iff_val_apply_pos {y : HahnProduct Γ A} {γ : Γ} (hy : y.val = γ) :
    (0 : Lex (HahnProduct Γ A)) < toLex y ↔ 0 < y γ := by
  have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, val_zero] at hy; exact WithTop.top_ne_coe hy
  cases WithTop.coe_inj.mp ((coe_valUntop hy0).trans hy)
  exact pos_iff_apply_valUntop_pos (x := toLex y) hy0

omit [∀ γ, IsOrderedAddMonoid (A γ)] in
/-- Conrad's Lemma (`lemma:conrad-lemma0`): `M ∈ lowerTriangularOrderSubmonoid Γ A` induces an
order-preserving endomorphism on `hahnSumSubgroup Γ A`. -/
theorem conrad_lemma0 {M : ColFiniteMatrix Γ A}
    (hM : M ∈ lowerTriangularOrderSubmonoid Γ A) {x : hahnSumSubgroup Γ A}
    (hx : (0 : Lex (HahnProduct Γ A)) < toLex (x : HahnProduct Γ A)) :
    (0 : Lex (HahnProduct Γ A)) < toLex ((colFiniteMatrixRingEquivEnd M x :
      hahnSumSubgroup Γ A) : HahnProduct Γ A) := by
  obtain ⟨hx0, hpos⟩ := (pos_iff_exists_valUntop_pos (toLex (x : HahnProduct Γ A))).mp hx
  have hx' : (x : HahnProduct Γ A) ≠ 0 := hx0
  change 0 < (x : HahnProduct Γ A) ((x : HahnProduct Γ A).valUntop hx') at hpos
  rw [lex_pos_iff_val_apply_pos ((conrad_lemma0_val hM x).trans (coe_valUntop hx').symm),
    apply_of_lower_at_valUntop hM.1 hx']
  obtain ⟨e, he⟩ := hM.2 _; rw [he]; simpa using (map_lt_map_iff e).mpr hpos

/-- Group homomorphism `U →* oAutSubgroup (hahnSumSubgroup Γ A)` (`cor:conrad-lemma0`). -/
noncomputable def uToOAut :
    (lowerTriangularOrderSubmonoid Γ A)ˣ →* oAutSubgroup (hahnSumSubgroup Γ A) where
  toFun u := ⟨colFiniteUnitsMulEquivAddAut
    (Units.map (lowerTriangularOrderSubmonoid Γ A).subtype u),
    mem_oAutSubgroup_iff_pos.mpr fun _ hg ↦ conrad_lemma0 u.val.2 hg⟩
  map_one' := Subtype.ext (by simp); map_mul' _ _ := Subtype.ext (by simp)
@[simp] theorem uToOAut_apply_coe (u : (lowerTriangularOrderSubmonoid Γ A)ˣ)
    (g : hahnSumSubgroup Γ A) : ((uToOAut u).1.toAdd g : hahnSumSubgroup Γ A) =
      colFiniteMatrixRingEquivEnd (u : ColFiniteMatrix Γ A) g := by rfl
/-- `uToOAut` is injective (`cor:conrad-lemma0`). -/
theorem uToOAut_injective : Function.Injective (uToOAut (Γ := Γ) (A := A)) := fun _ _ h ↦
  Units.map_injective (Submonoid.subtype_injective _)
    (colFiniteUnitsMulEquivAddAut.injective (congrArg Subtype.val h))

/-- Subgroup `oAut_Γ G ≤ oAutSubgroup G` of valuation-preserving order automorphisms. -/
def oAutRankIdSubgroup (G : AddSubgroup (HahnProduct Γ A)) : Subgroup (oAutSubgroup G) where
  carrier := { σ | ∀ g : G, ((σ.1.toAdd g : G) : HahnProduct Γ A).val = (g : HahnProduct Γ A).val }
  one_mem' _ := rfl; mul_mem' h₁ h₂ g := (h₁ _).trans (h₂ g)
  inv_mem' {σ} hσ g := (hσ (σ⁻¹.1.toAdd g)).symm.trans <| congrArg
    (fun y : G ↦ (y : HahnProduct Γ A).val) (by change (σ * σ⁻¹).1.toAdd g = g; simp)
/-- Definitional characterization of `oAutRankIdSubgroup`. -/
theorem oAutRankIdSubgroup_def (G : AddSubgroup (HahnProduct Γ A)) :
    (oAutRankIdSubgroup G : Set (oAutSubgroup G)) = { σ | ∀ g : G,
      ((σ.1.toAdd g : G) : HahnProduct Γ A).val = (g : HahnProduct Γ A).val } := by rfl
@[simp, grind =] theorem mem_oAutRankIdSubgroup_iff {G : AddSubgroup (HahnProduct Γ A)}
    {σ : oAutSubgroup G} : σ ∈ oAutRankIdSubgroup G ↔ ∀ g : G,
      ((σ.1.toAdd g : G) : HahnProduct Γ A).val = (g : HahnProduct Γ A).val := by rfl

private def orderIsoOfInvHom {B : Type*} [AddCommGroup B] [LinearOrder B] [IsOrderedAddMonoid B]
    (f g : B →+ B) (hRL : ∀ a, g (f a) = a) (hLR : ∀ a, f (g a) = a)
    (hpos : ∀ a, 0 < a → 0 < f a) : B ≃+o B where
  toFun := f; invFun := g; left_inv := hRL; right_inv := hLR; map_add' := f.map_add
  map_le_map_iff' {a b} := by
    have hlt : ∀ {x y}, x < y → f x < f y := fun h ↦ by
      rw [← sub_pos, ← map_sub]
      exact hpos _ (sub_pos.mpr h)
    exact ⟨fun h ↦ not_lt.mp fun h' ↦ h.not_gt (hlt h'), fun h ↦
      h.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun h' ↦ (hlt h').le⟩

private noncomputable def oAutRankIdToU (σ : oAutRankIdSubgroup (hahnSumSubgroup Γ A)) :
    (lowerTriangularOrderSubmonoid Γ A)ˣ :=
  let v := colFiniteUnitsMulEquivAddAut.symm σ.1.1
  have hv : (v : ColFiniteMatrix Γ A) ∈ lowerTriangularOrderSubmonoid Γ A := by
    have hlow : ∀ {α β}, α < β → (v : ColFiniteMatrix Γ A).entry α β = 0 :=
      unit_entry_eq_zero_of_val σ.2
    have hlow_inv : ∀ {α β}, α < β → (v⁻¹.1 : ColFiniteMatrix Γ A).entry α β = 0 := fun hαβ ↦ by
      rw [show v⁻¹ = colFiniteUnitsMulEquivAddAut.symm (σ⁻¹).1.1 by simp [v]]
      exact unit_entry_eq_zero_of_val (σ⁻¹).2 hαβ
    refine ⟨hlow, fun α ↦ ⟨orderIsoOfInvHom (v.val.entry α α) ((v⁻¹).val.entry α α)
      (fun _ ↦ by rw [← mul_entry_diag_of_lower hlow_inv hlow, Units.inv_mul]; simp)
      (fun _ ↦ by rw [← mul_entry_diag_of_lower hlow hlow_inv, Units.mul_inv]; simp)
      fun a ha ↦ by
        have hg : (0 : Lex (HahnProduct Γ A)) < toLex (single α a) := by
          rw [lex_pos_iff_val_apply_pos (val_single ha.ne')]; simp [ha]
        simpa [v, colFiniteUnitsMulEquivAddAut_symm_apply_val,
          colFiniteMatrixRingEquivEnd_symm_entry] using (lex_pos_iff_val_apply_pos
          ((σ.2 ⟨single α a, single_mem_hahnSumSubgroup α a⟩).trans (val_single ha.ne'))).mp
          (mem_oAutSubgroup_iff_pos.mp σ.1.2 _ hg), AddMonoidHom.ext fun _ ↦ rfl⟩⟩
  { val := ⟨v.val, hv⟩, inv := ⟨(v⁻¹).val, inv_mem_lowerTriangular_of_unit v hv⟩
    val_inv := Subtype.ext v.val_inv, inv_val := Subtype.ext v.inv_val }

/-- Group isomorphism `(lowerTriangularOrderSubmonoid Γ A)ˣ ≃*
oAutRankIdSubgroup (hahnSumSubgroup Γ A)`. -/
noncomputable def uMulEquivOAutRankId :
    (lowerTriangularOrderSubmonoid Γ A)ˣ ≃* oAutRankIdSubgroup (hahnSumSubgroup Γ A) where
  toFun u := ⟨uToOAut u, fun g ↦ conrad_lemma0_val u.val.2 g⟩; invFun σ := oAutRankIdToU σ
  left_inv u := Units.ext <| Subtype.ext <| congrArg Units.val <|
    colFiniteUnitsMulEquivAddAut.symm_apply_apply
      (Units.map (lowerTriangularOrderSubmonoid Γ A).subtype u)
  right_inv σ := Subtype.ext <| Subtype.ext <| (congrArg colFiniteUnitsMulEquivAddAut
    (Units.ext rfl : Units.map (lowerTriangularOrderSubmonoid Γ A).subtype (oAutRankIdToU σ) =
      colFiniteUnitsMulEquivAddAut.symm σ.1.1)).trans
    (colFiniteUnitsMulEquivAddAut.apply_symm_apply _)
  map_mul' u₁ u₂ := Subtype.ext (uToOAut.map_mul u₁ u₂)
@[simp] theorem uMulEquivOAutRankId_apply (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) :
    ((uMulEquivOAutRankId u : oAutRankIdSubgroup (hahnSumSubgroup Γ A)) :
      oAutSubgroup (hahnSumSubgroup Γ A)) = uToOAut u := by rfl
@[simp] theorem uMulEquivOAutRankId_symm_apply_coe
    (σ : oAutRankIdSubgroup (hahnSumSubgroup Γ A)) :
    ((uMulEquivOAutRankId.symm σ : (lowerTriangularOrderSubmonoid Γ A)ˣ) : ColFiniteMatrix Γ A) =
      colFiniteMatrixRingEquivEnd.symm (AddAut.unitsEndMulEquiv.symm σ.1.1).val := by rfl

/-- Under Archimedean nontrivial components, `oAutRankIdSubgroup G` coincides with
`(OrderSkeletonAut.rankHom.comp (oAutOrderSkeletonAutHom hG)).ker`. -/
theorem oAutRankIdSubgroup_eq_ker [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) :
    oAutRankIdSubgroup G = (OrderSkeletonAut.rankHom.comp (oAutOrderSkeletonAutHom hG)).ker := by
  ext σ; rw [mem_oAutRankIdSubgroup_iff, MonoidHom.mem_ker, MonoidHom.comp_apply,
    OrderSkeletonAut.rankHom_apply, oAutOrderSkeletonAutHom_rank]
  exact ⟨fun h ↦ valAutRankHom_eq hG ⟨σ.1, oAutSubgroup_le_valAutSubgroup hG σ.2⟩ fun g ↦ by
    simpa using (h g).symm, fun h g ↦ by
      simpa [h] using (valAutRankHom_spec hG ⟨σ.1, oAutSubgroup_le_valAutSubgroup hG σ.2⟩ g).symm⟩
end OrderedLower
end LowerTriangularAndConrad

section SemidirectDecomposition
section ExplicitSemidirect
variable (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, PartialOrder (A γ)]
/-- The subgroup `U¹` of unitriangular matrices in `U = (lowerTriangularOrderSubmonoid Γ A)ˣ`. -/
def unitriangularSubgroup : Subgroup (lowerTriangularOrderSubmonoid Γ A)ˣ where
  carrier := { u | ∀ α, (u : ColFiniteMatrix Γ A).entry α α = AddMonoidHom.id (A α) }
  one_mem' α := one_entry_self α
  mul_mem' {u₁ u₂} h₁ h₂ α := AddMonoidHom.ext fun a ↦ by
    simpa [h₁ α, h₂ α] using mul_entry_diag_of_lower u₁.val.2.1 u₂.val.2.1 α a
  inv_mem' {u} hu α := AddMonoidHom.ext fun a ↦ by
    have hmul := mul_entry_diag_of_lower u⁻¹.val.2.1 u.val.2.1 α a
    rw [← Submonoid.coe_mul, Units.inv_mul, Submonoid.coe_one, one_entry_self,
      AddMonoidHom.id_apply, hu α, AddMonoidHom.id_apply] at hmul
    exact hmul.symm
/-- Definitional characterization of `unitriangularSubgroup`. -/
theorem unitriangularSubgroup_def :
    (unitriangularSubgroup Γ A : Set (lowerTriangularOrderSubmonoid Γ A)ˣ) =
      { u : (lowerTriangularOrderSubmonoid Γ A)ˣ |
        ∀ α, (u : ColFiniteMatrix Γ A).entry α α = AddMonoidHom.id (A α) } := by rfl
/-- The subgroup `Uᵈ` of diagonal matrices in `U = (lowerTriangularOrderSubmonoid Γ A)ˣ`. -/
def diagonalOrderSubgroup : Subgroup (lowerTriangularOrderSubmonoid Γ A)ˣ where
  carrier := { u | ∀ {α β}, α ≠ β → (u : ColFiniteMatrix Γ A).entry α β = 0 }
  one_mem' h := one_entry_of_ne h
  mul_mem' {u₁ u₂} h₁ h₂ α γ hαγ := AddMonoidHom.ext fun c ↦ (mul_entry_apply _ _ α γ c).trans <|
    Finset.sum_eq_zero fun β _ ↦ by rcases eq_or_ne β γ with rfl | h <;>
      [simp [h₁ hαγ]; simp [h₂ h]]
  inv_mem' {u} hu α γ hαγ := AddMonoidHom.ext fun c ↦ by
    have hmul : ((u : ColFiniteMatrix Γ A) * u⁻¹.1).entry α γ c = 0 := by
      rw [← Submonoid.coe_mul, Units.mul_inv]; simp [hαγ]
    rw [mul_entry_apply_of_subset (S := insert α (u⁻¹.1.1.col_finite γ c).toFinset) (fun _ h ↦
      Finset.mem_insert_of_mem ((u⁻¹.1.1.col_finite γ c).mem_toFinset.mpr h)), Finset.sum_eq_single
      α (fun _ _ hne ↦ by rw [hu hne.symm, AddMonoidHom.zero_apply]) fun h ↦ absurd
      (Finset.mem_insert_self α _) h] at hmul
    obtain ⟨e, he⟩ := u.val.2.2 α; rw [he] at hmul; exact e.injective (hmul.trans (map_zero e).symm)
/-- Definitional characterization of `diagonalOrderSubgroup`. -/
theorem diagonalOrderSubgroup_def :
    (diagonalOrderSubgroup Γ A : Set (lowerTriangularOrderSubmonoid Γ A)ˣ) =
      { u : (lowerTriangularOrderSubmonoid Γ A)ˣ |
        ∀ {α β}, α ≠ β → (u : ColFiniteMatrix Γ A).entry α β = 0 } := by rfl
/-- Subgroup `Aut_Γ S(G)` of ordered skeleton automorphisms whose rank component is `1`. -/
def orderSkeletonAutRankId : Subgroup (OrderSkeletonAut Γ A) := OrderSkeletonAut.rankHom.ker
/-- Definitional characterization of `orderSkeletonAutRankId`. -/
theorem orderSkeletonAutRankId_def :
    orderSkeletonAutRankId Γ A = OrderSkeletonAut.rankHom.ker := by rfl
end ExplicitSemidirect

section SemidirectProps
variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, PartialOrder (A γ)]
@[simp, grind =] theorem mem_unitriangularSubgroup_iff {u : (lowerTriangularOrderSubmonoid Γ A)ˣ} :
    u ∈ unitriangularSubgroup Γ A ↔
      ∀ α, (u : ColFiniteMatrix Γ A).entry α α = AddMonoidHom.id (A α) := by rfl
@[simp, grind =] theorem mem_diagonalOrderSubgroup_iff {u : (lowerTriangularOrderSubmonoid Γ A)ˣ} :
    u ∈ diagonalOrderSubgroup Γ A ↔
      ∀ {α β}, α ≠ β → (u : ColFiniteMatrix Γ A).entry α β = 0 := by rfl
@[simp, grind =] theorem mem_orderSkeletonAutRankId_iff {τ : OrderSkeletonAut Γ A} :
    τ ∈ orderSkeletonAutRankId Γ A ↔ τ.rank = OrderIso.refl Γ := by rfl
private lemma diagMatrixOf_mem_lower {M : ColFiniteMatrix Γ A}
    (hM : M ∈ lowerTriangularOrderSubmonoid Γ A) : diagMatrixOf (fun α ↦ M.entry α α) ∈
      lowerTriangularOrderSubmonoid Γ A :=
  ⟨fun h ↦ diagMatrixOf_entry_of_ne _ h.ne, fun α ↦ by rw [diagMatrixOf_entry_self]; exact hM.2 α⟩
omit [LinearOrder Γ] [∀ γ, PartialOrder (A γ)] in
private lemma diagMatrixOf_id_eq_one : diagMatrixOf (fun α ↦ (1 : ColFiniteMatrix Γ A).entry α α)
    = 1 := ColFiniteMatrix.ext fun α β ↦ by rcases eq_or_ne α β with rfl | h <;>
  [simp [diagMatrixOf_entry_self]; simp [diagMatrixOf_entry_of_ne _ h, h]]
private lemma diagMatrixOf_mul_lower {M N : ColFiniteMatrix Γ A}
    (hM : M ∈ lowerTriangularOrderSubmonoid Γ A) (hN : N ∈ lowerTriangularOrderSubmonoid Γ A) :
    diagMatrixOf (fun α ↦ (M * N).entry α α) = diagMatrixOf (fun α ↦ M.entry α α) *
      diagMatrixOf (fun α ↦ N.entry α α) := by
  rw [diagMatrixOf_mul]; exact congrArg diagMatrixOf <| funext fun α ↦ AddMonoidHom.ext fun c ↦
    mul_entry_diag_of_lower hM.1 hN.1 α c
/-- The diagonal part `uᵈ` of a unit `u ∈ U = (lowerTriangularOrderSubmonoid Γ A)ˣ`. -/
noncomputable def diagPart (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) :
    (lowerTriangularOrderSubmonoid Γ A)ˣ where
  val := ⟨diagMatrixOf fun α ↦ (u : ColFiniteMatrix Γ A).entry α α, diagMatrixOf_mem_lower u.val.2⟩
  inv := ⟨diagMatrixOf fun α ↦ (u⁻¹.1 : ColFiniteMatrix Γ A).entry α α,
    diagMatrixOf_mem_lower u⁻¹.val.2⟩
  val_inv := Subtype.ext <| (diagMatrixOf_mul_lower u.val.2 u⁻¹.val.2).symm.trans (by
    rw [← Submonoid.coe_mul, Units.mul_inv]; exact diagMatrixOf_id_eq_one)
  inv_val := Subtype.ext <| (diagMatrixOf_mul_lower u⁻¹.val.2 u.val.2).symm.trans (by
    rw [← Submonoid.coe_mul, Units.inv_mul]; exact diagMatrixOf_id_eq_one)
@[simp] theorem diagPart_entry_self (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) (α : Γ) :
    ((diagPart u : (lowerTriangularOrderSubmonoid Γ A)ˣ) : ColFiniteMatrix Γ A).entry α α =
      (u : ColFiniteMatrix Γ A).entry α α := diagMatrixOf_entry_self _ α
@[simp] theorem diagPart_entry_of_ne (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) {α β : Γ}
    (h : α ≠ β) : ((diagPart u : (lowerTriangularOrderSubmonoid Γ A)ˣ) :
      ColFiniteMatrix Γ A).entry α β = 0 := diagMatrixOf_entry_of_ne _ h
/-- `diagPart u` belongs to `diagonalOrderSubgroup Γ A`. -/
theorem diagPart_mem_diagonal (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) :
    diagPart u ∈ diagonalOrderSubgroup Γ A := fun h ↦ diagPart_entry_of_ne u h
/-- `diagPart` fixes elements of `diagonalOrderSubgroup Γ A`. -/
theorem diagPart_eq_self {u : (lowerTriangularOrderSubmonoid Γ A)ˣ}
    (hu : u ∈ diagonalOrderSubgroup Γ A) : diagPart u = u :=
  Units.ext <| Subtype.ext <| ColFiniteMatrix.ext fun α β ↦ by
    rcases eq_or_ne α β with rfl | h <;>
      [exact diagPart_entry_self u α; exact (diagPart_entry_of_ne u h).trans (hu h).symm]
end SemidirectProps

/-- Canonical projection homomorphism `U →* Uᵈ` sending a triangular matrix to its diagonal. -/
noncomputable def diagPartHom (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] :
    (lowerTriangularOrderSubmonoid Γ A)ˣ →* diagonalOrderSubgroup Γ A where
  toFun u := ⟨diagPart u, diagPart_mem_diagonal u⟩
  map_one' := Subtype.ext <| Units.ext <| Subtype.ext diagMatrixOf_id_eq_one
  map_mul' u₁ u₂ := Subtype.ext <| Units.ext <| Subtype.ext <|
    diagMatrixOf_mul_lower u₁.val.2 u₂.val.2

section SemidirectTheorems
variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, PartialOrder (A γ)]
@[simp] theorem diagPartHom_apply_coe (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) :
    (diagPartHom Γ A u : (lowerTriangularOrderSubmonoid Γ A)ˣ) = diagPart u := by rfl
/-- The kernel of `diagPartHom` is `unitriangularSubgroup`. -/
theorem ker_diagPartHom_eq_unitriangularSubgroup :
    (diagPartHom Γ A).ker = unitriangularSubgroup Γ A := by
  ext u; rw [MonoidHom.mem_ker, mem_unitriangularSubgroup_iff, Subtype.ext_iff,
    diagPartHom_apply_coe, Subgroup.coe_one, Units.ext_iff, Subtype.ext_iff,
    ColFiniteMatrix.ext_iff]
  exact ⟨fun h α ↦ by simpa [diagPart_entry_self] using h α α, fun h α β ↦ by
    rcases eq_or_ne α β with rfl | hne <;> [simp [h]; simp [hne]]⟩
/-- The unitriangular subgroup `U¹` is normal in `U`. -/
instance unitriangularSubgroup_normal : (unitriangularSubgroup Γ A).Normal := by
  rw [← ker_diagPartHom_eq_unitriangularSubgroup]; exact (diagPartHom Γ A).normal_ker
/-- `U¹` and `Uᵈ` are complementary in `U` via `u = (u * (diagPart u)⁻¹) * diagPart u`. -/
theorem unitriangular_isComplement'_diag :
    (unitriangularSubgroup Γ A).IsComplement' (diagonalOrderSubgroup Γ A) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique]; intro u
  refine ⟨(⟨u * (diagPart u)⁻¹, ?_⟩, ⟨diagPart u, diagPart_mem_diagonal u⟩), by simp, ?_⟩
  · rw [SetLike.mem_coe, ← ker_diagPartHom_eq_unitriangularSubgroup, MonoidHom.mem_ker, map_mul,
      map_inv]
    exact Subtype.ext (by simp [diagPart_eq_self (diagPart_mem_diagonal u)])
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy
    have hxker : x ∈ (diagPartHom Γ A).ker := by rwa [ker_diagPartHom_eq_unitriangularSubgroup]
    have hdiag : diagPartHom Γ A u = ⟨y, hy⟩ := by
      simpa [MonoidHom.mem_ker.mp hxker, show diagPartHom Γ A y = ⟨y, hy⟩ from
        Subtype.ext (diagPart_eq_self hy)] using (congrArg (diagPartHom Γ A) hxy).symm
    obtain rfl : y = diagPart u := by
      simpa [diagPartHom_apply_coe] using (congrArg Subtype.val hdiag).symm
    exact Prod.ext (Subtype.ext (eq_mul_inv_of_mul_eq hxy)) rfl
/-- Semidirect product decomposition `U ≃* U¹ ⋊ Uᵈ` of the lower-triangular unit group. -/
noncomputable def uMulEquivUnitriangularSemidirectDiag :
    (lowerTriangularOrderSubmonoid Γ A)ˣ ≃*
      ((unitriangularSubgroup Γ A) ⋊[(unitriangularSubgroup Γ A).normalizerMonoidHom.comp
        (Subgroup.inclusion ((unitriangularSubgroup Γ A).normalizer_eq_top ▸ le_top))]
        (diagonalOrderSubgroup Γ A)) :=
  (SemidirectProduct.mulEquivSubgroup unitriangular_isComplement'_diag).symm
@[simp] theorem uMulEquivUnitriangularSemidirectDiag_symm_apply
    (x : (unitriangularSubgroup Γ A) ⋊[(unitriangularSubgroup Γ A).normalizerMonoidHom.comp
      (Subgroup.inclusion ((unitriangularSubgroup Γ A).normalizer_eq_top ▸ le_top))]
      (diagonalOrderSubgroup Γ A)) :
    uMulEquivUnitriangularSemidirectDiag.symm x = x.left.1 * x.right.1 := by rfl

private noncomputable def diagToSkelComp (d : diagonalOrderSubgroup Γ A) (α : Γ) :
    A α ≃+o A α where
  toFun := (d.1 : ColFiniteMatrix Γ A).entry α α
  invFun := (d.1⁻¹.1 : ColFiniteMatrix Γ A).entry α α
  left_inv _ := by rw [← mul_entry_diag_of_lower d.1⁻¹.val.2.1 d.1.val.2.1, ← Submonoid.coe_mul,
    Units.inv_mul]; simp
  right_inv _ := by rw [← mul_entry_diag_of_lower d.1.val.2.1 d.1⁻¹.val.2.1, ← Submonoid.coe_mul,
    Units.mul_inv]; simp
  map_add' := map_add _
  map_le_map_iff' := by obtain ⟨e, he⟩ := d.1.val.2.2 α; intro _ _; rw [he]; exact map_le_map_iff e
private noncomputable def skelToDiag (τ : orderSkeletonAutRankId Γ A) : diagonalOrderSubgroup Γ A :=
  let sc (α : Γ) : A α ≃+o A α := (τ.1.comp α).trans
    (orderFiberCast A (DFunLike.congr_fun (mem_orderSkeletonAutRankId_iff.mp τ.2) α))
  let mkT (e : ∀ α, A α ≃+o A α) : lowerTriangularOrderSubmonoid Γ A :=
    ⟨diagMatrixOf fun α ↦ (e α).toAddMonoidHom, fun h ↦ diagMatrixOf_entry_of_ne _ h.ne,
      fun α ↦ ⟨e α, diagMatrixOf_entry_self _ α⟩⟩
  ⟨{ val := mkT sc, inv := mkT fun α ↦ (sc α)⁻¹
     val_inv := Subtype.ext <| diagMatrixOf_mul_eq_one fun α a ↦ (sc α).apply_symm_apply a
     inv_val := Subtype.ext <| diagMatrixOf_mul_eq_one fun α a ↦ (sc α).symm_apply_apply a },
    fun h ↦ diagMatrixOf_entry_of_ne _ h⟩
/-- Group isomorphism `Uᵈ ≃* Aut_Γ S(G)`. -/
noncomputable def diagMulEquivOrderSkeletonAutRankId :
    diagonalOrderSubgroup Γ A ≃* orderSkeletonAutRankId Γ A where
  toFun d := ⟨{ rank := OrderIso.refl Γ, comp := diagToSkelComp d }, rfl⟩; invFun := skelToDiag
  left_inv d := Subtype.ext <| Units.ext <| Subtype.ext <| ColFiniteMatrix.ext fun α β ↦ by
    rcases eq_or_ne α β with rfl | h <;>
      [exact diagMatrixOf_entry_self _ α; exact (diagMatrixOf_entry_of_ne _ h).trans (d.2 h).symm]
  right_inv τ := Subtype.ext <| OrderSkeletonIso.ext (mem_orderSkeletonAutRankId_iff.mp τ.2).symm
    fun α a ↦ by change (diagMatrixOf _).entry α α a = _; rw [diagMatrixOf_entry_self]; rfl
  map_mul' d₁ d₂ := Subtype.ext <| OrderSkeletonIso.ext rfl fun α a ↦
    mul_entry_diag_of_lower d₁.1.val.2.1 d₂.1.val.2.1 α a
@[simp] theorem diagMulEquivOrderSkeletonAutRankId_apply_rank (d : diagonalOrderSubgroup Γ A) :
    (diagMulEquivOrderSkeletonAutRankId d).1.rank = OrderIso.refl Γ := by rfl
theorem diagMulEquivOrderSkeletonAutRankId_apply_comp (d : diagonalOrderSubgroup Γ A) (α : Γ)
    (a : A α) : orderFiberCast A (DFunLike.congr_fun
      (diagMulEquivOrderSkeletonAutRankId_apply_rank d) α)
      ((diagMulEquivOrderSkeletonAutRankId d).1.comp α a) =
    ((d : (lowerTriangularOrderSubmonoid Γ A)ˣ) : ColFiniteMatrix Γ A).entry α α a := by rfl
@[simp] theorem diagMulEquivOrderSkeletonAutRankId_symm_entry_self (τ : orderSkeletonAutRankId Γ A)
    (α : Γ) (a : A α) : (((diagMulEquivOrderSkeletonAutRankId.symm τ : diagonalOrderSubgroup Γ A) :
      (lowerTriangularOrderSubmonoid Γ A)ˣ) : ColFiniteMatrix Γ A).entry α α a = orderFiberCast A
      (DFunLike.congr_fun (mem_orderSkeletonAutRankId_iff.mp τ.2) α) (τ.1.comp α a) := by
  change (diagMatrixOf _).entry α α a = _; rw [diagMatrixOf_entry_self]; rfl
end SemidirectTheorems

section ArchimedeanPart
variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)]
  [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]
/-- Internal ordered automorphisms `Int Aut G` as the kernel of `oAutOrderSkeletonAutHom hG`. -/
noncomputable def intSkeletonOAut {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) :
    Subgroup (oAutSubgroup G) := (oAutOrderSkeletonAutHom hG).ker
/-- Definitional characterization of `intSkeletonOAut`. -/
theorem intSkeletonOAut_def {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) :
    intSkeletonOAut hG = (oAutOrderSkeletonAutHom hG).ker := by rfl
@[simp, grind =] theorem mem_intSkeletonOAut_iff {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) {σ : oAutSubgroup G} :
    σ ∈ intSkeletonOAut hG ↔ oAutOrderSkeletonAutHom hG σ = 1 := by rfl
/-- `intSkeletonOAut hG` is normal in `oAutSubgroup G`. -/
instance intSkeletonOAut_normal {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) :
    (intSkeletonOAut hG).Normal := (oAutOrderSkeletonAutHom hG).normal_ker
private lemma cast_apply_eq {Γ' : Type*} (A' : Γ' → Type*) [∀ γ, AddCommGroup (A' γ)]
    [∀ γ, PartialOrder (A' γ)] (f : ∀ γ, A' γ) {δ α : Γ'} (h : δ = α) (a : A' α) :
    f δ = orderFiberCast A' h.symm a ↔ f α = a := by subst h; rfl
private lemma oAutOrderSkeletonAutHom_uToOAut_eq_one_iff
    (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) : oAutOrderSkeletonAutHom
      isHahnGroup_hahnSumSubgroup (uToOAut u) = 1 ↔ u ∈ unitriangularSubgroup Γ A := by
  have hr : (oAutOrderSkeletonAutHom isHahnGroup_hahnSumSubgroup (uToOAut u)).rank =
      OrderIso.refl Γ := (oAutOrderSkeletonAutHom_rank _ _).trans <|
    valAutRankHom_eq _ _ fun g ↦ by simpa using (conrad_lemma0_val u.val.2 g).symm
  rw [mem_unitriangularSubgroup_iff]
  refine ⟨fun h α ↦ AddMonoidHom.ext fun a ↦ ?_, fun hu ↦ OrderSkeletonIso.ext hr fun α a ↦ ?_⟩
  · have hcoe := (by rintro _ _ rfl; rfl : ∀ (τ₁ τ₂ : OrderSkeletonAut Γ A) (hτ : τ₁ = τ₂),
      τ₁.comp α a = orderFiberCast A (DFunLike.congr_fun (congrArg OrderSkeletonIso.rank hτ)
        α).symm (τ₂.comp α a)) _ 1 h
    rw [oAutOrderSkeletonAutHom_comp] at hcoe
    simpa [colFiniteMatrixRingEquivEnd_single] using
      (cast_apply_eq A _ (DFunLike.congr_fun hr α) a).mp hcoe
  · rw [oAutOrderSkeletonAutHom_comp, OrderSkeletonAut.one_comp]
    exact (cast_apply_eq A _ (DFunLike.congr_fun hr α) a).mpr (by simp [hu α])
private lemma intSkeletonOAut_mem_oAutRankId
    (σ : intSkeletonOAut (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A))) :
    σ.1 ∈ oAutRankIdSubgroup (hahnSumSubgroup Γ A) := by
  rw [oAutRankIdSubgroup_eq_ker isHahnGroup_hahnSumSubgroup, MonoidHom.mem_ker,
    MonoidHom.comp_apply, (mem_intSkeletonOAut_iff _).mp σ.2, map_one]
/-- Group isomorphism `U¹ ≃* Int Aut (∐ A_γ)`. -/
noncomputable def u1MulEquivIntSkeletonOAut : unitriangularSubgroup Γ A ≃*
    intSkeletonOAut (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A)) where
  toFun u := ⟨uToOAut u.1, (oAutOrderSkeletonAutHom_uToOAut_eq_one_iff u.1).mpr u.2⟩
  invFun σ := ⟨uMulEquivOAutRankId.symm ⟨σ.1, intSkeletonOAut_mem_oAutRankId σ⟩, by
    rw [← oAutOrderSkeletonAutHom_uToOAut_eq_one_iff, ← uMulEquivOAutRankId_apply,
      uMulEquivOAutRankId.apply_symm_apply]; exact (mem_intSkeletonOAut_iff _).mp σ.2⟩
  left_inv u := Subtype.ext (uMulEquivOAutRankId.symm_apply_apply u.1)
  right_inv σ := Subtype.ext <| (uMulEquivOAutRankId_apply _).symm.trans (congrArg Subtype.val
    (uMulEquivOAutRankId.apply_symm_apply ⟨σ.1, intSkeletonOAut_mem_oAutRankId σ⟩))
  map_mul' u₁ u₂ := Subtype.ext (uToOAut.map_mul u₁.1 u₂.1)
@[simp] theorem u1MulEquivIntSkeletonOAut_apply (u : unitriangularSubgroup Γ A) :
    ((u1MulEquivIntSkeletonOAut u : intSkeletonOAut (isHahnGroup_hahnSumSubgroup (Γ := Γ)
      (A := A))) : oAutSubgroup (hahnSumSubgroup Γ A)) = uToOAut u.1 := by rfl
/-- Conjugation action of `orderSkeletonAutRankId Γ A` on `intSkeletonOAut`. -/
noncomputable def rankIdConjAction : orderSkeletonAutRankId Γ A →*
    MulAut (intSkeletonOAut (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A))) where
  toFun τ := let g := uToOAut (diagMulEquivOrderSkeletonAutRankId.symm τ).1; {
    toFun := fun σ ↦ ⟨g * σ.1 * g⁻¹, (intSkeletonOAut_normal _).conj_mem _ σ.2 _⟩
    invFun := fun σ ↦ ⟨g⁻¹ * σ.1 * g, (intSkeletonOAut_normal _).conj_mem' _ σ.2 _⟩
    left_inv _ := Subtype.ext (by simp [mul_assoc])
    right_inv _ := Subtype.ext (by simp [mul_assoc])
    map_mul' _ _ := Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Subtype.ext (by simp [mul_assoc])
@[simp] theorem rankIdConjAction_apply_coe (τ : orderSkeletonAutRankId Γ A)
    (σ : intSkeletonOAut (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A))) :
    ((rankIdConjAction τ σ : intSkeletonOAut (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A))) :
      oAutSubgroup (hahnSumSubgroup Γ A)) = uToOAut (diagMulEquivOrderSkeletonAutRankId.symm τ).1 *
        σ.1 * (uToOAut (diagMulEquivOrderSkeletonAutRankId.symm τ).1)⁻¹ := by rfl
/-- Semidirect product decomposition `oAut_Γ (∐ A_γ) ≃* Int Aut (∐ A_γ) ⋊ Aut_Γ S(∐ A_γ)`
(`prop:oAutGamma-G-direct product`). -/
noncomputable def prop_oAutGamma_direct_product_rankId :
    oAutRankIdSubgroup (hahnSumSubgroup Γ A) ≃*
      ((intSkeletonOAut (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A)))
        ⋊[rankIdConjAction] (orderSkeletonAutRankId Γ A)) :=
  uMulEquivOAutRankId.symm.trans <| uMulEquivUnitriangularSemidirectDiag.trans <|
    SemidirectProduct.congr u1MulEquivIntSkeletonOAut diagMulEquivOrderSkeletonAutRankId
      fun d ↦ MulEquiv.ext fun x ↦ Subtype.ext <| by
        change uToOAut (d.1 * x.1 * d.1⁻¹) = (rankIdConjAction
          (diagMulEquivOrderSkeletonAutRankId d) (u1MulEquivIntSkeletonOAut x)).1
        rw [rankIdConjAction_apply_coe, diagMulEquivOrderSkeletonAutRankId.symm_apply_apply,
          u1MulEquivIntSkeletonOAut_apply, map_mul, map_mul, map_inv]
@[simp] theorem prop_oAutGamma_direct_product_rankId_symm_apply
    (x : (intSkeletonOAut (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A)))
      ⋊[rankIdConjAction] (orderSkeletonAutRankId Γ A)) :
    ((prop_oAutGamma_direct_product_rankId.symm x : oAutRankIdSubgroup (hahnSumSubgroup Γ A)) :
      oAutSubgroup (hahnSumSubgroup Γ A)) = x.left.1 *
      uToOAut (diagMulEquivOrderSkeletonAutRankId.symm x.right).1 := by
  change (uMulEquivOAutRankId (uMulEquivUnitriangularSemidirectDiag.symm
    ⟨u1MulEquivIntSkeletonOAut.symm x.left, _⟩)).1 = _
  rw [uMulEquivOAutRankId_apply, uMulEquivUnitriangularSemidirectDiag_symm_apply, map_mul,
    ← u1MulEquivIntSkeletonOAut_apply, u1MulEquivIntSkeletonOAut.apply_symm_apply]
end ArchimedeanPart
end SemidirectDecomposition
end Papers.arxiv_2302_06290
