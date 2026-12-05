module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gallup, "The Grothendieck Ring of
   Certain Non-Noetherian Group-Graded Algebras via $K$-Series", arXiv:2304.06932 (v1),
   https://arxiv.org/abs/2304.06932. Original paper copyright (c) 2023 Nathaniel Gallup, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2304_06932.BDFModuleCat
public import Papers.arxiv_2304_06932.GradedTensorExterior
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Free and Projective BDF Group-Graded Modules and Minimal Free Resolutions

Sections 6–6.1 and Lemmas 15–17 of Section 8 of Nathaniel Gallup, *The Grothendieck Ring of
Certain Non-Noetherian Group-Graded Algebras via $K$-Series* (`arXiv:2304.06932v1`), proved under
standard Lean axioms: shifted free BDF modules `⨁_{i ∈ I} R(-g_i)` (Proposition 13, Lemma 6,
Lemma 16), BDF graded Nakayama and residue tensor isomorphisms (Lemmas 9, 10, 15, 17), minimal
`R`-spanning families and projective BDF modules (Proposition 14, Corollaries 1–2, Theorem 3), and
minimal BDF free resolutions (Lemma 11, Definition 10, Proposition 15).
-/

public section

namespace Papers.arxiv_2304_06932

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum Pointwise TensorProduct

/-! ### BDF Element Families and Shifted Free BDF Modules -/

section FreeBDFModules
universe uI v uk uΓ uR

section ElementFamiliesAndPieces
variable {k : Type*} [CommRing k] {Γ : Type*} [AddCommGroup Γ]
  {R : Type*} [CommRing R] [Algebra k R]

/-- A homogeneous family `(x_i)_{i ∈ I}` in `(M, ℳ)` over `(R, 𝒜)` is a BDF element family with
degree assignment `deg : I → Γ` if each `x_i` is nonzero, lies in `ℳ (deg i)`, and `deg` is BDF. -/
structure IsBDFElementFamily (𝒜 : Γ → Submodule k R) {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) {I : Type*} (x : I → M) (deg : I → Γ) : Prop where
  /-- Every element in the family is nonzero. -/
  ne_zero : ∀ i : I, x i ≠ 0
  /-- Each element `x i` belongs to its designated homogeneous piece `ℳ (deg i)`. -/
  mem_piece : ∀ i : I, x i ∈ ℳ (deg i)
  /-- The degree family `(deg i)_{i ∈ I}` is a BDF family for `imageMonoid 𝒜`. -/
  bdf_deg : IsBDFFamily (imageMonoid 𝒜) deg

@[simp] theorem isBDFElementFamily_iff {𝒜 : Γ → Submodule k R} {M : Type*} [AddCommGroup M]
    [Module k M] {ℳ : Γ → Submodule k M} {I : Type*} {x : I → M} {deg : I → Γ} :
    IsBDFElementFamily 𝒜 ℳ x deg ↔
      (∀ i : I, x i ≠ 0) ∧ (∀ i : I, x i ∈ ℳ (deg i)) ∧ IsBDFFamily (imageMonoid 𝒜) deg :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
theorem IsBDFElementFamily.comp_injective {𝒜 : Γ → Submodule k R} {M : Type*} [AddCommGroup M]
    [Module k M] {ℳ : Γ → Submodule k M} {I J : Type*} {x : I → M} {deg : I → Γ}
    (hx : IsBDFElementFamily 𝒜 ℳ x deg) {e : J → I} (he : Function.Injective e) :
    IsBDFElementFamily 𝒜 ℳ (x ∘ e) (deg ∘ e) :=
  ⟨fun j ↦ hx.ne_zero (e j), fun j ↦ hx.mem_piece (e j), hx.bdf_deg.comp_injective he⟩
theorem IsBDFElementFamily.equiv {𝒜 : Γ → Submodule k R} {M : Type*} [AddCommGroup M]
    [Module k M] {ℳ : Γ → Submodule k M} {I J : Type*} {x : I → M} {deg : I → Γ} (e : J ≃ I) :
    IsBDFElementFamily 𝒜 ℳ (x ∘ e) (deg ∘ e) ↔ IsBDFElementFamily 𝒜 ℳ x deg :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩
end ElementFamiliesAndPieces

/-- Underlying carrier `⨁_{i ∈ I} R(-g_i)` of a shifted `Γ`-graded free module. -/
abbrev FreeBDFCarrier (R : Type uR) [CommRing R] {Γ : Type uΓ} [AddCommGroup Γ] {I : Type uI}
    (g : I → Γ) : Type (max uR uI) := ⨁ i : I, GradedShift (-g i) R

section ShiftDirectSum
variable {k : Type*} [CommRing k] {Γ : Type*} [AddCommGroup Γ]

/-- Componentwise internal `Γ`-grading on an external direct sum `⨁_{i ∈ I} M(-g_i)`. -/
def shiftDirectSumPieces {M : Type*} [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M)
    {I : Type*} (g : I → Γ) : Γ → Submodule k (⨁ i : I, GradedShift (-g i) M) := fun u ↦
  { carrier := {x | ∀ i : I, x i ∈ shiftPieces ℳ (-g i) u}, zero_mem' := fun _ ↦ by simp
    add_mem' := fun hx hy i ↦ by simpa using add_mem (hx i) (hy i)
    smul_mem' := fun c _ hx i ↦ by rw [DirectSum.smul_apply]; exact Submodule.smul_mem _ c (hx i) }
theorem shiftDirectSumPieces_def {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) {I : Type*} (g : I → Γ) : shiftDirectSumPieces ℳ g = fun u ↦
      { carrier := {x | ∀ i : I, x i ∈ shiftPieces ℳ (-g i) u}, zero_mem' := fun _ ↦ by simp
        add_mem' := fun hx hy i ↦ by simpa using add_mem (hx i) (hy i)
        smul_mem' := fun c _ hx i ↦ by
          rw [DirectSum.smul_apply]; exact Submodule.smul_mem _ c (hx i) } := by rfl
@[simp] theorem mem_shiftDirectSumPieces_iff {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) {I : Type*} (g : I → Γ) {u : Γ} {x : ⨁ i : I, GradedShift (-g i) M} :
    x ∈ shiftDirectSumPieces ℳ g u ↔ ∀ i : I, (x i).val ∈ ℳ (u - g i) := by
  change (∀ i : I, x i ∈ shiftPieces ℳ (-g i) u) ↔ _; simp_rw [mem_shiftPieces_neg_iff]
theorem mem_shiftDirectSumPieces_iff_mem_shiftPieces {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) {I : Type*} (g : I → Γ) {u : Γ} {x : ⨁ i : I, GradedShift (-g i) M} :
    x ∈ shiftDirectSumPieces ℳ g u ↔ ∀ i : I, x i ∈ shiftPieces ℳ (-g i) u := by rfl

theorem isInternal_shiftDirectSumPieces [DecidableEq Γ] {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] {I : Type*} (g : I → Γ) :
    DirectSum.IsInternal (shiftDirectSumPieces ℳ g) := by
  classical
  refine ⟨fun z₁ z₂ hz ↦ ?_, fun x ↦ ?_⟩
  · have hzero : DirectSum.coeAddMonoidHom (shiftDirectSumPieces ℳ g) (z₁ - z₂) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hz
    suffices h : z₁ - z₂ = 0 from sub_eq_zero.mp h; set z := z₁ - z₂; ext u i
    have hsum_i : ∑ v ∈ z.support, ((z v : ⨁ j : I, GradedShift (-g j) M) i) = 0 := by
      have hcoe : ∑ v ∈ z.support, (z v : ⨁ j : I, GradedShift (-g j) M) =
          DirectSum.coeAddMonoidHom (shiftDirectSumPieces ℳ g) z := by
        change ∑ v ∈ z.support, (z v : ⨁ j : I, GradedShift (-g j) M) =
          (DFinsupp.sumAddHom fun v ↦ (shiftDirectSumPieces ℳ g v).subtype.toAddMonoidHom) z
        simpa [DFinsupp.sum] using (DFinsupp.sumAddHom_apply
          (fun v ↦ (shiftDirectSumPieces ℳ g v).subtype.toAddMonoidHom) z).symm
      simpa using congrArg (· i) (hcoe.trans hzero)
    by_cases hu : u ∈ z.support
    · let proj : GradedShift (-g i) M →ₗ[k] GradedShift (-g i) M :=
        (shiftPieces ℳ (-g i) u).subtype.comp
          ((DirectSum.component k Γ (fun v ↦ shiftPieces ℳ (-g i) v) u).comp
            (DirectSum.decomposeLinearEquiv (shiftPieces ℳ (-g i))).toLinearMap)
      have hdecomp := congrArg proj hsum_i; rw [map_sum, map_zero] at hdecomp
      have hterm : ∀ v ∈ z.support, proj ((z v : ⨁ j : I, GradedShift (-g j) M) i) =
          if v = u then ((z u : ⨁ j : I, GradedShift (-g j) M) i) else 0 := fun v _ ↦ by
        change (DirectSum.decompose (shiftPieces ℳ (-g i))
          ((z v : ⨁ j : I, GradedShift (-g j) M) i) u : GradedShift (-g i) M) = _
        split_ifs with hvu
        · subst hvu; exact DirectSum.decompose_of_mem_same (shiftPieces ℳ (-g i)) ((z v).2 i)
        · exact DirectSum.decompose_of_mem_ne (shiftPieces ℳ (-g i)) ((z v).2 i) hvu
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' z.support u,
        ite_eq_left_iff.mpr fun h ↦ absurd hu h] at hdecomp
      simpa using congrArg GradedShift.val hdecomp
    · simp [DFinsupp.notMem_support_iff.mp hu]
  · induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      rcases hx with ⟨zx, rfl⟩; rcases hy with ⟨zy, rfl⟩; exact ⟨zx + zy, map_add _ zx zy⟩
    | of i m =>
      let dm := DirectSum.decompose (shiftPieces ℳ (-g i)) m
      let fI : ∀ j : I, Type _ := fun j ↦ GradedShift (-g j) M
      have hmem_of : ∀ u : Γ, DirectSum.of fI i (dm u : fI i) ∈ shiftDirectSumPieces ℳ g u :=
        fun u j ↦ by
          by_cases hji : j = i
          · subst hji; simp [fI, DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne i j _ hji]; exact Submodule.zero_mem _
      refine ⟨∑ u ∈ dm.support, DirectSum.lof k Γ (fun u ↦ shiftDirectSumPieces ℳ g u) u
        ⟨DirectSum.of fI i (dm u : fI i), hmem_of u⟩, ?_⟩
      rw [map_sum, show ∑ u ∈ dm.support, (DirectSum.coeAddMonoidHom (shiftDirectSumPieces ℳ g))
          (DirectSum.lof k Γ (fun u ↦ shiftDirectSumPieces ℳ g u) u
            ⟨DirectSum.of fI i (dm u : fI i), hmem_of u⟩) =
          DirectSum.of fI i (∑ u ∈ dm.support, (dm u : fI i)) by
        rw [map_sum]; exact Finset.sum_congr rfl fun u _ ↦ by
          rw [DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]]
      congr 1; exact DirectSum.sum_support_decompose (shiftPieces ℳ (-g i)) m

noncomputable instance instDecompositionShiftDirectSumPieces [DecidableEq Γ] {M : Type*}
    [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    {I : Type*} (g : I → Γ) : DirectSum.Decomposition (shiftDirectSumPieces ℳ g) :=
  (isInternal_shiftDirectSumPieces ℳ g).chooseDecomposition
instance instGradedSMulShiftDirectSumPieces {R : Type*} [Semiring R] [Module k R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module k M] (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M)
    [SetLike.GradedSMul 𝒜 ℳ] {I : Type*} (g : I → Γ) :
    SetLike.GradedSMul 𝒜 (shiftDirectSumPieces ℳ g) where
  smul_mem _ _ _ _ hr hx i := by
    rw [DirectSum.smul_apply]; exact SetLike.GradedSMul.smul_mem hr (hx i)
end ShiftDirectSum

section FreePieces
variable {k : Type*} [CommRing k] {Γ : Type*} [AddCommGroup Γ]
  {R : Type*} [CommRing R] [Algebra k R]

/-- Homogeneous `k`-linear pieces `(⨁_{i ∈ I} R(-g_i))_u = ⨁_{i ∈ I} R_{u - g_i}`. -/
def freePieces (𝒜 : Γ → Submodule k R) {I : Type*} (g : I → Γ) :
    Γ → Submodule k (FreeBDFCarrier R g) := shiftDirectSumPieces 𝒜 g
theorem freePieces_def (𝒜 : Γ → Submodule k R) {I : Type*} (g : I → Γ) :
    freePieces 𝒜 g = shiftDirectSumPieces 𝒜 g := by rfl
@[simp] theorem mem_freePieces_iff (𝒜 : Γ → Submodule k R) {I : Type*} (g : I → Γ) {u : Γ}
    {x : FreeBDFCarrier R g} : x ∈ freePieces 𝒜 g u ↔ ∀ i : I, (x i).val ∈ 𝒜 (u - g i) :=
  mem_shiftDirectSumPieces_iff 𝒜 g
theorem mem_freePieces_iff_mem_shiftPieces (𝒜 : Γ → Submodule k R) {I : Type*} (g : I → Γ) {u : Γ}
    {x : FreeBDFCarrier R g} : x ∈ freePieces 𝒜 g u ↔ ∀ i : I, x i ∈ shiftPieces 𝒜 (-g i) u :=
  mem_shiftDirectSumPieces_iff_mem_shiftPieces 𝒜 g
theorem lof_mem_freePieces (𝒜 : Γ → Submodule k R) {I : Type*} [DecidableEq I] (g : I → Γ) (i : I)
    {u : Γ} {m : GradedShift (-g i) R} (hm : m ∈ shiftPieces 𝒜 (-g i) u) :
    DirectSum.lof R I (fun j ↦ GradedShift (-g j) R) i m ∈ freePieces 𝒜 g u := by
  rw [mem_freePieces_iff_mem_shiftPieces]; intro j; by_cases hji : j = i
  · subst hji; simpa [DirectSum.lof_eq_of, DirectSum.of_eq_same] using hm
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hji]; exact Submodule.zero_mem _
theorem isInternal_freePieces [DecidableEq Γ] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    {I : Type*} (g : I → Γ) : DirectSum.IsInternal (freePieces 𝒜 g) :=
  isInternal_shiftDirectSumPieces 𝒜 g
noncomputable instance instDecompositionFreePieces [DecidableEq Γ] (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] {I : Type*} (g : I → Γ) : DirectSum.Decomposition (freePieces 𝒜 g) :=
  (isInternal_freePieces 𝒜 g).chooseDecomposition
instance instGradedSMulFreePieces [DecidableEq Γ] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    {I : Type*} (g : I → Γ) : SetLike.GradedSMul 𝒜 (freePieces 𝒜 g) where
  smul_mem _ _ _ _ hr hx := by
    rw [mem_freePieces_iff] at hx ⊢; intro i; rw [DirectSum.smul_apply, GradedShift.val_smul,
      smul_eq_mul]; simpa [add_sub_assoc] using SetLike.GradedMul.mul_mem hr (hx i)
end FreePieces

section BasisAndCoord
variable (R : Type uR) [CommRing R] {Γ : Type uΓ} [AddCommGroup Γ] {I : Type uI}

/-- Coordinate `R`-linear equivalence `FreeBDFCarrier R g ≃ₗ[R] (I →₀ R)`. -/
noncomputable def freeCoordEquiv (g : I → Γ) : FreeBDFCarrier R g ≃ₗ[R] (I →₀ R) := by
  classical exact (DirectSum.congrLinearEquiv fun i : I ↦
    (GradedShift.equiv (-g i) R (R := R)).symm).trans (finsuppLEquivDirectSum R R I).symm
@[simp] theorem freeCoordEquiv_apply (g : I → Γ) (x : FreeBDFCarrier R g) (i : I) :
    freeCoordEquiv R g x i = (x i).val := by
  classical
  let lx := DirectSum.lmap (fun j : I ↦ (GradedShift.equiv (-g j) R (R := R)).symm.toLinearMap) x
  exact ((finsuppLEquivDirectSum_apply R R I ((finsuppLEquivDirectSum R R I).symm lx) i).symm.trans
    (congrArg (· i) ((finsuppLEquivDirectSum R R I).apply_symm_apply lx))).trans
      (GradedShift.equiv_symm_apply (-g i) R (x i))
@[simp] theorem val_freeCoordEquiv_symm_apply (g : I → Γ) (f : I →₀ R) (i : I) :
    ((freeCoordEquiv R g).symm f i).val = f i := by
  rw [← freeCoordEquiv_apply R g ((freeCoordEquiv R g).symm f) i, LinearEquiv.apply_symm_apply]

/-- Standard homogeneous `R`-basis `(e_i)_{i ∈ I}` of `FreeBDFCarrier R g = ⨁_{i ∈ I} R(-g_i)`. -/
noncomputable def freeBasis (g : I → Γ) : Module.Basis I R (FreeBDFCarrier R g) :=
  Module.Basis.ofRepr (freeCoordEquiv R g)
theorem freeBasis_def (g : I → Γ) :
    freeBasis R g = Module.Basis.ofRepr (freeCoordEquiv R g) := by rfl
@[simp] theorem freeBasis_repr_apply (g : I → Γ) (x : FreeBDFCarrier R g) (i : I) :
    (freeBasis R g).repr x i = (x i).val := freeCoordEquiv_apply R g x i
theorem freeBasis_apply [DecidableEq I] (g : I → Γ) (i : I) :
    freeBasis R g i = DirectSum.lof R I (fun j ↦ GradedShift (-g j) R) i (GradedShift.of 1) := by
  apply (freeCoordEquiv R g).injective; ext j
  rw [freeBasis_def, Module.Basis.coe_ofRepr, LinearEquiv.apply_symm_apply, freeCoordEquiv_apply]
  by_cases hji : j = i
  · subst hji; simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · simp [Ne.symm hji, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hji]
@[simp] theorem val_freeBasis_self (g : I → Γ) (i : I) : (freeBasis R g i i).val = 1 := by
  rw [← freeBasis_repr_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
theorem val_freeBasis_of_ne (g : I → Γ) {i j : I} (hij : i ≠ j) : (freeBasis R g i j).val = 0 := by
  rw [← freeBasis_repr_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij.symm]
instance instModuleFreeFreeBDFCarrier (g : I → Γ) : Module.Free R (FreeBDFCarrier R g) :=
  Module.Free.of_basis (freeBasis R g)
end BasisAndCoord

theorem freeBasis_mem_freePieces {k : Type*} [CommRing k] {Γ : Type*} [DecidableEq Γ]
    [AddCommGroup Γ] {R : Type*} [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] {I : Type*} (g : I → Γ) (i : I) :
    freeBasis R g i ∈ freePieces 𝒜 g (g i) := by
  rw [mem_freePieces_iff]; intro j; by_cases hij : i = j
  · subst hij; rw [val_freeBasis_self, sub_self]; exact one_mem_degreeZero 𝒜
  · rw [val_freeBasis_of_ne R g hij]; exact Submodule.zero_mem _

section SupportedPieceAndBDF
variable {k : Type*} [CommRing k] {Γ : Type*} [AddCommGroup Γ]
  {R : Type*} [CommRing R] [Algebra k R]

private noncomputable def supportedToFreePieces (𝒜 : Γ → Submodule k R) {I : Type*}
    (g : I → Γ) (u : Γ) :
    (⨁ j : {i : I // coneLE (imageMonoid 𝒜) (g i) u}, 𝒜 (u - g j.1)) →ₗ[k] freePieces 𝒜 g u := by
  classical
  let fI : ∀ i : I, Type _ := fun i ↦ GradedShift (-g i) R
  refine DirectSum.toModule k {i : I // coneLE (imageMonoid 𝒜) (g i) u} (freePieces 𝒜 g u) fun j ↦
    { toFun := fun r ↦ ⟨DirectSum.lof R I fI j.1 (GradedShift.of (r : R)),
        lof_mem_freePieces 𝒜 g j.1 ((mem_shiftPieces_neg_iff 𝒜 (g j.1) u).mpr r.2)⟩
      map_add' := fun r s ↦ Subtype.ext <| by
        change DirectSum.lof R I fI j.1 (GradedShift.of ((r + s : 𝒜 (u - g j.1)) : R)) =
          DirectSum.lof R I fI j.1 (GradedShift.of (r : R)) +
            DirectSum.lof R I fI j.1 (GradedShift.of (s : R))
        rw [Submodule.coe_add, GradedShift.of_add, map_add]
      map_smul' := fun c r ↦ Subtype.ext <| by
        change DirectSum.lof R I fI j.1 (GradedShift.of ((c • r : 𝒜 (u - g j.1)) : R)) =
          c • DirectSum.lof R I fI j.1 (GradedShift.of (r : R))
        rw [SetLike.val_smul, ← algebraMap_smul R c (r : R),
          GradedShift.of_smul, map_smul, algebraMap_smul] }

private theorem val_supportedToFreePieces_apply (𝒜 : Γ → Submodule k R) {I : Type*} (g : I → Γ)
    (u : Γ) (w : ⨁ j : {i : I // coneLE (imageMonoid 𝒜) (g i) u}, 𝒜 (u - g j.1))
    (j : {i : I // coneLE (imageMonoid 𝒜) (g i) u}) :
    (((supportedToFreePieces 𝒜 g u w : freePieces 𝒜 g u) : FreeBDFCarrier R g) j.1).val =
      (w j : R) := by
  classical
  induction w using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Submodule.coe_add, DirectSum.add_apply, GradedShift.val_add, ha, hb]
  | of j' r =>
    rw [← DirectSum.lof_eq_of k, supportedToFreePieces, DirectSum.toModule_lof]
    by_cases hjj : j = j'
    · subst hjj; simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne j'.1 j.1 _ fun h ↦ hjj (Subtype.ext h),
        DirectSum.of_eq_of_ne j' j _ hjj]

private theorem bijective_supportedToFreePieces (𝒜 : Γ → Submodule k R) {I : Type*} (g : I → Γ)
    (u : Γ) : Function.Bijective (supportedToFreePieces 𝒜 g u) := by
  classical
  refine ⟨fun w₁ w₂ hw ↦ ?_, ?_⟩
  · suffices h : w₁ - w₂ = 0 from sub_eq_zero.mp h
    have hw0 : supportedToFreePieces 𝒜 g u (w₁ - w₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hw
    ext j : 2; have hj := val_supportedToFreePieces_apply 𝒜 g u (w₁ - w₂) j
    rw [hw0] at hj; simpa using hj.symm
  · rintro ⟨y, hy⟩
    have hy' : ∀ i : I, (y i).val ∈ 𝒜 (u - g i) := (mem_freePieces_iff 𝒜 g).mp hy
    let J := {i' : I // coneLE (imageMonoid 𝒜) (g i') u}
    let term : I → ⨁ j : J, 𝒜 (u - g j.1) := fun i ↦
      if hi : coneLE (imageMonoid 𝒜) (g i) u then
        DirectSum.lof k J (fun j ↦ 𝒜 (u - g j.1)) ⟨i, hi⟩ ⟨(y i).val, hy' i⟩ else 0
    refine ⟨∑ i ∈ y.support, term i, Subtype.ext ?_⟩
    rw [map_sum, Submodule.coe_sum]; ext i₀ : 1
    change DirectSum.component R I (fun i ↦ GradedShift (-g i) R) i₀
      (∑ i ∈ y.support, (supportedToFreePieces 𝒜 g u (term i) : FreeBDFCarrier R g)) = y i₀
    rw [map_sum]
    have hne_term : ∀ i, i ≠ i₀ → DirectSum.component R I (fun j ↦ GradedShift (-g j) R) i₀
        (supportedToFreePieces 𝒜 g u (term i) : FreeBDFCarrier R g) = 0 := fun i hii₀ ↦ by
      dsimp only [term]; split_ifs with hi
      · rw [supportedToFreePieces, DirectSum.toModule_lof]
        change (DirectSum.lof R I (fun j ↦ GradedShift (-g j) R) i (GradedShift.of (y i).val)) i₀
          = 0
        simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i i₀ _ (Ne.symm hii₀)]
      · simp
    by_cases hsupp : i₀ ∈ y.support
    · by_cases hcone : coneLE (imageMonoid 𝒜) (g i₀) u
      · have hterm : ∀ i ∈ y.support, DirectSum.component R I (fun j ↦ GradedShift (-g j) R) i₀
            (supportedToFreePieces 𝒜 g u (term i) : FreeBDFCarrier R g) =
            if i = i₀ then y i₀ else 0 := fun i _ ↦ by
          by_cases hii₀ : i = i₀
          · subst hii₀; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            dsimp only [term]; split_ifs; rw [supportedToFreePieces, DirectSum.toModule_lof]
            change (DirectSum.lof R I (fun j ↦ GradedShift (-g j) R) i
              (GradedShift.of (y i).val)) i = y i
            simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hii₀]; exact hne_term i hii₀
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' y.support i₀,
          ite_eq_left_iff.mpr fun h ↦ absurd hsupp h]
      · have hzero_val : (y i₀).val = 0 := by
          by_contra hne; exact hcone (coneLE_iff_sub_mem.mpr
            (gradedSupport_subset_imageMonoid 𝒜 (mem_gradedSupport_of_mem_ne_zero (hy' i₀) hne)))
        exact False.elim ((DFinsupp.mem_support_toFun y i₀).mp hsupp
          (by rw [← GradedShift.of_val (y i₀), hzero_val, GradedShift.of_zero]))
    · rw [DFinsupp.notMem_support_iff.mp hsupp]
      exact Finset.sum_eq_zero fun i hi_mem ↦ hne_term i fun h ↦ hsupp (h ▸ hi_mem)

/-- Decomposition of `(⨁_{i ∈ I} R(-g_i))_u` as the direct sum over `{i ∈ I | g_i ≤_Q u}`. -/
noncomputable def freePiecesEquivSupported (𝒜 : Γ → Submodule k R) {I : Type*} (g : I → Γ)
    (u : Γ) : freePieces 𝒜 g u ≃ₗ[k]
      ⨁ j : {i : I // coneLE (imageMonoid 𝒜) (g i) u}, 𝒜 (u - g j.1) :=
  (LinearEquiv.ofBijective (supportedToFreePieces 𝒜 g u)
    (bijective_supportedToFreePieces 𝒜 g u)).symm

@[simp] theorem coe_freePiecesEquivSupported_apply (𝒜 : Γ → Submodule k R) {I : Type*} (g : I → Γ)
    (u : Γ) (x : freePieces 𝒜 g u) (j : {i : I // coneLE (imageMonoid 𝒜) (g i) u}) :
    (freePiecesEquivSupported 𝒜 g u x j : R) = ((x : FreeBDFCarrier R g) j.1).val := by
  have hw : supportedToFreePieces 𝒜 g u (freePiecesEquivSupported 𝒜 g u x) = x :=
    (LinearEquiv.ofBijective (supportedToFreePieces 𝒜 g u)
      (bijective_supportedToFreePieces 𝒜 g u)).apply_symm_apply x
  exact (val_supportedToFreePieces_apply 𝒜 g u (freePiecesEquivSupported 𝒜 g u x) j).symm.trans
    (by rw [hw])

theorem freePieces_eq_bot_of_coneLE_empty (𝒜 : Γ → Submodule k R) {I : Type*} {g : I → Γ} {u : Γ}
    (hempty : {i : I | coneLE (imageMonoid 𝒜) (g i) u} = ∅) : freePieces 𝒜 g u = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  have hzero : freePiecesEquivSupported 𝒜 g u ⟨x, hx⟩ = 0 := by
    ext j : 1; exact False.elim (Set.eq_empty_iff_forall_notMem.mp hempty j.1 j.2)
  exact congrArg Subtype.val
    ((freePiecesEquivSupported 𝒜 g u).injective (hzero.trans (map_zero _).symm))

/-- Over a graded integral domain `R`, `(⨁_{i ∈ I} R(-g_i))_u = ⊥` iff `{i | g_i ≤_Q u} = ∅`. -/
theorem freePieces_eq_bot_iff [DecidableEq Γ] [IsDomain R] (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] {I : Type*} {g : I → Γ} {u : Γ} :
    freePieces 𝒜 g u = ⊥ ↔ {i : I | coneLE (imageMonoid 𝒜) (g i) u} = ∅ := by
  classical
  refine ⟨fun hbot ↦ Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_,
    freePieces_eq_bot_of_coneLE_empty 𝒜⟩
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).mp
    ((mem_imageMonoid_iff_mem_gradedSupport 𝒜).mp (coneLE_iff_sub_mem.mp hi))
  have hlof := lof_mem_freePieces 𝒜 g i ((mem_shiftPieces_neg_iff 𝒜 (g i) u).mpr hr)
  rw [hbot, Submodule.mem_bot] at hlof
  have hlof_i := congrArg (fun z : FreeBDFCarrier R g ↦ (z i).val) hlof
  exact hr0 (by simpa [DirectSum.lof_eq_of, DirectSum.of_eq_same] using hlof_i)

theorem gradedSupport_freePieces (𝒜 : Γ → Submodule k R) {I : Type*} (g : I → Γ) :
    gradedSupport (freePieces 𝒜 g) = ⋃ i : I, gradedSupport (shiftPieces 𝒜 (-g i)) := by
  classical
  ext u; simp only [mem_gradedSupport_iff, Set.mem_iUnion, Submodule.ne_bot_iff]
  refine ⟨fun ⟨x, hx, hx0⟩ ↦ ?_, fun ⟨i, m, hm, hm0⟩ ↦ ⟨DirectSum.lof R I _ i m,
    lof_mem_freePieces 𝒜 g i hm, fun h ↦ hm0 ?_⟩⟩
  · have ⟨i, hxi⟩ : ∃ i : I, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx0 (DFinsupp.ext hall)
    exact ⟨i, x i, hx i, hxi⟩
  · have hi := congrArg (· i) h
    simpa [DirectSum.lof_eq_of, DirectSum.of_eq_same] using hi

theorem gradedSupport_freePieces_subset_add (𝒜 : Γ → Submodule k R) {I : Type*} (g : I → Γ) :
    gradedSupport (freePieces 𝒜 g) ⊆ Set.range g + (imageMonoid 𝒜 : Set Γ) := fun u hu ↦ by
  rcases Set.mem_iUnion.mp ((gradedSupport_freePieces 𝒜 g).subset hu) with ⟨i, hu⟩
  rcases (gradedSupport_shiftPieces_neg 𝒜 (g i)).subset hu with ⟨q, hq, rfl⟩
  exact ⟨g i, ⟨i, rfl⟩, q, gradedSupport_subset_imageMonoid 𝒜 hq, add_comm (g i) q⟩
end SupportedPieceAndBDF

/-- If `g` is BDF over a PDCF `Γ`-graded `k`-algebra `R`, then `⨁_{i ∈ I} R(-g_i)` is BDF. -/
theorem isBDFGraded_freePieces {k : Type*} [Field k] {Γ : Type*} [DecidableEq Γ] [AddCommGroup Γ]
    {R : Type*} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {I : Type*} {g : I → Γ} (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    IsBDFGraded 𝒜 (freePieces 𝒜 g) where
  finitelyBoundedBelow := (hg.finitelyBoundedBelow.add
    (isConeFinitelyBoundedBelow_coe (imageMonoid 𝒜))).mono (gradedSupport_freePieces_subset_add 𝒜 g)
  downwardFinite := (IsConeDownwardFinite.add hg.finitelyBoundedBelow hg.downwardFinite
    (isConeFinitelyBoundedBelow_coe (imageMonoid 𝒜)) IsPDCFAlgebra.downwardFinite_imageMonoid).mono
    (gradedSupport_freePieces_subset_add 𝒜 g)
  finiteDimGraded := isFiniteDimGraded_iff.mpr fun u ↦ by
    classical
    let _ : Fintype {i : I // coneLE (imageMonoid 𝒜) (g i) u} := (hg.finite_coneLE u).fintype
    have : ∀ j : {i : I // coneLE (imageMonoid 𝒜) (g i) u}, Module.Finite k (𝒜 (u - g j.1)) :=
      fun j ↦ isFiniteDimGraded_iff.mp IsPDCFAlgebra.finiteDimGraded (u - g j.1)
    have : Module.Finite k (⨁ j : {i : I // coneLE (imageMonoid 𝒜) (g i) u}, 𝒜 (u - g j.1)) :=
      Module.Finite.equiv (DFinsupp.linearEquivFunOnFintype (R := k)).symm
    exact Module.Finite.equiv (freePiecesEquivSupported 𝒜 g u).symm

section BundledFreeObj
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ] {R : Type uR}
  [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

/-- Bundled shifted free BDF `Γ`-graded `R`-module `⨁_{i ∈ I} R(-g_i)`. -/
noncomputable abbrev BDFModuleCat.freeObj {I : Type uI} (g : I → Γ)
    (hg : IsBDFFamily (imageMonoid 𝒜) g) : BDFModuleCat.{max uR uI} 𝒜 :=
  { carrier := FreeBDFCarrier R g, piece := freePieces 𝒜 g, isBDF := isBDFGraded_freePieces hg }
@[simp] theorem BDFModuleCat.freeObj_carrier {I : Type uI} (g : I → Γ)
    (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    (BDFModuleCat.freeObj (𝒜 := 𝒜) g hg : Type (max uR uI)) = FreeBDFCarrier R g := by rfl
@[simp] theorem BDFModuleCat.freeObj_piece {I : Type uI} (g : I → Γ)
    (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    (BDFModuleCat.freeObj (𝒜 := 𝒜) g hg).piece = freePieces 𝒜 g := by rfl
/-- Bundled shifted free BDF `Γ`-graded `R`-module in `CanonicalBDFModuleCat 𝒜`. -/
noncomputable abbrev BDFModuleCat.canonicalFreeObj {I : Type (max uk uΓ uR)} (g : I → Γ)
    (hg : IsBDFFamily (imageMonoid 𝒜) g) : CanonicalBDFModuleCat 𝒜 :=
  BDFModuleCat.uliftObj.{max uk uΓ uR, max uR (max uk uΓ uR)} (BDFModuleCat.freeObj g hg)
end BundledFreeObj

section FreeLift
variable (R : Type uR) [CommRing R] {Γ : Type uΓ} [AddCommGroup Γ]
  {M : Type*} [AddCommGroup M] [Module R M] {I : Type uI}

/-- Universal `R`-linear map `⨁_{i ∈ I} R(-g_i) →ₗ[R] M` sending `e_i` to `x_i`. -/
noncomputable def freeLift (g : I → Γ) (x : I → M) : FreeBDFCarrier R g →ₗ[R] M :=
  (freeBasis R g).constr R x
theorem freeLift_def (g : I → Γ) (x : I → M) : freeLift R g x = (freeBasis R g).constr R x := by rfl
@[simp] theorem freeLift_freeBasis (g : I → Γ) (x : I → M) (i : I) :
    freeLift R g x (freeBasis R g i) = x i := (freeBasis R g).constr_basis R x i
theorem freeLift_apply (g : I → Γ) (x : I → M) (z : FreeBDFCarrier R g) :
    freeLift R g x z = ∑ i ∈ ((freeBasis R g).repr z).support, (z i).val • x i := by
  conv_lhs => rw [← (freeBasis R g).linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, freeLift_freeBasis, freeBasis_repr_apply]
theorem range_freeLift (g : I → Γ) (x : I → M) :
    LinearMap.range (freeLift R g x) = Submodule.span R (Set.range x) :=
  (freeBasis R g).constr_range R
end FreeLift

theorem surjective_freeLift_iff {R : Type uR} [CommRing R] {Γ : Type uΓ} [AddCommGroup Γ]
    {M : Type*} [AddCommGroup M] [Module R M] {I : Type uI} {g : I → Γ} {x : I → M} :
    Function.Surjective (freeLift R g x) ↔ Submodule.span R (Set.range x) = ⊤ := by
  rw [← LinearMap.range_eq_top, range_freeLift]

/-- If `x_i ∈ ℳ (g_i)` for every `i ∈ I`, then `freeLift R g x` is homogeneous of degree `0`. -/
theorem isHomogeneous_freeLift {k : Type*} [CommRing k] {Γ : Type*} [AddCommGroup Γ] {R : Type*}
    [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) {M : Type*} [AddCommGroup M] [Module R M]
    [Module k M] {ℳ : Γ → Submodule k M} [SetLike.GradedSMul 𝒜 ℳ] {I : Type*} {g : I → Γ}
    {x : I → M} (hmem : ∀ i : I, x i ∈ ℳ (g i)) :
    TauCeti.LinearMap.IsHomogeneous (freeLift R g x) (freePieces 𝒜 g) ℳ 0 :=
  isHomogeneous_zero_iff.mpr fun u z hz ↦ by
    rw [freeLift_apply]; exact sum_mem fun i _ ↦ by
      simpa [sub_add_cancel] using
        SetLike.GradedSMul.smul_mem ((mem_freePieces_iff 𝒜 g).mp hz i) (hmem i)
end FreeBDFModules

/-! ### BDF Graded Nakayama's Lemma and Tensoring with the Residue Field -/

section NakayamaAndResidueTensor

/-- A degree-`0` homogeneous `R`-linear equivalence restricts to a `k`-linear equivalence on each
homogeneous piece. -/
noncomputable def homogeneousPieceLinearEquiv {k Γ R M N : Type*} [CommRing k] [AddCommGroup Γ]
    [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
    {ℳ : Γ → Submodule k M} {𝒩 : Γ → Submodule k N}
    (e : M ≃ₗ[R] N) (he : TauCeti.LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0)
    (hesym : TauCeti.LinearMap.IsHomogeneous e.symm.toLinearMap 𝒩 ℳ 0) (u : Γ) : ℳ u ≃ₗ[k] 𝒩 u :=
  LinearEquiv.ofLinearMap (homogeneousPieceMap e.toLinearMap he u)
    (homogeneousPieceMap e.symm.toLinearMap hesym u)
    (LinearMap.ext fun _ ↦ Subtype.ext <| by simp) (LinearMap.ext fun _ ↦ Subtype.ext <| by simp)
@[simp] theorem coe_homogeneousPieceLinearEquiv_apply {k Γ R M N : Type*} [CommRing k]
    [AddCommGroup Γ] [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M]
    [IsScalarTower k R M] [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
    {ℳ : Γ → Submodule k M} {𝒩 : Γ → Submodule k N}
    (e : M ≃ₗ[R] N) (he : TauCeti.LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0)
    (hesym : TauCeti.LinearMap.IsHomogeneous e.symm.toLinearMap 𝒩 ℳ 0) (u : Γ) (x : ℳ u) :
    (homogeneousPieceLinearEquiv e he hesym u x : N) = e (x : M) :=
  coe_homogeneousPieceMap_apply e.toLinearMap he u x

private theorem submodule_eq_bot_iff_of_linearEquiv {k M N : Type*} [Semiring k]
    [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
    {A : Submodule k M} {B : Submodule k N} (ep : A ≃ₗ[k] B) : A = ⊥ ↔ B = ⊥ := by
  simp only [Submodule.eq_bot_iff]; refine ⟨fun hA b hb ↦ ?_, fun hB a ha ↦ ?_⟩
  · have h0 : ep.symm ⟨b, hb⟩ = 0 := Subtype.ext (hA _ (ep.symm ⟨b, hb⟩).2)
    simpa using congrArg Subtype.val (congrArg ep h0)
  · have h0 : ep ⟨a, ha⟩ = 0 := Subtype.ext (hB _ (ep ⟨a, ha⟩).2)
    simpa using congrArg Subtype.val (congrArg ep.symm h0)

variable {k : Type*} [Field k] {Γ : Type*} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type*} [CommRing R] [Algebra k R]

section ExplicitGrading
variable (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

theorem sub_algebraMap_degreeZeroAlgHom_mem_maximalGradedIdeal (r : R) :
    r - algebraMap k R (degreeZeroAlgHom 𝒜 r) ∈ maximalGradedIdeal 𝒜 := by
  rw [mem_maximalGradedIdeal_iff_degreeZeroAlgHom, map_sub, degreeZeroAlgHom_algebraMap, sub_self]
theorem mk_maximalGradedIdeal_smul_top {M : Type*} [AddCommGroup M] [Module R M] [Module k M]
    [IsScalarTower k R M] (r : R) (m : M) :
    (Submodule.Quotient.mk (r • m) : M ⧸ (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M))) =
      degreeZeroAlgHom 𝒜 r • Submodule.Quotient.mk m := by
  rw [← algebraMap_smul R (degreeZeroAlgHom 𝒜 r), ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq, ← sub_smul]
  exact Submodule.smul_mem_smul
    (sub_algebraMap_degreeZeroAlgHom_mem_maximalGradedIdeal 𝒜 r) Submodule.mem_top

/-- Canonical `R`-linear equivalence `M ⊗[R] ResidueField 𝒜 ≃ₗ[R] M ⧸ (R_+ • ⊤)`. -/
noncomputable def tensorResidueEquivQuotient (M : Type*) [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] :
    (M ⊗[R] ResidueField 𝒜) ≃ₗ[R] M ⧸ (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)) := by
  let N : Submodule R M := maximalGradedIdeal 𝒜 • ⊤
  have hcomm : ∀ (r : R) (c : k) (q : M ⧸ N), r • (c • q) = c • (r • q) := fun r c q ↦ by
    rw [← algebraMap_smul R c, ← mul_smul, mul_comm, mul_smul, algebraMap_smul]
  let fwdBilin : M →ₗ[R] (ResidueField 𝒜 →ₗ[R] M ⧸ N) :=
    { toFun := fun m ↦
        { toFun := fun x ↦ x.val • Submodule.Quotient.mk m
          map_add' := fun x y ↦ by rw [ResidueField.val_add, add_smul]
          map_smul' := fun r x ↦ by
            dsimp only [RingHom.id_apply]
            rw [ResidueField.val_smul, mul_comm, mul_smul, ← mk_maximalGradedIdeal_smul_top,
              Submodule.Quotient.mk_smul, hcomm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [Submodule.Quotient.mk_add, smul_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [Submodule.Quotient.mk_smul, hcomm] }
  let invPre : M →ₗ[R] M ⊗[R] ResidueField 𝒜 :=
    (TensorProduct.mk R M (ResidueField 𝒜)).flip (ResidueField.of 1)
  have hker : N ≤ LinearMap.ker invPre := Submodule.smul_le.mpr fun r hr m _ ↦ by
    change (r • m) ⊗ₜ[R] ResidueField.of 1 = 0
    rw [TensorProduct.smul_tmul, ResidueField.of_smul,
      (mem_maximalGradedIdeal_iff_degreeZeroAlgHom 𝒜).mp hr, zero_mul,
      ResidueField.of_zero, TensorProduct.tmul_zero]
  refine LinearEquiv.ofLinearMap (TensorProduct.lift fwdBilin) (Submodule.liftQ N invPre hker) ?_ ?_
  · refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on N q fun m ↦ ?_
    change TensorProduct.lift fwdBilin (m ⊗ₜ[R] ResidueField.of 1) = Submodule.Quotient.mk m
    simp [fwdBilin]
  · refine TensorProduct.ext' fun m x ↦ ?_
    change Submodule.liftQ N invPre hker (x.val • Submodule.Quotient.mk m) = m ⊗ₜ[R] x
    rw [← algebraMap_smul R x.val, map_smul, Submodule.liftQ_apply]
    change algebraMap k R x.val • (m ⊗ₜ[R] ResidueField.of 1) = m ⊗ₜ[R] x
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, ResidueField.of_smul,
      degreeZeroAlgHom_algebraMap, mul_one, ResidueField.of_val]

@[simp] theorem tensorResidueEquivQuotient_tmul {M : Type*} [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] (m : M) (x : ResidueField 𝒜) :
    tensorResidueEquivQuotient 𝒜 M (m ⊗ₜ[R] x) = x.val • Submodule.Quotient.mk m := by rfl
@[simp] theorem tensorResidueEquivQuotient_symm_mk {M : Type*} [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] (m : M) :
    (tensorResidueEquivQuotient 𝒜 M).symm (Submodule.Quotient.mk m) =
      m ⊗ₜ[R] ResidueField.of 1 := by rfl
theorem isHomogeneous_tensorResidueEquivQuotient {M : Type*} [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] :
    TauCeti.LinearMap.IsHomogeneous (tensorResidueEquivQuotient 𝒜 M).toLinearMap
      (tensorPieces 𝒜 ℳ (residuePieces 𝒜))
      (quotientPieces ℳ (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M))
        (isGradedSubmodule_ideal_smul_top 𝒜 ℳ (isHomogeneous_maximalGradedIdeal 𝒜))) 0 := by
  rw [isHomogeneous_zero_iff]; intro u z hz; rw [tensorPieces_eq_span] at hz
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by simpa only [map_add] using add_mem ha hb)
    (fun c a _ ha ↦ by
      rw [LinearEquiv.coe_coe, ← algebraMap_smul R c, map_smul, algebraMap_smul]
      exact Submodule.smul_mem _ c ha) hz
  rintro _ ⟨v, w, rfl, m, hm, x, hx, rfl⟩
  rcases (mem_residuePieces_iff 𝒜).mp hx with rfl | rfl
  · rw [add_zero, LinearEquiv.coe_coe, tensorResidueEquivQuotient_tmul]
    exact Submodule.smul_mem _ x.val (mk_mem_quotientPieces ℳ _
      (isGradedSubmodule_ideal_smul_top 𝒜 ℳ (isHomogeneous_maximalGradedIdeal 𝒜)) hm)
  · simp
theorem isHomogeneous_tensorResidueEquivQuotient_symm {M : Type*} [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] :
    TauCeti.LinearMap.IsHomogeneous (tensorResidueEquivQuotient 𝒜 M).symm.toLinearMap
      (quotientPieces ℳ (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M))
        (isGradedSubmodule_ideal_smul_top 𝒜 ℳ (isHomogeneous_maximalGradedIdeal 𝒜)))
      (tensorPieces 𝒜 ℳ (residuePieces 𝒜)) 0 :=
  isHomogeneous_linearEquiv_symm (isHomogeneous_tensorResidueEquivQuotient 𝒜 ℳ)

theorem tensorProduct_map_id_residueField_eq_zero_iff {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N] (φ : M →ₗ[R] N) :
    TensorProduct.map φ (LinearMap.id : ResidueField 𝒜 →ₗ[R] ResidueField 𝒜) = 0 ↔
      LinearMap.range φ ≤ maximalGradedIdeal 𝒜 • (⊤ : Submodule R N) := by
  refine ⟨fun hzero ↦ ?_, fun hle ↦ TensorProduct.ext' fun m x ↦
    (tensorResidueEquivQuotient 𝒜 N).injective ?_⟩
  · rintro _ ⟨m, rfl⟩
    have h0 : tensorResidueEquivQuotient 𝒜 N
        (TensorProduct.map φ LinearMap.id (m ⊗ₜ[R] ResidueField.of 1)) = 0 := by
      rw [hzero, LinearMap.zero_apply, map_zero]
    rw [TensorProduct.map_tmul, LinearMap.id_apply, tensorResidueEquivQuotient_tmul] at h0
    exact (Submodule.Quotient.mk_eq_zero _).mp (by simpa using h0)
  · rw [TensorProduct.map_tmul, LinearMap.id_apply, tensorResidueEquivQuotient_tmul,
      LinearMap.zero_apply, map_zero,
      (Submodule.Quotient.mk_eq_zero _).mpr (hle ⟨m, rfl⟩), smul_zero]

/-- Graded `R`-linear isomorphism `(⨁_{i ∈ I} R(-g_i)) ⊗[R] ResidueField 𝒜 ≃ₗ[R]
⨁_{i ∈ I} (ResidueField 𝒜)(-g_i)`. -/
noncomputable def freeTensorResidueEquiv {I : Type*} (g : I → Γ) :
    (FreeBDFCarrier R g ⊗[R] ResidueField 𝒜) ≃ₗ[R]
      ⨁ i : I, GradedShift (-g i) (ResidueField 𝒜) := by
  classical
  exact (TensorProduct.directSumLeft R R (fun i : I ↦ GradedShift (-g i) R) (ResidueField 𝒜)).trans
    (DirectSum.congrLinearEquiv fun i : I ↦ shiftRegularTensorEquiv (-g i))
@[simp] theorem freeTensorResidueEquiv_tmul {I : Type*} (g : I → Γ) (m : FreeBDFCarrier R g)
    (x : ResidueField 𝒜) (i : I) :
    freeTensorResidueEquiv 𝒜 g (m ⊗ₜ[R] x) i = GradedShift.of ((m i).val • x) := by
  classical
  simp [freeTensorResidueEquiv, DirectSum.coe_congrLinearEquiv, shiftRegularTensorEquiv_tmul]
theorem isHomogeneous_freeTensorResidueEquiv {I : Type*} (g : I → Γ) :
    TauCeti.LinearMap.IsHomogeneous (freeTensorResidueEquiv 𝒜 g).toLinearMap
      (tensorPieces 𝒜 (freePieces 𝒜 g) (residuePieces 𝒜))
      (shiftDirectSumPieces (residuePieces 𝒜) g) 0 := by
  rw [isHomogeneous_zero_iff]; intro u z hz; rw [tensorPieces_eq_span] at hz
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by simpa only [map_add] using add_mem ha hb)
    (fun c a _ ha ↦ by
      rw [LinearEquiv.coe_coe, ← algebraMap_smul R c, map_smul, algebraMap_smul]
      exact Submodule.smul_mem _ c ha) hz
  rintro _ ⟨v, w, rfl, m, hm, x, hx, rfl⟩
  rw [mem_shiftDirectSumPieces_iff_mem_shiftPieces]; intro i
  have htmul := tmul_mem_tensorPieces 𝒜 (shiftPieces 𝒜 (-g i)) (residuePieces 𝒜)
    ((mem_freePieces_iff_mem_shiftPieces 𝒜 g).mp hm i) hx
  simpa [freeTensorResidueEquiv_tmul] using (isHomogeneous_zero_iff.mp
    (isHomogeneous_shiftRegularTensorEquiv 𝒜 (residuePieces 𝒜) (-g i))) (v + w) (m i ⊗ₜ[R] x) htmul
theorem isHomogeneous_freeTensorResidueEquiv_symm {I : Type*} (g : I → Γ) :
    TauCeti.LinearMap.IsHomogeneous (freeTensorResidueEquiv 𝒜 g).symm.toLinearMap
      (shiftDirectSumPieces (residuePieces 𝒜) g)
      (tensorPieces 𝒜 (freePieces 𝒜 g) (residuePieces 𝒜)) 0 :=
  isHomogeneous_linearEquiv_symm (isHomogeneous_freeTensorResidueEquiv 𝒜 g)
end ExplicitGrading

/-- Graded submodule form of the BDF `Γ`-graded Nakayama's lemma: `N ≤ R_+ • N → N = ⊥`. -/
theorem eq_bot_of_le_maximalGradedIdeal_smul {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {M : Type*} [AddCommGroup M] [Module R M] [Module k M]
    [IsScalarTower k R M] {ℳ : Γ → Submodule k M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] [IsBDFGraded 𝒜 ℳ] {N : Submodule R M}
    (hN : IsGradedSubmodule ℳ N) (hsmul : N ≤ maximalGradedIdeal 𝒜 • N) : N = ⊥ := by
  by_contra hne; obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).mp hne
  let 𝒩 := submodulePieces ℳ N hN
  have hsupp_ne : (gradedSupport 𝒩).Nonempty := by
    by_contra hemp
    have hsub := (gradedSupport_eq_empty_iff (ℳ := 𝒩)).mp (Set.not_nonempty_iff_eq_empty.mp hemp)
    exact hx0 (congrArg Subtype.val (hsub.elim ⟨x, hxN⟩ 0))
  obtain ⟨h, hh_mem, hh_min⟩ := exists_coneLE_minimal_of_nonempty IsPDCFAlgebra.pointed_imageMonoid
    (IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := 𝒩)) Set.Subset.rfl hsupp_ne
  obtain ⟨y, hy_mem, hy0⟩ := (Submodule.ne_bot_iff (𝒩 h)).mp (mem_gradedSupport_iff.mp hh_mem)
  have hy_inf : (y : M) ∈ (maximalGradedIdeal 𝒜 • N).restrictScalars k ⊓ ℳ h :=
    ⟨hsmul y.2, (mem_submodulePieces_iff ℳ N hN).mp hy_mem⟩
  rw [smul_inf_piece_eq_span 𝒜 ℳ (isHomogeneous_maximalGradedIdeal 𝒜) hN h] at hy_inf
  have hspan_bot : Submodule.span k {z : M | ∃ (p q : Γ) (r : R) (m : M),
      p + q = h ∧ r ∈ maximalGradedIdeal 𝒜 ∧ r ∈ 𝒜 p ∧ m ∈ N ∧ m ∈ ℳ q ∧ r • m = z} = ⊥ := by
    rw [Submodule.span_eq_bot]; rintro z ⟨p, q, r, m, hpq, hrI, hrA, hmN, hmM, rfl⟩; by_contra hrm
    have hr0 : r ≠ 0 := fun hr ↦ hrm (by simp [hr])
    have hm0 : m ≠ 0 := fun hm ↦ hrm (by simp [hm])
    have hq_supp : q ∈ gradedSupport 𝒩 := mem_gradedSupport_of_mem_ne_zero (m := (⟨m, hmN⟩ : N))
      ((mem_submodulePieces_iff ℳ N hN).mpr hmM) fun hsub ↦ hm0 (congrArg Subtype.val hsub)
    have hp_cone : p ∈ imageMonoid 𝒜 :=
      gradedSupport_subset_imageMonoid 𝒜 (mem_gradedSupport_of_mem_ne_zero hrA hr0)
    have hqh : q = h := hh_min q hq_supp (coneLE_iff.mpr ⟨p, hp_cone, by rw [add_comm, hpq]⟩)
    have hp0 : p = 0 := add_right_cancel (by simpa [hqh] using hpq : p + h = 0 + h); subst hp0
    have hr_alg := degreeZeroAlgHom_of_mem_zero 𝒜 hrA
    rw [(mem_maximalGradedIdeal_iff_degreeZeroAlgHom 𝒜).mp hrI, map_zero] at hr_alg
    exact hr0 hr_alg.symm
  rw [hspan_bot, Submodule.mem_bot] at hy_inf; exact hy0 (Subtype.ext hy_inf)

/-- BDF `Γ`-graded Nakayama's lemma: if `R_+ • ⊤ = ⊤` on BDF graded `M`, then `M` is trivial. -/
theorem eq_bot_of_maximalGradedIdeal_smul_eq {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {M : Type*} [AddCommGroup M] [Module R M] [Module k M]
    [IsScalarTower k R M] {ℳ : Γ → Submodule k M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] [IsBDFGraded 𝒜 ℳ]
    (h : maximalGradedIdeal 𝒜 • (⊤ : Submodule R M) = ⊤) : Subsingleton M := by
  have htop : (⊤ : Submodule R M) = ⊥ :=
    eq_bot_of_le_maximalGradedIdeal_smul (𝒜 := 𝒜) (ℳ := ℳ) (isGradedSubmodule_top ℳ) (by rw [h])
  refine (subsingleton_iff_forall_eq 0).mpr fun m ↦ ?_
  have hm : m ∈ (⊤ : Submodule R M) := Submodule.mem_top; rwa [htop, Submodule.mem_bot] at hm

instance instIsBDFGradedTensorResiduePieces {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {M : Type*} [AddCommGroup M] [Module R M] [Module k M]
    [IsScalarTower k R M] (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] [IsBDFGraded 𝒜 ℳ] :
    IsBDFGraded 𝒜 (tensorPieces 𝒜 ℳ (residuePieces 𝒜)) := by
  let hN := isGradedSubmodule_ideal_smul_top 𝒜 ℳ (isHomogeneous_maximalGradedIdeal 𝒜)
  let e := (tensorResidueEquivQuotient 𝒜 M).symm.restrictScalars k
  have hQ : IsBDFGraded 𝒜 (quotientPieces ℳ (maximalGradedIdeal 𝒜 • ⊤) hN) := inferInstance
  refine hQ.of_piece_equiv e fun u ↦ le_antisymm
    (by rintro _ ⟨y, hy, rfl⟩; exact
      (isHomogeneous_zero_iff.mp (isHomogeneous_tensorResidueEquivQuotient_symm 𝒜 ℳ)) u y hy)
    (fun z hz ↦ ⟨tensorResidueEquivQuotient 𝒜 M z,
      (isHomogeneous_zero_iff.mp (isHomogeneous_tensorResidueEquivQuotient 𝒜 ℳ)) u z hz,
      (tensorResidueEquivQuotient 𝒜 M).symm_apply_apply z⟩)

private noncomputable def shiftDirectSumResiduePiecesEquivFinsupp
    (𝒜 : Γ → Submodule k R) {I : Type*} (g : I → Γ) (u : Γ) :
    shiftDirectSumPieces (residuePieces 𝒜) g u ≃ₗ[k] ({i : I // g i = u} →₀ k) := by
  classical
  let rk : ResidueField 𝒜 ≃ₗ[k] k :=
    { toFun := ResidueField.val, invFun := ResidueField.of, map_add' := ResidueField.val_add 𝒜
      map_smul' := fun _ _ ↦ by simp [ResidueField.val_smul_base]
      left_inv := ResidueField.of_val, right_inv := fun _ ↦ rfl }
  let ec : (⨁ i : I, GradedShift (-g i) (ResidueField 𝒜)) ≃ₗ[k] (I →₀ k) :=
    (DirectSum.congrLinearEquiv fun i : I ↦
      (GradedShift.equiv (-g i) (ResidueField 𝒜) (R := k)).symm.trans rk).trans
      (finsuppLEquivDirectSum k k I).symm
  have hec : ∀ y i, ec y i = (y i).val.val := fun y i ↦ by
    let lx := DirectSum.lmap (fun j : I ↦
      ((GradedShift.equiv (-g j) (ResidueField 𝒜) (R := k)).symm.trans rk).toLinearMap) y
    have h1 : (finsuppLEquivDirectSum k k I).symm lx i = lx i :=
      (finsuppLEquivDirectSum_apply k k I ((finsuppLEquivDirectSum k k I).symm lx) i).symm.trans
        (congrArg (· i) ((finsuppLEquivDirectSum k k I).apply_symm_apply lx))
    exact h1.trans (congrArg rk (GradedShift.equiv_symm_apply (-g i) (ResidueField 𝒜) (y i)))
  refine (Submodule.equivMapOfInjective ec.toLinearMap ec.injective _).trans
    ((LinearEquiv.ofEq _ (Finsupp.supported k k {i : I | g i = u}) ?_).trans
      (Finsupp.supportedEquivFinsupp {i : I | g i = u}))
  ext f; rw [Submodule.mem_map, Finsupp.mem_supported, Set.subset_def]
  refine ⟨?_, fun hf ↦ ⟨ec.symm f, (mem_shiftDirectSumPieces_iff (residuePieces 𝒜) g).mpr
    fun i ↦ (mem_residuePieces_iff 𝒜).mpr ?_, ec.apply_symm_apply f⟩⟩
  · rintro ⟨y, hy, rfl⟩ i hfi; have hne := Finsupp.mem_support_iff.mp hfi
    rcases (mem_residuePieces_iff 𝒜).mp
      ((mem_shiftDirectSumPieces_iff (residuePieces 𝒜) g).mp hy i) with hsub | h0
    · exact (sub_eq_zero.mp hsub).symm
    · exact False.elim (hne (by rw [LinearEquiv.coe_coe, hec, h0]; rfl))
  · by_cases hfi : f i = 0
    · right; apply rk.injective; change (ec.symm f i).val.val = 0
      rw [← hec, ec.apply_symm_apply, hfi]
    · left; exact sub_eq_zero.mpr (hf i (Finsupp.mem_support_iff.mpr hfi)).symm

section ResiduePiecesCount
variable (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

/-- `k`-linear equivalence `((⨁_{i ∈ I} R(-g_i)) ⊗_R k)_u ≃ₗ[k] ({i : I // g i = u} →₀ k)`. -/
noncomputable def tensorPiecesFreeResidueEquivFinsupp {I : Type*} (g : I → Γ) (u : Γ) :
    tensorPieces 𝒜 (freePieces 𝒜 g) (residuePieces 𝒜) u ≃ₗ[k] ({i : I // g i = u} →₀ k) :=
  (homogeneousPieceLinearEquiv (freeTensorResidueEquiv 𝒜 g)
    (isHomogeneous_freeTensorResidueEquiv 𝒜 g)
    (isHomogeneous_freeTensorResidueEquiv_symm 𝒜 g) u).trans
    (shiftDirectSumResiduePiecesEquivFinsupp 𝒜 g u)

/-- Dimension formula: `finrank k ((F ⊗_R k)_u) = #{i ∈ I | g_i = u}`. -/
theorem finrank_tensorPieces_freePieces_residuePieces {I : Type*} (g : I → Γ) (u : Γ) :
    Module.finrank k (tensorPieces 𝒜 (freePieces 𝒜 g) (residuePieces 𝒜) u) =
      {i : I | g i = u}.ncard := by
  rw [Module.finrank_eq_nat_card_basis
    (Module.Basis.ofRepr (tensorPiecesFreeResidueEquivFinsupp 𝒜 g u))]
  exact Nat.card_coe_set_eq {i : I | g i = u}

theorem tensorPieces_freePieces_residuePieces_eq_bot_iff {I : Type*} (g : I → Γ) (u : Γ) :
    tensorPieces 𝒜 (freePieces 𝒜 g) (residuePieces 𝒜) u = ⊥ ↔ {i : I | g i = u} = ∅ := by
  classical
  let e := tensorPiecesFreeResidueEquivFinsupp 𝒜 g u
  rw [Submodule.eq_bot_iff, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hbot i hi ↦ ?_, fun hemp z hz ↦ ?_⟩
  · have hsingle : e.symm (Finsupp.single ⟨i, hi⟩ (1 : k)) = 0 :=
      Subtype.ext (hbot _ (e.symm (Finsupp.single ⟨i, hi⟩ (1 : k))).2)
    have h0 := e.symm.injective (hsingle.trans (map_zero e.symm).symm)
    exact (@one_ne_zero k _ _)
      (by simpa using congrArg (fun f : {j : I // g j = u} →₀ k ↦ f ⟨i, hi⟩) h0)
  · have hez : e ⟨z, hz⟩ = 0 := by ext j; exact False.elim (hemp j.1 j.2)
    exact congrArg Subtype.val (e.injective (hez.trans (map_zero e).symm))
end ResiduePiecesCount

/-- Over a PDCF graded domain `R`, `(⨁_{i ∈ I} R(-g_i))_u = ⊥` iff `(F ⊗_R k)_h = ⊥` for all
`h ≤_Q u`. -/
theorem freePieces_eq_bot_iff_tensorPieces_residue_eq_bot [IsDomain R]
    (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] {I : Type*} (g : I → Γ) (u : Γ) :
    freePieces 𝒜 g u = ⊥ ↔ ∀ h : Γ, coneLE (imageMonoid 𝒜) h u →
      tensorPieces 𝒜 (freePieces 𝒜 g) (residuePieces 𝒜) h = ⊥ := by
  rw [freePieces_eq_bot_iff 𝒜, Set.eq_empty_iff_forall_notMem]
  simp_rw [tensorPieces_freePieces_residuePieces_eq_bot_iff, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hemp h hhu i (hgi : g i = h) ↦ ?_, fun hall i hiu ↦ hall (g i) hiu i rfl⟩
  rw [← hgi] at hhu; exact hemp i hhu

/-- Over a PDCF graded domain `R`, if `(F, ℱ) ≃ ⨁_{i ∈ I} R(-g_i)`, then `ℱ u = ⊥` iff
`(F ⊗_R k)_h = ⊥` for all `h ≤_Q u`. -/
theorem eq_bot_iff_tensorPieces_residue_eq_bot_of_freeEquiv [IsDomain R]
    (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    {F : Type*} [AddCommGroup F] [Module R F] [Module k F] [IsScalarTower k R F]
    (ℱ : Γ → Submodule k F) [DirectSum.Decomposition ℱ] [SetLike.GradedSMul 𝒜 ℱ]
    {I : Type*} {g : I → Γ} (e : FreeBDFCarrier R g ≃ₗ[R] F)
    (he : ∀ (v : Γ) (z : FreeBDFCarrier R g), z ∈ freePieces 𝒜 g v ↔ e z ∈ ℱ v) (u : Γ) :
    ℱ u = ⊥ ↔
      ∀ h : Γ, coneLE (imageMonoid 𝒜) h u → tensorPieces 𝒜 ℱ (residuePieces 𝒜) h = ⊥ := by
  have he_hom : TauCeti.LinearMap.IsHomogeneous e.toLinearMap (freePieces 𝒜 g) ℱ 0 :=
    isHomogeneous_zero_iff.mpr fun v z hz ↦ (he v z).mp hz
  have he_symm := isHomogeneous_linearEquiv_symm he_hom
  let et := TensorProduct.congr e (LinearEquiv.refl R (ResidueField 𝒜))
  have het_hom : TauCeti.LinearMap.IsHomogeneous et.toLinearMap
      (tensorPieces 𝒜 (freePieces 𝒜 g) (residuePieces 𝒜))
      (tensorPieces 𝒜 ℱ (residuePieces 𝒜)) 0 :=
    isHomogeneous_tensorProduct_map 𝒜 he_hom (isHomogeneous_zero_iff.mpr fun _ _ hx ↦ hx)
  have het_symm := isHomogeneous_linearEquiv_symm het_hom
  rw [(submodule_eq_bot_iff_of_linearEquiv (homogeneousPieceLinearEquiv e he_hom he_symm u)).symm,
    freePieces_eq_bot_iff_tensorPieces_residue_eq_bot 𝒜 g u]
  exact forall₂_congr fun h _ ↦
    submodule_eq_bot_iff_of_linearEquiv (homogeneousPieceLinearEquiv et het_hom het_symm h)
end NakayamaAndResidueTensor

/-! ### Minimal Spanning Families and Projective BDF Modules -/

section MinimalSpanningAndProjective
universe v uk uΓ uR

/-- A family `x : I → M` is minimal `R`-spanning if `x` spans `M` and no proper subfamily does. -/
def IsMinimalRSpanning (R : Type*) [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    {I : Type*} (x : I → M) : Prop :=
  Submodule.span R (Set.range x) = ⊤ ∧ ∀ J : Set I, J ⊂ Set.univ → Submodule.span R (x '' J) ≠ ⊤
theorem isMinimalRSpanning_def (R : Type*) [Semiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] {I : Type*} (x : I → M) :
    IsMinimalRSpanning R x = (Submodule.span R (Set.range x) = ⊤ ∧
      ∀ J : Set I, J ⊂ Set.univ → Submodule.span R (x '' J) ≠ ⊤) := by rfl
@[simp] theorem isMinimalRSpanning_iff {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] {I : Type*} {x : I → M} :
    IsMinimalRSpanning R x ↔ Submodule.span R (Set.range x) = ⊤ ∧
      ∀ J : Set I, J ⊂ Set.univ → Submodule.span R (x '' J) ≠ ⊤ := by rfl

variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R}
  [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

/-- `k`-linear independence in `M ⧸ (R_+ • ⊤)` implies `ker (freeLift R g x) ≤ R_+ • ⊤`. -/
theorem ker_freeLift_le_maximalGradedIdeal_smul_of_linearIndependent {M : Type*} [AddCommGroup M]
    [Module R M] [Module k M] [IsScalarTower k R M] {I : Type*} {x : I → M} {g : I → Γ}
    (hli : LinearIndependent k fun i : I ↦
      (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ (x i)) :
    LinearMap.ker (freeLift R g x) ≤
      maximalGradedIdeal 𝒜 • (⊤ : Submodule R (FreeBDFCarrier R g)) := fun z hz ↦ by
  have hz0 := LinearMap.mem_ker.mp hz; rw [freeLift_apply] at hz0
  let s := ((freeBasis R g).repr z).support
  have hq0 : ∑ i ∈ s, degreeZeroAlgHom 𝒜 (z i).val •
      (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ (x i) = 0 := by
    have h1 := congrArg (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ hz0
    rw [map_sum, map_zero] at h1
    exact (Finset.sum_congr rfl fun i _ ↦
      (mk_maximalGradedIdeal_smul_top 𝒜 (z i).val (x i)).symm).trans h1
  have hcoeff := linearIndependent_iff'.mp hli s (fun i ↦ degreeZeroAlgHom 𝒜 (z i).val) hq0
  rw [← (freeBasis R g).linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_mem fun i hi ↦ ?_; rw [freeBasis_repr_apply]
  exact Submodule.smul_mem_smul
    ((mem_maximalGradedIdeal_iff_degreeZeroAlgHom 𝒜).mpr (hcoeff i hi)) Submodule.mem_top

section Prop14WithBDF
variable {M : Type*} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  {ℳ : Γ → Submodule k M} [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] [IsBDFGraded 𝒜 ℳ]

/-- For homogeneous `(x_i)_{i ∈ I}` in BDF `M`, the residue images `k`-span `M ⧸ (R_+ • ⊤)` iff
`(x_i)_{i ∈ I}` `R`-spans `M`. -/
theorem span_quotient_eq_top_iff_span_eq_top {I : Type*} {x : I → M} {g : I → Γ}
    (hmem : ∀ i : I, x i ∈ ℳ (g i)) :
    Submodule.span k (Set.range fun i : I ↦
      (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ (x i)) = ⊤ ↔
      Submodule.span R (Set.range x) = ⊤ := by
  let q := (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ
  constructor
  · intro hkspan
    let S : Submodule R M := Submodule.span R (Set.range x)
    have hS : IsGradedSubmodule ℳ S :=
      isGradedSubmodule_span 𝒜 ℳ (Set.range x) (by rintro _ ⟨i, rfl⟩; exact ⟨g i, hmem i⟩)
    let 𝒩' := quotientPieces ℳ S hS
    have hle_map : Submodule.span k (Set.range fun i : I ↦ q (x i)) ≤
        (S.restrictScalars k).map (q.restrictScalars k) :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨x i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩)
    have hC_smul : maximalGradedIdeal 𝒜 • (⊤ : Submodule R (M ⧸ S)) = ⊤ := by
      refine eq_top_iff.mpr fun c _ ↦ Submodule.Quotient.induction_on S c fun m ↦ ?_
      rcases hle_map (hkspan.symm ▸ Submodule.mem_top) with ⟨s, hs, hqs⟩
      have hms : m - s ∈ maximalGradedIdeal 𝒜 • (⊤ : Submodule R M) := by
        rw [← Submodule.ker_mkQ (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)), LinearMap.mem_ker,
          map_sub, sub_eq_zero]; exact hqs.symm
      have hcomap : maximalGradedIdeal 𝒜 • (⊤ : Submodule R M) ≤
          (maximalGradedIdeal 𝒜 • (⊤ : Submodule R (M ⧸ S))).comap S.mkQ :=
        Submodule.smul_le.mpr fun r hr u _ ↦ by
          change S.mkQ (r • u) ∈ maximalGradedIdeal 𝒜 • (⊤ : Submodule R (M ⧸ S))
          rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
      have hs0 : S.mkQ s = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hs
      change S.mkQ m ∈ maximalGradedIdeal 𝒜 • (⊤ : Submodule R (M ⧸ S))
      rw [show S.mkQ m = S.mkQ (m - s) by rw [map_sub, hs0, sub_zero]]; exact hcomap hms
    have hsub := eq_bot_of_maximalGradedIdeal_smul_eq (𝒜 := 𝒜) (ℳ := 𝒩') hC_smul
    exact eq_top_iff.mpr fun m _ ↦ (Submodule.Quotient.mk_eq_zero S).mp (hsub.elim _ 0)
  · intro hspan
    refine eq_top_iff.mpr fun y _ ↦
      Submodule.Quotient.induction_on (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)) y fun m ↦ ?_
    refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span ⟨i, rfl⟩)
      (by simp) (fun a b _ _ ha hb ↦ by simpa only [Submodule.Quotient.mk_add] using add_mem ha hb)
      (fun r a _ ha ↦ ?_) (hspan.symm ▸ Submodule.mem_top : m ∈ Submodule.span R (Set.range x))
    rw [mk_maximalGradedIdeal_smul_top]; exact Submodule.smul_mem _ (degreeZeroAlgHom 𝒜 r) ha

theorem span_quotient_and_range_freeLift_iff {I : Type*} {x : I → M} {g : I → Γ}
    (hx : IsBDFElementFamily 𝒜 ℳ x g) :
    (Submodule.span k (Set.range fun i : I ↦
        (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ (x i)) = ⊤ ↔
      Submodule.span R (Set.range x) = ⊤) ∧
      (Submodule.span R (Set.range x) = ⊤ ↔ LinearMap.range (freeLift R g x) = ⊤) :=
  ⟨span_quotient_eq_top_iff_span_eq_top (𝒜 := 𝒜) hx.mem_piece, by rw [range_freeLift]⟩

/-- Equivalence between `k`-basis of `M ⧸ (R_+ • ⊤)` and `IsMinimalRSpanning R x`. -/
theorem isMinimalRSpanning_iff_basis_quotient_of_mem_piece {I : Type*} {x : I → M} {g : I → Γ}
    (hmem : ∀ i : I, x i ∈ ℳ (g i)) :
    IsMinimalRSpanning R x ↔
      LinearIndependent k (fun i : I ↦ (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ (x i)) ∧
        Submodule.span k (Set.range fun i : I ↦
          (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ (x i)) = ⊤ := by
  classical
  let q := (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ
  let v : I → M ⧸ (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)) := fun i ↦ q (x i)
  constructor
  · rintro ⟨hspan, hmin⟩
    have hkspan := (span_quotient_eq_top_iff_span_eq_top (𝒜 := 𝒜) hmem).mpr hspan
    refine ⟨?_, hkspan⟩; by_contra hnot_li; rw [linearIndependent_iff] at hnot_li
    push Not at hnot_li; rcases hnot_li with ⟨f, hf0, hf_ne⟩
    obtain ⟨i₀, hi₀_mem⟩ := Finsupp.support_nonempty_iff.mpr hf_ne
    have hfi₀ : f i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀_mem
    let J : Set I := {i₀}ᶜ
    have hJ_ssub : J ⊂ Set.univ := ⟨Set.subset_univ _, fun h ↦ (h (Set.mem_univ i₀)) rfl⟩
    have hvi₀ : v i₀ ∈ Submodule.span k (Set.range fun j : J ↦ v j.1) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.add_sum_erase _ _ hi₀_mem] at hf0
      have hv_eq : v i₀ = (f i₀)⁻¹ • (-∑ i ∈ f.support.erase i₀, f i • v i) := by
        rw [← eq_neg_of_add_eq_zero_left hf0, inv_smul_smul₀ hfi₀]
      rw [hv_eq, smul_neg, Finset.smul_sum]
      exact neg_mem (sum_mem fun i hi ↦ Submodule.smul_mem _ (f i₀)⁻¹ (Submodule.smul_mem _ (f i)
        (Submodule.subset_span ⟨⟨i, Finset.ne_of_mem_erase hi⟩, rfl⟩)))
    have hkspanJ : Submodule.span k (Set.range fun j : J ↦ v j.1) = ⊤ := by
      rw [← top_le_iff, ← hkspan, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      by_cases hii₀ : i = i₀
      · exact hii₀ ▸ hvi₀
      · exact Submodule.subset_span ⟨⟨i, hii₀⟩, rfl⟩
    exact hmin J hJ_ssub (by
      rw [Set.image_eq_range]
      exact (span_quotient_eq_top_iff_span_eq_top (𝒜 := 𝒜)
        (g := fun j : J ↦ g j.1) (fun j ↦ hmem j.1)).mp hkspanJ)
  · rintro ⟨hli, hkspan⟩
    refine ⟨(span_quotient_eq_top_iff_span_eq_top (𝒜 := 𝒜) hmem).mp hkspan,
      fun J hJ_ssub hspanJ ↦ ?_⟩
    have ⟨i₀, hi₀J⟩ : ∃ i₀, i₀ ∉ J := by
      by_contra hall; push Not at hall; exact hJ_ssub.ne (Set.eq_univ_of_forall hall)
    rw [Set.image_eq_range] at hspanJ
    have hkspanJ := (span_quotient_eq_top_iff_span_eq_top (𝒜 := 𝒜) (g := fun j : J ↦ g j.1)
      (fun j ↦ hmem j.1)).mpr hspanJ
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hkspanJ.symm ▸ Submodule.mem_top : v i₀ ∈ Submodule.span k (Set.range fun j : J ↦ v j.1))
    let f : I →₀ k := Finsupp.single i₀ 1 - c.mapDomain Subtype.val
    have hf_comb : Finsupp.linearCombination k v f = 0 := by
      rw [map_sub, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_mapDomain,
        Finsupp.linearCombination_apply, sub_eq_zero]
      exact hc.symm
    have hf_eq := linearIndependent_iff.mp hli f hf_comb
    have hmap0 : (c.mapDomain Subtype.val) i₀ = 0 :=
      Finsupp.mapDomain_of_notMem_range c i₀ (by rintro ⟨j, hji⟩; exact hi₀J (hji ▸ j.2))
    exact (@one_ne_zero k _ _) (by simpa [f, hmap0] using congrArg (fun u : I →₀ k ↦ u i₀) hf_eq)

/-- Equivalence between `IsMinimalRSpanning R x` and `span R (range x) = ⊤ ∧ ker φ ≤ R_+ • ⊤`. -/
theorem isMinimalRSpanning_iff_span_and_ker_freeLift_le_of_mem_piece {I : Type*} {x : I → M}
    {g : I → Γ} (hmem : ∀ i : I, x i ∈ ℳ (g i)) :
    IsMinimalRSpanning R x ↔ Submodule.span R (Set.range x) = ⊤ ∧
      LinearMap.ker (freeLift R g x) ≤
        maximalGradedIdeal 𝒜 • (⊤ : Submodule R (FreeBDFCarrier R g)) := by
  classical
  let q := (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ
  rw [isMinimalRSpanning_iff_basis_quotient_of_mem_piece (𝒜 := 𝒜) hmem]
  refine ⟨fun ⟨hli, hkspan⟩ ↦ ⟨(span_quotient_eq_top_iff_span_eq_top (𝒜 := 𝒜) hmem).mp hkspan,
    ker_freeLift_le_maximalGradedIdeal_smul_of_linearIndependent hli⟩, fun ⟨hspan, hker⟩ ↦ ?_⟩
  refine ⟨linearIndependent_iff.mpr fun f hf0 ↦ ?_,
    (span_quotient_eq_top_iff_span_eq_top (𝒜 := 𝒜) hmem).mpr hspan⟩
  let z₀ : FreeBDFCarrier R g := ∑ i ∈ f.support, algebraMap k R (f i) • freeBasis R g i
  have hqz₀ : q (freeLift R g x z₀) = 0 := by
    rw [map_sum, map_sum, Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_smul, freeLift_freeBasis, algebraMap_smul]]
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hf0; exact hf0
  have hz₀_img : freeLift R g x z₀ ∈ maximalGradedIdeal 𝒜 • (⊤ : Submodule R M) := by
    rwa [← Submodule.ker_mkQ (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)), LinearMap.mem_ker]
  have hsurj : Function.Surjective (freeLift R g x) := surjective_freeLift_iff.mpr hspan
  have hsmul_map : maximalGradedIdeal 𝒜 • (⊤ : Submodule R M) ≤
      (maximalGradedIdeal 𝒜 • (⊤ : Submodule R (FreeBDFCarrier R g))).map (freeLift R g x) :=
    Submodule.smul_le.mpr fun r hr m _ ↦ by
      obtain ⟨u, rfl⟩ := hsurj m
      exact ⟨r • u, Submodule.smul_mem_smul hr Submodule.mem_top, map_smul _ r u⟩
  rcases hsmul_map hz₀_img with ⟨w, hw_mem, hw_eq⟩
  have hz₀_sub : z₀ - w ∈ LinearMap.ker (freeLift R g x) := by
    rw [LinearMap.mem_ker, map_sub, hw_eq, sub_self]
  have hz₀_mem : z₀ ∈ maximalGradedIdeal 𝒜 • (⊤ : Submodule R (FreeBDFCarrier R g)) := by
    simpa using add_mem (hker hz₀_sub) hw_mem
  ext i₀; rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hi₀ : i₀ ∈ f.support
  · let ev : FreeBDFCarrier R g →ₗ[R] R := (Finsupp.lapply i₀).comp (freeCoordEquiv R g).toLinearMap
    have hev_le : maximalGradedIdeal 𝒜 • (⊤ : Submodule R (FreeBDFCarrier R g)) ≤
        Submodule.comap ev (maximalGradedIdeal 𝒜) := Submodule.smul_le.mpr fun r hr u _ ↦ by
      change ev (r • u) ∈ maximalGradedIdeal 𝒜
      rw [map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr
    have hev_z₀ : ev z₀ = algebraMap k R (f i₀) := by
      rw [map_sum ev _ f.support]
      have hterm : ∀ i ∈ f.support, ev (algebraMap k R (f i) • freeBasis R g i) =
          if i = i₀ then algebraMap k R (f i₀) else 0 := fun i _ ↦ by
        simp only [ev, LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe,
          freeCoordEquiv_apply, DirectSum.smul_apply, GradedShift.val_smul, smul_eq_mul]
        by_cases hii₀ : i = i₀
        · subst hii₀; simp [val_freeBasis_self]
        · simp [hii₀, val_freeBasis_of_ne R g hii₀]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' f.support i₀,
        ite_eq_left_iff.mpr fun h ↦ absurd hi₀ h]
    have hmem_max : algebraMap k R (f i₀) ∈ maximalGradedIdeal 𝒜 :=
      hev_z₀ ▸ Submodule.mem_comap.mp (hev_le hz₀_mem)
    simpa [degreeZeroAlgHom_algebraMap] using
      (mem_maximalGradedIdeal_iff_degreeZeroAlgHom 𝒜).mp hmem_max
  · exact Finsupp.notMem_support_iff.mp hi₀

/-- Three-way characterization of minimal BDF `R`-spanning families. -/
theorem minimalRSpanning_tfae_equiv {I : Type*} {x : I → M} {g : I → Γ}
    (hx : IsBDFElementFamily 𝒜 ℳ x g) :
    ((LinearIndependent k (fun i : I ↦ (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ (x i)) ∧
        Submodule.span k (Set.range fun i : I ↦
          (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ (x i)) = ⊤) ↔
      IsMinimalRSpanning R x) ∧
      (IsMinimalRSpanning R x ↔ Submodule.span R (Set.range x) = ⊤ ∧
        LinearMap.ker (freeLift R g x) ≤
          maximalGradedIdeal 𝒜 • (⊤ : Submodule R (FreeBDFCarrier R g))) :=
  ⟨(isMinimalRSpanning_iff_basis_quotient_of_mem_piece (𝒜 := 𝒜) hx.mem_piece).symm,
    isMinimalRSpanning_iff_span_and_ker_freeLift_le_of_mem_piece (𝒜 := 𝒜) hx.mem_piece⟩
end Prop14WithBDF

/-- Every BDF `Γ`-graded `R`-module `(M, ℳ)` admits a minimal `R`-spanning BDF element family. -/
theorem exists_bdfElementFamily_isMinimalRSpanning (M : Type v) [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] [IsBDFGraded 𝒜 ℳ] :
    ∃ (I : Type v) (x : I → M) (g : I → Γ),
      IsBDFElementFamily 𝒜 ℳ x g ∧ IsMinimalRSpanning R x := by
  classical
  let N : Submodule R M := maximalGradedIdeal 𝒜 • ⊤
  have hN := isGradedSubmodule_ideal_smul_top 𝒜 ℳ (isHomogeneous_maximalGradedIdeal 𝒜)
  let 𝒩' := quotientPieces ℳ N hN
  let Idx : Γ → Type v := fun h ↦ Module.Basis.ofVectorSpaceIndex k (𝒩' h)
  let B : ∀ h : Γ, Module.Basis (Idx h) k (𝒩' h) := fun h ↦ Module.Basis.ofVectorSpace k (𝒩' h)
  have hI : DirectSum.IsInternal 𝒩' := DirectSum.Decomposition.isInternal 𝒩'
  let cb : Module.Basis (Σ h : Γ, Idx h) k (M ⧸ N) := hI.collectedBasis B
  choose x₀ hx₀_mem hx₀_mk using fun p : Σ h : Γ, Idx h ↦
    (mem_quotientPieces_iff ℳ N hN).mp (hI.collectedBasis_mem B p)
  let g₀ : (Σ h : Γ, Idx h) → Γ := Sigma.fst
  have hrange_sub : Set.range g₀ ⊆ gradedSupport 𝒩' := by
    rintro _ ⟨p, rfl⟩
    exact mem_gradedSupport_of_mem_ne_zero (hI.collectedBasis_mem B p) (cb.ne_zero p)
  have hbdf₀ : IsBDFFamily (imageMonoid 𝒜) g₀ :=
    { downwardFinite := (IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := 𝒩')).mono hrange_sub
      finitelyBoundedBelow := (IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := 𝒩')).mono hrange_sub
      finite_fiber := fun u ↦ by
        have : Module.Finite k (𝒩' u) :=
          isFiniteDimGraded_iff.mp (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := 𝒩')) u
        have : Finite (Idx u) := Module.Finite.finite_basis (B u)
        refine (Set.finite_univ.image fun v : Idx u ↦ (⟨u, v⟩ : Σ h : Γ, Idx h)).subset ?_
        rintro ⟨h, v⟩ (rfl : h = u); exact ⟨v, Set.mem_univ v, rfl⟩ }
  have hx₀_fam : IsBDFElementFamily 𝒜 ℳ x₀ g₀ :=
    ⟨fun p hp0 ↦ cb.ne_zero p (by rw [← hx₀_mk p, hp0, Submodule.Quotient.mk_zero]), hx₀_mem, hbdf₀⟩
  let I : Type v := Set.range cb
  let e : (Σ h : Γ, Idx h) ≃ I := Equiv.ofInjective cb cb.injective
  refine ⟨I, x₀ ∘ e.symm, g₀ ∘ e.symm, (IsBDFElementFamily.equiv e.symm).mpr hx₀_fam,
    (isMinimalRSpanning_iff_basis_quotient_of_mem_piece (𝒜 := 𝒜)
      (fun i ↦ hx₀_mem (e.symm i))).mpr ?_⟩
  have hqx : (fun i : I ↦ (maximalGradedIdeal 𝒜 • (⊤ : Submodule R M)).mkQ (x₀ (e.symm i))) =
      cb ∘ e.symm := funext fun i ↦ hx₀_mk (e.symm i)
  rw [hqx, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  exact ⟨cb.linearIndependent.comp e.symm e.symm.injective, cb.span_eq⟩

/-- Every `R`-projective BDF `Γ`-graded `R`-module `(P, ℳ)` is graded-isomorphic to
`⨁_{i ∈ I} R(-g_i)` for a BDF family `g : I → Γ`. -/
theorem exists_freeBDFCarrier_equiv_of_projective (P : Type v) [AddCommGroup P] [Module R P]
    [Module k P] [IsScalarTower k R P] [Module.Projective R P] (ℳ : Γ → Submodule k P)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] [IsBDFGraded 𝒜 ℳ] :
    ∃ (I : Type v) (g : I → Γ), IsBDFFamily (imageMonoid 𝒜) g ∧
      ∃ e : FreeBDFCarrier R g ≃ₗ[R] P, ∀ (u : Γ) (z : FreeBDFCarrier R g),
        z ∈ freePieces 𝒜 g u ↔ e z ∈ ℳ u := by
  obtain ⟨I, x, g, hx, hmin⟩ := exists_bdfElementFamily_isMinimalRSpanning (𝒜 := 𝒜) P ℳ
  let φ := freeLift R g x
  have hφ_hom : TauCeti.LinearMap.IsHomogeneous φ (freePieces 𝒜 g) ℳ 0 :=
    isHomogeneous_freeLift 𝒜 hx.mem_piece
  rcases (isMinimalRSpanning_iff_span_and_ker_freeLift_le_of_mem_piece (𝒜 := 𝒜) hx.mem_piece).mp
    hmin with ⟨hspan, hker_le⟩
  have hrange : LinearMap.range φ = ⊤ := (range_freeLift R g x).trans hspan
  obtain ⟨σ, hφσ⟩ := φ.exists_rightInverse_of_surjective hrange
  let K := LinearMap.ker φ; let P' := LinearMap.range σ
  have hsup : K ⊔ P' = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    have hzK : z - σ (φ z) ∈ K := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hφσ, LinearMap.id_apply, sub_self]
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hzK (LinearMap.mem_range_self σ (φ z))
  have hinf : K ⊓ P' = ⊥ := eq_bot_iff.mpr fun w ⟨hwK, p, hσp⟩ ↦ by
    have hp0 : p = 0 := by
      calc p = (φ ∘ₗ σ) p := by rw [hφσ, LinearMap.id_apply]
        _ = φ w := by rw [LinearMap.comp_apply, hσp]
        _ = 0 := hwK
    rw [← hσp, hp0, map_zero]; exact Submodule.zero_mem ⊥
  have hK_le : K ≤ maximalGradedIdeal 𝒜 • K := fun z hzK ↦ by
    have hz_sup : z ∈ (maximalGradedIdeal 𝒜 • K) ⊔ (maximalGradedIdeal 𝒜 • P') := by
      rw [← Submodule.smul_sup, hsup]; exact hker_le hzK
    rcases Submodule.mem_sup.mp hz_sup with ⟨y, hy, w, hw, rfl⟩
    have hwK : w ∈ K := by simpa using sub_mem hzK (Submodule.smul_le_right hy)
    have hw0 : w = 0 := (Submodule.mem_bot R).mp
      (hinf ▸ (⟨hwK, Submodule.smul_le_right hw⟩ : w ∈ K ⊓ P'))
    simpa [hw0] using hy
  have _ : IsBDFGraded 𝒜 (freePieces 𝒜 g) := isBDFGraded_freePieces hx.bdf_deg
  have hK_bot : K = ⊥ :=
    eq_bot_of_le_maximalGradedIdeal_smul (𝒜 := 𝒜) (isGradedSubmodule_ker hφ_hom) hK_le
  let e := LinearEquiv.ofBijective φ
    ⟨LinearMap.ker_eq_bot.mp hK_bot, LinearMap.range_eq_top.mp hrange⟩
  have he_hom : TauCeti.LinearMap.IsHomogeneous e.toLinearMap (freePieces 𝒜 g) ℳ 0 := hφ_hom
  have he_symm := isHomogeneous_linearEquiv_symm he_hom
  exact ⟨I, g, hx.bdf_deg, e, fun u z ↦ ⟨fun hz ↦ (isHomogeneous_zero_iff.mp he_hom) u z hz,
    fun hez ↦ by simpa using (isHomogeneous_zero_iff.mp he_symm) u (e z) hez⟩⟩

/-- Every `R`-free BDF `Γ`-graded `R`-module is graded-isomorphic to `⨁_{i ∈ I} R(-g_i)`. -/
theorem exists_freeBDFCarrier_equiv_of_free (F : Type v) [AddCommGroup F] [Module R F]
    [Module k F] [IsScalarTower k R F] [Module.Free R F] (ℱ : Γ → Submodule k F)
    [DirectSum.Decomposition ℱ] [SetLike.GradedSMul 𝒜 ℱ] [IsBDFGraded 𝒜 ℱ] :
    ∃ (I : Type v) (g : I → Γ), IsBDFFamily (imageMonoid 𝒜) g ∧
      ∃ e : FreeBDFCarrier R g ≃ₗ[R] F, ∀ (u : Γ) (z : FreeBDFCarrier R g),
        z ∈ freePieces 𝒜 g u ↔ e z ∈ ℱ u :=
  exists_freeBDFCarrier_equiv_of_projective (𝒜 := 𝒜) F ℱ

/-- Every `R`-projective object of `BDFModuleCat.{v} 𝒜` is categorically projective. -/
theorem BDFModuleCat.projective_of_moduleProjective (P : BDFModuleCat.{v} 𝒜)
    [Module.Projective R P] : CategoryTheory.Projective P := by
  obtain ⟨I, g, _, e, he⟩ := exists_freeBDFCarrier_equiv_of_projective (𝒜 := 𝒜) P P.piece
  let b : Module.Basis I R P := (freeBasis R g).map e
  have hb_mem : ∀ i : I, b i ∈ P.piece (g i) :=
    fun i ↦ (he (g i) (freeBasis R g i)).mp (freeBasis_mem_freePieces 𝒜 g i)
  refine ⟨fun {X Y} φ f _ ↦ ?_⟩
  have hf_surj : Function.Surjective f.hom := (BDFModuleCat.epi_iff_surjective f).mp inferInstance
  choose x hx_mem hx_eq using fun i : I ↦
    exists_mem_piece_of_mem_range (φ := f.hom) f.isHomogeneous
      (hf_surj (φ.hom (b i))) (BDFModuleCat.map_mem φ (hb_mem i))
  let ψ_lin : P →ₗ[R] X := b.constr R x
  have hψ_comp : ψ_lin ∘ₗ e.toLinearMap = freeLift R g x := (freeBasis R g).ext fun i ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← Module.Basis.map_apply (freeBasis R g) e i,
      show (freeBasis R g).map e i = b i from rfl, b.constr_basis, freeLift_freeBasis]
  have hψ_hom : TauCeti.LinearMap.IsHomogeneous ψ_lin P.piece X.piece 0 :=
    isHomogeneous_zero_iff.mpr fun u p hp ↦ by
      have hz : e.symm p ∈ freePieces 𝒜 g u := (he u (e.symm p)).mpr (by simpa using hp)
      have hmap := (isHomogeneous_zero_iff.mp (isHomogeneous_freeLift 𝒜 hx_mem)) u (e.symm p) hz
      have hval : freeLift R g x (e.symm p) = ψ_lin p := by
        rw [← hψ_comp, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
      exact hval ▸ hmap
  refine ⟨BDFModuleCat.ofHom ψ_lin hψ_hom, BDFModuleCat.hom_ext <| b.ext fun i ↦ ?_⟩
  change f.hom (ψ_lin (b i)) = φ.hom (b i); rw [b.constr_basis, hx_eq i]

/-- On `CanonicalBDFModuleCat 𝒜`, categorical projectivity coincides with `R`-projectivity. -/
theorem BDFModuleCat.projective_iff_moduleProjective (P : CanonicalBDFModuleCat 𝒜) :
    CategoryTheory.Projective P ↔ Module.Projective R P := by
  refine ⟨fun hproj ↦ ?_, fun _ ↦ BDFModuleCat.projective_of_moduleProjective P⟩
  obtain ⟨I, x, g, hx, hmin⟩ := exists_bdfElementFamily_isMinimalRSpanning (𝒜 := 𝒜) P P.piece
  let F : CanonicalBDFModuleCat 𝒜 := BDFModuleCat.canonicalFreeObj g hx.bdf_deg
  let uEquiv : F ≃ₗ[R] FreeBDFCarrier R g := ULift.moduleEquiv
  let π_lin : F →ₗ[R] P := (freeLift R g x).comp uEquiv.toLinearMap
  have hπ_hom : TauCeti.LinearMap.IsHomogeneous π_lin F.piece P.piece 0 :=
    isHomogeneous_zero_iff.mpr fun u z hz ↦
      (isHomogeneous_zero_iff.mp (isHomogeneous_freeLift 𝒜 hx.mem_piece)) u z.down
        ((mem_uliftPieces_iff _).mp hz)
  let π : F ⟶ P := BDFModuleCat.ofHom π_lin hπ_hom
  have _ : Epi π := (BDFModuleCat.epi_iff_surjective π).mpr
    ((surjective_freeLift_iff.mpr hmin.1).comp uEquiv.surjective)
  obtain ⟨s, hs⟩ := @CategoryTheory.Projective.factors _ _ P hproj _ _ (𝟙 P) π _
  have _ : Module.Projective R F := Module.Projective.of_basis ((freeBasis R g).map uEquiv.symm)
  exact Module.Projective.of_split s.hom π.hom
    (by rw [← BDFModuleCat.hom_comp, hs, BDFModuleCat.hom_id])
end MinimalSpanningAndProjective

/-! ### Minimal BDF Free Resolutions -/

section MinimalFreeResolutions
universe v uk uΓ uR

private theorem le_comap_ideal_smul_top {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (J : Ideal R) (f : A →ₗ[R] B) :
    J • (⊤ : Submodule R A) ≤ (J • (⊤ : Submodule R B)).comap f :=
  Submodule.smul_le.mpr fun r hr u _ ↦ by
    change f (r • u) ∈ J • (⊤ : Submodule R B)
    rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top

variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

/-- An object `M` of `BDFModuleCat.{v} 𝒜` is BDF-free if it admits a homogeneous `R`-basis indexed
in `Type v` whose degrees form a BDF family. -/
def IsFreeBDF (M : BDFModuleCat.{v} 𝒜) : Prop :=
  ∃ (I : Type v) (b : Module.Basis I R M) (deg : I → Γ),
    IsBDFFamily (imageMonoid 𝒜) deg ∧ ∀ i : I, b i ∈ M.piece (deg i)
theorem isFreeBDF_def (M : BDFModuleCat.{v} 𝒜) :
    IsFreeBDF M = ∃ (I : Type v) (b : Module.Basis I R M) (deg : I → Γ),
      IsBDFFamily (imageMonoid 𝒜) deg ∧ ∀ i : I, b i ∈ M.piece (deg i) := by rfl
@[simp] theorem isFreeBDF_iff {M : BDFModuleCat.{v} 𝒜} :
    IsFreeBDF M ↔ ∃ (I : Type v) (b : Module.Basis I R M) (deg : I → Γ),
      IsBDFFamily (imageMonoid 𝒜) deg ∧ ∀ i : I, b i ∈ M.piece (deg i) := by rfl
theorem isFreeBDF_iff_moduleProjective [IsPDCFAlgebra 𝒜] (M : BDFModuleCat.{v} 𝒜) :
    IsFreeBDF M ↔ Module.Projective R M := by
  refine ⟨fun ⟨_, b, _, _, _⟩ ↦ Module.Projective.of_basis b, fun _ ↦ ?_⟩
  obtain ⟨I, g, hg, e, he⟩ := exists_freeBDFCarrier_equiv_of_projective (𝒜 := 𝒜) M M.piece
  exact ⟨I, (freeBasis R g).map e, g, hg,
    fun i ↦ (he (g i) (freeBasis R g i)).mp (freeBasis_mem_freePieces 𝒜 g i)⟩
theorem isFreeBDF_iff_moduleFree [IsPDCFAlgebra 𝒜] (M : BDFModuleCat.{v} 𝒜) :
    IsFreeBDF M ↔ Module.Free R M :=
  ⟨fun ⟨_, b, _, _, _⟩ ↦ Module.Free.of_basis b,
    fun _ ↦ (isFreeBDF_iff_moduleProjective M).mpr inferInstance⟩
theorem isFreeBDF_freeObj [IsPDCFAlgebra 𝒜] {I : Type v} (g : I → Γ)
    (hg : IsBDFFamily (imageMonoid 𝒜) g) : IsFreeBDF (BDFModuleCat.freeObj (𝒜 := 𝒜) g hg) :=
  (isFreeBDF_iff_moduleFree _).mpr inferInstance
theorem isFreeBDF_canonicalFreeObj [IsPDCFAlgebra 𝒜] {I : Type (max uk uΓ uR)} (g : I → Γ)
    (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    IsFreeBDF (BDFModuleCat.canonicalFreeObj (𝒜 := 𝒜) g hg) :=
  (isFreeBDF_iff_moduleFree _).mpr
    (Module.Free.of_basis ((freeBasis R g).map (ULift.moduleEquiv (R := R)).symm))

theorem piece_eq_bot_iff_tensorPieces_residue_eq_bot_of_isFreeBDF [IsDomain R] [IsPDCFAlgebra 𝒜]
    {F : BDFModuleCat.{v} 𝒜} (hF : IsFreeBDF F) (u : Γ) :
    F.piece u = ⊥ ↔
      ∀ h : Γ, coneLE (imageMonoid 𝒜) h u → tensorPieces 𝒜 F.piece (residuePieces 𝒜) h = ⊥ := by
  rcases hF with ⟨I, b, deg, _, hb⟩
  let e : FreeBDFCarrier R deg ≃ₗ[R] F := (freeBasis R deg).equiv b (Equiv.refl I)
  have he_eq : e.toLinearMap = freeLift R deg b := (freeBasis R deg).ext fun i ↦ by simp [e]
  have he_hom : TauCeti.LinearMap.IsHomogeneous e.toLinearMap (freePieces 𝒜 deg) F.piece 0 :=
    he_eq ▸ isHomogeneous_freeLift 𝒜 hb
  have he_symm := isHomogeneous_linearEquiv_symm he_hom
  exact eq_bot_iff_tensorPieces_residue_eq_bot_of_freeEquiv 𝒜 F.piece e
    (fun w z ↦ ⟨fun hz ↦ (isHomogeneous_zero_iff.mp he_hom) w z hz,
      fun hez ↦ by simpa using (isHomogeneous_zero_iff.mp he_symm) w (e z) hez⟩) u

/-- A BDF free resolution `... → F_2 → F_1 → F_0 → M → 0` of `M` in `BDFModuleCat.{v} 𝒜`. -/
structure BDFFreeResolution (M : BDFModuleCat.{v} 𝒜) where
  /-- Underlying chain complex `F_•` in `BDFModuleCat.{v} 𝒜`. -/
  complex : ChainComplex (BDFModuleCat.{v} 𝒜) ℕ
  /-- Augmentation morphism `F_0 ⟶ M`. -/
  aug : complex.X 0 ⟶ M
  /-- Every term `F_n` is BDF-free. -/
  isFree : ∀ n : ℕ, IsFreeBDF (complex.X n)
  /-- Surjectivity of `aug` at `M`. -/
  surjective_aug : Function.Surjective aug.hom
  /-- Exactness at `F_0`. -/
  exact_zero : Function.Exact (complex.d 1 0).hom aug.hom
  /-- Exactness at `F_{n + 1}` for every `n : ℕ`. -/
  exact_succ : ∀ n : ℕ, Function.Exact (complex.d (n + 2) (n + 1)).hom (complex.d (n + 1) n).hom

theorem BDFFreeResolution.d_one_zero_comp_aug {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : res.complex.d 1 0 ≫ res.aug = 0 :=
  BDFModuleCat.hom_ext <| LinearMap.ext fun x ↦ res.exact_zero.apply_apply_eq_zero x
theorem BDFFreeResolution.epi_aug {M : BDFModuleCat.{v} 𝒜} (res : BDFFreeResolution M) :
    Epi res.aug := (BDFModuleCat.epi_iff_surjective res.aug).mpr res.surjective_aug

/-- Augmentation short complex `F_1 ⟶ F_0 ⟶ M` of a BDF free resolution. -/
@[expose] def BDFFreeResolution.augShortComplex {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : ShortComplex (BDFModuleCat.{v} 𝒜) :=
  ShortComplex.mk (res.complex.d 1 0) res.aug res.d_one_zero_comp_aug

theorem BDFFreeResolution.augShortComplex_def {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) :
    res.augShortComplex =
      ShortComplex.mk (res.complex.d 1 0) res.aug res.d_one_zero_comp_aug := by rfl

@[simp] theorem BDFFreeResolution.augShortComplex_X₁ {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : res.augShortComplex.X₁ = res.complex.X 1 := rfl

@[simp] theorem BDFFreeResolution.augShortComplex_X₂ {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : res.augShortComplex.X₂ = res.complex.X 0 := rfl

@[simp] theorem BDFFreeResolution.augShortComplex_X₃ {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : res.augShortComplex.X₃ = M := rfl

@[simp] theorem BDFFreeResolution.augShortComplex_f {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : res.augShortComplex.f = res.complex.d 1 0 := rfl

@[simp] theorem BDFFreeResolution.augShortComplex_g {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : res.augShortComplex.g = res.aug := rfl

theorem BDFFreeResolution.exact_augShortComplex {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : res.augShortComplex.Exact :=
  (BDFModuleCat.exact_iff res.augShortComplex).mpr res.exact_zero
theorem BDFFreeResolution.exactAt_succ {M : BDFModuleCat.{v} 𝒜} (res : BDFFreeResolution M)
    (n : ℕ) : res.complex.ExactAt (n + 1) := by
  rw [res.complex.exactAt_iff' (n + 2) (n + 1) n
    (ChainComplex.prev ℕ (n + 1)) (ChainComplex.next_nat_succ n)]
  exact (BDFModuleCat.exact_iff _).mpr (res.exact_succ n)

/-- A BDF free resolution `res` is minimal if `im (d_{n + 1, n}) ≤ R_+ • F_n` for every `n : ℕ`. -/
def BDFFreeResolution.IsMinimal [IsPDCFAlgebra 𝒜] {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : Prop :=
  ∀ n : ℕ, LinearMap.range (res.complex.d (n + 1) n).hom ≤
    maximalGradedIdeal 𝒜 • (⊤ : Submodule R (res.complex.X n))
theorem BDFFreeResolution.isMinimal_def [IsPDCFAlgebra 𝒜] {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) :
    res.IsMinimal = ∀ n : ℕ, LinearMap.range (res.complex.d (n + 1) n).hom ≤
      maximalGradedIdeal 𝒜 • (⊤ : Submodule R (res.complex.X n)) := by rfl
@[simp] theorem BDFFreeResolution.isMinimal_iff [IsPDCFAlgebra 𝒜] {M : BDFModuleCat.{v} 𝒜}
    {res : BDFFreeResolution M} :
    res.IsMinimal ↔ ∀ n : ℕ, LinearMap.range (res.complex.d (n + 1) n).hom ≤
      maximalGradedIdeal 𝒜 • (⊤ : Submodule R (res.complex.X n)) := by rfl

private theorem forall_homogBasis_isMinimalRSpanning_iff_ker_le [IsPDCFAlgebra 𝒜]
    {F : BDFModuleCat.{v} 𝒜} (hF : IsFreeBDF F) {T : Type*} [AddCommGroup T] [Module R T]
    [Module k T] [IsScalarTower k R T] {ℳ' : Γ → Submodule k T} [DirectSum.Decomposition ℳ']
    [SetLike.GradedSMul 𝒜 ℳ'] [IsBDFGraded 𝒜 ℳ'] {φ : F →ₗ[R] T}
    (hφ : TauCeti.LinearMap.IsHomogeneous φ F.piece ℳ' 0) (hsurj : Function.Surjective φ) :
    (∀ (I : Type v) (b : Module.Basis I R F) (deg : I → Γ),
      (∀ i : I, b i ∈ F.piece (deg i)) → IsMinimalRSpanning R (fun i : I ↦ φ (b i))) ↔
      LinearMap.ker φ ≤ maximalGradedIdeal 𝒜 • (⊤ : Submodule R F) := by
  have hfixed : ∀ (I : Type v) (b : Module.Basis I R F) (deg : I → Γ),
      (∀ i : I, b i ∈ F.piece (deg i)) →
      (IsMinimalRSpanning R (fun i : I ↦ φ (b i)) ↔
        LinearMap.ker φ ≤ maximalGradedIdeal 𝒜 • (⊤ : Submodule R F)) := fun I b deg hb ↦ by
    let x : I → T := fun i ↦ φ (b i)
    have hx_mem : ∀ i : I, x i ∈ ℳ' (deg i) :=
      fun i ↦ (isHomogeneous_zero_iff.mp hφ) (deg i) (b i) (hb i)
    have hx_span : Submodule.span R (Set.range x) = ⊤ := by
      have hmap : (Submodule.span R (Set.range b)).map φ = Submodule.span R (Set.range x) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap, b.span_eq, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
    let e : FreeBDFCarrier R deg ≃ₗ[R] F := (freeBasis R deg).equiv b (Equiv.refl I)
    have hcomp : φ ∘ₗ e.toLinearMap = freeLift R deg x :=
      (freeBasis R deg).ext fun i ↦ by simp [e, x]
    have hker_iff : LinearMap.ker (freeLift R deg x) ≤
          maximalGradedIdeal 𝒜 • (⊤ : Submodule R (FreeBDFCarrier R deg)) ↔
        LinearMap.ker φ ≤ maximalGradedIdeal 𝒜 • (⊤ : Submodule R F) :=
      ⟨fun hle y hy ↦ by
        have he_ker : e.symm y ∈ LinearMap.ker (freeLift R deg x) := by
          rw [LinearMap.mem_ker, ← hcomp, LinearMap.comp_apply, LinearEquiv.coe_coe,
            e.apply_symm_apply]; exact hy
        simpa using le_comap_ideal_smul_top (maximalGradedIdeal 𝒜) e.toLinearMap (hle he_ker),
      fun hle z hz ↦ by
        have hcomp_z : (φ ∘ₗ e.toLinearMap) z = 0 := by rw [hcomp]; exact hz
        simpa using le_comap_ideal_smul_top (maximalGradedIdeal 𝒜) e.symm.toLinearMap
          (hle hcomp_z)⟩
    rw [isMinimalRSpanning_iff_span_and_ker_freeLift_le_of_mem_piece (𝒜 := 𝒜) hx_mem, hker_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx_span, h⟩⟩
  refine ⟨fun hall ↦ ?_, fun hle I b deg hb ↦ (hfixed I b deg hb).mpr hle⟩
  rcases hF with ⟨I₀, b₀, deg₀, _, hb₀⟩
  exact (hfixed I₀ b₀ deg₀ hb₀).mp (hall I₀ b₀ deg₀ hb₀)

/-- Three-way characterization of minimal BDF free resolutions. -/
theorem BDFFreeResolution.isMinimal_tfae_equiv [IsPDCFAlgebra 𝒜] {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) :
    (res.IsMinimal ↔
      ∀ n : ℕ, TensorProduct.map (res.complex.d (n + 1) n).hom
        (LinearMap.id : ResidueField 𝒜 →ₗ[R] ResidueField 𝒜) = 0) ∧
    (res.IsMinimal ↔
      (∀ (I : Type v) (b : Module.Basis I R (res.complex.X 0)) (deg : I → Γ),
        (∀ i : I, b i ∈ (res.complex.X 0).piece (deg i)) →
          IsMinimalRSpanning R (fun i : I ↦ res.aug.hom (b i))) ∧
      ∀ (n : ℕ) (I : Type v) (b : Module.Basis I R (res.complex.X (n + 1))) (deg : I → Γ),
        (∀ i : I, b i ∈ (res.complex.X (n + 1)).piece (deg i)) →
          IsMinimalRSpanning R
            (fun i : I ↦ (res.complex.d (n + 1) n).hom.rangeRestrict (b i))) := by
  refine ⟨forall_congr' fun n ↦ (tensorProduct_map_id_residueField_eq_zero_iff 𝒜 _).symm, ?_⟩
  have hzero_iff := forall_homogBasis_isMinimalRSpanning_iff_ker_le (res.isFree 0)
    res.aug.isHomogeneous res.surjective_aug
  rw [res.exact_zero.linearMap_ker_eq] at hzero_iff
  have hsucc_iff : ∀ n : ℕ,
      (∀ (I : Type v) (b : Module.Basis I R (res.complex.X (n + 1))) (deg : I → Γ),
        (∀ i : I, b i ∈ (res.complex.X (n + 1)).piece (deg i)) →
          IsMinimalRSpanning R
            (fun i : I ↦ (res.complex.d (n + 1) n).hom.rangeRestrict (b i))) ↔
      LinearMap.range (res.complex.d (n + 2) (n + 1)).hom ≤
        maximalGradedIdeal 𝒜 • (⊤ : Submodule R (res.complex.X (n + 1))) := fun n ↦ by
    let f := (res.complex.d (n + 1) n).hom
    have hIm := isGradedSubmodule_range (res.complex.d (n + 1) n).isHomogeneous
    have hf_hom : TauCeti.LinearMap.IsHomogeneous f.rangeRestrict (res.complex.X (n + 1)).piece
        (submodulePieces (res.complex.X n).piece (LinearMap.range f) hIm) 0 :=
      isHomogeneous_zero_iff.mpr fun u y hy ↦
        (mem_submodulePieces_iff _ _ hIm).mpr (BDFModuleCat.map_mem (res.complex.d (n + 1) n) hy)
    have h1 := forall_homogBasis_isMinimalRSpanning_iff_ker_le (res.isFree (n + 1))
      hf_hom f.surjective_rangeRestrict
    rwa [LinearMap.ker_rangeRestrict, (res.exact_succ n).linearMap_ker_eq] at h1
  rw [hzero_iff, forall_congr' hsucc_iff, BDFFreeResolution.isMinimal_iff]
  exact ⟨fun hall ↦ ⟨hall 0, fun n ↦ hall (n + 1)⟩, fun ⟨h0, hsucc⟩ n ↦ Nat.casesOn n h0 hsucc⟩

/-- Every object `M` in `BDFModuleCat.{max uR v} 𝒜` over a PDCF `Γ`-graded `k`-algebra admits a
minimal BDF free resolution. -/
theorem exists_isMinimal_bdfFreeResolution [IsPDCFAlgebra 𝒜] (M : BDFModuleCat.{max uR v} 𝒜) :
    ∃ res : BDFFreeResolution M, res.IsMinimal := by
  have hcover : ∀ N : BDFModuleCat.{max uR v} 𝒜,
      ∃ (F : BDFModuleCat.{max uR v} 𝒜) (π : F ⟶ N),
        IsFreeBDF F ∧ Function.Surjective π.hom ∧
          LinearMap.ker π.hom ≤ maximalGradedIdeal 𝒜 • (⊤ : Submodule R F) := fun N ↦ by
    obtain ⟨I, x, g, hx, hmin⟩ := exists_bdfElementFamily_isMinimalRSpanning (𝒜 := 𝒜) N N.piece
    let F : BDFModuleCat.{max uR v} 𝒜 := BDFModuleCat.freeObj g hx.bdf_deg
    let π : F ⟶ N := BDFModuleCat.ofHom (freeLift R g x) (isHomogeneous_freeLift 𝒜 hx.mem_piece)
    rcases (isMinimalRSpanning_iff_span_and_ker_freeLift_le_of_mem_piece (𝒜 := 𝒜) hx.mem_piece).mp
      hmin with ⟨hspan, hker⟩
    exact ⟨F, π, isFreeBDF_freeObj g hx.bdf_deg, surjective_freeLift_iff.mpr hspan, hker⟩
  choose coverF coverπ hcover_free hcover_surj hcover_ker using hcover
  have hrange_step : ∀ N : BDFModuleCat.{max uR v} 𝒜,
      (LinearMap.range (coverπ (BDFModuleCat.kernelObj (coverπ N)) ≫
        BDFModuleCat.kernelι (coverπ N)).hom : Submodule R (coverF N)) =
        LinearMap.ker (coverπ N).hom := fun N ↦ le_antisymm
    (by rintro _ ⟨y, rfl⟩; rw [BDFModuleCat.hom_comp, LinearMap.comp_apply,
          BDFModuleCat.hom_kernelι]; exact ((coverπ (BDFModuleCat.kernelObj (coverπ N))).hom y).2)
    (fun x hx ↦ by
      obtain ⟨y, hy⟩ := hcover_surj (BDFModuleCat.kernelObj (coverπ N)) ⟨x, hx⟩
      exact ⟨y, by rw [BDFModuleCat.hom_comp, LinearMap.comp_apply,
        BDFModuleCat.hom_kernelι, hy, Submodule.subtype_apply]⟩)
  have hker_step : ∀ N : BDFModuleCat.{max uR v} 𝒜,
      (LinearMap.ker (coverπ (BDFModuleCat.kernelObj (coverπ N)) ≫
        BDFModuleCat.kernelι (coverπ N)).hom :
        Submodule R (coverF (BDFModuleCat.kernelObj (coverπ N)))) =
        LinearMap.ker (coverπ (BDFModuleCat.kernelObj (coverπ N))).hom := fun N ↦ by
    ext y; rw [LinearMap.mem_ker, LinearMap.mem_ker, BDFModuleCat.hom_comp,
      LinearMap.comp_apply, BDFModuleCat.hom_kernelι, Submodule.subtype_apply,
      Submodule.coe_eq_zero]
  let syz : ℕ → BDFModuleCat.{max uR v} 𝒜 :=
    fun n ↦ Nat.rec M (fun _ S ↦ BDFModuleCat.kernelObj (coverπ S)) n
  let F : ℕ → BDFModuleCat.{max uR v} 𝒜 := fun n ↦ coverF (syz n)
  let diff : ∀ n : ℕ, F (n + 1) ⟶ F n :=
    fun n ↦ coverπ (syz (n + 1)) ≫ BDFModuleCat.kernelι (coverπ (syz n))
  have hsq : ∀ n : ℕ, diff (n + 1) ≫ diff n = 0 := fun n ↦ by
    dsimp only [diff]
    rw [Category.assoc, ← Category.assoc (BDFModuleCat.kernelι _),
      BDFModuleCat.kernelι_comp, Limits.zero_comp, Limits.comp_zero]
  let C := ChainComplex.of F diff hsq
  have hd : ∀ n : ℕ, C.d (n + 1) n = diff n := ChainComplex.of_d F diff
  let res : BDFFreeResolution M :=
    { complex := C, aug := coverπ M, isFree := fun n ↦ hcover_free (syz n)
      surjective_aug := hcover_surj M
      exact_zero := LinearMap.exact_iff.mpr (by rw [hd 0]; exact (hrange_step M).symm)
      exact_succ := fun n ↦ LinearMap.exact_iff.mpr (by
        rw [hd (n + 1), hd n]
        exact (hker_step (syz n)).trans (hrange_step (syz (n + 1))).symm) }
  refine ⟨res, fun n ↦ ?_⟩
  change LinearMap.range (C.d (n + 1) n).hom ≤ _
  rw [hd n]; exact (hrange_step (syz n)).le.trans (hcover_ker (syz n))

/-- Every object `M` in `CanonicalBDFModuleCat 𝒜` over a PDCF `Γ`-graded `k`-algebra admits a
minimal BDF free resolution. -/
theorem exists_isMinimal_bdfFreeResolution_canonical [IsPDCFAlgebra 𝒜]
    (M : CanonicalBDFModuleCat 𝒜) : ∃ res : BDFFreeResolution M, res.IsMinimal :=
  exists_isMinimal_bdfFreeResolution.{max uk uΓ, uk, uΓ, uR} M
end MinimalFreeResolutions

end Papers.arxiv_2304_06932
