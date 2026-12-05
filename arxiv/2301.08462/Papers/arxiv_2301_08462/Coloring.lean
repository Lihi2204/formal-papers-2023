module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Mo, "The structure of simply colored
   coalgebras", arXiv:2301.08462, https://arxiv.org/abs/2301.08462. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Coalgebra.LeftCoideal
public import PaperLib.Algebra.HopfAlgebra.BiGalois
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.DirectSum.Module
public import Papers.arxiv_2301_08462.SimplyColored
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

/-!
# Coloring of Simply Colored Coalgebras (Section 2.2.3)

First half of Section 2.2.3 ("How is simply colored coalgebra 'colored'?",
`main.tex` L611–644) of Yang Mo, *The structure of simply colored
coalgebras* (`arXiv:2301.08462`), formalized over an arbitrary commutative ring `R`.

## Source correspondence

- `main.tex` (Section 2.2.3, `arXiv:2301.08462`):
  - L614, L621: `leftDualAction`, `rightDualAction`, `leftDualAction_comp_rightDualAction`,
    `leftProj`, `rightProj`.
  - Def (L616–L618): `IsOrthogonalIdempotentFamily`, `IsOrthonormalIdempotentFamily`.
  - Lemma `\label{5}` (L622–L630): `IsOrthogonalIdempotentFamily.{leftProj_comp, rightProj_comp}`,
    `IsOrthonormalIdempotentFamily.{finsum_leftProj, finsum_rightProj,
    finsum_map_leftProj_rightProj_comul}`, `lTensor_leftProj_comp_comul`,
    `rTensor_rightProj_comp_comul`, `leftProj_comp_rightProj`.
  - L633: `setLikeDualBasis`, `isOrthonormalIdempotentFamily_setLikeDualBasis`,
    `CoalgebraRetraction.isOrthonormalIdempotentFamily_dualBasis`.
  - Prop `\label{4}` & Remark (L635–L643): `leftComodulePiece`, `rightComodulePiece`,
    `bicomoduleProj`, `bicomodulePiece`, `bicomodulePiece_eq_range_bicomoduleProj`,
    `isInternal_bicomodulePiece`, `bicomoduleDecompEquiv`, `bicomoduleOfBigraded`,
    `bicomodulePiece_ofBigraded`, `bicomoduleOfBigraded_bicomodulePiece_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08462

open scoped TensorProduct DirectSum
open WithConv

universe u v w x y

theorem isInternal_of_proj {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] {S : ι → Submodule R M} (P : ι → M →ₗ[R] M)
    (hmem : ∀ i m, P i m ∈ S i)
    (hdiag : ∀ i j, ∀ m ∈ S i, P j m = if i = j then m else 0)
    (hfin : ∀ m, (Function.support fun i ↦ P i m).Finite)
    (hsum : ∀ m, ∑ᶠ i, P i m = m) : DirectSum.IsInternal S := by
  refine ⟨fun x y hxy ↦ ?_, fun m ↦ ?_⟩
  · ext i
    have hproj := congrArg (P i) hxy
    have heval : ∀ z : ⨁ j, S j, P i (DirectSum.coeAddMonoidHom S z) = (z i : M) := fun z ↦ by
      induction z using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | of j a =>
          rw [DirectSum.coeAddMonoidHom_of, hdiag j i a.1 a.2]
          by_cases hji : j = i
          · subst hji; simp
          · simp only [hji, ↓reduceIte, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji),
              ZeroMemClass.coe_zero]
    rwa [heval x, heval y] at hproj
  · refine ⟨∑ i ∈ (hfin m).toFinset, DirectSum.of (fun j ↦ S j) i ⟨P i m, hmem i m⟩, ?_⟩
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    rw [← finsum_eq_sum _ (hfin m), hsum m]

theorem finsum_comp_prod {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F G : ι → M →ₗ[R] M)
    (hFfin : ∀ m, (Function.support fun i ↦ F i m).Finite) (hFsum : ∀ m, ∑ᶠ i, F i m = m)
    (hGfin : ∀ m, (Function.support fun j ↦ G j m).Finite) (hGsum : ∀ m, ∑ᶠ j, G j m = m)
    (m : M) :
    (Function.support fun p : ι × ι ↦ G p.2 (F p.1 m)).Finite ∧
      ∑ᶠ p : ι × ι, G p.2 (F p.1 m) = m := by
  classical
  let S₁ := (hFfin m).toFinset
  let S₂ : ι → Finset ι := fun i ↦ (hGfin (F i m)).toFinset
  let S : Finset (ι × ι) := S₁.biUnion fun i ↦ (S₂ i).image (i, ·)
  have hsub : (Function.support fun p : ι × ι ↦ G p.2 (F p.1 m)) ⊆ (S : Set (ι × ι)) :=
    fun ⟨i, j⟩ hp ↦ by
      simp only [S, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      have hi : F i m ≠ 0 := fun h0 ↦ hp (by simp [h0])
      exact ⟨i, by simpa [S₁] using hi, j, by simpa [S₂] using hp, rfl, rfl⟩
  refine ⟨S.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hdisj : Set.PairwiseDisjoint (S₁ : Set ι) (fun i ↦ (S₂ i).image (i, ·)) := by
    intro i₁ _ i₂ _ hne
    change Disjoint ((S₂ i₁).image (i₁, ·)) ((S₂ i₂).image (i₂, ·))
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
    exact hne (Prod.mk.inj heq).1.symm
  rw [Finset.sum_biUnion hdisj]
  have hinner : ∀ i ∈ S₁, ∑ p ∈ (S₂ i).image (i, ·), G p.2 (F p.1 m) = F i m := fun i _ ↦ by
    rw [Finset.sum_image (fun _ _ _ _ hab ↦ (Prod.mk.inj hab).2), ← finsum_eq_sum _ (hGfin _),
      hGsum]
  rw [Finset.sum_congr rfl hinner, ← finsum_eq_sum _ (hFfin m), hFsum]

/-! ### 1. Dual-algebra actions on comodules and coalgebras (`main.tex` L614, L621) -/

section DualActions

variable {R : Type u} {C : Type v} {D : Type x} {M : Type w}
variable [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [AddCommGroup D] [Module R D] [Coalgebra R D]
variable [AddCommGroup M] [Module R M]

/-- Left `C*`-action on a right `C`-comodule `M`: `f · m = (id ⊗ f)(ρ_r(m))` (`main.tex` L614). -/
noncomputable def leftDualAction [TauCeti.Comodule R C M] (f : TauCeti.ConvolutionDual R C) :
    M →ₗ[R] M :=
  TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := M) f

theorem leftDualAction_def [TauCeti.Comodule R C M] (f : TauCeti.ConvolutionDual R C) :
    leftDualAction (R := R) (C := C) (M := M) f =
      TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := M) f := (rfl)
@[simp] theorem leftDualAction_apply [TauCeti.Comodule R C M] (f : TauCeti.ConvolutionDual R C)
    (m : M) : leftDualAction (R := R) (C := C) (M := M) f m =
      LinearMap.tensorComponent f.ofConv (TauCeti.Comodule.coact (R := R) (C := C) m) :=
  TauCeti.Comodule.convolutionAction_apply (R := R) (C := C) (M := M) f m
@[simp] theorem leftDualAction_one [TauCeti.Comodule R C M] :
    leftDualAction (R := R) (C := C) (M := M) 1 = LinearMap.id :=
  map_one (TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := M))
@[simp] theorem leftDualAction_zero [TauCeti.Comodule R C M] :
    leftDualAction (R := R) (C := C) (M := M) 0 = 0 :=
  map_zero (TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := M))
theorem leftDualAction_mul [TauCeti.Comodule R C M] (f g : TauCeti.ConvolutionDual R C) :
    leftDualAction (R := R) (C := C) (M := M) (f * g) =
      leftDualAction (R := R) (C := C) (M := M) f ∘ₗ leftDualAction (R := R) (C := C) (M := M) g :=
  map_mul (TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := M)) f g

/-- Right `C*`-action on a left `C`-comodule `M`: `m · f = (f ⊗ id)(ρ_l(m))` (`main.tex` L614). -/
noncomputable def rightDualAction [Coalgebra.LeftComodule R C M]
    (f : TauCeti.ConvolutionDual R C) : M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap ∘ₗ f.ofConv.rTensor M ∘ₗ
    Coalgebra.LeftComodule.lcoact (R := R) (C := C) (M := M)

theorem rightDualAction_def [Coalgebra.LeftComodule R C M] (f : TauCeti.ConvolutionDual R C) :
    rightDualAction (R := R) (C := C) (M := M) f =
      (TensorProduct.lid R M).toLinearMap ∘ₗ f.ofConv.rTensor M ∘ₗ
        Coalgebra.LeftComodule.lcoact (R := R) (C := C) (M := M) := (rfl)
@[simp] theorem rightDualAction_apply [Coalgebra.LeftComodule R C M]
    (f : TauCeti.ConvolutionDual R C) (m : M) :
    rightDualAction (R := R) (C := C) (M := M) f m =
      TensorProduct.lid R M
        (f.ofConv.rTensor M (Coalgebra.LeftComodule.lcoact (R := R) (C := C) m)) := (rfl)
@[simp] theorem rightDualAction_one [Coalgebra.LeftComodule R C M] :
    rightDualAction (R := R) (C := C) (M := M) 1 = LinearMap.id := by
  ext m
  rw [rightDualAction_apply, LinearMap.ofConv_one_eq_counit,
    Coalgebra.LeftComodule.lid_rTensor_counit_lcoact, LinearMap.id_apply]
@[simp] theorem rightDualAction_zero [Coalgebra.LeftComodule R C M] :
    rightDualAction (R := R) (C := C) (M := M) 0 = 0 := by ext m; simp [rightDualAction_apply]
theorem rightDualAction_mul [Coalgebra.LeftComodule R C M] (f g : TauCeti.ConvolutionDual R C) :
    rightDualAction (R := R) (C := C) (M := M) (f * g) =
      rightDualAction (R := R) (C := C) (M := M) g ∘ₗ
        rightDualAction (R := R) (C := C) (M := M) f := by
  ext m; exact (Coalgebra.LeftComodule.lid_rTensor_lcoact_comp g f m).symm

/-- On any `(C, D)`-bicomodule `M`, the left `D*`-action and right `C*`-action commute. -/
theorem leftDualAction_comp_rightDualAction [Coalgebra.LeftComodule R C M]
    [TauCeti.Comodule R D M] [Coalgebra.Bicomodule R C D M]
    (f : TauCeti.ConvolutionDual R D) (g : TauCeti.ConvolutionDual R C) :
    leftDualAction (R := R) (C := D) (M := M) f ∘ₗ rightDualAction (R := R) (C := C) (M := M) g =
      rightDualAction (R := R) (C := C) (M := M) g ∘ₗ
        leftDualAction (R := R) (C := D) (M := M) f := by
  ext m
  have h1 : (TensorProduct.lid R (M ⊗[R] D)).toLinearMap ∘ₗ g.ofConv.rTensor (M ⊗[R] D) ∘ₗ
        (TauCeti.Comodule.coact (R := R) (C := D) (M := M)).lTensor C =
      TauCeti.Comodule.coact (R := R) (C := D) (M := M) ∘ₗ
        (TensorProduct.lid R M).toLinearMap ∘ₗ g.ofConv.rTensor M :=
    TensorProduct.ext' fun _ _ ↦ by simp
  have h2 : LinearMap.tensorComponent f.ofConv ∘ₗ
        (TensorProduct.lid R (M ⊗[R] D)).toLinearMap ∘ₗ g.ofConv.rTensor (M ⊗[R] D) ∘ₗ
        (TensorProduct.assoc R C M D).toLinearMap =
      (TensorProduct.lid R M).toLinearMap ∘ₗ g.ofConv.rTensor M ∘ₗ
        LinearMap.tensorComponent f.ofConv :=
    TensorProduct.ext_threefold fun _ _ _ ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul,
        LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_tmul, map_smul, map_smul,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_comm]
  have h3 : LinearMap.tensorComponent f.ofConv ∘ₗ
        (Coalgebra.LeftComodule.lcoact (R := R) (C := C) (M := M)).rTensor D =
      Coalgebra.LeftComodule.lcoact (R := R) (C := C) (M := M) ∘ₗ
        LinearMap.tensorComponent f.ofConv := TensorProduct.ext' fun _ _ ↦ by simp
  have hs1 := LinearMap.congr_fun h1 (Coalgebra.LeftComodule.lcoact (R := R) (C := C) m)
  have hs2 := LinearMap.congr_fun h2
    ((Coalgebra.LeftComodule.lcoact (R := R) (C := C) (M := M)).rTensor D
      (TauCeti.Comodule.coact (R := R) (C := D) m))
  have hs3 := LinearMap.congr_fun h3 (TauCeti.Comodule.coact (R := R) (C := D) m)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hs1 hs2 hs3 ⊢
  rw [leftDualAction_apply, rightDualAction_apply, ← hs1,
    ← Coalgebra.Bicomodule.bicomodule_compat_apply (R := R) (L := C) (K := D) m, hs2, hs3,
    ← leftDualAction_apply, ← rightDualAction_apply]

/-- Left dual projection `L_f(c) = f · c = (id ⊗ f)(Δ c)` on `C` (`main.tex` L621). -/
noncomputable def leftProj (f : TauCeti.ConvolutionDual R C) : C →ₗ[R] C :=
  (Coalgebra.leftComodEndOfDual f).toLinearMap

theorem leftProj_def (f : TauCeti.ConvolutionDual R C) :
    leftProj f = (Coalgebra.leftComodEndOfDual f).toLinearMap := (rfl)
theorem leftProj_eq_leftDualAction (f : TauCeti.ConvolutionDual R C) :
    leftProj f = leftDualAction (R := R) (C := C) (M := C) f := Coalgebra.leftComodEndOfDual_def f
@[simp] theorem leftProj_apply (f : TauCeti.ConvolutionDual R C) (c : C) :
    leftProj f c = LinearMap.tensorComponent f.ofConv (Coalgebra.comul (R := R) c) :=
  Coalgebra.leftComodEndOfDual_apply f c
@[simp] theorem leftProj_one : leftProj (1 : TauCeti.ConvolutionDual R C) = LinearMap.id := by
  rw [leftProj_eq_leftDualAction, leftDualAction_one]
@[simp] theorem leftProj_zero : leftProj (0 : TauCeti.ConvolutionDual R C) = 0 := by
  rw [leftProj_eq_leftDualAction, leftDualAction_zero]
theorem leftProj_mul (f g : TauCeti.ConvolutionDual R C) :
    leftProj (f * g) = leftProj f ∘ₗ leftProj g := by
  simp only [leftProj_eq_leftDualAction, leftDualAction_mul]

/-- Right dual projection `R_f(c) = c · f = (f ⊗ id)(Δ c)` on `C` (`main.tex` L621). -/
noncomputable def rightProj (f : TauCeti.ConvolutionDual R C) : C →ₗ[R] C :=
  (Coalgebra.rightComodEndOfDual f).toLinearMap

theorem rightProj_def (f : TauCeti.ConvolutionDual R C) :
    rightProj f = (Coalgebra.rightComodEndOfDual f).toLinearMap := (rfl)
@[simp] theorem rightProj_apply (f : TauCeti.ConvolutionDual R C) (c : C) :
    rightProj f c = TensorProduct.lid R C (f.ofConv.rTensor C (Coalgebra.comul (R := R) c)) :=
  Coalgebra.rightComodEndOfDual_apply f c
theorem rightProj_eq_rightDualAction (f : TauCeti.ConvolutionDual R C) :
    rightProj f = rightDualAction (R := R) (C := C) (M := C) f :=
  LinearMap.ext fun c ↦ rightProj_apply f c
@[simp] theorem rightProj_one : rightProj (1 : TauCeti.ConvolutionDual R C) = LinearMap.id := by
  rw [rightProj_eq_rightDualAction, rightDualAction_one]
@[simp] theorem rightProj_zero : rightProj (0 : TauCeti.ConvolutionDual R C) = 0 := by
  rw [rightProj_eq_rightDualAction, rightDualAction_zero]
theorem rightProj_mul (f g : TauCeti.ConvolutionDual R C) :
    rightProj (f * g) = rightProj g ∘ₗ rightProj f := by
  simp only [rightProj_eq_rightDualAction, rightDualAction_mul]

/-- **Lemma `\label{5}`(3a)** (`main.tex` L626): `(id ⊗ L_f) ∘ Δ = Δ ∘ L_f` for all `f : C*`. -/
theorem lTensor_leftProj_comp_comul (f : TauCeti.ConvolutionDual R C) :
    (leftProj f).lTensor C ∘ₗ Coalgebra.comul (R := R) (A := C) =
      Coalgebra.comul (R := R) (A := C) ∘ₗ leftProj f :=
  (Coalgebra.leftComodEndOfDual f).map_lcoact'

/-- **Lemma `\label{5}`(3b)** (`main.tex` L626): `(R_f ⊗ id) ∘ Δ = Δ ∘ R_f` for all `f : C*`. -/
theorem rTensor_rightProj_comp_comul (f : TauCeti.ConvolutionDual R C) :
    (rightProj f).rTensor C ∘ₗ Coalgebra.comul (R := R) (A := C) =
      Coalgebra.comul (R := R) (A := C) ∘ₗ rightProj f :=
  (Coalgebra.rightComodEndOfDual f).map_coact

/-- **Lemma `\label{5}`(5)** (`main.tex` L628): `L_f ∘ R_g = R_g ∘ L_f` for all `f, g : C*`. -/
theorem leftProj_comp_rightProj (f g : TauCeti.ConvolutionDual R C) :
    leftProj f ∘ₗ rightProj g = rightProj g ∘ₗ leftProj f := by
  simp only [leftProj_eq_leftDualAction, rightProj_eq_rightDualAction]
  exact leftDualAction_comp_rightDualAction (C := C) (D := C) (M := C) f g

/-- Middle-contraction symmetry: `(id ⊗ R_f) ∘ Δ = (L_f ⊗ id) ∘ Δ` for all `f : C*`. -/
theorem lTensor_rightProj_comp_comul (f : TauCeti.ConvolutionDual R C) :
    (rightProj f).lTensor C ∘ₗ Coalgebra.comul (R := R) (A := C) =
      (leftProj f).rTensor C ∘ₗ Coalgebra.comul (R := R) (A := C) := by
  ext c
  have hL : (LinearMap.tensorComponent f.ofConv).rTensor C =
      ((TensorProduct.lid R C).toLinearMap ∘ₗ f.ofConv.rTensor C).lTensor C ∘ₗ
        (TensorProduct.assoc R C C C).toLinearMap :=
    TensorProduct.ext_threefold fun _ _ _ ↦ by simp [TensorProduct.smul_tmul]
  have hlp : leftProj f = LinearMap.tensorComponent f.ofConv ∘ₗ Coalgebra.comul :=
    LinearMap.ext fun x ↦ leftProj_apply f x
  have hrp : rightProj f = ((TensorProduct.lid R C).toLinearMap ∘ₗ f.ofConv.rTensor C) ∘ₗ
      Coalgebra.comul := LinearMap.ext fun x ↦ rightProj_apply f x
  simp only [LinearMap.comp_apply]
  rw [hlp, hrp, LinearMap.rTensor_comp, LinearMap.lTensor_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, ← Coalgebra.coassoc_apply (R := R) c, hL, LinearMap.comp_apply]; rfl

/-- Tensor-product contraction identity: `(L_f ⊗ R_g) ∘ Δ = (L_{f * g} ⊗ id) ∘ Δ`. -/
theorem map_leftProj_rightProj_comp_comul (f g : TauCeti.ConvolutionDual R C) :
    TensorProduct.map (leftProj f) (rightProj g) ∘ₗ Coalgebra.comul (R := R) (A := C) =
      (leftProj (f * g)).rTensor C ∘ₗ Coalgebra.comul (R := R) (A := C) := by
  calc TensorProduct.map (leftProj f) (rightProj g) ∘ₗ Coalgebra.comul (R := R) (A := C)
      = (leftProj f).rTensor C ∘ₗ (rightProj g).lTensor C ∘ₗ Coalgebra.comul := by
          rw [← LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor]
    _ = (leftProj f).rTensor C ∘ₗ (leftProj g).rTensor C ∘ₗ Coalgebra.comul := by
          rw [lTensor_rightProj_comp_comul]
    _ = (leftProj f ∘ₗ leftProj g).rTensor C ∘ₗ Coalgebra.comul := by
          rw [← LinearMap.comp_assoc, ← LinearMap.rTensor_comp]
    _ = (leftProj (f * g)).rTensor C ∘ₗ Coalgebra.comul := by rw [leftProj_mul]

end DualActions

/-! ### 2. Orthogonal/orthonormal idempotent families & Lemma `\label{5}` (`main.tex` L616–633) -/

section OrthonormalFamilies

variable {R : Type u} {C : Type v} {D : Type x} {M : Type w} {ι : Type y}
variable [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [AddCommGroup D] [Module R D] [Coalgebra R D]
variable [AddCommGroup M] [Module R M]

/-- An **orthogonal family of idempotents** in `C*` (`main.tex` L616–L617): `e_i * e_i = e_i` and
`e_i * e_j = 0` for `i ≠ j`. -/
def IsOrthogonalIdempotentFamily (e : ι → TauCeti.ConvolutionDual R C) : Prop :=
  (∀ i : ι, e i * e i = e i) ∧ (∀ i j : ι, i ≠ j → e i * e j = 0)

theorem isOrthogonalIdempotentFamily_def (e : ι → TauCeti.ConvolutionDual R C) :
    IsOrthogonalIdempotentFamily e ↔
      (∀ i : ι, e i * e i = e i) ∧ (∀ i j : ι, i ≠ j → e i * e j = 0) := Iff.rfl

/-- An **orthonormal family of idempotents** in `C*` (`main.tex` L617–L618): an orthogonal
idempotent family that is pointwise finitely supported and sums to the counit `ε = ∑_i e_i`. -/
def IsOrthonormalIdempotentFamily (e : ι → TauCeti.ConvolutionDual R C) : Prop :=
  IsOrthogonalIdempotentFamily e ∧
    ∀ c : C, (Function.support fun i : ι ↦ (e i).ofConv c).Finite ∧
      ∑ᶠ i : ι, (e i).ofConv c = Coalgebra.counit (R := R) c

theorem isOrthonormalIdempotentFamily_def (e : ι → TauCeti.ConvolutionDual R C) :
    IsOrthonormalIdempotentFamily e ↔
      IsOrthogonalIdempotentFamily e ∧
        ∀ c : C, (Function.support fun i : ι ↦ (e i).ofConv c).Finite ∧
          ∑ᶠ i : ι, (e i).ofConv c = Coalgebra.counit (R := R) c := Iff.rfl

namespace IsOrthogonalIdempotentFamily

variable {e : ι → TauCeti.ConvolutionDual R C}

theorem mul_self (he : IsOrthogonalIdempotentFamily e) (i : ι) : e i * e i = e i := he.1 i
theorem mul_ne (he : IsOrthogonalIdempotentFamily e) {i j : ι} (hij : i ≠ j) : e i * e j = 0 :=
  he.2 i j hij

/-- **Lemma `\label{5}`(1a)** (`main.tex` L624): `L_{e_i} ∘ L_{e_j} = δ_{i,j} L_{e_i}`. -/
theorem leftProj_comp (he : IsOrthogonalIdempotentFamily e) [DecidableEq ι] (i j : ι) :
    leftProj (e i) ∘ₗ leftProj (e j) = if i = j then leftProj (e i) else 0 := by
  rw [← leftProj_mul]; split_ifs with h
  · subst h; rw [he.mul_self]
  · rw [he.mul_ne h, leftProj_zero]

/-- **Lemma `\label{5}`(1b)** (`main.tex` L624): `R_{e_i} ∘ R_{e_j} = δ_{i,j} R_{e_i}`. -/
theorem rightProj_comp (he : IsOrthogonalIdempotentFamily e) [DecidableEq ι] (i j : ι) :
    rightProj (e i) ∘ₗ rightProj (e j) = if i = j then rightProj (e i) else 0 := by
  rw [← rightProj_mul]; split_ifs with h
  · subst h; rw [he.mul_self]
  · rw [he.mul_ne (Ne.symm h), rightProj_zero]

end IsOrthogonalIdempotentFamily

private lemma finsum_linear_add {M' N : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module R N] (F : ι → M' →ₗ[R] N) (G : M' →ₗ[R] N) {z₁ z₂ : M'}
    (hz₁ : (Function.support fun i ↦ F i z₁).Finite ∧ ∑ᶠ i, F i z₁ = G z₁)
    (hz₂ : (Function.support fun i ↦ F i z₂).Finite ∧ ∑ᶠ i, F i z₂ = G z₂) :
    (Function.support fun i ↦ F i (z₁ + z₂)).Finite ∧ ∑ᶠ i, F i (z₁ + z₂) = G (z₁ + z₂) := by
  refine ⟨(hz₁.1.union hz₂.1).subset fun i hi ↦ ?_, ?_⟩
  · by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
    exact hi (show F i (z₁ + z₂) = 0 by rw [map_add, hnot.1, hnot.2, add_zero])
  · simp_rw [map_add]; rw [finsum_add_distrib hz₁.1 hz₂.1, hz₁.2, hz₂.2]

private lemma finsum_smul_of_support_finite {f : ι → R} (hf : (Function.support f).Finite)
    (m : M) :
    (Function.support fun i ↦ f i • m).Finite ∧ (∑ᶠ i, f i • m) = (∑ᶠ i, f i) • m := by
  have hsub : (Function.support fun i ↦ f i • m) ⊆ Function.support f := fun i hi h0 ↦
    hi (by simp [h0])
  refine ⟨hf.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simpa using hsub),
    finsum_eq_sum _ hf, Finset.sum_smul]

private lemma finsum_tensorComponent_of_orthonormal {e : ι → TauCeti.ConvolutionDual R C}
    (he : IsOrthonormalIdempotentFamily e) (z : M ⊗[R] C) :
    (Function.support fun i ↦ LinearMap.tensorComponent (e i).ofConv z).Finite ∧
      (∑ᶠ i, LinearMap.tensorComponent (e i).ofConv z) =
        LinearMap.tensorComponent (Coalgebra.counit (R := R) (A := C)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul m c =>
      simpa only [LinearMap.tensorComponent_tmul, (he.2 c).2] using
        finsum_smul_of_support_finite (he.2 c).1 m
  | add z₁ z₂ hz₁ hz₂ =>
      exact finsum_linear_add (fun i ↦ LinearMap.tensorComponent (e i).ofConv)
        (LinearMap.tensorComponent Coalgebra.counit) hz₁ hz₂

private lemma finsum_lid_rTensor_of_orthonormal {e : ι → TauCeti.ConvolutionDual R C}
    (he : IsOrthonormalIdempotentFamily e) (z : C ⊗[R] M) :
    (Function.support fun i ↦ TensorProduct.lid R M ((e i).ofConv.rTensor M z)).Finite ∧
      (∑ᶠ i, TensorProduct.lid R M ((e i).ofConv.rTensor M z)) =
        TensorProduct.lid R M ((Coalgebra.counit (R := R) (A := C)).rTensor M z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
      simpa only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, (he.2 c).2] using
        finsum_smul_of_support_finite (he.2 c).1 m
  | add z₁ z₂ hz₁ hz₂ =>
      exact finsum_linear_add
        (fun i ↦ (TensorProduct.lid R M).toLinearMap ∘ₗ (e i).ofConv.rTensor M)
        ((TensorProduct.lid R M).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := C)).rTensor M)
        hz₁ hz₂

namespace IsOrthonormalIdempotentFamily

variable {e : ι → TauCeti.ConvolutionDual R C}

theorem toOrthogonal (he : IsOrthonormalIdempotentFamily e) :
    IsOrthogonalIdempotentFamily e := he.1
theorem support_finite (he : IsOrthonormalIdempotentFamily e) (c : C) :
    (Function.support fun i : ι ↦ (e i).ofConv c).Finite := (he.2 c).1
theorem finsum_eq_counit (he : IsOrthonormalIdempotentFamily e) (c : C) :
    ∑ᶠ i : ι, (e i).ofConv c = Coalgebra.counit (R := R) c := (he.2 c).2

theorem support_leftDualAction_finite [TauCeti.Comodule R C M]
    (he : IsOrthonormalIdempotentFamily e) (m : M) :
    (Function.support fun i : ι ↦ leftDualAction (R := R) (C := C) (e i) m).Finite := by
  simpa only [leftDualAction_apply] using
    (finsum_tensorComponent_of_orthonormal he (TauCeti.Comodule.coact (R := R) (C := C) m)).1

theorem finsum_leftDualAction [TauCeti.Comodule R C M]
    (he : IsOrthonormalIdempotentFamily e) (m : M) :
    ∑ᶠ i : ι, leftDualAction (R := R) (C := C) (e i) m = m := by
  simp_rw [leftDualAction_apply]
  rw [(finsum_tensorComponent_of_orthonormal he (TauCeti.Comodule.coact (R := R) (C := C) m)).2,
    LinearMap.tensorComponent_def, LinearMap.comp_apply, TauCeti.Comodule.lTensor_counit_coact,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, one_smul]

theorem support_rightDualAction_finite [Coalgebra.LeftComodule R C M]
    (he : IsOrthonormalIdempotentFamily e) (m : M) :
    (Function.support fun i : ι ↦ rightDualAction (R := R) (C := C) (e i) m).Finite := by
  simpa only [rightDualAction_apply] using
    (finsum_lid_rTensor_of_orthonormal he (Coalgebra.LeftComodule.lcoact (R := R) (C := C) m)).1

theorem finsum_rightDualAction [Coalgebra.LeftComodule R C M]
    (he : IsOrthonormalIdempotentFamily e) (m : M) :
    ∑ᶠ i : ι, rightDualAction (R := R) (C := C) (e i) m = m := by
  simp_rw [rightDualAction_apply]
  rw [(finsum_lid_rTensor_of_orthonormal he (Coalgebra.LeftComodule.lcoact (R := R) (C := C) m)).2,
    Coalgebra.LeftComodule.lid_rTensor_counit_lcoact]

theorem support_leftProj_finite (he : IsOrthonormalIdempotentFamily e) (c : C) :
    (Function.support fun i : ι ↦ leftProj (e i) c).Finite := by
  simp_rw [leftProj_eq_leftDualAction]; exact he.support_leftDualAction_finite (M := C) c

/-- **Lemma `\label{5}`(2a)** (`main.tex` L625): `∑_i L_{e_i}(c) = c`. -/
theorem finsum_leftProj (he : IsOrthonormalIdempotentFamily e) (c : C) :
    ∑ᶠ i : ι, leftProj (e i) c = c := by
  simp_rw [leftProj_eq_leftDualAction]; exact he.finsum_leftDualAction (M := C) c

theorem support_rightProj_finite (he : IsOrthonormalIdempotentFamily e) (c : C) :
    (Function.support fun i : ι ↦ rightProj (e i) c).Finite := by
  simp_rw [rightProj_eq_rightDualAction]; exact he.support_rightDualAction_finite (M := C) c

/-- **Lemma `\label{5}`(2b)** (`main.tex` L625): `∑_i R_{e_i}(c) = c`. -/
theorem finsum_rightProj (he : IsOrthonormalIdempotentFamily e) (c : C) :
    ∑ᶠ i : ι, rightProj (e i) c = c := by
  simp_rw [rightProj_eq_rightDualAction]; exact he.finsum_rightDualAction (M := C) c

private lemma finsum_rTensor_leftProj (he : IsOrthonormalIdempotentFamily e) (z : C ⊗[R] C) :
    (Function.support fun i : ι ↦ (leftProj (e i)).rTensor C z).Finite ∧
      (∑ᶠ i : ι, (leftProj (e i)).rTensor C z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      have hsub : (Function.support fun i : ι ↦ leftProj (e i) a ⊗ₜ[R] b) ⊆
          Function.support fun i : ι ↦ leftProj (e i) a := fun i hi h0 ↦
        hi (show leftProj (e i) a ⊗ₜ[R] b = 0 by rw [show leftProj (e i) a = 0 from h0,
          TensorProduct.zero_tmul])
      refine ⟨?_, ?_⟩
      · simpa only [LinearMap.rTensor_tmul] using (he.support_leftProj_finite a).subset hsub
      · simp_rw [LinearMap.rTensor_tmul]
        rw [finsum_eq_sum_of_support_subset _ (s := (he.support_leftProj_finite a).toFinset)
            (by simpa using hsub),
          ← TensorProduct.sum_tmul, ← finsum_eq_sum _ (he.support_leftProj_finite a),
          he.finsum_leftProj a]
  | add z₁ z₂ hz₁ hz₂ =>
      exact finsum_linear_add (fun i ↦ (leftProj (e i)).rTensor C) LinearMap.id hz₁ hz₂

private lemma map_leftProj_rightProj_comul_eq (he : IsOrthonormalIdempotentFamily e) (c : C) :
    (fun i : ι ↦
        TensorProduct.map (leftProj (e i)) (rightProj (e i)) (Coalgebra.comul (R := R) c)) =
      fun i : ι ↦ (leftProj (e i)).rTensor C (Coalgebra.comul (R := R) c) := by
  funext i
  have h := LinearMap.congr_fun (map_leftProj_rightProj_comp_comul (e i) (e i)) c
  simpa only [LinearMap.comp_apply, he.toOrthogonal.mul_self] using h

theorem support_map_leftProj_rightProj_comul_finite (he : IsOrthonormalIdempotentFamily e)
    (c : C) :
    (Function.support fun i : ι ↦
      TensorProduct.map (leftProj (e i)) (rightProj (e i))
        (Coalgebra.comul (R := R) c)).Finite := by
  rw [he.map_leftProj_rightProj_comul_eq c]
  exact (he.finsum_rTensor_leftProj (Coalgebra.comul (R := R) c)).1

/-- **Lemma `\label{5}`(4)** (`main.tex` L627): `∑_i (L_{e_i} ⊗ R_{e_i})(Δ c) = Δ c`. -/
theorem finsum_map_leftProj_rightProj_comul (he : IsOrthonormalIdempotentFamily e) (c : C) :
    ∑ᶠ i : ι, TensorProduct.map (leftProj (e i)) (rightProj (e i)) (Coalgebra.comul (R := R) c) =
      Coalgebra.comul (R := R) c := by
  rw [he.map_leftProj_rightProj_comul_eq c]
  exact (he.finsum_rTensor_leftProj (Coalgebra.comul (R := R) c)).2

end IsOrthonormalIdempotentFamily

/-- Pullback of convolution dual functionals along a coalgebra homomorphism `φ : C →ₗc[R] D`,
as an `R`-algebra homomorphism `D* →ₐ[R] C*`. -/
noncomputable def pullbackDual (φ : C →ₗc[R] D) :
    TauCeti.ConvolutionDual R D →ₐ[R] TauCeti.ConvolutionDual R C where
  toFun f := WithConv.toConv (f.ofConv ∘ₗ φ.toLinearMap)
  map_one' := WithConv.ext <| LinearMap.ext fun c ↦ by simp [LinearMap.ofConv_one_eq_counit]
  map_mul' f g := WithConv.ext <| LinearMap.ext fun c ↦ by
    have hφ : Coalgebra.comul (R := R) (φ.toLinearMap c) =
        TensorProduct.map φ.toLinearMap φ.toLinearMap (Coalgebra.comul (R := R) c) :=
      (LinearMap.congr_fun φ.map_comp_comul c).symm
    change ((f * g).ofConv ∘ₗ φ.toLinearMap) c =
      (WithConv.toConv (f.ofConv ∘ₗ φ.toLinearMap) *
        WithConv.toConv (g.ofConv ∘ₗ φ.toLinearMap)).ofConv c
    rw [LinearMap.comp_apply, LinearMap.convMul_def, LinearMap.convMul_def,
      WithConv.ofConv_toConv, WithConv.ofConv_toConv, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, hφ,
      ← LinearMap.comp_apply (f := TensorProduct.map f.ofConv g.ofConv), ← TensorProduct.map_comp]
  map_zero' := WithConv.ext <| LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := WithConv.ext <| LinearMap.ext fun _ ↦ rfl
  commutes' r := WithConv.ext <| LinearMap.ext fun c ↦ by
    change r * Coalgebra.counit (R := R) (φ c) = r * Coalgebra.counit (R := R) c
    rw [CoalgHomClass.counit_comp_apply]

@[simp] theorem pullbackDual_apply (φ : C →ₗc[R] D) (f : TauCeti.ConvolutionDual R D) (c : C) :
    (pullbackDual φ f).ofConv c = f.ofConv (φ c) := (rfl)

theorem IsOrthonormalIdempotentFamily.pullback {e : ι → TauCeti.ConvolutionDual R D}
    (he : IsOrthonormalIdempotentFamily e) (φ : C →ₗc[R] D) :
    IsOrthonormalIdempotentFamily (fun i ↦ pullbackDual φ (e i)) := by
  refine ⟨⟨fun i ↦ by rw [← map_mul, he.1.1 i], fun i j hij ↦ by
    rw [← map_mul, he.1.2 i j hij, map_zero]⟩, fun c ↦ ?_⟩
  simpa only [pullbackDual_apply, CoalgHomClass.counit_comp_apply] using he.2 (φ c)

end OrthonormalFamilies

/-- The dual basis `{e_g}_{g ∈ G}` of the set-like coalgebra `C[G] = G →₀ R` (`main.tex` L633). -/
noncomputable def setLikeDualBasis (R : Type u) (G : Type w) [CommRing R] (g : G) :
    TauCeti.ConvolutionDual R (G →₀ R) := WithConv.toConv (Finsupp.lapply (R := R) g)

theorem setLikeDualBasis_def (R : Type u) (G : Type w) [CommRing R] (g : G) :
    setLikeDualBasis R G g = WithConv.toConv (Finsupp.lapply (R := R) g) := (rfl)
@[simp] theorem setLikeDualBasis_apply (R : Type u) (G : Type w) [CommRing R] (g : G)
    (f : G →₀ R) : (setLikeDualBasis R G g).ofConv f = f g := (rfl)

theorem setLikeDualBasis_mul_single (R : Type u) (G : Type w) [CommRing R] (g₁ g₂ h : G) (r : R) :
    (setLikeDualBasis R G g₁ * setLikeDualBasis R G g₂).ofConv (Finsupp.single h r) =
      (Finsupp.single h (1 : R) g₁) * (Finsupp.single h r g₂) := by
  rw [TauCeti.ConvolutionDual.mul_apply_eq_rTensor, Finsupp.comul_single]
  simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, Finsupp.lsingle_apply,
    LinearMap.rTensor_tmul, setLikeDualBasis_apply, TensorProduct.lid_tmul, Finsupp.smul_apply,
    smul_eq_mul]

/-- The dual basis `{e_g}_{g ∈ G}` of `C[G] = G →₀ R` is orthonormal (`main.tex` L633). -/
theorem isOrthonormalIdempotentFamily_setLikeDualBasis (R : Type u) (G : Type w) [CommRing R] :
    IsOrthonormalIdempotentFamily (setLikeDualBasis R G) := by
  refine ⟨⟨fun g ↦ WithConv.ext <| Finsupp.lhom_ext' fun h ↦ LinearMap.ext_ring ?_,
    fun g₁ g₂ hne ↦ WithConv.ext <| Finsupp.lhom_ext' fun h ↦ LinearMap.ext_ring ?_⟩, fun f ↦ ?_⟩
  · change (setLikeDualBasis R G g * setLikeDualBasis R G g).ofConv (Finsupp.single h 1) =
      (setLikeDualBasis R G g).ofConv (Finsupp.single h 1)
    rw [setLikeDualBasis_mul_single, setLikeDualBasis_apply]
    by_cases hhg : h = g
    · subst hhg; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hhg)]
  · change (setLikeDualBasis R G g₁ * setLikeDualBasis R G g₂).ofConv (Finsupp.single h 1) = 0
    rw [setLikeDualBasis_mul_single]
    by_cases hh1 : h = g₁
    · subst hh1; simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
    · simp [Finsupp.single_eq_of_ne (Ne.symm hh1)]
  · have hsupp : (Function.support fun g : G ↦ (setLikeDualBasis R G g).ofConv f) =
        (f.support : Set G) := by ext g; simp
    refine ⟨by rw [hsupp]; exact f.support.finite_toSet, ?_⟩
    rw [finsum_eq_sum_of_support_subset _ (s := f.support) (by rw [hsupp])]
    conv_rhs => rw [← Finsupp.sum_single f]
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [Finsupp.counit_single, CommSemiring.counit_apply]; rfl

section SetLikeDualBasis

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

theorem leftProj_setLikeDualBasis_apply {G : Type w} (g : G) (f : G →₀ R) :
    leftProj (setLikeDualBasis R G g) f = f g • Finsupp.single g (1 : R) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ => simp [map_add, add_smul, hf₁, hf₂]
  | single h r =>
      rw [leftProj_apply, Finsupp.comul_single]
      simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, Finsupp.lsingle_apply,
        LinearMap.tensorComponent_tmul, setLikeDualBasis_apply]
      by_cases hhg : h = g
      · subst hhg; simp
      · simp [Finsupp.single_eq_of_ne (Ne.symm hhg)]

theorem rightProj_setLikeDualBasis_apply {G : Type w} (g : G) (f : G →₀ R) :
    rightProj (setLikeDualBasis R G g) f = f g • Finsupp.single g (1 : R) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ => simp [map_add, add_smul, hf₁, hf₂]
  | single h r =>
      rw [rightProj_apply, Finsupp.comul_single]
      simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, Finsupp.lsingle_apply,
        LinearMap.rTensor_tmul, setLikeDualBasis_apply, TensorProduct.lid_tmul]
      by_cases hhg : h = g
      · subst hhg; simp
      · simp [Finsupp.single_eq_of_ne (Ne.symm hhg)]

/-- The pulled-back dual basis `e_g = Finsupp.lapply g ∘ δ` on a coalgebra retraction onto `C[G]`.
-/
noncomputable def CoalgebraRetraction.dualBasis {G : Type w}
    (r : CoalgebraRetraction R C (G →₀ R)) (g : G) : TauCeti.ConvolutionDual R C :=
  pullbackDual r.δ (setLikeDualBasis R G g)

@[simp] theorem CoalgebraRetraction.dualBasis_apply {G : Type w}
    (r : CoalgebraRetraction R C (G →₀ R)) (g : G) (c : C) :
    (r.dualBasis g).ofConv c = r.δ c g := (rfl)

theorem CoalgebraRetraction.isOrthonormalIdempotentFamily_dualBasis {G : Type w}
    (r : CoalgebraRetraction R C (G →₀ R)) : IsOrthonormalIdempotentFamily r.dualBasis :=
  (isOrthonormalIdempotentFamily_setLikeDualBasis R G).pullback r.δ

theorem SimplyColoredCoalgebra.isOrthonormalIdempotentFamily_dualBasis {G : Type w}
    (sc : SimplyColoredCoalgebra R C G) :
    IsOrthonormalIdempotentFamily sc.toRetraction.dualBasis :=
  sc.toRetraction.isOrthonormalIdempotentFamily_dualBasis

end SetLikeDualBasis

/-! ### 3. Prop `\label{4}`: `C[G]`-bicomodules & `G`-bigraded modules (`main.tex` L635–643) -/

section BicomoduleDecomposition

variable (R : Type u) {G : Type w} {M : Type v}
variable [CommRing R] [AddCommGroup M] [Module R M]

/-- The `g`-colored left subcomodule `^g M = {m ∈ M | ρ_l(m) = g ⊗ m}` of a left `C[G]`-comodule.
-/
def leftComodulePiece [Coalgebra.LeftComodule R (G →₀ R) M] (g : G) : Submodule R M where
  carrier := {m : M |
    Coalgebra.LeftComodule.lcoact (R := R) (C := G →₀ R) m = Finsupp.single g (1 : R) ⊗ₜ[R] m}
  add_mem' {a b} ha hb := by
    change Coalgebra.LeftComodule.lcoact (a + b) = _
    rw [map_add, ha, hb, TensorProduct.tmul_add]
  zero_mem' := by simp
  smul_mem' r {a} ha := by
    change Coalgebra.LeftComodule.lcoact (r • a) = _
    rw [map_smul, ha, TensorProduct.tmul_smul]

@[simp] theorem mem_leftComodulePiece_iff [Coalgebra.LeftComodule R (G →₀ R) M] {g : G} {m : M} :
    m ∈ leftComodulePiece R (G := G) (M := M) g ↔
      Coalgebra.LeftComodule.lcoact (R := R) (C := G →₀ R) m =
        Finsupp.single g (1 : R) ⊗ₜ[R] m := Iff.rfl

/-- The `g'`-colored right subcomodule `M^{g'} = {m ∈ M | ρ_r(m) = m ⊗ g'}` of a right
`C[G]`-comodule. -/
def rightComodulePiece [TauCeti.Comodule R (G →₀ R) M] (g' : G) : Submodule R M where
  carrier := {m : M |
    TauCeti.Comodule.coact (R := R) (C := G →₀ R) m = m ⊗ₜ[R] Finsupp.single g' (1 : R)}
  add_mem' {a b} ha hb := by
    change TauCeti.Comodule.coact (a + b) = _
    rw [map_add, ha, hb, TensorProduct.add_tmul]
  zero_mem' := by simp
  smul_mem' r {a} ha := by
    change TauCeti.Comodule.coact (r • a) = _
    rw [map_smul, ha, TensorProduct.smul_tmul']

@[simp] theorem mem_rightComodulePiece_iff [TauCeti.Comodule R (G →₀ R) M] {g' : G} {m : M} :
    m ∈ rightComodulePiece R (G := G) (M := M) g' ↔
      TauCeti.Comodule.coact (R := R) (C := G →₀ R) m =
        m ⊗ₜ[R] Finsupp.single g' (1 : R) := Iff.rfl

theorem lcoact_rightDualAction_setLikeDualBasis [Coalgebra.LeftComodule R (G →₀ R) M] (g : G)
    (m : M) :
    Coalgebra.LeftComodule.lcoact (R := R) (C := G →₀ R)
        (rightDualAction (R := R) (C := G →₀ R) (setLikeDualBasis R G g) m) =
      Finsupp.single g (1 : R) ⊗ₜ[R]
        rightDualAction (R := R) (C := G →₀ R) (setLikeDualBasis R G g) m := by
  have h1 : Coalgebra.LeftComodule.lcoact (R := R) (C := G →₀ R) (M := M) ∘ₗ
        (TensorProduct.lid R M).toLinearMap ∘ₗ (setLikeDualBasis R G g).ofConv.rTensor M =
      (TensorProduct.lid R ((G →₀ R) ⊗[R] M)).toLinearMap ∘ₗ
        (setLikeDualBasis R G g).ofConv.rTensor ((G →₀ R) ⊗[R] M) ∘ₗ
        (Coalgebra.LeftComodule.lcoact (R := R) (C := G →₀ R) (M := M)).lTensor (G →₀ R) :=
    TensorProduct.ext' fun _ _ ↦ by simp
  have h2 : (TensorProduct.lid R ((G →₀ R) ⊗[R] M)).toLinearMap ∘ₗ
        (setLikeDualBasis R G g).ofConv.rTensor ((G →₀ R) ⊗[R] M) ∘ₗ
        (TensorProduct.assoc R (G →₀ R) (G →₀ R) M).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := G →₀ R)).rTensor M =
      TensorProduct.mk R (G →₀ R) M (Finsupp.single g (1 : R)) ∘ₗ
        (TensorProduct.lid R M).toLinearMap ∘ₗ (setLikeDualBasis R G g).ofConv.rTensor M := by
    apply TensorProduct.ext'; intro f x
    have hstep : (TensorProduct.lid R ((G →₀ R) ⊗[R] M)).toLinearMap ∘ₗ
          (setLikeDualBasis R G g).ofConv.rTensor ((G →₀ R) ⊗[R] M) ∘ₗ
          (TensorProduct.assoc R (G →₀ R) (G →₀ R) M).toLinearMap =
        ((TensorProduct.lid R (G →₀ R)).toLinearMap ∘ₗ
          (setLikeDualBasis R G g).ofConv.rTensor (G →₀ R)).rTensor M :=
      TensorProduct.ext_threefold fun _ _ _ ↦ by simp [TensorProduct.smul_tmul']
    have hcalc := LinearMap.congr_fun hstep (Coalgebra.comul (R := R) f ⊗ₜ[R] x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcalc ⊢
    rw [LinearMap.rTensor_tmul, hcalc, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, ← rightProj_apply, rightProj_setLikeDualBasis_apply,
      TensorProduct.smul_tmul, LinearMap.rTensor_tmul, setLikeDualBasis_apply,
      TensorProduct.lid_tmul, TensorProduct.mk_apply]
  have ha := LinearMap.congr_fun h1 (Coalgebra.LeftComodule.lcoact (R := R) (C := G →₀ R) m)
  have hb := LinearMap.congr_fun h2 (Coalgebra.LeftComodule.lcoact (R := R) (C := G →₀ R) m)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at ha hb
  rw [rightDualAction_apply, ha, ← Coalgebra.LeftComodule.lcoassoc_apply, hb]; rfl

theorem coact_leftDualAction_setLikeDualBasis [TauCeti.Comodule R (G →₀ R) M] (g' : G) (m : M) :
    TauCeti.Comodule.coact (R := R) (C := G →₀ R)
        (leftDualAction (R := R) (C := G →₀ R) (setLikeDualBasis R G g') m) =
      leftDualAction (R := R) (C := G →₀ R) (setLikeDualBasis R G g') m ⊗ₜ[R]
        Finsupp.single g' (1 : R) := by
  have hco := TauCeti.Comodule.coact_coactComponent (R := R) (C := G →₀ R) (M := M)
    (setLikeDualBasis R G g').ofConv m
  have h1 : leftDualAction (R := R) (C := G →₀ R) (setLikeDualBasis R G g') m =
      TauCeti.Comodule.coactComponent (R := R) (C := G →₀ R) (setLikeDualBasis R G g').ofConv m :=
    (leftDualAction_apply _ _).trans (TauCeti.Comodule.coactComponent_apply _ _).symm
  rw [h1, hco, LinearMap.lTensor_comp, LinearMap.comp_apply]
  have h2 : (LinearMap.tensorComponent (setLikeDualBasis R G g').ofConv).lTensor M ∘ₗ
        (Coalgebra.comul (R := R) (A := G →₀ R)).lTensor M =
      (TensorProduct.mk R M (G →₀ R)).flip (Finsupp.single g' (1 : R)) ∘ₗ
        LinearMap.tensorComponent (setLikeDualBasis R G g').ofConv :=
    TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.tensorComponent_tmul,
        LinearMap.flip_apply, TensorProduct.mk_apply, ← leftProj_apply,
        leftProj_setLikeDualBasis_apply, setLikeDualBasis_apply, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
  have hb := LinearMap.congr_fun h2 (TauCeti.Comodule.coact (R := R) (C := G →₀ R) m)
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hb
  rw [hb, TauCeti.Comodule.coactComponent_apply]

theorem leftComodulePiece_eq_range_rightDualAction [Coalgebra.LeftComodule R (G →₀ R) M] (g : G) :
    leftComodulePiece R (G := G) (M := M) g =
      LinearMap.range (rightDualAction (R := R) (C := G →₀ R) (M := M)
        (setLikeDualBasis R G g)) := by
  ext m; refine ⟨fun hm ↦ ⟨m, ?_⟩, fun ⟨x, hx⟩ ↦ hx ▸ lcoact_rightDualAction_setLikeDualBasis R g x⟩
  rw [rightDualAction_apply, (mem_leftComodulePiece_iff R).mp hm]; simp

theorem rightComodulePiece_eq_range_leftDualAction [TauCeti.Comodule R (G →₀ R) M] (g' : G) :
    rightComodulePiece R (G := G) (M := M) g' =
      LinearMap.range (leftDualAction (R := R) (C := G →₀ R) (M := M)
        (setLikeDualBasis R G g')) := by
  ext m; refine ⟨fun hm ↦ ⟨m, ?_⟩, fun ⟨x, hx⟩ ↦ hx ▸ coact_leftDualAction_setLikeDualBasis R g' x⟩
  rw [leftDualAction_apply, (mem_rightComodulePiece_iff R).mp hm]; simp

/-- Every left `C[G]`-comodule decomposes as `M = ⨁_{g ∈ G} ^g M` (`main.tex` L639). -/
theorem isInternal_leftComodulePiece [DecidableEq G] [Coalgebra.LeftComodule R (G →₀ R) M] :
    DirectSum.IsInternal (leftComodulePiece R (G := G) (M := M)) :=
  have he := isOrthonormalIdempotentFamily_setLikeDualBasis R G
  isInternal_of_proj
    (fun g ↦ rightDualAction (R := R) (C := G →₀ R) (M := M) (setLikeDualBasis R G g))
    (fun g m ↦ lcoact_rightDualAction_setLikeDualBasis R g m)
    (fun g₁ g₂ m hm ↦ by
      rw [rightDualAction_apply, (mem_leftComodulePiece_iff R).mp hm]
      simp only [LinearMap.rTensor_tmul, setLikeDualBasis_apply, TensorProduct.lid_tmul]
      by_cases h : g₁ = g₂
      · subst h; simp
      · simp [Finsupp.single_eq_of_ne (Ne.symm h), h])
    (he.support_rightDualAction_finite (M := M)) (he.finsum_rightDualAction (M := M))

/-- Every right `C[G]`-comodule decomposes as `M = ⨁_{g' ∈ G} M^{g'}` (`main.tex` L639). -/
theorem isInternal_rightComodulePiece [DecidableEq G] [TauCeti.Comodule R (G →₀ R) M] :
    DirectSum.IsInternal (rightComodulePiece R (G := G) (M := M)) :=
  have he := isOrthonormalIdempotentFamily_setLikeDualBasis R G
  isInternal_of_proj
    (fun g' ↦ leftDualAction (R := R) (C := G →₀ R) (M := M) (setLikeDualBasis R G g'))
    (fun g' m ↦ coact_leftDualAction_setLikeDualBasis R g' m)
    (fun g₁ g₂ m hm ↦ by
      rw [leftDualAction_apply, (mem_rightComodulePiece_iff R).mp hm]
      simp only [LinearMap.tensorComponent_tmul, setLikeDualBasis_apply]
      by_cases h : g₁ = g₂
      · subst h; simp
      · simp [Finsupp.single_eq_of_ne (Ne.symm h), h])
    (he.support_leftDualAction_finite (M := M)) (he.finsum_leftDualAction (M := M))

/-- The `(g, g')`-projector `P_{g,g'}(m) = e_{g'} · m · e_g` on a `C[G]`-bicomodule `M`
(`main.tex` L636). -/
noncomputable def bicomoduleProj [Coalgebra.LeftComodule R (G →₀ R) M]
    [TauCeti.Comodule R (G →₀ R) M] (g g' : G) : M →ₗ[R] M :=
  leftDualAction (R := R) (C := G →₀ R) (M := M) (setLikeDualBasis R G g') ∘ₗ
    rightDualAction (R := R) (C := G →₀ R) (M := M) (setLikeDualBasis R G g)

theorem bicomoduleProj_def [Coalgebra.LeftComodule R (G →₀ R) M]
    [TauCeti.Comodule R (G →₀ R) M] (g g' : G) :
    bicomoduleProj R (G := G) (M := M) g g' =
      leftDualAction (R := R) (C := G →₀ R) (M := M) (setLikeDualBasis R G g') ∘ₗ
        rightDualAction (R := R) (C := G →₀ R) (M := M) (setLikeDualBasis R G g) := (rfl)

@[simp] theorem bicomoduleProj_apply [Coalgebra.LeftComodule R (G →₀ R) M]
    [TauCeti.Comodule R (G →₀ R) M] (g g' : G) (m : M) :
    bicomoduleProj R (G := G) (M := M) g g' m =
      leftDualAction (R := R) (C := G →₀ R) (setLikeDualBasis R G g')
        (rightDualAction (R := R) (C := G →₀ R) (setLikeDualBasis R G g) m) := (rfl)

/-- The `(g, g')`-colored piece `^g M^{g'} = {m ∈ M | ρ_l(m) = g ⊗ m ∧ ρ_r(m) = m ⊗ g'}` of a
`C[G]`-bicomodule `M` (`main.tex` L636). -/
def bicomodulePiece [Coalgebra.LeftComodule R (G →₀ R) M] [TauCeti.Comodule R (G →₀ R) M]
    (g g' : G) : Submodule R M :=
  leftComodulePiece R (G := G) (M := M) g ⊓ rightComodulePiece R (G := G) (M := M) g'

theorem bicomodulePiece_eq_inf [Coalgebra.LeftComodule R (G →₀ R) M]
    [TauCeti.Comodule R (G →₀ R) M] (g g' : G) :
    bicomodulePiece R (G := G) (M := M) g g' =
      leftComodulePiece R (G := G) (M := M) g ⊓ rightComodulePiece R (G := G) (M := M) g' := (rfl)

@[simp] theorem mem_bicomodulePiece_iff [Coalgebra.LeftComodule R (G →₀ R) M]
    [TauCeti.Comodule R (G →₀ R) M] {g g' : G} {m : M} :
    m ∈ bicomodulePiece R (G := G) (M := M) g g' ↔
      Coalgebra.LeftComodule.lcoact (R := R) (C := G →₀ R) m =
          Finsupp.single g (1 : R) ⊗ₜ[R] m ∧
        TauCeti.Comodule.coact (R := R) (C := G →₀ R) m =
          m ⊗ₜ[R] Finsupp.single g' (1 : R) := Iff.rfl

theorem bicomoduleProj_of_mem_bicomodulePiece [Coalgebra.LeftComodule R (G →₀ R) M]
    [TauCeti.Comodule R (G →₀ R) M] [DecidableEq G] {g₁ g₁' g₂ g₂' : G} {m : M}
    (hm : m ∈ bicomodulePiece R (G := G) (M := M) g₁ g₁') :
    bicomoduleProj R (G := G) (M := M) g₂ g₂' m = if (g₁, g₁') = (g₂, g₂') then m else 0 := by
  obtain ⟨hl, hr⟩ := (mem_bicomodulePiece_iff R).mp hm
  rw [bicomoduleProj_apply, rightDualAction_apply, hl]
  simp only [LinearMap.rTensor_tmul, setLikeDualBasis_apply, TensorProduct.lid_tmul]
  by_cases h1 : g₁ = g₂
  · subst h1
    simp only [Finsupp.single_eq_same, one_smul, leftDualAction_apply, hr,
      LinearMap.tensorComponent_tmul, setLikeDualBasis_apply, Prod.mk.injEq, true_and]
    by_cases h2 : g₁' = g₂'
    · subst h2; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h2), h2]
  · simp [Finsupp.single_eq_of_ne (Ne.symm h1), h1]

private lemma support_and_finsum_bicomoduleProj [Coalgebra.LeftComodule R (G →₀ R) M]
    [TauCeti.Comodule R (G →₀ R) M] (m : M) :
    (Function.support fun p : G × G ↦ bicomoduleProj R (G := G) (M := M) p.1 p.2 m).Finite ∧
      ∑ᶠ p : G × G, bicomoduleProj R (G := G) (M := M) p.1 p.2 m = m :=
  have he := isOrthonormalIdempotentFamily_setLikeDualBasis R G
  finsum_comp_prod
    (fun g ↦ rightDualAction (R := R) (C := G →₀ R) (M := M) (setLikeDualBasis R G g))
    (fun g' ↦ leftDualAction (R := R) (C := G →₀ R) (M := M) (setLikeDualBasis R G g'))
    (he.support_rightDualAction_finite (M := M)) (he.finsum_rightDualAction (M := M))
    (he.support_leftDualAction_finite (M := M)) (he.finsum_leftDualAction (M := M)) m

theorem support_bicomoduleProj_finite [Coalgebra.LeftComodule R (G →₀ R) M]
    [TauCeti.Comodule R (G →₀ R) M] (m : M) :
    (Function.support fun p : G × G ↦ bicomoduleProj R (G := G) (M := M) p.1 p.2 m).Finite :=
  (support_and_finsum_bicomoduleProj R m).1

theorem finsum_bicomoduleProj [Coalgebra.LeftComodule R (G →₀ R) M]
    [TauCeti.Comodule R (G →₀ R) M] (m : M) :
    ∑ᶠ p : G × G, bicomoduleProj R (G := G) (M := M) p.1 p.2 m = m :=
  (support_and_finsum_bicomoduleProj R m).2

section BicomoduleProp4

variable [Coalgebra.LeftComodule R (G →₀ R) M] [TauCeti.Comodule R (G →₀ R) M]
variable [Coalgebra.Bicomodule R (G →₀ R) (G →₀ R) M]

theorem bicomoduleProj_comm (g g' : G) :
    bicomoduleProj R (G := G) (M := M) g g' =
      rightDualAction (R := R) (C := G →₀ R) (M := M) (setLikeDualBasis R G g) ∘ₗ
        leftDualAction (R := R) (C := G →₀ R) (M := M) (setLikeDualBasis R G g') :=
  leftDualAction_comp_rightDualAction (C := G →₀ R) (D := G →₀ R) (M := M) _ _

theorem bicomoduleProj_mem_bicomodulePiece (g g' : G) (m : M) :
    bicomoduleProj R (G := G) (M := M) g g' m ∈ bicomodulePiece R (G := G) (M := M) g g' := by
  refine ⟨?_, coact_leftDualAction_setLikeDualBasis R g' _⟩
  rw [LinearMap.congr_fun (bicomoduleProj_comm R g g') m, LinearMap.comp_apply]
  exact lcoact_rightDualAction_setLikeDualBasis R g _

/-- **Proposition `\label{4}` (explicit description)** (`main.tex` L636):
`^g M^{g'} = e_{g'} · M · e_g = range (bicomoduleProj R g g')`. -/
theorem bicomodulePiece_eq_range_bicomoduleProj (g g' : G) :
    bicomodulePiece R (G := G) (M := M) g g' =
      LinearMap.range (bicomoduleProj R (G := G) (M := M) g g') := by
  ext m
  refine ⟨fun hm ↦ ⟨m, ?_⟩, fun ⟨x, hx⟩ ↦ hx ▸ bicomoduleProj_mem_bicomodulePiece R g g' x⟩
  obtain ⟨hl, hr⟩ := (mem_bicomodulePiece_iff R).mp hm
  rw [bicomoduleProj_apply, rightDualAction_apply, hl]
  simp only [LinearMap.rTensor_tmul, setLikeDualBasis_apply, Finsupp.single_eq_same,
    TensorProduct.lid_tmul, one_smul, leftDualAction_apply, hr, LinearMap.tensorComponent_tmul]

theorem bicomoduleProj_comp [DecidableEq G] (g₁ g₁' g₂ g₂' : G) :
    bicomoduleProj R (G := G) (M := M) g₁ g₁' ∘ₗ bicomoduleProj R (G := G) (M := M) g₂ g₂' =
      if (g₁, g₁') = (g₂, g₂') then bicomoduleProj R (G := G) (M := M) g₁ g₁' else 0 := by
  ext m
  rw [LinearMap.comp_apply,
    bicomoduleProj_of_mem_bicomodulePiece R (bicomoduleProj_mem_bicomodulePiece R g₂ g₂' m)]
  by_cases h : (g₁, g₁') = (g₂, g₂')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp
  · simp [h, Ne.symm h]

/-- **Proposition `\label{4}`** (`main.tex` L635–L637): every `C[G]`-bicomodule `M` decomposes as
the internal direct sum `M = ⨁_{g, g' ∈ G} ^g M^{g'}`. -/
theorem isInternal_bicomodulePiece [DecidableEq G] :
    DirectSum.IsInternal (fun p : G × G ↦ bicomodulePiece R (G := G) (M := M) p.1 p.2) :=
  isInternal_of_proj (fun p : G × G ↦ bicomoduleProj R (G := G) (M := M) p.1 p.2)
    (fun p m ↦ bicomoduleProj_mem_bicomodulePiece R p.1 p.2 m)
    (fun _ _ _ hm ↦ bicomoduleProj_of_mem_bicomodulePiece R hm)
    (support_bicomoduleProj_finite R) (finsum_bicomoduleProj R)

/-- The canonical direct-sum linear equivalence `M ≃ₗ[R] ⨁ p : G × G, ^p.1 M^{p.2}` for any
`C[G]`-bicomodule `M` (`main.tex` L636). -/
noncomputable def bicomoduleDecompEquiv [DecidableEq G] :
    M ≃ₗ[R] ⨁ p : G × G, bicomodulePiece R (G := G) (M := M) p.1 p.2 :=
  (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun p : G × G ↦ bicomodulePiece R (G := G) (M := M) p.1 p.2)
    (isInternal_bicomodulePiece R (G := G) (M := M))).symm

end BicomoduleProp4

/-! #### Converse of Proposition `\label{4}`: `G`-bigraded `R`-modules as `C[G]`-bicomodules -/

section BigradedToBicomodule

variable [DecidableEq G]

private lemma bigraded_iSup_induction (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2)
    (P : M → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmem : ∀ g g' m, m ∈ grade g g' → P m) (m : M) : P m :=
  Submodule.iSup_induction (motive := P) (fun p : G × G ↦ grade p.1 p.2)
    (by rw [DirectSum.IsInternal.submodule_iSup_eq_top hInt]; trivial)
    (fun p x hx ↦ hmem p.1 p.2 x hx) h0 hadd

private lemma bigraded_dec_of_mem (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2) {g g' : G} {m : M}
    (hm : m ∈ grade g g') :
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun p : G × G ↦ grade p.1 p.2) hInt).symm m =
      DirectSum.lof R (G × G) (fun p : G × G ↦ grade p.1 p.2) (g, g') ⟨m, hm⟩ := by
  apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun p : G × G ↦ grade p.1 p.2)
    hInt).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (DirectSum.coeLinearMap_of (fun p : G × G ↦ grade p.1 p.2) (g, g') ⟨m, hm⟩).symm

private noncomputable def bigradedLeftCoact (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2) : M →ₗ[R] (G →₀ R) ⊗[R] M :=
  (DirectSum.toModule R (G × G) ((G →₀ R) ⊗[R] M) fun p ↦
    TensorProduct.mk R (G →₀ R) M (Finsupp.single p.1 (1 : R)) ∘ₗ (grade p.1 p.2).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun p : G × G ↦ grade p.1 p.2)
      hInt).symm.toLinearMap

private noncomputable def bigradedRightCoact (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2) : M →ₗ[R] M ⊗[R] (G →₀ R) :=
  (DirectSum.toModule R (G × G) (M ⊗[R] (G →₀ R)) fun p ↦
    (TensorProduct.mk R M (G →₀ R)).flip (Finsupp.single p.2 (1 : R)) ∘ₗ (grade p.1 p.2).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun p : G × G ↦ grade p.1 p.2)
      hInt).symm.toLinearMap

private lemma bigradedLeftCoact_of_mem (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2) {g g' : G} {m : M}
    (hm : m ∈ grade g g') :
    bigradedLeftCoact R grade hInt m = Finsupp.single g (1 : R) ⊗ₜ[R] m := by
  simp only [bigradedLeftCoact, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    bigraded_dec_of_mem R grade hInt hm, DirectSum.toModule_lof, Submodule.coe_subtype,
    TensorProduct.mk_apply]

private lemma bigradedRightCoact_of_mem (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2) {g g' : G} {m : M}
    (hm : m ∈ grade g g') :
    bigradedRightCoact R grade hInt m = m ⊗ₜ[R] Finsupp.single g' (1 : R) := by
  simp only [bigradedRightCoact, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    bigraded_dec_of_mem R grade hInt hm, DirectSum.toModule_lof, Submodule.coe_subtype,
    LinearMap.flip_apply, TensorProduct.mk_apply]

/-- Left `C[G]`-comodule structure on an internally `G × G`-bigraded `R`-module `M`
(`main.tex` L639). -/
@[instance_reducible] noncomputable def leftComoduleOfBigraded (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2) :
    Coalgebra.LeftComodule R (G →₀ R) M where
  lcoact := bigradedLeftCoact R grade hInt
  lcoassoc := LinearMap.ext <| bigraded_iSup_induction R grade hInt
    (fun m ↦ ((TensorProduct.assoc R (G →₀ R) (G →₀ R) M).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := G →₀ R)).rTensor M ∘ₗ bigradedLeftCoact R grade hInt) m =
      ((bigradedLeftCoact R grade hInt).lTensor (G →₀ R) ∘ₗ bigradedLeftCoact R grade hInt) m)
    (by simp) (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb]) fun g _ _ hm ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        bigradedLeftCoact_of_mem R grade hInt hm, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        (Finsupp.isGroupLikeElem_single_one R g).comul_eq_tmul_self, TensorProduct.assoc_tmul]
  lcounit := LinearMap.ext <| bigraded_iSup_induction R grade hInt
    (fun m ↦ ((Coalgebra.counit (R := R) (A := G →₀ R)).rTensor M ∘ₗ
        bigradedLeftCoact R grade hInt) m = TensorProduct.mk R R M 1 m)
    (by simp) (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb]) fun g _ _ hm ↦ by
      simp only [LinearMap.comp_apply, bigradedLeftCoact_of_mem R grade hInt hm,
        LinearMap.rTensor_tmul, (Finsupp.isGroupLikeElem_single_one R g).counit_eq_one,
        TensorProduct.mk_apply]

/-- Right `C[G]`-comodule structure on an internally `G × G`-bigraded `R`-module `M`
(`main.tex` L639). -/
@[instance_reducible] noncomputable def rightComoduleOfBigraded (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2) :
    TauCeti.Comodule R (G →₀ R) M where
  coact := bigradedRightCoact R grade hInt
  coassoc := LinearMap.ext <| bigraded_iSup_induction R grade hInt
    (fun m ↦ ((TensorProduct.assoc R M (G →₀ R) (G →₀ R)).toLinearMap ∘ₗ
        (bigradedRightCoact R grade hInt).rTensor (G →₀ R) ∘ₗ bigradedRightCoact R grade hInt) m =
      ((Coalgebra.comul (R := R) (A := G →₀ R)).lTensor M ∘ₗ bigradedRightCoact R grade hInt) m)
    (by simp) (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb]) fun _ g' _ hm ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        bigradedRightCoact_of_mem R grade hInt hm, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        (Finsupp.isGroupLikeElem_single_one R g').comul_eq_tmul_self, TensorProduct.assoc_tmul]
  lTensor_counit_comp_coact := LinearMap.ext <| bigraded_iSup_induction R grade hInt
    (fun m ↦ ((Coalgebra.counit (R := R) (A := G →₀ R)).lTensor M ∘ₗ
        bigradedRightCoact R grade hInt) m = (TensorProduct.mk R M R).flip 1 m)
    (by simp) (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb]) fun _ g' _ hm ↦ by
      simp only [LinearMap.comp_apply, bigradedRightCoact_of_mem R grade hInt hm,
        LinearMap.lTensor_tmul, (Finsupp.isGroupLikeElem_single_one R g').counit_eq_one,
        LinearMap.flip_apply, TensorProduct.mk_apply]

theorem lcoact_ofBigraded_of_mem (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2) {g g' : G} {m : M}
    (hm : m ∈ grade g g') :
    @Coalgebra.LeftComodule.lcoact R (G →₀ R) M _ _ _ _ _ _
        (leftComoduleOfBigraded R grade hInt) m = Finsupp.single g (1 : R) ⊗ₜ[R] m :=
  bigradedLeftCoact_of_mem R grade hInt hm

theorem coact_ofBigraded_of_mem (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2) {g g' : G} {m : M}
    (hm : m ∈ grade g g') :
    @TauCeti.Comodule.coact R (G →₀ R) M _ _ _ _ _ _
        (rightComoduleOfBigraded R grade hInt) m = m ⊗ₜ[R] Finsupp.single g' (1 : R) :=
  bigradedRightCoact_of_mem R grade hInt hm

/-- **Converse of Proposition `\label{4}`** (`main.tex` L639): any internally `G × G`-bigraded
`R`-module `M` carries a canonical `C[G]`-bicomodule structure. -/
theorem bicomoduleOfBigraded (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2) :
    let _ := leftComoduleOfBigraded R grade hInt
    let _ := rightComoduleOfBigraded R grade hInt
    Coalgebra.Bicomodule R (G →₀ R) (G →₀ R) M := by
  let _ := leftComoduleOfBigraded R grade hInt; let _ := rightComoduleOfBigraded R grade hInt
  refine ⟨LinearMap.ext <| bigraded_iSup_induction R grade hInt
    (fun m ↦ ((TensorProduct.assoc R (G →₀ R) M (G →₀ R)).toLinearMap ∘ₗ
        (Coalgebra.LeftComodule.lcoact (R := R) (C := G →₀ R) (M := M)).rTensor (G →₀ R) ∘ₗ
          TauCeti.Comodule.coact (R := R) (C := G →₀ R) (M := M)) m =
      ((TauCeti.Comodule.coact (R := R) (C := G →₀ R) (M := M)).lTensor (G →₀ R) ∘ₗ
        Coalgebra.LeftComodule.lcoact (R := R) (C := G →₀ R) (M := M)) m)
    (by simp) (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb]) fun _ _ _ hx ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [coact_ofBigraded_of_mem R grade hInt hx, lcoact_ofBigraded_of_mem R grade hInt hx,
    LinearMap.rTensor_tmul, lcoact_ofBigraded_of_mem R grade hInt hx, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, coact_ofBigraded_of_mem R grade hInt hx]

/-- The `C[G]`-bicomodule constructed from an internal `G × G`-bigrading recovers the original
homogeneous pieces `grade g g'` (`main.tex` L639). -/
theorem bicomodulePiece_ofBigraded (grade : G → G → Submodule R M)
    (hInt : DirectSum.IsInternal fun p : G × G ↦ grade p.1 p.2) (g g' : G) :
    let _ := leftComoduleOfBigraded R grade hInt
    let _ := rightComoduleOfBigraded R grade hInt
    bicomodulePiece R (G := G) (M := M) g g' = grade g g' := by
  let _ := leftComoduleOfBigraded R grade hInt; let _ := rightComoduleOfBigraded R grade hInt
  have hle : ∀ a b : G, grade a b ≤ bicomodulePiece R (G := G) (M := M) a b := fun a b _ hx ↦
    ⟨lcoact_ofBigraded_of_mem R grade hInt hx, coact_ofBigraded_of_mem R grade hInt hx⟩
  apply le_antisymm _ (hle g g')
  intro m hm
  rw [← show bicomoduleProj R (G := G) (M := M) g g' m = m by
    simpa using bicomoduleProj_of_mem_bicomodulePiece R (g₂ := g) (g₂' := g') hm]
  refine bigraded_iSup_induction R grade hInt
    (fun x ↦ bicomoduleProj R (G := G) (M := M) g g' x ∈ grade g g')
    (by simp) (fun _ _ ha hb ↦ by rw [map_add]; exact (grade g g').add_mem ha hb)
    (fun a b x hx ↦ ?_) m
  rw [bicomoduleProj_of_mem_bicomodulePiece R (g₂ := g) (g₂' := g') (hle a b hx)]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hx
  · exact (grade g g').zero_mem

/-- Round-trip: reconstructing the `C[G]`-bicomodule structure from `bicomodulePiece` of an
existing `C[G]`-bicomodule `M` recovers the original left and right coactions (`main.tex` L639). -/
theorem bicomoduleOfBigraded_bicomodulePiece_eq
    [instL : Coalgebra.LeftComodule R (G →₀ R) M] [instR : TauCeti.Comodule R (G →₀ R) M]
    [Coalgebra.Bicomodule R (G →₀ R) (G →₀ R) M] :
    leftComoduleOfBigraded R (bicomodulePiece R (G := G) (M := M))
        (isInternal_bicomodulePiece R (G := G) (M := M)) = instL ∧
      rightComoduleOfBigraded R (bicomodulePiece R (G := G) (M := M))
        (isInternal_bicomodulePiece R (G := G) (M := M)) = instR := by
  have hInt := isInternal_bicomodulePiece R (G := G) (M := M)
  refine ⟨Coalgebra.LeftComodule.ext <| LinearMap.ext <|
      bigraded_iSup_induction R (bicomodulePiece R (G := G) (M := M)) hInt
        (fun m ↦ @Coalgebra.LeftComodule.lcoact R (G →₀ R) M _ _ _ _ _ _
            (leftComoduleOfBigraded R (bicomodulePiece R (G := G) (M := M)) hInt) m =
          Coalgebra.LeftComodule.lcoact (R := R) (C := G →₀ R) m)
        (by simp) (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
        (fun _ _ _ hx ↦ (lcoact_ofBigraded_of_mem R _ hInt hx).trans
          ((mem_bicomodulePiece_iff R).mp hx).1.symm),
    TauCeti.Comodule.ext <| LinearMap.ext <|
      bigraded_iSup_induction R (bicomodulePiece R (G := G) (M := M)) hInt
        (fun m ↦ @TauCeti.Comodule.coact R (G →₀ R) M _ _ _ _ _ _
            (rightComoduleOfBigraded R (bicomodulePiece R (G := G) (M := M)) hInt) m =
          TauCeti.Comodule.coact (R := R) (C := G →₀ R) m)
        (by simp) (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
        (fun _ _ _ hx ↦ (coact_ofBigraded_of_mem R _ hInt hx).trans
          ((mem_bicomodulePiece_iff R).mp hx).2.symm)⟩

end BigradedToBicomodule

end BicomoduleDecomposition

end Papers.arxiv_2301_08462
