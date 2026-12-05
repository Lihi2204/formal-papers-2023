module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import PaperLib.RepresentationTheory.CharacterTable.Constituents
public import PaperLib.RepresentationTheory.Induction.Gallagher
public import PaperLib.RepresentationTheory.Tensor.InductionCharacter
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_07580.CharacterBasics
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic

import PaperLib.RepresentationTheory.Tensor.External
import PaperLib.RepresentationTheory.Tensor.Power
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.External.Basic
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.RepresentationTheory.Tensor.Induction.Basic

/-!
# Wreath-Product External Tensor Products, Extensions, and Gallagher's Theorem

This module formalizes in Lean under standard Lean axioms the first half of Section 2.1 of
Eugenio Giannelli and Giada Volpato, *Sylow branching coefficients and hook partitions*
(`arXiv:2301.07580v1`):

1. **External tensor products on base groups**: `piExternalFDRep`, simplicity of external tensor
   products over $\mathbb{C}$ (`simple_piExternalFDRep`), classification of simple representations
   of $G^X$ (`exists_iso_piExternalFDRep`), and factorwise character uniqueness
   (`eq_of_prod_irreducibleCharacters_eq`).
2. **Tensor-power extensions and Gallagher's theorem**: `wreathTensorExt`, `wreathTensorExtChar`,
   `wreathExtend`, `wreathExtendChar`, `simple_wreathExtend_iff`, `nonempty_iso_wreathExtend_iff`,
   `wreathExtendChar_eq_iff`, and `gallagher_wreathExtendChar`.
3. **2-cycle trace formula (`[JK, 4.3.9]`)**: `wreathTensorExtChar_apply_swap` and
   `wreathExtendChar_apply_swap` for $G \wr C_2$.

## Main declarations

* `Papers.arxiv_2301_07580.piExternalFDRep`, `Papers.arxiv_2301_07580.wreathTensorExt`,
  `Papers.arxiv_2301_07580.wreathTensorExtChar`, `Papers.arxiv_2301_07580.wreathExtend`,
  `Papers.arxiv_2301_07580.wreathExtendChar`, `Papers.arxiv_2301_07580.quotBaseEquivTop`.
* `Papers.arxiv_2301_07580.simple_piExternalFDRep`,
  `Papers.arxiv_2301_07580.exists_iso_piExternalFDRep`,
  `Papers.arxiv_2301_07580.gallagher_wreathExtendChar`,
  `Papers.arxiv_2301_07580.wreathTensorExtChar_apply_swap`,
  `Papers.arxiv_2301_07580.wreathExtendChar_apply_swap`.

## Source correspondence

* Section 2.1 (`arXiv:2301.07580v1`, lines 150–170): `wreathTensorExt`, `wreathExtend`,
  `wreathExtendChar`, `gallagher_wreathExtendChar`, `wreathTensorExtChar_apply_swap`, and
  `wreathExtendChar_apply_swap`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.PermutationWreathProduct

/-- Base subgroup $D^X \trianglelefteq D \wr_X Q$, defined as the kernel of
`SemidirectProduct.rightHom`. -/
def baseSubgroup {D : Type*} [Group D] {Q : Type*} [Group Q] {X : Type*} [MulAction Q X] :
    Subgroup (PermutationWreathProduct D Q X) :=
  SemidirectProduct.rightHom.ker

/-- The base subgroup is normal in `PermutationWreathProduct D Q X`. -/
instance instNormalBaseSubgroup {D : Type*} [Group D] {Q : Type*} [Group Q] {X : Type*}
    [MulAction Q X] : (baseSubgroup (D := D) (Q := Q) (X := X)).Normal :=
  MonoidHom.normal_ker _

/-- Membership in `baseSubgroup` is equivalent to having trivial top component. -/
@[simp]
theorem mem_baseSubgroup_iff {D : Type*} [Group D] {Q : Type*} [Group Q] {X : Type*}
    [MulAction Q X] (w : PermutationWreathProduct D Q X) :
    w ∈ baseSubgroup (D := D) (Q := Q) (X := X) ↔ w.right = 1 :=
  Iff.rfl

/-- Canonical isomorphism between `baseSubgroup` and the direct power `X → D`. -/
def baseMulEquiv {D : Type*} [Group D] {Q : Type*} [Group Q] {X : Type*} [MulAction Q X] :
    baseSubgroup (D := D) (Q := Q) (X := X) ≃* (X → D) where
  toFun b := b.1.left
  invFun f := ⟨SemidirectProduct.inl f, SemidirectProduct.right_inl (φ := mulAutArrow) f⟩
  left_inv b := Subtype.ext (SemidirectProduct.ext (SemidirectProduct.left_inl b.1.left)
    ((SemidirectProduct.right_inl (φ := mulAutArrow) b.1.left).trans
      ((mem_baseSubgroup_iff b.1).mp b.2).symm))
  right_inv f := SemidirectProduct.left_inl f
  map_mul' a b := by
    funext x
    have ha : a.1.right = 1 := (mem_baseSubgroup_iff a.1).mp a.2
    simp [TauCeti.PermutationWreathProduct.mul_left, ha]

/-- Pointwise evaluation of `baseMulEquiv`. -/
@[simp]
theorem baseMulEquiv_apply {D : Type*} [Group D] {Q : Type*} [Group Q] {X : Type*}
    [MulAction Q X] (b : baseSubgroup (D := D) (Q := Q) (X := X)) :
    baseMulEquiv b = b.1.left :=
  rfl

/-- Pointwise evaluation of `baseMulEquiv.symm`. -/
@[simp]
theorem baseMulEquiv_symm_apply {D : Type*} [Group D] {Q : Type*} [Group Q] {X : Type*}
    [MulAction Q X] (f : X → D) :
    (baseMulEquiv (D := D) (Q := Q) (X := X)).symm f =
      ⟨SemidirectProduct.inl f, SemidirectProduct.right_inl (φ := mulAutArrow) f⟩ :=
  rfl

end TauCeti.PermutationWreathProduct

namespace Papers.arxiv_2301_07580

/-! ### Section 2.1 (Part I): External Tensor Products, Extensions, and Gallagher's Theorem -/

section WreathTensor

private theorem isIrreducible_comp_iff_of_surjective {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ G V) {φ : H →* G}
    (hφ : Function.Surjective φ) :
    Representation.IsIrreducible (σ.comp φ) ↔ Representation.IsIrreducible σ :=
  φ.isIrreducible_comp_surjective_iff hφ σ

/-- The external indexed tensor product $\bigboxtimes_{x \in X} U_x$ on `X → G` with carrier
`⨂[ℂ] x : X, U x` and factorwise action. -/
noncomputable def piExternalFDRep {G : Type*} [Group G] {X : Type} [Fintype X]
    (U : ∀ _ : X, FDRep ℂ G) : FDRep ℂ (X → G) :=
  FDRep.of (Representation.piTensorProduct
    fun x : X ↦ (U x).ρ.comp (Pi.evalMonoidHom (fun _ ↦ G) x))

/-- Unfolding identity for `piExternalFDRep`. -/
theorem piExternalFDRep_def {G : Type*} [Group G] {X : Type} [Fintype X]
    (U : ∀ _ : X, FDRep ℂ G) :
    piExternalFDRep U = FDRep.of (Representation.piTensorProduct
      fun x : X ↦ (U x).ρ.comp (Pi.evalMonoidHom (fun _ ↦ G) x)) := rfl

/-- Character of `piExternalFDRep U`: $(f \mapsto \prod_{x \in X} \chi_{U_x}(f(x)))$. -/
@[simp, grind =]
theorem character_piExternalFDRep {G : Type*} [Group G] {X : Type} [Fintype X]
    (U : ∀ _ : X, FDRep ℂ G) (f : X → G) :
    (piExternalFDRep U).character f = ∏ x : X, (U x).character (f x) := by
  rw [piExternalFDRep_def, FDRep.character_of, Representation.char_piTensorProduct]; rfl

/-- Dimension of `piExternalFDRep U`. -/
@[simp]
theorem finrank_piExternalFDRep {G : Type*} [Group G] {X : Type} [Fintype X]
    (U : ∀ _ : X, FDRep ℂ G) :
    Module.finrank ℂ (piExternalFDRep U) = ∏ x : X, Module.finrank ℂ (U x) := by
  rw [piExternalFDRep_def]
  change Module.finrank ℂ (⨂[ℂ] x : X, U x) = ∏ x : X, Module.finrank ℂ (U x)
  exact PiTensorProduct.finrank_piTensorProduct

private def finConsMulEquiv (G : Type*) [Group G] (n : ℕ) :
    G × (Fin n → G) ≃* (Fin (n + 1) → G) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := Prod.ext (by simp) (by ext i; simp [Fin.tail])
  right_inv f := Fin.cons_self_tail f
  map_mul' p q := funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i

private noncomputable def piExternalFinConsEquiv {G : Type*} [Group G] {n : ℕ}
    (U : ∀ _ : Fin (n + 1), FDRep ℂ G) :
    (Representation.externalTensor (U 0).ρ (piExternalFDRep (fun i : Fin n ↦ U i.succ)).ρ).Equiv
      ((piExternalFDRep U).ρ.comp (finConsMulEquiv G n).toMonoidHom) :=
  Representation.Equiv.mk (PiTensorProduct.finConsEquiv ℂ fun i ↦ U i) fun p ↦ by
    refine TensorProduct.ext (LinearMap.ext fun v₀ ↦ PiTensorProduct.ext <|
      MultilinearMap.ext fun m ↦ ?_)
    have hl : (PiTensorProduct.finConsEquiv ℂ fun i ↦ (U i).V)
        (Representation.externalTensor (U 0).ρ
          (piExternalFDRep fun i : Fin n ↦ U i.succ).ρ p
          (v₀ ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ m :
            (piExternalFDRep fun i : Fin n ↦ U i.succ).V))) =
        PiTensorProduct.tprod ℂ (Fin.cons (α := fun i ↦ (U i).V) ((U 0).ρ p.1 v₀)
          fun i ↦ (U i.succ).ρ (p.2 i) (m i)) := by
      have hsub : ((piExternalFDRep fun i : Fin n ↦ U i.succ).ρ p.2)
          (PiTensorProduct.tprod ℂ m : (piExternalFDRep fun i : Fin n ↦ U i.succ).V) =
          PiTensorProduct.tprod ℂ fun i ↦ (U i.succ).ρ (p.2 i) (m i) := by
        change (Representation.piTensorProduct
            (fun i ↦ (U i.succ).ρ.comp (Pi.evalMonoidHom (fun _ ↦ G) i))) p.2
            (PiTensorProduct.tprod ℂ m) = _
        rw [Representation.piTensorProduct_apply_tprod]; rfl
      have hex := Representation.externalTensor_apply_tmul (U 0).ρ
        (piExternalFDRep fun i : Fin n ↦ U i.succ).ρ p v₀
        (PiTensorProduct.tprod ℂ m : (piExternalFDRep fun i : Fin n ↦ U i.succ).V)
      rw [congrArg (PiTensorProduct.finConsEquiv ℂ fun i ↦ (U i).V) hex, hsub]
      exact PiTensorProduct.finConsEquiv_tmul ℂ (fun i ↦ (U i).V) ((U 0).ρ p.1 v₀)
        (fun i ↦ (U i.succ).ρ (p.2 i) (m i))
    have hr : ((piExternalFDRep U).ρ.comp (finConsMulEquiv G n).toMonoidHom) p
        ((PiTensorProduct.finConsEquiv ℂ fun i ↦ (U i).V)
          (v₀ ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ m : ⨂[ℂ] i : Fin n, (U i.succ).V))) =
        PiTensorProduct.tprod ℂ fun i ↦
          (U i).ρ (Fin.cons (α := fun _ ↦ G) p.1 p.2 i)
            (Fin.cons (α := fun j ↦ (U j).V) v₀ m i) := by
      rw [PiTensorProduct.finConsEquiv_tmul, MonoidHom.comp_apply]
      change (Representation.piTensorProduct
          (fun i ↦ (U i).ρ.comp (Pi.evalMonoidHom (fun _ ↦ G) i))) (finConsMulEquiv G n p)
          (PiTensorProduct.tprod ℂ (Fin.cons (α := fun j ↦ (U j).V) v₀ m)) = _
      rw [Representation.piTensorProduct_apply_tprod]; rfl
    change (PiTensorProduct.finConsEquiv ℂ fun i ↦ (U i).V)
        (Representation.externalTensor (U 0).ρ
          (piExternalFDRep fun i : Fin n ↦ U i.succ).ρ p
          (v₀ ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ m :
            (piExternalFDRep fun i : Fin n ↦ U i.succ).V))) =
      ((piExternalFDRep U).ρ.comp (finConsMulEquiv G n).toMonoidHom) p
        ((PiTensorProduct.finConsEquiv ℂ fun i ↦ (U i).V)
          (v₀ ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ m : ⨂[ℂ] i : Fin n, (U i.succ).V)))
    rw [hl, hr]
    congr 1; funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

private theorem simple_piExternalFDRep_fin {G : Type*} [Group G] :
    ∀ (n : ℕ) (U : ∀ _ : Fin n, FDRep ℂ G), (∀ i, Simple (U i)) → Simple (piExternalFDRep U)
  | 0, U, _ => by
    rw [FDRep.simple_iff_isIrreducible]
    exact Representation.isIrreducible_of_finrank_eq_one _
      (by rw [finrank_piExternalFDRep, Fin.prod_univ_zero])
  | n + 1, U, hU => by
    have _ := simple_piExternalFDRep_fin n (fun i : Fin n ↦ U i.succ) (fun i ↦ hU i.succ)
    have hext := Representation.isIrreducible_externalTensor (U 0).ρ
      (piExternalFDRep (fun i : Fin n ↦ U i.succ)).ρ
      (FDRep.isIrreducible_of_simple (U 0))
      (FDRep.isIrreducible_of_simple (piExternalFDRep (fun i : Fin n ↦ U i.succ)))
    let e := piExternalFinConsEquiv U
    rw [FDRep.simple_iff_isIrreducible]
    exact (isIrreducible_comp_iff_of_surjective _ (finConsMulEquiv G n).surjective).mp
      (Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
        (fun g v ↦ LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v) hext)

/-- Over $\mathbb{C}$, `piExternalFDRep U` of simple representations $U_x$ is simple. -/
theorem simple_piExternalFDRep {G : Type*} [Group G] {X : Type} [Fintype X]
    (U : ∀ _ : X, FDRep ℂ G) (hU : ∀ x, Simple (U x)) : Simple (piExternalFDRep U) := by
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let U' : Fin (Fintype.card X) → FDRep ℂ G := fun i ↦ U (e i)
  have _ : Simple (piExternalFDRep U') := simple_piExternalFDRep_fin _ U' fun i ↦ hU (e i)
  let φ : (X → G) ≃* (Fin (Fintype.card X) → G) :=
    ⟨⟨fun f i ↦ f (e i), fun g x ↦ g (e.symm x), fun f ↦ funext fun x ↦ congrArg f
      (e.apply_symm_apply x), fun g ↦ funext fun i ↦ congrArg g (e.symm_apply_apply i)⟩,
      fun _ _ ↦ rfl⟩
  let E : Representation.Equiv ((piExternalFDRep U').ρ.comp φ.toMonoidHom) (piExternalFDRep U).ρ :=
    Representation.Equiv.mk
      ((PiTensorProduct.reindex ℂ (fun x ↦ (U x).V) e.symm).symm) fun f ↦ by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro m
      change (PiTensorProduct.reindex ℂ (fun x ↦ (U x).V) e.symm).symm
          ((piExternalFDRep U').ρ (φ f) (PiTensorProduct.tprod ℂ m)) =
        (piExternalFDRep U).ρ f ((PiTensorProduct.reindex ℂ (fun x ↦ (U x).V) e.symm).symm
          (PiTensorProduct.tprod ℂ m))
      let m₀ : ∀ x : X, (U x).V := fun x ↦ e.apply_symm_apply x ▸ m (e.symm x)
      have hm : m = fun i ↦ m₀ (e i) := by
        funext i; dsimp [m₀]
        have hrec : ∀ {a b : X} (h : a = b) (v : (U a).V), HEq (h ▸ v) v := fun h v ↦ by
          cases h; rfl
        have his : e.symm (e i) = i := e.symm_apply_apply i
        exact (eq_of_heq ((hrec (e.apply_symm_apply (e i)) (m (e.symm (e i)))).trans
          (by rw [his]))).symm
      rw [hm]
      have hre1 : (PiTensorProduct.reindex ℂ (fun x ↦ (U x).V) e.symm).symm
          (PiTensorProduct.tprod ℂ fun i ↦ m₀ (e i)) = PiTensorProduct.tprod ℂ m₀ :=
        PiTensorProduct.reindex_symm_symm_tprod e m₀
      have hre2 : (PiTensorProduct.reindex ℂ (fun x ↦ (U x).V) e.symm).symm
          (PiTensorProduct.tprod ℂ fun i ↦ (U (e i)).ρ (f (e i)) (m₀ (e i))) =
          PiTensorProduct.tprod ℂ fun x ↦ (U x).ρ (f x) (m₀ x) :=
        PiTensorProduct.reindex_symm_symm_tprod e (fun x ↦ (U x).ρ (f x) (m₀ x))
      have hl : (piExternalFDRep U').ρ (φ f) (PiTensorProduct.tprod ℂ fun i ↦ m₀ (e i)) =
          PiTensorProduct.tprod ℂ fun i ↦ (U (e i)).ρ (f (e i)) (m₀ (e i)) := by
        change Representation.piTensorProduct
            (fun i ↦ (U' i).ρ.comp (Pi.evalMonoidHom (fun _ ↦ G) i)) (φ f)
            (PiTensorProduct.tprod ℂ fun i ↦ m₀ (e i)) = _
        rw [Representation.piTensorProduct_apply_tprod]; rfl
      have hr : (piExternalFDRep U).ρ f (PiTensorProduct.tprod ℂ m₀) =
          PiTensorProduct.tprod ℂ fun x ↦ (U x).ρ (f x) (m₀ x) := by
        change Representation.piTensorProduct
            (fun x ↦ (U x).ρ.comp (Pi.evalMonoidHom (fun _ ↦ G) x)) f
            (PiTensorProduct.tprod ℂ m₀) = _
        rw [Representation.piTensorProduct_apply_tprod]; rfl
      rw [hl, hre2, hre1, hr]
  rw [FDRep.simple_iff_isIrreducible]
  exact Representation.isIrreducible_of_linearEquiv E.toLinearEquiv
    (fun g v ↦ LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' g) v)
    ((isIrreducible_comp_iff_of_surjective _ φ.surjective).mpr (FDRep.isIrreducible_of_simple _))

private theorem exists_iso_piExternalFDRep_fin {G : Type*} [Group G] [Finite G] :
    ∀ (n : ℕ) (A : FDRep ℂ (Fin n → G)) [Simple A],
      ∃ (U : ∀ _ : Fin n, FDRep ℂ G), (∀ i, Simple (U i)) ∧ Nonempty (piExternalFDRep U ≅ A)
  | 0, A, _ => by
    refine ⟨Fin.elim0, fun i ↦ i.elim0, FDRep.nonempty_iso_of_character_eq _ _ (funext fun f ↦ ?_)⟩
    rw [Subsingleton.elim f 1, character_piExternalFDRep, Fin.prod_univ_zero]
    let _ : Invertible (Nat.card (Fin 0 → G) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ
      (FDRep.character_mem_irreducibleCharacters A)
    have hsq := TauCeti.sum_characterDegree_sq_eq_card ℂ (G := Fin 0 → G)
    have hcard : Nat.card (Fin 0 → G) = 1 := by simp
    rw [hcard] at hsq
    have hpos := TauCeti.characterDegree_pos ℂ i
    have hle := Finset.single_le_sum (f := fun j ↦ TauCeti.characterDegree ℂ j ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hdeg : TauCeti.characterDegree ℂ i = 1 := by nlinarith
    rw [← hi, TauCeti.irreducibleCharacter_one, hdeg, Nat.cast_one]
  | n + 1, A, _ => by
    let _ : Invertible (Nat.card G : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let _ : Invertible (Nat.card (Fin n → G) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let A' : FDRep ℂ (G × (Fin n → G)) :=
      (Action.res (FGModuleCat ℂ) (finConsMulEquiv G n).toMonoidHom).obj A
    have : Simple A' := by
      rw [FDRep.simple_iff_isIrreducible]
      exact (isIrreducible_comp_iff_of_surjective A.ρ
        (finConsMulEquiv G n).surjective).mpr (FDRep.isIrreducible_of_simple A)
    obtain ⟨U₀, B, hU₀, hB, ⟨eAB⟩, -⟩ := FDRep.externalTensor_classification A'
    let _ := hB
    obtain ⟨U', hU'simple, ⟨eU'⟩⟩ := exists_iso_piExternalFDRep_fin n B
    refine ⟨Fin.cons U₀ U', Fin.cases hU₀ hU'simple,
      FDRep.nonempty_iso_of_character_eq _ _ (funext fun f ↦ ?_)⟩
    have hf : finConsMulEquiv G n (f 0, Fin.tail f) = f := Fin.cons_self_tail f
    calc
      (piExternalFDRep (Fin.cons U₀ U')).character f
        = U₀.character (f 0) * (piExternalFDRep U').character (Fin.tail f) := by
          rw [character_piExternalFDRep, Fin.prod_univ_succ, character_piExternalFDRep]
          simp [Fin.tail]
      _ = U₀.character (f 0) * B.character (Fin.tail f) := by
          rw [congrFun (FDRep.char_iso eU') (Fin.tail f)]
      _ = (FDRep.of (Representation.externalTensor U₀.ρ B.ρ)).character (f 0, Fin.tail f) := by
          rw [FDRep.character_of, Representation.char_externalTensor]; rfl
      _ = A'.character (f 0, Fin.tail f) :=
          congrFun (FDRep.char_iso eAB.symm) (f 0, Fin.tail f)
      _ = A.character f := by
          change A.character (finConsMulEquiv G n (f 0, Fin.tail f)) = A.character f; rw [hf]

/-- Every simple representation of `X → G` over $\mathbb{C}$ is isomorphic to
`piExternalFDRep U` for simple representations $U_x$ of $G$. -/
theorem exists_iso_piExternalFDRep {G : Type*} [Group G] [Finite G] {X : Type} [Fintype X]
    (A : FDRep ℂ (X → G)) [Simple A] :
    ∃ (U : ∀ _ : X, FDRep ℂ G), (∀ x, Simple (U x)) ∧ Nonempty (piExternalFDRep U ≅ A) := by
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let φ : (Fin (Fintype.card X) → G) ≃* (X → G) :=
    ⟨⟨fun f x ↦ f (e.symm x), fun g i ↦ g (e i), fun f ↦ funext fun i ↦ congrArg f
      (e.symm_apply_apply i), fun g ↦ funext fun x ↦ congrArg g (e.apply_symm_apply x)⟩,
      fun _ _ ↦ rfl⟩
  let A' : FDRep ℂ (Fin (Fintype.card X) → G) :=
    (Action.res (FGModuleCat ℂ) φ.toMonoidHom).obj A
  have : Simple A' := by
    rw [FDRep.simple_iff_isIrreducible]
    exact (isIrreducible_comp_iff_of_surjective A.ρ φ.surjective).mpr
      (FDRep.isIrreducible_of_simple A)
  obtain ⟨U', hU', ⟨eA'⟩⟩ := exists_iso_piExternalFDRep_fin (Fintype.card X) A'
  refine ⟨fun x ↦ U' (e.symm x), fun x ↦ hU' (e.symm x),
    FDRep.nonempty_iso_of_character_eq _ _ (funext fun g ↦ ?_)⟩
  have hchar := congrFun (FDRep.char_iso eA') (φ.symm g)
  change (piExternalFDRep U').character (φ.symm g) = A.character (φ (φ.symm g)) at hchar
  rw [φ.apply_symm_apply] at hchar
  rw [← hchar, character_piExternalFDRep, character_piExternalFDRep]
  refine (Equiv.prod_comp e (fun x ↦ (U' (e.symm x)).character (g x))).symm.trans ?_
  exact Finset.prod_congr rfl fun i _ ↦ by
    change (U' (e.symm (e i))).character (g (e i)) = (U' i).character (g (e i))
    rw [e.symm_apply_apply]

/-- Factorwise character uniqueness for external products of irreducible characters on `X → G`. -/
theorem eq_of_prod_irreducibleCharacters_eq {G : Type*} [Group G] [Finite G]
    {X : Type} [Fintype X] {φ ψ : X → G → ℂ}
    (hφ : ∀ x, φ x ∈ TauCeti.irreducibleCharacters ℂ G)
    (hψ : ∀ x, ψ x ∈ TauCeti.irreducibleCharacters ℂ G)
    (hprod : ∀ f : X → G, (∏ x : X, φ x (f x)) = ∏ x : X, ψ x (f x)) (x : X) :
    φ x = ψ x := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨U, hUsimple, hUchar⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters (hφ x)
  obtain ⟨W, hWsimple, hWchar⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters (hψ x)
  let _ := hUsimple; let _ := hWsimple
  let c₁ : ℂ := ∏ y ∈ Finset.univ.erase x, φ y 1
  let c₂ : ℂ := ∏ y ∈ Finset.univ.erase x, ψ y 1
  have hc₁ : c₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ ↦ by
    obtain ⟨d, hdpos, heq⟩ := exists_pos_degree_of_mem_irreducibleCharacters (hφ y)
    rw [heq, Nat.cast_ne_zero]; omega
  have heval (g : G) : c₁ * U.character g = c₂ * W.character g := by
    let f₀ : X → G := fun y ↦ if y = x then g else 1
    have h := hprod f₀
    rw [← Finset.mul_prod_erase Finset.univ (fun y ↦ φ y (f₀ y)) (Finset.mem_univ x),
      ← Finset.mul_prod_erase Finset.univ (fun y ↦ ψ y (f₀ y)) (Finset.mem_univ x)] at h
    have hx₀ : f₀ x = g := ite_eq_left rfl
    have he₁ : (∏ y ∈ Finset.univ.erase x, φ y (f₀ y)) = c₁ :=
      Finset.prod_congr rfl fun y hy ↦ by simp [f₀, Finset.ne_of_mem_erase hy]
    have he₂ : (∏ y ∈ Finset.univ.erase x, ψ y (f₀ y)) = c₂ :=
      Finset.prod_congr rfl fun y hy ↦ by simp [f₀, Finset.ne_of_mem_erase hy]
    rw [hx₀, he₁, he₂, ← hUchar, ← hWchar] at h
    linear_combination h
  have hpair : c₁ * TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofFDRep U)
      (TauCeti.ClassFunction.ofFDRep U) =
      c₂ * TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofFDRep W)
        (TauCeti.ClassFunction.ofFDRep U) := by
    rw [TauCeti.ClassFunction.characterPairing_ofFDRep,
      TauCeti.ClassFunction.characterPairing_ofFDRep, mul_left_comm c₁, mul_left_comm c₂]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← mul_assoc c₁, ← mul_assoc c₂, heval g]
  rw [TauCeti.ClassFunction.characterPairing_ofFDRep_self, mul_one] at hpair
  have hWU_ne := right_ne_zero_of_mul (hpair ▸ hc₁)
  by_contra hne
  exact hWU_ne (TauCeti.ClassFunction.characterPairing_ofFDRep_eq_zero W U
    ⟨fun e ↦ hne (by rw [← hUchar, ← hWchar, FDRep.char_iso e])⟩)

/-- Canonical homomorphism from a permutation wreath product into the full permutation wreath
product `TauCeti.WreathProduct G X`. -/
def toFullWreathHom {G H : Type*} [Group G] [Group H] {X : Type*} [MulAction H X] :
    TauCeti.PermutationWreathProduct G H X →* TauCeti.WreathProduct G X :=
  SemidirectProduct.map (MonoidHom.id (X → G)) (MulAction.toPermHom H X) fun _ ↦ rfl

/-- Left component of `toFullWreathHom`. -/
@[simp]
theorem toFullWreathHom_left {G H : Type*} [Group G] [Group H] {X : Type*} [MulAction H X]
    (w : TauCeti.PermutationWreathProduct G H X) : (toFullWreathHom w).left = w.left := rfl

/-- Right component of `toFullWreathHom`. -/
@[simp]
theorem toFullWreathHom_right {G H : Type*} [Group G] [Group H] {X : Type*} [MulAction H X]
    (w : TauCeti.PermutationWreathProduct G H X) :
    (toFullWreathHom w).right = MulAction.toPerm w.right := rfl

/-- Tensor-power extension $\tilde{V} \in \mathrm{FDRep}_{\mathbb{C}}(G \wr_X H)$ of
$V \in \mathrm{FDRep}_{\mathbb{C}}(G)$ on $\bigotimes_{x \in X} V$. -/
noncomputable def wreathTensorExt {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) :
    FDRep ℂ (TauCeti.PermutationWreathProduct G H X) :=
  FDRep.of ((Representation.wreathTensor V.ρ X).comp toFullWreathHom)

/-- Unfolding identity for `wreathTensorExt`. -/
theorem wreathTensorExt_def {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) :
    wreathTensorExt (H := H) (X := X) V =
      FDRep.of ((Representation.wreathTensor V.ρ X).comp toFullWreathHom) := rfl

/-- Action of `wreathTensorExt V` on a pure tensor $\bigotimes_{x \in X} v_x$. -/
@[simp, grind =]
theorem wreathTensorExt_ρ_tprod {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G)
    (w : TauCeti.PermutationWreathProduct G H X) (v : X → V) :
    (wreathTensorExt (H := H) (X := X) V).ρ w
        ((PiTensorProduct.tprod ℂ v : ⨂[ℂ] _ : X, V.V) : wreathTensorExt (H := H) (X := X) V) =
      PiTensorProduct.tprod ℂ fun x : X ↦ V.ρ (w.left x) (v (w.right⁻¹ • x)) := by
  change ((Representation.wreathTensor V.ρ X).comp toFullWreathHom) w
      (PiTensorProduct.tprod ℂ v) = _
  rw [MonoidHom.comp_apply, Representation.wreathTensor_apply_tprod]
  rfl

/-- Dimension of `wreathTensorExt V`: $(\dim_{\mathbb{C}} V)^{|X|}$. -/
@[simp]
theorem finrank_wreathTensorExt {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) :
    Module.finrank ℂ (wreathTensorExt (H := H) (X := X) V) =
      Module.finrank ℂ V ^ Fintype.card X := by
  change Module.finrank ℂ (⨂[ℂ] _ : X, V) = Module.finrank ℂ V ^ Fintype.card X
  rw [PiTensorProduct.finrank_piTensorProduct]; simp

/-- Character-level tensor-power extension $\tilde{\varphi} : G \wr_X H \to \mathbb{C}$, defined by
the cycle-product formula over orbits of `w.right` on `X`. -/
noncomputable def wreathTensorExtChar {G H : Type*} [Group G] [Group H]
    {X : Type*} [Fintype X] [MulAction H X] (φ : G → ℂ)
    (w : TauCeti.PermutationWreathProduct G H X) : ℂ := by
  classical
  let a : TauCeti.WreathProduct G X := toFullWreathHom w
  exact ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) X, φ (a.cycleWord O.out)

/-- The trace character of `wreathTensorExt V` equals `wreathTensorExtChar V.character`. -/
@[simp, grind =]
theorem character_wreathTensorExt {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) :
    (wreathTensorExt (H := H) (X := X) V).character = wreathTensorExtChar V.character := by
  classical
  funext w
  unfold wreathTensorExtChar
  change (Representation.wreathTensor V.ρ X).character (toFullWreathHom w) = _
  exact Representation.char_wreathTensor_eq_prod_rep V.ρ X (toFullWreathHom w) Quotient.out
    fun O ↦ MulAction.orbitRel.Quotient.mem_orbit.mpr (Quotient.out_eq' O)

/-- Value of `(wreathTensorExt V).character` at `1`: $(\chi_V(1))^{|X|}$. -/
theorem character_wreathTensorExt_one {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) :
    (wreathTensorExt (H := H) (X := X) V).character 1 = V.character 1 ^ Fintype.card X := by
  rw [FDRep.char_one, FDRep.char_one, finrank_wreathTensorExt, Nat.cast_pow]

/-- Restricting `wreathTensorExt V` to `baseSubgroup` along `baseMulEquiv.symm` is isomorphic
to `piExternalFDRep (fun _ : X ↦ V)`. -/
theorem res_baseMulEquiv_wreathTensorExt_iso {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) :
    Nonempty (((Action.res (FGModuleCat ℂ)
        TauCeti.PermutationWreathProduct.baseMulEquiv.symm.toMonoidHom).obj
      ((TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X)).resFDRep
        (wreathTensorExt (H := H) (X := X) V))) ≅
      piExternalFDRep (fun _ : X ↦ V)) := by
  refine ⟨LinearEquiv.toFDRepIso (LinearEquiv.refl ℂ (⨂[ℂ] _ : X, V)) fun f z ↦ ?_⟩
  have heq : (Representation.wreathTensor V.ρ X)
      (toFullWreathHom (G := G) (H := H) (SemidirectProduct.inl f)) =
      ((piExternalFDRep (fun _ : X ↦ V)).ρ f : (⨂[ℂ] _ : X, V) →ₗ[ℂ] (⨂[ℂ] _ : X, V)) := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro m
    change (Representation.wreathTensor V.ρ X)
        (toFullWreathHom (G := G) (H := H) (SemidirectProduct.inl f))
        (PiTensorProduct.tprod ℂ m) =
      (Representation.piTensorProduct (fun x ↦ V.ρ.comp (Pi.evalMonoidHom (fun _ ↦ G) x))) f
        (PiTensorProduct.tprod ℂ m)
    rw [Representation.wreathTensor_apply_tprod, Representation.piTensorProduct_apply_tprod]
    congr 1; funext i
    simp only [toFullWreathHom_left, SemidirectProduct.left_inl, toFullWreathHom_right,
      SemidirectProduct.right_inl]
    have h1 : (MulAction.toPerm (1 : H) : Equiv.Perm X).symm i = i := by
      change (1 : H)⁻¹ • i = i; simp
    rw [h1]; rfl
  exact LinearMap.congr_fun heq z

/-- Value of `wreathTensorExtChar φ` on a base-group element `SemidirectProduct.inl f`. -/
@[simp, grind =]
theorem wreathTensorExtChar_inl {G H : Type*} [Group G] [Group H]
    {X : Type*} [Fintype X] [MulAction H X] (φ : G → ℂ) (f : X → G) :
    wreathTensorExtChar (H := H) (X := X) φ (SemidirectProduct.inl f) = ∏ x : X, φ (f x) := by
  classical
  unfold wreathTensorExtChar
  let a : TauCeti.WreathProduct G X :=
    toFullWreathHom (SemidirectProduct.inl f : TauCeti.PermutationWreathProduct G H X)
  have ha_right : a.right = 1 := map_one (MulAction.toPermHom H X)
  have horb_card : ∀ x : X, Nat.card (MulAction.orbit (Subgroup.zpowers a.right) x) = 1 :=
    fun x ↦ by
      have : Nonempty (MulAction.orbit (Subgroup.zpowers a.right) x) := ⟨⟨x, 1, one_smul _ _⟩⟩
      have : Subsingleton (MulAction.orbit (Subgroup.zpowers a.right) x) := ⟨fun u v ↦
        Subtype.ext <| by
          obtain ⟨⟨_, ⟨z₁, rfl⟩⟩, hu⟩ := u.2
          obtain ⟨⟨_, ⟨z₂, rfl⟩⟩, hv⟩ := v.2
          rw [← hu, ← hv]; change (a.right ^ z₁) x = (a.right ^ z₂) x
          rw [ha_right, one_zpow, one_zpow]⟩
      exact Nat.card_unique
  have hcw : ∀ x : X, a.cycleWord x = f x := fun x ↦ by
    rw [TauCeti.WreathProduct.cycleWord_def, horb_card x]
    simp [a]
  let eqv : X ≃ MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) X :=
    Equiv.ofBijective Quotient.mk'' ⟨fun x y hxy ↦ by
      obtain ⟨⟨_, ⟨z, rfl⟩⟩, h⟩ := Quotient.exact' hxy
      change (a.right ^ z) y = x at h
      rwa [ha_right, one_zpow, Equiv.Perm.coe_one, id_eq, eq_comm] at h, Quotient.mk''_surjective⟩
  rw [← Equiv.prod_comp eqv fun O ↦ φ (a.cycleWord O.out)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hout : (eqv x).out = x := eqv.injective (Quotient.out_eq' (eqv x))
  rw [hout, hcw x]

/-- Value of `wreathTensorExtChar φ` at `1`: $\varphi(1)^{|X|}$. -/
@[simp]
theorem wreathTensorExtChar_one {G H : Type*} [Group G] [Group H]
    {X : Type*} [Fintype X] [MulAction H X] (φ : G → ℂ) :
    wreathTensorExtChar (H := H) (X := X) φ 1 = φ 1 ^ Fintype.card X := by
  have h1 : (1 : TauCeti.PermutationWreathProduct G H X) = SemidirectProduct.inl 1 := rfl
  rw [h1, wreathTensorExtChar_inl]; simp

/-- Character of `wreathTensorExt V` on `SemidirectProduct.inl f`. -/
theorem character_wreathTensorExt_inl {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) (f : X → G) :
    (wreathTensorExt (H := H) (X := X) V).character (SemidirectProduct.inl f) =
      ∏ x : X, V.character (f x) := by
  rw [character_wreathTensorExt, wreathTensorExtChar_inl]

/-- When $V$ is simple, the restriction of `wreathTensorExt V` to `baseSubgroup` is simple. -/
theorem simple_resFDRep_baseSubgroup_wreathTensorExt {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) [Simple V] :
    Simple ((TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X)).resFDRep
      (wreathTensorExt (H := H) (X := X) V)) := by
  obtain ⟨e⟩ := res_baseMulEquiv_wreathTensorExt_iso (H := H) (X := X) V
  have _ : Simple (piExternalFDRep (fun _ : X ↦ V)) := simple_piExternalFDRep _ fun _ ↦ ‹_›
  have hres : Simple ((Action.res (FGModuleCat ℂ)
      TauCeti.PermutationWreathProduct.baseMulEquiv.symm.toMonoidHom).obj
    ((TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X)).resFDRep
      (wreathTensorExt (H := H) (X := X) V))) := Simple.of_iso e
  have hres' : Simple ((TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := H) (X := X)).resFDRep (wreathTensorExt (H := H) (X := X) V)) := by
    rw [FDRep.simple_iff_isIrreducible] at hres ⊢
    exact (isIrreducible_comp_iff_of_surjective _
      TauCeti.PermutationWreathProduct.baseMulEquiv.symm.surjective).mp hres
  exact hres'

/-- When $V$ is simple, `wreathTensorExt V` is simple. -/
instance simple_wreathTensorExt {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) [Simple V] :
    Simple (wreathTensorExt (H := H) (X := X) V) := by
  let B := TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X)
  have _ : Simple (B.resFDRep (wreathTensorExt (H := H) (X := X) V)) :=
    simple_resFDRep_baseSubgroup_wreathTensorExt V
  have hB := FDRep.isIrreducible_of_simple (B.resFDRep (wreathTensorExt (H := H) (X := X) V))
  have _ : Nontrivial (wreathTensorExt (H := H) (X := X) V) := hB.nontrivial
  rw [FDRep.simple_iff_isIrreducible]
  refine ⟨fun W ↦ ?_⟩
  let WB : Subrepresentation (B.resFDRep (wreathTensorExt (H := H) (X := X) V)).ρ :=
    ⟨W.toSubmodule, fun b _ hx ↦ W.apply_mem_toSubmodule b.1 hx⟩
  rcases hB.eq_bot_or_eq_top WB with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg Subrepresentation.toSubmodule h :
        WB.toSubmodule = (⊥ : Subrepresentation _).toSubmodule))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg Subrepresentation.toSubmodule h :
        WB.toSubmodule = (⊤ : Subrepresentation _).toSubmodule))

/-- When $V = \mathrm{FDRep.ofLinearCharacter}(\mu)$, `(wreathTensorExt V).character w` equals
$\prod_{x \in X} \mu(w.\mathrm{left}(x))$ for every $w \in G \wr_X H$. -/
@[simp, grind =]
theorem character_wreathTensorExt_ofLinearCharacter {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (μ : G →* ℂˣ)
    (w : TauCeti.PermutationWreathProduct G H X) :
    (wreathTensorExt (H := H) (X := X) (FDRep.ofLinearCharacter μ)).character w =
      ∏ x : X, (μ (w.left x) : ℂ) := by
  rw [FDRep.ofLinearCharacter_def]
  let V : FDRep ℂ G := FDRep.of (Representation.ofLinearCharacter μ)
  let b : Module.Basis (Fin 1) ℂ V := Module.Basis.singleton (Fin 1) ℂ
  let B : Module.Basis (X → Fin 1) ℂ (wreathTensorExt (H := H) (X := X) V) :=
    Basis.piTensorProduct fun _ : X ↦ b
  rw [FDRep.character, LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace, Fintype.sum_unique,
    Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hB : B default = PiTensorProduct.tprod ℂ fun _ : X ↦ b 0 := by
    change Basis.piTensorProduct (fun _ : X ↦ b) default = _
    rw [Basis.piTensorProduct_apply]; rfl
  have hact : (wreathTensorExt (H := H) (X := X) V).ρ w (B default) =
      (∏ x : X, (μ (w.left x) : ℂ)) • B default := by
    rw [hB, wreathTensorExt_ρ_tprod]
    have hfun : (fun x : X ↦ V.ρ (w.left x) (b 0)) =
        fun x : X ↦ (μ (w.left x) : ℂ) • (b 0) := funext fun x ↦ by
      change Representation.ofLinearCharacter μ (w.left x) (b 0) = (μ (w.left x) : ℂ) * (b 0)
      exact Representation.ofLinearCharacter_apply μ (w.left x) (b 0)
    rw [hfun, MultilinearMap.map_smul_univ]; rfl
  rw [hact, map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same]

/-- Trace formula for `wreathTensorExt V` on $G \wr C_2$ at $\langle f, \mathrm{ofAdd}(1) \rangle$:
$\tilde{\chi}_V(f_0, f_1; \gamma) = \chi_V(f_0 f_1)$. -/
theorem character_wreathTensorExt_zmodTwo_ofAdd_one {G : Type*} [Group G]
    (V : FDRep ℂ G) (f : ZMod 2 → G) :
    (wreathTensorExt (H := Multiplicative (ZMod 2)) (X := ZMod 2) V).character
        ⟨f, Multiplicative.ofAdd 1⟩ = V.character (f 0 * f 1) := by
  classical
  let b := Module.finBasis ℂ V
  let B : Module.Basis (ZMod 2 → Fin (Module.finrank ℂ V)) ℂ
      (wreathTensorExt (H := Multiplicative (ZMod 2)) (X := ZMod 2) V) :=
    Basis.piTensorProduct fun _ : ZMod 2 ↦ b
  let w : TauCeti.PermutationWreathProduct G (Multiplicative (ZMod 2)) (ZMod 2) :=
    ⟨f, Multiplicative.ofAdd 1⟩
  rw [FDRep.character, LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace,
    FDRep.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  let e : (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ≃
      (ZMod 2 → Fin (Module.finrank ℂ V)) :=
    ⟨fun p x ↦ if x = 0 then p.1 else p.2, fun q ↦ (q 0, q 1),
      fun _ ↦ by simp, fun q ↦ funext fun x ↦ by fin_cases x <;> rfl⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hmul : LinearMap.toMatrix b b (V.ρ (f 0 * f 1)) =
      LinearMap.toMatrix b b (V.ρ (f 0)) * LinearMap.toMatrix b b (V.ρ (f 1)) := by
    rw [map_mul, Module.End.mul_eq_comp]
    exact LinearMap.toMatrix_comp b b b (V.ρ (f 0)) (V.ρ (f 1))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, hmul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change B.repr ((wreathTensorExt V).ρ w (B (e (i, j)))) (e (i, j)) = _
  rw [show B (e (i, j)) = (PiTensorProduct.tprod ℂ fun x ↦ b (e (i, j) x) :
      ⨂[ℂ] _ : ZMod 2, V.V) from Basis.piTensorProduct_apply _ _, wreathTensorExt_ρ_tprod]
  change (Basis.piTensorProduct fun _ : ZMod 2 ↦ b).repr
      (PiTensorProduct.tprod ℂ fun x ↦ V.ρ (w.left x) (b (e (i, j) (w.right⁻¹ • x))))
      (e (i, j)) = _
  rw [Basis.piTensorProduct_repr_tprod_apply]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.prod_pair (by decide)]
  have hs0 : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ • (0 : ZMod 2) = 1 := by decide
  have hs1 : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ • (1 : ZMod 2) = 0 := by decide
  change b.repr (V.ρ (f 0) (b (e (i, j) ((Multiplicative.ofAdd (1 : ZMod 2))⁻¹ • 0))))
      (e (i, j) 0) *
    b.repr (V.ρ (f 1) (b (e (i, j) ((Multiplicative.ofAdd (1 : ZMod 2))⁻¹ • 1))))
      (e (i, j) 1) = _
  rw [hs0, hs1]; simp [e, LinearMap.toMatrix_apply]

/-- Character formula for `wreathTensorExtChar φ` at $\langle f, \mathrm{ofAdd}(1) \rangle$. -/
theorem wreathTensorExtChar_zmodTwo_ofAdd_one {G : Type*} [Group G]
    {φ : G → ℂ} (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ G) (f : ZMod 2 → G) :
    wreathTensorExtChar (H := Multiplicative (ZMod 2)) (X := ZMod 2) φ
        ⟨f, Multiplicative.ofAdd 1⟩ = φ (f 0 * f 1) := by
  obtain ⟨V, _, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hφ
  rw [← character_wreathTensorExt, character_wreathTensorExt_zmodTwo_ofAdd_one]

/-- Extended representation $\mathcal{X}(V; W) := \tilde{V} \otimes \mathrm{Infl}_H(W)$ on
`TauCeti.PermutationWreathProduct G H X`. -/
noncomputable def wreathExtend {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) (W : FDRep ℂ H) :
    FDRep ℂ (TauCeti.PermutationWreathProduct G H X) :=
  wreathTensorExt (H := H) (X := X) V ⊗
    (Action.res (FGModuleCat ℂ) SemidirectProduct.rightHom).obj W

/-- Unfolding identity for `wreathExtend`. -/
theorem wreathExtend_def {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) (W : FDRep ℂ H) :
    wreathExtend (X := X) V W = wreathTensorExt (H := H) (X := X) V ⊗
      (Action.res (FGModuleCat ℂ) SemidirectProduct.rightHom).obj W := rfl

/-- Character-level extended wreath character $\mathcal{X}(\varphi; \psi)(w) =
\tilde{\varphi}(w) \cdot \psi(w.\mathrm{right})$. -/
noncomputable def wreathExtendChar {G H : Type*} [Group G] [Group H]
    {X : Type*} [Fintype X] [MulAction H X] (φ : G → ℂ) (ψ : H → ℂ)
    (w : TauCeti.PermutationWreathProduct G H X) : ℂ :=
  wreathTensorExtChar φ w * ψ w.right

/-- Pointwise unfolding of `wreathExtendChar`. -/
@[simp, grind =]
theorem wreathExtendChar_apply {G H : Type*} [Group G] [Group H]
    {X : Type*} [Fintype X] [MulAction H X] (φ : G → ℂ) (ψ : H → ℂ)
    (w : TauCeti.PermutationWreathProduct G H X) :
    wreathExtendChar φ ψ w = wreathTensorExtChar φ w * ψ w.right := rfl

/-- Character of `wreathExtend V W` equals `wreathExtendChar V.character W.character`. -/
@[simp, grind =]
theorem character_wreathExtend {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) (W : FDRep ℂ H) :
    (wreathExtend (X := X) V W).character = wreathExtendChar V.character W.character := by
  funext w
  rw [wreathExtend_def, FDRep.char_tensor, Pi.mul_apply, character_wreathTensorExt,
    FDRep.character_actionRes, SemidirectProduct.rightHom_eq_right, wreathExtendChar_apply]

/-- Dimension of `wreathExtend V W`: $(\dim_{\mathbb{C}} V)^{|X|} \cdot \dim_{\mathbb{C}} W$. -/
@[simp]
theorem finrank_wreathExtend {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) (W : FDRep ℂ H) :
    Module.finrank ℂ (wreathExtend (X := X) V W) =
      Module.finrank ℂ V ^ Fintype.card X * Module.finrank ℂ W := by
  rw [wreathExtend_def]
  change Module.finrank ℂ (wreathTensorExt (H := H) (X := X) V ⊗[ℂ] W) = _
  rw [Module.finrank_tensorProduct, finrank_wreathTensorExt]

/-- Degree of `wreathExtendChar φ ψ` at `1`: $\varphi(1)^{|X|} \cdot \psi(1)$. -/
theorem wreathExtendChar_one {G H : Type*} [Group G] [Group H]
    {X : Type*} [Fintype X] [MulAction H X] (φ : G → ℂ) (ψ : H → ℂ) :
    wreathExtendChar (H := H) (X := X) φ ψ 1 = φ 1 ^ Fintype.card X * ψ 1 := by
  rw [wreathExtendChar_apply, wreathTensorExtChar_one, SemidirectProduct.one_right]

/-- Canonical quotient isomorphism $(G \wr_X H) / B \simeq H$, where $B$ is the base subgroup
`TauCeti.PermutationWreathProduct.baseSubgroup`. -/
noncomputable def quotBaseEquivTop {G H : Type*} [Group G] [Group H]
    {X : Type*} [MulAction H X] :
    (TauCeti.PermutationWreathProduct G H X ⧸
      TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X)) ≃* H :=
  QuotientGroup.quotientKerEquivOfSurjective SemidirectProduct.rightHom fun h ↦
    ⟨SemidirectProduct.inr h, SemidirectProduct.rightHom_inr h⟩

/-- Evaluation of `quotBaseEquivTop` on a coset `QuotientGroup.mk w`. -/
@[simp]
theorem quotBaseEquivTop_mk {G H : Type*} [Group G] [Group H]
    {X : Type*} [MulAction H X] (w : TauCeti.PermutationWreathProduct G H X) :
    quotBaseEquivTop (G := G) (H := H) (X := X) (QuotientGroup.mk w) = w.right := rfl

private noncomputable def inflQuotBaseIsoResRight {G H : Type*} [Group G] [Group H]
    {X : Type} [MulAction H X] (W : FDRep ℂ H) :
    TauCeti.inflFDRep
        (TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X))
        ((Action.res (FGModuleCat ℂ) (quotBaseEquivTop (G := G) (H := H) (X := X)).toMonoidHom).obj
          W) ≅
      (Action.res (FGModuleCat ℂ) SemidirectProduct.rightHom).obj W :=
  LinearEquiv.toFDRepIso (LinearEquiv.refl ℂ W) fun _ _ ↦ rfl

/-- When $V$ is simple, `wreathExtend V W` is simple if and only if $W$ is simple. -/
theorem simple_wreathExtend_iff {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) [Simple V] (W : FDRep ℂ H) :
    Simple (wreathExtend (X := X) V W) ↔ Simple W := by
  let B := TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X)
  let A : FDRep ℂ B := B.resFDRep (wreathTensorExt (H := H) (X := X) V)
  have : Simple A := simple_resFDRep_baseSubgroup_wreathTensorExt V
  have hExt : Nonempty (B.resFDRep (wreathTensorExt (H := H) (X := X) V) ≅ A) := ⟨Iso.refl A⟩
  let WQ :=
    (Action.res (FGModuleCat ℂ) (quotBaseEquivTop (G := G) (H := H) (X := X)).toMonoidHom).obj W
  have hiso : wreathExtend (X := X) V W ≅
      wreathTensorExt (H := H) (X := X) V ⊗ TauCeti.inflFDRep B WQ :=
    Iso.refl _ ⊗ᵢ (inflQuotBaseIsoResRight (G := G) (H := H) (X := X) W).symm
  have hWQ : Simple WQ ↔ Simple W := by
    rw [FDRep.simple_iff_isIrreducible, FDRep.simple_iff_isIrreducible]
    exact isIrreducible_comp_iff_of_surjective W.ρ quotBaseEquivTop.surjective
  constructor
  · intro h
    have _ : Simple (wreathTensorExt (H := H) (X := X) V ⊗ TauCeti.inflFDRep B WQ) :=
      Simple.of_iso hiso.symm
    exact hWQ.mp ((TauCeti.gallagher_simple_tensor_infl_iff hExt WQ).mp inferInstance)
  · intro h
    have _ : Simple (wreathTensorExt (H := H) (X := X) V ⊗ TauCeti.inflFDRep B WQ) :=
      (TauCeti.gallagher_simple_tensor_infl_iff hExt WQ).mpr (hWQ.mpr h)
    exact Simple.of_iso hiso

/-- When $V$ and $W$ are simple, `wreathExtend V W` is simple. -/
instance simple_wreathExtend {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) [Simple V]
    (W : FDRep ℂ H) [Simple W] : Simple (wreathExtend (X := X) V W) :=
  (simple_wreathExtend_iff V W).mpr ‹_›

/-- When $V$ is simple, `wreathExtend V W₁ ≅ wreathExtend V W₂` holds iff `W₁ ≅ W₂`. -/
theorem nonempty_iso_wreathExtend_iff {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] (V : FDRep ℂ G) [Simple V] (W₁ W₂ : FDRep ℂ H) :
    Nonempty (wreathExtend (X := X) V W₁ ≅ wreathExtend (X := X) V W₂) ↔ Nonempty (W₁ ≅ W₂) := by
  let B := TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X)
  let A : FDRep ℂ B := B.resFDRep (wreathTensorExt (H := H) (X := X) V)
  have : Simple A := simple_resFDRep_baseSubgroup_wreathTensorExt V
  have hExt : Nonempty (B.resFDRep (wreathTensorExt (H := H) (X := X) V) ≅ A) := ⟨Iso.refl A⟩
  let WQ₁ :=
    (Action.res (FGModuleCat ℂ) (quotBaseEquivTop (G := G) (H := H) (X := X)).toMonoidHom).obj W₁
  let WQ₂ :=
    (Action.res (FGModuleCat ℂ) (quotBaseEquivTop (G := G) (H := H) (X := X)).toMonoidHom).obj W₂
  have hiso₁ : wreathExtend (X := X) V W₁ ≅
      wreathTensorExt (H := H) (X := X) V ⊗ TauCeti.inflFDRep B WQ₁ :=
    Iso.refl _ ⊗ᵢ (inflQuotBaseIsoResRight (G := G) (H := H) (X := X) W₁).symm
  have hiso₂ : wreathExtend (X := X) V W₂ ≅
      wreathTensorExt (H := H) (X := X) V ⊗ TauCeti.inflFDRep B WQ₂ :=
    Iso.refl _ ⊗ᵢ (inflQuotBaseIsoResRight (G := G) (H := H) (X := X) W₂).symm
  have hWQ : Nonempty (WQ₁ ≅ WQ₂) ↔ Nonempty (W₁ ≅ W₂) :=
    ⟨fun ⟨e⟩ ↦ ⟨by
        let f : W₁.V ≃ₗ[ℂ] W₂.V := FDRep.isoToLinearEquiv (V := WQ₁) (W := WQ₂) e
        refine LinearEquiv.toFDRepIso f fun h v ↦ ?_
        have hc := DFunLike.congr_fun
          (FDRep.Iso.conj_ρ e ((quotBaseEquivTop (G := G) (H := H) (X := X)).symm h)) (f v)
        rw [LinearEquiv.conj_apply] at hc
        change W₂.ρ (quotBaseEquivTop ((quotBaseEquivTop (G := G) (H := H) (X := X)).symm h))
            (f v) =
          f (W₁.ρ (quotBaseEquivTop ((quotBaseEquivTop (G := G) (H := H) (X := X)).symm h))
            (f.symm (f v))) at hc
        rw [quotBaseEquivTop.apply_symm_apply, f.symm_apply_apply] at hc
        exact hc.symm⟩,
     fun ⟨e⟩ ↦ ⟨(Action.res _ quotBaseEquivTop.toMonoidHom).mapIso e⟩⟩
  rw [← hWQ, ← TauCeti.gallagher_nonempty_iso_tensor_infl_iff hExt WQ₁ WQ₂]
  exact ⟨fun ⟨e⟩ ↦ ⟨hiso₁.symm ≪≫ e ≪≫ hiso₂⟩, fun ⟨e⟩ ↦ ⟨hiso₁ ≪≫ e ≪≫ hiso₂.symm⟩⟩

/-- For $\varphi \in \mathrm{Irr}(G)$ and $\psi \in \mathrm{Irr}(H)$,
`wreathExtendChar φ ψ` belongs to `TauCeti.irreducibleCharacters ℂ (G ≀_X H)`. -/
theorem wreathExtendChar_mem_irreducibleCharacters {G H : Type*} [Group G] [Group H]
    {X : Type} [Fintype X] [MulAction H X] {φ : G → ℂ} {ψ : H → ℂ}
    (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ G)
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ H) :
    wreathExtendChar (H := H) (X := X) φ ψ ∈
      TauCeti.irreducibleCharacters ℂ (TauCeti.PermutationWreathProduct G H X) := by
  obtain ⟨V, hV, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hφ
  obtain ⟨W, hW, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hψ
  let _ := hV; let _ := hW
  rw [← character_wreathExtend]
  exact FDRep.character_mem_irreducibleCharacters (wreathExtend (X := X) V W)

/-- Finiteness of `TauCeti.PermutationWreathProduct G H X` for finite $G, H, X$. -/
theorem finite_permWreath {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    {X : Type*} [Finite X] [MulAction H X] :
    Finite (TauCeti.PermutationWreathProduct G H X) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- Injectivity of $\psi \mapsto \mathcal{X}(\varphi; \psi)$ on $\mathrm{Irr}(H)$. -/
theorem wreathExtendChar_eq_iff {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    {X : Type} [Fintype X] [MulAction H X] {φ : G → ℂ}
    (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ G) {ψ₁ ψ₂ : H → ℂ}
    (hψ₁ : ψ₁ ∈ TauCeti.irreducibleCharacters ℂ H)
    (hψ₂ : ψ₂ ∈ TauCeti.irreducibleCharacters ℂ H) :
    wreathExtendChar (H := H) (X := X) φ ψ₁ = wreathExtendChar (H := H) (X := X) φ ψ₂ ↔
      ψ₁ = ψ₂ := by
  let _ : Finite (TauCeti.PermutationWreathProduct G H X) := finite_permWreath
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨V, hV, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hφ
  obtain ⟨W₁, hW₁, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hψ₁
  obtain ⟨W₂, hW₂, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hψ₂
  let _ := hV; let _ := hW₁; let _ := hW₂
  rw [← character_wreathExtend, ← character_wreathExtend] at heq
  obtain ⟨eW⟩ := (nonempty_iso_wreathExtend_iff V W₁ W₂).mp
    (FDRep.nonempty_iso_of_character_eq _ _ heq)
  exact FDRep.char_iso eW

/-- Finite-index instance helper for `baseSubgroup` when $H$ is finite. -/
theorem finiteIndex_baseSubgroup {G H : Type*} [Group G] [Group H] [Finite H]
    {X : Type*} [MulAction H X] :
    (TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X)).FiniteIndex := by
  have : Finite (TauCeti.PermutationWreathProduct G H X ⧸
      TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X)) :=
    Finite.of_equiv H (quotBaseEquivTop (G := G) (H := H) (X := X)).toEquiv.symm
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Gallagher's theorem for wreath products**: for finite $G, H$, finite $H$-set $X$, and
$\varphi \in \mathrm{Irr}(G)$, the irreducible characters of $G \wr_X H$ lying over the diagonal
base character $b \mapsto \prod_{x \in X} \varphi(b_x)$ are precisely
$\{\mathcal{X}(\varphi; \psi) \mid \psi \in \mathrm{Irr}(H)\}$. -/
theorem gallagher_wreathExtendChar {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    {X : Type} [Fintype X] [MulAction H X] {φ : G → ℂ}
    (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ G) :
    let _ : Fintype (TauCeti.PermutationWreathProduct G H X) :=
      @Fintype.ofFinite _ finite_permWreath
    irrLyingOver
        (TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X))
        (fun b ↦ ∏ x : X, φ (TauCeti.PermutationWreathProduct.baseMulEquiv b x)) =
      (fun ψ : H → ℂ ↦ wreathExtendChar (H := H) (X := X) φ ψ) ''
        TauCeti.irreducibleCharacters ℂ H := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Finite (TauCeti.PermutationWreathProduct G H X) := finite_permWreath
  let _ : Fintype (TauCeti.PermutationWreathProduct G H X) := Fintype.ofFinite _
  obtain ⟨V, hV, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hφ
  let _ := hV
  let B := TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X)
  let _ : B.FiniteIndex := finiteIndex_baseSubgroup
  let A : FDRep ℂ B := B.resFDRep (wreathTensorExt (H := H) (X := X) V)
  have _ : Simple A := simple_resFDRep_baseSubgroup_wreathTensorExt V
  have hAchar : A.character =
      fun b : B ↦ ∏ x : X, V.character (TauCeti.PermutationWreathProduct.baseMulEquiv b x) := by
    funext b
    change (wreathTensorExt (H := H) (X := X) V).character b.1 = _
    have hb : SemidirectProduct.inl (TauCeti.PermutationWreathProduct.baseMulEquiv b) = b.1 := by
      simpa using congrArg Subtype.val
        (TauCeti.PermutationWreathProduct.baseMulEquiv.symm_apply_apply b)
    rw [← hb, character_wreathTensorExt_inl]
  rw [← hAchar]
  have hExt : Nonempty (B.resFDRep (wreathTensorExt (H := H) (X := X) V) ≅ A) := ⟨Iso.refl A⟩
  ext χ; constructor
  · intro hχ
    obtain ⟨M, hM, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hχ.1
    let _ := hM
    obtain ⟨UQ, hUQ, ⟨eM⟩⟩ := (TauCeti.gallagher_liesOver_iff hExt M).mp
      ((character_mem_irrLyingOver_iff_liesOver B M A).mp hχ)
    let W : FDRep ℂ H := (Action.res (FGModuleCat ℂ) quotBaseEquivTop.symm.toMonoidHom).obj UQ
    have _ : Simple W := by
      let _ := hUQ; rw [FDRep.simple_iff_isIrreducible]
      exact (isIrreducible_comp_iff_of_surjective UQ.ρ quotBaseEquivTop.symm.surjective).mpr
        (FDRep.isIrreducible_of_simple UQ)
    refine ⟨W.character, FDRep.character_mem_irreducibleCharacters W, ?_⟩
    change wreathExtendChar (H := H) (X := X) V.character W.character = M.character
    rw [← character_wreathExtend]
    let eUQ : (Action.res (FGModuleCat ℂ) quotBaseEquivTop.toMonoidHom).obj W ≅ UQ :=
      LinearEquiv.toFDRepIso (LinearEquiv.refl ℂ UQ) fun q u ↦ by
        change UQ.ρ (quotBaseEquivTop.symm (quotBaseEquivTop q)) u = UQ.ρ q u
        rw [quotBaseEquivTop.symm_apply_apply]
    exact FDRep.char_iso
      ((Iso.refl _ ⊗ᵢ ((inflQuotBaseIsoResRight W).symm ≪≫ TauCeti.inflFDRepIso B eUQ)) ≪≫ eM)
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨W, hW, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hψ
    let _ := hW
    change wreathExtendChar (H := H) (X := X) V.character W.character ∈ irrLyingOver B A.character
    rw [← character_wreathExtend, character_mem_irrLyingOver_iff_liesOver]
    let WQ :=
      (Action.res (FGModuleCat ℂ) (quotBaseEquivTop (G := G) (H := H) (X := X)).toMonoidHom).obj W
    have hWQ : Simple WQ := by
      rw [FDRep.simple_iff_isIrreducible]
      exact (isIrreducible_comp_iff_of_surjective W.ρ quotBaseEquivTop.surjective).mpr
        (FDRep.isIrreducible_of_simple W)
    exact (TauCeti.gallagher_liesOver_iff hExt (wreathExtend (X := X) V W)).mpr
      ⟨WQ, hWQ, ⟨Iso.refl _ ⊗ᵢ inflQuotBaseIsoResRight (G := G) (H := H) (X := X) W⟩⟩

/-- For $G \wr C_2$ (with $C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ acting by
translation on $\mathbb{Z}/2\mathbb{Z}$), the tensor-power extension character $\tilde{\varphi}$
evaluates on $(h, 1; \gamma)$ (where $\gamma = \mathrm{Multiplicative.ofAdd}\ 1$) to $\varphi(h)$
(James--Kerber, 4.3.9). -/
theorem wreathTensorExtChar_apply_swap {G : Type*} [Group G]
    {φ : G → ℂ} (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ G) (h : G) :
    wreathTensorExtChar (H := Multiplicative (ZMod 2)) (X := ZMod 2) φ
      ⟨fun x : ZMod 2 ↦ if x = 0 then h else 1, Multiplicative.ofAdd (1 : ZMod 2)⟩ = φ h := by
  rw [wreathTensorExtChar_zmodTwo_ofAdd_one hφ]
  simp

/-- For $G \wr C_2$, the extended character $\mathcal{X}(\varphi; \psi)$ evaluates on
$(h, 1; \gamma)$ to $\varphi(h) \cdot \psi(\gamma)$ (James--Kerber, 4.3.9). -/
theorem wreathExtendChar_apply_swap {G : Type*} [Group G]
    {φ : G → ℂ} (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ G)
    (ψ : Multiplicative (ZMod 2) → ℂ) (h : G) :
    wreathExtendChar (H := Multiplicative (ZMod 2)) (X := ZMod 2) φ ψ
      ⟨fun x : ZMod 2 ↦ if x = 0 then h else 1, Multiplicative.ofAdd (1 : ZMod 2)⟩ =
      φ h * ψ (Multiplicative.ofAdd (1 : ZMod 2)) := by
  rw [wreathExtendChar_apply, wreathTensorExtChar_apply_swap hφ]

end WreathTensor

end Papers.arxiv_2301_07580
