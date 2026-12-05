module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Merlin Bumpus, Sophie Libkind,
   Jordy Lopez Garcia, Layla Sorkatti, Samuel Tenka, "Additive Invariants of Open Petri Nets",
   arXiv:2303.01643, https://arxiv.org/abs/2303.01643, DOI:
   https://doi.org/10.46298/compositionality-7-4. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.DecoratedCospan.HypergraphGen
public import Papers.arxiv_2303_01643.OpenPetri

/-!
# Transitionless Generators, Boundary Nets, and Body Nets

This module formalizes transitionless Frobenius generators, boundary open Petri nets and mope nets,
Remark 2.4 identities, Lemma 2.2 (`generating_transitionless_petris`), body nets `𝒫_{m,n}` and
`𝒫_β`, and Remark 2.10 splitting of single-transition identity-cospan nets.

## Main declarations

* `Papers.arxiv_2303_01643.OPetri.mu`, `eta`, `delta`, `epsilon`, `muTensor`, `deltaTensor`,
  `boundaryEta`, `boundaryEpsilon`, `TransitionlessTensorGen`, `generating_transitionless_petris`.
* `Papers.arxiv_2303_01643.MOPetri.boundaryEta`, `boundaryEpsilon`, `equivIso`,
  `boundaryEta_succ_factor`, `boundaryEpsilon_succ_factor`, `comp_eq_tensor_of_empty`.
* `Papers.arxiv_2303_01643.OPetri.idCospanRep`, `bodyNetMN`, `bodyNet`,
  `mk_idCospanRep_single_trans_eq_bodyNet_tensor_id`, `MOPetri.bodyNetMN`, `MOPetri.bodyNet`,
  `MOPetri.mk_idCospanRep_single_trans_eq_bodyNet_tensor_id`.

## Source correspondence

* `arXiv:2303.01643` (`02-opetri.tex` §§2.2–2.3, version compiled
  February 9, 2024):
  - `02-opetri.tex`: transitionless generators, boundary nets, body nets.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01643

open CategoryTheory Category Limits MonoidalCategory FintypeCat PaperLib PaperLib.FintypeCat
  PaperLib.CategoryTheory

attribute [local simp, local grind =] OpenPetriIso.src_comm OpenPetriIso.tgt_comm
attribute [local simp, local grind =]
  PetriNet.FixedSpeciesIso.src_comm PetriNet.FixedSpeciesIso.tgt_comm
attribute [local simp, local grind =] PetriNet.Iso.src_comm PetriNet.Iso.tgt_comm
private lemma mapDomain_comp_eq {α β γ : Type*} (v : α →₀ ℕ) (f : α → β) (g : β → γ)
    (h : α → γ) (heq : ∀ x, g (f x) = h x) : (v.mapDomain f).mapDomain g = v.mapDomain h := by
  rw [← Finsupp.mapDomain_fun_comp]; exact congrArg v.mapDomain (funext heq)

/-! ### Part 1: Transitionless Generators, Boundary Nets, and Remark `rem01` -/

section TransitionlessAndBoundary

namespace OPetri

/-- Transitionless Frobenius multiplication open Petri net `μ = (2 → 1 ← 1, 0_1)`. -/
noncomputable def mu : OPetri.of (finObj.{0} 2) ⟶ OPetri.of (finObj.{0} 1) :=
  ofCospan.map cospanMu.{0}

/-- Transitionless Frobenius unit open Petri net `η = (0 → 1 ← 1, 0_1)`. -/
noncomputable def eta : OPetri.of (finObj.{0} 0) ⟶ OPetri.of (finObj.{0} 1) :=
  ofCospan.map cospanEta.{0}

/-- Transitionless Frobenius comultiplication open Petri net `δ = (1 → 1 ← 2, 0_1)`. -/
noncomputable def delta : OPetri.of (finObj.{0} 1) ⟶ OPetri.of (finObj.{0} 2) :=
  ofCospan.map cospanDelta.{0}

/-- Transitionless Frobenius counit open Petri net `ε = (1 → 1 ← 0, 0_1)`. -/
noncomputable def epsilon : OPetri.of (finObj.{0} 1) ⟶ OPetri.of (finObj.{0} 0) :=
  ofCospan.map cospanEpsilon.{0}

/-- Tensor-product form of Frobenius multiplication `1 ⊗ 1 ⟶ 1` in `OPetri`. -/
noncomputable def muTensor :
    OPetri.of (finObj.{0} 1) ⊗ OPetri.of (finObj.{0} 1) ⟶ OPetri.of (finObj.{0} 1) :=
  ofCospan.map cospanMuTensor.{0}

/-- Tensor-product form of Frobenius comultiplication `1 ⟶ 1 ⊗ 1` in `OPetri`. -/
noncomputable def deltaTensor :
    OPetri.of (finObj.{0} 1) ⟶ OPetri.of (finObj.{0} 1) ⊗ OPetri.of (finObj.{0} 1) :=
  ofCospan.map cospanDeltaTensor.{0}

/-- Boundary creation open Petri net `η_S = (0 → S ← S, 0_S)`. -/
noncomputable def boundaryEta (S : FintypeCat.{0}) : OPetri.of (finObj.{0} 0) ⟶ OPetri.of S :=
  ofCospan.map (FintypeCat.boundaryEta S)

/-- Boundary annihilation open Petri net `ε_S = (S → S ← 0, 0_S)`. -/
noncomputable def boundaryEpsilon (S : FintypeCat.{0}) : OPetri.of S ⟶ OPetri.of (finObj.{0} 0) :=
  ofCospan.map (FintypeCat.boundaryEpsilon S)

theorem mu_def : mu = ofCospan.map cospanMu.{0} := (rfl)
theorem eta_def : eta = ofCospan.map cospanEta.{0} := (rfl)
theorem delta_def : delta = ofCospan.map cospanDelta.{0} := (rfl)
theorem epsilon_def : epsilon = ofCospan.map cospanEpsilon.{0} := (rfl)
theorem muTensor_def : muTensor = ofCospan.map cospanMuTensor.{0} := (rfl)
theorem deltaTensor_def : deltaTensor = ofCospan.map cospanDeltaTensor.{0} := (rfl)
theorem boundaryEta_def (S : FintypeCat.{0}) :
    boundaryEta S = ofCospan.map (FintypeCat.boundaryEta S) := (rfl)
theorem boundaryEpsilon_def (S : FintypeCat.{0}) :
    boundaryEpsilon S = ofCospan.map (FintypeCat.boundaryEpsilon S) := (rfl)

/-- Representative presentation of `OPetri.boundaryEta S`. -/
theorem boundaryEta_eq_mk (S : FintypeCat.{0}) :
    boundaryEta S =
      mk (X := OPetri.of (finObj.{0} 0)) (Y := OPetri.of S)
        (OpenPetriRep.ofCospan ⟨S, initialHom S, 𝟙 S⟩) := by
  rw [boundaryEta_def, FintypeCat.boundaryEta_eq_mk, ofCospan_mk]

/-- Representative presentation of `OPetri.boundaryEpsilon S`. -/
theorem boundaryEpsilon_eq_mk (S : FintypeCat.{0}) :
    boundaryEpsilon S =
      mk (X := OPetri.of S) (Y := OPetri.of (finObj.{0} 0))
        (OpenPetriRep.ofCospan ⟨S, 𝟙 S, initialHom S⟩) := by
  rw [boundaryEpsilon_def, FintypeCat.boundaryEpsilon_eq_mk, ofCospan_mk]

/-- `OPetri.boundaryEta S` is transitionless. -/
theorem isTransitionless_boundaryEta (S : FintypeCat.{0}) : isTransitionless (boundaryEta S) :=
  (isTransitionless_iff_exists_ofCospan _).mpr ⟨FintypeCat.boundaryEta S, rfl⟩

/-- `OPetri.boundaryEpsilon S` is transitionless. -/
theorem isTransitionless_boundaryEpsilon (S : FintypeCat.{0}) :
    isTransitionless (boundaryEpsilon S) :=
  (isTransitionless_iff_exists_ofCospan _).mpr ⟨FintypeCat.boundaryEpsilon S, rfl⟩

/-- `OPetri.boundaryEta S` is monic. -/
theorem isMonicOpenPetri_boundaryEta (S : FintypeCat.{0}) :
    isMonicOpenPetri (boundaryEta S) := by
  rw [boundaryEta_eq_mk, isMonicOpenPetri_mk, OpenPetriRep.isMonic_iff]
  exact ⟨fun x _ ↦ Fin.elim0 x.down, Function.injective_id⟩

/-- `OPetri.boundaryEpsilon S` is monic. -/
theorem isMonicOpenPetri_boundaryEpsilon (S : FintypeCat.{0}) :
    isMonicOpenPetri (boundaryEpsilon S) := by
  rw [boundaryEpsilon_eq_mk, isMonicOpenPetri_mk, OpenPetriRep.isMonic_iff]
  exact ⟨Function.injective_id, fun x _ ↦ Fin.elim0 x.down⟩

/-- Conjugation relation `muTensor = (isoOfEquiv finTwoEquiv).hom ≫ mu`. -/
theorem muTensor_eq_iso_comp_mu :
    muTensor =
      (isoOfEquiv (X := OPetri.of (finObj.{0} 1) ⊗ OPetri.of (finObj.{0} 1))
        (Y := OPetri.of (finObj.{0} 2)) finTwoEquiv).hom ≫ mu := by
  rw [muTensor_def, cospanMuTensor_def, ofCospan.map_comp, mu_def, isoOfEquiv_def,
    Functor.mapIso_hom]; rfl

/-- Conjugation relation `deltaTensor = delta ≫ (isoOfEquiv finTwoEquiv).inv`. -/
theorem deltaTensor_eq_delta_comp_iso :
    deltaTensor =
      delta ≫ (isoOfEquiv (X := OPetri.of (finObj.{0} 1) ⊗ OPetri.of (finObj.{0} 1))
        (Y := OPetri.of (finObj.{0} 2)) finTwoEquiv).inv := by
  rw [deltaTensor_def, cospanDeltaTensor_eq_comp_inv, ofCospan.map_comp, delta_def,
    isoOfEquiv_def, Functor.mapIso_inv]; rfl

@[simp, grind =] theorem boundaryEta_finOne : boundaryEta (finObj.{0} 1) = eta := by
  rw [boundaryEta_def, boundaryEta_finObj_one, eta_def]

@[simp, grind =] theorem boundaryEpsilon_finOne : boundaryEpsilon (finObj.{0} 1) = epsilon := by
  rw [boundaryEpsilon_def, boundaryEpsilon_finObj_one, epsilon_def]

@[simp, grind =] theorem delta_comp_mu : delta ≫ mu = 𝟙 (OPetri.of (finObj.{0} 1)) :=
  (ofCospan.map_comp cospanDelta.{0} cospanMu.{0}).symm.trans
    ((congrArg ofCospan.map cospanDelta_comp_cospanMu.{0}).trans (ofCospan.map_id _))

@[simp, grind =] theorem boundaryEta_two_comp_mu : boundaryEta (finObj.{0} 2) ≫ mu = eta :=
  (ofCospan.map_comp (FintypeCat.boundaryEta (finObj.{0} 2)) cospanMu.{0}).symm.trans
    (congrArg ofCospan.map boundaryEta_finObj_two_comp_mu.{0})

@[simp, grind =] theorem delta_comp_boundaryEpsilon_two :
    delta ≫ boundaryEpsilon (finObj.{0} 2) = epsilon :=
  (ofCospan.map_comp cospanDelta.{0} (FintypeCat.boundaryEpsilon (finObj.{0} 2))).symm.trans
    (congrArg ofCospan.map cospanDelta_comp_boundaryEpsilon_finObj_two.{0})

/-- Disjoint-union law for `OPetri.boundaryEta`:
`(λ_ 0).inv ≫ (boundaryEta S ⊗ₘ boundaryEta T) = boundaryEta (of (S ⊕ T))`. -/
theorem boundaryEta_sum (S T : FintypeCat.{0}) :
    (λ_ (OPetri.of (finObj.{0} 0))).inv ≫ (boundaryEta S ⊗ₘ boundaryEta T) =
      boundaryEta (FintypeCat.of (S ⊕ T)) := by
  have hL : (λ_ (OPetri.of (finObj.{0} 0))).inv =
      ofCospan.map (λ_ (Cospan.of (finObj.{0} 0))).inv := by
    rw [Cospan.leftUnitor_inv_eq]
    change (isoOfEquiv _).inv = _
    rw [isoOfEquiv_def, Functor.mapIso_inv]
  have hT : boundaryEta S ⊗ₘ boundaryEta T =
      ofCospan.map (FintypeCat.boundaryEta S ⊗ₘ FintypeCat.boundaryEta T) :=
    (ofCospan_map_tensor (FintypeCat.boundaryEta S) (FintypeCat.boundaryEta T)).symm
  exact (congrArg₂ (· ≫ ·) hL hT).trans
    ((ofCospan.map_comp _ _).symm.trans (congrArg ofCospan.map (FintypeCat.boundaryEta_sum S T)))

/-- Disjoint-union law for `OPetri.boundaryEpsilon`:
`(boundaryEpsilon S ⊗ₘ boundaryEpsilon T) ≫ (λ_ 0).hom = boundaryEpsilon (of (S ⊕ T))`. -/
theorem boundaryEpsilon_sum (S T : FintypeCat.{0}) :
    (boundaryEpsilon S ⊗ₘ boundaryEpsilon T) ≫ (λ_ (OPetri.of (finObj.{0} 0))).hom =
      boundaryEpsilon (FintypeCat.of (S ⊕ T)) := by
  have hL : (λ_ (OPetri.of (finObj.{0} 0))).hom =
      ofCospan.map (λ_ (Cospan.of (finObj.{0} 0))).hom := by
    rw [Cospan.leftUnitor_hom_eq, OPetri.leftUnitor_hom_eq, isoOfEquiv_def, Functor.mapIso_hom]
  have hT : boundaryEpsilon S ⊗ₘ boundaryEpsilon T =
      ofCospan.map (FintypeCat.boundaryEpsilon S ⊗ₘ FintypeCat.boundaryEpsilon T) :=
    (ofCospan_map_tensor (FintypeCat.boundaryEpsilon S) (FintypeCat.boundaryEpsilon T)).symm
  exact (congrArg₂ (· ≫ ·) hT hL).trans
    ((ofCospan.map_comp _ _).symm.trans
      (congrArg ofCospan.map (FintypeCat.boundaryEpsilon_sum S T)))

/-- `n`-fold tensor product `η_1 ⊕ ⋯ ⊕ η_1 : 0 ⟶ finTensor n` in `OPetri`. -/
noncomputable def iterBoundaryEta :
    (n : ℕ) → (OPetri.of (finObj.{0} 0) ⟶ OPetri.of (finTensor.{0} n).asFintype)
  | 0 => 𝟙 (OPetri.of (finObj.{0} 0))
  | n + 1 => (λ_ (OPetri.of (finObj.{0} 0))).inv ≫ (iterBoundaryEta n ⊗ₘ eta)

/-- `n`-fold tensor product `ε_1 ⊕ ⋯ ⊕ ε_1 : finTensor n ⟶ 0` in `OPetri`. -/
noncomputable def iterBoundaryEpsilon :
    (n : ℕ) → (OPetri.of (finTensor.{0} n).asFintype ⟶ OPetri.of (finObj.{0} 0))
  | 0 => 𝟙 (OPetri.of (finObj.{0} 0))
  | n + 1 => (iterBoundaryEpsilon n ⊗ₘ epsilon) ≫ (λ_ (OPetri.of (finObj.{0} 0))).hom

@[simp, grind =] theorem iterBoundaryEta_zero :
    iterBoundaryEta 0 = 𝟙 (OPetri.of (finObj.{0} 0)) := (rfl)
@[simp, grind =] theorem iterBoundaryEta_succ (n : ℕ) :
    iterBoundaryEta (n + 1) =
      (λ_ (OPetri.of (finObj.{0} 0))).inv ≫ (iterBoundaryEta n ⊗ₘ eta) := (rfl)
@[simp, grind =] theorem iterBoundaryEpsilon_zero :
    iterBoundaryEpsilon 0 = 𝟙 (OPetri.of (finObj.{0} 0)) := (rfl)
@[simp, grind =] theorem iterBoundaryEpsilon_succ (n : ℕ) :
    iterBoundaryEpsilon (n + 1) =
      (iterBoundaryEpsilon n ⊗ₘ epsilon) ≫ (λ_ (OPetri.of (finObj.{0} 0))).hom := (rfl)

/-- The `n`-fold tensor product of `η_1` equals `boundaryEta (finTensor n)`. -/
theorem iterBoundaryEta_eq_boundaryEta (n : ℕ) :
    iterBoundaryEta n = boundaryEta (finTensor.{0} n).asFintype := by
  induction n with
  | zero =>
    rw [iterBoundaryEta_zero, boundaryEta_eq_mk, id_eq_mk]
    exact (mk_eq_mk_iff _ _).mpr ⟨⟨⟨Equiv.refl _, fun x ↦ Fin.elim0 x.down, fun _ ↦ rfl⟩,
      Equiv.refl _, fun τ ↦ Fin.elim0 τ.down, fun τ ↦ Fin.elim0 τ.down⟩⟩
  | succ n ih =>
    rw [iterBoundaryEta_succ, ih, ← boundaryEta_finOne, boundaryEta_sum]; rfl

/-- The `n`-fold tensor product of `ε_1` equals `boundaryEpsilon (finTensor n)`. -/
theorem iterBoundaryEpsilon_eq_boundaryEpsilon (n : ℕ) :
    iterBoundaryEpsilon n = boundaryEpsilon (finTensor.{0} n).asFintype := by
  induction n with
  | zero =>
    rw [iterBoundaryEpsilon_zero, boundaryEpsilon_eq_mk, id_eq_mk]
    exact (mk_eq_mk_iff _ _).mpr ⟨⟨⟨Equiv.refl _, fun _ ↦ rfl, fun x ↦ Fin.elim0 x.down⟩,
      Equiv.refl _, fun τ ↦ Fin.elim0 τ.down, fun τ ↦ Fin.elim0 τ.down⟩⟩
  | succ n ih =>
    rw [iterBoundaryEpsilon_succ, ih, ← boundaryEpsilon_finOne, boundaryEpsilon_sum]; rfl

/-- Postcomposing `boundaryEta S` with `(isoOfEquiv e).hom` yields `boundaryEta T`. -/
theorem boundaryEta_comp_isoOfEquiv_hom {S T : FintypeCat.{0}} (e : S ≃ T) :
    boundaryEta S ≫ (isoOfEquiv (X := OPetri.of S) (Y := OPetri.of T) e).hom =
      boundaryEta T := by
  have hIso : (isoOfEquiv (X := OPetri.of S) (Y := OPetri.of T) e).hom =
      ofCospan.map (FintypeCat.toCospan.map (homMk e : S ⟶ T)) := by
    rw [isoOfEquiv_def, Functor.mapIso_hom, Cospan.isoOfEquiv_hom_eq_toCospan]; rfl
  exact (congrArg (boundaryEta S ≫ ·) hIso).trans
    ((ofCospan.map_comp _ _).symm.trans
      (congrArg ofCospan.map (boundaryEta_comp_toCospan_map (homMk e : S ⟶ T))))

/-- Precomposing `boundaryEpsilon T` with `(isoOfEquiv e).hom` yields `boundaryEpsilon S`. -/
theorem isoOfEquiv_hom_comp_boundaryEpsilon {S T : FintypeCat.{0}} (e : S ≃ T) :
    (isoOfEquiv (X := OPetri.of S) (Y := OPetri.of T) e).hom ≫ boundaryEpsilon T =
      boundaryEpsilon S := by
  rw [boundaryEpsilon_eq_mk, isoOfEquiv_hom_comp_mk, boundaryEpsilon_eq_mk]
  exact (mk_eq_mk_iff _ _).mpr ⟨⟨⟨e.symm, fun x ↦ e.symm_apply_apply x,
    fun y ↦ Fin.elim0 y.down⟩, Equiv.refl _, fun τ ↦ Fin.elim0 τ.down, fun τ ↦ Fin.elim0 τ.down⟩⟩

/-- Every `boundaryEta S` equals the `|S|`-fold tensor power `η_1 ⊕ ⋯ ⊕ η_1` up to the canonical
boundary bijection `finTensor (Nat.card S) ≃ S`. -/
theorem boundaryEta_eq_iterBoundaryEta_comp_iso (S : FintypeCat.{0}) :
    ∃ e : (finTensor.{0} (Nat.card S)).asFintype ≃ S,
      boundaryEta S =
        iterBoundaryEta (Nat.card S) ≫
          (isoOfEquiv (X := OPetri.of (finTensor.{0} (Nat.card S)).asFintype)
            (Y := OPetri.of S) e).hom :=
  ⟨(finTensorEquiv.{0} (Nat.card S)).trans (equivEquivIso.symm (isoFinObj S)).symm, by
    rw [iterBoundaryEta_eq_boundaryEta, boundaryEta_comp_isoOfEquiv_hom]⟩

/-- Every `boundaryEpsilon S` equals the `|S|`-fold tensor power `ε_1 ⊕ ⋯ ⊕ ε_1` up to the
canonical boundary bijection `S ≃ finTensor (Nat.card S)`. -/
theorem boundaryEpsilon_eq_iso_comp_iterBoundaryEpsilon (S : FintypeCat.{0}) :
    ∃ e : S ≃ (finTensor.{0} (Nat.card S)).asFintype,
      boundaryEpsilon S =
        (isoOfEquiv (X := OPetri.of S)
          (Y := OPetri.of (finTensor.{0} (Nat.card S)).asFintype) e).hom ≫
          iterBoundaryEpsilon (Nat.card S) :=
  ⟨(equivEquivIso.symm (isoFinObj S)).trans (finTensorEquiv.{0} (Nat.card S)).symm, by
    rw [iterBoundaryEpsilon_eq_boundaryEpsilon, isoOfEquiv_hom_comp_boundaryEpsilon]⟩

private theorem ofCospan_iterate_bubble (n : ℕ) :
    ofCospan.map (Nat.iterate (fun f ↦ f ≫ (cospanEta.{0} ≫ cospanEpsilon.{0})) n
        (𝟙 (Cospan.of (finObj.{0} 0)))) =
      Nat.iterate (fun f ↦ f ≫ (eta ≫ epsilon)) n (𝟙 (OPetri.of (finObj.{0} 0))) := by
  induction n with
  | zero => exact ofCospan.map_id _
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ofCospan.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) ih (ofCospan.map_comp cospanEta.{0} cospanEpsilon.{0}))

/-- Iterated-bubble identity in `OPetri`:
`boundaryEta S ≫ boundaryEpsilon S` equals the `|S|`-fold composite of `eta ≫ epsilon`. -/
theorem boundaryEta_comp_boundaryEpsilon_eq_iterComp (S : FintypeCat.{0}) :
    boundaryEta S ≫ boundaryEpsilon S =
      Nat.iterate (fun f ↦ f ≫ (eta ≫ epsilon)) (Nat.card S) (𝟙 (OPetri.of (finObj.{0} 0))) :=
  (ofCospan.map_comp (FintypeCat.boundaryEta S) (FintypeCat.boundaryEpsilon S)).symm.trans
    ((congrArg ofCospan.map (FintypeCat.boundaryEta_comp_boundaryEpsilon_eq_iterComp S)).trans
      (ofCospan_iterate_bubble (Nat.card S)))

/-- Capping any transitionless open Petri net `ofCospan (Cospan.mk c)` with boundary nets
contracts it to `boundaryEta c.apex ≫ boundaryEpsilon c.apex`. -/
theorem boundaryEta_comp_ofCospan_comp_boundaryEpsilon {X Y : FintypeCat.{0}}
    (c : CospanRep X Y) :
    boundaryEta X ≫
        ofCospan.map (Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) c) ≫
        boundaryEpsilon Y =
      boundaryEta c.apex ≫ boundaryEpsilon c.apex := by
  have h1 : ofCospan.map (Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) c) ≫
      boundaryEpsilon Y =
      ofCospan.map (Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) c ≫
        FintypeCat.boundaryEpsilon Y) := (ofCospan.map_comp _ _).symm
  have h2 : boundaryEta X ≫ ofCospan.map (Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) c ≫
      FintypeCat.boundaryEpsilon Y) =
      ofCospan.map (FintypeCat.boundaryEta X ≫
        Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) c ≫ FintypeCat.boundaryEpsilon Y) :=
    (ofCospan.map_comp _ _).symm
  exact (congrArg (boundaryEta X ≫ ·) h1).trans
    (h2.trans
      ((congrArg ofCospan.map (boundaryEta_comp_cospan_comp_boundaryEpsilon c.inl c.inr)).trans
        (ofCospan.map_comp _ _)))

/-- On empty interfaces (`0 ⟶ 0`), composition in `OPetri` agrees with tensor product up to the
left unitor. -/
theorem comp_eq_tensor_of_empty
    (f g : OPetri.of (finObj.{0} 0) ⟶ OPetri.of (finObj.{0} 0)) :
    f ≫ g =
      (λ_ (OPetri.of (finObj.{0} 0))).inv ≫ (f ⊗ₘ g) ≫
        (λ_ (OPetri.of (finObj.{0} 0))).hom := by
  obtain ⟨P, rfl⟩ := exists_mk f
  obtain ⟨Q, rfl⟩ := exists_mk g
  rw [mk_comp_mk, mk_tensorHom_mk, leftUnitor_hom_eq]
  have hInv : (λ_ (OPetri.of (finObj.{0} 0))).inv =
      (isoOfEquiv (X := OPetri.of (finObj.{0} 0))
        (Y := 𝟙_ OPetri ⊗ OPetri.of (finObj.{0} 0))
        (Equiv.emptySum (OPetri.of (finObj.{0} 0)) (OPetri.of (finObj.{0} 0))).symm).hom := by
    change (isoOfEquiv (X := 𝟙_ OPetri ⊗ OPetri.of (finObj.{0} 0))
      (Y := OPetri.of (finObj.{0} 0))
      (Equiv.emptySum (OPetri.of (finObj.{0} 0)) (OPetri.of (finObj.{0} 0)))).inv = _
    rw [isoOfEquiv_inv, isoOfEquiv_hom]
  rw [hInv, mk_comp_isoOfEquiv_hom, isoOfEquiv_hom_comp_mk]
  refine (mk_eq_mk_iff _ _).mpr ⟨⟨⟨pushoutEmptyEquiv P.cospan.inr Q.cospan.inl,
    fun x ↦ Fin.elim0 x.down, fun y ↦ Fin.elim0 y.down⟩, Equiv.refl _, fun τ ↦ ?_, fun τ ↦ ?_⟩⟩
  · rcases τ with τ₁ | τ₂
    · exact (mapDomain_comp_eq (P.net.src τ₁) (pushoutInl P.cospan.inr Q.cospan.inl)
        (pushoutEmptyEquiv P.cospan.inr Q.cospan.inl) Sum.inl fun σ ↦ by
          rw [pushoutInl_apply]; exact pushoutEmptyEquiv_mk _ _ (Sum.inl σ)).symm
    · exact (mapDomain_comp_eq (Q.net.src τ₂) (pushoutInr P.cospan.inr Q.cospan.inl)
        (pushoutEmptyEquiv P.cospan.inr Q.cospan.inl) Sum.inr fun σ ↦ by
          rw [pushoutInr_apply]; exact pushoutEmptyEquiv_mk _ _ (Sum.inr σ)).symm
  · rcases τ with τ₁ | τ₂
    · exact (mapDomain_comp_eq (P.net.tgt τ₁) (pushoutInl P.cospan.inr Q.cospan.inl)
        (pushoutEmptyEquiv P.cospan.inr Q.cospan.inl) Sum.inl fun σ ↦ by
          rw [pushoutInl_apply]; exact pushoutEmptyEquiv_mk _ _ (Sum.inl σ)).symm
    · exact (mapDomain_comp_eq (Q.net.tgt τ₂) (pushoutInr P.cospan.inr Q.cospan.inl)
        (pushoutEmptyEquiv P.cospan.inr Q.cospan.inl) Sum.inr fun σ ↦ by
          rw [pushoutInr_apply]; exact pushoutEmptyEquiv_mk _ _ (Sum.inr σ)).symm

/-- The four transitionless Frobenius generators in `OPetri`: `muTensor`, `eta`, `deltaTensor`,
and `epsilon`. -/
inductive TransitionlessTensorGen : MorphismProperty OPetri where
  | mu : TransitionlessTensorGen muTensor
  | eta : TransitionlessTensorGen eta
  | delta : TransitionlessTensorGen deltaTensor
  | epsilon : TransitionlessTensorGen epsilon

private theorem symmMonoidalGen_ofCospan {X Y : Cospan.{0}} {c : X ⟶ Y}
    (hc : SymmMonoidalGen CospanTensorGen c) :
    SymmMonoidalGen TransitionlessTensorGen (ofCospan.map c) := by
  induction hc with
  | of hg =>
    cases hg with
    | mu => exact .of .mu
    | eta => exact .of .eta
    | delta => exact .of .delta
    | epsilon => exact .of .epsilon
  | id X => rw [ofCospan.map_id]; exact .id _
  | comp _ _ ih₁ ih₂ => rw [ofCospan.map_comp]; exact .comp ih₁ ih₂
  | tensorHom _ _ ih₁ ih₂ => rw [ofCospan_map_tensor]; exact .tensorHom ih₁ ih₂
  | associator_hom X Y Z =>
    have h : ofCospan.map (α_ X Y Z).hom =
        (α_ (ofCospan.obj X) (ofCospan.obj Y) (ofCospan.obj Z)).hom := by
      rw [Cospan.associator_hom_eq, OPetri.associator_hom_eq, isoOfEquiv_def, Functor.mapIso_hom]
      rfl
    rw [h]; exact .associator_hom _ _ _
  | associator_inv X Y Z =>
    have h : ofCospan.map (α_ X Y Z).inv =
        (α_ (ofCospan.obj X) (ofCospan.obj Y) (ofCospan.obj Z)).inv := by
      rw [Cospan.associator_inv_eq, OPetri.associator_inv_eq, isoOfEquiv_def, Functor.mapIso_inv]
      rfl
    rw [h]; exact .associator_inv _ _ _
  | leftUnitor_hom X =>
    have h : ofCospan.map (λ_ X).hom = (λ_ (ofCospan.obj X)).hom := by
      rw [Cospan.leftUnitor_hom_eq, OPetri.leftUnitor_hom_eq, isoOfEquiv_def, Functor.mapIso_hom]
      rfl
    rw [h]; exact .leftUnitor_hom _
  | leftUnitor_inv X =>
    have h : ofCospan.map (λ_ X).inv = (λ_ (ofCospan.obj X)).inv := by
      rw [Cospan.leftUnitor_inv_eq]
      exact (Functor.mapIso_inv ofCospan
        (Cospan.isoOfEquiv (X := 𝟙_ Cospan.{0} ⊗ X) (Y := X)
          (Equiv.emptySum (Cospan.of (finObj.{0} 0)) X))).symm.trans
          (congrArg Iso.inv (isoOfEquiv_def _).symm)
    rw [h]; exact .leftUnitor_inv _
  | rightUnitor_hom X =>
    have h : ofCospan.map (ρ_ X).hom = (ρ_ (ofCospan.obj X)).hom := by
      rw [Cospan.rightUnitor_hom_eq, OPetri.rightUnitor_hom_eq, isoOfEquiv_def, Functor.mapIso_hom]
      rfl
    rw [h]; exact .rightUnitor_hom _
  | rightUnitor_inv X =>
    have h : ofCospan.map (ρ_ X).inv = (ρ_ (ofCospan.obj X)).inv := by
      rw [Cospan.rightUnitor_inv_eq]
      exact (Functor.mapIso_inv ofCospan
        (Cospan.isoOfEquiv (X := X ⊗ 𝟙_ Cospan.{0}) (Y := X)
          (Equiv.sumEmpty X (Cospan.of (finObj.{0} 0))))).symm.trans
          (congrArg Iso.inv (isoOfEquiv_def _).symm)
    rw [h]; exact .rightUnitor_inv _
  | braiding_hom X Y =>
    have h : ofCospan.map (β_ X Y).hom = (β_ (ofCospan.obj X) (ofCospan.obj Y)).hom := by
      rw [Cospan.braiding_hom_eq, OPetri.braiding_hom_eq, isoOfEquiv_def, Functor.mapIso_hom]; rfl
    rw [h]; exact .braiding_hom _ _
  | braiding_inv X Y =>
    have h : ofCospan.map (β_ X Y).inv = (β_ (ofCospan.obj X) (ofCospan.obj Y)).inv := by
      change ofCospan.map (Cospan.isoOfEquiv (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.sumComm X Y)).inv =
        (isoOfEquiv (X := ofCospan.obj X ⊗ ofCospan.obj Y)
          (Y := ofCospan.obj Y ⊗ ofCospan.obj X) (Equiv.sumComm _ _)).inv
      rw [isoOfEquiv_def, Functor.mapIso_inv]; rfl
    rw [h]; exact .braiding_inv _ _

end OPetri

/-- **Generating transitionless open Petri nets**: every transitionless morphism `f : X ⟶ Y` in
`OPetri` conjugates via boundary bijections to a morphism generated under symmetric monoidal
structure from `OPetri.muTensor`, `OPetri.eta`, `OPetri.deltaTensor`, and `OPetri.epsilon`. -/
theorem generating_transitionless_petris {X Y : OPetri} {f : X ⟶ Y}
    (hf : OPetri.isTransitionless f) :
    ∃ (m n : ℕ) (eX : X ≃ finTensor.{0} m) (eY : Y ≃ finTensor.{0} n)
      (g : OPetri.of (finTensor.{0} m).asFintype ⟶ OPetri.of (finTensor.{0} n).asFintype),
      SymmMonoidalGen OPetri.TransitionlessTensorGen g ∧
        f = (OPetri.isoOfEquiv (X := X) (Y := OPetri.of (finTensor.{0} m).asFintype) eX).hom ≫
          g ≫ (OPetri.isoOfEquiv (X := Y) (Y := OPetri.of (finTensor.{0} n).asFintype) eY).inv := by
  obtain ⟨c, rfl⟩ := (OPetri.isTransitionless_iff_exists_ofCospan f).mp hf
  obtain ⟨eX, eY, g, hg, hc⟩ := FintypeCat.exists_conj_symmMonoidalGen c
  refine ⟨Nat.card (OPetri.toCospan.obj X), Nat.card (OPetri.toCospan.obj Y), eX, eY,
    OPetri.ofCospan.map g, OPetri.symmMonoidalGen_ofCospan hg, ?_⟩
  rw [hc, OPetri.ofCospan.map_comp, OPetri.ofCospan.map_comp]
  have h1 : OPetri.ofCospan.map (Cospan.isoOfEquiv eX).hom =
      (OPetri.isoOfEquiv (X := X) (Y := OPetri.of (finTensor.{0} _).asFintype) eX).hom :=
    (Functor.mapIso_hom OPetri.ofCospan (Cospan.isoOfEquiv eX)).symm.trans
      (congrArg Iso.hom (OPetri.isoOfEquiv_def _).symm)
  have h2 : OPetri.ofCospan.map (Cospan.isoOfEquiv eY).inv =
      (OPetri.isoOfEquiv (X := Y) (Y := OPetri.of (finTensor.{0} _).asFintype) eY).inv :=
    (Functor.mapIso_inv OPetri.ofCospan (Cospan.isoOfEquiv eY)).symm.trans
      (congrArg Iso.inv (OPetri.isoOfEquiv_def _).symm)
  exact congrArg₂ (· ≫ ·) h1 (congrArg (OPetri.ofCospan.map g ≫ ·) h2)

namespace MOPetri

/-- Lift a bijection `e : X.obj ≃ Y.obj` to an explicit transitionless isomorphism in `MOPetri`
whose underlying `OPetri` morphism is `OPetri.isoOfEquiv e`. -/
noncomputable def equivIso {X Y : MOPetri} (e : X.obj ≃ Y.obj) : X ≅ Y :=
  WideSubcategory.isoMk (OPetri.isoOfEquiv e)
    (isMonicOpenPetri_of_isIso _) (isMonicOpenPetri_of_isIso _)

@[simp, grind =] theorem equivIso_hom_hom {X Y : MOPetri} (e : X.obj ≃ Y.obj) :
    (equivIso e).hom.hom = (OPetri.isoOfEquiv e).hom := (rfl)
@[simp, grind =] theorem equivIso_inv_hom {X Y : MOPetri} (e : X.obj ≃ Y.obj) :
    (equivIso e).inv.hom = (OPetri.isoOfEquiv e).inv := (rfl)

/-- Boundary creation mope net `η_S = (0 → S ← S, 0_S)` in `MOPetri`. -/
noncomputable def boundaryEta (S : FintypeCat.{0}) : MOPetri.of (finObj.{0} 0) ⟶ MOPetri.of S :=
  ⟨OPetri.boundaryEta S, OPetri.isMonicOpenPetri_boundaryEta S⟩

/-- Boundary annihilation mope net `ε_S = (S → S ← 0, 0_S)` in `MOPetri`. -/
noncomputable def boundaryEpsilon (S : FintypeCat.{0}) :
    MOPetri.of S ⟶ MOPetri.of (finObj.{0} 0) :=
  ⟨OPetri.boundaryEpsilon S, OPetri.isMonicOpenPetri_boundaryEpsilon S⟩

@[simp, grind =] theorem boundaryEta_hom (S : FintypeCat.{0}) :
    (boundaryEta S).hom = OPetri.boundaryEta S := (rfl)
@[simp, grind =] theorem boundaryEpsilon_hom (S : FintypeCat.{0}) :
    (boundaryEpsilon S).hom = OPetri.boundaryEpsilon S := (rfl)

/-- `MOPetri.boundaryEta S` is transitionless. -/
theorem isTransitionless_boundaryEta (S : FintypeCat.{0}) : isTransitionless (boundaryEta S) :=
  (isTransitionless_iff _).mpr (OPetri.isTransitionless_boundaryEta S)

/-- `MOPetri.boundaryEpsilon S` is transitionless. -/
theorem isTransitionless_boundaryEpsilon (S : FintypeCat.{0}) :
    isTransitionless (boundaryEpsilon S) :=
  (isTransitionless_iff _).mpr (OPetri.isTransitionless_boundaryEpsilon S)

/-- Disjoint-union law for `MOPetri.boundaryEta`. -/
theorem boundaryEta_sum (S T : FintypeCat.{0}) :
    (λ_ (MOPetri.of (finObj.{0} 0))).inv ≫ (boundaryEta S ⊗ₘ boundaryEta T) =
      boundaryEta (FintypeCat.of (S ⊕ T)) :=
  InducedWideCategory.Hom.ext (OPetri.boundaryEta_sum S T)

/-- Disjoint-union law for `MOPetri.boundaryEpsilon`. -/
theorem boundaryEpsilon_sum (S T : FintypeCat.{0}) :
    (boundaryEpsilon S ⊗ₘ boundaryEpsilon T) ≫ (λ_ (MOPetri.of (finObj.{0} 0))).hom =
      boundaryEpsilon (FintypeCat.of (S ⊕ T)) :=
  InducedWideCategory.Hom.ext (OPetri.boundaryEpsilon_sum S T)

private theorem mope_iterate_bubble_hom (n : ℕ) :
    (Nat.iterate (fun f ↦ f ≫ (boundaryEta (finObj.{0} 1) ≫ boundaryEpsilon (finObj.{0} 1))) n
        (𝟙 (MOPetri.of (finObj.{0} 0)))).hom =
      Nat.iterate (fun f ↦ f ≫ (OPetri.eta ≫ OPetri.epsilon)) n
        (𝟙 (OPetri.of (finObj.{0} 0))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change _ ≫ (OPetri.boundaryEta (finObj.{0} 1) ≫ OPetri.boundaryEpsilon (finObj.{0} 1)) = _
    rw [ih, OPetri.boundaryEta_finOne, OPetri.boundaryEpsilon_finOne]

/-- Iterated-bubble identity in `MOPetri`:
`boundaryEta S ≫ boundaryEpsilon S` equals the `|S|`-fold composite of `η_1 ≫ ε_1`. -/
theorem boundaryEta_comp_boundaryEpsilon_eq_iterComp (S : FintypeCat.{0}) :
    boundaryEta S ≫ boundaryEpsilon S =
      Nat.iterate (fun f ↦ f ≫ (boundaryEta (finObj.{0} 1) ≫ boundaryEpsilon (finObj.{0} 1)))
        (Nat.card S) (𝟙 (MOPetri.of (finObj.{0} 0))) := by
  apply InducedWideCategory.Hom.ext
  rw [mope_iterate_bubble_hom]
  exact OPetri.boundaryEta_comp_boundaryEpsilon_eq_iterComp S

/-- Capping a transitionless mope net `mk (ofCospan c) hc` with boundary mope nets contracts it
to `boundaryEta c.apex ≫ boundaryEpsilon c.apex`. -/
theorem boundaryEta_comp_ofCospan_comp_boundaryEpsilon {X Y : FintypeCat.{0}}
    (c : CospanRep X Y) (hc : (OpenPetriRep.ofCospan c).IsMonic) :
    boundaryEta X ≫ mk (X := MOPetri.of X) (Y := MOPetri.of Y) (OpenPetriRep.ofCospan c) hc ≫
        boundaryEpsilon Y =
      boundaryEta c.apex ≫ boundaryEpsilon c.apex := by
  apply InducedWideCategory.Hom.ext
  have hmk : (mk (X := MOPetri.of X) (Y := MOPetri.of Y) (OpenPetriRep.ofCospan c) hc).hom =
      OPetri.ofCospan.map (Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) c) :=
    (inclusion_mk (OpenPetriRep.ofCospan c) hc).trans (OPetri.ofCospan_mk c).symm
  change OPetri.boundaryEta X ≫
      (mk (X := MOPetri.of X) (Y := MOPetri.of Y) (OpenPetriRep.ofCospan c) hc).hom ≫
      OPetri.boundaryEpsilon Y = OPetri.boundaryEta c.apex ≫ OPetri.boundaryEpsilon c.apex
  rw [hmk]
  exact OPetri.boundaryEta_comp_ofCospan_comp_boundaryEpsilon c

/-- Factoring `boundaryEta (finObj (k + 1))` through `boundaryEta (finObj k)` via a transitionless
mope net. -/
theorem boundaryEta_succ_factor (k : ℕ) :
    ∃ j : MOPetri.of (finObj.{0} k) ⟶ MOPetri.of (finObj.{0} (k + 1)),
      isTransitionless j ∧ boundaryEta (finObj.{0} k) ≫ j = boundaryEta (finObj.{0} (k + 1)) := by
  let ι : finObj.{0} k ⟶ finObj.{0} (k + 1) :=
    homMk fun x ↦ (finObjEquiv.{0} (k + 1)).symm (finObjEquiv.{0} k x).castSucc
  have hι : Function.Injective ι := fun a b h ↦
    (finObjEquiv.{0} k).injective (Fin.castSucc_injective k
      ((finObjEquiv.{0} (k + 1)).symm.injective h))
  let r : CospanRep (finObj.{0} k) (finObj.{0} (k + 1)) := ⟨finObj.{0} (k + 1), ι, 𝟙 _⟩
  have hr : (OpenPetriRep.ofCospan r).IsMonic :=
    (OpenPetriRep.isMonic_iff _).mpr ⟨hι, Function.injective_id⟩
  refine ⟨mk (X := MOPetri.of (finObj.{0} k)) (Y := MOPetri.of (finObj.{0} (k + 1)))
    (OpenPetriRep.ofCospan r) hr, (isTransitionless_mk _ hr).mpr instIsEmptyFinObjZero, ?_⟩
  apply InducedWideCategory.Hom.ext
  have hmk : (mk (X := MOPetri.of (finObj.{0} k)) (Y := MOPetri.of (finObj.{0} (k + 1)))
      (OpenPetriRep.ofCospan r) hr).hom =
      OPetri.ofCospan.map (FintypeCat.toCospan.map ι) :=
    (inclusion_mk _ hr).trans ((OPetri.ofCospan_mk r).symm.trans
      (congrArg OPetri.ofCospan.map (FintypeCat.toCospan_map ι).symm))
  change OPetri.boundaryEta (finObj.{0} k) ≫
      (mk (X := MOPetri.of (finObj.{0} k)) (Y := MOPetri.of (finObj.{0} (k + 1)))
        (OpenPetriRep.ofCospan r) hr).hom = OPetri.boundaryEta (finObj.{0} (k + 1))
  rw [hmk]
  exact (OPetri.ofCospan.map_comp _ _).symm.trans
    (congrArg OPetri.ofCospan.map (boundaryEta_comp_toCospan_map ι))

/-- Factoring `boundaryEpsilon (finObj (k + 1))` through `boundaryEpsilon (finObj k)` via a
transitionless mope net. -/
theorem boundaryEpsilon_succ_factor (k : ℕ) :
    ∃ j : MOPetri.of (finObj.{0} (k + 1)) ⟶ MOPetri.of (finObj.{0} k),
      isTransitionless j ∧
        j ≫ boundaryEpsilon (finObj.{0} k) = boundaryEpsilon (finObj.{0} (k + 1)) := by
  let ι : finObj.{0} k ⟶ finObj.{0} (k + 1) :=
    homMk fun x ↦ (finObjEquiv.{0} (k + 1)).symm (finObjEquiv.{0} k x).castSucc
  have hι : Function.Injective ι := fun a b h ↦
    (finObjEquiv.{0} k).injective (Fin.castSucc_injective k
      ((finObjEquiv.{0} (k + 1)).symm.injective h))
  let r : CospanRep (finObj.{0} (k + 1)) (finObj.{0} k) := ⟨finObj.{0} (k + 1), 𝟙 _, ι⟩
  have hr : (OpenPetriRep.ofCospan r).IsMonic :=
    (OpenPetriRep.isMonic_iff _).mpr ⟨Function.injective_id, hι⟩
  refine ⟨mk (X := MOPetri.of (finObj.{0} (k + 1))) (Y := MOPetri.of (finObj.{0} k))
    (OpenPetriRep.ofCospan r) hr, (isTransitionless_mk _ hr).mpr instIsEmptyFinObjZero, ?_⟩
  apply InducedWideCategory.Hom.ext
  have hmk : (mk (X := MOPetri.of (finObj.{0} (k + 1))) (Y := MOPetri.of (finObj.{0} k))
      (OpenPetriRep.ofCospan r) hr).hom =
      OPetri.ofCospan.map (FintypeCat.opToCospan.map (Opposite.op ι)) :=
    (inclusion_mk _ hr).trans ((OPetri.ofCospan_mk r).symm.trans
      (congrArg OPetri.ofCospan.map (FintypeCat.opToCospan_map (Opposite.op ι)).symm))
  change (mk (X := MOPetri.of (finObj.{0} (k + 1))) (Y := MOPetri.of (finObj.{0} k))
      (OpenPetriRep.ofCospan r) hr).hom ≫ OPetri.boundaryEpsilon (finObj.{0} k) =
    OPetri.boundaryEpsilon (finObj.{0} (k + 1))
  rw [hmk]
  exact (OPetri.ofCospan.map_comp _ _).symm.trans
    (congrArg OPetri.ofCospan.map (opToCospan_map_comp_boundaryEpsilon ι))

/-- On empty interfaces (`0 ⟶ 0`), composition in `MOPetri` agrees with tensor product up to the
left unitor. -/
theorem comp_eq_tensor_of_empty
    (f g : MOPetri.of (finObj.{0} 0) ⟶ MOPetri.of (finObj.{0} 0)) :
    f ≫ g =
      (λ_ (MOPetri.of (finObj.{0} 0))).inv ≫ (f ⊗ₘ g) ≫
        (λ_ (MOPetri.of (finObj.{0} 0))).hom :=
  InducedWideCategory.Hom.ext (OPetri.comp_eq_tensor_of_empty f.hom g.hom)

end MOPetri

end TransitionlessAndBoundary

/-! ### Part 2: Body Nets and Remark `rmk:atomic` -/

section BodyNets

namespace OPetri

/-- Open Petri net representative decorating the identity cospan `S → S ← S` with `P`. -/
@[expose] def idCospanRep {S : FintypeCat.{0}} (P : PetriNet S) : OpenPetriRep S S :=
  ⟨CospanRep.id S, P⟩

theorem idCospanRep_def {S : FintypeCat.{0}} (P : PetriNet S) :
    idCospanRep P = ⟨CospanRep.id S, P⟩ := (rfl)
@[simp, grind =] theorem idCospanRep_cospan {S : FintypeCat.{0}} (P : PetriNet S) :
    (idCospanRep P).cospan = CospanRep.id S := (rfl)
@[simp, grind =] theorem idCospanRep_net {S : FintypeCat.{0}} (P : PetriNet S) :
    (idCospanRep P).net = P := (rfl)

/-- Every identity-cospan open Petri net representative is monic. -/
theorem idCospanRep_isMonic {S : FintypeCat.{0}} (P : PetriNet S) : (idCospanRep P).IsMonic :=
  (OpenPetriRep.isMonic_iff _).mpr ⟨Function.injective_id, Function.injective_id⟩

/-- Canonical body open Petri net `𝒫_{m,n}` decorated by `P_{m,n}` with identity cospan. -/
noncomputable def bodyNetMN (m n : ℕ) :
    OPetri.of (finObj.{0} (m + n)) ⟶ OPetri.of (finObj.{0} (m + n)) :=
  mk (idCospanRep (PetriNet.pMN m n))

/-- Canonical body open Petri net `𝒫_β` decorated by `P_β` with identity cospan. -/
noncomputable def bodyNet (β : PetriNet.BodyType) :
    OPetri.of (finObj.{0} β.card) ⟶ OPetri.of (finObj.{0} β.card) :=
  mk (idCospanRep (PetriNet.pBody β))

theorem bodyNetMN_def (m n : ℕ) :
    bodyNetMN m n = mk (idCospanRep (PetriNet.pMN m n)) := (rfl)
theorem bodyNet_def (β : PetriNet.BodyType) :
    bodyNet β = mk (idCospanRep (PetriNet.pBody β)) := (rfl)

/-- Kronecker-delta evaluation of `OPetri.countArcs` on `OPetri.bodyNetMN`. -/
theorem countArcs_bodyNetMN (m n m' n' : ℕ) :
    countArcs m n (bodyNetMN m' n') = if m = m' ∧ n = n' then 1 else 0 := by
  rw [bodyNetMN_def, countArcs_mk, idCospanRep_net]; exact PetriNet.countArcs_pMN m n m' n'

@[simp, grind =] theorem countArcs_bodyNetMN_self (m n : ℕ) :
    countArcs m n (bodyNetMN m n) = 1 := by
  rw [countArcs_bodyNetMN]; simp

/-- Kronecker-delta evaluation of `OPetri.countBodyType` on `OPetri.bodyNet`. -/
theorem countBodyType_bodyNet (β β' : PetriNet.BodyType) :
    countBodyType β (bodyNet β') = if β = β' then 1 else 0 := by
  rw [bodyNet_def, countBodyType_mk, idCospanRep_net]; exact PetriNet.countBodyType_pBody β β'

@[simp, grind =] theorem countBodyType_bodyNet_self (β : PetriNet.BodyType) :
    countBodyType β (bodyNet β) = 1 := by
  rw [countBodyType_bodyNet]; simp

/-- Any Petri net isomorphism `e : PetriNet.Iso P₁ P₂` conjugates `mk (idCospanRep P₁)` to
`mk (idCospanRep P₂)` via `isoOfEquiv e.speciesEquiv`. -/
theorem mk_idCospanRep_conj_of_iso {S₁ S₂ : FintypeCat.{0}} {P₁ : PetriNet S₁} {P₂ : PetriNet S₂}
    (e : PetriNet.Iso P₁ P₂) :
    mk (X := OPetri.of S₁) (Y := OPetri.of S₁) (idCospanRep P₁) =
      (isoOfEquiv (X := OPetri.of S₁) (Y := OPetri.of S₂) e.speciesEquiv).hom ≫
        mk (X := OPetri.of S₂) (Y := OPetri.of S₂) (idCospanRep P₂) ≫
        (isoOfEquiv (X := OPetri.of S₁) (Y := OPetri.of S₂) e.speciesEquiv).inv := by
  have hInv : (isoOfEquiv (X := OPetri.of S₁) (Y := OPetri.of S₂) e.speciesEquiv).inv =
      (isoOfEquiv (X := OPetri.of S₂) (Y := OPetri.of S₁) e.speciesEquiv.symm).hom := by
    rw [isoOfEquiv_inv, isoOfEquiv_hom]
  rw [hInv, mk_comp_isoOfEquiv_hom, isoOfEquiv_hom_comp_mk]
  refine (mk_eq_mk_iff _ _).mpr ⟨⟨⟨e.speciesEquiv, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    e.transEquiv, e.src_comm, e.tgt_comm⟩⟩

/-- `OPetri.bodyNetMN m n` conjugates to `OPetri.bodyNet (PetriNet.bodyTypeMN m n)` via a boundary
bijection. -/
theorem bodyNetMN_conj_bodyNet (m n : ℕ) :
    ∃ e : finObj.{0} (m + n) ≃ finObj.{0} (PetriNet.bodyTypeMN m n).card,
      bodyNetMN m n =
        (isoOfEquiv (X := OPetri.of (finObj.{0} (m + n)))
          (Y := OPetri.of (finObj.{0} (PetriNet.bodyTypeMN m n).card)) e).hom ≫
          bodyNet (PetriNet.bodyTypeMN m n) ≫
          (isoOfEquiv (X := OPetri.of (finObj.{0} (m + n)))
            (Y := OPetri.of (finObj.{0} (PetriNet.bodyTypeMN m n).card)) e).inv := by
  obtain ⟨e⟩ := PetriNet.iso_pMN_pBodyMN m n
  exact ⟨e.speciesEquiv, mk_idCospanRep_conj_of_iso e⟩

/-- If `P` is isomorphic to `PetriNet.pMN m n`, then `mk (idCospanRep P)` conjugates via
`isoOfEquiv` to `OPetri.bodyNetMN m n`. -/
theorem mk_idCospanRep_conj_bodyNetMN_of_iso {S : FintypeCat.{0}} {P : PetriNet S} {m n : ℕ}
    (h : PetriNet.IsIso P (PetriNet.pMN m n)) :
    ∃ e : S ≃ finObj.{0} (m + n),
      mk (X := OPetri.of S) (Y := OPetri.of S) (idCospanRep P) =
        (isoOfEquiv (X := OPetri.of S) (Y := OPetri.of (finObj.{0} (m + n))) e).hom ≫
          bodyNetMN m n ≫
          (isoOfEquiv (X := OPetri.of S) (Y := OPetri.of (finObj.{0} (m + n))) e).inv := by
  obtain ⟨e⟩ := h
  exact ⟨e.speciesEquiv, mk_idCospanRep_conj_of_iso e⟩

/-- Tensor product of two identity-cospan nets is the identity-cospan net of their disjoint union.
-/
theorem mk_idCospanRep_tensorHom {S₁ S₂ : FintypeCat.{0}} (P₁ : PetriNet S₁) (P₂ : PetriNet S₂) :
    mk (X := OPetri.of S₁) (Y := OPetri.of S₁) (idCospanRep P₁) ⊗ₘ
        mk (X := OPetri.of S₂) (Y := OPetri.of S₂) (idCospanRep P₂) =
      mk (X := OPetri.of S₁ ⊗ OPetri.of S₂) (Y := OPetri.of S₁ ⊗ OPetri.of S₂)
        (idCospanRep (P₁.sum P₂)) := by
  rw [mk_tensorHom_mk]
  refine (mk_eq_mk_iff _ _).mpr ⟨⟨⟨Equiv.refl _, fun x ↦ by rcases x with _ | _ <;> rfl,
    fun y ↦ by rcases y with _ | _ <;> rfl⟩, Equiv.refl _,
    fun _ ↦ Finsupp.mapDomain_id.symm, fun _ ↦ Finsupp.mapDomain_id.symm⟩⟩

private noncomputable def splitSingleTransIso {S : FintypeCat.{0}} (P : PetriNet S)
    (τ₀ : P.transitions) (huniq : ∀ τ, τ = τ₀) :
    PetriNet.Iso P
      ((PetriNet.pBody (P.bodyType τ₀)).sum
        (PetriNet.empty (FintypeCat.of { σ : S // ¬ P.Participates τ₀ σ }))) := by
  classical
  let S₁ : FintypeCat.{0} := FintypeCat.of { σ : S // P.Participates τ₀ σ }
  let S₀ : FintypeCat.{0} := FintypeCat.of { σ : S // ¬ P.Participates τ₀ σ }
  let _ : Fintype S₁ := S₁.fintype
  let P₁ : PetriNet S₁ :=
    { transitions := P.transitions
      src := fun τ ↦ Finsupp.equivFunOnFinite.symm (fun σ : S₁ ↦ P.src τ σ.1)
      tgt := fun τ ↦ Finsupp.equivFunOnFinite.symm (fun σ : S₁ ↦ P.tgt τ σ.1) }
  let eSplit : S ≃ FintypeCat.of (S₁ ⊕ S₀) :=
    { toFun := fun σ ↦ if h : P.Participates τ₀ σ then Sum.inl ⟨σ, h⟩ else Sum.inr ⟨σ, h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun σ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨σ, h⟩ | ⟨σ, h⟩ <;> dsimp only <;> split_ifs with h'
        · rfl
        · exact False.elim (h' h)
        · exact False.elim (h h')
        · rfl }
  let hPtoSum : PetriNet.Iso P (P₁.sum (PetriNet.empty S₀)) :=
    { speciesEquiv := eSplit
      transEquiv := (Equiv.sumEmpty P.transitions (finObj.{0} 0)).symm
      src_comm := fun τ ↦ by
        ext x
        obtain ⟨σ, rfl⟩ := eSplit.surjective x
        rw [Finsupp.mapDomain_apply_of_injective eSplit.injective]
        by_cases h : P.Participates τ₀ σ
        · have he : eSplit σ = Sum.inl ⟨σ, h⟩ := by
            dsimp only [eSplit, Equiv.coe_fn_mk]; split_ifs; rfl
          change (P₁.sum (PetriNet.empty S₀)).src (Sum.inl τ) (eSplit σ) = P.src τ σ
          rw [he, PetriNet.sum_src_inl_inl]; rfl
        · have he : eSplit σ = Sum.inr ⟨σ, h⟩ := by
            dsimp only [eSplit, Equiv.coe_fn_mk]; split_ifs; rfl
          change (P₁.sum (PetriNet.empty S₀)).src (Sum.inl τ) (eSplit σ) = P.src τ σ
          rw [he, PetriNet.sum_src_inl_inr, huniq τ]
          rw [PetriNet.participates_iff] at h; push Not at h; exact h.1.symm
      tgt_comm := fun τ ↦ by
        ext x
        obtain ⟨σ, rfl⟩ := eSplit.surjective x
        rw [Finsupp.mapDomain_apply_of_injective eSplit.injective]
        by_cases h : P.Participates τ₀ σ
        · have he : eSplit σ = Sum.inl ⟨σ, h⟩ := by
            dsimp only [eSplit, Equiv.coe_fn_mk]; split_ifs; rfl
          change (P₁.sum (PetriNet.empty S₀)).tgt (Sum.inl τ) (eSplit σ) = P.tgt τ σ
          rw [he, PetriNet.sum_tgt_inl_inl]; rfl
        · have he : eSplit σ = Sum.inr ⟨σ, h⟩ := by
            dsimp only [eSplit, Equiv.coe_fn_mk]; split_ifs; rfl
          change (P₁.sum (PetriNet.empty S₀)).tgt (Sum.inl τ) (eSplit σ) = P.tgt τ σ
          rw [he, PetriNet.sum_tgt_inl_inr, huniq τ]
          rw [PetriNet.participates_iff] at h; push Not at h; exact h.2.symm }
  have hP₁Atomic : P₁.IsAtomic := (PetriNet.isAtomic_iff_exists P₁).mpr
    ⟨τ₀, huniq, fun σ ↦ (PetriNet.participates_iff P₁ τ₀ σ).mpr
      ((PetriNet.participates_iff P τ₀ σ.1).mp σ.2)⟩
  have hBodyEq : P₁.bodyType τ₀ = P.bodyType τ₀ := by
    have h := hPtoSum.bodyType_eq τ₀
    have htr : hPtoSum.transEquiv τ₀ = Sum.inl τ₀ := rfl
    rw [htr, PetriNet.bodyType_sum_inl] at h; exact h
  have hSumIso : ∀ {S₂ : FintypeCat.{0}} {Q : PetriNet S₂},
      PetriNet.Iso P₁ Q →
        PetriNet.Iso (P₁.sum (PetriNet.empty S₀)) (Q.sum (PetriNet.empty S₀)) := by
    intro S₂ Q eBody
    refine
      { speciesEquiv := Equiv.sumCongr eBody.speciesEquiv (Equiv.refl S₀)
        transEquiv := Equiv.sumCongr eBody.transEquiv (Equiv.refl (finObj.{0} 0))
        src_comm := fun τ ↦ ?_
        tgt_comm := fun τ ↦ ?_ }
    · rcases τ with τ₁ | τ₂
      · change (Q.src (eBody.transEquiv τ₁)).mapDomain Sum.inl =
          ((P₁.src τ₁).mapDomain Sum.inl).mapDomain
            (Equiv.sumCongr eBody.speciesEquiv (Equiv.refl S₀))
        rw [eBody.src_comm τ₁, ← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]
        rfl
      · exact Fin.elim0 τ₂.down
    · rcases τ with τ₁ | τ₂
      · change (Q.tgt (eBody.transEquiv τ₁)).mapDomain Sum.inl =
          ((P₁.tgt τ₁).mapDomain Sum.inl).mapDomain
            (Equiv.sumCongr eBody.speciesEquiv (Equiv.refl S₀))
        rw [eBody.tgt_comm τ₁, ← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]
        rfl
      · exact Fin.elim0 τ₂.down
  let eBody : PetriNet.Iso P₁ (PetriNet.pBody (P.bodyType τ₀)) :=
    hBodyEq ▸ (PetriNet.iso_pBody_of_isAtomic hP₁Atomic τ₀).some
  exact hPtoSum.trans (hSumIso eBody)

/-- **Remark `rmk:atomic` in `OPetri`**: any open Petri net with identity cospan and a single
transition `τ₀` conjugates via a species bijection to `bodyNet (P.bodyType τ₀) ⊗ₘ 𝟙 S₀`, where
`S₀` is the set of non-participating species. -/
theorem mk_idCospanRep_single_trans_eq_bodyNet_tensor_id {S : FintypeCat.{0}} (P : PetriNet S)
    (τ₀ : P.transitions) (huniq : ∀ τ, τ = τ₀) :
    let S₀ : FintypeCat.{0} := FintypeCat.of { σ : S // ¬ P.Participates τ₀ σ }
    ∃ e : (OPetri.of S : OPetri) ≃
        ((OPetri.of (finObj.{0} (P.bodyType τ₀).card) ⊗ OPetri.of S₀ : OPetri)),
      mk (X := OPetri.of S) (Y := OPetri.of S) (idCospanRep P) =
        (isoOfEquiv (X := OPetri.of S)
          (Y := OPetri.of (finObj.{0} (P.bodyType τ₀).card) ⊗ OPetri.of S₀) e).hom ≫
          (bodyNet (P.bodyType τ₀) ⊗ₘ 𝟙 (OPetri.of S₀)) ≫
          (isoOfEquiv (X := OPetri.of S)
            (Y := OPetri.of (finObj.{0} (P.bodyType τ₀).card) ⊗ OPetri.of S₀) e).inv := by
  intro S₀
  let eIso := splitSingleTransIso P τ₀ huniq
  refine ⟨eIso.speciesEquiv, ?_⟩
  rw [bodyNet_def, id_eq_mk, show OpenPetriRep.id S₀ = idCospanRep (PetriNet.empty S₀) from rfl,
    mk_idCospanRep_tensorHom]
  exact mk_idCospanRep_conj_of_iso eIso

end OPetri

namespace MOPetri

/-- Canonical body mope net `𝒫_{m,n}` decorated by `P_{m,n}` with identity cospan. -/
noncomputable def bodyNetMN (m n : ℕ) :
    MOPetri.of (finObj.{0} (m + n)) ⟶ MOPetri.of (finObj.{0} (m + n)) :=
  mk (OPetri.idCospanRep (PetriNet.pMN m n)) (OPetri.idCospanRep_isMonic _)

/-- Canonical body mope net `𝒫_β` decorated by `P_β` with identity cospan. -/
noncomputable def bodyNet (β : PetriNet.BodyType) :
    MOPetri.of (finObj.{0} β.card) ⟶ MOPetri.of (finObj.{0} β.card) :=
  mk (OPetri.idCospanRep (PetriNet.pBody β)) (OPetri.idCospanRep_isMonic _)

@[simp, grind =] theorem bodyNetMN_hom (m n : ℕ) :
    (bodyNetMN m n).hom = OPetri.bodyNetMN m n :=
  inclusion_mk (OPetri.idCospanRep (PetriNet.pMN m n)) (OPetri.idCospanRep_isMonic _)

@[simp, grind =] theorem bodyNet_hom (β : PetriNet.BodyType) :
    (bodyNet β).hom = OPetri.bodyNet β :=
  inclusion_mk (OPetri.idCospanRep (PetriNet.pBody β)) (OPetri.idCospanRep_isMonic _)

/-- Kronecker-delta evaluation of `MOPetri.countBodyType` on `MOPetri.bodyNet`. -/
theorem countBodyType_bodyNet (β β' : PetriNet.BodyType) :
    countBodyType β (bodyNet β') = if β = β' then 1 else 0 := by
  rw [countBodyType_def, bodyNet_hom]; exact OPetri.countBodyType_bodyNet β β'

@[simp, grind =] theorem countBodyType_bodyNet_self (β : PetriNet.BodyType) :
    countBodyType β (bodyNet β) = 1 := by
  rw [countBodyType_bodyNet]; simp

/-- **Remark `rmk:atomic` in `MOPetri`**: any mope net with identity cospan and a single
transition `τ₀` conjugates via `MOPetri.equivIso` to `bodyNet (P.bodyType τ₀) ⊗ₘ 𝟙 S₀`. -/
theorem mk_idCospanRep_single_trans_eq_bodyNet_tensor_id {S : FintypeCat.{0}} (P : PetriNet S)
    (τ₀ : P.transitions) (huniq : ∀ τ, τ = τ₀) :
    let S₀ : FintypeCat.{0} := FintypeCat.of { σ : S // ¬ P.Participates τ₀ σ }
    ∃ e : (OPetri.of S : OPetri) ≃
        ((OPetri.of (finObj.{0} (P.bodyType τ₀).card) ⊗ OPetri.of S₀ : OPetri)),
      mk (X := MOPetri.of S) (Y := MOPetri.of S) (OPetri.idCospanRep P)
          (OPetri.idCospanRep_isMonic P) =
        (equivIso (X := MOPetri.of S)
          (Y := MOPetri.of (finObj.{0} (P.bodyType τ₀).card) ⊗ MOPetri.of S₀) e).hom ≫
          (bodyNet (P.bodyType τ₀) ⊗ₘ 𝟙 (MOPetri.of S₀)) ≫
          (equivIso (X := MOPetri.of S)
            (Y := MOPetri.of (finObj.{0} (P.bodyType τ₀).card) ⊗ MOPetri.of S₀) e).inv := by
  intro S₀
  obtain ⟨e, he⟩ := OPetri.mk_idCospanRep_single_trans_eq_bodyNet_tensor_id P τ₀ huniq
  refine ⟨e, InducedWideCategory.Hom.ext ?_⟩
  have hL : (mk (X := MOPetri.of S) (Y := MOPetri.of S) (OPetri.idCospanRep P)
      (OPetri.idCospanRep_isMonic P)).hom = OPetri.mk (OPetri.idCospanRep P) :=
    inclusion_mk (X := MOPetri.of S) (Y := MOPetri.of S) _ _
  have hR : ((equivIso (X := MOPetri.of S)
        (Y := MOPetri.of (finObj.{0} (P.bodyType τ₀).card) ⊗ MOPetri.of S₀) e).hom ≫
      (bodyNet (P.bodyType τ₀) ⊗ₘ 𝟙 (MOPetri.of S₀)) ≫
      (equivIso (X := MOPetri.of S)
        (Y := MOPetri.of (finObj.{0} (P.bodyType τ₀).card) ⊗ MOPetri.of S₀) e).inv).hom =
      (OPetri.isoOfEquiv e).hom ≫ (OPetri.bodyNet (P.bodyType τ₀) ⊗ₘ 𝟙 (OPetri.of S₀)) ≫
        (OPetri.isoOfEquiv e).inv := by
    change (equivIso e).hom.hom ≫ ((bodyNet (P.bodyType τ₀)).hom ⊗ₘ 𝟙 (OPetri.of S₀)) ≫
      (equivIso e).inv.hom = _
    rw [equivIso_hom_hom, equivIso_inv_hom, bodyNet_hom]
  exact hL.trans (he.trans hR.symm)

end MOPetri

end BodyNets

end Papers.arxiv_2303_01643
