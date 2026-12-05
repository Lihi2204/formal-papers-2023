module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dexter Kozen, Alexandra Silva, "Multisets
   and Distributions", arXiv:2301.10812, https://arxiv.org/abs/2301.10812. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10812.ListDistLaw
public import Papers.arxiv_2301_10812.Monads
public import Papers.arxiv_2301_10812.Parikh
public import Papers.arxiv_2301_10812.TwoCat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.FinCases

/-!
# The Distributive Law `⊗^M : MF ⟶ FM` and Specialization `⊗^M : MD ⟶ DM`

This module formalizes the application of Section 4 (`main.tex:636-702`) and Theorem `thm:distribM`
(`main.tex:454-468`) of Dexter Kozen and Alexandra Silva, *"Multisets and Distributions"*
(`arXiv:2301.10812`).

## Main definitions

* `DistLawObj`, `DistLawGen₁`, `DistLawGen₂`, `distLawComputad`: the 2-computad
  `𝒪 = {O}`, `𝒯 = {P, Q}`, `ℛ = {μ, η, μ', η', ⊗}` from `main.tex:638-644`.
* `listInterp` (`Φ`) and `multisetInterp` (`Ψ`): the strict 2-functors
  `FreeTwoCat distLawComputad ⟶ Cat` interpreting `(P, Q, ⊗)` as `(L, F, ⊗^L)` and
  `(M, F, ⊗^M)` respectively (`main.tex:646-650`).
* `parikhSharpGen` and `parikhSharpTwoNatTrans`: the epic 2-natural transformation
  `(♯) : Φ ⟶ Ψ` with `(♯)_P = ♯` and `(♯)_Q = id_F` (`main.tex:652-698`).
* `multisetDistributiveLaw`: **Theorem `thm:distribM`** (first part) — `⊗^M : MF ⟶ FM` is a
  distributive law, derived all at once from `listDistributiveLaw` via Corollary
  `cor:nattranssharp`.
* `multisetDistTensor`, `multisetDistTensorNatTrans`, `multisetDistDistributiveLaw`:
  **Theorem `thm:distribM`** (second part) — restriction of `⊗^M` to a distributive law
  `⊗^M : MD ⟶ DM` for finite multisets over finite distributions (`main.tex:454-468`).

## Main results

* `parikhSharpGen_comm`: the five generator naturality squares of `main.tex:655-695`.
* `parikhSharpPath_epi`: every component `(♯)_S` is an epimorphism in `Cat` (`main.tex:697`).
* `multiset_eq_of_list_eq`: instantiation of Corollary `cor:nattranssharp` transferring any
  2-cell equation from `(L, F, ⊗^L)` to `(M, F, ⊗^M)` (`main.tex:699`).
* `multisetDistributiveLaw` and `multisetDistDistributiveLaw`: **Theorem `thm:distribM`**.
* `totalWeight_multisetTensor_finDist`: total mass preservation `∑_m ⊗^M(♯(ds))(m) = 1`
  (`main.tex:461-466`).
-/

public section

namespace Papers.arxiv_2301_10812

open CategoryTheory Bicategory
open scoped NNReal

universe u v

/-! ### The 2-computad for a pair of monads with a distributive law (`main.tex:638-644`) -/

/-- The single 0-cell generator `𝒪 = {O}` (`main.tex:639`). -/
inductive DistLawObj : Type
  | obj
  deriving DecidableEq

/-- The two 1-cell generators `𝒯 = {P, Q}` (`main.tex:641`). -/
inductive DistLawGen₁ : Type
  | P
  | Q
  deriving DecidableEq

/-- Quiver structure on `DistLawObj` with edges `𝒯 = {P : O ⟶ O, Q : O ⟶ O}`. -/
instance instQuiverDistLawObj : Quiver.{0} DistLawObj where
  Hom _ _ := DistLawGen₁

/-- Identity 1-cell path `I`. -/
abbrev pathI : Quiver.Path DistLawObj.obj DistLawObj.obj := Quiver.Path.nil

/-- Single-edge 1-cell path `P`. -/
abbrev pathP : Quiver.Path DistLawObj.obj DistLawObj.obj :=
  Quiver.Hom.toPath (V := DistLawObj) (a := .obj) (b := .obj) DistLawGen₁.P

/-- Single-edge 1-cell path `Q`. -/
abbrev pathQ : Quiver.Path DistLawObj.obj DistLawObj.obj :=
  Quiver.Hom.toPath (V := DistLawObj) (a := .obj) (b := .obj) DistLawGen₁.Q

/-- Composite 1-cell path `P ≫ P` (applicative `PP`). -/
abbrev pathPP : Quiver.Path DistLawObj.obj DistLawObj.obj := pathP.comp pathP

/-- Composite 1-cell path `Q ≫ Q` (applicative `QQ`). -/
abbrev pathQQ : Quiver.Path DistLawObj.obj DistLawObj.obj := pathQ.comp pathQ

/-- Composite 1-cell path `Q ≫ P` (diagrammatic `Q ⋙ P`, i.e. applicative `PQ` = `LF` / `MF`). -/
abbrev pathQP : Quiver.Path DistLawObj.obj DistLawObj.obj := pathQ.comp pathP

/-- Composite 1-cell path `P ≫ Q` (diagrammatic `P ⋙ Q`, i.e. applicative `QP` = `FL` / `FM`). -/
abbrev pathPQ : Quiver.Path DistLawObj.obj DistLawObj.obj := pathP.comp pathQ

/-- The five 2-cell generators `ℛ = {μ : PP → P, η : I → P, μ' : QQ → Q, η' : I → Q,
⊗ : PQ → QP}` (`main.tex:643-644`), written in diagrammatic 1-cell order. -/
inductive DistLawGen₂ :
    Quiver.Path DistLawObj.obj DistLawObj.obj →
    Quiver.Path DistLawObj.obj DistLawObj.obj → Type
  | muP : DistLawGen₂ pathPP pathP
  | etaP : DistLawGen₂ pathI pathP
  | muQ : DistLawGen₂ pathQQ pathQ
  | etaQ : DistLawGen₂ pathI pathQ
  | otimes : DistLawGen₂ pathQP pathPQ

/-- The 2-computad `(𝒪, 𝒯, ℛ)` of `main.tex:638-644`. -/
abbrev distLawComputad : TwoComputad.{0} DistLawObj where
  Hom₂ {a b} S T :=
    match a, b, S, T with
    | .obj, .obj, S, T => DistLawGen₂ S T

/-! ### The interpretations `Φ` (`L, F, ⊗^L`) and `Ψ` (`M, F, ⊗^M`) (`main.tex:646-650`) -/

/-- Object assignment `O ↦ Set` (`Cat.of (Type u)`). -/
abbrev setObj (_ : DistLawObj) : Cat.{u, u + 1} := Cat.of (Type u)

/-- 1-cell assignment for `Φ`: `P ↦ L`, `Q ↦ F`. -/
@[expose]
noncomputable def listMap₁ {a b : DistLawObj} (e : a ⟶ b) :
    setObj.{u} a ⟶ setObj.{u} b :=
  match a, b, e with
  | .obj, .obj, .P => listMonad.{u}.toFunctor.toCatHom
  | .obj, .obj, .Q => nnrealFinsuppMonad.{u}.toFunctor.toCatHom

/-- 1-cell assignment for `Ψ`: `P ↦ M`, `Q ↦ F`. -/
@[expose]
noncomputable def multisetMap₁ {a b : DistLawObj} (e : a ⟶ b) :
    setObj.{u} a ⟶ setObj.{u} b :=
  match a, b, e with
  | .obj, .obj, .P => multisetMonad.{u}.toFunctor.toCatHom
  | .obj, .obj, .Q => nnrealFinsuppMonad.{u}.toFunctor.toCatHom

/-- 2-cell generator assignment for `Φ`: `(μ^L, η^L, μ^F, η^F, ⊗^L)`. -/
@[expose]
noncomputable def listMap₂ {a b : DistLawObj} {S T : Quiver.Path a b}
    (r : distLawComputad.Hom₂ S T) :
    FreeTwoCat.liftPath setObj.{u} listMap₁ S ⟶ FreeTwoCat.liftPath setObj.{u} listMap₁ T :=
  match a, b, S, T, r with
  | .obj, .obj, _, _, .muP =>
      { toNatTrans := { app := listMonad.{u}.μ.app, naturality := listMonad.{u}.μ.naturality } }
  | .obj, .obj, _, _, .etaP =>
      { toNatTrans := { app := listMonad.{u}.η.app, naturality := listMonad.{u}.η.naturality } }
  | .obj, .obj, _, _, .muQ =>
      { toNatTrans :=
          { app := nnrealFinsuppMonad.{u}.μ.app
            naturality := nnrealFinsuppMonad.{u}.μ.naturality } }
  | .obj, .obj, _, _, .etaQ =>
      { toNatTrans :=
          { app := nnrealFinsuppMonad.{u}.η.app
            naturality := nnrealFinsuppMonad.{u}.η.naturality } }
  | .obj, .obj, _, _, .otimes =>
      { toNatTrans :=
          { app := listTensorNatTrans.{u}.app
            naturality := listTensorNatTrans.{u}.naturality } }

/-- 2-cell generator assignment for `Ψ`: `(μ^M, η^M, μ^F, η^F, ⊗^M)`. -/
@[expose]
noncomputable def multisetMap₂ {a b : DistLawObj} {S T : Quiver.Path a b}
    (r : distLawComputad.Hom₂ S T) :
    FreeTwoCat.liftPath setObj.{u} multisetMap₁ S ⟶
      FreeTwoCat.liftPath setObj.{u} multisetMap₁ T :=
  match a, b, S, T, r with
  | .obj, .obj, _, _, .muP =>
      { toNatTrans :=
          { app := multisetMonad.{u}.μ.app, naturality := multisetMonad.{u}.μ.naturality } }
  | .obj, .obj, _, _, .etaP =>
      { toNatTrans :=
          { app := multisetMonad.{u}.η.app, naturality := multisetMonad.{u}.η.naturality } }
  | .obj, .obj, _, _, .muQ =>
      { toNatTrans :=
          { app := nnrealFinsuppMonad.{u}.μ.app
            naturality := nnrealFinsuppMonad.{u}.μ.naturality } }
  | .obj, .obj, _, _, .etaQ =>
      { toNatTrans :=
          { app := nnrealFinsuppMonad.{u}.η.app
            naturality := nnrealFinsuppMonad.{u}.η.naturality } }
  | .obj, .obj, _, _, .otimes =>
      { toNatTrans :=
          { app := multisetTensorNatTrans.{u}.app
            naturality := multisetTensorNatTrans.{u}.naturality } }

/-- The strict 2-functor `Φ : FreeTwoCat distLawComputad ⟶ Cat` interpreting `(L, F, ⊗^L)`
(`main.tex:646-647`). -/
@[expose]
noncomputable def listInterp :
    StrictPseudofunctor (FreeTwoCat distLawComputad) Cat.{u, u + 1} :=
  FreeTwoCat.lift setObj.{u} listMap₁ listMap₂

/-- The strict 2-functor `Ψ : FreeTwoCat distLawComputad ⟶ Cat` interpreting `(M, F, ⊗^M)`
(`main.tex:649-650`). -/
@[expose]
noncomputable def multisetInterp :
    StrictPseudofunctor (FreeTwoCat distLawComputad) Cat.{u, u + 1} :=
  FreeTwoCat.lift setObj.{u} multisetMap₁ multisetMap₂

/-- `Φ` and `Ψ` agree on 0-cells (`O ↦ Set`, `main.tex:646-650`). -/
theorem interp_obj_eq (x : FreeTwoCat distLawComputad) :
    listInterp.{u}.obj x = multisetInterp.{u}.obj x := rfl

/-! ### Conditions of Theorem `thm:nattranssharp` and Corollary `cor:nattranssharp` -/

/-- Generator components `(♯)_P = ♯ : L ⟶ M` and `(♯)_Q = id_F : F ⟶ F` (`main.tex:652`). -/
@[expose]
noncomputable def parikhSharpGen {a b : DistLawObj} (e : a ⟶ b) :
    listInterp.{u}.map (FreeTwoCat.ofHom₁ (R := distLawComputad) e) ⟶
      castHom (interp_obj_eq.{u} ⟨a⟩) (interp_obj_eq.{u} ⟨b⟩)
        (multisetInterp.{u}.map (FreeTwoCat.ofHom₁ (R := distLawComputad) e)) :=
  match a, b, e with
  | .obj, .obj, .P =>
      { toNatTrans :=
          { app := parikhNatTrans.{u}.app, naturality := parikhNatTrans.{u}.naturality } }
  | .obj, .obj, .Q =>
      𝟙 (listInterp.{u}.map (FreeTwoCat.ofHom₁ (R := distLawComputad) (DistLawGen₁.Q)))

private lemma parikhSharpPath_id_app (X : ↑(listInterp.{u}.obj ⟨DistLawObj.obj⟩)) :
    (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathI)).toNatTrans.app X =
      𝟙 X := by
  have h := sharpPath_id listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
    (FreeTwoCat.ofObj (R := distLawComputad) .obj)
  have hX := congrArg (fun α ↦ α.toNatTrans.app X) h
  rw [Cat.eqToHom_app] at hX
  exact hX.trans (eqToHom_refl X _)

private lemma parikhSharpPath_P_app (X : ↑(listInterp.{u}.obj ⟨DistLawObj.obj⟩)) :
    (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathP)).toNatTrans.app X =
      parikhNatTrans.{u}.app X := by
  have h := sharpPath_toPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
    (a := DistLawObj.obj) (b := DistLawObj.obj) DistLawGen₁.P
  exact congrArg (fun α ↦ α.toNatTrans.app X) h

private lemma parikhSharpPath_Q_app (X : ↑(listInterp.{u}.obj ⟨DistLawObj.obj⟩)) :
    (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQ)).toNatTrans.app X =
      𝟙 (X →₀ ℝ≥0) := by
  have h := sharpPath_toPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
    (a := DistLawObj.obj) (b := DistLawObj.obj) DistLawGen₁.Q
  exact congrArg (fun α ↦ α.toNatTrans.app X) h

private lemma parikhSharpPath_comp_app {a b c : FreeTwoCat distLawComputad}
    (S : a ⟶ b) (T : b ⟶ c) (X : ↑(listInterp.{u}.obj a)) :
    (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (S ≫ T)).toNatTrans.app X =
      eqToHom (congrArg (fun F : listInterp.{u}.obj a ⟶ listInterp.{u}.obj c ↦ F.toFunctor.obj X)
          (listInterp.{u}.map_comp S T)) ≫
        (listInterp.{u}.map T).toFunctor.map
          ((sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
            S).toNatTrans.app X) ≫
        (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen T).toNatTrans.app
          ((castHom (interp_obj_eq a) (interp_obj_eq b) (multisetInterp.{u}.map S)).toFunctor.obj
            X) ≫
        eqToHom (congrArg (fun F : listInterp.{u}.obj a ⟶ listInterp.{u}.obj c ↦ F.toFunctor.obj X)
          (by rw [multisetInterp.{u}.map_comp S T, castHom_comp] :
            castHom (interp_obj_eq a) (interp_obj_eq c) (multisetInterp.{u}.map (S ≫ T)) =
              castHom (interp_obj_eq a) (interp_obj_eq b) (multisetInterp.{u}.map S) ≫
                castHom (interp_obj_eq b) (interp_obj_eq c) (multisetInterp.{u}.map T))).symm := by
  have h := sharpPath_comp listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen S T
  have hX := congrArg (fun α ↦ α.toNatTrans.app X) h
  have hhcomp := congrArg (fun α ↦ α.app X) (cat_bicatHComp_toNatTrans
    (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen S)
    (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen T))
  have hnat := (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
    T).toNatTrans.naturality
    ((sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen S).toNatTrans.app X)
  simpa only [Cat.Hom₂.comp_app, Cat.eqToHom_app, hhcomp, NatTrans.hcomp_app, ← hnat,
    Category.assoc] using hX

/-- Verification of the naturality square (`dia:nattranssharp`) on all five 2-cell generators in
`ℛ = {μ, η, μ', η', ⊗}` (`main.tex:655-695`). -/
theorem parikhSharpGen_comm {a b : DistLawObj} {S T : Quiver.Path a b}
    (r : distLawComputad.Hom₂ S T) :
    listInterp.{u}.map₂ (FreeTwoCat.ofGen₂ r) ≫
        sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
          (FreeTwoCat.hom₁OfPath T) =
      sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
          (FreeTwoCat.hom₁OfPath S) ≫
        castHom₂ (interp_obj_eq.{u} ⟨a⟩) (interp_obj_eq.{u} ⟨b⟩)
          (multisetInterp.{u}.map₂ (FreeTwoCat.ofGen₂ r)) := by
  cases a
  cases b
  cases r with
  | muP =>
    apply Cat.Hom₂.ext
    ext X
    let Y : Type u := X
    have hPP := parikhSharpPath_comp_app
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathP)
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathP) X
    have hP1 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathP)).toNatTrans.app X =
        parikhNatTrans.{u}.app Y := parikhSharpPath_P_app X
    have hP2 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathP)).toNatTrans.app
          ((castHom (interp_obj_eq ⟨.obj⟩) (interp_obj_eq ⟨.obj⟩)
            (multisetInterp.{u}.map (FreeTwoCat.hom₁OfPath pathP))).toFunctor.obj X) =
        parikhNatTrans.{u}.app (multisetMonad.{u}.obj Y) :=
      parikhSharpPath_P_app _
    have hL : (listInterp.{u}.map₂ (FreeTwoCat.ofGen₂ DistLawGen₂.muP) ≫
        sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
          (FreeTwoCat.hom₁OfPath pathP)).toNatTrans.app X =
        listMonad.{u}.μ.app Y ≫ parikhNatTrans.{u}.app Y :=
      congrArg (listMonad.{u}.μ.app Y ≫ ·) hP1
    have hR1 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathPP)).toNatTrans.app X =
        listMonad.{u}.map (parikhNatTrans.{u}.app Y) ≫
          parikhNatTrans.{u}.app (multisetMonad.{u}.obj Y) := by
      refine hPP.trans ?_
      change 𝟙 (List (List Y)) ≫ listMonad.{u}.map _ ≫ _ ≫ 𝟙 ((Y →₀ ℕ) →₀ ℕ) = _
      exact (Category.id_comp _).trans
        (congrArg₂ (fun f g ↦ listMonad.{u}.map f ≫ g) hP1 ((Category.comp_id _).trans hP2))
    have hR : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathPP) ≫
          castHom₂ (interp_obj_eq.{u} ⟨.obj⟩) (interp_obj_eq.{u} ⟨.obj⟩)
            (multisetInterp.{u}.map₂ (FreeTwoCat.ofGen₂ DistLawGen₂.muP))).toNatTrans.app X =
        (listMonad.{u}.map (parikhNatTrans.{u}.app Y) ≫
          parikhNatTrans.{u}.app (multisetMonad.{u}.obj Y)) ≫ multisetMonad.{u}.μ.app Y :=
      congrArg (· ≫ multisetMonad.{u}.μ.app Y) hR1
    refine hL.trans (Eq.trans ?_ hR.symm)
    change @Eq ((listMonad.{u}.toFunctor ⋙ listMonad.{u}.toFunctor).obj Y ⟶
        multisetMonad.{u}.obj Y) _ _
    have hmu := congrArg (fun α ↦ α.app Y) parikh_mu.{u}
    have hnat := (parikhNatTrans.{u}.naturality (parikhNatTrans.{u}.app Y)).symm
    simpa only [NatTrans.comp_app, NatTrans.hcomp_app, hnat] using hmu
  | etaP =>
    apply Cat.Hom₂.ext
    ext X
    let Y : Type u := X
    have hP1 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathP)).toNatTrans.app X =
        parikhNatTrans.{u}.app Y := parikhSharpPath_P_app X
    have hI : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathI)).toNatTrans.app X =
        𝟙 Y := parikhSharpPath_id_app X
    have hL : (listInterp.{u}.map₂ (FreeTwoCat.ofGen₂ DistLawGen₂.etaP) ≫
        sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
          (FreeTwoCat.hom₁OfPath pathP)).toNatTrans.app X =
        listMonad.{u}.η.app Y ≫ parikhNatTrans.{u}.app Y :=
      congrArg (listMonad.{u}.η.app Y ≫ ·) hP1
    have hR : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathI) ≫
          castHom₂ (interp_obj_eq.{u} ⟨.obj⟩) (interp_obj_eq.{u} ⟨.obj⟩)
            (multisetInterp.{u}.map₂ (FreeTwoCat.ofGen₂ DistLawGen₂.etaP))).toNatTrans.app X =
        𝟙 Y ≫ multisetMonad.{u}.η.app Y :=
      congrArg (· ≫ multisetMonad.{u}.η.app Y) hI
    refine hL.trans (Eq.trans ?_ hR.symm)
    exact (congrArg (fun α ↦ α.app Y) parikh_eta.{u}).trans (Category.id_comp _).symm
  | muQ =>
    apply Cat.Hom₂.ext
    ext X
    let Y : Type u := X
    have hQQ := parikhSharpPath_comp_app
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQ)
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQ) X
    have hQ1 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQ)).toNatTrans.app X =
        𝟙 (nnrealFinsuppMonad.{u}.obj Y) := parikhSharpPath_Q_app X
    have hQ2 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQ)).toNatTrans.app
          ((castHom (interp_obj_eq ⟨.obj⟩) (interp_obj_eq ⟨.obj⟩)
            (multisetInterp.{u}.map (FreeTwoCat.hom₁OfPath pathQ))).toFunctor.obj X) =
        𝟙 (nnrealFinsuppMonad.{u}.obj (nnrealFinsuppMonad.{u}.obj Y)) := parikhSharpPath_Q_app _
    have hL : (listInterp.{u}.map₂ (FreeTwoCat.ofGen₂ DistLawGen₂.muQ) ≫
        sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
          (FreeTwoCat.hom₁OfPath pathQ)).toNatTrans.app X =
        nnrealFinsuppMonad.{u}.μ.app Y ≫ 𝟙 (nnrealFinsuppMonad.{u}.obj Y) :=
      congrArg (nnrealFinsuppMonad.{u}.μ.app Y ≫ ·) hQ1
    have hR1 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQQ)).toNatTrans.app X =
        nnrealFinsuppMonad.{u}.map (𝟙 (nnrealFinsuppMonad.{u}.obj Y)) ≫
          𝟙 (nnrealFinsuppMonad.{u}.obj (nnrealFinsuppMonad.{u}.obj Y)) := by
      refine hQQ.trans ?_
      change 𝟙 (nnrealFinsuppMonad.{u}.obj (nnrealFinsuppMonad.{u}.obj Y)) ≫
          nnrealFinsuppMonad.{u}.map _ ≫ _ ≫
          𝟙 (nnrealFinsuppMonad.{u}.obj (nnrealFinsuppMonad.{u}.obj Y)) = _
      exact (Category.id_comp _).trans
        (congrArg₂ (fun f g ↦ nnrealFinsuppMonad.{u}.map f ≫ g) hQ1
          ((Category.comp_id _).trans hQ2))
    have hR : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQQ) ≫
          castHom₂ (interp_obj_eq.{u} ⟨.obj⟩) (interp_obj_eq.{u} ⟨.obj⟩)
            (multisetInterp.{u}.map₂ (FreeTwoCat.ofGen₂ DistLawGen₂.muQ))).toNatTrans.app X =
        (nnrealFinsuppMonad.{u}.map (𝟙 (nnrealFinsuppMonad.{u}.obj Y)) ≫
          𝟙 (nnrealFinsuppMonad.{u}.obj (nnrealFinsuppMonad.{u}.obj Y))) ≫
          nnrealFinsuppMonad.{u}.μ.app Y :=
      congrArg (· ≫ nnrealFinsuppMonad.{u}.μ.app Y) hR1
    refine hL.trans (Eq.trans ?_ hR.symm)
    change @Eq ((nnrealFinsuppMonad.{u}.toFunctor ⋙ nnrealFinsuppMonad.{u}.toFunctor).obj Y ⟶
        nnrealFinsuppMonad.{u}.obj Y) _ _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Category.id_comp]
  | etaQ =>
    apply Cat.Hom₂.ext
    ext X
    let Y : Type u := X
    have hQ1 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQ)).toNatTrans.app X =
        𝟙 (Y →₀ ℝ≥0) := parikhSharpPath_Q_app X
    have hI : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathI)).toNatTrans.app X =
        𝟙 Y := parikhSharpPath_id_app X
    have hL : (listInterp.{u}.map₂ (FreeTwoCat.ofGen₂ DistLawGen₂.etaQ) ≫
        sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
          (FreeTwoCat.hom₁OfPath pathQ)).toNatTrans.app X =
        nnrealFinsuppMonad.{u}.η.app Y ≫ 𝟙 (Y →₀ ℝ≥0) :=
      congrArg (nnrealFinsuppMonad.{u}.η.app Y ≫ ·) hQ1
    have hR : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathI) ≫
          castHom₂ (interp_obj_eq.{u} ⟨.obj⟩) (interp_obj_eq.{u} ⟨.obj⟩)
            (multisetInterp.{u}.map₂ (FreeTwoCat.ofGen₂ DistLawGen₂.etaQ))).toNatTrans.app X =
        𝟙 Y ≫ nnrealFinsuppMonad.{u}.η.app Y :=
      congrArg (· ≫ nnrealFinsuppMonad.{u}.η.app Y) hI
    refine hL.trans (Eq.trans ?_ hR.symm)
    exact (Category.comp_id (nnrealFinsuppMonad.{u}.η.app Y)).trans
      (Category.id_comp (nnrealFinsuppMonad.{u}.η.app Y)).symm
  | otimes =>
    apply Cat.Hom₂.ext
    ext X
    let Y : Type u := X
    have hQP := parikhSharpPath_comp_app
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQ)
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathP) X
    have hPQ := parikhSharpPath_comp_app
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathP)
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQ) X
    have hP1 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathP)).toNatTrans.app X =
        parikhNatTrans.{u}.app Y := parikhSharpPath_P_app X
    have hQ1 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQ)).toNatTrans.app X =
        𝟙 (nnrealFinsuppMonad.{u}.obj Y) := parikhSharpPath_Q_app X
    have hP2 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathP)).toNatTrans.app
          ((castHom (interp_obj_eq ⟨.obj⟩) (interp_obj_eq ⟨.obj⟩)
            (multisetInterp.{u}.map (FreeTwoCat.hom₁OfPath pathQ))).toFunctor.obj X) =
        parikhNatTrans.{u}.app (nnrealFinsuppMonad.{u}.obj Y) := parikhSharpPath_P_app _
    have hQ2 : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQ)).toNatTrans.app
          ((castHom (interp_obj_eq ⟨.obj⟩) (interp_obj_eq ⟨.obj⟩)
            (multisetInterp.{u}.map (FreeTwoCat.hom₁OfPath pathP))).toFunctor.obj X) =
        𝟙 (nnrealFinsuppMonad.{u}.obj (multisetMonad.{u}.obj Y)) := parikhSharpPath_Q_app _
    have hPQ' : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathPQ)).toNatTrans.app X =
        nnrealFinsuppMonad.{u}.map (parikhNatTrans.{u}.app Y) ≫
          𝟙 (nnrealFinsuppMonad.{u}.obj (multisetMonad.{u}.obj Y)) := by
      refine hPQ.trans ?_
      change 𝟙 (nnrealFinsuppMonad.{u}.obj (listMonad.{u}.obj Y)) ≫
          nnrealFinsuppMonad.{u}.map _ ≫ _ ≫
          𝟙 (nnrealFinsuppMonad.{u}.obj (multisetMonad.{u}.obj Y)) = _
      exact (Category.id_comp _).trans
        (congrArg₂ (fun f g ↦ nnrealFinsuppMonad.{u}.map f ≫ g) hP1
          ((Category.comp_id _).trans hQ2))
    have hQP' : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQP)).toNatTrans.app X =
        listMonad.{u}.map (𝟙 (nnrealFinsuppMonad.{u}.obj Y)) ≫
          parikhNatTrans.{u}.app (nnrealFinsuppMonad.{u}.obj Y) := by
      refine hQP.trans ?_
      change 𝟙 (listMonad.{u}.obj (nnrealFinsuppMonad.{u}.obj Y)) ≫
          listMonad.{u}.map _ ≫ _ ≫
          𝟙 (multisetMonad.{u}.obj (nnrealFinsuppMonad.{u}.obj Y)) = _
      exact (Category.id_comp _).trans
        (congrArg₂ (fun f g ↦ listMonad.{u}.map f ≫ g) hQ1 ((Category.comp_id _).trans hP2))
    have hL : (listInterp.{u}.map₂ (FreeTwoCat.ofGen₂ DistLawGen₂.otimes) ≫
        sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
          (FreeTwoCat.hom₁OfPath pathPQ)).toNatTrans.app X =
        listTensorNatTrans.{u}.app Y ≫
          (nnrealFinsuppMonad.{u}.map (parikhNatTrans.{u}.app Y) ≫
            𝟙 (nnrealFinsuppMonad.{u}.obj (multisetMonad.{u}.obj Y))) :=
      congrArg (listTensorNatTrans.{u}.app Y ≫ ·) hPQ'
    have hR : (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) pathQP) ≫
          castHom₂ (interp_obj_eq.{u} ⟨.obj⟩) (interp_obj_eq.{u} ⟨.obj⟩)
            (multisetInterp.{u}.map₂ (FreeTwoCat.ofGen₂ DistLawGen₂.otimes))).toNatTrans.app X =
        (listMonad.{u}.map (𝟙 (nnrealFinsuppMonad.{u}.obj Y)) ≫
          parikhNatTrans.{u}.app (nnrealFinsuppMonad.{u}.obj Y)) ≫
          multisetTensorNatTrans.{u}.app Y :=
      congrArg (· ≫ multisetTensorNatTrans.{u}.app Y) hQP'
    refine hL.trans (Eq.trans ?_ hR.symm)
    change @Eq ((nnrealFinsuppMonad.{u}.toFunctor ⋙ listMonad.{u}.toFunctor).obj Y ⟶
        nnrealFinsuppMonad.{u}.obj (multisetMonad.{u}.obj Y)) _ _
    rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have h := congrArg (fun α ↦ α.app Y) parikh_multisetTensorNatTrans.{u}.symm
    simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] using h

/-- The 2-natural transformation `(♯) : Φ ⟶ Ψ` (`main.tex:652-695`). -/
noncomputable def parikhSharpTwoNatTrans :
    TwoNatTrans listInterp.{u} multisetInterp.{u} interp_obj_eq :=
  sharpTwoNatTrans listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
    parikhSharpGen_comm

private lemma parikhSharpPath_app_epi_path {a b : DistLawObj} (p : Quiver.Path a b)
    (X : ↑(listInterp.{u}.obj ⟨a⟩)) :
    Epi ((sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) p)).toNatTrans.app X) := by
  induction p generalizing X with
  | nil =>
    cases a
    rw [parikhSharpPath_id_app X]
    exact IsIso.epi_of_iso (𝟙 X)
  | @cons b c p e ih =>
    have hpe : FreeTwoCat.hom₁OfPath (R := distLawComputad) (p.cons e) =
        FreeTwoCat.hom₁OfPath p ≫ FreeTwoCat.ofHom₁ e := rfl
    rw [hpe, parikhSharpPath_comp_app]
    have h1 : Epi ((sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) p)).toNatTrans.app X) := ih X
    have hpres : (listInterp.{u}.map (FreeTwoCat.ofHom₁ (R := distLawComputad)
        e)).toFunctor.PreservesEpimorphisms :=
      preservesEpimorphisms_of_type _
    have h1' : Epi ((listInterp.{u}.map (FreeTwoCat.ofHom₁ (R := distLawComputad)
        e)).toFunctor.map
        ((sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
          (FreeTwoCat.hom₁OfPath (R := distLawComputad) p)).toNatTrans.app X)) :=
      hpres.preserves _
    have h2 : Epi ((sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.ofHom₁ (R := distLawComputad) e)).toNatTrans.app
          ((castHom (interp_obj_eq ⟨a⟩) (interp_obj_eq ⟨b⟩)
            (multisetInterp.{u}.map (FreeTwoCat.hom₁OfPath (R := distLawComputad) p))).toFunctor.obj
            X)) := by
      cases b
      cases c
      cases e with
      | P =>
        have hP := parikhSharpPath_P_app ((castHom (interp_obj_eq ⟨a⟩) (interp_obj_eq ⟨.obj⟩)
          (multisetInterp.{u}.map (FreeTwoCat.hom₁OfPath (R := distLawComputad) p))).toFunctor.obj
          X)
        exact hP.symm ▸ parikhNatTrans_app_epi _
      | Q =>
        have hQ := parikhSharpPath_Q_app ((castHom (interp_obj_eq ⟨a⟩) (interp_obj_eq ⟨.obj⟩)
          (multisetInterp.{u}.map (FreeTwoCat.hom₁OfPath (R := distLawComputad) p))).toFunctor.obj
          X)
        exact hQ.symm ▸ IsIso.epi_of_iso (𝟙 _)
    infer_instance

/-- Every component `(♯)_S` of `(♯) : Φ ⟶ Ψ` is an epimorphism in `Cat` (`main.tex:697`). -/
theorem parikhSharpPath_epi {a b : FreeTwoCat distLawComputad} (S : a ⟶ b) :
    Epi (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen S) := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  rcases S with ⟨p⟩
  refine ⟨fun {H} α β hab ↦ ?_⟩
  apply Cat.Hom₂.ext
  have : ∀ X : ↑(listInterp.{u}.obj ⟨a⟩),
      Epi ((sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
        (FreeTwoCat.hom₁OfPath (R := distLawComputad) p)).toNatTrans.app X) :=
    fun X ↦ parikhSharpPath_app_epi_path p X
  have : Epi (sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
      (FreeTwoCat.hom₁OfPath (R := distLawComputad) p)).toNatTrans :=
    NatTrans.epi_of_epi_app _
  exact (cancel_epi _).mp (congrArg Cat.Hom₂.toNatTrans hab)

/-- The 2-natural transformation `(♯) : Φ ⟶ Ψ` is epic (`main.tex:697`). -/
theorem parikhSharpTwoNatTrans_isEpic : parikhSharpTwoNatTrans.{u}.IsEpic := by
  intro a b S
  rw [parikhSharpTwoNatTrans, sharpTwoNatTrans_app]
  exact parikhSharpPath_epi S

/-- Instantiation of Corollary `cor:nattranssharp` (`main.tex:699`): every 2-cell equation
holding under `Φ` (for `(L, F, ⊗^L)`) also holds under `Ψ` (for `(M, F, ⊗^M)`). -/
theorem multiset_eq_of_list_eq
    {a b : FreeTwoCat distLawComputad} {S T : a ⟶ b} {σ τ : S ⟶ T}
    (hστ : listInterp.{u}.map₂ σ = listInterp.{u}.map₂ τ) :
    multisetInterp.{u}.map₂ σ = multisetInterp.{u}.map₂ τ :=
  eq_of_epic_sharpPath listInterp.{u} multisetInterp.{u} interp_obj_eq parikhSharpGen
    parikhSharpGen_comm parikhSharpPath_epi hστ

/-! ### Formal 2-cell equations for Beck's distributive law axioms and monad laws -/

private abbrev pO : FreeTwoCat distLawComputad := FreeTwoCat.ofObj .obj
private abbrev pP : pO ⟶ pO := FreeTwoCat.hom₁OfPath pathP
private abbrev pQ : pO ⟶ pO := FreeTwoCat.hom₁OfPath pathQ
private abbrev gMuP : pP ≫ pP ⟶ pP := FreeTwoCat.ofGen₂ DistLawGen₂.muP
private abbrev gEtaP : 𝟙 pO ⟶ pP := FreeTwoCat.ofGen₂ DistLawGen₂.etaP
private abbrev gMuQ : pQ ≫ pQ ⟶ pQ := FreeTwoCat.ofGen₂ DistLawGen₂.muQ
private abbrev gEtaQ : 𝟙 pO ⟶ pQ := FreeTwoCat.ofGen₂ DistLawGen₂.etaQ
private abbrev gOtimes : pQ ≫ pP ⟶ pP ≫ pQ := FreeTwoCat.ofGen₂ DistLawGen₂.otimes

private lemma eval_list_whiskerLeft {f g g' : pO ⟶ pO} (η : g ⟶ g')
    (X : ↑(listInterp.{u}.obj pO)) :
    (listInterp.{u}.map₂ (f ◁ η)).toNatTrans.app X =
      eqToHom (congrArg
          (fun F : listInterp.{u}.obj pO ⟶ listInterp.{u}.obj pO ↦ F.toFunctor.obj X)
          (listInterp.{u}.map_comp f g)) ≫
        (listInterp.{u}.map₂ η).toNatTrans.app ((listInterp.{u}.map f).toFunctor.obj X) ≫
        eqToHom (congrArg
          (fun F : listInterp.{u}.obj pO ⟶ listInterp.{u}.obj pO ↦ F.toFunctor.obj X)
          (listInterp.{u}.map_comp f g')).symm := by
  have h := listInterp.{u}.map₂_whisker_left f η
  have hX := congrArg (fun α ↦ α.toNatTrans.app X) h
  simpa only [listInterp.{u}.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, Cat.Hom₂.comp_app,
    Cat.eqToHom_app, Cat.whiskerLeft_app, Category.assoc] using hX

private lemma eval_list_whiskerRight {f f' g : pO ⟶ pO} (η : f ⟶ f')
    (X : ↑(listInterp.{u}.obj pO)) :
    (listInterp.{u}.map₂ (η ▷ g)).toNatTrans.app X =
      eqToHom (congrArg
          (fun F : listInterp.{u}.obj pO ⟶ listInterp.{u}.obj pO ↦ F.toFunctor.obj X)
          (listInterp.{u}.map_comp f g)) ≫
        (listInterp.{u}.map g).toFunctor.map ((listInterp.{u}.map₂ η).toNatTrans.app X) ≫
        eqToHom (congrArg
          (fun F : listInterp.{u}.obj pO ⟶ listInterp.{u}.obj pO ↦ F.toFunctor.obj X)
          (listInterp.{u}.map_comp f' g)).symm := by
  have h := listInterp.{u}.map₂_whisker_right η g
  have hX := congrArg (fun α ↦ α.toNatTrans.app X) h
  simpa only [listInterp.{u}.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, Cat.Hom₂.comp_app,
    Cat.eqToHom_app, Cat.whiskerRight_app, Category.assoc] using hX

private lemma eval_multiset_whiskerLeft {f g g' : pO ⟶ pO} (η : g ⟶ g')
    (X : ↑(multisetInterp.{u}.obj pO)) :
    (multisetInterp.{u}.map₂ (f ◁ η)).toNatTrans.app X =
      eqToHom (congrArg
          (fun F : multisetInterp.{u}.obj pO ⟶ multisetInterp.{u}.obj pO ↦ F.toFunctor.obj X)
          (multisetInterp.{u}.map_comp f g)) ≫
        (multisetInterp.{u}.map₂ η).toNatTrans.app ((multisetInterp.{u}.map f).toFunctor.obj X) ≫
        eqToHom (congrArg
          (fun F : multisetInterp.{u}.obj pO ⟶ multisetInterp.{u}.obj pO ↦ F.toFunctor.obj X)
          (multisetInterp.{u}.map_comp f g')).symm := by
  have h := multisetInterp.{u}.map₂_whisker_left f η
  have hX := congrArg (fun α ↦ α.toNatTrans.app X) h
  simpa only [multisetInterp.{u}.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, Cat.Hom₂.comp_app,
    Cat.eqToHom_app, Cat.whiskerLeft_app, Category.assoc] using hX

private lemma eval_multiset_whiskerRight {f f' g : pO ⟶ pO} (η : f ⟶ f')
    (X : ↑(multisetInterp.{u}.obj pO)) :
    (multisetInterp.{u}.map₂ (η ▷ g)).toNatTrans.app X =
      eqToHom (congrArg
          (fun F : multisetInterp.{u}.obj pO ⟶ multisetInterp.{u}.obj pO ↦ F.toFunctor.obj X)
          (multisetInterp.{u}.map_comp f g)) ≫
        (multisetInterp.{u}.map g).toFunctor.map ((multisetInterp.{u}.map₂ η).toNatTrans.app X) ≫
        eqToHom (congrArg
          (fun F : multisetInterp.{u}.obj pO ⟶ multisetInterp.{u}.obj pO ↦ F.toFunctor.obj X)
          (multisetInterp.{u}.map_comp f' g)).symm := by
  have h := multisetInterp.{u}.map₂_whisker_right η g
  have hX := congrArg (fun α ↦ α.toNatTrans.app X) h
  simpa only [multisetInterp.{u}.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, Cat.Hom₂.comp_app,
    Cat.eqToHom_app, Cat.whiskerRight_app, Category.assoc] using hX

private lemma eval_list_comp {S T U : pO ⟶ pO} (σ : S ⟶ T) (τ : T ⟶ U)
    (X : ↑(listInterp.{u}.obj pO)) :
    (listInterp.{u}.map₂ (σ ≫ τ)).toNatTrans.app X =
      (listInterp.{u}.map₂ σ).toNatTrans.app X ≫ (listInterp.{u}.map₂ τ).toNatTrans.app X := by
  rw [listInterp.{u}.map₂_comp, Cat.Hom₂.comp_app]

private lemma eval_multiset_comp {S T U : pO ⟶ pO} (σ : S ⟶ T) (τ : T ⟶ U)
    (X : ↑(multisetInterp.{u}.obj pO)) :
    (multisetInterp.{u}.map₂ (σ ≫ τ)).toNatTrans.app X =
      (multisetInterp.{u}.map₂ σ).toNatTrans.app X ≫
        (multisetInterp.{u}.map₂ τ).toNatTrans.app X := by
  rw [multisetInterp.{u}.map₂_comp, Cat.Hom₂.comp_app]

private lemma eval_list_eqToHom {S T : pO ⟶ pO} (h : S = T)
    (X : ↑(listInterp.{u}.obj pO)) :
    (listInterp.{u}.map₂ (eqToHom h)).toNatTrans.app X =
      eqToHom (congrArg (fun f : pO ⟶ pO ↦ (listInterp.{u}.map f).toFunctor.obj X) h) := by
  subst h
  simp

private lemma eval_multiset_eqToHom {S T : pO ⟶ pO} (h : S = T)
    (X : ↑(multisetInterp.{u}.obj pO)) :
    (multisetInterp.{u}.map₂ (eqToHom h)).toNatTrans.app X =
      eqToHom (congrArg (fun f : pO ⟶ pO ↦ (multisetInterp.{u}.map f).toFunctor.obj X) h) := by
  subst h
  simp

/-- **Theorem `thm:distribM`** (first part, `main.tex:454-460, 699`):
`⊗^M : M F ⟶ F M` is a distributive law for the finite multiset monad `(M, μ^M, η^M)` over
`(F, μ^F, η^F)`, transferred directly from `listDistributiveLaw` (Theorem `thm:LF`) via
Corollary `cor:nattranssharp` (`multiset_eq_of_list_eq`). -/
noncomputable def multisetDistributiveLaw :
    DistributiveLaw multisetMonad.{u} nnrealFinsuppMonad.{u} where
  hom := multisetTensorNatTrans.{u}
  mul_left X := by
    let σ : (pQ ≫ pP) ≫ pP ⟶ pP ≫ pQ :=
      (gOtimes ▷ pP) ≫ eqToHom (Bicategory.Strict.assoc pP pQ pP) ≫
        (pP ◁ gOtimes) ≫ eqToHom (Bicategory.Strict.assoc pP pP pQ).symm ≫ (gMuP ▷ pQ)
    let τ : (pQ ≫ pP) ≫ pP ⟶ pP ≫ pQ :=
      eqToHom (Bicategory.Strict.assoc pQ pP pP) ≫ (pQ ◁ gMuP) ≫ gOtimes
    have hL : listInterp.{u}.map₂ σ = listInterp.{u}.map₂ τ := by
      apply Cat.Hom₂.ext
      ext Y
      simp only [σ, τ, eval_list_comp, eval_list_whiskerLeft, eval_list_whiskerRight,
        eval_list_eqToHom]
      change (𝟙 _ ≫ listMonad.{u}.map (listTensorNatTrans.{u}.app Y) ≫ 𝟙 _) ≫
          𝟙 _ ≫ (𝟙 _ ≫ listTensorNatTrans.{u}.app (listMonad.{u}.obj Y) ≫ 𝟙 _) ≫
          𝟙 _ ≫ (𝟙 _ ≫ nnrealFinsuppMonad.{u}.map (listMonad.{u}.μ.app Y) ≫ 𝟙 _) =
        𝟙 _ ≫ (𝟙 _ ≫ listMonad.{u}.μ.app (nnrealFinsuppMonad.{u}.obj Y) ≫ 𝟙 _) ≫
          listTensorNatTrans.{u}.app Y
      simpa only [Category.id_comp, Category.comp_id, Category.assoc, listDistributiveLaw_hom] using
        listDistributiveLaw.{u}.mul_left Y
    let X' : ↑(multisetInterp.{u}.obj pO) := X
    have hMX := congrArg (fun α ↦ α.toNatTrans.app X') (multiset_eq_of_list_eq hL)
    simp only [σ, τ, eval_multiset_comp, eval_multiset_whiskerLeft, eval_multiset_whiskerRight,
      eval_multiset_eqToHom] at hMX
    change (𝟙 _ ≫ multisetMonad.{u}.map (multisetTensorNatTrans.{u}.app X) ≫ 𝟙 _) ≫
        𝟙 _ ≫ (𝟙 _ ≫ multisetTensorNatTrans.{u}.app (multisetMonad.{u}.obj X) ≫ 𝟙 _) ≫
        𝟙 _ ≫ (𝟙 _ ≫ nnrealFinsuppMonad.{u}.map (multisetMonad.{u}.μ.app X) ≫ 𝟙 _) =
      𝟙 _ ≫ (𝟙 _ ≫ multisetMonad.{u}.μ.app (nnrealFinsuppMonad.{u}.obj X) ≫ 𝟙 _) ≫
        multisetTensorNatTrans.{u}.app X at hMX
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using hMX
  unit_right X := by
    let σ : pP ⟶ pP ≫ pQ :=
      eqToHom (Bicategory.Strict.id_comp pP).symm ≫ (gEtaQ ▷ pP) ≫ gOtimes
    let τ : pP ⟶ pP ≫ pQ :=
      eqToHom (Bicategory.Strict.comp_id pP).symm ≫ (pP ◁ gEtaQ)
    have hL : listInterp.{u}.map₂ σ = listInterp.{u}.map₂ τ := by
      apply Cat.Hom₂.ext
      ext Y
      simp only [σ, τ, eval_list_comp, eval_list_whiskerLeft, eval_list_whiskerRight,
        eval_list_eqToHom]
      change 𝟙 _ ≫ (𝟙 _ ≫ listMonad.{u}.map (nnrealFinsuppMonad.{u}.η.app Y) ≫ 𝟙 _) ≫
          listTensorNatTrans.{u}.app Y =
        𝟙 _ ≫ (𝟙 _ ≫ nnrealFinsuppMonad.{u}.η.app (listMonad.{u}.obj Y) ≫ 𝟙 _)
      simpa only [Category.id_comp, Category.comp_id, Category.assoc, listDistributiveLaw_hom] using
        listDistributiveLaw.{u}.unit_right Y
    let X' : ↑(multisetInterp.{u}.obj pO) := X
    have hMX := congrArg (fun α ↦ α.toNatTrans.app X') (multiset_eq_of_list_eq hL)
    simp only [σ, τ, eval_multiset_comp, eval_multiset_whiskerLeft, eval_multiset_whiskerRight,
      eval_multiset_eqToHom] at hMX
    change 𝟙 _ ≫ (𝟙 _ ≫ multisetMonad.{u}.map (nnrealFinsuppMonad.{u}.η.app X) ≫ 𝟙 _) ≫
        multisetTensorNatTrans.{u}.app X =
      𝟙 _ ≫ (𝟙 _ ≫ nnrealFinsuppMonad.{u}.η.app (multisetMonad.{u}.obj X) ≫ 𝟙 _) at hMX
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using hMX
  mul_right X := by
    let σ : pQ ≫ pQ ≫ pP ⟶ pP ≫ pQ :=
      (pQ ◁ gOtimes) ≫ eqToHom (Bicategory.Strict.assoc pQ pP pQ).symm ≫
        (gOtimes ▷ pQ) ≫ eqToHom (Bicategory.Strict.assoc pP pQ pQ) ≫ (pP ◁ gMuQ)
    let τ : pQ ≫ pQ ≫ pP ⟶ pP ≫ pQ :=
      eqToHom (Bicategory.Strict.assoc pQ pQ pP).symm ≫ (gMuQ ▷ pP) ≫ gOtimes
    have hL : listInterp.{u}.map₂ σ = listInterp.{u}.map₂ τ := by
      apply Cat.Hom₂.ext
      ext Y
      simp only [σ, τ, eval_list_comp, eval_list_whiskerLeft, eval_list_whiskerRight,
        eval_list_eqToHom]
      change (𝟙 _ ≫ listTensorNatTrans.{u}.app (nnrealFinsuppMonad.{u}.obj Y) ≫ 𝟙 _) ≫
          𝟙 _ ≫ (𝟙 _ ≫ nnrealFinsuppMonad.{u}.map (listTensorNatTrans.{u}.app Y) ≫ 𝟙 _) ≫
          𝟙 _ ≫ (𝟙 _ ≫ nnrealFinsuppMonad.{u}.μ.app (listMonad.{u}.obj Y) ≫ 𝟙 _) =
        𝟙 _ ≫ (𝟙 _ ≫ listMonad.{u}.map (nnrealFinsuppMonad.{u}.μ.app Y) ≫ 𝟙 _) ≫
          listTensorNatTrans.{u}.app Y
      simpa only [Category.id_comp, Category.comp_id, Category.assoc, listDistributiveLaw_hom] using
        listDistributiveLaw.{u}.mul_right Y
    let X' : ↑(multisetInterp.{u}.obj pO) := X
    have hMX := congrArg (fun α ↦ α.toNatTrans.app X') (multiset_eq_of_list_eq hL)
    simp only [σ, τ, eval_multiset_comp, eval_multiset_whiskerLeft, eval_multiset_whiskerRight,
      eval_multiset_eqToHom] at hMX
    change (𝟙 _ ≫ multisetTensorNatTrans.{u}.app (nnrealFinsuppMonad.{u}.obj X) ≫ 𝟙 _) ≫
        𝟙 _ ≫ (𝟙 _ ≫ nnrealFinsuppMonad.{u}.map (multisetTensorNatTrans.{u}.app X) ≫ 𝟙 _) ≫
        𝟙 _ ≫ (𝟙 _ ≫ nnrealFinsuppMonad.{u}.μ.app (multisetMonad.{u}.obj X) ≫ 𝟙 _) =
      𝟙 _ ≫ (𝟙 _ ≫ multisetMonad.{u}.map (nnrealFinsuppMonad.{u}.μ.app X) ≫ 𝟙 _) ≫
        multisetTensorNatTrans.{u}.app X at hMX
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using hMX
  unit_left X := by
    let σ : pQ ⟶ pP ≫ pQ :=
      eqToHom (Bicategory.Strict.comp_id pQ).symm ≫ (pQ ◁ gEtaP) ≫ gOtimes
    let τ : pQ ⟶ pP ≫ pQ :=
      eqToHom (Bicategory.Strict.id_comp pQ).symm ≫ (gEtaP ▷ pQ)
    have hL : listInterp.{u}.map₂ σ = listInterp.{u}.map₂ τ := by
      apply Cat.Hom₂.ext
      ext Y
      simp only [σ, τ, eval_list_comp, eval_list_whiskerLeft, eval_list_whiskerRight,
        eval_list_eqToHom]
      change 𝟙 _ ≫ (𝟙 _ ≫ listMonad.{u}.η.app (nnrealFinsuppMonad.{u}.obj Y) ≫ 𝟙 _) ≫
          listTensorNatTrans.{u}.app Y =
        𝟙 _ ≫ (𝟙 _ ≫ nnrealFinsuppMonad.{u}.map (listMonad.{u}.η.app Y) ≫ 𝟙 _)
      simpa only [Category.id_comp, Category.comp_id, Category.assoc, listDistributiveLaw_hom] using
        listDistributiveLaw.{u}.unit_left Y
    let X' : ↑(multisetInterp.{u}.obj pO) := X
    have hMX := congrArg (fun α ↦ α.toNatTrans.app X') (multiset_eq_of_list_eq hL)
    simp only [σ, τ, eval_multiset_comp, eval_multiset_whiskerLeft, eval_multiset_whiskerRight,
      eval_multiset_eqToHom] at hMX
    change 𝟙 _ ≫ (𝟙 _ ≫ multisetMonad.{u}.η.app (nnrealFinsuppMonad.{u}.obj X) ≫ 𝟙 _) ≫
        multisetTensorNatTrans.{u}.app X =
      𝟙 _ ≫ (𝟙 _ ≫ nnrealFinsuppMonad.{u}.map (multisetMonad.{u}.η.app X) ≫ 𝟙 _) at hMX
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using hMX

@[simp]
theorem multisetDistributiveLaw_hom :
    multisetDistributiveLaw.{u}.hom = multisetTensorNatTrans.{u} := by
  unfold multisetDistributiveLaw
  rfl

/-- Transfer of the monad associativity law of `M` from `L` via Corollary `cor:nattranssharp`
(`main.tex:699`). -/
theorem multisetMonad_assoc_via_sharp (X : Type u) :
    multisetMonad.{u}.map (multisetMonad.{u}.μ.app X) ≫ multisetMonad.{u}.μ.app X =
      multisetMonad.{u}.μ.app (multisetMonad.{u}.obj X) ≫ multisetMonad.{u}.μ.app X := by
  let σ : (pP ≫ pP) ≫ pP ⟶ pP := (gMuP ▷ pP) ≫ gMuP
  let τ : (pP ≫ pP) ≫ pP ⟶ pP :=
    eqToHom (Bicategory.Strict.assoc pP pP pP) ≫ (pP ◁ gMuP) ≫ gMuP
  have hL : listInterp.{u}.map₂ σ = listInterp.{u}.map₂ τ := by
    apply Cat.Hom₂.ext
    ext Y
    simp only [σ, τ, eval_list_comp, eval_list_whiskerLeft, eval_list_whiskerRight,
      eval_list_eqToHom]
    change (𝟙 _ ≫ listMonad.{u}.map (listMonad.{u}.μ.app Y) ≫ 𝟙 _) ≫ listMonad.{u}.μ.app Y =
      𝟙 _ ≫ (𝟙 _ ≫ listMonad.{u}.μ.app (listMonad.{u}.obj Y) ≫ 𝟙 _) ≫ listMonad.{u}.μ.app Y
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using listMonad.{u}.assoc Y
  let X' : ↑(multisetInterp.{u}.obj pO) := X
  have hMX := congrArg (fun α ↦ α.toNatTrans.app X') (multiset_eq_of_list_eq hL)
  simp only [σ, τ, eval_multiset_comp, eval_multiset_whiskerLeft, eval_multiset_whiskerRight,
    eval_multiset_eqToHom] at hMX
  change (𝟙 _ ≫ multisetMonad.{u}.map (multisetMonad.{u}.μ.app X) ≫ 𝟙 _) ≫
      multisetMonad.{u}.μ.app X =
    𝟙 _ ≫ (𝟙 _ ≫ multisetMonad.{u}.μ.app (multisetMonad.{u}.obj X) ≫ 𝟙 _) ≫
      multisetMonad.{u}.μ.app X at hMX
  simpa only [Category.id_comp, Category.comp_id, Category.assoc] using hMX

/-- Transfer of the left unit monad law of `M` from `L` via Corollary `cor:nattranssharp`
(`main.tex:699`). -/
theorem multisetMonad_left_unit_via_sharp (X : Type u) :
    multisetMonad.{u}.η.app (multisetMonad.{u}.obj X) ≫ multisetMonad.{u}.μ.app X =
      𝟙 (multisetMonad.{u}.obj X) := by
  let σ : pP ⟶ pP := eqToHom (Bicategory.Strict.comp_id pP).symm ≫ (pP ◁ gEtaP) ≫ gMuP
  let τ : pP ⟶ pP := 𝟙 pP
  have hL : listInterp.{u}.map₂ σ = listInterp.{u}.map₂ τ := by
    apply Cat.Hom₂.ext
    ext Y
    simp only [σ, τ, eval_list_comp, eval_list_whiskerLeft, eval_list_eqToHom,
      listInterp.{u}.map₂_id, Cat.Hom₂.id_app]
    change 𝟙 _ ≫ (𝟙 _ ≫ listMonad.{u}.η.app (listMonad.{u}.obj Y) ≫ 𝟙 _) ≫
        listMonad.{u}.μ.app Y =
      𝟙 (listMonad.{u}.obj Y)
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using listMonad.{u}.left_unit Y
  let X' : ↑(multisetInterp.{u}.obj pO) := X
  have hMX := congrArg (fun α ↦ α.toNatTrans.app X') (multiset_eq_of_list_eq hL)
  simp only [σ, τ, eval_multiset_comp, eval_multiset_whiskerLeft, eval_multiset_eqToHom,
    multisetInterp.{u}.map₂_id, Cat.Hom₂.id_app] at hMX
  change 𝟙 _ ≫ (𝟙 _ ≫ multisetMonad.{u}.η.app (multisetMonad.{u}.obj X) ≫ 𝟙 _) ≫
      multisetMonad.{u}.μ.app X =
    𝟙 (multisetMonad.{u}.obj X) at hMX
  simpa only [Category.id_comp, Category.comp_id, Category.assoc] using hMX

/-- Transfer of the right unit monad law of `M` from `L` via Corollary `cor:nattranssharp`
(`main.tex:699`). -/
theorem multisetMonad_right_unit_via_sharp (X : Type u) :
    multisetMonad.{u}.map (multisetMonad.{u}.η.app X) ≫ multisetMonad.{u}.μ.app X =
      𝟙 (multisetMonad.{u}.obj X) := by
  let σ : pP ⟶ pP := eqToHom (Bicategory.Strict.id_comp pP).symm ≫ (gEtaP ▷ pP) ≫ gMuP
  let τ : pP ⟶ pP := 𝟙 pP
  have hL : listInterp.{u}.map₂ σ = listInterp.{u}.map₂ τ := by
    apply Cat.Hom₂.ext
    ext Y
    simp only [σ, τ, eval_list_comp, eval_list_whiskerRight, eval_list_eqToHom,
      listInterp.{u}.map₂_id, Cat.Hom₂.id_app]
    change 𝟙 _ ≫ (𝟙 _ ≫ listMonad.{u}.map (listMonad.{u}.η.app Y) ≫ 𝟙 _) ≫
        listMonad.{u}.μ.app Y =
      𝟙 (listMonad.{u}.obj Y)
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using listMonad.{u}.right_unit Y
  let X' : ↑(multisetInterp.{u}.obj pO) := X
  have hMX := congrArg (fun α ↦ α.toNatTrans.app X') (multiset_eq_of_list_eq hL)
  simp only [σ, τ, eval_multiset_comp, eval_multiset_whiskerRight, eval_multiset_eqToHom,
    multisetInterp.{u}.map₂_id, Cat.Hom₂.id_app] at hMX
  change 𝟙 _ ≫ (𝟙 _ ≫ multisetMonad.{u}.map (multisetMonad.{u}.η.app X) ≫ 𝟙 _) ≫
      multisetMonad.{u}.μ.app X =
    𝟙 (multisetMonad.{u}.obj X) at hMX
  simpa only [Category.id_comp, Category.comp_id, Category.assoc] using hMX

/-! ### Specialization of `⊗^M` to finite distributions `⊗^M : MD ⟶ DM` (`main.tex:456-468`) -/

/-- Total mass preservation for `⊗^M` on multisets of finite distributions (`main.tex:461-466`):
`∑_{m ∈ MX} ⊗^M_X(♯_{FX}(ds))(m) = 1`. -/
theorem totalWeight_multisetTensor_finDist {X : Type u} (m : FinDist X →₀ ℕ) :
    totalWeight (multisetTensorFun (m.mapDomain FinDist.toFinsupp)) = 1 := by
  obtain ⟨ds, rfl⟩ := parikh_surjective (FinDist X) m
  rw [mapDomain_parikh, multisetTensorFun_parikh, totalWeight_mapDomain,
    ← listDistTensor_toFinsupp]
  exact (listDistTensor ds).sum_eq_one

/-- The restricted map `⊗^M_X : M D X → D M X` sending a finite multiset of finite
distributions to a finite distribution over finite multisets (`main.tex:456`). -/
noncomputable def multisetDistTensor {X : Type u} (m : FinDist X →₀ ℕ) : FinDist (X →₀ ℕ) where
  toFinsupp := multisetTensorFun (m.mapDomain FinDist.toFinsupp)
  sum_eq_one := totalWeight_multisetTensor_finDist m

@[simp]
theorem multisetDistTensor_toFinsupp {X : Type u} (m : FinDist X →₀ ℕ) :
    (multisetDistTensor m).toFinsupp = multisetTensorFun (m.mapDomain FinDist.toFinsupp) := by
  unfold multisetDistTensor
  rfl

/-- `multisetDistTensor` on `parikh ds` is the pushforward of `listDistTensor ds` along `parikh`. -/
theorem multisetDistTensor_parikh {X : Type u} (ds : List (FinDist X)) :
    multisetDistTensor (parikh ds) = (listDistTensor ds).map parikh := by
  apply FinDist.ext
  rw [multisetDistTensor_toFinsupp, mapDomain_parikh, multisetTensorFun_parikh,
    FinDist.map_toFinsupp, listDistTensor_toFinsupp]

/-- The natural transformation `⊗^M : M D ⟶ D M` restricting `⊗^M : M F ⟶ F M`. -/
noncomputable def multisetDistTensorNatTrans :
    finDistMonad.{u}.toFunctor ⋙ multisetMonad.{u}.toFunctor ⟶
      multisetMonad.{u}.toFunctor ⋙ finDistMonad.{u}.toFunctor where
  app X := TypeCat.ofHom multisetDistTensor
  naturality X Y h := by
    apply ConcreteCategory.hom_ext
    intro (m : FinDist X →₀ ℕ)
    apply FinDist.ext
    change multisetTensorFun ((m.mapDomain (FinDist.map h)).mapDomain FinDist.toFinsupp) =
      (multisetTensorFun (m.mapDomain FinDist.toFinsupp)).mapDomain (Finsupp.mapDomain h)
    rw [mapDomain_multisetTensorFun, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl

theorem multisetDistTensorNatTrans_app_apply {X : Type u} (m : FinDist X →₀ ℕ) :
    multisetDistTensorNatTrans.app X m = multisetDistTensor m := by
  unfold multisetDistTensorNatTrans
  rfl

/-- `multisetDistTensorNatTrans` commutes with the submonad inclusion `D ⟶ F`. -/
theorem multisetDistTensorNatTrans_toNNRealFinsupp :
    multisetDistTensorNatTrans.{u} ≫
        Functor.whiskerLeft multisetMonad.{u}.toFunctor finDistToNNRealFinsupp.{u}.toNatTrans =
      Functor.whiskerRight finDistToNNRealFinsupp.{u}.toNatTrans multisetMonad.{u}.toFunctor ≫
        multisetTensorNatTrans.{u} := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro (m : FinDist X →₀ ℕ)
  change finDistToNNRealFinsupp.{u}.app (X →₀ ℕ) (multisetDistTensorNatTrans.{u}.app X m) =
    multisetTensorNatTrans.{u}.app X (m.mapDomain (finDistToNNRealFinsupp.{u}.app X))
  rw [multisetDistTensorNatTrans_app_apply, finDistToNNRealFinsupp_app_apply,
    multisetDistTensor_toFinsupp]
  exact (congrArg (fun f ↦ multisetTensorFun (m.mapDomain f))
    (funext finDistToNNRealFinsupp_app_apply).symm).trans
    (multisetTensorNatTrans_app_apply _).symm

/-- **Theorem `thm:distribM`** (second part, `main.tex:454-468`):
Restricted to finite multisets of finite distributions, `⊗^M` specializes to a distributive law
`⊗^M : M D ⟶ D M` of the finite multiset monad `M` over the finite distribution monad `D`. -/
noncomputable def multisetDistDistributiveLaw :
    DistributiveLaw multisetMonad.{u} finDistMonad.{u} where
  hom := multisetDistTensorNatTrans.{u}
  mul_left X := by
    apply ConcreteCategory.hom_ext
    intro (mss : (FinDist X →₀ ℕ) →₀ ℕ)
    apply FinDist.ext
    have hM := congrArg (fun f ↦ f ((mss.mapDomain (Finsupp.mapDomain FinDist.toFinsupp))))
      (multisetDistributiveLaw.{u}.mul_left X)
    rw [multisetDistributiveLaw_hom] at hM
    have hM' : (multisetTensorFun ((mss.mapDomain (Finsupp.mapDomain FinDist.toFinsupp)).mapDomain
        multisetTensorFun)).mapDomain (finsuppMul ℕ) =
      multisetTensorFun (finsuppMul ℕ (mss.mapDomain (Finsupp.mapDomain FinDist.toFinsupp))) := by
      have h1 : (multisetTensorFun ((mss.mapDomain (Finsupp.mapDomain FinDist.toFinsupp)).mapDomain
          multisetTensorFun)).mapDomain (finsuppMul ℕ) =
        (multisetTensorNatTrans.{u}.app (X →₀ ℕ)
          ((mss.mapDomain (Finsupp.mapDomain FinDist.toFinsupp)).mapDomain
            (multisetTensorNatTrans.{u}.app X))).mapDomain (finsuppMul ℕ) :=
        congrArg (Finsupp.mapDomain (finsuppMul ℕ))
          ((multisetTensorNatTrans_app_apply _).symm.trans
            (congrArg (fun g ↦ multisetTensorNatTrans.{u}.app (X →₀ ℕ)
              ((mss.mapDomain (Finsupp.mapDomain FinDist.toFinsupp)).mapDomain g))
              (funext multisetTensorNatTrans_app_apply).symm))
      exact h1.trans (hM.trans (multisetTensorNatTrans_app_apply _))
    change (multisetTensorFun ((mss.mapDomain multisetDistTensor).mapDomain
        FinDist.toFinsupp)).mapDomain (finsuppMul ℕ) =
      multisetTensorFun ((finsuppMul ℕ mss).mapDomain FinDist.toFinsupp)
    have hL : (mss.mapDomain multisetDistTensor).mapDomain FinDist.toFinsupp =
        (mss.mapDomain (Finsupp.mapDomain FinDist.toFinsupp)).mapDomain multisetTensorFun := by
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl
    have hR : (finsuppMul ℕ mss).mapDomain FinDist.toFinsupp =
        finsuppMul ℕ (mss.mapDomain (Finsupp.mapDomain FinDist.toFinsupp)) := by
      have hnat := congrArg (fun f ↦ f mss)
        (multisetMonad.{u}.μ.naturality (TypeCat.ofHom (FinDist.toFinsupp (X := X))))
      exact hnat.symm
    rw [hL, hR]
    exact hM'
  unit_right X := by
    apply ConcreteCategory.hom_ext
    intro (m : X →₀ ℕ)
    apply FinDist.ext
    have hM := congrArg (fun f ↦ f m) (multisetDistributiveLaw.{u}.unit_right X)
    rw [multisetDistributiveLaw_hom] at hM
    have hM' : multisetTensorFun (m.mapDomain (fun a ↦ Finsupp.single a (1 : ℝ≥0))) =
        Finsupp.single m 1 :=
      (multisetTensorNatTrans_app_apply _).symm.trans hM
    change multisetTensorFun ((m.mapDomain FinDist.dirac).mapDomain FinDist.toFinsupp) =
      Finsupp.single m 1
    rw [← Finsupp.mapDomain_comp]
    exact hM'
  mul_right X := by
    apply ConcreteCategory.hom_ext
    intro (mm : FinDist (FinDist X) →₀ ℕ)
    apply FinDist.ext
    let mm' : ((X →₀ ℝ≥0) →₀ ℝ≥0) →₀ ℕ :=
      mm.mapDomain fun dd ↦ dd.toFinsupp.mapDomain FinDist.toFinsupp
    have hM := congrArg (fun f ↦ f mm') (multisetDistributiveLaw.{u}.mul_right X)
    rw [multisetDistributiveLaw_hom] at hM
    have hM' : finsuppMul ℝ≥0 ((multisetTensorFun mm').mapDomain multisetTensorFun) =
        multisetTensorFun (mm'.mapDomain (finsuppMul ℝ≥0)) := by
      have hfun : (⇑(multisetTensorNatTrans.{u}.app X) :
          ((X →₀ ℝ≥0) →₀ ℕ) → ((X →₀ ℕ) →₀ ℝ≥0)) = multisetTensorFun :=
        funext multisetTensorNatTrans_app_apply
      have h1 : (multisetTensorFun mm').mapDomain multisetTensorFun =
          (multisetTensorNatTrans.{u}.app (X →₀ ℝ≥0) mm').mapDomain
            (multisetTensorNatTrans.{u}.app X) :=
        (congrArg (fun v ↦ v.mapDomain multisetTensorFun)
          (multisetTensorNatTrans_app_apply mm').symm).trans
          (congrArg (fun g ↦ Finsupp.mapDomain g (multisetTensorNatTrans.{u}.app (X →₀ ℝ≥0) mm'))
            hfun.symm)
      exact (congrArg (finsuppMul ℝ≥0) h1).trans (hM.trans (multisetTensorNatTrans_app_apply _))
    change finsuppMul ℝ≥0 (((multisetTensorFun (mm.mapDomain FinDist.toFinsupp)).mapDomain
        multisetDistTensor).mapDomain FinDist.toFinsupp) =
      multisetTensorFun ((mm.mapDomain FinDist.join).mapDomain FinDist.toFinsupp)
    have hL : ((multisetTensorFun (mm.mapDomain FinDist.toFinsupp)).mapDomain
        multisetDistTensor).mapDomain FinDist.toFinsupp =
        (multisetTensorFun mm').mapDomain multisetTensorFun := by
      rw [← Finsupp.mapDomain_comp]
      have hcomp : (@FinDist.toFinsupp (X →₀ ℕ) ∘ @multisetDistTensor X) =
          (multisetTensorFun ∘ Finsupp.mapDomain (@FinDist.toFinsupp X)) := rfl
      rw [hcomp, Finsupp.mapDomain_comp, mapDomain_multisetTensorFun, ← Finsupp.mapDomain_comp]
      rfl
    have hR : (mm.mapDomain FinDist.join).mapDomain FinDist.toFinsupp =
        mm'.mapDomain (finsuppMul ℝ≥0) := by
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl
    rw [hL, hR]
    exact hM'
  unit_left X := by
    apply ConcreteCategory.hom_ext
    intro (d : FinDist X)
    apply FinDist.ext
    have hM := congrArg (fun f ↦ f d.toFinsupp) (multisetDistributiveLaw.{u}.unit_left X)
    rw [multisetDistributiveLaw_hom] at hM
    have hM' : multisetTensorFun (Finsupp.single d.toFinsupp 1) =
        d.toFinsupp.mapDomain (fun a ↦ Finsupp.single a 1) :=
      (multisetTensorNatTrans_app_apply _).symm.trans hM
    change multisetTensorFun ((Finsupp.single d 1).mapDomain FinDist.toFinsupp) =
      d.toFinsupp.mapDomain (fun a ↦ Finsupp.single a 1)
    rw [Finsupp.mapDomain_single]
    exact hM'

/-! ### Non-degenerate concrete witnesses -/

/-- Non-Dirac finite distribution `(1/3) δ_false + (2/3) δ_true` on `Bool`. -/
private noncomputable def witnessDist₁ : FinDist Bool where
  toFinsupp := Finsupp.single false ((1 : ℝ≥0) / 3) + Finsupp.single true ((2 : ℝ≥0) / 3)
  sum_eq_one := by
    rw [totalWeight_add, totalWeight_single, totalWeight_single]
    ext
    norm_num

/-- Non-Dirac finite distribution `(1/2) δ_false + (1/2) δ_true` on `Bool`. -/
private noncomputable def witnessDist₂ : FinDist Bool where
  toFinsupp := Finsupp.single false ((1 : ℝ≥0) / 2) + Finsupp.single true ((1 : ℝ≥0) / 2)
  sum_eq_one := by
    rw [totalWeight_add, totalWeight_single, totalWeight_single]
    ext
    norm_num

/-- Concrete non-degenerate evaluation witness for `⊗^L : LD ⟶ DL` and `⊗^M : MD ⟶ DM`:
on `d₁ = (1/3)δ_false + (2/3)δ_true` and `d₂ = (1/2)δ_false + (1/2)δ_true`, `⊗^L` assigns
distinct weights `1/6` and `1/3` to `[false, true]` and `[true, false]`, while `⊗^M` sums
the fiber to assign weight `1/2` to the multiset `{false, true}`. -/
example :
    listDistTensor [witnessDist₁, witnessDist₂] [false, true] = 1 / 6 ∧
    listDistTensor [witnessDist₁, witnessDist₂] [true, false] = 1 / 3 ∧
    multisetDistTensor (parikh [witnessDist₁, witnessDist₂]) (parikh [false, true]) = 1 / 2 := by
  have hd₁f : witnessDist₁.toFinsupp false = 1 / 3 := by
    simp [witnessDist₁]
  have hd₁t : witnessDist₁.toFinsupp true = 2 / 3 := by
    simp [witnessDist₁]
  have hd₂f : witnessDist₂.toFinsupp false = 1 / 2 := by
    simp [witnessDist₂]
  have hd₂t : witnessDist₂.toFinsupp true = 1 / 2 := by
    simp [witnessDist₂]
  have hL1 : listDistTensor [witnessDist₁, witnessDist₂] [false, true] = 1 / 6 := by
    rw [← FinDist.coe_toFinsupp, listDistTensor_toFinsupp, List.map_cons, List.map_cons,
      List.map_nil, listTensor_apply]
    simp only [List.length_cons, List.length_nil, ↓reduceDIte]
    change (∏ i : Fin 2, [witnessDist₁.toFinsupp, witnessDist₂.toFinsupp][i.val]
      ([false, true][i.val])) = 1 / 6
    rw [Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ, hd₁f, hd₂t]
    ext
    norm_num
  have hL2 : listDistTensor [witnessDist₁, witnessDist₂] [true, false] = 1 / 3 := by
    rw [← FinDist.coe_toFinsupp, listDistTensor_toFinsupp, List.map_cons, List.map_cons,
      List.map_nil, listTensor_apply]
    simp only [List.length_cons, List.length_nil, ↓reduceDIte]
    change (∏ i : Fin 2, [witnessDist₁.toFinsupp, witnessDist₂.toFinsupp][i.val]
      ([true, false][i.val])) = 1 / 3
    rw [Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ, hd₁t, hd₂f]
    ext
    norm_num
  refine ⟨hL1, hL2, ?_⟩
  rw [← FinDist.coe_toFinsupp, multisetDistTensor_parikh, FinDist.map_toFinsupp,
    listDistTensor_toFinsupp, List.map_cons, List.map_cons, List.map_nil,
    ← multisetTensorFun_parikh, multisetTensorFun_parikh_apply]
  have hfilter :
      (listTensor [witnessDist₁.toFinsupp, witnessDist₂.toFinsupp]).support.filter
        (fun a ↦ parikh a = parikh [false, true]) = {[false, true], [true, false]} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      mem_support_listTensor_iff, List.length_cons, List.length_nil]
    constructor
    · rintro ⟨⟨hlen, _⟩, hpar⟩
      match l with
      | [a, b] =>
        have hc : parikh [a, b] false = 1 ∧ parikh [a, b] true = 1 := by
          rw [hpar]
          simp [parikh_cons, parikh_nil]
        cases a <;> cases b <;> simp_all [parikh_cons, parikh_nil]
    · rintro (rfl | rfl)
      · refine ⟨⟨rfl, fun i ↦ ?_⟩, rfl⟩
        fin_cases i
        · simp [hd₁f]
        · simp [hd₂t]
      · refine ⟨⟨rfl, fun i ↦ ?_⟩, ?_⟩
        · fin_cases i
          · simp [hd₁t]
          · simp [hd₂f]
        · simp [parikh_cons, parikh_nil, add_comm]
  rw [hfilter, Finset.sum_pair (by decide)]
  have hL1' : listTensor [witnessDist₁.toFinsupp, witnessDist₂.toFinsupp] [false, true] =
      1 / 6 := by
    simpa [← FinDist.coe_toFinsupp, listDistTensor_toFinsupp] using hL1
  have hL2' : listTensor [witnessDist₁.toFinsupp, witnessDist₂.toFinsupp] [true, false] =
      1 / 3 := by
    simpa [← FinDist.coe_toFinsupp, listDistTensor_toFinsupp] using hL2
  rw [hL1', hL2']
  ext
  norm_num

/-- Non-degeneracy witness for Theorem `thm:nattranssharp` and Corollary `cor:nattranssharp`:
`parikhSharpTwoNatTrans` is an epic 2-natural transformation whose component at `P` is not
injective (hence not an isomorphism). -/
example :
    parikhSharpTwoNatTrans.{0}.IsEpic ∧
    ∃ (f : List Bool → (Bool →₀ ℕ)),
      TypeCat.ofHom f =
        (parikhSharpTwoNatTrans.{0}.app pP).toNatTrans.app (X := (Bool : Type 0)) ∧
      ∃ l₁ l₂ : List Bool, l₁ ≠ l₂ ∧ f l₁ = f l₂ := by
  refine ⟨parikhSharpTwoNatTrans_isEpic, parikh, ?_, [false, true], [true, false], by decide, ?_⟩
  · have h1 := sharpTwoNatTrans_app listInterp.{0} multisetInterp.{0} interp_obj_eq
      parikhSharpGen parikhSharpGen_comm pP
    have h2 : parikhSharpTwoNatTrans.{0}.app pP =
        sharpPath listInterp.{0} multisetInterp.{0} interp_obj_eq parikhSharpGen pP := h1
    have h3 : (parikhSharpTwoNatTrans.{0}.app pP).toNatTrans.app (X := (Bool : Type 0)) =
        parikhNatTrans.{0}.app Bool :=
      (congrArg (fun α ↦ α.toNatTrans.app (X := (Bool : Type 0))) h2).trans
        (parikhSharpPath_P_app Bool)
    rw [h3]
    apply ConcreteCategory.hom_ext
    intro l
    exact (parikhNatTrans_app_apply l).symm
  · simp [parikh_cons, parikh_nil, add_comm]

end Papers.arxiv_2301_10812
