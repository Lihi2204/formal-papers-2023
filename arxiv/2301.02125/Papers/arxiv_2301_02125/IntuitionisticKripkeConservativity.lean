module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v3,
   https://arxiv.org/abs/2301.02125v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02125.IntuitionisticCompleteness

import Mathlib.Tactic.FinCases

/-!
# Kripke Preorder Semantics and Conservativity of Accessibility Transitivity

Formalizes the concluding Kripke preorder comparison and transitivity-extension conservativity of
Section 6.4 (`main.tex`, lines 2165–2173) of Alexander V. Gheorghiu
and David J. Pym, *Defining Logical Systems via Algebraic Constraints on Proofs*
(`arXiv:2301.02125v3`): adding accessibility transitivity `∀ x y z, x R y ∧ y R z ⇒ x R z` to
`Ω_IPL` (`iplKripkeTheory`) and the corresponding rule `x R y, y R z, Π ▷ Σ` from
`x R y, y R z, x R z, Π ▷ Σ` to `RJ` (`RJTransProves`) yields a tractable theory and relational
calculus conservative over `RJ⁺` and `RJ`, while `iplFrameSemantics` and transitive Kripke preorder
semantics `kripkeIPLFrameSemantics` validate identical intuitionistic sequents.

## Main declarations

- Transitive Kripke theory and semantics: `iplTransAx`, `iplKripkeTheory`,
  `iplTransAx_isSentence`, `iplKripkeTheory_isTractableTheory`, `kripkeIPLFrameSemantics`,
  `iplFrameSemantics_valid_iff_kripkeValid`.
- Extended relational calculus `RJ_trans` and conservativity: `RJTransProves`,
  `RJProves.to_rjTransProves`, `RJTransProves.sound_meta`, `RJTransProves.sound_kripke`,
  `rjTransProves_iff_rjPlusProves`, `rjTransProves_iff_rjProves`.

## Source correspondence

- `main.tex` (Section 6.4, Kripke preorder comparison and
  transitivity rule on lines 2165–2172): `iplTransAx`, `iplKripkeTheory`,
  `iplKripkeTheory_isTractableTheory`, `kripkeIPLFrameSemantics`, `RJTransProves`,
  `iplFrameSemantics_valid_iff_kripkeValid`, `rjTransProves_iff_rjPlusProves`,
  `rjTransProves_iff_rjProves`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v w u'

open FirstOrder FirstOrder.Language

/-! ### Transitive Kripke First-Order Theory and Preorder Frame Semantics -/

section KripkeTransitivityConservativity
variable {A : Type u} {V : Type w}

/-- First-order transitivity sentence `∀ x y z, x R y ∧ y R z ⇒ x R z` in `iplFusionLang A`. -/
def iplTransAx (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.all (.imp
    (.and (iplAccB (iplBVar 0) (iplBVar 1)) (iplAccB (iplBVar 1) (iplBVar 2)))
    (iplAccB (iplBVar 0) (iplBVar 2)))))

/-- Extended first-order theory `Ω_IPL ∪ {trans}` for transitive Kripke intuitionistic frames. -/
def iplKripkeTheory (A : Type u) (V : Type w) : Multiset (MetaFormula (iplFusionLang A) V) :=
  iplTransAx A V ::ₘ iplTheory A V

/-- `iplTransAx A V` is a closed first-order sentence. -/
theorem iplTransAx_isSentence : (iplTransAx A V).IsSentence := by
  rw [BoundedMetaFormula.isSentence_iff]
  ext x; simp [iplTransAx, Fin.forall_fin_two]

/-- `iplKripkeTheory A V` is a tractable first-order theory. -/
theorem iplKripkeTheory_isTractableTheory : IsTractableTheory (iplKripkeTheory A V) := by
  intro φ hφ
  rcases Multiset.mem_cons.mp hφ with rfl | hmem
  · exact ⟨Or.inl ⟨⟨trivial, trivial⟩, by simp, trivial, by simp⟩, iplTransAx_isSentence⟩
  · exact iplTheory_isTractableTheory φ hmem

/-- Classical Kripke preorder frame semantics `⟨K_Kripke, ⊩⟩` for IPL over `iplBotAlphabet A`. -/
def kripkeIPLFrameSemantics (A : Type u) : FrameSemantics.{u, 0, 0, u'} [2] (iplBotAlphabet A) :=
  ⟨{ M | IsKripkeIntuitionisticModel M }, iplSatRel A⟩

/-- Equivalence of validity in `iplFrameSemantics` and in transitive Kripke preorder semantics
`kripkeIPLFrameSemantics` on comma/semicolon contexts. -/
theorem iplFrameSemantics_valid_iff_kripkeValid {Γ Δ : PropContext (iplBotAlphabet A)}
    (hΓ : IsBotCommaContext Γ) (hΔ : IsBotSemiContext Δ) :
    (iplFrameSemantics.{u, u'} A).Valid Γ Δ ↔ (kripkeIPLFrameSemantics.{u, u'} A).Valid Γ Δ := by
  refine ⟨fun hval M hK ↦ hval M hK.to_isIntuitionisticModel, fun hkval ↦ ?_⟩
  have hform : RJPlusFormProves (Multiset.ofList (botContextFormulas Γ))
      (Multiset.ofList (botContextFormulas Δ)) := by
    refine rjPlusFormProves_of_kripke_valid.{u, u'} fun M hK w hL ↦ ?_
    have hsatΓ := hΓ.sat_iff.mpr fun φ hφ ↦ hL φ (Multiset.mem_coe.mpr hφ)
    rcases hΔ.sat_iff.mp (hkval M hK w hsatΓ) with ⟨ψ, hψ, hs⟩
    exact ⟨ψ, Multiset.mem_coe.mpr hψ, hs⟩
  refine (iplFrameSemantics_valid_iff Γ Δ).mpr fun M hM w hsatΓ ↦ ?_
  rcases hform.sound_ipl M hM w (fun φ hφ ↦ hΓ.sat_iff.mp hsatΓ φ (Multiset.mem_coe.mp hφ))
    with ⟨ψ, hψ, hs⟩
  exact hΔ.sat_iff.mpr ⟨ψ, Multiset.mem_coe.mp hψ, hs⟩

/-! ### Extended Relational Calculus `RJ_trans` and Conservativity -/

/-- Relational calculus `RJ_trans` obtained by extending `RJ` with the accessibility-transitivity
rule `x R y, y R z, Π ▷ Σ` from `x R y, y R z, x R z, Π ▷ Σ`. -/
inductive RJTransProves :
    Multiset (MetaFormula (iplFusionLang A) V) →
    Multiset (MetaFormula (iplFusionLang A) V) → Prop
  /-- Left contraction. -/
  | cont {Φ : MetaFormula (iplFusionLang A) V} {L₀ R₀} :
      RJTransProves (Φ ::ₘ Φ ::ₘ L₀) R₀ → RJTransProves (Φ ::ₘ L₀) R₀
  /-- Identity axiom. -/
  | taut (Φ : MetaFormula (iplFusionLang A) V) (L₀ R₀) : RJTransProves (Φ ::ₘ L₀) (Φ ::ₘ R₀)
  /-- Falsum axiom. -/
  | bot (L₀ R₀) : RJTransProves (.bot ::ₘ L₀) R₀
  /-- Reflexivity axiom `Π ▷ Σ, x R x`. -/
  | ref (x : V) (L₀ R₀) : RJTransProves L₀ (iplAccAtom x x ::ₘ R₀)
  /-- Accessibility transitivity rule `x R y, y R z, Π ▷ Σ` from `x R y, y R z, x R z, Π ▷ Σ`. -/
  | trans (x y z : V) {L₀ R₀} :
      RJTransProves (iplAccAtom x y ::ₘ iplAccAtom y z ::ₘ iplAccAtom x z ::ₘ L₀) R₀ →
      RJTransProves (iplAccAtom x y ::ₘ iplAccAtom y z ::ₘ L₀) R₀
  /-- Conjunction-left rule. -/
  | andL (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJTransProves (iplSatForm x φ ::ₘ iplSatForm x ψ ::ₘ L₀) R₀ →
      RJTransProves (iplSatForm x (iplBotAnd φ ψ) ::ₘ L₀) R₀
  /-- Conjunction-right rule. -/
  | andR (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJTransProves L₀ (iplSatForm x φ ::ₘ R₀) → RJTransProves L₀ (iplSatForm x ψ ::ₘ R₀) →
      RJTransProves L₀ (iplSatForm x (iplBotAnd φ ψ) ::ₘ R₀)
  /-- Disjunction-left rule. -/
  | orL (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJTransProves (iplSatForm x φ ::ₘ L₀) R₀ → RJTransProves (iplSatForm x ψ ::ₘ L₀) R₀ →
      RJTransProves (iplSatForm x (iplBotOr φ ψ) ::ₘ L₀) R₀
  /-- Disjunction-right rule. -/
  | orR (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJTransProves L₀ (iplSatForm x φ ::ₘ iplSatForm x ψ ::ₘ R₀) →
      RJTransProves L₀ (iplSatForm x (iplBotOr φ ψ) ::ₘ R₀)
  /-- Implication-left rule. -/
  | impL (x y : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJTransProves L₀ (iplAccAtom x y ::ₘ R₀) →
      RJTransProves L₀ (iplSatForm y φ ::ₘ R₀) →
      RJTransProves (iplSatForm y ψ ::ₘ L₀) R₀ →
      RJTransProves (iplSatForm x (iplBotImp φ ψ) ::ₘ L₀) R₀
  /-- Implication-right rule with fresh eigenvariable `y`. -/
  | impR (x y : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      y ∉ sequentFreeVars L₀ (iplSatForm x (iplBotImp φ ψ) ::ₘ R₀) →
      RJTransProves (iplAccAtom x y ::ₘ iplSatForm y φ ::ₘ L₀) (iplSatForm y ψ ::ₘ R₀) →
      RJTransProves L₀ (iplSatForm x (iplBotImp φ ψ) ::ₘ R₀)
  /-- Context persistence rule. -/
  | pers (x y : V) (Γ : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJTransProves (iplAccAtom x y ::ₘ iplSatCtx x Γ ::ₘ iplSatCtx y Γ ::ₘ L₀) R₀ →
      RJTransProves (iplAccAtom x y ::ₘ iplSatCtx x Γ ::ₘ L₀) R₀
  /-- Object falsum-left rule. -/
  | botL (x : V) {L₀ R₀} :
      RJTransProves (.bot ::ₘ L₀) R₀ → RJTransProves (iplSatForm x iplBot ::ₘ L₀) R₀
  /-- Object falsum-right rule. -/
  | botR (x : V) {L₀ R₀} :
      RJTransProves L₀ (.bot ::ₘ R₀) → RJTransProves L₀ (iplSatForm x iplBot ::ₘ R₀)
  /-- Comma-left rule. -/
  | commaL (x : V) (Γ Γ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJTransProves (iplSatCtx x Γ ::ₘ iplSatCtx x Γ' ::ₘ L₀) R₀ →
      RJTransProves (iplSatCtx x (iplBotComma Γ Γ') ::ₘ L₀) R₀
  /-- Inverse comma-left rule. -/
  | commaLInv (x : V) (Γ Γ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJTransProves (iplSatCtx x (iplBotComma Γ Γ') ::ₘ L₀) R₀ →
      RJTransProves (iplSatCtx x Γ ::ₘ iplSatCtx x Γ' ::ₘ L₀) R₀
  /-- Semicolon-right rule. -/
  | semiR (x : V) (Δ Δ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJTransProves L₀ (iplSatCtx x Δ ::ₘ iplSatCtx x Δ' ::ₘ R₀) →
      RJTransProves L₀ (iplSatCtx x (iplBotSemi Δ Δ') ::ₘ R₀)
  /-- Inverse semicolon-right rule. -/
  | semiRInv (x : V) (Δ Δ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJTransProves L₀ (iplSatCtx x (iplBotSemi Δ Δ') ::ₘ R₀) →
      RJTransProves L₀ (iplSatCtx x Δ ::ₘ iplSatCtx x Δ' ::ₘ R₀)

/-- Every `RJProves` derivation embeds directly into `RJTransProves`. -/
theorem RJProves.to_rjTransProves {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)}
    (h : RJProves L₀ R₀) : RJTransProves L₀ R₀ := by
  induction h with
  | cont _ ih => exact .cont ih
  | taut Φ L R => exact .taut Φ L R
  | bot L R => exact .bot L R
  | ref x L R => exact .ref x L R
  | andL x φ ψ _ ih => exact .andL x φ ψ ih
  | andR x φ ψ _ _ ih₁ ih₂ => exact .andR x φ ψ ih₁ ih₂
  | orL x φ ψ _ _ ih₁ ih₂ => exact .orL x φ ψ ih₁ ih₂
  | orR x φ ψ _ ih => exact .orR x φ ψ ih
  | impL x y φ ψ _ _ _ ih₁ ih₂ ih₃ => exact .impL x y φ ψ ih₁ ih₂ ih₃
  | impR x y φ ψ hy _ ih => exact .impR x y φ ψ hy ih
  | pers x y Γ _ ih => exact .pers x y Γ ih
  | botL x _ ih => exact .botL x ih
  | botR x _ ih => exact .botR x ih
  | commaL x Γ Γ' _ ih => exact .commaL x Γ Γ' ih
  | commaLInv x Γ Γ' _ ih => exact .commaLInv x Γ Γ' ih
  | semiR x Δ Δ' _ ih => exact .semiR x Δ Δ' ih
  | semiRInv x Δ Δ' _ ih => exact .semiRInv x Δ Δ' ih

private theorem realize_iplTransAx {M : Type*} [(iplFusionLang A).Structure M] (v : V → M)
    (h : (iplTransAx A V).Realize v Fin.elim0) (a b c : M) :
    Structure.RelMap (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc) ![a, b] →
    Structure.RelMap (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc) ![b, c] →
    Structure.RelMap (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc) ![a, c] := by
  simp only [iplTransAx, BoundedMetaFormula.realize_all, BoundedMetaFormula.realize_imp,
    BoundedMetaFormula.realize_and, BoundedMetaFormula.realize_atom] at h
  have h1 := h a b c
  have eq2 {f g : Fin 2 → M} (he : ∀ i, f i = g i) :
      Structure.RelMap (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc) f ↔
        Structure.RelMap (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc) g :=
    iff_of_eq (congrArg _ (funext he))
  intro hab hbc
  exact (eq2 fun i ↦ by fin_cases i <;> rfl).mp
    (h1 ⟨(eq2 fun i ↦ by fin_cases i <;> rfl).mpr hab,
      (eq2 fun i ↦ by fin_cases i <;> rfl).mpr hbc⟩)

private theorem rjTransProves_sound_structure {M : Type*} [(iplFusionLang A).Structure M]
    {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)} (h : RJTransProves L₀ R₀)
    (v₀ : V → M) (hΩ₀ : ∀ φ ∈ iplKripkeTheory A V, φ.Realize v₀ Fin.elim0)
    (hL₀ : ∀ χ ∈ L₀, χ.Realize v₀ Fin.elim0) : ∃ ψ ∈ R₀, ψ.Realize v₀ Fin.elim0 := by
  have hΩ_all : ∀ v' : V → M, ∀ φ ∈ iplKripkeTheory A V, φ.Realize v' Fin.elim0 := fun v' φ hφ ↦ by
    have hs : φ.freeVars = ∅ := by
      rcases Multiset.mem_cons.mp hφ with rfl | hm
      · exact iplTransAx_isSentence
      · exact iplTheory_sentences φ hm
    exact (BoundedMetaFormula.realize_congr_freeVars φ
      (fun z hz ↦ False.elim (by rw [hs] at hz; exact hz)) Fin.elim0).mpr (hΩ₀ φ hφ)
  have hΩ_ipl : ∀ v' : V → M, ∀ φ ∈ iplTheory A V, φ.Realize v' Fin.elim0 :=
    fun v' φ hφ ↦ hΩ_all v' φ (Multiset.mem_cons_of_mem hφ)
  have hmain : ∀ {L R : Multiset (MetaFormula (iplFusionLang A) V)}, RJTransProves L R →
      ∀ v' : V → M, (∀ χ ∈ L, χ.Realize v' Fin.elim0) → ∃ ψ ∈ R, ψ.Realize v' Fin.elim0 := by
    intro L R hd; induction hd with
    | cont _ ih =>
        exact fun v' hv' ↦ ih v' fun χ hχ ↦ hv' χ
          ((Multiset.mem_cons.mp hχ).elim (· ▸ Multiset.mem_cons_self _ _) id)
    | taut Φ _ _ =>
        exact fun v' hv' ↦ ⟨Φ, Multiset.mem_cons_self _ _, hv' Φ (Multiset.mem_cons_self _ _)⟩
    | bot _ _ =>
        exact fun v' hv' ↦ False.elim (hv' .bot (Multiset.mem_cons_self _ _))
    | ref x _ _ =>
        exact fun v' _ ↦ ⟨iplAccAtom x x, Multiset.mem_cons_self _ _,
          (realize_iplAccAtom v' x x).mpr ((iplTheory_clauses_realize v' (hΩ_ipl v')).1 (v' x))⟩
    | trans x y z _ ih =>
        intro v' hv'
        have hxy := (realize_iplAccAtom v' x y).mp (hv' _ (Multiset.mem_cons_self _ _))
        have hyz := (realize_iplAccAtom v' y z).mp
          (hv' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
        have hxz := realize_iplTransAx v' (hΩ_all v' _ (Multiset.mem_cons_self _ _))
          (v' x) (v' y) (v' z) hxy hyz
        refine ih v' fun χ hχ ↦ ?_
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact hv' _ (Multiset.mem_cons_self _ _)
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact hv' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          · rcases Multiset.mem_cons.mp hχ with rfl | hχ
            · exact (realize_iplAccAtom v' x z).mpr hxz
            · exact hv' χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ))
    | andL x φ ψ _ ih =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_ipl v')).2.2.1 (v' x) φ ψ
        have hs := hc.mp ((realize_iplSatForm v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ ?_
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact (realize_iplSatForm v' x φ).mpr hs.1
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact (realize_iplSatForm v' x ψ).mpr hs.2
          · exact hv' χ (Multiset.mem_cons_of_mem hχ)
    | andR x φ ψ _ _ ih₁ ih₂ =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_ipl v')).2.2.1 (v' x) φ ψ
        rcases ih₁ v' hv' with ⟨χ₁, hχ₁, hs₁⟩
        rcases Multiset.mem_cons.mp hχ₁ with rfl | hχ₁
        · rcases ih₂ v' hv' with ⟨χ₂, hχ₂, hs₂⟩
          rcases Multiset.mem_cons.mp hχ₂ with rfl | hχ₂
          · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
              (hc.mpr ⟨(realize_iplSatForm v' x φ).mp hs₁, (realize_iplSatForm v' x ψ).mp hs₂⟩)⟩
          · exact ⟨χ₂, Multiset.mem_cons_of_mem hχ₂, hs₂⟩
        · exact ⟨χ₁, Multiset.mem_cons_of_mem hχ₁, hs₁⟩
    | orL x φ ψ _ _ ih₁ ih₂ =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_ipl v')).2.2.2.1 (v' x) φ ψ
        exact (hc.mp ((realize_iplSatForm v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))).elim
          (fun h1 ↦ ih₁ v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (· ▸ (realize_iplSatForm v' x φ).mpr h1) (fun h ↦ hv' χ (Multiset.mem_cons_of_mem h)))
          (fun h2 ↦ ih₂ v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (· ▸ (realize_iplSatForm v' x ψ).mpr h2) (fun h ↦ hv' χ (Multiset.mem_cons_of_mem h)))
    | orR x φ ψ _ ih =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_ipl v')).2.2.2.1 (v' x) φ ψ
        rcases ih v' hv' with ⟨χ, hχ, hs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
            (hc.mpr (Or.inl ((realize_iplSatForm v' x φ).mp hs)))⟩
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
              (hc.mpr (Or.inr ((realize_iplSatForm v' x ψ).mp hs)))⟩
          · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hs⟩
    | @impL x y φ ψ L' R' _ _ _ ih₁ ih₂ ih₃ =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_ipl v')).2.2.2.2.2.1 (v' x) φ ψ
        have himp := hc.mp ((realize_iplSatForm v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        have hv_tail : ∀ χ ∈ L', χ.Realize v' Fin.elim0 :=
          fun χ hχ ↦ hv' χ (Multiset.mem_cons_of_mem hχ)
        rcases ih₁ v' hv_tail with ⟨χ, hχ, hs₁⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · rcases ih₂ v' hv_tail with ⟨η, hη, hs₂⟩
          rcases Multiset.mem_cons.mp hη with rfl | hη
          · have hψ := himp (v' y) ((realize_iplAccAtom v' x y).mp hs₁)
              ((realize_iplSatForm v' y φ).mp hs₂)
            exact ih₃ v' fun ξ hξ ↦ (Multiset.mem_cons.mp hξ).elim
              (· ▸ (realize_iplSatForm v' y ψ).mpr hψ) (hv_tail ξ)
          · exact ⟨η, hη, hs₂⟩
        · exact ⟨χ, hχ, hs₁⟩
    | @impR x y φ ψ L' R' hy _ ih =>
        intro v' hv'; classical
        by_cases hR : ∃ ξ ∈ R', ξ.Realize v' Fin.elim0
        · rcases hR with ⟨ξ, hξ, hs⟩; exact ⟨ξ, Multiset.mem_cons_of_mem hξ, hs⟩
        · push Not at hR
          have hc := (iplTheory_clauses_realize v' (hΩ_ipl v')).2.2.2.2.2.1 (v' x) φ ψ
          refine ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
            (hc.mpr fun u hwu hφu ↦ ?_)⟩
          have hxy : x ≠ y := fun heq ↦ by
            subst heq; refine hy (mem_sequentFreeVars_iff.mpr (Or.inr
              ⟨iplSatForm x (iplBotImp φ ψ), Multiset.mem_cons_self _ _, by simp⟩))
          have hupd : ∀ χ : MetaFormula (iplFusionLang A) V, y ∉ χ.freeVars →
              (χ.Realize (Function.update v' y u) Fin.elim0 ↔ χ.Realize v' Fin.elim0) :=
            fun χ hχ ↦ BoundedMetaFormula.realize_congr_freeVars χ
              (fun z hz ↦ Function.update_of_ne (fun (e : z = y) ↦ hχ (e ▸ hz)) u v') Fin.elim0
          have hv_upd : ∀ χ ∈ iplAccAtom x y ::ₘ iplSatForm y φ ::ₘ L',
              χ.Realize (Function.update v' y u) Fin.elim0 := fun χ hχ ↦ by
            rcases Multiset.mem_cons.mp hχ with rfl | hχ
            · rwa [realize_iplAccAtom, Function.update_of_ne hxy, Function.update_self]
            · rcases Multiset.mem_cons.mp hχ with rfl | hχ
              · rw [realize_iplSatForm, Function.update_self,
                  iplFusion_closedExpr_realize_congr _ v' φ]; exact hφu
              · exact (hupd χ fun hz ↦ hy (mem_sequentFreeVars_iff.mpr
                  (Or.inl ⟨χ, hχ, hz⟩))).mpr (hv' χ hχ)
          rcases ih (Function.update v' y u) hv_upd with ⟨ξ, hξ, hs⟩
          rcases Multiset.mem_cons.mp hξ with rfl | hξ
          · rw [realize_iplSatForm, Function.update_self,
              iplFusion_closedExpr_realize_congr _ v' ψ] at hs; exact hs
          · exact False.elim (hR ξ hξ ((hupd ξ fun hz ↦ hy (mem_sequentFreeVars_iff.mpr
              (Or.inr ⟨ξ, Multiset.mem_cons_of_mem hξ, hz⟩))).mp hs))
    | pers x y Γ _ ih =>
        intro v' hv'; have hp := (iplTheory_clauses_realize v' (hΩ_ipl v')).2.1 (v' x) (v' y) Γ
        have hacc := (realize_iplAccAtom v' x y).mp (hv' _ (Multiset.mem_cons_self _ _))
        have hx := (realize_iplSatCtx v' x Γ).mp
          (hv' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ ?_
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact hv' _ (Multiset.mem_cons_self _ _)
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact hv' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          · rcases Multiset.mem_cons.mp hχ with rfl | hχ
            · exact (realize_iplSatCtx v' y Γ).mpr (hp hacc hx)
            · exact hv' χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ))
    | botL x _ _ =>
        intro v' hv'; exact False.elim ((iplTheory_clauses_realize v' (hΩ_ipl v')).2.2.2.2.1 (v' x)
          ((realize_iplSatForm v' x iplBot).mp (hv' _ (Multiset.mem_cons_self _ _))))
    | botR x _ ih =>
        intro v' hv'; rcases ih v' hv' with ⟨χ, hχ, hs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact False.elim hs
        · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hs⟩
    | commaL x Γ₁ Γ₂ _ ih =>
        intro v' hv'
        have hc := (iplTheory_clauses_realize v' (hΩ_ipl v')).2.2.2.2.2.2.1 (v' x) Γ₁ Γ₂
        have hs := hc.mp ((realize_iplSatCtx v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ ?_
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact (realize_iplSatCtx v' x Γ₁).mpr hs.1
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact (realize_iplSatCtx v' x Γ₂).mpr hs.2
          · exact hv' χ (Multiset.mem_cons_of_mem hχ)
    | commaLInv x Γ₁ Γ₂ _ ih =>
        intro v' hv'
        have hc := (iplTheory_clauses_realize v' (hΩ_ipl v')).2.2.2.2.2.2.1 (v' x) Γ₁ Γ₂
        have h1 := (realize_iplSatCtx v' x Γ₁).mp (hv' _ (Multiset.mem_cons_self _ _))
        have h2 := (realize_iplSatCtx v' x Γ₂).mp
          (hv' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
          (· ▸ (realize_iplSatCtx v' x _).mpr (hc.mpr ⟨h1, h2⟩))
          (fun h ↦ hv' χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
    | semiR x Δ₁ Δ₂ _ ih =>
        intro v' hv'
        have hc := (iplTheory_clauses_realize v' (hΩ_ipl v')).2.2.2.2.2.2.2 (v' x) Δ₁ Δ₂
        rcases ih v' hv' with ⟨χ, hχ, hs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatCtx v' x _).mpr
            (hc.mpr (Or.inl ((realize_iplSatCtx v' x Δ₁).mp hs)))⟩
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatCtx v' x _).mpr
              (hc.mpr (Or.inr ((realize_iplSatCtx v' x Δ₂).mp hs)))⟩
          · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hs⟩
    | semiRInv x Δ₁ Δ₂ _ ih =>
        intro v' hv'
        have hc := (iplTheory_clauses_realize v' (hΩ_ipl v')).2.2.2.2.2.2.2 (v' x) Δ₁ Δ₂
        rcases ih v' hv' with ⟨χ, hχ, hs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact (hc.mp ((realize_iplSatCtx v' x _).mp hs)).elim
            (fun h1 ↦ ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatCtx v' x Δ₁).mpr h1⟩)
            (fun h2 ↦ ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
              (realize_iplSatCtx v' x Δ₂).mpr h2⟩)
        · exact ⟨χ, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ), hs⟩
  exact hmain h v₀ hL₀

/-- Soundness of `RJTransProves` with respect to classical meta-consequence modulo
`iplKripkeTheory A V`. -/
theorem RJTransProves.sound_meta {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)}
    (h : RJTransProves L₀ R₀) : MetaConsequence (iplKripkeTheory A V + L₀) R₀ := by
  rw [metaConsequence_def]; intro M _ _ v₀ hv₀
  exact rjTransProves_sound_structure h v₀
    (fun φ hφ ↦ hv₀ φ (Multiset.mem_add.mpr (Or.inl hφ)))
    (fun χ hχ ↦ hv₀ χ (Multiset.mem_add.mpr (Or.inr hχ)))

private inductive KripkeCarrier (M' : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (_w₀ : M'.frame.World) : Type (max u u')
  | world (u : M'.frame.World)
  | expr (φ : PropExpr (iplBotAlphabet A))

private def KripkeCarrier.toWorld {M' : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    {w₀ : M'.frame.World} : KripkeCarrier M' w₀ → M'.frame.World
  | .world u => u
  | .expr _ => w₀

private def KripkeCarrier.toExpr {M' : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    {w₀ : M'.frame.World} : KripkeCarrier M' w₀ → PropExpr (iplBotAlphabet A)
  | .world _ => iplBot
  | .expr φ => φ

private instance instKripkeCarrierStructure (M' : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (w₀ : M'.frame.World) : (iplFusionLang A).Structure (KripkeCarrier M' w₀) where
  funMap {_} f ts := match f with
    | FusionFunc.frameFunc e => Empty.elim e
    | FusionFunc.atom p => .expr (.atom p)
    | FusionFunc.op IPLBotOp.and =>
        .expr (iplBotAnd (ts ⟨0, Nat.zero_lt_two⟩).toExpr (ts ⟨1, Nat.one_lt_two⟩).toExpr)
    | FusionFunc.op IPLBotOp.or =>
        .expr (iplBotOr (ts ⟨0, Nat.zero_lt_two⟩).toExpr (ts ⟨1, Nat.one_lt_two⟩).toExpr)
    | FusionFunc.op IPLBotOp.imp =>
        .expr (iplBotImp (ts ⟨0, Nat.zero_lt_two⟩).toExpr (ts ⟨1, Nat.one_lt_two⟩).toExpr)
    | FusionFunc.op IPLBotOp.bot => .expr iplBot
    | FusionFunc.ctor IPLBotCtor.comma =>
        .expr (iplBotAnd (ts ⟨0, Nat.zero_lt_two⟩).toExpr (ts ⟨1, Nat.one_lt_two⟩).toExpr)
    | FusionFunc.ctor IPLBotCtor.semi =>
        .expr (iplBotOr (ts ⟨0, Nat.zero_lt_two⟩).toExpr (ts ⟨1, Nat.one_lt_two⟩).toExpr)
  RelMap {_} R ts := match R with
    | FusionRel.frameRel .acc =>
        modalAcc M' (ts ⟨0, Nat.zero_lt_two⟩).toWorld (ts ⟨1, Nat.one_lt_two⟩).toWorld
    | FusionRel.sat =>
        iplExprSat M' (ts ⟨0, Nat.zero_lt_two⟩).toWorld (ts ⟨1, Nat.one_lt_two⟩).toExpr

private theorem kripkeCarrier_realize_expr (M' : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (w₀ : M'.frame.World) (v : V → KripkeCarrier M' w₀)
    (φ : PropExpr (iplBotAlphabet A)) :
    (φ.toFusionTerm (F := modalFrameLang)).realize v = .expr φ := by
  induction φ with
  | atom p => rfl
  | op o args ih =>
      rw [PropExpr.toFusionTerm_op]
      cases o
      · change KripkeCarrier.expr (iplBotAnd _ _) = .expr _
        simp only [ih, KripkeCarrier.toExpr, KripkeCarrier.expr.injEq]
        refine (congrArg (PropExpr.op (P := iplBotAlphabet A) .and) ?_).symm
        exact funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · change KripkeCarrier.expr (iplBotOr _ _) = .expr _
        simp only [ih, KripkeCarrier.toExpr, KripkeCarrier.expr.injEq]
        refine (congrArg (PropExpr.op (P := iplBotAlphabet A) .or) ?_).symm
        exact funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · change KripkeCarrier.expr (iplBotImp _ _) = .expr _
        simp only [ih, KripkeCarrier.toExpr, KripkeCarrier.expr.injEq]
        refine (congrArg (PropExpr.op (P := iplBotAlphabet A) .imp) ?_).symm
        exact funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · change KripkeCarrier.expr iplBot = .expr _
        simp only [KripkeCarrier.expr.injEq]
        refine (congrArg (PropExpr.op (P := iplBotAlphabet A) .bot) ?_).symm
        exact funext fun i ↦ Fin.elim0 i

private theorem kripkeCarrier_sat_ctx_iff (M' : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (w₀ w : M'.frame.World) (v : V → KripkeCarrier M' w₀)
    (Γ : PropContext (iplBotAlphabet A)) :
    iplExprSat M' w ((Γ.toFusionTerm (F := modalFrameLang)).realize v).toExpr ↔
      iplContextSat M' w Γ := by
  induction Γ with
  | form φ =>
      rw [PropContext.toFusionTerm_form, kripkeCarrier_realize_expr M' w₀ v φ]
      exact Iff.rfl
  | ctor c args ih =>
      rw [PropContext.toFusionTerm_ctor]
      cases c
      · exact and_congr (ih ⟨0, Nat.zero_lt_two⟩) (ih ⟨1, Nat.one_lt_two⟩)
      · exact or_congr (ih ⟨0, Nat.zero_lt_two⟩) (ih ⟨1, Nat.one_lt_two⟩)

private theorem kripkeCarrier_realizes_theory {M' : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    (hK : IsKripkeIntuitionisticModel M') (w₀ : M'.frame.World)
    (v : V → KripkeCarrier M' w₀) :
    ∀ φ ∈ iplKripkeTheory A V, φ.Realize v Fin.elim0 := by
  have hM' := hK.to_isIntuitionisticModel
  have rSat : ∀ {k} {t₁ t₂ : (iplFusionLang A).Term (V ⊕ Fin k)}
      {xs : Fin k → KripkeCarrier M' w₀},
      (iplSatB t₁ t₂).Realize v xs ↔
        iplExprSat M' (t₁.realize (Sum.elim v xs)).toWorld
          (t₂.realize (Sum.elim v xs)).toExpr := by
    intro k t₁ t₂ xs; simp only [BoundedMetaFormula.realize_atom]; rfl
  have rAcc : ∀ {k} {t₁ t₂ : (iplFusionLang A).Term (V ⊕ Fin k)}
      {xs : Fin k → KripkeCarrier M' w₀},
      (iplAccB t₁ t₂).Realize v xs ↔
        modalAcc M' (t₁.realize (Sum.elim v xs)).toWorld
          (t₂.realize (Sum.elim v xs)).toWorld := by
    intro k t₁ t₂ xs; simp only [BoundedMetaFormula.realize_atom]; rfl
  intro φ hφ
  rcases Multiset.mem_cons.mp hφ with rfl | hmem
  · simp only [iplTransAx, BoundedMetaFormula.realize_all, BoundedMetaFormula.realize_imp,
      BoundedMetaFormula.realize_and, rAcc, Term.realize_var, Sum.elim_inr]
    intro a b c ⟨hab, hbc⟩
    exact hK.2.1 _ _ _ hab hbc
  · rw [mem_iplTheory_iff] at hmem
    rcases hmem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro a b c h; exact rSat.mp h
    · intro a b c h; exact rSat.mpr h
    · intro a b c h; exact rSat.mp h
    · intro a b c h; exact rSat.mpr h
    · intro a h; exact rSat.mp h
    · intro _ h; exact False.elim h
    · intro a b c h d ⟨had, hdb⟩; exact (rSat.mp h) _ had hdb
    · intro a b c h; exact rSat.mpr fun u hau hub ↦ h (.world u) ⟨hau, hub⟩
    · intro a b c h; exact rSat.mp h
    · intro a b c h; exact rSat.mpr h
    · intro a b c h; exact rSat.mp h
    · intro a b c h; exact rSat.mpr h
    · intro a; exact hM'.refl _
    · intro a b hab c hac; exact hM'.pers hab hac

/-- Soundness of `RJTransProves` on `kripkeIPLFrameSemantics` across any world universe `u'`. -/
theorem RJTransProves.sound_kripke (w : V) {Γ Δ : PropContext (iplBotAlphabet A)}
    (h : RJTransProves {iplSatCtx w Γ} {iplSatCtx w Δ}) :
    (kripkeIPLFrameSemantics.{u, u'} A).Valid Γ Δ := by
  intro M' hK w₀ hsatΓ
  let v : V → KripkeCarrier M' w₀ := fun _ ↦ .world w₀
  have hL : ∀ χ ∈ ({iplSatCtx w Γ} : Multiset _), χ.Realize v Fin.elim0 := by
    intro χ hχ; rw [Multiset.mem_singleton.mp hχ, realize_iplSatCtx]
    exact (kripkeCarrier_sat_ctx_iff M' w₀ w₀ v Γ).mpr hsatΓ
  rcases rjTransProves_sound_structure h v (kripkeCarrier_realizes_theory hK w₀ v) hL with
    ⟨ψ, hψ, hs⟩
  rw [Multiset.mem_singleton.mp hψ, realize_iplSatCtx] at hs
  exact (kripkeCarrier_sat_ctx_iff M' w₀ w₀ v Δ).mp hs

/-- Conservativity of the transitivity rule over `RJ⁺`: `RJTransProves` and `RJPlusProves` prove
identical world-labelled comma/semicolon context sequents. -/
theorem rjTransProves_iff_rjPlusProves [Infinite V] (w : V) {Γ Δ : PropContext (iplBotAlphabet A)}
    (hΓ : IsBotCommaContext Γ) (hΔ : IsBotSemiContext Δ) :
    RJTransProves {iplSatCtx w Γ} {iplSatCtx w Δ} ↔
      RJPlusProves {iplSatCtx w Γ} {iplSatCtx w Δ} := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.to_rjProves.to_rjTransProves⟩
  have hkval : (kripkeIPLFrameSemantics.{u, 0} A).Valid Γ Δ := h.sound_kripke w
  have hval := (iplFrameSemantics_valid_iff_kripkeValid.{u, 0} hΓ hΔ).mpr hkval
  exact (iplFrameSemantics_valid_iff_rjPlusProves.{u, w, 0} w hΓ hΔ).mp hval

/-- Conservativity of the transitivity rule over `RJ`: `RJTransProves` and `RJProves` prove
identical world-labelled comma/semicolon context sequents. -/
theorem rjTransProves_iff_rjProves [Infinite V] (w : V) {Γ Δ : PropContext (iplBotAlphabet A)}
    (hΓ : IsBotCommaContext Γ) (hΔ : IsBotSemiContext Δ) :
    RJTransProves {iplSatCtx w Γ} {iplSatCtx w Δ} ↔ RJProves {iplSatCtx w Γ} {iplSatCtx w Δ} :=
  (rjTransProves_iff_rjPlusProves w hΓ hΔ).trans (rjProves_iff_rjPlusProves w hΓ hΔ).symm

end KripkeTransitivityConservativity

end Papers.arxiv_2301_02125
