module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eben Blaisdell, Max I. Kanovich, Stepan L.
   Kuznetsov, Elaine Pimentel, Andre Scedrov, "Explorations in Subexponential non-associative
   non-commutative Linear Logic (extended version)", arXiv:2307.03059 (v1),
   https://arxiv.org/abs/2307.03059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03059.Designator

/-!
# Structured Sequent System $\mathsf{CacLL}_\Sigma$

Structured sequent calculus for classical non-associative non-commutative subexponential linear
logic ($\mathsf{CacLL}_\Sigma$), both cut-free (`CacLLCutFree`) and with cut (`CacLL`), together
with structural-equivalence invariance, non-structural proof depth (`CacLLRule`, `CacLLDepth`),
upset-weakening admissibility, identity expansion from atomic `init`, the promotion obstruction
when weakening is unlicensed, and Boolean truth-value soundness and consistency, from Section 2
(Figures 1 and 2) of Eben Blaisdell, Max I. Kanovich, Stepan L. Kuznetsov, Elaine Pimentel, and
Andre Scedrov, *"Explorations in Subexponential non-associative non-commutative Linear Logic
(extended version)"* (`arXiv:2307.03059v1`). Proven under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03059.CacLLCutFree`: cut-free structured sequent calculus
  $\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$.
- `Papers.arxiv_2307_03059.CacLL`: full structured sequent calculus $\mathsf{CacLL}_\Sigma$
  including `cut`.
- `Papers.arxiv_2307_03059.CacLLRule`, `Papers.arxiv_2307_03059.CacLLDepth`,
  `Papers.arxiv_2307_03059.cacllCutFree_iff_exists_depth`: non-structural rule step and depth
  characterization modulo top-level structural equivalence `StructEquiv`.
- `Papers.arxiv_2307_03059.CacLLCutFree.weaken_of_upsetClassical`,
  `Papers.arxiv_2307_03059.CacLLCutFree.weaken_of_upsetClassicalStruct`: admissibility of
  weakening from $\Gamma^{\uparrow i}$ back to $\Gamma$ via `(?W)`.
- `Papers.arxiv_2307_03059.CacLLAtomicInit`,
  `Papers.arxiv_2307_03059.cacllCutFree_iff_atomicInit`: equivalence of general `init` and atomic
  `init`.
- `Papers.arxiv_2307_03059.ClassForm.evalBool`, `Papers.arxiv_2307_03059.CacLL.evalBool_sound`,
  `Papers.arxiv_2307_03059.not_cacll_bot`, `Papers.arxiv_2307_03059.not_cacll_zero`: Boolean
  truth-value soundness and syntactic consistency of $\mathsf{CacLL}_\Sigma$.

## Source correspondence

- Section 2 (`fig:FNL`, `fig:CacLL`): `CacLLCutFree`, `CacLL`.
- Section 2 (`ex:preceq` promotion obstruction): `example_not_prom_without_W`.
- Section 2.1 (`sect:equivalence`, derivations modulo designator): `CacLLCutFree.of_structEquiv`,
  `CacLL.of_structEquiv`, `CacLLRule`, `CacLLDepth`, `cacllCutFree_iff_exists_depth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03059

/-! ### Cut-Free and Full $\mathsf{CacLL}_\Sigma$ Sequent Systems -/

/-- Cut-free structured sequent calculus $\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$ over
an `SDML` signature `sig : SDML I`. Sequents are non-empty structures `BinTree (ClassForm I At)`.
Empty substructures $\varnothing$ in `(⊗)` and `(prom)` are represented via `Struct` (`Option`) and
`Struct.merge` / `Struct.mergeRight`. -/
inductive CacLLCutFree {I At : Type*} [Preorder I] (sig : SDML I) :
    BinTree (ClassForm I At) → Prop
  | init (A : ClassForm I At) :
      CacLLCutFree sig (.node (.leaf A) (.leaf A.neg))
  | one :
      CacLLCutFree sig (.leaf .one)
  | top (Θ : Ctx (ClassForm I At)) :
      CacLLCutFree sig (Θ.fill (.leaf .top))
  | bot {Θ : Ctx (ClassForm I At)} {Γ' : BinTree (ClassForm I At)} :
      Θ.fillStruct none = some Γ' →
      CacLLCutFree sig Γ' →
      CacLLCutFree sig (Θ.fill (.leaf .bot))
  | parr (Θ : Ctx (ClassForm I At)) (F G : ClassForm I At) :
      CacLLCutFree sig (Θ.fill (.node (.leaf F) (.leaf G))) →
      CacLLCutFree sig (Θ.fill (.leaf (.parr F G)))
  | tensor (Γ Δ : Struct (ClassForm I At)) (F G : ClassForm I At) :
      CacLLCutFree sig (Struct.mergeRight Γ (.leaf G)) →
      CacLLCutFree sig (Struct.mergeRight Δ (.leaf F)) →
      CacLLCutFree sig (Struct.mergeRight (Struct.merge Γ Δ) (.leaf (.tensor F G)))
  | oplus1 (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CacLLCutFree sig (Θ.fill (.leaf F₁)) →
      CacLLCutFree sig (Θ.fill (.leaf (.oplus F₁ F₂)))
  | oplus2 (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CacLLCutFree sig (Θ.fill (.leaf F₂)) →
      CacLLCutFree sig (Θ.fill (.leaf (.oplus F₁ F₂)))
  | amp (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CacLLCutFree sig (Θ.fill (.leaf F₁)) →
      CacLLCutFree sig (Θ.fill (.leaf F₂)) →
      CacLLCutFree sig (Θ.fill (.leaf (.amp F₁ F₂)))
  | exch {Γ Δ : BinTree (ClassForm I At)} :
      CacLLCutFree sig (.node Δ Γ) →
      CacLLCutFree sig (.node Γ Δ)
  | assoc1 {Γ Δ Ψ : BinTree (ClassForm I At)} :
      CacLLCutFree sig (.node Γ (.node Δ Ψ)) →
      CacLLCutFree sig (.node (.node Γ Δ) Ψ)
  | assoc2 {Γ Δ Ψ : BinTree (ClassForm I At)} :
      CacLLCutFree sig (.node (.node Γ Δ) Ψ) →
      CacLLCutFree sig (.node Γ (.node Δ Ψ))
  | prom {Γ Γ' : Struct (ClassForm I At)} {i : I} {F : ClassForm I At} :
      upsetClassicalStruct sig i Γ = some Γ' →
      CacLLCutFree sig (Struct.mergeRight Γ' (.leaf F)) →
      CacLLCutFree sig (Struct.mergeRight Γ (.leaf (.bang i F)))
  | der (Θ : Ctx (ClassForm I At)) (i : I) (F : ClassForm I At) :
      CacLLCutFree sig (Θ.fill (.leaf F)) →
      CacLLCutFree sig (Θ.fill (.leaf (.quest i F)))
  | questA1 {Δ₁ Δ₂ Δ₃ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .A1 Γ →
      CacLLCutFree sig (.node (.node (.node Δ₁ Δ₂) Δ₃) Γ) →
      CacLLCutFree sig (.node (.node Δ₁ (.node Δ₂ Δ₃)) Γ)
  | questA2 {Δ₁ Δ₂ Δ₃ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .A2 Γ →
      CacLLCutFree sig (.node (.node Δ₁ (.node Δ₂ Δ₃)) Γ) →
      CacLLCutFree sig (.node (.node (.node Δ₁ Δ₂) Δ₃) Γ)
  | questE {Δ₁ Δ₂ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .E Γ →
      CacLLCutFree sig (.node (.node Δ₂ Δ₁) Γ) →
      CacLLCutFree sig (.node (.node Δ₁ Δ₂) Γ)
  | questW {Θ : Ctx (ClassForm I At)} {Δ Γ' : BinTree (ClassForm I At)} :
      AllQuestAx sig .W Δ →
      Θ.fillStruct none = some Γ' →
      CacLLCutFree sig Γ' →
      CacLLCutFree sig (Θ.fill Δ)
  | questC {K : ContractCtx (ClassForm I At)} {Δ Γ' : BinTree (ClassForm I At)} :
      K.hasKeep = true →
      AllQuestAx sig .C Δ →
      K.plugKeep Δ = some Γ' →
      CacLLCutFree sig (K.plugBothTree Δ) →
      CacLLCutFree sig Γ'

/-- Full structured sequent calculus $\mathsf{CacLL}_\Sigma$ including the `cut` rule. -/
inductive CacLL {I At : Type*} [Preorder I] (sig : SDML I) :
    BinTree (ClassForm I At) → Prop
  | init (A : ClassForm I At) :
      CacLL sig (.node (.leaf A) (.leaf A.neg))
  | one :
      CacLL sig (.leaf .one)
  | top (Θ : Ctx (ClassForm I At)) :
      CacLL sig (Θ.fill (.leaf .top))
  | bot {Θ : Ctx (ClassForm I At)} {Γ' : BinTree (ClassForm I At)} :
      Θ.fillStruct none = some Γ' →
      CacLL sig Γ' →
      CacLL sig (Θ.fill (.leaf .bot))
  | parr (Θ : Ctx (ClassForm I At)) (F G : ClassForm I At) :
      CacLL sig (Θ.fill (.node (.leaf F) (.leaf G))) →
      CacLL sig (Θ.fill (.leaf (.parr F G)))
  | tensor (Γ Δ : Struct (ClassForm I At)) (F G : ClassForm I At) :
      CacLL sig (Struct.mergeRight Γ (.leaf G)) →
      CacLL sig (Struct.mergeRight Δ (.leaf F)) →
      CacLL sig (Struct.mergeRight (Struct.merge Γ Δ) (.leaf (.tensor F G)))
  | oplus1 (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CacLL sig (Θ.fill (.leaf F₁)) →
      CacLL sig (Θ.fill (.leaf (.oplus F₁ F₂)))
  | oplus2 (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CacLL sig (Θ.fill (.leaf F₂)) →
      CacLL sig (Θ.fill (.leaf (.oplus F₁ F₂)))
  | amp (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CacLL sig (Θ.fill (.leaf F₁)) →
      CacLL sig (Θ.fill (.leaf F₂)) →
      CacLL sig (Θ.fill (.leaf (.amp F₁ F₂)))
  | exch {Γ Δ : BinTree (ClassForm I At)} :
      CacLL sig (.node Δ Γ) →
      CacLL sig (.node Γ Δ)
  | assoc1 {Γ Δ Ψ : BinTree (ClassForm I At)} :
      CacLL sig (.node Γ (.node Δ Ψ)) →
      CacLL sig (.node (.node Γ Δ) Ψ)
  | assoc2 {Γ Δ Ψ : BinTree (ClassForm I At)} :
      CacLL sig (.node (.node Γ Δ) Ψ) →
      CacLL sig (.node Γ (.node Δ Ψ))
  | cut {Γ Δ : Struct (ClassForm I At)} {Ξ : BinTree (ClassForm I At)} {A : ClassForm I At} :
      Struct.merge Γ Δ = some Ξ →
      CacLL sig (Struct.mergeRight Γ (.leaf A)) →
      CacLL sig (Struct.mergeLeft (.leaf A.neg) Δ) →
      CacLL sig Ξ
  | prom {Γ Γ' : Struct (ClassForm I At)} {i : I} {F : ClassForm I At} :
      upsetClassicalStruct sig i Γ = some Γ' →
      CacLL sig (Struct.mergeRight Γ' (.leaf F)) →
      CacLL sig (Struct.mergeRight Γ (.leaf (.bang i F)))
  | der (Θ : Ctx (ClassForm I At)) (i : I) (F : ClassForm I At) :
      CacLL sig (Θ.fill (.leaf F)) →
      CacLL sig (Θ.fill (.leaf (.quest i F)))
  | questA1 {Δ₁ Δ₂ Δ₃ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .A1 Γ →
      CacLL sig (.node (.node (.node Δ₁ Δ₂) Δ₃) Γ) →
      CacLL sig (.node (.node Δ₁ (.node Δ₂ Δ₃)) Γ)
  | questA2 {Δ₁ Δ₂ Δ₃ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .A2 Γ →
      CacLL sig (.node (.node Δ₁ (.node Δ₂ Δ₃)) Γ) →
      CacLL sig (.node (.node (.node Δ₁ Δ₂) Δ₃) Γ)
  | questE {Δ₁ Δ₂ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .E Γ →
      CacLL sig (.node (.node Δ₂ Δ₁) Γ) →
      CacLL sig (.node (.node Δ₁ Δ₂) Γ)
  | questW {Θ : Ctx (ClassForm I At)} {Δ Γ' : BinTree (ClassForm I At)} :
      AllQuestAx sig .W Δ →
      Θ.fillStruct none = some Γ' →
      CacLL sig Γ' →
      CacLL sig (Θ.fill Δ)
  | questC {K : ContractCtx (ClassForm I At)} {Δ Γ' : BinTree (ClassForm I At)} :
      K.hasKeep = true →
      AllQuestAx sig .C Δ →
      K.plugKeep Δ = some Γ' →
      CacLL sig (K.plugBothTree Δ) →
      CacLL sig Γ'

/-! ### Basic Structural Closure and Derived Rules -/

section BasicClosure

variable {I At : Type*} [Preorder I] {sig : SDML I}

/-- Every cut-free derivation is a valid derivation in `CacLL`. -/
theorem CacLLCutFree.toCacLL {Γ : BinTree (ClassForm I At)} (h : CacLLCutFree sig Γ) :
    CacLL sig Γ := by
  induction h with
  | init A => exact .init A
  | one => exact .one
  | top Θ => exact .top Θ
  | bot hΘ _ ih => exact .bot hΘ ih
  | parr Θ F G _ ih => exact .parr Θ F G ih
  | tensor Γ Δ F G _ _ ih₁ ih₂ => exact .tensor Γ Δ F G ih₁ ih₂
  | oplus1 Θ F₁ F₂ _ ih => exact .oplus1 Θ F₁ F₂ ih
  | oplus2 Θ F₁ F₂ _ ih => exact .oplus2 Θ F₁ F₂ ih
  | amp Θ F₁ F₂ _ _ ih₁ ih₂ => exact .amp Θ F₁ F₂ ih₁ ih₂
  | exch _ ih => exact .exch ih
  | assoc1 _ ih => exact .assoc1 ih
  | assoc2 _ ih => exact .assoc2 ih
  | prom hup _ ih => exact .prom hup ih
  | der Θ i F _ ih => exact .der Θ i F ih
  | questA1 hax _ ih => exact .questA1 hax ih
  | questA2 hax _ ih => exact .questA2 hax ih
  | questE hax _ ih => exact .questE hax ih
  | questW hax hΘ _ ih => exact .questW hax hΘ ih
  | questC hkeep hax hplug _ ih => exact .questC hkeep hax hplug ih

/-- Single top-level structural step preserves `CacLLCutFree`. -/
theorem CacLLCutFree.of_structStep {Γ Δ : BinTree (ClassForm I At)}
    (hs : StructStep Γ Δ) (h : CacLLCutFree sig Γ) : CacLLCutFree sig Δ := by
  cases hs with
  | exch _ _ => exact .exch h
  | assoc1 _ _ _ => exact .assoc1 h
  | assoc2 _ _ _ => exact .assoc2 h

theorem CacLLCutFree.iff_of_structEquiv {Γ Δ : BinTree (ClassForm I At)}
    (hs : StructEquiv Γ Δ) : CacLLCutFree sig Γ ↔ CacLLCutFree sig Δ := by
  induction hs with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | exch _ _ => exact ⟨.exch, .exch⟩
  | assoc1 _ _ _ => exact ⟨.assoc1, .assoc2⟩
  | assoc2 _ _ _ => exact ⟨.assoc2, .assoc1⟩

/-- Top-level structural equivalence `Γ ~ Δ` preserves `CacLLCutFree`. -/
theorem CacLLCutFree.of_structEquiv {Γ Δ : BinTree (ClassForm I At)}
    (hs : StructEquiv Γ Δ) (h : CacLLCutFree sig Γ) : CacLLCutFree sig Δ :=
  (CacLLCutFree.iff_of_structEquiv hs).mp h

/-- Single top-level structural step preserves `CacLL`. -/
theorem CacLL.of_structStep {Γ Δ : BinTree (ClassForm I At)}
    (hs : StructStep Γ Δ) (h : CacLL sig Γ) : CacLL sig Δ := by
  cases hs with
  | exch _ _ => exact .exch h
  | assoc1 _ _ _ => exact .assoc1 h
  | assoc2 _ _ _ => exact .assoc2 h

theorem CacLL.iff_of_structEquiv {Γ Δ : BinTree (ClassForm I At)}
    (hs : StructEquiv Γ Δ) : CacLL sig Γ ↔ CacLL sig Δ := by
  induction hs with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | exch _ _ => exact ⟨.exch, .exch⟩
  | assoc1 _ _ _ => exact ⟨.assoc1, .assoc2⟩
  | assoc2 _ _ _ => exact ⟨.assoc2, .assoc1⟩

/-- Top-level structural equivalence `Γ ~ Δ` preserves `CacLL`. -/
theorem CacLL.of_structEquiv {Γ Δ : BinTree (ClassForm I At)}
    (hs : StructEquiv Γ Δ) (h : CacLL sig Γ) : CacLL sig Δ :=
  (CacLL.iff_of_structEquiv hs).mp h

/-- Convenience binary `cut` on two non-empty structures `Γ` and `Δ`. -/
theorem CacLL.cut_node {Γ Δ : BinTree (ClassForm I At)} {A : ClassForm I At}
    (h₁ : CacLL sig (.node Γ (.leaf A))) (h₂ : CacLL sig (.node (.leaf A.neg) Δ)) :
    CacLL sig (.node Γ Δ) :=
  .cut (Γ := some Γ) (Δ := some Δ) (by simp) (by simpa using h₁) (by simpa using h₂)

/-- Convenience deep subexponential exchange: `Θ{(Ξ, ?^e Γ)} ⊢ Θ{(?^e Γ, Ξ)}` in `CacLLCutFree`. -/
theorem CacLLCutFree.questE_ctx_left (Θ : Ctx (ClassForm I At))
    {Γ Ξ : BinTree (ClassForm I At)} (hax : AllQuestAx sig .E Γ)
    (h : CacLLCutFree sig (Θ.fill (.node Ξ Γ))) :
    CacLLCutFree sig (Θ.fill (.node Γ Ξ)) := by
  have h1 : CacLLCutFree sig (Struct.mergeRight (designate Θ) (.node Ξ Γ)) :=
    h.of_structEquiv (designate_correct Θ (.node Ξ Γ)).symm
  cases hd : designate Θ with
  | none =>
    rw [hd, Struct.mergeRight_none] at h1
    have hdes := designate_correct Θ (.node Γ Ξ)
    rw [hd, Struct.mergeRight_none] at hdes
    exact (CacLLCutFree.exch h1).of_structEquiv hdes
  | some D =>
    rw [hd, Struct.mergeRight_some] at h1
    have h2 : CacLLCutFree sig (.node (.node D Ξ) Γ) := .assoc1 h1
    have h3 : CacLLCutFree sig (.node (.node Ξ D) Γ) := .questE hax h2
    have h4 : CacLLCutFree sig (.node D (.node Γ Ξ)) :=
      .assoc2 (.exch (.assoc2 h3))
    have hdes := designate_correct Θ (.node Γ Ξ)
    rw [hd, Struct.mergeRight_some] at hdes
    exact h4.of_structEquiv hdes

/-- Convenience deep subexponential exchange: `Θ{(?^e Γ, Ξ)} ⊢ Θ{(Ξ, ?^e Γ)}` in `CacLLCutFree`. -/
theorem CacLLCutFree.questE_ctx_right (Θ : Ctx (ClassForm I At))
    {Γ Ξ : BinTree (ClassForm I At)} (hax : AllQuestAx sig .E Γ)
    (h : CacLLCutFree sig (Θ.fill (.node Γ Ξ))) :
    CacLLCutFree sig (Θ.fill (.node Ξ Γ)) := by
  have h1 : CacLLCutFree sig (Struct.mergeRight (designate Θ) (.node Γ Ξ)) :=
    h.of_structEquiv (designate_correct Θ (.node Γ Ξ)).symm
  cases hd : designate Θ with
  | none =>
    rw [hd, Struct.mergeRight_none] at h1
    have hdes := designate_correct Θ (.node Ξ Γ)
    rw [hd, Struct.mergeRight_none] at hdes
    exact (CacLLCutFree.exch h1).of_structEquiv hdes
  | some D =>
    rw [hd, Struct.mergeRight_some] at h1
    have h2 : CacLLCutFree sig (.node (.node Ξ D) Γ) :=
      .assoc1 (.exch (.assoc1 h1))
    have h3 : CacLLCutFree sig (.node (.node D Ξ) Γ) := .questE hax h2
    have h4 : CacLLCutFree sig (.node D (.node Ξ Γ)) := .assoc2 h3
    have hdes := designate_correct Θ (.node Ξ Γ)
    rw [hd, Struct.mergeRight_some] at hdes
    exact h4.of_structEquiv hdes

end BasicClosure

/-! ### Upset Weakening Admissibility -/

section UpsetWeakening

variable {I At : Type*} [Preorder I] {sig : SDML I}

/-- If `upsetClassical sig i Γ = some s` and `Θ.fillStruct s = some Ξ'`, then `Θ{Γ}` is derivable
from `Ξ'` using `(?W)` on the erased leaves. -/
theorem CacLLCutFree.weaken_of_upsetClassical {i : I}
    {Γ : BinTree (ClassForm I At)} {s : Struct (ClassForm I At)}
    (hup : upsetClassical sig i Γ = some s)
    {Θ : Ctx (ClassForm I At)} {Ξ' : BinTree (ClassForm I At)}
    (hΘ : Θ.fillStruct s = some Ξ') (h : CacLLCutFree sig Ξ') :
    CacLLCutFree sig (Θ.fill Γ) := by
  induction Γ generalizing s Θ Ξ' with
  | leaf G =>
    rw [upsetClassical_leaf_eq_some_iff] at hup
    obtain ⟨k, F, rfl, ⟨_, rfl⟩ | ⟨_, hW, rfl⟩⟩ := hup
    · simp only [Ctx.fillStruct_some, Option.some.injEq] at hΘ
      exact hΘ ▸ h
    · exact .questW ((AllQuestAx.leaf_quest_iff k F).mpr hW) hΘ h
  | node l r ihl ihr =>
    cases hl : upsetClassical sig i l with
    | none => simp [hl] at hup
    | some s₁ =>
      cases hr : upsetClassical sig i r with
      | none => simp [hl, hr] at hup
      | some s₂ =>
        have hs : Struct.merge s₁ s₂ = s := by
          simpa [hl, hr, Option.map₂] using hup
        subst hs
        cases s₁ with
        | none =>
          cases s₂ with
          | none =>
            rw [Struct.merge_none_left] at hΘ
            have h1 : CacLLCutFree sig (Θ.fill l) := ihl hl hΘ h
            have h2 := ihr hr (Θ := Θ.comp (.right l .hole)) (Ξ' := Θ.fill l)
              (by simp only [Ctx.fillStruct_comp, Ctx.fillStruct_right, Ctx.fillStruct_hole,
                Struct.merge_none_right, Ctx.fillStruct_some]) h1
            simpa using h2
          | some t₂ =>
            simp only [Struct.merge_none_left, Ctx.fillStruct_some, Option.some.injEq] at hΘ
            subst hΘ
            have h1 := ihl hl (Θ := Θ.comp (.left .hole t₂)) (Ξ' := Θ.fill t₂)
              (by simp only [Ctx.fillStruct_comp, Ctx.fillStruct_left, Ctx.fillStruct_hole,
                Struct.merge_none_left, Ctx.fillStruct_some]) h
            have h2 := ihr hr (Θ := Θ.comp (.right l .hole))
              (Ξ' := Θ.fill (.node l t₂)) (by simp) (by simpa using h1)
            simpa using h2
        | some t₁ =>
          cases s₂ with
          | none =>
            simp only [Struct.merge_none_right, Ctx.fillStruct_some, Option.some.injEq] at hΘ
            subst hΘ
            have h1 : CacLLCutFree sig (Θ.fill l) := ihl hl (by simp) h
            have h2 := ihr hr (Θ := Θ.comp (.right l .hole)) (Ξ' := Θ.fill l)
              (by simp only [Ctx.fillStruct_comp, Ctx.fillStruct_right, Ctx.fillStruct_hole,
                Struct.merge_none_right, Ctx.fillStruct_some]) h1
            simpa using h2
          | some t₂ =>
            simp only [Struct.merge_some_some, Ctx.fillStruct_some, Option.some.injEq] at hΘ
            subst hΘ
            have h1 := ihl hl (Θ := Θ.comp (.left .hole t₂))
              (Ξ' := Θ.fill (.node t₁ t₂)) (by simp) h
            have h2 := ihr hr (Θ := Θ.comp (.right l .hole))
              (Ξ' := Θ.fill (.node l t₂)) (by simp) (by simpa using h1)
            simpa using h2

/-- Structure-level upset weakening: if `upsetClassicalStruct sig i Γ = some Γ'`,
`Θ.fillStruct Γ' = some Ξ'`, and `Θ.fillStruct Γ = some Ξ`, then `CacLLCutFree sig Ξ'` implies
`CacLLCutFree sig Ξ`. -/
theorem CacLLCutFree.weaken_of_upsetClassicalStruct {i : I}
    {Γ Γ' : Struct (ClassForm I At)}
    (hup : upsetClassicalStruct sig i Γ = some Γ')
    {Θ : Ctx (ClassForm I At)} {Ξ' Ξ : BinTree (ClassForm I At)}
    (hΘ' : Θ.fillStruct Γ' = some Ξ') (hΘ : Θ.fillStruct Γ = some Ξ)
    (h : CacLLCutFree sig Ξ') :
    CacLLCutFree sig Ξ := by
  cases Γ with
  | none =>
    simp only [upsetClassicalStruct_none, Option.some.injEq] at hup
    subst hup
    rw [hΘ'] at hΘ
    exact Option.some.inj hΘ ▸ h
  | some Γ₀ =>
    rw [upsetClassicalStruct_some] at hup
    simp only [Ctx.fillStruct_some, Option.some.injEq] at hΘ
    subst hΘ
    exact h.weaken_of_upsetClassical hup hΘ'

/-- Merge-level upset weakening: if `upsetClassicalStruct sig i Γ = some Γ'`,
`Struct.merge Γ' Δ = some Ξ'`, and `Struct.merge Γ Δ = some Ξ`, then `CacLLCutFree sig Ξ'` implies
`CacLLCutFree sig Ξ`. -/
theorem CacLLCutFree.weaken_merge_of_upsetClassicalStruct {i : I}
    {Γ Γ' Δ : Struct (ClassForm I At)} {Ξ' Ξ : BinTree (ClassForm I At)}
    (hup : upsetClassicalStruct sig i Γ = some Γ')
    (hm' : Struct.merge Γ' Δ = some Ξ') (hm : Struct.merge Γ Δ = some Ξ)
    (h : CacLLCutFree sig Ξ') :
    CacLLCutFree sig Ξ := by
  cases Δ with
  | none =>
    exact h.weaken_of_upsetClassicalStruct hup (Θ := .hole)
      (by simpa only [Ctx.fillStruct_hole, Struct.merge_none_right] using hm')
      (by simpa only [Ctx.fillStruct_hole, Struct.merge_none_right] using hm)
  | some Δ₀ =>
    exact h.weaken_of_upsetClassicalStruct hup (Θ := .left .hole Δ₀)
      (by simpa using hm') (by simpa using hm)

end UpsetWeakening

/-! ### Non-Structural Proof Depth Modulo `StructEquiv` -/

/-- One non-structural inference step of $\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$ from
premises satisfying `P`. -/
inductive CacLLRule {I At : Type*} [Preorder I] (sig : SDML I)
    (P : BinTree (ClassForm I At) → Prop) : BinTree (ClassForm I At) → Prop
  | init (A : ClassForm I At) :
      CacLLRule sig P (.node (.leaf A) (.leaf A.neg))
  | one :
      CacLLRule sig P (.leaf .one)
  | top (Θ : Ctx (ClassForm I At)) :
      CacLLRule sig P (Θ.fill (.leaf .top))
  | bot {Θ : Ctx (ClassForm I At)} {Γ' : BinTree (ClassForm I At)} :
      Θ.fillStruct none = some Γ' →
      P Γ' →
      CacLLRule sig P (Θ.fill (.leaf .bot))
  | parr (Θ : Ctx (ClassForm I At)) (F G : ClassForm I At) :
      P (Θ.fill (.node (.leaf F) (.leaf G))) →
      CacLLRule sig P (Θ.fill (.leaf (.parr F G)))
  | tensor (Γ Δ : Struct (ClassForm I At)) (F G : ClassForm I At) :
      P (Struct.mergeRight Γ (.leaf G)) →
      P (Struct.mergeRight Δ (.leaf F)) →
      CacLLRule sig P (Struct.mergeRight (Struct.merge Γ Δ) (.leaf (.tensor F G)))
  | oplus1 (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      P (Θ.fill (.leaf F₁)) →
      CacLLRule sig P (Θ.fill (.leaf (.oplus F₁ F₂)))
  | oplus2 (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      P (Θ.fill (.leaf F₂)) →
      CacLLRule sig P (Θ.fill (.leaf (.oplus F₁ F₂)))
  | amp (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      P (Θ.fill (.leaf F₁)) →
      P (Θ.fill (.leaf F₂)) →
      CacLLRule sig P (Θ.fill (.leaf (.amp F₁ F₂)))
  | prom {Γ Γ' : Struct (ClassForm I At)} {i : I} {F : ClassForm I At} :
      upsetClassicalStruct sig i Γ = some Γ' →
      P (Struct.mergeRight Γ' (.leaf F)) →
      CacLLRule sig P (Struct.mergeRight Γ (.leaf (.bang i F)))
  | der (Θ : Ctx (ClassForm I At)) (i : I) (F : ClassForm I At) :
      P (Θ.fill (.leaf F)) →
      CacLLRule sig P (Θ.fill (.leaf (.quest i F)))
  | questA1 {Δ₁ Δ₂ Δ₃ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .A1 Γ →
      P (.node (.node (.node Δ₁ Δ₂) Δ₃) Γ) →
      CacLLRule sig P (.node (.node Δ₁ (.node Δ₂ Δ₃)) Γ)
  | questA2 {Δ₁ Δ₂ Δ₃ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .A2 Γ →
      P (.node (.node Δ₁ (.node Δ₂ Δ₃)) Γ) →
      CacLLRule sig P (.node (.node (.node Δ₁ Δ₂) Δ₃) Γ)
  | questE {Δ₁ Δ₂ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .E Γ →
      P (.node (.node Δ₂ Δ₁) Γ) →
      CacLLRule sig P (.node (.node Δ₁ Δ₂) Γ)
  | questW {Θ : Ctx (ClassForm I At)} {Δ Γ' : BinTree (ClassForm I At)} :
      AllQuestAx sig .W Δ →
      Θ.fillStruct none = some Γ' →
      P Γ' →
      CacLLRule sig P (Θ.fill Δ)
  | questC {K : ContractCtx (ClassForm I At)} {Δ Γ' : BinTree (ClassForm I At)} :
      K.hasKeep = true →
      AllQuestAx sig .C Δ →
      K.plugKeep Δ = some Γ' →
      P (K.plugBothTree Δ) →
      CacLLRule sig P Γ'

/-- Non-structural derivation depth in $\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$, where
top-level structural equivalences (`E`, `A1`, `A2`) have zero depth cost. -/
def CacLLDepth {I At : Type*} [Preorder I] (sig : SDML I) :
    ℕ → BinTree (ClassForm I At) → Prop
  | 0, _ => False
  | n + 1, Γ => ∃ Γ₀, StructEquiv Γ₀ Γ ∧ CacLLRule sig (CacLLDepth sig n) Γ₀

section DepthAPI

variable {I At : Type*} [Preorder I] {sig : SDML I}

@[simp] theorem CacLLDepth.zero (Γ : BinTree (ClassForm I At)) :
    ¬ CacLLDepth sig 0 Γ := id

theorem CacLLDepth.succ_iff (n : ℕ) (Γ : BinTree (ClassForm I At)) :
    CacLLDepth sig (n + 1) Γ ↔
      ∃ Γ₀, StructEquiv Γ₀ Γ ∧ CacLLRule sig (CacLLDepth sig n) Γ₀ := by rfl

theorem CacLLRule.mono {P Q : BinTree (ClassForm I At) → Prop}
    (hPQ : ∀ {Γ}, P Γ → Q Γ) {Γ : BinTree (ClassForm I At)}
    (hr : CacLLRule sig P Γ) : CacLLRule sig Q Γ := by
  cases hr with
  | init A => exact .init A
  | one => exact .one
  | top Θ => exact .top Θ
  | bot hΘ h => exact .bot hΘ (hPQ h)
  | parr Θ F G h => exact .parr Θ F G (hPQ h)
  | tensor Γ Δ F G h₁ h₂ => exact .tensor Γ Δ F G (hPQ h₁) (hPQ h₂)
  | oplus1 Θ F₁ F₂ h => exact .oplus1 Θ F₁ F₂ (hPQ h)
  | oplus2 Θ F₁ F₂ h => exact .oplus2 Θ F₁ F₂ (hPQ h)
  | amp Θ F₁ F₂ h₁ h₂ => exact .amp Θ F₁ F₂ (hPQ h₁) (hPQ h₂)
  | prom hup h => exact .prom hup (hPQ h)
  | der Θ i F h => exact .der Θ i F (hPQ h)
  | questA1 hax h => exact .questA1 hax (hPQ h)
  | questA2 hax h => exact .questA2 hax (hPQ h)
  | questE hax h => exact .questE hax (hPQ h)
  | questW hax hΘ h => exact .questW hax hΘ (hPQ h)
  | questC hkeep hax hplug h => exact .questC hkeep hax hplug (hPQ h)

theorem CacLLRule.toCutFree {Γ : BinTree (ClassForm I At)}
    (hr : CacLLRule sig (CacLLCutFree sig) Γ) : CacLLCutFree sig Γ := by
  cases hr with
  | init A => exact .init A
  | one => exact .one
  | top Θ => exact .top Θ
  | bot hΘ h => exact .bot hΘ h
  | parr Θ F G h => exact .parr Θ F G h
  | tensor Γ Δ F G h₁ h₂ => exact .tensor Γ Δ F G h₁ h₂
  | oplus1 Θ F₁ F₂ h => exact .oplus1 Θ F₁ F₂ h
  | oplus2 Θ F₁ F₂ h => exact .oplus2 Θ F₁ F₂ h
  | amp Θ F₁ F₂ h₁ h₂ => exact .amp Θ F₁ F₂ h₁ h₂
  | prom hup h => exact .prom hup h
  | der Θ i F h => exact .der Θ i F h
  | questA1 hax h => exact .questA1 hax h
  | questA2 hax h => exact .questA2 hax h
  | questE hax h => exact .questE hax h
  | questW hax hΘ h => exact .questW hax hΘ h
  | questC hkeep hax hplug h => exact .questC hkeep hax hplug h

/-- Monotonicity of `CacLLDepth` in the depth bound. -/
theorem CacLLDepth.mono {m n : ℕ} (hmn : m ≤ n) {Γ : BinTree (ClassForm I At)}
    (h : CacLLDepth sig m Γ) : CacLLDepth sig n Γ := by
  induction m generalizing n Γ with
  | zero => exact False.elim h
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨Γ₀, hEq, hr⟩ := h
      exact ⟨Γ₀, hEq, hr.mono (ih (Nat.le_of_succ_le_succ hmn))⟩

/-- Invariance of `CacLLDepth` under top-level structural equivalence at the same depth `n`. -/
theorem CacLLDepth.of_structEquiv {n : ℕ} {Γ Δ : BinTree (ClassForm I At)}
    (hs : StructEquiv Γ Δ) (h : CacLLDepth sig n Γ) : CacLLDepth sig n Δ := by
  cases n with
  | zero => exact False.elim h
  | succ n =>
    obtain ⟨Γ₀, hEq, hr⟩ := h
    exact ⟨Γ₀, hEq.trans hs, hr⟩

theorem CacLLDepth.toCutFree {n : ℕ} {Γ : BinTree (ClassForm I At)}
    (h : CacLLDepth sig n Γ) : CacLLCutFree sig Γ := by
  induction n generalizing Γ with
  | zero => exact False.elim h
  | succ n ih =>
    obtain ⟨Γ₀, hEq, hr⟩ := h
    exact (hr.mono ih).toCutFree.of_structEquiv hEq

theorem CacLLCutFree.exists_depth {Γ : BinTree (ClassForm I At)}
    (h : CacLLCutFree sig Γ) : ∃ n, CacLLDepth sig n Γ := by
  induction h with
  | init A => exact ⟨1, _, .refl _, .init A⟩
  | one => exact ⟨1, _, .refl _, .one⟩
  | top Θ => exact ⟨1, _, .refl _, .top Θ⟩
  | bot hΘ _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, .refl _, .bot hΘ hn⟩
  | parr Θ F G _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, .refl _, .parr Θ F G hn⟩
  | tensor Γ Δ F G _ _ ih₁ ih₂ =>
    obtain ⟨n₁, hn₁⟩ := ih₁
    obtain ⟨n₂, hn₂⟩ := ih₂
    exact ⟨max n₁ n₂ + 1, _, .refl _,
      .tensor Γ Δ F G (hn₁.mono (Nat.le_max_left _ _)) (hn₂.mono (Nat.le_max_right _ _))⟩
  | oplus1 Θ F₁ F₂ _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, .refl _, .oplus1 Θ F₁ F₂ hn⟩
  | oplus2 Θ F₁ F₂ _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, .refl _, .oplus2 Θ F₁ F₂ hn⟩
  | amp Θ F₁ F₂ _ _ ih₁ ih₂ =>
    obtain ⟨n₁, hn₁⟩ := ih₁
    obtain ⟨n₂, hn₂⟩ := ih₂
    exact ⟨max n₁ n₂ + 1, _, .refl _,
      .amp Θ F₁ F₂ (hn₁.mono (Nat.le_max_left _ _)) (hn₂.mono (Nat.le_max_right _ _))⟩
  | exch _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, hn.of_structEquiv (.exch _ _)⟩
  | assoc1 _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, hn.of_structEquiv (.assoc1 _ _ _)⟩
  | assoc2 _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, hn.of_structEquiv (.assoc2 _ _ _)⟩
  | prom hup _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, .refl _, .prom hup hn⟩
  | der Θ i F _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, .refl _, .der Θ i F hn⟩
  | questA1 hax _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, .refl _, .questA1 hax hn⟩
  | questA2 hax _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, .refl _, .questA2 hax hn⟩
  | questE hax _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, .refl _, .questE hax hn⟩
  | questW hax hΘ _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, .refl _, .questW hax hΘ hn⟩
  | questC hkeep hax hplug _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, .refl _, .questC hkeep hax hplug hn⟩

/-- Equivalence of cut-free derivability and bounded non-structural depth modulo `StructEquiv`. -/
theorem cacllCutFree_iff_exists_depth {Γ : BinTree (ClassForm I At)} :
    CacLLCutFree sig Γ ↔ ∃ n, CacLLDepth sig n Γ :=
  ⟨CacLLCutFree.exists_depth, fun ⟨_, hn⟩ => hn.toCutFree⟩

end DepthAPI

/-! ### Identity Expansion from Atomic `init` -/

/-- Variant of `CacLLCutFree` restricting `(init)` to atomic propositions `⇒ (p, p⊥)`. -/
inductive CacLLAtomicInit {I At : Type*} [Preorder I] (sig : SDML I) :
    BinTree (ClassForm I At) → Prop
  | initAtom (p : At) :
      CacLLAtomicInit sig (.node (.leaf (.atom p)) (.leaf (.coatom p)))
  | one :
      CacLLAtomicInit sig (.leaf .one)
  | top (Θ : Ctx (ClassForm I At)) :
      CacLLAtomicInit sig (Θ.fill (.leaf .top))
  | bot {Θ : Ctx (ClassForm I At)} {Γ' : BinTree (ClassForm I At)} :
      Θ.fillStruct none = some Γ' →
      CacLLAtomicInit sig Γ' →
      CacLLAtomicInit sig (Θ.fill (.leaf .bot))
  | parr (Θ : Ctx (ClassForm I At)) (F G : ClassForm I At) :
      CacLLAtomicInit sig (Θ.fill (.node (.leaf F) (.leaf G))) →
      CacLLAtomicInit sig (Θ.fill (.leaf (.parr F G)))
  | tensor (Γ Δ : Struct (ClassForm I At)) (F G : ClassForm I At) :
      CacLLAtomicInit sig (Struct.mergeRight Γ (.leaf G)) →
      CacLLAtomicInit sig (Struct.mergeRight Δ (.leaf F)) →
      CacLLAtomicInit sig (Struct.mergeRight (Struct.merge Γ Δ) (.leaf (.tensor F G)))
  | oplus1 (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CacLLAtomicInit sig (Θ.fill (.leaf F₁)) →
      CacLLAtomicInit sig (Θ.fill (.leaf (.oplus F₁ F₂)))
  | oplus2 (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CacLLAtomicInit sig (Θ.fill (.leaf F₂)) →
      CacLLAtomicInit sig (Θ.fill (.leaf (.oplus F₁ F₂)))
  | amp (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CacLLAtomicInit sig (Θ.fill (.leaf F₁)) →
      CacLLAtomicInit sig (Θ.fill (.leaf F₂)) →
      CacLLAtomicInit sig (Θ.fill (.leaf (.amp F₁ F₂)))
  | exch {Γ Δ : BinTree (ClassForm I At)} :
      CacLLAtomicInit sig (.node Δ Γ) →
      CacLLAtomicInit sig (.node Γ Δ)
  | assoc1 {Γ Δ Ψ : BinTree (ClassForm I At)} :
      CacLLAtomicInit sig (.node Γ (.node Δ Ψ)) →
      CacLLAtomicInit sig (.node (.node Γ Δ) Ψ)
  | assoc2 {Γ Δ Ψ : BinTree (ClassForm I At)} :
      CacLLAtomicInit sig (.node (.node Γ Δ) Ψ) →
      CacLLAtomicInit sig (.node Γ (.node Δ Ψ))
  | prom {Γ Γ' : Struct (ClassForm I At)} {i : I} {F : ClassForm I At} :
      upsetClassicalStruct sig i Γ = some Γ' →
      CacLLAtomicInit sig (Struct.mergeRight Γ' (.leaf F)) →
      CacLLAtomicInit sig (Struct.mergeRight Γ (.leaf (.bang i F)))
  | der (Θ : Ctx (ClassForm I At)) (i : I) (F : ClassForm I At) :
      CacLLAtomicInit sig (Θ.fill (.leaf F)) →
      CacLLAtomicInit sig (Θ.fill (.leaf (.quest i F)))
  | questA1 {Δ₁ Δ₂ Δ₃ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .A1 Γ →
      CacLLAtomicInit sig (.node (.node (.node Δ₁ Δ₂) Δ₃) Γ) →
      CacLLAtomicInit sig (.node (.node Δ₁ (.node Δ₂ Δ₃)) Γ)
  | questA2 {Δ₁ Δ₂ Δ₃ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .A2 Γ →
      CacLLAtomicInit sig (.node (.node Δ₁ (.node Δ₂ Δ₃)) Γ) →
      CacLLAtomicInit sig (.node (.node (.node Δ₁ Δ₂) Δ₃) Γ)
  | questE {Δ₁ Δ₂ Γ : BinTree (ClassForm I At)} :
      AllQuestAx sig .E Γ →
      CacLLAtomicInit sig (.node (.node Δ₂ Δ₁) Γ) →
      CacLLAtomicInit sig (.node (.node Δ₁ Δ₂) Γ)
  | questW {Θ : Ctx (ClassForm I At)} {Δ Γ' : BinTree (ClassForm I At)} :
      AllQuestAx sig .W Δ →
      Θ.fillStruct none = some Γ' →
      CacLLAtomicInit sig Γ' →
      CacLLAtomicInit sig (Θ.fill Δ)
  | questC {K : ContractCtx (ClassForm I At)} {Δ Γ' : BinTree (ClassForm I At)} :
      K.hasKeep = true →
      AllQuestAx sig .C Δ →
      K.plugKeep Δ = some Γ' →
      CacLLAtomicInit sig (K.plugBothTree Δ) →
      CacLLAtomicInit sig Γ'

/-- Identity expansion: `⇒ (A, A⊥)` is derivable from atomic `init` for every formula `A`. -/
theorem CacLLAtomicInit.init_general {I At : Type*} [Preorder I] (sig : SDML I)
    (A : ClassForm I At) :
    CacLLAtomicInit sig (.node (.leaf A) (.leaf A.neg)) := by
  induction A with
  | atom p =>
    rw [ClassForm.neg_atom]
    exact CacLLAtomicInit.initAtom (sig := sig) p
  | coatom p =>
    rw [ClassForm.neg_coatom]
    exact CacLLAtomicInit.exch (CacLLAtomicInit.initAtom (sig := sig) p)
  | one =>
    rw [ClassForm.neg_one]
    have h := CacLLAtomicInit.bot (At := At) (sig := sig) (Θ := .right (.leaf .one) .hole)
      (Γ' := .leaf .one)
      (by simp only [Ctx.fillStruct_right, Ctx.fillStruct_hole, Struct.merge_none_right])
      (CacLLAtomicInit.one (At := At) (sig := sig))
    simpa using h
  | bot =>
    rw [ClassForm.neg_bot]
    have h := CacLLAtomicInit.bot (At := At) (sig := sig) (Θ := .right (.leaf .one) .hole)
      (Γ' := .leaf .one)
      (by simp only [Ctx.fillStruct_right, Ctx.fillStruct_hole, Struct.merge_none_right])
      (CacLLAtomicInit.one (At := At) (sig := sig))
    exact .exch (by simpa using h)
  | top =>
    rw [ClassForm.neg_top]
    simpa using CacLLAtomicInit.top (At := At) (sig := sig) (.left .hole (.leaf .zero))
  | zero =>
    rw [ClassForm.neg_zero]
    simpa using CacLLAtomicInit.top (At := At) (sig := sig) (.right (.leaf .zero) .hole)
  | tensor F G ihF ihG =>
    rw [ClassForm.neg_tensor]
    have h1 : CacLLAtomicInit sig
        (.node (.node (.leaf G.neg) (.leaf F.neg)) (.leaf (.tensor F G))) := by
      have ht := CacLLAtomicInit.tensor (sig := sig)
        (some (.leaf G.neg)) (some (.leaf F.neg)) F G
        (by simpa using CacLLAtomicInit.exch ihG) (by simpa using CacLLAtomicInit.exch ihF)
      simpa using ht
    have hp := CacLLAtomicInit.parr (sig := sig) (.left .hole (.leaf (.tensor F G))) G.neg F.neg
      (by simpa using h1)
    exact .exch (by simpa using hp)
  | parr F G ihF ihG =>
    rw [ClassForm.neg_parr]
    have h1 : CacLLAtomicInit sig
        (.node (.node (.leaf F) (.leaf G)) (.leaf (.tensor G.neg F.neg))) := by
      have ht := CacLLAtomicInit.tensor (sig := sig)
        (some (.leaf F)) (some (.leaf G)) G.neg F.neg
        (by simpa using ihF) (by simpa using ihG)
      simpa using ht
    have hp := CacLLAtomicInit.parr (sig := sig) (.left .hole (.leaf (.tensor G.neg F.neg))) F G
      (by simpa using h1)
    simpa using hp
  | oplus F G ihF ihG =>
    rw [ClassForm.neg_oplus]
    have h1 : CacLLAtomicInit sig (.node (.leaf (.oplus F G)) (.leaf F.neg)) := by
      have ho := CacLLAtomicInit.oplus1 (sig := sig) (.left .hole (.leaf F.neg)) F G
        (by simpa using ihF)
      simpa using ho
    have h2 : CacLLAtomicInit sig (.node (.leaf (.oplus F G)) (.leaf G.neg)) := by
      have ho := CacLLAtomicInit.oplus2 (sig := sig) (.left .hole (.leaf G.neg)) F G
        (by simpa using ihG)
      simpa using ho
    have ha := CacLLAtomicInit.amp (sig := sig) (.right (.leaf (.oplus F G)) .hole) F.neg G.neg
      (by simpa using h1) (by simpa using h2)
    simpa using ha
  | amp F G ihF ihG =>
    rw [ClassForm.neg_amp]
    have h1 : CacLLAtomicInit sig (.node (.leaf F) (.leaf (.oplus F.neg G.neg))) := by
      have ho := CacLLAtomicInit.oplus1 (sig := sig) (.right (.leaf F) .hole) F.neg G.neg
        (by simpa using ihF)
      simpa using ho
    have h2 : CacLLAtomicInit sig (.node (.leaf G) (.leaf (.oplus F.neg G.neg))) := by
      have ho := CacLLAtomicInit.oplus2 (sig := sig) (.right (.leaf G) .hole) F.neg G.neg
        (by simpa using ihG)
      simpa using ho
    have ha := CacLLAtomicInit.amp (sig := sig) (.left .hole (.leaf (.oplus F.neg G.neg))) F G
      (by simpa using h1) (by simpa using h2)
    simpa using ha
  | bang i F ih =>
    rw [ClassForm.neg_bang]
    have hder : CacLLAtomicInit sig (.node (.leaf (.quest i F.neg)) (.leaf F)) := by
      have hd := CacLLAtomicInit.der (sig := sig) (.right (.leaf F) .hole) i F.neg
        (by simpa using ih)
      exact .exch (by simpa using hd)
    have hprom := CacLLAtomicInit.prom (sig := sig) (Γ := some (.leaf (.quest i F.neg)))
      (Γ' := some (.leaf (.quest i F.neg))) (i := i) (F := F)
      (by simpa using upsetClassical_leaf_quest_of_le (sig := sig) F.neg (le_refl i))
      (by simpa using hder)
    exact .exch (by simpa using hprom)
  | quest i F ih =>
    rw [ClassForm.neg_quest]
    have hder : CacLLAtomicInit sig (.node (.leaf (.quest i F)) (.leaf F.neg)) := by
      have hd := CacLLAtomicInit.der (sig := sig) (.left .hole (.leaf F.neg)) i F
        (by simpa using ih)
      simpa using hd
    have hprom := CacLLAtomicInit.prom (sig := sig) (Γ := some (.leaf (.quest i F)))
      (Γ' := some (.leaf (.quest i F))) (i := i) (F := F.neg)
      (by simpa using upsetClassical_leaf_quest_of_le (sig := sig) F (le_refl i))
      (by simpa using hder)
    simpa using hprom

/-- Equivalence of `CacLLCutFree` with general `(init)` and `CacLLAtomicInit` with atomic
`(init)`. -/
theorem cacllCutFree_iff_atomicInit {I At : Type*} [Preorder I] {sig : SDML I}
    {Γ : BinTree (ClassForm I At)} :
    CacLLCutFree sig Γ ↔ CacLLAtomicInit sig Γ := by
  constructor
  · intro h
    induction h with
    | init A => exact CacLLAtomicInit.init_general sig A
    | one => exact .one
    | top Θ => exact .top Θ
    | bot hΘ _ ih => exact .bot hΘ ih
    | parr Θ F G _ ih => exact .parr Θ F G ih
    | tensor Γ Δ F G _ _ ih₁ ih₂ => exact .tensor Γ Δ F G ih₁ ih₂
    | oplus1 Θ F₁ F₂ _ ih => exact .oplus1 Θ F₁ F₂ ih
    | oplus2 Θ F₁ F₂ _ ih => exact .oplus2 Θ F₁ F₂ ih
    | amp Θ F₁ F₂ _ _ ih₁ ih₂ => exact .amp Θ F₁ F₂ ih₁ ih₂
    | exch _ ih => exact .exch ih
    | assoc1 _ ih => exact .assoc1 ih
    | assoc2 _ ih => exact .assoc2 ih
    | prom hup _ ih => exact .prom hup ih
    | der Θ i F _ ih => exact .der Θ i F ih
    | questA1 hax _ ih => exact .questA1 hax ih
    | questA2 hax _ ih => exact .questA2 hax ih
    | questE hax _ ih => exact .questE hax ih
    | questW hax hΘ _ ih => exact .questW hax hΘ ih
    | questC hkeep hax hplug _ ih => exact .questC hkeep hax hplug ih
  · intro h
    induction h with
    | initAtom p =>
      have hi := CacLLCutFree.init (sig := sig) (.atom p)
      rwa [ClassForm.neg_atom] at hi
    | one => exact .one
    | top Θ => exact .top Θ
    | bot hΘ _ ih => exact .bot hΘ ih
    | parr Θ F G _ ih => exact .parr Θ F G ih
    | tensor Γ Δ F G _ _ ih₁ ih₂ => exact .tensor Γ Δ F G ih₁ ih₂
    | oplus1 Θ F₁ F₂ _ ih => exact .oplus1 Θ F₁ F₂ ih
    | oplus2 Θ F₁ F₂ _ ih => exact .oplus2 Θ F₁ F₂ ih
    | amp Θ F₁ F₂ _ _ ih₁ ih₂ => exact .amp Θ F₁ F₂ ih₁ ih₂
    | exch _ ih => exact .exch ih
    | assoc1 _ ih => exact .assoc1 ih
    | assoc2 _ ih => exact .assoc2 ih
    | prom hup _ ih => exact .prom hup ih
    | der Θ i F _ ih => exact .der Θ i F ih
    | questA1 hax _ ih => exact .questA1 hax ih
    | questA2 hax _ ih => exact .questA2 hax ih
    | questE hax _ ih => exact .questE hax ih
    | questW hax hΘ _ ih => exact .questW hax hΘ ih
    | questC hkeep hax hplug _ ih => exact .questC hkeep hax hplug ih

/-! ### Promotion Obstruction Without Weakening -/

/-- When `W ∉ sig.f .k`, no instance of `(prom)` can produce `((?^i A, (?^j B, ?^k C)), !^i D)`
over `ExLabel`, because `Γ^{↑i}` is undefined. -/
theorem example_not_prom_without_W {At : Type*} (sig : SDML ExLabel)
    (hnW : SubexpAxiom.W ∉ sig.f .k) (A B C D : ClassForm ExLabel At)
    (Γ₀ Γ' : Struct (ClassForm ExLabel At)) (i₀ : ExLabel) (F₀ : ClassForm ExLabel At)
    (hEq : Struct.mergeRight Γ₀ (.leaf (.bang i₀ F₀)) =
      .node (.node (.leaf (.quest .i A)) (.node (.leaf (.quest .j B)) (.leaf (.quest .k C))))
        (.leaf (.bang .i D))) :
    upsetClassicalStruct sig i₀ Γ₀ ≠ some Γ' := by
  cases Γ₀ with
  | none => simp at hEq
  | some t =>
    simp only [Struct.mergeRight_some, BinTree.node.injEq, BinTree.leaf.injEq,
      ClassForm.bang.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    rw [upsetClassicalStruct_some, example_upsetClassical_without_W sig hnW A B C]
    simp

/-! ### Classical Boolean Soundness and Syntactic Consistency -/

/-- Classical Boolean valuation of `ClassForm` forgetting subexponential modalities, used to
verify consistency of $\mathsf{CacLL}_\Sigma$ (`¬ CacLL sig (.leaf .bot)`,
`¬ CacLL sig (.leaf .zero)`). -/
def ClassForm.evalBool {I At : Type*} (v : At → Bool) : ClassForm I At → Bool
  | .atom p => v p
  | .coatom p => !(v p)
  | .tensor F G => F.evalBool v && G.evalBool v
  | .one => true
  | .parr F G => F.evalBool v || G.evalBool v
  | .bot => false
  | .oplus F G => F.evalBool v || G.evalBool v
  | .zero => false
  | .amp F G => F.evalBool v && G.evalBool v
  | .top => true
  | .bang _ F => F.evalBool v
  | .quest _ F => F.evalBool v

section BoolEval

variable {I At : Type*}

@[simp] theorem ClassForm.evalBool_neg (v : At → Bool) (F : ClassForm I At) :
    F.neg.evalBool v = !(F.evalBool v) := by
  induction F <;> simp [ClassForm.evalBool, Bool.not_and, Bool.not_or, Bool.or_comm,
    Bool.and_comm, *]

/-- Disjunctive Boolean evaluation of a structure (false on `none`, disjunction of leaf values on
non-empty trees). -/
def evalBoolTree (v : At → Bool) : BinTree (ClassForm I At) → Bool
  | .leaf F => F.evalBool v
  | .node l r => evalBoolTree v l || evalBoolTree v r

/-- Disjunctive Boolean evaluation of a possibly empty structure. -/
def evalBoolStruct (v : At → Bool) : Struct (ClassForm I At) → Bool
  | none => false
  | some t => evalBoolTree v t

/-- Disjunctive Boolean evaluation of the non-hole leaves of a single-hole context. -/
def evalBoolCtx (v : At → Bool) : Ctx (ClassForm I At) → Bool
  | .hole => false
  | .left c r => evalBoolCtx v c || evalBoolTree v r
  | .right l c => evalBoolTree v l || evalBoolCtx v c

@[simp] private theorem evalBoolTree_leaf (v : At → Bool) (F : ClassForm I At) :
    evalBoolTree v (.leaf F) = F.evalBool v := by rfl

@[simp] private theorem evalBoolTree_node (v : At → Bool) (l r : BinTree (ClassForm I At)) :
    evalBoolTree v (.node l r) = (evalBoolTree v l || evalBoolTree v r) := by rfl

@[simp] private theorem evalBoolStruct_none (v : At → Bool) :
    evalBoolStruct (I := I) v none = false := by rfl

@[simp] private theorem evalBoolStruct_some (v : At → Bool) (t : BinTree (ClassForm I At)) :
    evalBoolStruct v (some t) = evalBoolTree v t := by rfl

@[simp] private theorem evalBoolCtx_hole (v : At → Bool) :
    evalBoolCtx (I := I) v .hole = false := by rfl

@[simp] private theorem evalBoolCtx_left (v : At → Bool) (c : Ctx (ClassForm I At))
    (r : BinTree (ClassForm I At)) :
    evalBoolCtx v (.left c r) = (evalBoolCtx v c || evalBoolTree v r) := by rfl

@[simp] private theorem evalBoolCtx_right (v : At → Bool) (l : BinTree (ClassForm I At))
    (c : Ctx (ClassForm I At)) :
    evalBoolCtx v (.right l c) = (evalBoolTree v l || evalBoolCtx v c) := by rfl

@[simp] private theorem evalBoolStruct_merge (v : At → Bool)
    (s₁ s₂ : Struct (ClassForm I At)) :
    evalBoolStruct v (Struct.merge s₁ s₂) = (evalBoolStruct v s₁ || evalBoolStruct v s₂) := by
  cases s₁ <;> cases s₂ <;> simp

@[simp] private theorem evalBoolTree_mergeRight (v : At → Bool)
    (s : Struct (ClassForm I At)) (t : BinTree (ClassForm I At)) :
    evalBoolTree v (Struct.mergeRight s t) = (evalBoolStruct v s || evalBoolTree v t) := by
  cases s <;> simp

@[simp] private theorem evalBoolTree_mergeLeft (v : At → Bool)
    (t : BinTree (ClassForm I At)) (s : Struct (ClassForm I At)) :
    evalBoolTree v (Struct.mergeLeft t s) = (evalBoolTree v t || evalBoolStruct v s) := by
  cases s <;> simp

@[simp] private theorem evalBoolTree_fill (v : At → Bool)
    (Θ : Ctx (ClassForm I At)) (t : BinTree (ClassForm I At)) :
    evalBoolTree v (Θ.fill t) = (evalBoolCtx v Θ || evalBoolTree v t) := by
  induction Θ with
  | hole => simp
  | left c r ih =>
    simp only [Ctx.fill_left, evalBoolTree_node, ih, evalBoolCtx_left,
      Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]
  | right l c ih =>
    simp only [Ctx.fill_right, evalBoolTree_node, ih, evalBoolCtx_right, Bool.or_assoc]

private theorem evalBoolStruct_fillStruct_none (v : At → Bool)
    (Θ : Ctx (ClassForm I At)) :
    evalBoolStruct v (Θ.fillStruct none) = evalBoolCtx v Θ := by
  induction Θ with
  | hole => simp
  | left c r ih =>
    rw [Ctx.fillStruct_left, evalBoolStruct_merge, ih, evalBoolStruct_some, evalBoolCtx_left]
  | right l c ih =>
    rw [Ctx.fillStruct_right, evalBoolStruct_merge, ih, evalBoolStruct_some, evalBoolCtx_right]

private theorem evalBoolCtx_eq_of_fillStruct_none (v : At → Bool)
    {Θ : Ctx (ClassForm I At)} {Γ' : BinTree (ClassForm I At)}
    (hΘ : Θ.fillStruct none = some Γ') :
    evalBoolCtx v Θ = evalBoolTree v Γ' := by
  have h := evalBoolStruct_fillStruct_none v Θ
  rw [hΘ, evalBoolStruct_some] at h
  exact h.symm

private theorem evalBoolStruct_plugKeep_of_hasKeep_of_true (v : At → Bool)
    {K : ContractCtx (ClassForm I At)} {Δ : BinTree (ClassForm I At)}
    (hk : K.hasKeep = true) (hd : evalBoolTree v Δ = true) :
    evalBoolStruct v (K.plugKeep Δ) = true := by
  induction K with
  | keep => simpa using hd
  | drop => simp at hk
  | leaf _ => simp at hk
  | node l r ihl ihr =>
    simp only [ContractCtx.hasKeep_node, Bool.or_eq_true] at hk
    simp only [ContractCtx.plugKeep_node, evalBoolStruct_merge, Bool.or_eq_true]
    rcases hk with hkl | hkr
    · exact Or.inl (ihl hkl)
    · exact Or.inr (ihr hkr)

private theorem evalBoolStruct_plugKeep_of_false (v : At → Bool)
    (K : ContractCtx (ClassForm I At)) {Δ : BinTree (ClassForm I At)}
    (hd : evalBoolTree v Δ = false) :
    evalBoolStruct v (K.plugKeep Δ) = evalBoolTree v (K.plugBothTree Δ) := by
  induction K with
  | keep => simp [hd]
  | drop => simp [hd]
  | leaf _ => simp
  | node l r ihl ihr => simp [ihl, ihr]

private theorem evalBoolStruct_plugKeep (v : At → Bool)
    {K : ContractCtx (ClassForm I At)} {Δ : BinTree (ClassForm I At)}
    (hk : K.hasKeep = true) (h : evalBoolTree v (K.plugBothTree Δ) = true) :
    evalBoolStruct v (K.plugKeep Δ) = true := by
  cases hd : evalBoolTree v Δ with
  | false => rwa [evalBoolStruct_plugKeep_of_false v K hd]
  | true => exact evalBoolStruct_plugKeep_of_hasKeep_of_true v hk hd

end BoolEval

section BoolSoundness

variable {I At : Type*} [Preorder I] {sig : SDML I}

private theorem evalBoolStruct_le_of_upsetClassical {i : I} (v : At → Bool)
    {Γ : BinTree (ClassForm I At)} {s : Struct (ClassForm I At)}
    (h : upsetClassical sig i Γ = some s) :
    evalBoolStruct v s = true → evalBoolTree v Γ = true := by
  induction Γ generalizing s with
  | leaf G =>
    rw [upsetClassical_leaf_eq_some_iff] at h
    obtain ⟨k, F, rfl, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := h <;> simp
  | node l r ihl ihr =>
    cases hl : upsetClassical sig i l with
    | none => simp [hl] at h
    | some s₁ =>
      cases hr : upsetClassical sig i r with
      | none => simp [hl, hr] at h
      | some s₂ =>
        have hs : Struct.merge s₁ s₂ = s := by simpa [hl, hr, Option.map₂] using h
        subst hs
        simp only [evalBoolStruct_merge, Bool.or_eq_true, evalBoolTree_node]
        rintro (h1 | h2)
        · exact Or.inl (ihl hl h1)
        · exact Or.inr (ihr hr h2)

private theorem evalBoolStruct_le_of_upsetClassicalStruct {i : I} (v : At → Bool)
    {Γ Γ' : Struct (ClassForm I At)} (h : upsetClassicalStruct sig i Γ = some Γ') :
    evalBoolStruct v Γ' = true → evalBoolStruct v Γ = true := by
  cases Γ with
  | none =>
    simp only [upsetClassicalStruct_none, Option.some.injEq] at h
    subst h; exact id
  | some t =>
    rw [upsetClassicalStruct_some] at h
    exact evalBoolStruct_le_of_upsetClassical v h

/-- Boolean truth-value soundness of full $\mathsf{CacLL}_\Sigma$ (including `cut`). -/
theorem CacLL.evalBool_sound {Γ : BinTree (ClassForm I At)} (h : CacLL sig Γ)
    (v : At → Bool) : evalBoolTree v Γ = true := by
  induction h with
  | init A =>
    simp only [evalBoolTree_node, evalBoolTree_leaf, ClassForm.evalBool_neg]
    cases A.evalBool v <;> rfl
  | one => rfl
  | top Θ =>
    simp [ClassForm.evalBool]
  | bot hΘ _ ih =>
    simp [evalBoolCtx_eq_of_fillStruct_none v hΘ, ih, ClassForm.evalBool]
  | parr Θ F G _ ih =>
    simpa [ClassForm.evalBool] using ih
  | tensor Γ Δ F G _ _ ih₁ ih₂ =>
    simp only [evalBoolTree_mergeRight, evalBoolTree_leaf] at ih₁ ih₂ ⊢
    simp only [evalBoolStruct_merge, ClassForm.evalBool]
    cases hΓ : evalBoolStruct v Γ <;> cases hΔ : evalBoolStruct v Δ <;>
      cases hF : F.evalBool v <;> cases hG : G.evalBool v <;>
      simp only [hΓ, hΔ, hF, hG, Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
        Bool.and_self] at ih₁ ih₂ ⊢
    · exact ih₁
    · exact ih₂
    · exact ih₁
  | oplus1 Θ F₁ F₂ _ ih =>
    simp only [evalBoolTree_fill, evalBoolTree_leaf, ClassForm.evalBool, Bool.or_eq_true] at ih ⊢
    rcases ih with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  | oplus2 Θ F₁ F₂ _ ih =>
    simp only [evalBoolTree_fill, evalBoolTree_leaf, ClassForm.evalBool, Bool.or_eq_true] at ih ⊢
    rcases ih with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  | amp Θ F₁ F₂ _ _ ih₁ ih₂ =>
    simp only [evalBoolTree_fill, evalBoolTree_leaf, ClassForm.evalBool] at ih₁ ih₂ ⊢
    cases hΘ : evalBoolCtx v Θ <;>
      cases h1 : F₁.evalBool v <;> cases h2 : F₂.evalBool v <;>
      simp only [hΘ, h1, h2, Bool.false_or, Bool.true_or, Bool.and_self] at ih₁ ih₂ ⊢
    · exact ih₁
    · exact ih₁
    · exact ih₂
  | exch _ ih =>
    simpa [Bool.or_comm] using ih
  | assoc1 _ ih =>
    simpa [Bool.or_assoc] using ih
  | assoc2 _ ih =>
    simpa [Bool.or_assoc] using ih
  | @cut Γ Δ Ξ A hm _ _ ih₁ ih₂ =>
    have hm' : evalBoolTree v Ξ = (evalBoolStruct v Γ || evalBoolStruct v Δ) := by
      have h0 := congrArg (evalBoolStruct v) hm
      simpa using h0.symm
    rw [hm']
    simp only [evalBoolTree_mergeRight, evalBoolTree_mergeLeft, evalBoolTree_leaf,
      ClassForm.evalBool_neg, Bool.or_eq_true] at ih₁ ih₂ ⊢
    rcases ih₁ with h1 | hA1
    · exact Or.inl h1
    · rcases ih₂ with hA2 | h2
      · simp [hA1] at hA2
      · exact Or.inr h2
  | prom hup _ ih =>
    simp only [evalBoolTree_mergeRight, evalBoolTree_leaf, ClassForm.evalBool,
      Bool.or_eq_true] at ih ⊢
    rcases ih with h1 | h2
    · exact Or.inl (evalBoolStruct_le_of_upsetClassicalStruct v hup h1)
    · exact Or.inr h2
  | der Θ i F _ ih =>
    simpa [ClassForm.evalBool] using ih
  | questA1 _ _ ih =>
    simpa [Bool.or_assoc] using ih
  | questA2 _ _ ih =>
    simpa [Bool.or_assoc] using ih
  | questE _ _ ih =>
    simpa [Bool.or_comm] using ih
  | questW _ hΘ _ ih =>
    simp [evalBoolCtx_eq_of_fillStruct_none v hΘ, ih]
  | questC hkeep _ hplug _ ih =>
    have hp := evalBoolStruct_plugKeep v hkeep ih
    rwa [hplug, evalBoolStruct_some] at hp

/-- Syntactic consistency of $\mathsf{CacLL}_\Sigma$: `⇒ ⊥` is unprovable. -/
theorem not_cacll_bot (sig : SDML I) : ¬ CacLL (At := At) sig (.leaf .bot) := by
  intro h
  have hs := h.evalBool_sound (fun _ => false)
  simp [ClassForm.evalBool] at hs

/-- Syntactic consistency of $\mathsf{CacLL}_\Sigma$: `⇒ 0` is unprovable. -/
theorem not_cacll_zero (sig : SDML I) : ¬ CacLL (At := At) sig (.leaf .zero) := by
  intro h
  have hs := h.evalBool_sound (fun _ => false)
  simp [ClassForm.evalBool] at hs

/-- No single atomic proposition `⇒ p` is provable in $\mathsf{CacLL}_\Sigma$. -/
theorem not_cacll_atom (sig : SDML I) (p : At) : ¬ CacLL sig (.leaf (.atom p)) := by
  intro h
  have hs := h.evalBool_sound (fun _ => false)
  simp [ClassForm.evalBool] at hs

end BoolSoundness

end Papers.arxiv_2307_03059
