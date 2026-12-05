module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v1,
   https://arxiv.org/abs/2301.02125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02125.IntuitionisticRelationalCalculi

import Mathlib.Tactic.FinCases

/-!
# Intuitionistic Relational Calculus $\mathrm{RJ}^+$ and Boundary Counterexamples

Formalizes the relational calculus $\mathrm{RJ}^+$ (Definition 6.19, Figure 14), its semantic
soundness, world-permutation equivariance, clean weakening, and simulation into $\mathrm{RJ}$
(forward direction of Proposition 6.20), together with Section 6.4 boundary counterexamples from
Alexander V. Gheorghiu and David J. Pym, *Defining Logical Systems via Algebraic Constraints on
Proofs* (`arXiv:2301.02125v1`).

## Main declarations

- Injectivity and disjointness of `iplFusionLang` meta-atoms: `propExpr_toFusionTerm_inj`,
  `propContext_toFusionTerm_inj`, `iplSatCtx_inj`, `iplSatForm_inj`, `iplAccAtom_ne_iplSatCtx`,
  `iplAccAtom_ne_iplSatForm`.
- Relational calculus $\mathrm{RJ}^+$: `RJPlusProves`, `RJPlusProves.equivPerm`,
  `RJPlusProves.sound_meta`, `RJPlusProves.sound_iplFrameSemantics`, `RJPlusProves.weaken_clean`,
  `RJPlusProves.to_rjProves`.
- Section 6.4 boundary counterexamples: `rjProves_pers_not_rjPlusProves`, `RJPlusLitFreshProves`,
  `rjPlusLitFresh_impR_unprovable_id`, `RJPlusLitUnrestrictedProves`,
  `rjPlusLitUnrestricted_impR_unsound`.

## Source correspondence

- `main.tex` (Section 6.4, Definition of $\mathrm{RJ}^+$,
  , and Proposition  forward simulation):
  `RJPlusProves`, `RJPlusProves.sound_meta`, `RJPlusProves.sound_iplFrameSemantics`,
  `RJPlusProves.equivPerm`, `RJPlusProves.weaken_clean`, `RJPlusProves.to_rjProves`.

## Formalization notes

- **Premise succedent of $\to_{\mathrm{R}}$ in Figure 14 (`arXiv:2301.02125v1`, Section 6.4,
  Figure 14 )**: Rule $\to_{\mathrm{R}}$ prints conclusion
  $\Pi \triangleright \Sigma, (x : \phi \to \psi)$ with premise
  $(y : \phi), \Pi[x \mapsto y] \triangleright (x : \psi)$ instead of $(y : \psi)$. With $y$ fresh
  ($y \neq x$), the intuitionistic tautology $\emptyset \triangleright (x : p \to p)$ is unprovable
  (`rjPlusLitFresh_impR_unprovable_id`); without freshness on $y$, choosing $y := z$ derives the
  unsound cross-world sequent $(z : p \to \bot) \triangleright (x : p \to \bot)$ for $x \neq z$
  (`rjPlusLitUnrestricted_impR_unsound`). Using $(y : \psi)$ in `RJPlusProves.impR` with
  `IsSatCleanAt x L₀` and $y$ fresh away from $x$ restores soundness and equivalence with
  $\mathrm{RJ}$.
- **Scope of Proposition  (`arXiv:2301.02125v1`, Section 6.4, lines
  2124–2126 and 2157)**: Because $\mathrm{RJ}^+$ omits the explicit `pers` rule of $\mathrm{RJ}$,
  the raw meta-sequent $(x R y), (x : p) \triangleright (y : p)$ ($x \neq y$) is provable in
  $\mathrm{RJ}$ yet unprovable in $\mathrm{RJ}^+$ (`rjProves_pers_not_rjPlusProves`); equivalence
  holds on world-labelled object sequents $(w : \Gamma) \triangleright (w : \Delta)$ as used in the
  Completeness Theorem (line 2157).
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v w u'
open FirstOrder FirstOrder.Language

/-! ### Injectivity and Disjointness of `iplFusionLang` Meta-Atoms -/

section MetaAtomInj
variable {A : Type u} {V : Type w}

private def fusionTermToExpr : (iplFusionLang A).Term V → PropExpr (iplBotAlphabet A)
  | .var _ => iplBot
  | .func (FusionFunc.frameFunc e) _ => Empty.elim e
  | .func (FusionFunc.atom p) _ => .atom p
  | .func (FusionFunc.op IPLBotOp.and) ts =>
      iplBotAnd (fusionTermToExpr (ts ⟨0, Nat.zero_lt_two⟩))
        (fusionTermToExpr (ts ⟨1, Nat.one_lt_two⟩))
  | .func (FusionFunc.op IPLBotOp.or) ts =>
      iplBotOr (fusionTermToExpr (ts ⟨0, Nat.zero_lt_two⟩))
        (fusionTermToExpr (ts ⟨1, Nat.one_lt_two⟩))
  | .func (FusionFunc.op IPLBotOp.imp) ts =>
      iplBotImp (fusionTermToExpr (ts ⟨0, Nat.zero_lt_two⟩))
        (fusionTermToExpr (ts ⟨1, Nat.one_lt_two⟩))
  | .func (FusionFunc.op IPLBotOp.bot) _ => iplBot
  | .func (FusionFunc.ctor _) _ => iplBot

private def fusionTermToCtx : (iplFusionLang A).Term V → PropContext (iplBotAlphabet A)
  | .var _ => .form iplBot
  | .func (FusionFunc.frameFunc e) _ => Empty.elim e
  | .func (FusionFunc.atom p) _ => .form (.atom p)
  | .func (FusionFunc.op IPLBotOp.and) ts =>
      .form (iplBotAnd (fusionTermToExpr (ts ⟨0, Nat.zero_lt_two⟩))
        (fusionTermToExpr (ts ⟨1, Nat.one_lt_two⟩)))
  | .func (FusionFunc.op IPLBotOp.or) ts =>
      .form (iplBotOr (fusionTermToExpr (ts ⟨0, Nat.zero_lt_two⟩))
        (fusionTermToExpr (ts ⟨1, Nat.one_lt_two⟩)))
  | .func (FusionFunc.op IPLBotOp.imp) ts =>
      .form (iplBotImp (fusionTermToExpr (ts ⟨0, Nat.zero_lt_two⟩))
        (fusionTermToExpr (ts ⟨1, Nat.one_lt_two⟩)))
  | .func (FusionFunc.op IPLBotOp.bot) _ => .form iplBot
  | .func (FusionFunc.ctor IPLBotCtor.comma) ts =>
      iplBotComma (fusionTermToCtx (ts ⟨0, Nat.zero_lt_two⟩))
        (fusionTermToCtx (ts ⟨1, Nat.one_lt_two⟩))
  | .func (FusionFunc.ctor IPLBotCtor.semi) ts =>
      iplBotSemi (fusionTermToCtx (ts ⟨0, Nat.zero_lt_two⟩))
        (fusionTermToCtx (ts ⟨1, Nat.one_lt_two⟩))

private theorem fusionTermToExpr_leftInv (φ : PropExpr (iplBotAlphabet A)) :
    fusionTermToExpr (φ.toFusionTerm (F := modalFrameLang) (α := V)) = φ := by
  induction φ with
  | atom _ => rfl
  | op o _ ih =>
      rw [PropExpr.toFusionTerm_op]
      cases o <;> simp only [fusionTermToExpr, ih]
      · exact congrArg (PropExpr.op (P := iplBotAlphabet A) .and)
          (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      · exact congrArg (PropExpr.op (P := iplBotAlphabet A) .or)
          (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      · exact congrArg (PropExpr.op (P := iplBotAlphabet A) .imp)
          (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      · exact congrArg (PropExpr.op (P := iplBotAlphabet A) .bot) (funext fun i ↦ Fin.elim0 i)

private theorem fusionTermToCtx_leftInv (Γ : PropContext (iplBotAlphabet A)) :
    fusionTermToCtx (Γ.toFusionTerm (F := modalFrameLang) (α := V)) = Γ := by
  induction Γ with
  | form φ =>
      rw [PropContext.toFusionTerm_form]
      have hφ := fusionTermToExpr_leftInv (V := V) φ
      cases φ with
      | atom p => exact congrArg PropContext.form hφ
      | op o args =>
          rw [PropExpr.toFusionTerm_op] at hφ ⊢
          cases o <;> exact congrArg PropContext.form hφ
  | ctor c _ ih =>
      rw [PropContext.toFusionTerm_ctor]
      cases c <;> simp only [fusionTermToCtx, ih]
      · exact congrArg (PropContext.ctor (P := iplBotAlphabet A) .comma)
          (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      · exact congrArg (PropContext.ctor (P := iplBotAlphabet A) .semi)
          (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

/-- Injectivity of `PropExpr.toFusionTerm` into `iplFusionLang A`. -/
theorem propExpr_toFusionTerm_inj {φ ψ : PropExpr (iplBotAlphabet A)}
    (h : φ.toFusionTerm (F := modalFrameLang) (α := V) = ψ.toFusionTerm) : φ = ψ := by
  rw [← fusionTermToExpr_leftInv (V := V) φ, ← fusionTermToExpr_leftInv (V := V) ψ, h]

/-- Injectivity of `PropContext.toFusionTerm` into `iplFusionLang A`. -/
theorem propContext_toFusionTerm_inj {Γ Δ : PropContext (iplBotAlphabet A)}
    (h : Γ.toFusionTerm (F := modalFrameLang) (α := V) = Δ.toFusionTerm) : Γ = Δ := by
  rw [← fusionTermToCtx_leftInv (V := V) Γ, ← fusionTermToCtx_leftInv (V := V) Δ, h]

private theorem relabel_inl_inj {L : FirstOrder.Language} {t₁ t₂ : L.Term V}
    (h : t₁.relabel (Sum.inl : V → V ⊕ Fin 0) = t₂.relabel Sum.inl) : t₁ = t₂ := by
  have h' := congrArg (Term.relabel (Sum.elim id Fin.elim0)) h
  simpa only [Term.relabel_relabel, Sum.elim_comp_inl, Term.relabel_id] using h'

private def satAtomArg (i : Fin 2) :
    MetaFormula (iplFusionLang A) V → Option ((iplFusionLang A).Term (V ⊕ Fin 0))
  | .atom FusionRel.sat ts => some (ts i)
  | _ => none

private def isAccMetaAtom : MetaFormula (iplFusionLang A) V → Bool
  | .atom (FusionRel.frameRel ModalFrameRel.acc) _ => true
  | _ => false

/-- Injectivity of `iplSatCtx` in both world variable and propositional context. -/
@[simp] theorem iplSatCtx_inj {x y : V} {Γ Δ : PropContext (iplBotAlphabet A)} :
    iplSatCtx x Γ = iplSatCtx y Δ ↔ x = y ∧ Γ = Δ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hΓ⟩ ↦ by rw [hx, hΓ]⟩
  have h0 : some ((Term.var x : (iplFusionLang A).Term V).relabel (Sum.inl : V → V ⊕ Fin 0)) =
      some ((Term.var y).relabel Sum.inl) := congrArg (satAtomArg 0) h
  have h1 : some ((Γ.toFusionTerm (F := modalFrameLang) (α := V)).relabel
        (Sum.inl : V → V ⊕ Fin 0)) =
      some ((Δ.toFusionTerm (F := modalFrameLang)).relabel Sum.inl) := congrArg (satAtomArg 1) h
  have hxy : (Term.var x : (iplFusionLang A).Term V) = Term.var y :=
    relabel_inl_inj (Option.some.inj h0)
  injection hxy with hxy'
  exact ⟨hxy', propContext_toFusionTerm_inj (relabel_inl_inj (Option.some.inj h1))⟩

/-- Injectivity of `iplSatForm` in both world variable and formula. -/
@[simp] theorem iplSatForm_inj {x y : V} {φ ψ : PropExpr (iplBotAlphabet A)} :
    iplSatForm x φ = iplSatForm y ψ ↔ x = y ∧ φ = ψ := by
  change iplSatCtx x (.form φ) = iplSatCtx y (.form ψ) ↔ x = y ∧ φ = ψ
  simp only [iplSatCtx_inj, PropContext.form.injEq]

/-- Accessibility meta-atoms `iplAccAtom u v` and satisfaction atoms `iplSatCtx x Γ` are
disjoint. -/
theorem iplAccAtom_ne_iplSatCtx (u v x : V) (Γ : PropContext (iplBotAlphabet A)) :
    iplAccAtom (A := A) u v ≠ iplSatCtx x Γ := fun h ↦ by
  have hb : isAccMetaAtom (iplAccAtom (A := A) u v) = isAccMetaAtom (iplSatCtx x Γ) :=
    congrArg isAccMetaAtom h
  exact Bool.noConfusion hb

/-- Accessibility meta-atoms `iplAccAtom u v` and formula atoms `iplSatForm x φ` are disjoint. -/
theorem iplAccAtom_ne_iplSatForm (u v x : V) (φ : PropExpr (iplBotAlphabet A)) :
    iplAccAtom (A := A) u v ≠ iplSatForm x φ :=
  iplAccAtom_ne_iplSatCtx u v x (.form φ)
end MetaAtomInj

/-! ### Relational Calculus $\mathrm{RJ}^+$ (Definition 6.19, Figure 14) -/

section RelationalCalculusRJPlus
variable {A : Type u} {V : Type w}

/-- Provability `L₀ ⊢_{RJ⁺} R₀` in the intuitionistic relational calculus `RJ⁺` with invertible
`,`_L and `;`_R context rules and succedent `(y : ψ)` in `→_R`. -/
inductive RJPlusProves :
    Multiset (MetaFormula (iplFusionLang A) V) →
      Multiset (MetaFormula (iplFusionLang A) V) → Prop
  /-- Left contraction `c`. -/
  | cont {Φ : MetaFormula (iplFusionLang A) V} {L₀ R₀} :
      RJPlusProves (Φ ::ₘ Φ ::ₘ L₀) R₀ → RJPlusProves (Φ ::ₘ L₀) R₀
  /-- Identity axiom `taut`. -/
  | taut (Φ : MetaFormula (iplFusionLang A) V) (L₀ R₀) : RJPlusProves (Φ ::ₘ L₀) (Φ ::ₘ R₀)
  /-- Meta-falsum axiom `⊥`. -/
  | bot (L₀ R₀) : RJPlusProves (.bot ::ₘ L₀) R₀
  /-- Reflexivity axiom `ref`: `L₀ ▷ R₀, x R x`. -/
  | ref (x : V) (L₀ R₀) : RJPlusProves L₀ (iplAccAtom x x ::ₘ R₀)
  /-- Conjunction-left `∧_L`. -/
  | andL (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJPlusProves (iplSatForm x φ ::ₘ iplSatForm x ψ ::ₘ L₀) R₀ →
      RJPlusProves (iplSatForm x (iplBotAnd φ ψ) ::ₘ L₀) R₀
  /-- Conjunction-right `∧_R`. -/
  | andR (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJPlusProves L₀ (iplSatForm x φ ::ₘ R₀) → RJPlusProves L₀ (iplSatForm x ψ ::ₘ R₀) →
      RJPlusProves L₀ (iplSatForm x (iplBotAnd φ ψ) ::ₘ R₀)
  /-- Disjunction-left `∨_L`. -/
  | orL (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJPlusProves (iplSatForm x φ ::ₘ L₀) R₀ → RJPlusProves (iplSatForm x ψ ::ₘ L₀) R₀ →
      RJPlusProves (iplSatForm x (iplBotOr φ ψ) ::ₘ L₀) R₀
  /-- Disjunction-right `∨_R`. -/
  | orR (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJPlusProves L₀ (iplSatForm x φ ::ₘ iplSatForm x ψ ::ₘ R₀) →
      RJPlusProves L₀ (iplSatForm x (iplBotOr φ ψ) ::ₘ R₀)
  /-- Implication-left `→_L` instantiated at world `x` via reflexivity. -/
  | impL (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJPlusProves L₀ (iplSatForm x φ ::ₘ R₀) →
      RJPlusProves (iplSatForm x ψ ::ₘ L₀) R₀ →
      RJPlusProves (iplSatForm x (iplBotImp φ ψ) ::ₘ L₀) R₀
  /-- Implication-right `→_R` substituting `[x ↦ y]` on context-clean antecedents with `y` either
  equal to `x` or fresh for `L₀`. -/
  | impR (x y : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      IsSatCleanAt x L₀ →
      (∀ χ ∈ L₀, y ∈ χ.freeVars → y = x) →
      RJPlusProves (iplSatForm y φ ::ₘ substWorldMultiset x y L₀) {iplSatForm y ψ} →
      RJPlusProves L₀ (iplSatForm x (iplBotImp φ ψ) ::ₘ R₀)
  /-- Object falsum-left `⊥_L`. -/
  | botL (x : V) {L₀ R₀} :
      RJPlusProves (.bot ::ₘ L₀) R₀ → RJPlusProves (iplSatForm x iplBot ::ₘ L₀) R₀
  /-- Object falsum-right `⊥_R`. -/
  | botR (x : V) {L₀ R₀} :
      RJPlusProves L₀ (.bot ::ₘ R₀) → RJPlusProves L₀ (iplSatForm x iplBot ::ₘ R₀)
  /-- Comma-left `,`_L. -/
  | commaL (x : V) (Γ Γ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJPlusProves (iplSatCtx x Γ ::ₘ iplSatCtx x Γ' ::ₘ L₀) R₀ →
      RJPlusProves (iplSatCtx x (iplBotComma Γ Γ') ::ₘ L₀) R₀
  /-- Inverse of invertible `,`_L. -/
  | commaLInv (x : V) (Γ Γ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJPlusProves (iplSatCtx x (iplBotComma Γ Γ') ::ₘ L₀) R₀ →
      RJPlusProves (iplSatCtx x Γ ::ₘ iplSatCtx x Γ' ::ₘ L₀) R₀
  /-- Semicolon-right `;`_R. -/
  | semiR (x : V) (Δ Δ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJPlusProves L₀ (iplSatCtx x Δ ::ₘ iplSatCtx x Δ' ::ₘ R₀) →
      RJPlusProves L₀ (iplSatCtx x (iplBotSemi Δ Δ') ::ₘ R₀)
  /-- Inverse of invertible `;`_R. -/
  | semiRInv (x : V) (Δ Δ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJPlusProves L₀ (iplSatCtx x (iplBotSemi Δ Δ') ::ₘ R₀) →
      RJPlusProves L₀ (iplSatCtx x Δ ::ₘ iplSatCtx x Δ' ::ₘ R₀)

private theorem map_relabel_substWorldMultiset (σ : Equiv.Perm V) (x y : V)
    (L₀ : Multiset (MetaFormula (iplFusionLang A) V)) :
    (substWorldMultiset x y L₀).map (BoundedMetaFormula.relabel σ) =
      substWorldMultiset (σ x) (σ y) (L₀.map (BoundedMetaFormula.relabel σ)) := by
  induction L₀ using Multiset.induction_on with
  | empty => rfl
  | cons χ L' ih =>
      simp only [substWorldMultiset_cons, Multiset.map_cons, ih,
        BoundedMetaFormula.relabel_relabel]
      congr 1; refine BoundedMetaFormula.relabel_congr_freeVars χ fun z _ ↦ ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · have hσ : σ z ≠ σ x := fun e ↦ hzx (σ.injective e)
        simp [substWorldMap_of_ne hzx, substWorldMap_of_ne hσ]

/-- Equivariance of `RJPlusProves` under world-variable permutations `Equiv.Perm V`. -/
theorem RJPlusProves.equivPerm {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)}
    (h : RJPlusProves L₀ R₀) (σ : Equiv.Perm V) :
    RJPlusProves (L₀.map (BoundedMetaFormula.relabel σ))
      (R₀.map (BoundedMetaFormula.relabel σ)) := by
  induction h generalizing σ with
  | cont _ ih => simpa using RJPlusProves.cont (by simpa using ih σ)
  | taut Φ _ _ => simpa using RJPlusProves.taut (Φ.relabel σ) _ _
  | bot _ _ => simpa using RJPlusProves.bot _ _
  | ref x L' R' =>
      simpa using RJPlusProves.ref (σ x) (L'.map (BoundedMetaFormula.relabel σ))
        (R'.map (BoundedMetaFormula.relabel σ))
  | andL x φ ψ _ ih => simpa using RJPlusProves.andL (σ x) φ ψ (by simpa using ih σ)
  | andR x φ ψ _ _ ih₁ ih₂ =>
      simpa using RJPlusProves.andR (σ x) φ ψ (by simpa using ih₁ σ) (by simpa using ih₂ σ)
  | orL x φ ψ _ _ ih₁ ih₂ =>
      simpa using RJPlusProves.orL (σ x) φ ψ (by simpa using ih₁ σ) (by simpa using ih₂ σ)
  | orR x φ ψ _ ih => simpa using RJPlusProves.orR (σ x) φ ψ (by simpa using ih σ)
  | impL x φ ψ _ _ ih₁ ih₂ =>
      simpa using RJPlusProves.impL (σ x) φ ψ (by simpa using ih₁ σ) (by simpa using ih₂ σ)
  | @impR x y φ ψ L' R' hclean hy _ ih =>
      have hclean' : IsSatCleanAt (σ x) (L'.map (BoundedMetaFormula.relabel σ)) := by
        intro χ' hχ' hσx
        rcases Multiset.mem_map.mp hχ' with ⟨χ, hχ, rfl⟩
        rw [BoundedMetaFormula.freeVars_relabel] at hσx
        rcases hσx with ⟨z, hz, heq⟩
        rcases hclean χ hχ (σ.injective heq ▸ hz) with ⟨Γ, rfl⟩
        exact ⟨Γ, by simp⟩
      have hy' : ∀ χ' ∈ L'.map (BoundedMetaFormula.relabel σ),
          σ y ∈ χ'.freeVars → σ y = σ x := by
        intro χ' hχ' hσy
        rcases Multiset.mem_map.mp hχ' with ⟨χ, hχ, rfl⟩
        rw [BoundedMetaFormula.freeVars_relabel] at hσy
        rcases hσy with ⟨z, hz, heq⟩
        exact congrArg σ (hy χ hχ (σ.injective heq ▸ hz))
      have hprem := ih σ
      simp only [Multiset.map_cons, Multiset.map_singleton, relabel_iplSatForm,
        map_relabel_substWorldMultiset] at hprem
      simpa using RJPlusProves.impR (σ x) (σ y) φ ψ hclean' hy' hprem
  | botL x _ ih => simpa using RJPlusProves.botL (σ x) (by simpa using ih σ)
  | botR x _ ih => simpa using RJPlusProves.botR (σ x) (by simpa using ih σ)
  | commaL x Γ₁ Γ₂ _ ih => simpa using RJPlusProves.commaL (σ x) Γ₁ Γ₂ (by simpa using ih σ)
  | commaLInv x Γ₁ Γ₂ _ ih => simpa using RJPlusProves.commaLInv (σ x) Γ₁ Γ₂ (by simpa using ih σ)
  | semiR x Δ₁ Δ₂ _ ih => simpa using RJPlusProves.semiR (σ x) Δ₁ Δ₂ (by simpa using ih σ)
  | semiRInv x Δ₁ Δ₂ _ ih => simpa using RJPlusProves.semiRInv (σ x) Δ₁ Δ₂ (by simpa using ih σ)

/-- Soundness of `RJPlusProves` with respect to classical meta-consequence modulo
`iplTheory A V`. -/
theorem RJPlusProves.sound_meta {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)}
    (h : RJPlusProves L₀ R₀) : MetaConsequence (iplTheory A V + L₀) R₀ := by
  rw [metaConsequence_def]; intro M _ _ v₀ hv₀
  have hΩ_all : ∀ v' : V → M, ∀ φ ∈ iplTheory A V, φ.Realize v' Fin.elim0 := fun v' φ hφ ↦
    (BoundedMetaFormula.realize_congr_freeVars φ
      (fun z hz ↦ False.elim (by rw [iplTheory_sentences φ hφ] at hz; exact hz)) Fin.elim0).mpr
      (hv₀ φ (Multiset.mem_add.mpr (Or.inl hφ)))
  have hmain : ∀ {L R : Multiset (MetaFormula (iplFusionLang A) V)},
      RJPlusProves L R → ∀ v' : V → M,
        (∀ χ ∈ L, χ.Realize v' Fin.elim0) → ∃ ψ ∈ R, ψ.Realize v' Fin.elim0 := by
    intro L R hd; induction hd with
    | cont _ ih =>
        exact fun v' hv' ↦ ih v' fun χ hχ ↦ hv' χ ((Multiset.mem_cons.mp hχ).elim
          (· ▸ Multiset.mem_cons_self _ _) id)
    | taut Φ _ _ =>
        exact fun v' hv' ↦ ⟨Φ, Multiset.mem_cons_self _ _, hv' Φ (Multiset.mem_cons_self _ _)⟩
    | bot _ _ => exact fun v' hv' ↦ False.elim (hv' .bot (Multiset.mem_cons_self _ _))
    | ref x _ _ =>
        exact fun v' _ ↦ ⟨iplAccAtom x x, Multiset.mem_cons_self _ _,
          (realize_iplAccAtom v' x x).mpr ((iplTheory_clauses_realize v' (hΩ_all v')).1 (v' x))⟩
    | andL x φ ψ _ ih =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.1 (v' x) φ ψ
        have hs := hc.mp ((realize_iplSatForm v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ ?_
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact (realize_iplSatForm v' x φ).mpr hs.1
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact (realize_iplSatForm v' x ψ).mpr hs.2
          · exact hv' χ (Multiset.mem_cons_of_mem hχ)
    | andR x φ ψ _ _ ih₁ ih₂ =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.1 (v' x) φ ψ
        rcases ih₁ v' hv' with ⟨χ, hχ, hs₁⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · rcases ih₂ v' hv' with ⟨η, hη, hs₂⟩
          rcases Multiset.mem_cons.mp hη with rfl | hη
          · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
              (hc.mpr ⟨(realize_iplSatForm v' x φ).mp hs₁, (realize_iplSatForm v' x ψ).mp hs₂⟩)⟩
          · exact ⟨η, Multiset.mem_cons_of_mem hη, hs₂⟩
        · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hs₁⟩
    | orL x φ ψ _ _ ih₁ ih₂ =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.1 (v' x) φ ψ
        rcases hc.mp ((realize_iplSatForm v' x _).mp (hv' _ (Multiset.mem_cons_self _ _))) with
          h1 | h2
        · exact ih₁ v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (· ▸ (realize_iplSatForm v' x φ).mpr h1) (fun h ↦ hv' χ (Multiset.mem_cons_of_mem h))
        · exact ih₂ v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (· ▸ (realize_iplSatForm v' x ψ).mpr h2) (fun h ↦ hv' χ (Multiset.mem_cons_of_mem h))
    | orR x φ ψ _ ih =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.1 (v' x) φ ψ
        rcases ih v' hv' with ⟨χ, hχ, hs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
            (hc.mpr (Or.inl ((realize_iplSatForm v' x φ).mp hs)))⟩
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
              (hc.mpr (Or.inr ((realize_iplSatForm v' x ψ).mp hs)))⟩
          · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hs⟩
    | @impL x φ ψ L' R' _ _ ih₁ ih₂ =>
        intro v' hv'; have clauses := iplTheory_clauses_realize v' (hΩ_all v')
        have hrefl := clauses.1 (v' x)
        have himp := (clauses.2.2.2.2.2.1 (v' x) φ ψ).mp
          ((realize_iplSatForm v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        have hv_tail : ∀ χ ∈ L', χ.Realize v' Fin.elim0 :=
          fun χ hχ ↦ hv' χ (Multiset.mem_cons_of_mem hχ)
        rcases ih₁ v' hv_tail with ⟨χ, hχ, hs₁⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · have hψ := himp (v' x) hrefl ((realize_iplSatForm v' x φ).mp hs₁)
          exact ih₂ v' fun ξ hξ ↦ (Multiset.mem_cons.mp hξ).elim
            (· ▸ (realize_iplSatForm v' x ψ).mpr hψ) (hv_tail ξ)
        · exact ⟨χ, hχ, hs₁⟩
    | @impR x y φ ψ L' R' hclean hy _ ih =>
        intro v' hv'; classical
        have clauses := iplTheory_clauses_realize v' (hΩ_all v')
        refine ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
          ((clauses.2.2.2.2.2.1 (v' x) φ ψ).mpr fun u hwu hφu ↦ ?_)⟩
        have hv_upd : ∀ χ' ∈ iplSatForm y φ ::ₘ substWorldMultiset x y L',
            χ'.Realize (Function.update v' y u) Fin.elim0 := fun χ' hχ' ↦ by
          rcases Multiset.mem_cons.mp hχ' with rfl | hχ'
          · rw [realize_iplSatForm, Function.update_self,
              iplFusion_closedExpr_realize_congr _ v' φ]; exact hφu
          · rcases Multiset.mem_map.mp hχ' with ⟨χ, hχ, rfl⟩
            by_cases hx : x ∈ χ.freeVars
            · rcases hclean χ hχ hx with ⟨Γ, rfl⟩
              rw [relabel_iplSatCtx, substWorldMap_self, realize_iplSatCtx, Function.update_self,
                iplFusion_closedTerm_realize_congr _ v' Γ]
              exact clauses.2.1 (v' x) u Γ hwu ((realize_iplSatCtx v' x Γ).mp (hv' _ hχ))
            · have hrel : χ.relabel (substWorldMap x y) = χ := by
                simpa only [BoundedMetaFormula.relabel_id] using
                  BoundedMetaFormula.relabel_congr_freeVars (f := substWorldMap x y) (g := id) χ
                    (fun z hz ↦ substWorldMap_of_ne fun (e : z = x) ↦ hx (e ▸ hz))
              rw [hrel]
              refine (BoundedMetaFormula.realize_congr_freeVars χ (fun z hz ↦ ?_) Fin.elim0).mpr
                (hv' χ hχ)
              exact Function.update_of_ne (fun (e : z = y) ↦ hx (hy χ hχ (e ▸ hz) ▸ e ▸ hz)) u v'
        rcases ih (Function.update v' y u) hv_upd with ⟨ξ, hξ, hs⟩
        rw [Multiset.mem_singleton] at hξ; subst hξ
        rw [realize_iplSatForm, Function.update_self,
          iplFusion_closedExpr_realize_congr _ v' ψ] at hs
        exact hs
    | botL x _ _ =>
        intro v' hv'; exact False.elim ((iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.1 (v' x)
          ((realize_iplSatForm v' x iplBot).mp (hv' _ (Multiset.mem_cons_self _ _))))
    | botR x _ ih =>
        intro v' hv'; rcases ih v' hv' with ⟨χ, hχ, hs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact False.elim hs
        · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hs⟩
    | commaL x Γ₁ Γ₂ _ ih =>
        intro v' hv'
        have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.2.2.1 (v' x) Γ₁ Γ₂
        have hs := hc.mp ((realize_iplSatCtx v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ ?_
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact (realize_iplSatCtx v' x Γ₁).mpr hs.1
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact (realize_iplSatCtx v' x Γ₂).mpr hs.2
          · exact hv' χ (Multiset.mem_cons_of_mem hχ)
    | commaLInv x Γ₁ Γ₂ _ ih =>
        intro v' hv'
        have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.2.2.1 (v' x) Γ₁ Γ₂
        have h1 := (realize_iplSatCtx v' x Γ₁).mp (hv' _ (Multiset.mem_cons_self _ _))
        have h2 := (realize_iplSatCtx v' x Γ₂).mp
          (hv' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
          (· ▸ (realize_iplSatCtx v' x _).mpr (hc.mpr ⟨h1, h2⟩))
          (fun h ↦ hv' χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
    | semiR x Δ₁ Δ₂ _ ih =>
        intro v' hv'
        have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.2.2.2 (v' x) Δ₁ Δ₂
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
        have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.2.2.2 (v' x) Δ₁ Δ₂
        rcases ih v' hv' with ⟨χ, hχ, hs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact (hc.mp ((realize_iplSatCtx v' x _).mp hs)).elim
            (fun h1 ↦ ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatCtx v' x Δ₁).mpr h1⟩)
            (fun h2 ↦ ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
              (realize_iplSatCtx v' x Δ₂).mpr h2⟩)
        · exact ⟨χ, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ), hs⟩
  exact hmain h v₀ fun χ hχ ↦ hv₀ χ (Multiset.mem_add.mpr (Or.inr hχ))

/-- Frame-semantic soundness of `RJPlusProves` on world-labelled context sequents. -/
theorem RJPlusProves.sound_iplFrameSemantics (w : V) {Γ Δ : PropContext (iplBotAlphabet A)}
    (h : RJPlusProves {iplSatCtx w Γ} {iplSatCtx w Δ}) :
    (iplFrameSemantics.{u, max u w} A).Valid Γ Δ :=
  ((iplTheory_defines_iplFrameSemantics A V).2 w Γ Δ).mp h.sound_meta

private theorem map_relabel_substWorld_eq_of_eqOn {f : V → V} {x y x' y' : V}
    {L : Multiset (MetaFormula (iplFusionLang A) V)}
    (hf : ∀ χ ∈ L, ∀ w ∈ χ.freeVars, f (substWorldMap x y w) = substWorldMap x' y' w) :
    (substWorldMultiset x y L).map (BoundedMetaFormula.relabel f) = substWorldMultiset x' y' L := by
  induction L using Multiset.induction_on with
  | empty => rfl
  | cons χ L' ih =>
      simp only [substWorldMultiset_cons, Multiset.map_cons, BoundedMetaFormula.relabel_relabel]
      have hhead : χ.relabel (f ∘ substWorldMap x y) = χ.relabel (substWorldMap x' y') :=
        BoundedMetaFormula.relabel_congr_freeVars (f := f ∘ substWorldMap x y)
          (g := substWorldMap x' y') χ (fun w hw ↦ hf χ (Multiset.mem_cons_self _ _) w hw)
      have htail := ih fun ξ hξ ↦ hf ξ (Multiset.mem_cons_of_mem hξ)
      exact congrArg₂ Multiset.cons hhead htail

/-- Admissibility of weakening in `RJPlusProves` when the added antecedent `L_ext` satisfies
`IsSatCleanAll` and `V` is infinite. -/
theorem RJPlusProves.weaken_clean [Infinite V]
    {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)}
    (h : RJPlusProves L₀ R₀) {L_ext : Multiset (MetaFormula (iplFusionLang A) V)}
    (hclean_ext : IsSatCleanAll L_ext) (R_ext : Multiset (MetaFormula (iplFusionLang A) V)) :
    RJPlusProves (L₀ + L_ext) (R₀ + R_ext) := by
  classical
  have hgen : ∀ (σ : Equiv.Perm V) {L_ext : Multiset (MetaFormula (iplFusionLang A) V)},
      IsSatCleanAll L_ext → ∀ (R_ext : Multiset (MetaFormula (iplFusionLang A) V)),
      RJPlusProves (L₀.map (BoundedMetaFormula.relabel σ) + L_ext)
        (R₀.map (BoundedMetaFormula.relabel σ) + R_ext) := by
    induction h with
    | cont _ ih =>
        intro σ _ hc R_ext; simpa using RJPlusProves.cont (by simpa using ih σ hc R_ext)
    | taut Φ _ _ => intro σ _ _ _; simpa using RJPlusProves.taut (Φ.relabel σ) _ _
    | bot _ _ => intro σ _ _ _; simpa using RJPlusProves.bot _ _
    | ref x _ _ => intro σ _ _ _; simpa using RJPlusProves.ref (σ x) _ _
    | andL x φ ψ _ ih =>
        intro σ _ hc R_ext; simpa using RJPlusProves.andL (σ x) φ ψ (by simpa using ih σ hc R_ext)
    | andR x φ ψ _ _ ih₁ ih₂ =>
        intro σ _ hc R_ext; simpa using RJPlusProves.andR (σ x) φ ψ
          (by simpa using ih₁ σ hc R_ext) (by simpa using ih₂ σ hc R_ext)
    | orL x φ ψ _ _ ih₁ ih₂ =>
        intro σ _ hc R_ext; simpa using RJPlusProves.orL (σ x) φ ψ
          (by simpa using ih₁ σ hc R_ext) (by simpa using ih₂ σ hc R_ext)
    | orR x φ ψ _ ih =>
        intro σ _ hc R_ext; simpa using RJPlusProves.orR (σ x) φ ψ (by simpa using ih σ hc R_ext)
    | impL x φ ψ _ _ ih₁ ih₂ =>
        intro σ _ hc R_ext; simpa using RJPlusProves.impL (σ x) φ ψ
          (by simpa using ih₁ σ hc R_ext) (by simpa using ih₂ σ hc R_ext)
    | @impR x y φ ψ L' R' hclean hy _ ih =>
        intro σ L_ext hc R_ext
        let avoid : Finset V :=
          insert (σ x) (insert (σ y)
            (sequentFreeVarsFinset (L'.map (BoundedMetaFormula.relabel σ) + L_ext) 0))
        obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset avoid
        have hy'_not_comb : ∀ χ' ∈ L'.map (BoundedMetaFormula.relabel σ) + L_ext,
            y' ∉ χ'.freeVars := fun χ' hχ' hz ↦ by
          have hm : y' ∈ sequentFreeVars (L'.map (BoundedMetaFormula.relabel σ) + L_ext) 0 :=
            mem_sequentFreeVars_iff.mpr (Or.inl ⟨χ', hχ', hz⟩)
          rw [← coe_sequentFreeVarsFinset] at hm
          exact hy' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
        have hclean_comb : IsSatCleanAt (σ x) (L'.map (BoundedMetaFormula.relabel σ) + L_ext) :=
          fun χ' hχ' hσx ↦ by
            rcases Multiset.mem_add.mp hχ' with h1 | h2
            · rcases Multiset.mem_map.mp h1 with ⟨χ, hχ, rfl⟩
              rw [BoundedMetaFormula.freeVars_relabel] at hσx
              rcases hσx with ⟨z, hz, heq⟩
              rcases hclean χ hχ (σ.injective heq ▸ hz) with ⟨Γ, rfl⟩
              exact ⟨Γ, by simp⟩
            · exact hc.at_world (σ x) χ' h2 hσx
        let σ' : Equiv.Perm V := σ.trans (Equiv.swap (σ y) y')
        have hσ'y : σ' y = y' := by simp [σ']
        have hsub_eq : (substWorldMultiset x y L').map (BoundedMetaFormula.relabel σ') =
            substWorldMultiset (σ x) y' (L'.map (BoundedMetaFormula.relabel σ)) := by
          have hstep : ∀ {M : Multiset (MetaFormula (iplFusionLang A) V)},
              (∀ χ ∈ M, ∀ w ∈ χ.freeVars, w = y → w = x) →
              (∀ χ ∈ M, ∀ w ∈ χ.freeVars, σ w ≠ y') →
              (substWorldMultiset x y M).map (BoundedMetaFormula.relabel σ') =
                substWorldMultiset (σ x) y' (M.map (BoundedMetaFormula.relabel σ)) := by
            intro M hM₁ hM₂; induction M using Multiset.induction_on with
            | empty => rfl
            | cons χ M' ihM =>
                simp only [substWorldMultiset_cons, Multiset.map_cons,
                  BoundedMetaFormula.relabel_relabel]
                have hhd : χ.relabel (⇑σ' ∘ substWorldMap x y) =
                    χ.relabel (substWorldMap (σ x) y' ∘ ⇑σ) :=
                  BoundedMetaFormula.relabel_congr_freeVars
                    (f := ⇑σ' ∘ substWorldMap x y) (g := substWorldMap (σ x) y' ∘ ⇑σ)
                    χ fun w hw ↦ by
                      by_cases hwx : w = x
                      · subst hwx; simp [hσ'y]
                      · have hσwx : σ w ≠ σ x := fun e ↦ hwx (σ.injective e)
                        have hwy : w ≠ y := fun e ↦ hwx (hM₁ χ (Multiset.mem_cons_self _ _) w hw e)
                        have hσwy : σ w ≠ σ y := fun e ↦ hwy (σ.injective e)
                        have hσwy' : σ w ≠ y' := hM₂ χ (Multiset.mem_cons_self _ _) w hw
                        simp [σ', substWorldMap_of_ne hwx, substWorldMap_of_ne hσwx,
                          Equiv.swap_apply_of_ne_of_ne hσwy hσwy']
                have htl := ihM (fun ξ hξ ↦ hM₁ ξ (Multiset.mem_cons_of_mem hξ))
                  (fun ξ hξ ↦ hM₂ ξ (Multiset.mem_cons_of_mem hξ))
                exact congrArg₂ Multiset.cons hhd htl
          exact hstep (fun χ hχ w hw e ↦ e.trans (hy χ hχ (e ▸ hw))) fun χ hχ w hw e ↦
            hy'_not_comb (χ.relabel σ)
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨χ, hχ, rfl⟩)))
              (by rw [BoundedMetaFormula.freeVars_relabel]; exact ⟨w, hw, e⟩)
        have hprem := ih σ' (hc.relabel (substWorldMap (σ x) y')) 0
        simp only [Multiset.map_cons, Multiset.map_singleton, relabel_iplSatForm, hσ'y, hsub_eq,
          Multiset.cons_add, Multiset.add_zero] at hprem
        change RJPlusProves
          (iplSatForm y' φ ::ₘ
            (substWorldMultiset (σ x) y' (L'.map (BoundedMetaFormula.relabel σ)) +
              substWorldMultiset (σ x) y' L_ext)) {iplSatForm y' ψ} at hprem
        have hprem' : RJPlusProves
            (iplSatForm y' φ ::ₘ substWorldMultiset (σ x) y'
              (L'.map (BoundedMetaFormula.relabel σ) + L_ext))
            {iplSatForm y' ψ} := by
          simpa only [substWorldMultiset_add] using hprem
        simpa only [Multiset.map_cons, relabel_iplSatForm, Multiset.cons_add] using
          RJPlusProves.impR (σ x) y' φ ψ hclean_comb
            (fun χ' hχ' hz ↦ False.elim (hy'_not_comb χ' hχ' hz)) hprem'
    | botL x _ ih =>
        intro σ _ hc R_ext; simpa using RJPlusProves.botL (σ x) (by simpa using ih σ hc R_ext)
    | botR x _ ih =>
        intro σ _ hc R_ext; simpa using RJPlusProves.botR (σ x) (by simpa using ih σ hc R_ext)
    | commaL x Γ₁ Γ₂ _ ih =>
        intro σ _ hc R_ext
        simpa using RJPlusProves.commaL (σ x) Γ₁ Γ₂ (by simpa using ih σ hc R_ext)
    | commaLInv x Γ₁ Γ₂ _ ih =>
        intro σ _ hc R_ext
        simpa using RJPlusProves.commaLInv (σ x) Γ₁ Γ₂ (by simpa using ih σ hc R_ext)
    | semiR x Δ₁ Δ₂ _ ih =>
        intro σ _ hc R_ext
        simpa using RJPlusProves.semiR (σ x) Δ₁ Δ₂ (by simpa using ih σ hc R_ext)
    | semiRInv x Δ₁ Δ₂ _ ih =>
        intro σ _ hc R_ext
        simpa using RJPlusProves.semiRInv (σ x) Δ₁ Δ₂ (by simpa using ih σ hc R_ext)
  simpa using hgen (.refl V) hclean_ext R_ext

private theorem rjProves_pers_substWorld (x y' : V)
    {L : Multiset (MetaFormula (iplFusionLang A) V)} (hclean : IsSatCleanAt x L) :
    ∀ {K R : Multiset (MetaFormula (iplFusionLang A) V)},
      RJProves (iplAccAtom x y' ::ₘ (L + substWorldMultiset x y' L + K)) R →
      RJProves (iplAccAtom x y' ::ₘ (L + K)) R := by
  induction L using Multiset.induction_on with
  | empty => intro K R h; simpa using h
  | cons χ L' ih =>
      intro K R h
      have hclean' : IsSatCleanAt x L' :=
        fun ξ hξ hx ↦ hclean ξ (Multiset.mem_cons_of_mem hξ) hx
      let χ_sub := χ.relabel (substWorldMap x y')
      have h_rearr : iplAccAtom x y' ::ₘ ((χ ::ₘ L') + substWorldMultiset x y' (χ ::ₘ L') + K) =
          iplAccAtom x y' ::ₘ (L' + substWorldMultiset x y' L' + (χ ::ₘ χ_sub ::ₘ K)) := by
        simp only [substWorldMultiset_cons, χ_sub, Multiset.cons_add, Multiset.add_cons, add_assoc]
        rw [Multiset.cons_inj_right, Multiset.cons_swap]
      have h1 := ih hclean' (K := χ ::ₘ χ_sub ::ₘ K) (h_rearr ▸ h)
      have h1' : RJProves (iplAccAtom x y' ::ₘ χ ::ₘ χ_sub ::ₘ (L' + K)) R := by
        have heq : L' + (χ ::ₘ χ_sub ::ₘ K) = χ ::ₘ χ_sub ::ₘ (L' + K) := by simp
        exact heq ▸ h1
      by_cases hx : x ∈ χ.freeVars
      · rcases hclean χ (Multiset.mem_cons_self _ _) hx with ⟨Γ, rfl⟩
        have hsub : χ_sub = iplSatCtx y' Γ := by simp [χ_sub]
        rw [hsub] at h1'
        simpa only [Multiset.cons_add] using RJProves.pers x y' Γ h1'
      · have hsub : χ_sub = χ := by
          simpa only [χ_sub, BoundedMetaFormula.relabel_id] using
            BoundedMetaFormula.relabel_congr_freeVars (f := substWorldMap x y') (g := id) χ
              (fun z hz ↦ substWorldMap_of_ne fun (e : z = x) ↦ hx (e ▸ hz))
        rw [hsub] at h1'
        have hswap₁ : iplAccAtom x y' ::ₘ χ ::ₘ χ ::ₘ (L' + K) =
            χ ::ₘ χ ::ₘ iplAccAtom x y' ::ₘ (L' + K) := by
          rw [Multiset.cons_swap, Multiset.cons_inj_right, Multiset.cons_swap]
        have hcont := RJProves.cont (hswap₁ ▸ h1')
        simpa only [Multiset.cons_swap, Multiset.cons_add] using hcont

/-- Forward simulation of `RJPlusProves` into `RJProves` over infinite world supplies. -/
theorem RJPlusProves.to_rjProves [Infinite V]
    {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)} (h : RJPlusProves L₀ R₀) :
    RJProves L₀ R₀ := by
  classical
  induction h with
  | cont _ ih => exact .cont ih
  | taut Φ L' R' => exact .taut Φ L' R'
  | bot L' R' => exact .bot L' R'
  | ref x L' R' => exact .ref x L' R'
  | andL x φ ψ _ ih => exact .andL x φ ψ ih
  | andR x φ ψ _ _ ih₁ ih₂ => exact .andR x φ ψ ih₁ ih₂
  | orL x φ ψ _ _ ih₁ ih₂ => exact .orL x φ ψ ih₁ ih₂
  | orR x φ ψ _ ih => exact .orR x φ ψ ih
  | impL x φ ψ _ _ ih₁ ih₂ => exact .impL x x φ ψ (.ref x _ _) ih₁ ih₂
  | @impR x y φ ψ L' R' hclean hy _ ih =>
      let avoid : Finset V := insert x (insert y (sequentFreeVarsFinset L' R'))
      obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset avoid
      have hy'_ne_x : y' ≠ x := fun e ↦ hy' (by simp [avoid, e])
      have hy'_not_seq : y' ∉ sequentFreeVars L' R' := by
        rw [← coe_sequentFreeVarsFinset]; intro hm
        exact hy' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      let σ : Equiv.Perm V := Equiv.swap y y'
      have h_perm := ih.equivPerm σ
      have hsub : (substWorldMultiset x y L').map (BoundedMetaFormula.relabel σ) =
          substWorldMultiset x y' L' := by
        refine map_relabel_substWorld_eq_of_eqOn fun χ hχ w hw ↦ ?_
        by_cases hwx : w = x
        · subst hwx; simp [σ]
        · have hwy : w ≠ y := fun e ↦ hwx (e.trans (hy χ hχ (e ▸ hw)))
          have hwy' : w ≠ y' := fun e ↦ hy'_not_seq
            (mem_sequentFreeVars_iff.mpr (Or.inl ⟨χ, hχ, e ▸ hw⟩))
          simp [σ, substWorldMap_of_ne hwx, Equiv.swap_apply_of_ne_of_ne hwy hwy']
      simp only [Multiset.map_cons, relabel_iplSatForm, hsub] at h_perm
      have h_perm' : RJProves (iplSatForm y' φ ::ₘ substWorldMultiset x y' L')
          {iplSatForm y' ψ} := by
        simpa [σ] using h_perm
      have hw := h_perm'.weaken (iplAccAtom x y' ::ₘ L') R'
      have hw' : RJProves
          (iplAccAtom x y' ::ₘ (L' + substWorldMultiset x y' L' + {iplSatForm y' φ}))
          (iplSatForm y' ψ ::ₘ R') := by
        have hL_eq : (iplSatForm y' φ ::ₘ substWorldMultiset x y' L') +
            (iplAccAtom x y' ::ₘ L') =
            iplAccAtom x y' ::ₘ (L' + substWorldMultiset x y' L' + {iplSatForm y' φ}) := by
          rw [← Multiset.cons_zero]
          simp only [Multiset.cons_add, Multiset.add_cons, Multiset.zero_add, add_comm,
            add_left_comm]
          rw [Multiset.cons_swap]
        have hR_eq : {iplSatForm y' ψ} + R' = iplSatForm y' ψ ::ₘ R' :=
          Multiset.singleton_add _ _
        exact hL_eq ▸ hR_eq ▸ hw
      have hpers := rjProves_pers_substWorld x y' hclean hw'
      have hpers' : RJProves (iplAccAtom x y' ::ₘ iplSatForm y' φ ::ₘ L')
          (iplSatForm y' ψ ::ₘ R') := by
        have h_eq : L' + {iplSatForm y' φ} = iplSatForm y' φ ::ₘ L' := by
          rw [add_comm, Multiset.singleton_add]
        exact h_eq ▸ hpers
      have hfresh : y' ∉ sequentFreeVars L' (iplSatForm x (iplBotImp φ ψ) ::ₘ R') := by
        intro hm; rw [mem_sequentFreeVars_iff] at hm
        rcases hm with ⟨χ, hχ, hz⟩ | ⟨χ, hχ, hz⟩
        · exact hy'_not_seq (mem_sequentFreeVars_iff.mpr (Or.inl ⟨χ, hχ, hz⟩))
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · rw [freeVars_iplSatForm, Set.mem_singleton_iff] at hz; exact hy'_ne_x hz
          · exact hy'_not_seq (mem_sequentFreeVars_iff.mpr (Or.inr ⟨χ, hχ, hz⟩))
      exact .impR x y' φ ψ hfresh hpers'
  | botL x _ ih => exact .botL x ih
  | botR x _ ih => exact .botR x ih
  | commaL x Γ₁ Γ₂ _ ih => exact .commaL x Γ₁ Γ₂ ih
  | commaLInv x Γ₁ Γ₂ _ ih => exact .commaLInv x Γ₁ Γ₂ ih
  | semiR x Δ₁ Δ₂ _ ih => exact .semiR x Δ₁ Δ₂ ih
  | semiRInv x Δ₁ Δ₂ _ ih => exact .semiRInv x Δ₁ Δ₂ ih
end RelationalCalculusRJPlus

/-! ### Section 6.4 Boundary Counterexamples and Formalization Notes Witnesses -/

section Counterexamples
variable {A : Type u} {V : Type w}

private def IsAtomOrAccLeft (x : V) (p : A) (χ : MetaFormula (iplFusionLang A) V) : Prop :=
  (∃ u v : V, χ = iplAccAtom u v) ∨
    ∃ Γ : PropContext (iplBotAlphabet A), χ = iplSatCtx x Γ ∧
      ∀ φ ∈ botContextFormulas Γ, φ = .atom p

private def IsAtomRight (y : V) (p : A) (χ : MetaFormula (iplFusionLang A) V) : Prop :=
  ∃ Δ : PropContext (iplBotAlphabet A), χ = iplSatCtx y Δ ∧
    ∀ ψ ∈ botContextFormulas Δ, ψ = .atom p

private theorem not_isAtomOrAccLeft_op {x z : V} {p : A} {o : IPLBotOp}
    {args : Fin ((iplBotAlphabet A).opArity o) → PropExpr (iplBotAlphabet A)}
    (h : IsAtomOrAccLeft x p (iplSatForm z (.op o args))) : False := by
  rcases h with ⟨u, v, heq⟩ | ⟨Γ, heq, hΓ⟩
  · exact iplAccAtom_ne_iplSatForm u v z _ heq.symm
  · rcases iplSatCtx_inj.mp heq with ⟨_, rfl⟩
    have ha := hΓ (.op o args) (by simp); nomatch ha

private theorem not_isAtomRight_op {y z : V} {p : A} {o : IPLBotOp}
    {args : Fin ((iplBotAlphabet A).opArity o) → PropExpr (iplBotAlphabet A)}
    (h : IsAtomRight y p (iplSatForm z (.op o args))) : False := by
  rcases h with ⟨Δ, heq, hΔ⟩
  rcases iplSatCtx_inj.mp heq with ⟨_, rfl⟩
  have ha := hΔ (.op o args) (by simp); nomatch ha

private theorem rjPlus_no_cross_world_atom {x y : V} (hxy : x ≠ y) (p : A)
    {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)} (h : RJPlusProves L₀ R₀) :
    ¬ ((∀ χ ∈ L₀, IsAtomOrAccLeft x p χ) ∧ ∀ χ ∈ R₀, IsAtomRight y p χ) := by
  induction h with
  | cont _ ih =>
      rintro ⟨hL, hR⟩
      exact ih ⟨fun χ hχ ↦ hL χ ((Multiset.mem_cons.mp hχ).elim
        (· ▸ Multiset.mem_cons_self _ _) id), hR⟩
  | taut Φ _ _ =>
      rintro ⟨hL, hR⟩
      rcases hR Φ (Multiset.mem_cons_self _ _) with ⟨Δ, rfl, _⟩
      rcases hL (iplSatCtx y Δ) (Multiset.mem_cons_self _ _) with ⟨u, v, heq⟩ | ⟨_, heq, _⟩
      · exact iplAccAtom_ne_iplSatCtx u v y Δ heq.symm
      · exact hxy (iplSatCtx_inj.mp heq).1.symm
  | bot _ _ =>
      rintro ⟨hL, _⟩
      rcases hL .bot (Multiset.mem_cons_self _ _) with ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> nomatch h
  | ref z _ _ =>
      rintro ⟨_, hR⟩
      rcases hR (iplAccAtom z z) (Multiset.mem_cons_self _ _) with ⟨Δ, heq, _⟩
      exact iplAccAtom_ne_iplSatCtx z z y Δ heq
  | andL _ _ _ _ _ =>
      rintro ⟨hL, _⟩; exact not_isAtomOrAccLeft_op (hL _ (Multiset.mem_cons_self _ _))
  | andR _ _ _ _ _ _ _ =>
      rintro ⟨_, hR⟩; exact not_isAtomRight_op (hR _ (Multiset.mem_cons_self _ _))
  | orL _ _ _ _ _ _ _ =>
      rintro ⟨hL, _⟩; exact not_isAtomOrAccLeft_op (hL _ (Multiset.mem_cons_self _ _))
  | orR _ _ _ _ _ => rintro ⟨_, hR⟩; exact not_isAtomRight_op (hR _ (Multiset.mem_cons_self _ _))
  | impL _ _ _ _ _ _ _ =>
      rintro ⟨hL, _⟩; exact not_isAtomOrAccLeft_op (hL _ (Multiset.mem_cons_self _ _))
  | impR _ _ _ _ _ _ _ _ =>
      rintro ⟨_, hR⟩; exact not_isAtomRight_op (hR _ (Multiset.mem_cons_self _ _))
  | botL _ _ _ => rintro ⟨hL, _⟩; exact not_isAtomOrAccLeft_op (hL _ (Multiset.mem_cons_self _ _))
  | botR _ _ _ => rintro ⟨_, hR⟩; exact not_isAtomRight_op (hR _ (Multiset.mem_cons_self _ _))
  | commaL z Γ₁ Γ₂ _ ih =>
      rintro ⟨hL, hR⟩
      rcases hL _ (Multiset.mem_cons_self _ _) with ⟨u, v, heq⟩ | ⟨Γ, heq, hΓ⟩
      · exact iplAccAtom_ne_iplSatCtx u v z _ heq.symm
      · rcases iplSatCtx_inj.mp heq with ⟨rfl, rfl⟩
        refine ih ⟨fun χ hχ ↦ ?_, hR⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact Or.inr ⟨Γ₁, rfl, fun φ hφ ↦ hΓ φ (by simp [hφ])⟩
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact Or.inr ⟨Γ₂, rfl, fun φ hφ ↦ hΓ φ (by simp [hφ])⟩
          · exact hL χ (Multiset.mem_cons_of_mem hχ)
  | commaLInv z Γ₁ Γ₂ _ ih =>
      rintro ⟨hL, hR⟩
      rcases hL _ (Multiset.mem_cons_self _ _) with ⟨u, v, heq⟩ | ⟨Γ, heq, h₁⟩
      · exact iplAccAtom_ne_iplSatCtx u v z _ heq.symm
      · rcases iplSatCtx_inj.mp heq with ⟨rfl, rfl⟩
        rcases hL _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) with
          ⟨u, v, heq₂⟩ | ⟨Γ', heq₂, h₂⟩
        · exact iplAccAtom_ne_iplSatCtx u v z _ heq₂.symm
        · rcases iplSatCtx_inj.mp heq₂ with ⟨_, rfl⟩
          refine ih ⟨fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (fun e ↦ Or.inr ⟨iplBotComma Γ₁ Γ₂, e,
              fun φ hφ ↦ (List.mem_append.mp hφ).elim (h₁ φ) (h₂ φ)⟩)
            (fun h ↦ hL χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))), hR⟩
  | semiR z Δ₁ Δ₂ _ ih =>
      rintro ⟨hL, hR⟩
      rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, hΔ⟩
      rcases iplSatCtx_inj.mp heq with ⟨rfl, rfl⟩
      refine ih ⟨hL, fun χ hχ ↦ ?_⟩
      rcases Multiset.mem_cons.mp hχ with rfl | hχ
      · exact ⟨Δ₁, rfl, fun ψ hψ ↦ hΔ ψ (by simp [hψ])⟩
      · rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact ⟨Δ₂, rfl, fun ψ hψ ↦ hΔ ψ (by simp [hψ])⟩
        · exact hR χ (Multiset.mem_cons_of_mem hχ)
  | semiRInv z Δ₁ Δ₂ _ ih =>
      rintro ⟨hL, hR⟩
      rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, h₁⟩
      rcases iplSatCtx_inj.mp heq with ⟨rfl, rfl⟩
      rcases hR _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) with ⟨Δ', heq₂, h₂⟩
      rcases iplSatCtx_inj.mp heq₂ with ⟨_, rfl⟩
      refine ih ⟨hL, fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
        (fun e ↦ ⟨iplBotSemi Δ₁ Δ₂, e,
          fun ψ hψ ↦ (List.mem_append.mp hψ).elim (h₁ ψ) (h₂ ψ)⟩)
        (fun h ↦ hR χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))⟩

/-- Single-world scope witness: for `x ≠ y`, the cross-world persistence sequent
`(x R y), (x : p) ▷ (y : p)` is provable in `RJProves` yet unprovable in `RJPlusProves`. -/
theorem rjProves_pers_not_rjPlusProves {x y : V} (hxy : x ≠ y) (p : A) :
    RJProves (iplAccAtom x y ::ₘ {iplSatForm x (.atom p)}) {iplSatForm y (.atom p)} ∧
      ¬ RJPlusProves (iplAccAtom x y ::ₘ {iplSatForm x (.atom p)}) {iplSatForm y (.atom p)} := by
  refine ⟨RJProves.pers x y (.form (.atom p)) ?_, fun hp ↦ rjPlus_no_cross_world_atom hxy p hp ?_⟩
  · have hswap : iplAccAtom x y ::ₘ iplSatCtx x (.form (.atom p)) ::ₘ
        iplSatCtx y (.form (.atom p)) ::ₘ 0 =
        iplSatForm y (.atom p) ::ₘ iplAccAtom x y ::ₘ {iplSatForm x (.atom p)} := by
      change iplAccAtom x y ::ₘ iplSatForm x (.atom p) ::ₘ iplSatForm y (.atom p) ::ₘ 0 =
        iplSatForm y (.atom p) ::ₘ iplAccAtom x y ::ₘ iplSatForm x (.atom p) ::ₘ 0
      rw [Multiset.cons_swap (iplSatForm y (.atom p)) (iplAccAtom x y),
        Multiset.cons_inj_right, Multiset.cons_swap]
    exact hswap ▸ RJProves.taut (iplSatForm y (.atom p)) _ 0
  · refine ⟨fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
    · rcases Multiset.mem_cons.mp hχ with rfl | hχ
      · exact Or.inl ⟨x, y, rfl⟩
      · exact Or.inr ⟨.form (.atom p), Multiset.mem_singleton.mp hχ, by simp⟩
    · exact ⟨.form (.atom p), Multiset.mem_singleton.mp hχ, by simp⟩

/-- Variant of `RJ⁺` whose `→_R` premise carries succedent `(x : ψ)` with fresh world variable `y`
(`y ≠ x` and `y` not free in `L₀`). -/
inductive RJPlusLitFreshProves :
    Multiset (MetaFormula (iplFusionLang A) V) →
      Multiset (MetaFormula (iplFusionLang A) V) → Prop
  | cont {Φ} {L₀ R₀} : RJPlusLitFreshProves (Φ ::ₘ Φ ::ₘ L₀) R₀ → RJPlusLitFreshProves (Φ ::ₘ L₀) R₀
  | taut (Φ L₀ R₀) : RJPlusLitFreshProves (Φ ::ₘ L₀) (Φ ::ₘ R₀)
  | bot (L₀ R₀) : RJPlusLitFreshProves (.bot ::ₘ L₀) R₀
  | ref (x : V) (L₀ R₀) : RJPlusLitFreshProves L₀ (iplAccAtom x x ::ₘ R₀)
  | andL (x : V) (φ ψ) {L₀ R₀} :
      RJPlusLitFreshProves (iplSatForm x φ ::ₘ iplSatForm x ψ ::ₘ L₀) R₀ →
      RJPlusLitFreshProves (iplSatForm x (iplBotAnd φ ψ) ::ₘ L₀) R₀
  | andR (x : V) (φ ψ) {L₀ R₀} :
      RJPlusLitFreshProves L₀ (iplSatForm x φ ::ₘ R₀) →
      RJPlusLitFreshProves L₀ (iplSatForm x ψ ::ₘ R₀) →
      RJPlusLitFreshProves L₀ (iplSatForm x (iplBotAnd φ ψ) ::ₘ R₀)
  | orL (x : V) (φ ψ) {L₀ R₀} :
      RJPlusLitFreshProves (iplSatForm x φ ::ₘ L₀) R₀ →
      RJPlusLitFreshProves (iplSatForm x ψ ::ₘ L₀) R₀ →
      RJPlusLitFreshProves (iplSatForm x (iplBotOr φ ψ) ::ₘ L₀) R₀
  | orR (x : V) (φ ψ) {L₀ R₀} :
      RJPlusLitFreshProves L₀ (iplSatForm x φ ::ₘ iplSatForm x ψ ::ₘ R₀) →
      RJPlusLitFreshProves L₀ (iplSatForm x (iplBotOr φ ψ) ::ₘ R₀)
  | impL (x : V) (φ ψ) {L₀ R₀} :
      RJPlusLitFreshProves L₀ (iplSatForm x φ ::ₘ R₀) →
      RJPlusLitFreshProves (iplSatForm x ψ ::ₘ L₀) R₀ →
      RJPlusLitFreshProves (iplSatForm x (iplBotImp φ ψ) ::ₘ L₀) R₀
  | impR (x y : V) (φ ψ) {L₀ R₀} :
      y ≠ x → (∀ χ ∈ L₀, y ∉ χ.freeVars) →
      RJPlusLitFreshProves (iplSatForm y φ ::ₘ substWorldMultiset x y L₀) {iplSatForm x ψ} →
      RJPlusLitFreshProves L₀ (iplSatForm x (iplBotImp φ ψ) ::ₘ R₀)
  | botL (x : V) {L₀ R₀} :
      RJPlusLitFreshProves (.bot ::ₘ L₀) R₀ → RJPlusLitFreshProves (iplSatForm x iplBot ::ₘ L₀) R₀
  | botR (x : V) {L₀ R₀} :
      RJPlusLitFreshProves L₀ (.bot ::ₘ R₀) → RJPlusLitFreshProves L₀ (iplSatForm x iplBot ::ₘ R₀)
  | commaL (x : V) (Γ Γ') {L₀ R₀} :
      RJPlusLitFreshProves (iplSatCtx x Γ ::ₘ iplSatCtx x Γ' ::ₘ L₀) R₀ →
      RJPlusLitFreshProves (iplSatCtx x (iplBotComma Γ Γ') ::ₘ L₀) R₀
  | commaLInv (x : V) (Γ Γ') {L₀ R₀} :
      RJPlusLitFreshProves (iplSatCtx x (iplBotComma Γ Γ') ::ₘ L₀) R₀ →
      RJPlusLitFreshProves (iplSatCtx x Γ ::ₘ iplSatCtx x Γ' ::ₘ L₀) R₀
  | semiR (x : V) (Δ Δ') {L₀ R₀} :
      RJPlusLitFreshProves L₀ (iplSatCtx x Δ ::ₘ iplSatCtx x Δ' ::ₘ R₀) →
      RJPlusLitFreshProves L₀ (iplSatCtx x (iplBotSemi Δ Δ') ::ₘ R₀)
  | semiRInv (x : V) (Δ Δ') {L₀ R₀} :
      RJPlusLitFreshProves L₀ (iplSatCtx x (iplBotSemi Δ Δ') ::ₘ R₀) →
      RJPlusLitFreshProves L₀ (iplSatCtx x Δ ::ₘ iplSatCtx x Δ' ::ₘ R₀)

private theorem rjPlusLitFresh_no_cross_world_atom {x y : V} (hxy : x ≠ y) (p : A)
    {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)} (h : RJPlusLitFreshProves L₀ R₀) :
    ¬ ((∀ χ ∈ L₀, IsAtomOrAccLeft x p χ) ∧ ∀ χ ∈ R₀, IsAtomRight y p χ) := by
  induction h with
  | cont _ ih =>
      rintro ⟨hL, hR⟩
      exact ih ⟨fun χ hχ ↦ hL χ ((Multiset.mem_cons.mp hχ).elim
        (· ▸ Multiset.mem_cons_self _ _) id), hR⟩
  | taut Φ _ _ =>
      rintro ⟨hL, hR⟩
      rcases hR Φ (Multiset.mem_cons_self _ _) with ⟨Δ, rfl, _⟩
      rcases hL _ (Multiset.mem_cons_self _ _) with ⟨u, v, heq⟩ | ⟨_, heq, _⟩
      · exact iplAccAtom_ne_iplSatCtx u v y Δ heq.symm
      · exact hxy (iplSatCtx_inj.mp heq).1.symm
  | bot _ _ =>
      rintro ⟨hL, _⟩
      rcases hL .bot (Multiset.mem_cons_self _ _) with ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> nomatch h
  | ref z _ _ =>
      rintro ⟨_, hR⟩
      rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, _⟩
      exact iplAccAtom_ne_iplSatCtx z z y Δ heq
  | andL _ _ _ _ _ =>
      rintro ⟨hL, _⟩; exact not_isAtomOrAccLeft_op (hL _ (Multiset.mem_cons_self _ _))
  | andR _ _ _ _ _ _ _ =>
      rintro ⟨_, hR⟩; exact not_isAtomRight_op (hR _ (Multiset.mem_cons_self _ _))
  | orL _ _ _ _ _ _ _ =>
      rintro ⟨hL, _⟩; exact not_isAtomOrAccLeft_op (hL _ (Multiset.mem_cons_self _ _))
  | orR _ _ _ _ _ => rintro ⟨_, hR⟩; exact not_isAtomRight_op (hR _ (Multiset.mem_cons_self _ _))
  | impL _ _ _ _ _ _ _ =>
      rintro ⟨hL, _⟩; exact not_isAtomOrAccLeft_op (hL _ (Multiset.mem_cons_self _ _))
  | impR _ _ _ _ _ _ _ _ =>
      rintro ⟨_, hR⟩; exact not_isAtomRight_op (hR _ (Multiset.mem_cons_self _ _))
  | botL _ _ _ => rintro ⟨hL, _⟩; exact not_isAtomOrAccLeft_op (hL _ (Multiset.mem_cons_self _ _))
  | botR _ _ _ => rintro ⟨_, hR⟩; exact not_isAtomRight_op (hR _ (Multiset.mem_cons_self _ _))
  | commaL z Γ₁ Γ₂ _ ih =>
      rintro ⟨hL, hR⟩
      rcases hL _ (Multiset.mem_cons_self _ _) with ⟨u, v, heq⟩ | ⟨Γ, heq, hΓ⟩
      · exact iplAccAtom_ne_iplSatCtx u v z _ heq.symm
      · rcases iplSatCtx_inj.mp heq with ⟨rfl, rfl⟩
        refine ih ⟨fun χ hχ ↦ ?_, hR⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact Or.inr ⟨Γ₁, rfl, fun φ hφ ↦ hΓ φ (by simp [hφ])⟩
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact Or.inr ⟨Γ₂, rfl, fun φ hφ ↦ hΓ φ (by simp [hφ])⟩
          · exact hL χ (Multiset.mem_cons_of_mem hχ)
  | commaLInv z Γ₁ Γ₂ _ ih =>
      rintro ⟨hL, hR⟩
      rcases hL _ (Multiset.mem_cons_self _ _) with ⟨u, v, heq⟩ | ⟨Γ, heq, h₁⟩
      · exact iplAccAtom_ne_iplSatCtx u v z _ heq.symm
      · rcases iplSatCtx_inj.mp heq with ⟨rfl, rfl⟩
        rcases hL _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) with
          ⟨u, v, heq₂⟩ | ⟨Γ', heq₂, h₂⟩
        · exact iplAccAtom_ne_iplSatCtx u v z _ heq₂.symm
        · rcases iplSatCtx_inj.mp heq₂ with ⟨_, rfl⟩
          refine ih ⟨fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (fun e ↦ Or.inr ⟨iplBotComma Γ₁ Γ₂, e,
              fun φ hφ ↦ (List.mem_append.mp hφ).elim (h₁ φ) (h₂ φ)⟩)
            (fun h ↦ hL χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))), hR⟩
  | semiR z Δ₁ Δ₂ _ ih =>
      rintro ⟨hL, hR⟩
      rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, hΔ⟩
      rcases iplSatCtx_inj.mp heq with ⟨rfl, rfl⟩
      refine ih ⟨hL, fun χ hχ ↦ ?_⟩
      rcases Multiset.mem_cons.mp hχ with rfl | hχ
      · exact ⟨Δ₁, rfl, fun ψ hψ ↦ hΔ ψ (by simp [hψ])⟩
      · rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact ⟨Δ₂, rfl, fun ψ hψ ↦ hΔ ψ (by simp [hψ])⟩
        · exact hR χ (Multiset.mem_cons_of_mem hχ)
  | semiRInv z Δ₁ Δ₂ _ ih =>
      rintro ⟨hL, hR⟩
      rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, h₁⟩
      rcases iplSatCtx_inj.mp heq with ⟨rfl, rfl⟩
      rcases hR _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) with ⟨Δ', heq₂, h₂⟩
      rcases iplSatCtx_inj.mp heq₂ with ⟨_, rfl⟩
      refine ih ⟨hL, fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
        (fun e ↦ ⟨iplBotSemi Δ₁ Δ₂, e,
          fun ψ hψ ↦ (List.mem_append.mp hψ).elim (h₁ ψ) (h₂ ψ)⟩)
        (fun h ↦ hR χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))⟩

/-- When `→_R` carries succedent `(x : ψ)` with fresh `y`, the intuitionistic tautology
`0 ▷ (x : p → p)` is unprovable (`RJPlusLitFreshProves`). -/
theorem rjPlusLitFresh_impR_unprovable_id (x : V) (p : A) :
    ¬ RJPlusLitFreshProves 0 {iplSatForm x (iplBotImp (.atom p) (.atom p))} := by
  have hgen : ∀ {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)},
      RJPlusLitFreshProves L₀ R₀ → L₀ = 0 →
      (∀ χ ∈ R₀, ∃ Δ, χ = iplSatCtx x Δ ∧
        ∀ ψ ∈ botContextFormulas Δ, ψ = iplBotImp (.atom p) (.atom p)) → False := by
    intro L₀ R₀ hd; induction hd with
    | cont _ _ | taut _ _ _ | bot _ _ | andL _ _ _ _ _ | orL _ _ _ _ _ _ _
    | impL _ _ _ _ _ _ _ | botL _ _ _ | commaL _ _ _ _ _ | commaLInv _ _ _ _ _ =>
        intro hL; exact absurd hL Multiset.cons_ne_zero
    | ref z _ _ =>
        intro _ hR
        rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, _⟩
        exact iplAccAtom_ne_iplSatCtx z z x Δ heq
    | andR z φ ψ _ _ _ _ =>
        intro _ hR
        rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, hΔ⟩
        rcases iplSatCtx_inj.mp heq with ⟨_, rfl⟩
        have ha := hΔ (iplBotAnd φ ψ) (by simp); nomatch ha
    | orR z φ ψ _ _ =>
        intro _ hR
        rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, hΔ⟩
        rcases iplSatCtx_inj.mp heq with ⟨_, rfl⟩
        have ha := hΔ (iplBotOr φ ψ) (by simp); nomatch ha
    | botR z _ _ =>
        intro _ hR
        rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, hΔ⟩
        rcases iplSatCtx_inj.mp heq with ⟨_, rfl⟩
        have ha := hΔ iplBot (by simp); nomatch ha
    | impR z y φ ψ hyx _ hp _ =>
        intro hL hR; subst hL
        rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, hΔ⟩
        rcases iplSatCtx_inj.mp heq with ⟨rfl, rfl⟩
        have ha := hΔ (iplBotImp φ ψ) (by simp)
        rcases iplBotImp_inj.mp ha with ⟨rfl, rfl⟩
        rw [substWorldMultiset_zero] at hp
        refine rjPlusLitFresh_no_cross_world_atom hyx p hp ⟨fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
        · exact Or.inr ⟨.form (.atom p), Multiset.mem_singleton.mp hχ, by simp⟩
        · exact ⟨.form (.atom p), Multiset.mem_singleton.mp hχ, by simp⟩
    | semiR z Δ₁ Δ₂ _ ih =>
        intro hL hR
        rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, hΔ⟩
        rcases iplSatCtx_inj.mp heq with ⟨rfl, rfl⟩
        refine ih hL fun χ hχ ↦ ?_
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact ⟨Δ₁, rfl, fun ψ hψ ↦ hΔ ψ (by simp [hψ])⟩
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact ⟨Δ₂, rfl, fun ψ hψ ↦ hΔ ψ (by simp [hψ])⟩
          · exact hR χ (Multiset.mem_cons_of_mem hχ)
    | semiRInv z Δ₁ Δ₂ _ ih =>
        intro hL hR
        rcases hR _ (Multiset.mem_cons_self _ _) with ⟨Δ, heq, h₁⟩
        rcases iplSatCtx_inj.mp heq with ⟨rfl, rfl⟩
        rcases hR _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) with ⟨Δ', heq₂, h₂⟩
        rcases iplSatCtx_inj.mp heq₂ with ⟨_, rfl⟩
        refine ih hL fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
          (fun e ↦ ⟨iplBotSemi Δ₁ Δ₂, e,
            fun ψ hψ ↦ (List.mem_append.mp hψ).elim (h₁ ψ) (h₂ ψ)⟩)
          (fun h ↦ hR χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
  exact fun h ↦ hgen h rfl fun χ hχ ↦ ⟨.form _, Multiset.mem_singleton.mp hχ, by simp⟩

/-- Variant of `RJ⁺` whose `→_R` premise carries succedent `(x : ψ)` with unrestricted world
variable `y`. -/
inductive RJPlusLitUnrestrictedProves :
    Multiset (MetaFormula (iplFusionLang A) V) →
      Multiset (MetaFormula (iplFusionLang A) V) → Prop
  | taut (Φ L₀ R₀) : RJPlusLitUnrestrictedProves (Φ ::ₘ L₀) (Φ ::ₘ R₀)
  | bot (L₀ R₀) : RJPlusLitUnrestrictedProves (.bot ::ₘ L₀) R₀
  | impL (x : V) (φ ψ) {L₀ R₀} :
      RJPlusLitUnrestrictedProves L₀ (iplSatForm x φ ::ₘ R₀) →
      RJPlusLitUnrestrictedProves (iplSatForm x ψ ::ₘ L₀) R₀ →
      RJPlusLitUnrestrictedProves (iplSatForm x (iplBotImp φ ψ) ::ₘ L₀) R₀
  | impR (x y : V) (φ ψ) {L₀ R₀} :
      RJPlusLitUnrestrictedProves (iplSatForm y φ ::ₘ substWorldMultiset x y L₀) {iplSatForm x ψ} →
      RJPlusLitUnrestrictedProves L₀ (iplSatForm x (iplBotImp φ ψ) ::ₘ R₀)
  | botL (x : V) {L₀ R₀} :
      RJPlusLitUnrestrictedProves (.bot ::ₘ L₀) R₀ →
      RJPlusLitUnrestrictedProves (iplSatForm x iplBot ::ₘ L₀) R₀

@[reducible]
private def singleWorldPreModel (b : Prop) :
    PreModel.{u, 0, 0, max u w} [2] (iplBotAlphabet A) where
  frame :=
    { World := PUnit.{max u w + 1}
      rel := fun ⟨0, _⟩ ↦ Set.univ }
  assign _ := { u : PUnit.{max u w + 1} | b ∧ u = u }

private theorem singleWorldPreModel_isIntuitionisticModel (b : Prop) :
    IsIntuitionisticModel (singleWorldPreModel.{u, w} (A := A) b) :=
  IsKripkeIntuitionisticModel.to_isIntuitionisticModel
    ⟨fun _ ↦ (trivial : True), fun _ _ _ _ _ ↦ (trivial : True), fun _ _ _ _ h ↦ ⟨h.1, rfl⟩⟩

/-- Without freshness on `y`, `→_R` with succedent `(x : ψ)` derives the cross-world sequent
`(z : p → ⊥) ▷ (x : p → ⊥)` (`y := z`), which fails classical meta-consequence modulo
`iplTheory A V` whenever `x ≠ z`. -/
theorem rjPlusLitUnrestricted_impR_unsound {x z : V} (hxz : x ≠ z) (p : A) :
    RJPlusLitUnrestrictedProves {iplSatForm z (iplBotImp (.atom p) iplBot)}
        {iplSatForm x (iplBotImp (.atom p) iplBot)} ∧
      ¬ MetaConsequence (iplTheory A V + {iplSatForm z (iplBotImp (.atom p) iplBot)})
        {iplSatForm x (iplBotImp (.atom p) iplBot)} := by
  let negP := iplBotImp (.atom p) iplBot
  refine ⟨?_, ?_⟩
  · refine RJPlusLitUnrestrictedProves.impR x z (.atom p) iplBot ?_
    have hsub : substWorldMultiset x z {iplSatForm z negP} = {iplSatForm z negP} := by
      rw [← Multiset.cons_zero, substWorldMultiset_cons, substWorldMultiset_zero,
        relabel_iplSatForm, substWorldMap_of_ne hxz.symm, Multiset.cons_zero]
    rw [hsub]
    change RJPlusLitUnrestrictedProves (iplSatForm z (.atom p) ::ₘ iplSatForm z negP ::ₘ 0)
      {iplSatForm x iplBot}
    rw [Multiset.cons_swap]
    refine RJPlusLitUnrestrictedProves.impL z (.atom p) iplBot ?_ ?_
    · exact RJPlusLitUnrestrictedProves.taut (iplSatForm z (.atom p)) 0 _
    · exact RJPlusLitUnrestrictedProves.botL z (RJPlusLitUnrestrictedProves.bot _ _)
  · intro hmc
    have hwl_z : ∀ φ ∈ ({iplSatForm z negP} : Multiset _), IsWorldLabelledFormula φ := by
      intro φ hφ; rw [Multiset.mem_singleton.mp hφ]
      exact .sat z _ (termVars_propContext_toFusionTerm _)
    have hwl_x : ∀ φ ∈ ({iplSatForm x negP} : Multiset _), IsWorldLabelledFormula φ := by
      intro φ hφ; rw [Multiset.mem_singleton.mp hφ]
      exact .sat x _ (termVars_propContext_toFusionTerm _)
    have hind : AreWorldIndependent ({iplSatForm z negP} : Multiset _) 0
        0 ({iplSatForm x negP} : Multiset _) := by
      rw [areWorldIndependent_def]
      refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
      rw [mem_sequentFreeVars_iff] at hu₁ hu₂
      rcases hu₁ with ⟨χ, hχ, hzu⟩ | ⟨_, hχ, _⟩
      · rw [Multiset.mem_singleton.mp hχ, freeVars_iplSatForm, Set.mem_singleton_iff] at hzu
        rcases hu₂ with ⟨_, h₂, _⟩ | ⟨η, hη, hxu⟩
        · exact Multiset.notMem_zero _ h₂
        · rw [Multiset.mem_singleton.mp hη, freeVars_iplSatForm, Set.mem_singleton_iff] at hxu
          exact hxz (hxu.symm.trans hzu)
      · exact Multiset.notMem_zero _ hχ
    have hmc' : MetaConsequence (iplTheory A V + {iplSatForm z negP} + 0)
        (0 + {iplSatForm x negP}) := by simpa using hmc
    rcases iplTheory_worldIndependence hwl_z (fun _ h ↦ False.elim (Multiset.notMem_zero _ h))
        (fun _ h ↦ False.elim (Multiset.notMem_zero _ h)) hwl_x hind hmc' with h₁ | h₂
    · have h₁' : MetaConsequence (iplTheory A V + {iplSatForm z negP}) {iplSatForm z iplBot} := by
        rw [metaConsequence_def] at h₁ ⊢
        intro M _ _ v hv
        rcases h₁ M v hv with ⟨ψ, hψ, _⟩
        exact False.elim (Multiset.notMem_zero _ hψ)
      have hval := ((iplTheory_defines_iplFrameSemantics A V).2 z (.form negP) (.form iplBot)).mp
        h₁'
      have hsat_neg : iplContextSat (singleWorldPreModel.{u, w} (A := A) False)
          PUnit.unit (.form negP) := by
        rw [iplContextSat_form, iplExprSat_imp]
        intro _ _ hp; rw [iplExprSat_atom] at hp; exact False.elim hp.1
      have hf := (iplFrameSemantics_valid_iff (.form negP) (.form iplBot)).mp hval
        (singleWorldPreModel.{u, w} (A := A) False)
        (singleWorldPreModel_isIntuitionisticModel.{u, w} False) PUnit.unit hsat_neg
      rwa [iplContextSat_form, iplExprSat_bot] at hf
    · have h₂' : MetaConsequence (iplTheory A V + {iplSatForm x iplBotTop})
          {iplSatForm x negP} := by
        rw [metaConsequence_def] at h₂ ⊢
        intro M _ _ v hv
        exact h₂ M v fun χ hχ ↦ by
          rw [Multiset.add_zero] at hχ
          exact hv χ (Multiset.mem_add.mpr (Or.inl hχ))
      have hval := ((iplTheory_defines_iplFrameSemantics A V).2 x (.form iplBotTop)
        (.form negP)).mp h₂'
      have hsat_top : iplContextSat (singleWorldPreModel.{u, w} (A := A) True)
          PUnit.unit (.form iplBotTop) := by simp
      have hf := (iplFrameSemantics_valid_iff (.form iplBotTop) (.form negP)).mp hval
        (singleWorldPreModel.{u, w} (A := A) True)
        (singleWorldPreModel_isIntuitionisticModel.{u, w} True) PUnit.unit hsat_top
      rw [iplContextSat_form, iplExprSat_imp] at hf
      have hbot := hf PUnit.unit (trivial : True) (by rw [iplExprSat_atom]; exact ⟨trivial, rfl⟩)
      rwa [iplExprSat_bot] at hbot
end Counterexamples

end Papers.arxiv_2301_02125
