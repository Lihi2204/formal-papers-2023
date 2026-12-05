module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Pym, Eike Ritter, Edmund Robinson,
   "Categorical Proof-Theoretic Semantics", arXiv:2302.09031, https://arxiv.org/abs/2302.09031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09031.WorldCategory
public import Papers.arxiv_2302_09031.ConsequenceRelations
public import PaperLib.CategoryTheory.Sites.HeytingSieve.Basic
public import PaperLib.CategoryTheory.Sites.HeytingSieve.LawvereTierney
public import PaperLib.CategoryTheory.Sites.SubsheafLattice.Basic
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import Mathlib.Order.Nucleus
public import Mathlib.Order.Sublocale

import Mathlib.CategoryTheory.Sites.Sheaf
import Papers.arxiv_2302_09031.AlgebraicEquivalence
import Papers.arxiv_2302_09031.LogicalMetatheory

/-!
# Validity Sublocales, Continuation Nucleus, and Grothendieck Sheaves

Formalization of the validity-based sublocale and sheaf model from Section 4 (lines 1430–1592) of
Pym, Ritter, and Robinson, *Categorical Proof-Theoretic Semantics* (`arXiv:2302.09031`), under
standard Lean axioms:

1. **Validity-based semantics `vsem`** (L1433–1445):
   - `vsem φ : Subfunctor (terminalPresheaf (BaseCtx A))` equating all proofs in `(semObj φ).obj w`,
     with `vsem_and`, `vsem_imp_le`, `vsem_var_imp_var`, `vsem_imp_obj_eq` (at worlds with spare
     flattening atoms `Infinite ↑(baseAtoms w.base)ᶜ`), and correspondence with `BValid` /
     `BConseq` plus a counterexample at non-empty contexts `w = ⟨∅, [p]⟩`.
2. **Continuation nucleus `K`, sublocale `Ω_K`, and sublocale model** (`\label{{def:nucleusK}}`,
   `\label{{lemma:K-is-nucleus}}`, `\label{{lemma:sublocale-interpretation}}`, L1447–1510):
   - `nucleusKOp`, presheaf isomorphism `nucleusKPresheafIso`, bundled `nucleusK : Nucleus _`,
     `IsKClosed`, `sublocaleK`, and `OmegaK`, with all seven properties of
     `\label{{lemma:sublocale-interpretation}}` and exact equivalence between `OmegaK` evaluation
     and Sandqvist validity `BValid`.
3. **Lawvere–Tierney internalization and 2-atom non-sheaf counterexample** (L1512–1556):
   - `sieveOfVsem`, `universalClosureK`, `lawvereTierneyK`, `grothendieckTopologyK`, exact
     equivalence `isClosed_grothendieckTopologyK_iff` and order isomorphism
     `subobjectTerminalSheafKOrderIsoOmegaK` identifying `Sh_k`-subobjects of `1` with `OmegaK`.
   - Proof that `semAtom p` is never a `grothendieckTopologyK`-sheaf
     (`not_isSheaf_grothendieckTopologyK_semAtom`), instantiated on `Bool`, together with the
     explicit 2-atom bases of L1542–1555 exhibiting incompatible atomic derivations.

## Main declarations

- `terminalUnit`, `vsem`, `vsem_obj_eq_univ_iff`, `vsem_and`, `vsem_imp_le`, `vsem_var_imp_var`,
  `vsem_obj_eq_univ_iff_bConseq`, `vsem_empty_ctx_eq_univ_iff_bValid`, `vsem_imp_obj_eq`,
  `vsem_var_singleton_ctx_eq_univ_and_not_bValid`: validity-based semantics.
- `nucleusKOp`, `nucleusKPresheafIso`, `nucleusK`, `le_nucleusKOp`, `nucleusKOp_idem`,
  `nucleusKOp_inf`, `IsKClosed`, `sublocaleK`, `OmegaK`, `isKClosed_vsem_var`, `isKClosed_top`,
  `IsKClosed.inf`, `IsKClosed.himp`, `isKClosed_sInf`, `isKClosed_iInf`,
  `isLeast_isKClosed_sandqvistJoin`, `coe_omegaK_sup`, `omegaK_isCompleteHeytingAlgebra`,
  `omegaKAtom`, `mem_omegaKEval_iff_bConseq`, `mem_omegaKEval_empty_ctx_iff_bValid`: sublocale
  model `OmegaK A`.
- `sieveOfVsem`, `sieveNucleusK`, `universalClosureK`, `lawvereTierneyK`, `grothendieckTopologyK`,
  `sheafify_grothendieckTopologyK_eq_nucleusKOp`, `isClosed_grothendieckTopologyK_iff`,
  `terminalSheafK`, `subobjectTerminalSheafKOrderIsoOmegaK`,
  `not_isSheaf_grothendieckTopologyK_semAtom`, `twoAtomBase1`, `twoAtomBase2`, `twoAtomBase3`,
  `twoAtomBases_distinct_proofs_and_no_common_proof`: sheaf model and non-sheaf counterexample.

## Formalization Notes

- Lemma L1438(4) (L1443): states `\vsem{{\phi}} w = \{{*\}}` iff `w \Vdash \phi` in the sense of
  Sandqvist (`\label{{def:validity-in-a-base}}`). Because worlds `w = (B, P)` in `BaseCtx A` also
  carry an atomic context `P`, `vsem_var_singleton_ctx_eq_univ_and_not_bValid` shows that at
  `w = ⟨∅, [p]⟩`, `(vsem (.var p)).obj (op w) = Set.univ` whereas `¬ BValid ∅ (.var p)`. At empty
  context `w = ⟨B, []⟩` (and for general `w = ⟨B, P⟩` via `BConseq B {{θ | ∃ a ∈ P, θ = .var a}} φ`)
  under the standing spare-atoms condition `Infinite ↑(baseAtoms B)ᶜ` of L859–861,
  `vsem_empty_ctx_eq_univ_iff_bValid` and `vsem_obj_eq_univ_iff_bConseq` establish the equivalence.
-/

public section

namespace Papers.arxiv_2302_09031

open CategoryTheory MonoidalCategory Opposite

universe u v

/-! ### Validity-Based Semantics `vsem` (L1433–1445) -/

section ValiditySemantics

variable {A : Type u}

/-- Canonical section of `terminalPresheaf (BaseCtx A)` at `w`. -/
abbrev terminalUnit (w : (BaseCtx A)ᵒᵖ) : (terminalPresheaf (BaseCtx A)).obj w :=
  PUnit.unit

/-- Validity-based semantics `\vsem{\phi}` as a subfunctor of `1` (`terminalPresheaf (BaseCtx A)`),
equating all elements of `(semObj φ).obj w` (L1433–1436, Lemma L1438(1)). -/
def vsem (φ : IntFormula A) : Subfunctor (terminalPresheaf (BaseCtx A)) where
  obj w := { _u : (terminalPresheaf (BaseCtx A)).obj w | Nonempty ((semObj φ).obj w) }
  map f _ hx := by obtain ⟨x⟩ := hx; exact ⟨(semObj φ).map f x⟩

lemma vsem_def (φ : IntFormula A) :
    (vsem φ).obj = fun w ↦
      { _u : (terminalPresheaf (BaseCtx A)).obj w | Nonempty ((semObj φ).obj w) } := by
  rfl

@[simp, grind =]
lemma mem_vsem_obj_iff {φ : IntFormula A} {w : (BaseCtx A)ᵒᵖ}
    {u : (terminalPresheaf (BaseCtx A)).obj w} :
    u ∈ (vsem φ).obj w ↔ Nonempty ((semObj φ).obj w) := by
  rfl

/-- Characterization of `(vsem φ).obj w = Set.univ` by nonemptiness of `(semObj φ).obj w`. -/
theorem vsem_obj_eq_univ_iff {φ : IntFormula A} {w : (BaseCtx A)ᵒᵖ} :
    (vsem φ).obj w = Set.univ ↔ Nonempty ((semObj φ).obj w) := by
  refine ⟨fun h ↦ ?_, fun hx ↦ Set.eq_univ_of_forall fun _ ↦ mem_vsem_obj_iff.mpr hx⟩
  have hu : terminalUnit w ∈ (vsem φ).obj w := by rw [h]; trivial
  exact mem_vsem_obj_iff.mp hu

/-- Lemma L1438(2) (L1441): `\vsem{\phi \wedge \psi} = \vsem{\phi} \sqcap \vsem{\psi}`. -/
@[simp]
theorem vsem_and (φ ψ : IntFormula A) : vsem (φ.and ψ) = vsem φ ⊓ vsem ψ := by
  ext w u
  simp only [Subfunctor.min_obj, Set.mem_inter_iff, mem_vsem_obj_iff, semObj_and]
  exact ⟨fun ⟨⟨x, y⟩⟩ ↦ ⟨⟨x⟩, ⟨y⟩⟩, fun ⟨⟨x⟩, ⟨y⟩⟩ ↦ ⟨⟨x, y⟩⟩⟩

/-- Forward inclusion `\vsem{\phi \supset \psi} \le \vsem{\phi} \Rightarrow \vsem{\psi}` holds
unconditionally for all formulas `φ, ψ` and all atom types `A` (Lemma L1438(3)). -/
theorem vsem_imp_le (φ ψ : IntFormula A) : vsem (φ.imp ψ) ≤ vsem φ ⇨ vsem ψ := by
  rw [Subfunctor.le_def]
  intro w u h
  rw [mem_vsem_obj_iff] at h
  obtain ⟨α⟩ := h
  rw [Subfunctor.mem_himp_iff]
  intro v f hx
  rw [mem_vsem_obj_iff] at hx ⊢
  obtain ⟨x⟩ := hx
  exact ⟨α.app v f x⟩

/-- Unconditional subfunctor equality `\vsem{p \supset q} = \vsem{p} \Rightarrow \vsem{q}` on
atomic formulas `p, q : A`. -/
theorem vsem_var_imp_var (p q : A) :
    vsem ((IntFormula.var p).imp (.var q)) = vsem (.var p) ⇨ vsem (.var q) := by
  refine le_antisymm (vsem_imp_le _ _) ?_
  rw [Subfunctor.le_def]
  intro w u h
  rw [Subfunctor.mem_himp_iff] at h
  rw [mem_vsem_obj_iff]
  let w₁ : BaseCtx A := ⟨w.unop.base, p :: w.unop.ctx⟩
  let π : w₁ ⟶ w.unop := BaseCtx.ofConsTail w.unop.base p w.unop.ctx
  have hq : Nonempty (BaseDeriv w.unop.base (p :: w.unop.ctx) q) :=
    mem_vsem_obj_iff.mp (h π.op (mem_vsem_obj_iff.mpr ⟨BaseDeriv.var .head⟩))
  obtain ⟨d⟩ := hq
  refine ⟨{ app := fun v f ↦ ↾fun dp ↦
              (d.mono f.unop.le_base).subst (fun {a} x ↦ match x with
                | .head => dp
                | .tail y => f.unop.substMap y)
            naturality := fun {v₁ v₂} g f ↦ ConcreteCategory.hom_ext _ _ fun dp ↦ ?_ }⟩
  dsimp only [semAtom_obj, semAtom_map_apply, BaseCtx.comp_le_base, BaseCtx.comp_substMap]
  change (d.mono (f.unop.le_base.trans g.unop.le_base)).subst _ =
    (((d.mono f.unop.le_base).subst _).mono g.unop.le_base).subst g.unop.substMap
  rw [BaseDeriv.mono_subst, BaseDeriv.subst_subst, ← BaseDeriv.mono_trans]
  refine BaseDeriv.subst_congr (fun x ↦ ?_) _
  cases x <;> rfl

/-- Unconditional atomic base-validity equivalence at empty context `w = ⟨B, []⟩`. -/
@[simp]
theorem vsem_var_empty_ctx_eq_univ_iff (B : Base A) (p : A) :
    (vsem (.var p)).obj (op ⟨B, []⟩) = Set.univ ↔ BValid B (.var p) :=
  vsem_obj_eq_univ_iff

/-- Unconditional falsum base-validity equivalence at empty context `w = ⟨B, []⟩`. -/
@[simp]
theorem vsem_bot_empty_ctx_eq_univ_iff (B : Base A) :
    (vsem .bot).obj (op ⟨B, []⟩) = Set.univ ↔ BValid B .bot := by
  rw [vsem_obj_eq_univ_iff, bValid_bot]
  exact ⟨fun ⟨s⟩ p ↦ ⟨s p⟩, fun h ↦ ⟨fun p ↦ Classical.choice (h p)⟩⟩

/-- Erratum counterexample for the literal wording of Lemma L1438(4) (L1443): at the non-empty
context world `w = ⟨∅, [p]⟩`, `(vsem (.var p)).obj (op w) = Set.univ` holds while Sandqvist's
base-validity `BValid ∅ (.var p)` is false. -/
theorem vsem_var_singleton_ctx_eq_univ_and_not_bValid (p : A) :
    (vsem (.var p)).obj (op ⟨(∅ : Base A), [p]⟩) = Set.univ ∧
      ¬ BValid (∅ : Base A) (.var p) := by
  refine ⟨vsem_obj_eq_univ_iff.mpr ⟨BaseDeriv.var .head⟩, fun ⟨d⟩ ↦ ?_⟩
  cases d with
  | var v => nomatch v
  | app _ hR _ => exact hR

private def semListToBaseCtxHom {B : Base A} :
    ∀ (P : List A) (w : (ExtWorldCat B)ᵒᵖ),
      (semListRestrict (extWorldProp B) (P.map IntFormula.var)).obj w →
      (w.unop.obj ⟶ ⟨B, P⟩)
  | [], w, _ =>
      { le_base := w.unop.property, substMap := fun v ↦ nomatch v }
  | _ :: xs, w, x =>
      let fTail := semListToBaseCtxHom xs w x.2
      { le_base := w.unop.property
        substMap := fun {a} v ↦ match a, v with
          | _, .head => x.1
          | _, .tail u => fTail.substMap u }

private lemma semListToBaseCtxHom_natural {B : Base A} :
    ∀ (P : List A) {w₁ w₂ : (ExtWorldCat B)ᵒᵖ} (g : w₁ ⟶ w₂)
      (x : (semListRestrict (extWorldProp B) (P.map IntFormula.var)).obj w₁),
      g.unop.hom ≫ semListToBaseCtxHom P w₁ x =
        semListToBaseCtxHom P w₂
          ((semListRestrict (extWorldProp B) (P.map IntFormula.var)).map g x)
  | [], _, _, _, _ => BaseCtx.Hom.ext fun v ↦ nomatch v
  | _ :: xs, _, w₂, g, x => BaseCtx.Hom.ext fun v ↦ by
      cases v with
      | head => rfl
      | tail u =>
          exact congrArg (fun (h : w₂.unop.obj ⟶ (⟨B, xs⟩ : BaseCtx A)) ↦ h.substMap u)
            (semListToBaseCtxHom_natural xs g x.2)

private def baseCtxHomToSemList {B : Base A} :
    ∀ (P : List A) {w : BaseCtx A},
      (w ⟶ ⟨B, P⟩) → (semList (P.map IntFormula.var)).obj (op w)
  | [], _, _ => PUnit.unit
  | _ :: xs, _, f =>
      (f.substMap .head,
        baseCtxHomToSemList xs { le_base := f.le_base, substMap := fun v ↦ f.substMap (.tail v) })

private lemma nonempty_semObj_iff_catBValidList (B : Base A) (P : List A) (φ : IntFormula A) :
    Nonempty ((semObj φ).obj (op ⟨B, P⟩)) ↔ CatBValidList B (P.map IntFormula.var) φ := by
  constructor
  · rintro ⟨x⟩
    exact ⟨{ app := fun w ↦ ↾fun s ↦ (semObj φ).map (semListToBaseCtxHom P w s).op x
             naturality := fun {w₁ w₂} g ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
               change (semObj φ).map (semListToBaseCtxHom P w₂
                 ((semListRestrict (extWorldProp B) (P.map IntFormula.var)).map g s)).op x =
                 (semObj φ).map g.unop.hom.op ((semObj φ).map (semListToBaseCtxHom P w₁ s).op x)
               rw [← semListToBaseCtxHom_natural P g s, op_comp,
                 Functor.map_comp_apply (semObj φ)] }⟩
  · rintro ⟨η⟩
    let w₀ : BaseCtx A := ⟨B, P⟩
    let wB : ExtWorldCat B := ⟨w₀, Set.Subset.rfl⟩
    exact ⟨η.app (op wB) (baseCtxHomToSemList P (𝟙 w₀))⟩

/-- General world-level correspondence for Lemma L1438(4) (L1443): at any world `w : BaseCtx A`
with infinitely many spare atoms outside `w.base`, `(vsem φ).obj (op w) = Set.univ` iff `w.base`
entails `φ` from the atomic assumptions in `w.ctx`. -/
theorem vsem_obj_eq_univ_iff_bConseq {w : BaseCtx A} (hw : Infinite ↑(baseAtoms w.base)ᶜ)
    (φ : IntFormula A) :
    (vsem φ).obj (op w) = Set.univ ↔
      BConseq w.base {θ | ∃ a ∈ w.ctx, θ = .var a} φ := by
  have hB : (baseAtoms w.base)ᶜ.Infinite := Set.infinite_coe_iff.mp hw
  have hset : ({θ : IntFormula A | θ ∈ w.ctx.map IntFormula.var}) =
      {θ | ∃ a ∈ w.ctx, θ = .var a} := by
    ext θ; simp [eq_comm]
  rw [vsem_obj_eq_univ_iff, nonempty_semObj_iff_catBValidList,
    ← bConseq_iff_catBValidList hB, hset]

private def baseVarAppendSingletonToCons {a₀ : A} :
    ∀ {P : List A} {b : A}, BaseVar b (P ++ [a₀]) → BaseVar b (a₀ :: P)
  | [], _, .head => .head
  | [], _, .tail w => nomatch w
  | _ :: _, _, .head => .tail .head
  | _ :: _, _, .tail w =>
      match baseVarAppendSingletonToCons w with
      | .head => .head
      | .tail u => .tail (.tail u)

private lemma bValid_of_baseDeriv_union_baseN_and_empty {Δ : Finset (IntFormula A)}
    (hΔ : IsSubformulaClosed Δ) (F : FlatteningData Δ) {B : Base A}
    (hdisj : IsBaseDisjointFlattening F B) {a₀ : A}
    {C : Base A} (hBC : B ⊆ C) (hCa₀ : BValid C (F.natOp a₀)) :
    ∀ {P : List A} {r : A},
      BaseDeriv (B ∪ baseN F ∪ {⟨[], a₀⟩}) P r →
      (∀ b ∈ P, BValid C (F.natOp b)) → BValid C (F.natOp r) := by
  classical
  intro P r d hCP
  let d' : BaseDeriv (B ∪ baseN F) (a₀ :: P) r := by
    have hsub : B ∪ baseN F ∪ {⟨[], a₀⟩} ⊆ insert ⟨[], a₀⟩ (B ∪ baseN F) := by
      rintro R ((hB | hN) | rfl)
      · exact Set.mem_insert_of_mem _ (Or.inl hB)
      · exact Set.mem_insert_of_mem _ (Or.inr hN)
      · exact Set.mem_insert _ _
    exact ((d.mono hsub).ofInsertEmptyRule).weaken baseVarAppendSingletonToCons
  have hall : ∀ b ∈ a₀ :: P, BValid C (F.natOp b) := fun b hb ↦
    (List.mem_cons.mp hb).elim (fun hba ↦ hba ▸ hCa₀) (hCP b)
  exact bValid_of_baseDeriv_union_baseN hΔ F hdisj d' hBC hall

/-- Lemma L1438(3) (L1442): at every world `w : BaseCtx A` whose base leaves infinitely many spare
atoms (`Infinite ↑(baseAtoms w.base)ᶜ`, matching `sn-cpts.tex` L859–861),
`(vsem (φ.imp ψ)).obj (op w) = (vsem φ ⇨ vsem ψ).obj (op w)`. -/
theorem vsem_imp_obj_eq {w : BaseCtx A} (hw : Infinite ↑(baseAtoms w.base)ᶜ)
    (φ ψ : IntFormula A) :
    (vsem (φ.imp ψ)).obj (op w) = (vsem φ ⇨ vsem ψ).obj (op w) := by
  classical
  ext u
  refine ⟨fun h ↦ ((Subfunctor.le_def _ _).mp (vsem_imp_le φ ψ)) (op w) h, fun h ↦ ?_⟩
  rw [Subfunctor.mem_himp_iff] at h
  rw [mem_vsem_obj_iff, nonempty_semObj_iff_catBValidList, catBValidList_imp_right_iff]
  have hB : (baseAtoms w.base)ᶜ.Infinite := Set.infinite_coe_iff.mp hw
  let seeds : Finset (IntFormula A) :=
    insert φ (insert ψ ((w.ctx.map IntFormula.var).toFinset))
  let Δ := seeds.biUnion fun θ ↦ (subformulaList θ).toFinset
  have memΔ : ∀ {θ}, θ ∈ seeds → θ ∈ Δ := fun hθ ↦
    Finset.mem_biUnion.mpr ⟨_, hθ, List.mem_toFinset.mpr (self_mem_subformulaList _)⟩
  have hΔ : IsSubformulaClosed Δ := fun {χ ξ} hξ him ↦ by
    simp only [Δ, Finset.mem_biUnion, List.mem_toFinset] at hξ ⊢
    rcases hξ with ⟨θ, hθ, hmem⟩
    have hstep : ∀ {ζ : IntFormula A}, ξ ∈ subformulaList ζ → χ ∈ subformulaList ζ := by
      have hvar : ∀ p : A, subformulaList (.var p) = [.var p] := fun _ ↦ rfl
      have hbot : subformulaList (.bot : IntFormula A) = [.bot] := rfl
      have hand : ∀ a b : IntFormula A,
          subformulaList (a.and b) = (a.and b) :: (subformulaList a ++ subformulaList b) :=
        fun _ _ ↦ rfl
      have hor : ∀ a b : IntFormula A,
          subformulaList (a.or b) = (a.or b) :: (subformulaList a ++ subformulaList b) :=
        fun _ _ ↦ rfl
      have himp : ∀ a b : IntFormula A,
          subformulaList (a.imp b) = (a.imp b) :: (subformulaList a ++ subformulaList b) :=
        fun _ _ ↦ rfl
      intro ζ; induction ζ with
      | var _ =>
          intro h1; rw [hvar, List.mem_singleton] at h1; subst h1; cases him
      | bot =>
          intro h1; rw [hbot, List.mem_singleton] at h1; subst h1; cases him
      | and _ _ iha ihb =>
          intro h1; rw [hand, List.mem_cons, List.mem_append] at h1
          rcases h1 with rfl | ha | hb
          · rcases him with rfl | rfl
            exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulaList _)),
              List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulaList _))]
          exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (iha ha)),
            List.mem_cons_of_mem _ (List.mem_append_right _ (ihb hb))]
      | or _ _ iha ihb =>
          intro h1; rw [hor, List.mem_cons, List.mem_append] at h1
          rcases h1 with rfl | ha | hb
          · rcases him with rfl | rfl
            exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulaList _)),
              List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulaList _))]
          exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (iha ha)),
            List.mem_cons_of_mem _ (List.mem_append_right _ (ihb hb))]
      | imp _ _ iha ihb =>
          intro h1; rw [himp, List.mem_cons, List.mem_append] at h1
          rcases h1 with rfl | ha | hb
          · rcases him with rfl | rfl
            exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulaList _)),
              List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulaList _))]
          exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (iha ha)),
            List.mem_cons_of_mem _ (List.mem_append_right _ (ihb hb))]
    exact ⟨θ, hθ, hstep hmem⟩
  have hφΔ : φ ∈ Δ := memΔ (Finset.mem_insert_self _ _)
  have hψΔ : ψ ∈ Δ := memΔ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨F, hdisj⟩ := exists_flatteningData_disjoint hB Δ
  let B' : Base A := w.base ∪ baseN F ∪ {⟨[], F.flat φ⟩}
  have hNB' : baseN F ⊆ B' := Set.subset_union_right.trans Set.subset_union_left
  let w' : BaseCtx A := ⟨B', w.ctx⟩
  let ι : w' ⟶ w :=
    BaseCtx.ofInclusion (Set.subset_union_left.trans Set.subset_union_left) w.ctx
  have hφw' : Nonempty ((semObj φ).obj (op w')) := by
    let dφ : BaseDeriv B' w.ctx (F.flat φ) :=
      .app0 ⟨[], F.flat φ⟩ (Set.subset_union_right rfl) rfl
    exact ⟨(flatToSemExt hΔ F hNB' hφΔ).app (op ⟨w', Set.Subset.rfl⟩) dφ⟩
  obtain ⟨yψ⟩ := mem_vsem_obj_iff.mp (h ι.op (mem_vsem_obj_iff.mpr hφw'))
  let dψ : BaseDeriv B' w.ctx (F.flat ψ) :=
    (semToFlatExt hΔ F hNB' hψΔ).app (op ⟨w', Set.Subset.rfl⟩) yψ
  have hcon : BConseq w.base {θ | θ ∈ φ :: w.ctx.map IntFormula.var} ψ := by
    intro C hBC hC
    have hCa₀ : BValid C (F.natOp (F.flat φ)) := by
      rw [F.natOp_flat hφΔ]
      exact hC φ List.mem_cons_self
    have hCP : ∀ b ∈ w.ctx, BValid C (F.natOp b) := fun b hb ↦ by
      have hbΔ : IntFormula.var b ∈ Δ :=
        memΔ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (List.mem_toFinset.mpr (List.mem_map_of_mem hb))))
      rw [← F.flat_var b, F.natOp_flat hbΔ]
      exact hC (.var b) (List.mem_cons_of_mem φ (List.mem_map_of_mem hb))
    simpa [F.natOp_flat hψΔ] using
      bValid_of_baseDeriv_union_baseN_and_empty hΔ F hdisj hBC hCa₀ dψ hCP
  exact catBValidList_of_bConseq hB hcon

/-- Specialization of `vsem_imp_obj_eq` to any world with `(baseAtoms w.base).Finite` over an
infinite atom carrier `[Infinite A]`. -/
theorem vsem_imp_obj_eq_of_finite [Infinite A] {w : BaseCtx A} (hw : (baseAtoms w.base).Finite)
    (φ ψ : IntFormula A) :
    (vsem (φ.imp ψ)).obj (op w) = (vsem φ ⇨ vsem ψ).obj (op w) :=
  vsem_imp_obj_eq hw.infinite_compl.to_subtype φ ψ

/-- Repaired Lemma L1438(4) (L1443): at empty context `w = ⟨B, []⟩` with infinitely many spare
atoms outside `B`, `(vsem φ).obj (op ⟨B, []⟩) = Set.univ ↔ BValid B φ`. -/
theorem vsem_empty_ctx_eq_univ_iff_bValid {B : Base A} (hB : Infinite ↑(baseAtoms B)ᶜ)
    (φ : IntFormula A) :
    (vsem φ).obj (op ⟨B, []⟩) = Set.univ ↔ BValid B φ := by
  rw [vsem_obj_eq_univ_iff_bConseq hB φ]
  have hempty : ({θ : IntFormula A | ∃ a ∈ ([] : List A), θ = .var a}) = ∅ := by
    ext θ; simp
  rw [hempty, bConseq_empty_iff]

/-- Specialization of `vsem_empty_ctx_eq_univ_iff_bValid` to finite-atom bases over `[Infinite A]`.
-/
theorem vsem_empty_ctx_eq_univ_iff_bValid_of_finite [Infinite A] {B : Base A}
    (hB : (baseAtoms B).Finite) (φ : IntFormula A) :
    (vsem φ).obj (op ⟨B, []⟩) = Set.univ ↔ BValid B φ :=
  vsem_empty_ctx_eq_univ_iff_bValid hB.infinite_compl.to_subtype φ

end ValiditySemantics

/-! ### Continuation Nucleus `K`, Sublocale `Ω_K`, and Sublocale Model (L1447–1510) -/

section SublocaleModel

/-- General continuation nucleus `x ↦ ⨅ i, (x ⇨ P i) ⇨ P i` on any `Order.Frame` `L`. -/
def continuationNucleus {L : Type*} [Order.Frame L] {ι : Sort*} (P : ι → L) : Nucleus L where
  toFun x := ⨅ i, (x ⇨ P i) ⇨ P i
  map_inf' x y := by
    refine le_antisymm ?_ ?_
    · have mono : Monotone (fun z : L ↦ ⨅ i, (z ⇨ P i) ⇨ P i) := fun a b hab ↦
        le_iInf fun i ↦ (iInf_le _ i).trans
          (himp_le_himp_right (himp_le_himp_right hab))
      exact le_inf (mono inf_le_left) (mono inf_le_right)
    · refine le_iInf fun i ↦ le_himp_iff.mpr ?_
      have h1 : (⨅ j, (x ⇨ P j) ⇨ P j) ≤ (x ⇨ P i) ⇨ P i := iInf_le _ i
      have h2 : (⨅ j, (y ⇨ P j) ⇨ P j) ≤ (y ⇨ P i) ⇨ P i := iInf_le _ i
      have hstep1 : ((y ⇨ P i) ⇨ P i) ⊓ ((x ⊓ y) ⇨ P i) ≤ x ⇨ P i := by
        rw [le_himp_iff]
        have hxy : ((x ⊓ y) ⇨ P i) ⊓ x ≤ y ⇨ P i :=
          le_himp_iff.mpr (by
            calc (((x ⊓ y) ⇨ P i) ⊓ x) ⊓ y
                = ((x ⊓ y) ⇨ P i) ⊓ (x ⊓ y) := inf_assoc _ _ _
              _ ≤ P i := himp_inf_le)
        calc (((y ⇨ P i) ⇨ P i) ⊓ ((x ⊓ y) ⇨ P i)) ⊓ x
            = ((y ⇨ P i) ⇨ P i) ⊓ (((x ⊓ y) ⇨ P i) ⊓ x) := inf_assoc _ _ _
          _ ≤ ((y ⇨ P i) ⇨ P i) ⊓ (y ⇨ P i) := inf_le_inf_left _ hxy
          _ ≤ P i := himp_inf_le
      calc ((⨅ j, (x ⇨ P j) ⇨ P j) ⊓ (⨅ j, (y ⇨ P j) ⇨ P j)) ⊓ ((x ⊓ y) ⇨ P i)
          ≤ (((x ⇨ P i) ⇨ P i) ⊓ ((y ⇨ P i) ⇨ P i)) ⊓ ((x ⊓ y) ⇨ P i) :=
            inf_le_inf_right _ (inf_le_inf h1 h2)
        _ = ((x ⇨ P i) ⇨ P i) ⊓ (((y ⇨ P i) ⇨ P i) ⊓ ((x ⊓ y) ⇨ P i)) := inf_assoc _ _ _
        _ ≤ ((x ⇨ P i) ⇨ P i) ⊓ (x ⇨ P i) := inf_le_inf_left _ hstep1
        _ ≤ P i := himp_inf_le
  idempotent' x := by
    refine le_iInf fun i ↦ ?_
    have hx : (x ⇨ P i) ≤ ((⨅ j, (x ⇨ P j) ⇨ P j) ⇨ P i) :=
      le_himp_iff.mpr <| by
        calc (x ⇨ P i) ⊓ (⨅ j, (x ⇨ P j) ⇨ P j)
            = (⨅ j, (x ⇨ P j) ⇨ P j) ⊓ (x ⇨ P i) := inf_comm _ _
          _ ≤ ((x ⇨ P i) ⇨ P i) ⊓ (x ⇨ P i) := inf_le_inf_right _ (iInf_le _ i)
          _ ≤ P i := himp_inf_le
    exact (iInf_le (fun j ↦ (((⨅ k, (x ⇨ P k) ⇨ P k) ⇨ P j) ⇨ P j)) i).trans
      (himp_le_himp_right hx)
  le_apply' x :=
    le_iInf fun i ↦ le_himp_iff.mpr ((inf_comm _ _).trans_le himp_inf_le)

@[simp]
lemma continuationNucleus_apply {L : Type*} [Order.Frame L] {ι : Sort*} (P : ι → L) (x : L) :
    continuationNucleus P x = ⨅ i, (x ⇨ P i) ⇨ P i := by
  rfl

variable {A : Type u}

/-- Operator `K` on subfunctors of `1` sending `U` to
`⨅ p : A, (U ⇨ vsem (.var p)) ⇨ vsem (.var p)` (`\label{def:nucleusK}`, L1451–1453). -/
def nucleusKOp (U : Subfunctor (terminalPresheaf (BaseCtx A))) :
    Subfunctor (terminalPresheaf (BaseCtx A)) :=
  ⨅ p : A, (U ⇨ vsem (.var p)) ⇨ vsem (.var p)

lemma nucleusKOp_def (U : Subfunctor (terminalPresheaf (BaseCtx A))) :
    nucleusKOp U = ⨅ p : A, (U ⇨ vsem (.var p)) ⇨ vsem (.var p) := by
  rfl

/-- Natural isomorphism in `(BaseCtx A)ᵒᵖ ⥤ Type u` identifying the presheaf
`\prod_p (U \to \vsem{p}) \to \vsem{p}` with `(nucleusKOp U).toFunctor` lifted to `Type u`
(`\label{def:nucleusK}`, L1448–1453). -/
def nucleusKPresheafIso (U : Subfunctor (terminalPresheaf (BaseCtx A))) :
    forallAtoms (fun p : A ↦
      ((U.toFunctor ⋙ uliftFunctor.{u}).functorHom
        ((vsem (.var p)).toFunctor ⋙ uliftFunctor.{u})).functorHom
        ((vsem (.var p)).toFunctor ⋙ uliftFunctor.{u})) ≅
      (nucleusKOp U).toFunctor ⋙ uliftFunctor.{u} :=
  NatIso.ofComponents
    (fun W ↦
      { hom := ↾fun s ↦
          ⟨⟨terminalUnit W, by
            rw [nucleusKOp_def, Subfunctor.iInf_obj, Set.mem_iInter]
            intro p
            rw [Subfunctor.mem_himp_iff]
            intro V f hUP
            have α : ((U.toFunctor ⋙ uliftFunctor.{u}).functorHom
                ((vsem (.var p)).toFunctor ⋙ uliftFunctor.{u})).obj V :=
              { app := fun Z g ↦ ↾fun ⟨⟨_, hU⟩⟩ ↦
                  ⟨⟨terminalUnit Z, by
                    rw [Subfunctor.mem_himp_iff] at hUP
                    exact hUP g hU⟩⟩
                naturality := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
            exact ((s p).app V f α).down.2⟩⟩
        inv := ↾fun ⟨⟨_, hK⟩⟩ p ↦
          { app := fun V f ↦ ↾fun α ↦
              ⟨⟨terminalUnit V, by
                rw [nucleusKOp_def, Subfunctor.iInf_obj, Set.mem_iInter] at hK
                have hp := hK p
                rw [Subfunctor.mem_himp_iff] at hp
                refine hp f ?_
                rw [Subfunctor.mem_himp_iff]
                intro Z g hU
                exact (α.app Z g ⟨⟨terminalUnit Z, hU⟩⟩).down.2⟩⟩
            naturality := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun s ↦ funext fun p ↦
          Functor.functorHom_ext fun V f ↦ ConcreteCategory.hom_ext _ _ fun α ↦ by
            rcases (s p).app V f α with ⟨⟨⟨⟩, _⟩⟩; rfl
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨⟩, _⟩⟩ ↦ rfl })
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Bundled `Nucleus` `K` on `Subfunctor (terminalPresheaf (BaseCtx A))` (L1464–1467). -/
def nucleusK (A : Type u) : Nucleus (Subfunctor (terminalPresheaf (BaseCtx A))) :=
  continuationNucleus (fun p : A ↦ vsem (.var p))

lemma nucleusK_def :
    ⇑(nucleusK A) = nucleusKOp (A := A) := by
  rfl

@[simp]
lemma nucleusK_apply (U : Subfunctor (terminalPresheaf (BaseCtx A))) :
    nucleusK A U = nucleusKOp U := by
  rfl

/-- Lemma `\label{lemma:K-is-nucleus}`(1) (L1458): `U ≤ nucleusKOp U`. -/
theorem le_nucleusKOp (U : Subfunctor (terminalPresheaf (BaseCtx A))) :
    U ≤ nucleusKOp U :=
  Nucleus.le_apply (n := nucleusK A)

/-- Lemma `\label{lemma:K-is-nucleus}`(2) (L1459): `nucleusKOp (nucleusKOp U) ≤ nucleusKOp U` and
idempotence `nucleusKOp (nucleusKOp U) = nucleusKOp U`. -/
theorem nucleusKOp_idem (U : Subfunctor (terminalPresheaf (BaseCtx A))) :
    nucleusKOp (nucleusKOp U) ≤ nucleusKOp U ∧ nucleusKOp (nucleusKOp U) = nucleusKOp U :=
  ⟨(nucleusK A).idempotent' U, (nucleusK A).idempotent U⟩

/-- Lemma `\label{lemma:K-is-nucleus}`(3) (L1460):
`nucleusKOp (U ⊓ V) = nucleusKOp U ⊓ nucleusKOp V`. -/
theorem nucleusKOp_inf (U V : Subfunctor (terminalPresheaf (BaseCtx A))) :
    nucleusKOp (U ⊓ V) = nucleusKOp U ⊓ nucleusKOp V :=
  (nucleusK A).map_inf

/-- Closedness predicate `KU = U` on subfunctors of `1` (Definition L1469–1471). -/
def IsKClosed (U : Subfunctor (terminalPresheaf (BaseCtx A))) : Prop :=
  nucleusKOp U = U

lemma isKClosed_def (U : Subfunctor (terminalPresheaf (BaseCtx A))) :
    IsKClosed U = (nucleusKOp U = U) := by
  rfl

@[simp, grind =]
lemma isKClosed_iff {U : Subfunctor (terminalPresheaf (BaseCtx A))} :
    IsKClosed U ↔ nucleusKOp U = U := by
  rfl

/-- The sublocale `\Omega_K` of `K`-closed subfunctors of `1`, built via `Nucleus.toSublocale`
(L1464–1471). -/
def sublocaleK (A : Type u) : Sublocale (Subfunctor (terminalPresheaf (BaseCtx A))) :=
  (nucleusK A).toSublocale

lemma sublocaleK_def (A : Type u) : sublocaleK A = (nucleusK A).toSublocale := by
  rfl

@[simp, grind =]
lemma mem_sublocaleK_iff {U : Subfunctor (terminalPresheaf (BaseCtx A))} :
    U ∈ sublocaleK A ↔ IsKClosed U := by
  rw [sublocaleK_def, Nucleus.mem_toSublocale, isKClosed_iff]
  exact ⟨fun ⟨V, hV⟩ ↦ hV ▸ (nucleusK A).idempotent V, fun hU ↦ ⟨U, hU⟩⟩

/-- Carrier type `\Omega_K` of closed subfunctors of `1` ordered by inclusion, inheriting
`CompleteLattice`, `HeytingAlgebra`, and `Order.Frame` from `Sublocale` (L1470–1482). -/
abbrev OmegaK (A : Type u) : Type u := sublocaleK A

/-- `\label{lemma:sublocale-interpretation}`(1) (L1475, L1488–1490): `\vsem{p}` is `K`-closed for
every atomic proposition `p : A`. -/
theorem isKClosed_vsem_var (p : A) : IsKClosed (vsem (IntFormula.var p)) := by
  rw [isKClosed_iff]
  refine le_antisymm ?_ (le_nucleusKOp _)
  calc nucleusKOp (vsem (.var p))
      ≤ (vsem (.var p) ⇨ vsem (.var p)) ⇨ vsem (.var p) := iInf_le _ p
    _ = ⊤ ⇨ vsem (.var p) := by rw [himp_self]
    _ = vsem (.var p) := top_himp

/-- `\label{lemma:sublocale-interpretation}`(2) (L1476): `1` (`⊤`) is `K`-closed. -/
theorem isKClosed_top : IsKClosed (⊤ : Subfunctor (terminalPresheaf (BaseCtx A))) :=
  mem_sublocaleK_iff.mp (sublocaleK A).top_mem

/-- `\label{lemma:sublocale-interpretation}`(3) (L1477): if `U` and `V` are `K`-closed, then
`U ⊓ V` is `K`-closed. -/
theorem IsKClosed.inf {U V : Subfunctor (terminalPresheaf (BaseCtx A))}
    (hU : IsKClosed U) (hV : IsKClosed V) : IsKClosed (U ⊓ V) :=
  mem_sublocaleK_iff.mp ((sublocaleK A).inf_mem
    (mem_sublocaleK_iff.mpr hU) (mem_sublocaleK_iff.mpr hV))

/-- `\label{lemma:sublocale-interpretation}`(4) (L1478): if `U` is `K`-closed and `W` is any
subfunctor of `1`, then `W ⇨ U` is `K`-closed. -/
theorem IsKClosed.himp {U : Subfunctor (terminalPresheaf (BaseCtx A))} (hU : IsKClosed U)
    (W : Subfunctor (terminalPresheaf (BaseCtx A))) : IsKClosed (W ⇨ U) :=
  mem_sublocaleK_iff.mp ((sublocaleK A).himp_mem (mem_sublocaleK_iff.mpr hU))

/-- `\label{lemma:sublocale-interpretation}`(5) (L1479): arbitrary infima (`sInf` and `iInf`) of
`K`-closed subfunctors of `1` are `K`-closed. -/
theorem isKClosed_sInf {S : Set (Subfunctor (terminalPresheaf (BaseCtx A)))}
    (hS : ∀ U ∈ S, IsKClosed U) : IsKClosed (sInf S) :=
  mem_sublocaleK_iff.mp ((sublocaleK A).sInf_mem fun U hU ↦ mem_sublocaleK_iff.mpr (hS U hU))

/-- Indexed infimum version of `\label{lemma:sublocale-interpretation}`(5) (L1479). -/
theorem isKClosed_iInf {ι : Sort*} {f : ι → Subfunctor (terminalPresheaf (BaseCtx A))}
    (hf : ∀ i, IsKClosed (f i)) : IsKClosed (⨅ i, f i) :=
  isKClosed_sInf (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Explicit formula for `nucleusKOp (U ⊔ V)` matching Sandqvist's disjunction (L1480). -/
theorem nucleusKOp_sup (U V : Subfunctor (terminalPresheaf (BaseCtx A))) :
    nucleusKOp (U ⊔ V) =
      ⨅ p : A, (U ⇨ vsem (.var p)) ⇨ ((V ⇨ vsem (.var p)) ⇨ vsem (.var p)) := by
  simp only [nucleusKOp_def, sup_himp_distrib, himp_himp]

/-- `\label{lemma:sublocale-interpretation}`(6) (L1480, L1492–1500): for `K`-closed subfunctors `U`
and `V`, `⨅ p, (U ⇨ vsem (.var p)) ⇨ ((V ⇨ vsem (.var p)) ⇨ vsem (.var p))` is the least
`K`-closed subfunctor of `1` containing both `U` and `V`. -/
theorem isLeast_isKClosed_sandqvistJoin {U V : Subfunctor (terminalPresheaf (BaseCtx A))} :
    IsLeast {W | IsKClosed W ∧ U ≤ W ∧ V ≤ W}
      (⨅ p : A, (U ⇨ vsem (.var p)) ⇨ ((V ⇨ vsem (.var p)) ⇨ vsem (.var p))) := by
  rw [← nucleusKOp_sup]
  refine ⟨⟨(nucleusKOp_idem (U ⊔ V)).2, le_sup_left.trans (le_nucleusKOp _),
    le_sup_right.trans (le_nucleusKOp _)⟩, ?_⟩
  rintro W ⟨hW, hUW, hVW⟩
  calc nucleusKOp (U ⊔ V)
      ≤ nucleusKOp W := (nucleusK A).monotone (sup_le hUW hVW)
    _ = W := hW

/-- `\label{lemma:sublocale-interpretation}`(6) in `OmegaK A`: the join `U ⊔ V` in `OmegaK A` has
underlying subfunctor `⨅ p : A, (U ⇨ vsem (.var p)) ⇨ ((V ⇨ vsem (.var p)) ⇨ vsem (.var p))`. -/
theorem coe_omegaK_sup (U V : OmegaK A) :
    (U ⊔ V : OmegaK A).1 =
      ⨅ p : A, (U.1 ⇨ vsem (.var p)) ⇨ ((V.1 ⇨ vsem (.var p)) ⇨ vsem (.var p)) := by
  have hUV : (U ⊔ V : OmegaK A) = (sublocaleK A).restrict (U.1 ⊔ V.1) := by
    rw [map_sup, Sublocale.restrict_of_mem U.2, Sublocale.restrict_of_mem V.2]
  have hval : ((sublocaleK A).restrict (U.1 ⊔ V.1)).1 = nucleusKOp (U.1 ⊔ V.1) := by
    change ((nucleusK A).toSublocale.restrict (U.1 ⊔ V.1)).1 = nucleusKOp (U.1 ⊔ V.1)
    rw [Nucleus.restrict_toSublocale]; rfl
  rw [hUV, hval, nucleusKOp_sup]

private lemma coe_omegaK_bot :
    (⊥ : OmegaK A).1 = ⨅ p : A, vsem (.var p) := by
  have hb : (⊥ : OmegaK A) = (sublocaleK A).restrict ⊥ :=
    (map_bot (sublocaleK A).restrict).symm
  have hval : ((sublocaleK A).restrict ⊥).1 = nucleusKOp ⊥ := by
    change ((nucleusK A).toSublocale.restrict ⊥).1 = nucleusKOp ⊥
    rw [Nucleus.restrict_toSublocale]; rfl
  rw [hb, hval, nucleusKOp_def]
  simp only [bot_himp, top_himp]

/-- `\label{lemma:sublocale-interpretation}`(7) (L1481): `OmegaK A` is a complete Heyting algebra
(`Order.Frame`, `HeytingAlgebra`, and `CompleteLattice`). -/
theorem omegaK_isCompleteHeytingAlgebra (A : Type u) :
    Nonempty (Order.Frame (OmegaK A)) ∧ Nonempty (HeytingAlgebra (OmegaK A)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- Atomic valuation `p ↦ vsem (.var p)` into the complete Heyting algebra `OmegaK A` (L1503–1510).
-/
def omegaKAtom (p : A) : OmegaK A :=
  ⟨vsem (.var p), mem_sublocaleK_iff.mpr (isKClosed_vsem_var p)⟩

@[simp]
lemma coe_omegaKAtom (p : A) :
    (omegaKAtom p).1 = vsem (.var p) := by
  rfl

private lemma baseProvable_iff_forall_ext_empty {B : Base A} {Q : List A} {p : A} :
    BaseProvable B Q p ↔
      ∀ C : Base A, B ⊆ C → (∀ a ∈ Q, BaseProvable C [] a) → BaseProvable C [] p := by
  classical
  refine ⟨fun ⟨d⟩ C hBC hQ ↦ ⟨(d.mono hBC).subst (fun v ↦ (hQ _ v.toMem).some)⟩, fun h ↦ ?_⟩
  let C₀ : Base A := B ∪ {R | ∃ a ∈ Q, R = ⟨[], a⟩}
  obtain ⟨d₀⟩ := h C₀ Set.subset_union_left fun a ha ↦
    ⟨.app0 ⟨[], a⟩ (Or.inr ⟨a, ha, rfl⟩) rfl⟩
  have elim : ∀ {P : List A} {r : A},
      BaseDeriv C₀ P r → BaseProvable B (P ++ Q) r := by
    intro P r d
    induction d with
    | var v => exact ⟨.var (v.appendLeft Q)⟩
    | @app P₀ R hR args ih =>
        rcases hR with hB | ⟨a, ha, rfl⟩
        · refine BaseProvable.app hB fun pq hpq ↦ ?_
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpq
          simpa [List.append_assoc] using ih ⟨i, hi⟩
        · obtain ⟨v⟩ := BaseVar.nonempty_iff_mem.mpr ha
          exact ⟨.var (BaseVar.appendRight P₀ v)⟩
  simpa using elim d₀

/-- Exact correspondence between Heyting evaluation in `OmegaK A` and Sandqvist's consequence
relation `BConseq` over arbitrary atom types and bases (L1503–1510). -/
theorem mem_omegaKEval_iff_bConseq (φ : IntFormula A) (w : BaseCtx A) :
    terminalUnit (op w) ∈ (φ.eval omegaKAtom).1.obj (op w) ↔
      BConseq w.base {θ | ∃ a ∈ w.ctx, θ = .var a} φ := by
  induction φ generalizing w with
  | var p =>
      simp only [IntFormula.eval_var, coe_omegaKAtom, mem_vsem_obj_iff, semObj_var, semAtom_obj,
        bConseq_iff, bValid_var, ← baseProvable_iff]
      rw [baseProvable_iff_forall_ext_empty]
      exact ⟨fun h C hBC hQ ↦ h C hBC fun a ha ↦ hQ (.var a) ⟨a, ha, rfl⟩,
        fun h C hBC hQ ↦ h C hBC fun _ ⟨a, ha, hθ⟩ ↦ hθ ▸ hQ a ha⟩
  | bot =>
      simp only [IntFormula.eval_bot, coe_omegaK_bot, Subfunctor.iInf_obj, Set.mem_iInter,
        mem_vsem_obj_iff, semObj_var, semAtom_obj, bConseq_iff, bValid_bot, ← baseProvable_iff]
      refine ⟨fun h C hBC hQ p ↦ ?_, fun h p ↦ ?_⟩
      · exact (baseProvable_iff_forall_ext_empty.mp (h p)) C hBC fun a ha ↦
          hQ (.var a) ⟨a, ha, rfl⟩
      · exact baseProvable_iff_forall_ext_empty.mpr fun C hBC hQ ↦
          h C hBC (fun _ ⟨a, ha, hθ⟩ ↦ hθ ▸ hQ a ha) p
  | and φ₁ φ₂ ih₁ ih₂ =>
      simp only [IntFormula.eval_and, Sublocale.coe_inf, Subfunctor.min_obj, Set.mem_inter_iff,
        ih₁, ih₂, bConseq_iff, bValid_and]
      exact ⟨fun ⟨h1, h2⟩ C hBC hQ ↦ ⟨h1 C hBC hQ, h2 C hBC hQ⟩,
        fun h ↦ ⟨fun C hBC hQ ↦ (h C hBC hQ).1, fun C hBC hQ ↦ (h C hBC hQ).2⟩⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [IntFormula.eval_imp, Sublocale.coe_himp, Subfunctor.mem_himp_iff]
      refine ⟨fun h C hBC hQ D hCD hDφ₁ ↦ ?_, fun h v f hv₁ ↦ ?_⟩
      · classical
        let f : (⟨D, []⟩ : BaseCtx A) ⟶ w :=
          { le_base := hBC.trans hCD
            substMap := fun v ↦ ((hQ (.var _) ⟨_, v.toMem, rfl⟩).mono hCD).some }
        have hd₁ : BConseq D {θ | ∃ a ∈ ([] : List A), θ = .var a} φ₁ :=
          fun E hDE _ ↦ hDφ₁.mono hDE
        have hd₂ := (ih₂ ⟨D, []⟩).mp (h f.op ((ih₁ ⟨D, []⟩).mpr hd₁))
        exact hd₂ D Set.Subset.rfl nofun
      · classical
        apply (ih₂ v.unop).mpr
        intro D hCD hDv
        have hvφ₁ : BValid D φ₁ := ((ih₁ v.unop).mp hv₁) D hCD hDv
        have hwD : ∀ θ ∈ ({θ | ∃ a ∈ w.ctx, θ = .var a} : Set (IntFormula A)), BValid D θ := by
          rintro _ ⟨a, ha, rfl⟩
          obtain ⟨va⟩ := BaseVar.nonempty_iff_mem.mpr ha
          exact ⟨((f.unop.substMap va).mono hCD).subst fun u ↦
            (hDv (.var _) ⟨_, u.toMem, rfl⟩).some⟩
        exact h D (f.unop.le_base.trans hCD) hwD D Set.Subset.rfl hvφ₁
  | or φ₁ φ₂ ih₁ ih₂ =>
      simp only [IntFormula.eval_or, coe_omegaK_sup, Subfunctor.iInf_obj, Set.mem_iInter]
      refine ⟨fun h C hBC hQ p D hCD h1 h2 ↦ ?_, fun h p ↦ ?_⟩
      · classical
        let f : (⟨D, []⟩ : BaseCtx A) ⟶ w :=
          { le_base := hBC.trans hCD
            substMap := fun v ↦ ((hQ (.var _) ⟨_, v.toMem, rfl⟩).mono hCD).some }
        have hp := h p
        rw [Subfunctor.mem_himp_iff] at hp
        have hu1 : terminalUnit (op ⟨D, []⟩) ∈
            ((φ₁.eval omegaKAtom).1 ⇨ vsem (.var p)).obj (op ⟨D, []⟩) := by
          rw [Subfunctor.mem_himp_iff]
          intro z g hz
          have hzφ₁ := (ih₁ z.unop).mp hz
          rw [mem_vsem_obj_iff, semObj_var, semAtom_obj, ← baseProvable_iff,
            baseProvable_iff_forall_ext_empty]
          intro E hZE hEz
          exact h1 E (g.unop.le_base.trans hZE)
            (hzφ₁ E hZE fun _ ⟨a, ha, hθ⟩ ↦ hθ ▸ hEz a ha)
        have hu2 : terminalUnit (op ⟨D, []⟩) ∈
            ((φ₂.eval omegaKAtom).1 ⇨ vsem (.var p)).obj (op ⟨D, []⟩) := by
          rw [Subfunctor.mem_himp_iff]
          intro z g hz
          have hzφ₂ := (ih₂ z.unop).mp hz
          rw [mem_vsem_obj_iff, semObj_var, semAtom_obj, ← baseProvable_iff,
            baseProvable_iff_forall_ext_empty]
          intro E hZE hEz
          exact h2 E (g.unop.le_base.trans hZE)
            (hzφ₂ E hZE fun _ ⟨a, ha, hθ⟩ ↦ hθ ▸ hEz a ha)
        have hstep := hp f.op hu1
        rw [Subfunctor.mem_himp_iff] at hstep
        exact mem_vsem_obj_iff.mp (hstep (𝟙 (op (⟨D, []⟩ : BaseCtx A))) hu2)
      · classical
        rw [Subfunctor.mem_himp_iff]
        intro u₁ f₁ hu₁
        rw [Subfunctor.mem_himp_iff]
        intro u₂ f₂ hu₂
        rw [mem_vsem_obj_iff, semObj_var, semAtom_obj, ← baseProvable_iff,
          baseProvable_iff_forall_ext_empty]
        intro D hD hDu₂
        have hwD : ∀ θ ∈ ({θ | ∃ a ∈ w.ctx, θ = .var a} : Set (IntFormula A)), BValid D θ := by
          rintro _ ⟨a, ha, rfl⟩
          obtain ⟨va⟩ := BaseVar.nonempty_iff_mem.mpr ha
          exact ⟨(((f₂.unop ≫ f₁.unop).substMap va).mono hD).subst fun u ↦ (hDu₂ _ u.toMem).some⟩
        refine h D ((f₂.unop ≫ f₁.unop).le_base.trans hD) hwD p D Set.Subset.rfl
          (fun E hDE hEφ₁ ↦ ?_) (fun E hDE hEφ₂ ↦ ?_)
        · rw [Subfunctor.mem_himp_iff] at hu₁
          let gE : (⟨E, []⟩ : BaseCtx A) ⟶ u₁.unop :=
            { le_base := f₂.unop.le_base.trans (hD.trans hDE)
              substMap := fun v ↦ ((f₂.unop.substMap v).mono (hD.trans hDE)).subst fun u ↦
                ((hDu₂ _ u.toMem).mono hDE).some }
          exact mem_vsem_obj_iff.mp (hu₁ gE.op ((ih₁ ⟨E, []⟩).mpr fun _ hEF' _ ↦ hEφ₁.mono hEF'))
        · rw [Subfunctor.mem_himp_iff] at hu₂
          let gE : (⟨E, []⟩ : BaseCtx A) ⟶ u₂.unop :=
            { le_base := hD.trans hDE
              substMap := fun v ↦ ((hDu₂ _ v.toMem).mono hDE).some }
          exact mem_vsem_obj_iff.mp (hu₂ gE.op ((ih₂ ⟨E, []⟩).mpr fun _ hEF' _ ↦ hEφ₂.mono hEF'))

/-- At empty context `w = ⟨B, []⟩`, Heyting evaluation in `OmegaK A` agrees unconditionally with
Sandqvist's base validity `BValid B φ` for all atom types `A` and bases `B` (L1503–1510). -/
theorem mem_omegaKEval_empty_ctx_iff_bValid (φ : IntFormula A) (B : Base A) :
    terminalUnit (op ⟨B, []⟩) ∈ (φ.eval omegaKAtom).1.obj (op ⟨B, []⟩) ↔ BValid B φ := by
  rw [mem_omegaKEval_iff_bConseq]
  have hempty : ({θ : IntFormula A | ∃ a ∈ ([] : List A), θ = .var a}) = ∅ := by
    ext θ; simp
  rw [hempty, bConseq_empty_iff]

end SublocaleModel

/-! ### Lawvere–Tierney Internalization and 2-Atom Non-Sheaf Counterexample (L1512–1556) -/

section SheafModel

variable {A : Type u}

/-- Sieve on `w : BaseCtx A` corresponding to atomic validity `\vsem{p}` (arrows `f : u ⟶ w` such
that `BaseProvable u.base u.ctx p`). -/
def sieveOfVsem (p : A) (w : BaseCtx A) : Sieve w :=
  (vsem (.var p)).sieveOfSection (U := op w) (terminalUnit (op w))

lemma sieveOfVsem_def (p : A) (w : BaseCtx A) :
    sieveOfVsem p w = (vsem (.var p)).sieveOfSection (U := op w) (terminalUnit (op w)) := by
  rfl

@[simp, grind =]
lemma sieveOfVsem_apply {p : A} {w u : BaseCtx A} (f : u ⟶ w) :
    sieveOfVsem p w f ↔ BaseProvable u.base u.ctx p := by
  rfl

@[simp]
lemma pullback_sieveOfVsem (p : A) {w w' : BaseCtx A} (g : w' ⟶ w) :
    (sieveOfVsem p w).pullback g = sieveOfVsem p w' :=
  Subfunctor.pullback_sieveOfSection (vsem (.var p)) (U := op w) (terminalUnit (op w)) g

/-- Sieve-level continuation nucleus `S ↦ ⨅ p : A, (S ⇨ sieveOfVsem p w) ⇨ sieveOfVsem p w` on
`Sieve w` (L1517). -/
def sieveNucleusK (w : BaseCtx A) : Nucleus (Sieve w) :=
  continuationNucleus (fun p : A ↦ sieveOfVsem p w)

@[simp]
lemma sieveNucleusK_apply (w : BaseCtx A) (S : Sieve w) :
    sieveNucleusK w S = ⨅ p : A, (S ⇨ sieveOfVsem p w) ⇨ sieveOfVsem p w := by
  rfl

lemma pullback_sieveNucleusK {w w' : BaseCtx A} (g : w' ⟶ w) (S : Sieve w) :
    (sieveNucleusK w S).pullback g = sieveNucleusK w' (S.pullback g) := by
  simp only [sieveNucleusK_apply, Sieve.pullback_iInf, Sieve.pullback_himp, pullback_sieveOfVsem]

/-- Universal closure operator on `BaseCtx A` internalizing the nucleus `K` (L1513–1521). -/
def universalClosureK (A : Type u) : GrothendieckTopology.UniversalClosureOperator (BaseCtx A) where
  cl w := (sieveNucleusK w).toClosureOperator
  pullback_cl {_ _} g S := (pullback_sieveNucleusK g S).symm

/-- Joyal/Lawvere–Tierney topology `k : Ω ⟶ Ω` on `Functor.sieves (BaseCtx A)` internalizing `K`
(L1517–1521). -/
def lawvereTierneyK (A : Type u) : Presheaf.LawvereTierney (BaseCtx A) :=
  (universalClosureK A).toLawvereTierney

@[simp]
theorem lawvereTierneyK_hom_app (w : (BaseCtx A)ᵒᵖ) (S : Sieve w.unop) :
    (lawvereTierneyK A).hom.app w S =
      ⨅ p : A, (S ⇨ sieveOfVsem p w.unop) ⇨ sieveOfVsem p w.unop := by
  rfl

/-- Grothendieck topology `J_k` on `BaseCtx A` induced by `lawvereTierneyK A` (L1520–1523). -/
def grothendieckTopologyK (A : Type u) : GrothendieckTopology (BaseCtx A) :=
  (universalClosureK A).toGrothendieckTopology

@[simp]
theorem orderIsoLawvereTierney_grothendieckTopologyK :
    (grothendieckTopologyK A).toLawvereTierney = lawvereTierneyK A := by
  apply Presheaf.LawvereTierney.ext
  intro w S
  rw [GrothendieckTopology.toLawvereTierney_hom_app,
    ← GrothendieckTopology.toUniversalClosureOperator_cl_apply,
    ← GrothendieckTopology.orderIsoUniversalClosureOperator_apply]
  change ((GrothendieckTopology.orderIsoUniversalClosureOperator (BaseCtx A))
    ((GrothendieckTopology.orderIsoUniversalClosureOperator (BaseCtx A)).symm
      (universalClosureK A))).cl w.unop S = _
  rw [OrderIso.apply_symm_apply]
  rfl

@[simp, grind =]
theorem mem_grothendieckTopologyK_iff {w : BaseCtx A} {S : Sieve w} :
    S ∈ grothendieckTopologyK A w ↔ sieveNucleusK w S = ⊤ := by
  exact GrothendieckTopology.UniversalClosureOperator.mem_toGrothendieckTopology_iff
    (universalClosureK A) S

private lemma sieveOfSection_himp_terminal (G₁ G₂ : Subfunctor (terminalPresheaf (BaseCtx A)))
    (w : BaseCtx A) :
    (G₁ ⇨ G₂).sieveOfSection (U := op w) (terminalUnit (op w)) =
      G₁.sieveOfSection (U := op w) (terminalUnit (op w)) ⇨
        G₂.sieveOfSection (U := op w) (terminalUnit (op w)) := by
  ext u f
  rw [Sieve.mem_himp_iff]
  change terminalUnit (op u) ∈ (G₁ ⇨ G₂).obj (op u) ↔ _
  rw [Subfunctor.mem_himp_iff]
  exact ⟨fun h v g hg ↦ h g.op hg, fun h v g hg ↦ h g.unop hg⟩

/-- Subfunctor sheafification on `terminalPresheaf (BaseCtx A)` with respect to
`grothendieckTopologyK A` coincides identically with `nucleusKOp` (L1524–1525). -/
@[simp]
theorem sheafify_grothendieckTopologyK_eq_nucleusKOp
    (U : Subfunctor (terminalPresheaf (BaseCtx A))) :
    U.sheafify (grothendieckTopologyK A) = nucleusKOp U := by
  ext w u
  have hu : u = terminalUnit w := by cases u; rfl
  subst hu
  rw [Subfunctor.mem_sheafify_iff, mem_grothendieckTopologyK_iff, ← Sieve.id_mem_iff_eq_top,
    sieveNucleusK_apply]
  have hsieve :
      (⨅ p : A, (U.sieveOfSection (U := op w.unop) (terminalUnit (op w.unop)) ⇨
          sieveOfVsem p w.unop) ⇨ sieveOfVsem p w.unop) =
      (nucleusKOp U).sieveOfSection (U := op w.unop) (terminalUnit (op w.unop)) := by
    ext v f
    simp only [sieveOfVsem_def]
    change (⨅ p : A, ((U.sieveOfSection (U := op w.unop) (terminalUnit (op w.unop)) ⇨
        (vsem (.var p)).sieveOfSection (U := op w.unop) (terminalUnit (op w.unop))) ⇨
        (vsem (.var p)).sieveOfSection (U := op w.unop) (terminalUnit (op w.unop)))) f ↔
      terminalUnit (op v) ∈ (⨅ p : A, (U ⇨ vsem (.var p)) ⇨ vsem (.var p)).obj (op v)
    rw [Subfunctor.iInf_obj, Set.mem_iInter]
    simp only [iInf, Sieve.sInf_apply, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    refine forall_congr' fun p ↦ ?_
    rw [← sieveOfSection_himp_terminal, ← sieveOfSection_himp_terminal]
    rfl
  rw [hsieve]
  rfl

/-- `grothendieckTopologyK`-closed subfunctors of `1` are precisely the `K`-closed subfunctors of
`1` (L1524–1525). -/
theorem isClosed_grothendieckTopologyK_iff {U : Subfunctor (terminalPresheaf (BaseCtx A))} :
    U.IsClosed (grothendieckTopologyK A) ↔ IsKClosed U := by
  rw [Subfunctor.isClosed_iff, sheafify_grothendieckTopologyK_eq_nucleusKOp, isKClosed_iff]

/-- The terminal sheaf `1` in `Sheaf (grothendieckTopologyK A) (Type 0)`. -/
def terminalSheafK (A : Type u) : Sheaf (grothendieckTopologyK A) (Type 0) where
  obj := terminalPresheaf (BaseCtx A)
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro X _ _ _ _
    exact ⟨terminalUnit (op X), fun _ _ _ ↦ rfl, fun t _ ↦ by cases t; rfl⟩

/-- Order isomorphism identifying subobjects of `1` in the sheaf topos
`Sheaf (grothendieckTopologyK A) (Type 0)` with the sublocale `OmegaK A` (L1524–1525). -/
noncomputable def subobjectTerminalSheafKOrderIsoOmegaK (A : Type u) :
    Subobject (terminalSheafK A) ≃o OmegaK A :=
  (Subfunctor.ClosedSubfunctor.orderIsoSubobjectSheaf (terminalSheafK A)).symm.trans
    { toFun := fun G ↦ ⟨G.1, mem_sublocaleK_iff.mpr (isClosed_grothendieckTopologyK_iff.mp G.2)⟩
      invFun := fun U ↦ ⟨U.1, isClosed_grothendieckTopologyK_iff.mpr (mem_sublocaleK_iff.mp U.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

private lemma baseProvable_of_insert_redundantRule (p : A) {D : Base A} :
    ∀ {Q : List A} {r : A}, BaseProvable (insert ⟨[([], p)], p⟩ D) Q r → BaseProvable D Q r := by
  classical
  rintro Q r ⟨d⟩
  have elim : ∀ {P : List A} {s : A},
      BaseDeriv (insert ⟨[([], p)], p⟩ D) P s → BaseDeriv D P s := by
    intro P s d₀
    induction d₀ with
    | var v => exact .var v
    | app R hR _ ih =>
        by_cases h : R = ⟨[([], p)], p⟩
        · subst h; exact ih ⟨0, by simp⟩
        · exact .app R ((Set.mem_insert_iff.mp hR).resolve_left h) ih
  exact ⟨elim d⟩

private def derivPremLen {C : Base A} {P : List A} {r : A} : BaseDeriv C P r → ℕ
  | .var _ => 0
  | .app R _ _ => R.premises.length

private lemma derivPremLen_mono {C D : Base A} (hCD : C ⊆ D) {P : List A} {r : A}
    (d : BaseDeriv C P r) : derivPremLen (d.mono hCD) = derivPremLen d := by
  cases d <;> rfl

/-- Critical negative theorem (L1529–1556): for every atomic proposition `p : A`, the atomic
interpretation presheaf `semAtom p` is **not** a sheaf for `grothendieckTopologyK A`. -/
theorem not_isSheaf_grothendieckTopologyK_semAtom (p : A) :
    ¬ Presieve.IsSheaf (grothendieckTopologyK A) (semAtom p) := by
  intro hSheaf
  let r₀ : BaseRule A := ⟨[], p⟩
  let r₁ : BaseRule A := ⟨[([], p)], p⟩
  let B₀ : Base A := {r₀}
  let B₁ : Base A := insert r₁ B₀
  let w₀ : BaseCtx A := ⟨B₀, []⟩
  let w₁ : BaseCtx A := ⟨B₁, []⟩
  let ι : w₁ ⟶ w₀ := BaseCtx.ofInclusion (Set.subset_insert r₁ B₀) []
  have hcov : Sieve.generate (Presieve.singleton ι) ∈ grothendieckTopologyK A w₀ := by
    rw [mem_grothendieckTopologyK_iff, ← Sieve.id_mem_iff_eq_top, sieveNucleusK_apply]
    have hiInf : ∀ (S : A → Sieve w₀), (⨅ q : A, S q) (𝟙 w₀) ↔ ∀ q : A, S q (𝟙 w₀) := by
      intro S; simp [iInf]
    rw [hiInf]
    intro q
    rw [Sieve.mem_himp_iff]
    intro u g hg
    rw [sieveOfVsem_apply]
    let v : BaseCtx A := ⟨insert r₁ u.base, u.ctx⟩
    let h : v ⟶ u := BaseCtx.ofInclusion (Set.subset_insert r₁ u.base) u.ctx
    let k : v ⟶ w₁ := { le_base := Set.insert_subset_insert g.le_base, substMap := nofun }
    have hcomm : k ≫ ι = h ≫ (g ≫ 𝟙 w₀) := BaseCtx.Hom.ext fun x ↦ nomatch x
    have hmem : Sieve.generate (Presieve.singleton ι) (h ≫ (g ≫ 𝟙 w₀)) :=
      ⟨w₁, k, ι, Presieve.singleton.mk, hcomm⟩
    rw [Sieve.mem_himp_iff] at hg
    exact baseProvable_of_insert_redundantRule p (hg h hmem)
  have hfor := hSheaf.isSheafFor (Presieve.singleton ι) hcov
  let d₀ : BaseDeriv B₁ [] p := .app0 r₀ (Set.mem_insert_of_mem _ rfl) rfl
  let d₂ : (semAtom p).obj (op w₁) :=
    BaseDeriv.app r₁ (Set.mem_insert _ _) fun | ⟨0, _⟩ => d₀
  let x : Presieve.FamilyOfElements (semAtom p) (Presieve.singleton ι) :=
    fun _ _ hf ↦ by cases hf; exact d₂
  have hx : x.Compatible := by
    intro _ _ _ g₁ g₂ _ _ hf₁ hf₂ _
    cases hf₁; cases hf₂
    have hg : g₁ = g₂ := BaseCtx.Hom.ext fun v ↦ nomatch v
    rw [hg]
  obtain ⟨t, ht, _⟩ := hfor x hx
  have hamalg : (semAtom p).map ι.op t = d₂ := ht ι Presieve.singleton.mk
  cases t with
  | var v => nomatch v
  | app R hR args =>
      have hR₀ : R = r₀ := hR
      have happ := congrArg derivPremLen hamalg
      have hL : derivPremLen ((semAtom _).map ι.op (BaseDeriv.app R hR args)) = 0 := by
        change derivPremLen ((BaseDeriv.app R hR args).mono ι.le_base) = 0
        rw [derivPremLen_mono, derivPremLen, hR₀]
        rfl
      have hR2 : derivPremLen d₂ = 1 := rfl
      rw [hL, hR2] at happ
      exact Nat.zero_ne_one happ

/-- Two-atom specialization (L1531): `semAtom b` is not a `grothendieckTopologyK Bool`-sheaf for
either atom `b : Bool`. -/
theorem not_isSheaf_grothendieckTopologyK_semAtom_bool (b : Bool) :
    ¬ Presieve.IsSheaf (grothendieckTopologyK Bool) (semAtom b) :=
  not_isSheaf_grothendieckTopologyK_semAtom b

/-- First minimal 2-atom base `\{\Rightarrow p, \Rightarrow q\}` on `Bool` (`p = false`,
`q = true`, L1543, L1548). -/
def twoAtomBase1 : Base Bool := {⟨[], false⟩, ⟨[], true⟩}

/-- Second minimal 2-atom base `\{\Rightarrow q, q \Rightarrow p\}` on `Bool` (L1545, L1550). -/
def twoAtomBase2 : Base Bool := {⟨[], true⟩, ⟨[([], true)], false⟩}

/-- Third minimal 2-atom base `\{\Rightarrow p, p \Rightarrow q\}` on `Bool` (L1544). -/
def twoAtomBase3 : Base Bool := {⟨[], false⟩, ⟨[([], false)], true⟩}

/-- Explicit witness of the 2-atom phenomenon in L1542–1555: `twoAtomBase1`, `twoAtomBase2`, and
`twoAtomBase3` all validate both atoms `false` and `true`, while `twoAtomBase1` and `twoAtomBase2`
induce distinct derivations of `false` on `twoAtomBase1 ∪ twoAtomBase2` and their intersection
`twoAtomBase1 ∩ twoAtomBase2` proves no derivation of `false`. -/
theorem twoAtomBases_distinct_proofs_and_no_common_proof :
    (∀ b : Bool, BValid twoAtomBase1 (.var b) ∧ BValid twoAtomBase2 (.var b) ∧
      BValid twoAtomBase3 (.var b)) ∧
    (∃ (d₁ : BaseDeriv twoAtomBase1 [] false) (d₂ : BaseDeriv twoAtomBase2 [] false),
      d₁.mono Set.subset_union_left ≠ d₂.mono Set.subset_union_right) ∧
    IsEmpty (BaseDeriv (twoAtomBase1 ∩ twoAtomBase2) [] false) := by
  let dt₂ : BaseDeriv twoAtomBase2 [] true := .app0 ⟨[], true⟩ (Or.inl rfl) rfl
  let df₃ : BaseDeriv twoAtomBase3 [] false := .app0 ⟨[], false⟩ (Or.inl rfl) rfl
  refine ⟨fun b ↦ ?_, ?_, ⟨fun d ↦ ?_⟩⟩
  · cases b
    · refine ⟨⟨.app0 ⟨[], false⟩ (Or.inl rfl) rfl⟩,
        ⟨.app ⟨[([], true)], false⟩ (Or.inr rfl) fun | ⟨0, _⟩ => dt₂⟩,
        ⟨df₃⟩⟩
    · refine ⟨⟨.app0 ⟨[], true⟩ (Or.inr rfl) rfl⟩,
        ⟨dt₂⟩,
        ⟨.app ⟨[([], false)], true⟩ (Or.inr rfl) fun | ⟨0, _⟩ => df₃⟩⟩
  · refine ⟨.app0 ⟨[], false⟩ (Or.inl rfl) rfl,
      .app ⟨[([], true)], false⟩ (Or.inr rfl) (fun | ⟨0, _⟩ => dt₂), ?_⟩
    intro heq
    have hlen := congrArg derivPremLen heq
    rw [derivPremLen_mono, derivPremLen_mono] at hlen
    exact Nat.zero_ne_one hlen
  · generalize hc : false = c at d
    cases d with
    | var v => nomatch v
    | app R hR _ =>
        rcases hR with ⟨h1, h2⟩
        simp only [twoAtomBase1, twoAtomBase2, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
        rcases h1 with rfl | rfl
        · simp at h2
        · simp at hc

end SheafModel

end Papers.arxiv_2302_09031
