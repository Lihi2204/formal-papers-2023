module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, James Walsh, "A theory
   satisfying a strong version of Tennenbaum's theorem", arXiv:2309.11598v1,
   https://arxiv.org/abs/2309.11598v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Interpretation.InterpretationBridges
public import Papers.arxiv_2309_11598.BiInterpretabilityTheory

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Example 5.2: Bi-Interpretability Fails to Preserve Mutual Algebraicity

This module formalizes the arbitrary-model bi-interpretability and mutual-algebraicity separation
of Section 5.1, Example 5.2 (`main.tex` lines 840--846) of Patrick Lutz and James Walsh, *"A theory
satisfying a strong version of Tennenbaum's theorem"* (`arXiv:2309.11598v1`), under standard Lean
axioms (building on the theories and bridges in `BiInterpretabilityTheory.lean`):

1. **Arbitrary-model interpretations (`forgetSortInterp`, `pairCodingInterp`)**:
   - `forgetSortInterp` interprets `SortU M' ⊨ infSetTheory` inside EVERY `M' ⊨ pairProjTheory`
     and preserves entailment (`entails_forgetSortInterp_translateSentence`).
   - `pairCodingInterp` interprets `PairProjCarrier M ⊨ pairProjTheory` inside `M × M` for EVERY
     `M ⊨ infSetTheory`, with syntactic sentence translation `pairCodingTranslateSentence`
     preserving entailment (`entails_pairCodingTranslateSentence`).
2. **Definable round-trip isomorphisms on arbitrary models**:
   - Parameter-free definable round-trip graph formulas (`roundTripUFormula` and
     `roundTripPairProjFormula`) witness definable isomorphisms
     `roundTripUEquiv M : M ≃[Language.empty] SortU (PairProjCarrier M)` and
     `pairProjRoundTripEquiv M' : M' ≃[pairProjLang] PairProjCarrier (SortU M')` across every
     model `M ⊨ infSetTheory` and `M' ⊨ pairProjTheory`, together with first-order graph-bijection
     entailments (`entails_roundTripUGraphBijSentence`, `entails_roundTripPairProjBijSentence`).
3. **Failure of mutual algebraicity on models of `pairProjTheory` and
   `pairProjUnifiedTheory`**:
   - Neither $f(x_1) = x_0$ (`projFEqFormula`) nor $\mathrm{isV}(x_1) \land f(x_1) = x_0$
     (`isVProjFEqFormula`) is equivalent to a Boolean combination of mutually algebraic formulas in
     any `M' ⊨ pairProjTheory`, so `¬ Structure.IsMutuallyAlgebraic pairProjLang M'`
     (`not_isMutuallyAlgebraic_of_models_pairProjTheory`) and
     `¬ Structure.IsMutuallyAlgebraic pairProjMSLang.unifySorts W` for every
     `W ⊨ pairProjUnifiedTheory` (`not_isMutuallyAlgebraic_of_models_pairProjUnifiedTheory`),
     witnessed jointly on `ℕ` by `exists_biInterpretable_ma_separation_witness`.

## Source correspondence

- `main.tex` (`arXiv:2309.11598v1`), Example 5.2 (`L840--846`).
-/

public section

namespace Papers.arxiv_2309_11598

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language

universe u v w

/-! ### 1. Arbitrary-Model Bi-Interpretability (`forgetSortInterp` and `pairCodingInterp`) -/

/-- One-dimensional syntactic interpretation `forgetSortInterp` recovering $(U, =)$ from a
`pairProjLang`-structure by restricting to `isU` and forgetting `isV`, `projF`, `projG`. -/
def forgetSortInterp : pairProjLang.SyntacticInterpretation Language.empty where
  domFormula := Relations.formula (L := pairProjLang) PairProjRel.isU ![Term.var 0]
  eqFormula := (Term.var 0).equal (Term.var 1)
  funFormula f := Empty.elim f
  relFormula r := Empty.elim r

/-- Membership in `forgetSortInterp.domSet M'` characterizes `isU` in any
`pairProjLang`-structure. -/
lemma mem_forgetSortInterp_domSet_iff {M' : Type w} [pairProjLang.Structure M'] (m : M') :
    m ∈ forgetSortInterp.domSet M' ↔
      Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m] := by
  rw [SyntacticInterpretation.mem_domSet_iff, Formula.boundedFormula_realize_eq_realize]
  change (Relations.formula (L := pairProjLang) PairProjRel.isU ![Term.var 0]).Realize
    (fun _ : Fin 1 ↦ m) ↔ _
  rw [Formula.realize_rel]
  have hvec : (fun i : Fin 1 ↦
      Term.realize (L := pairProjLang) (fun _ : Fin 1 ↦ m) (![Term.var 0] i)) = ![m] := by
    ext i; rw [Fin.eq_zero i]; rfl
  rw [hvec]

/-- Coordinate map `M' → SortU M'` restricting to `Subtype.mk` on `isU` (and defaulting on `isV`
via nonemptiness of `SortU M'`). -/
noncomputable def forgetCoordOf (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] (m : M') : SortU M' := by
  classical
  have : Nonempty (SortU M') := (infinite_sortU_of_models_pairProjTheory M').nonempty
  exact if hm : Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m] then ⟨m, hm⟩
    else Classical.arbitrary (SortU M')

/-- On `PairProjCarrier U`, coordinate projection `PairProjCarrier U → U` agrees with
`(Sum.inl)⁻¹` on sort `U`. -/
def forgetCoord {U : Type w} : PairProjCarrier U → U
  | Sum.inl u => u
  | Sum.inr v => v.1.1

/-- For EVERY `M' ⊨ pairProjTheory`, `forgetSortInterp` semantically interprets
`(SortU M', =) ⊨ infSetTheory` inside `M'`. -/
theorem forgetSortInterp_interprets_model (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] [Language.empty.Structure (SortU M')] :
    forgetSortInterp.Interprets M' (SortU M') (forgetCoordOf M') := by
  classical
  have : Nonempty (SortU M') := (infinite_sortU_of_models_pairProjTheory M').nonempty
  refine ⟨fun u ↦ ⟨u.1, (mem_forgetSortInterp_domSet_iff u.1).mpr u.2, ?_⟩,
    fun {a₁ a₂} ha₁ ha₂ ↦ ?_, fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  · simp [forgetCoordOf, u.2]
  · rw [mem_forgetSortInterp_domSet_iff] at ha₁ ha₂
    simp only [forgetSortInterp, forgetCoordOf, Term.equal,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Term.realize_var, Sum.elim_inl,
      Function.comp_apply, Fin.cases_zero]
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
    split_ifs
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- For EVERY `M' ⊨ pairProjTheory`, `SortU M'` is empty-interpretable in `M'`. -/
theorem emptyInterpretable_sortU_of_models (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] [Language.empty.Structure (SortU M')] :
    EmptyInterpretable Language.empty (SortU M') pairProjLang M' :=
  (forgetSortInterp_interprets_model M').emptyInterpretable

/-- Concrete specialization: `forgetSortInterp` interprets `(U, =)` inside `PairProjCarrier U`
along `forgetCoord`. -/
theorem forgetSortInterp_interprets (U : Type w) :
    @SyntacticInterpretation.Interprets pairProjLang Language.empty forgetSortInterp
      (PairProjCarrier U) _ U Language.emptyStructure forgetCoord := by
  let _ : Language.empty.Structure U := Language.emptyStructure
  refine ⟨fun u ↦ ⟨Sum.inl u, (mem_forgetSortInterp_domSet_iff _).mpr rfl, rfl⟩,
    fun {a₁ a₂} ha₁ ha₂ ↦ ?_, fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  rw [mem_forgetSortInterp_domSet_iff] at ha₁ ha₂
  rcases a₁ with u₁ | v₁; swap; · cases ha₁
  rcases a₂ with u₂ | v₂; swap; · cases ha₂
  simp only [forgetSortInterp, forgetCoord, Term.equal,
    BoundedFormula.realize_bdEqual, Term.realize_relabel, Term.realize_var, Sum.elim_inl,
    Function.comp_apply, Fin.cases_zero]
  rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
  exact ⟨fun h ↦ Sum.inl.inj h, fun h ↦ congrArg Sum.inl h⟩

/-- Sentence-translation soundness along `forgetSortInterp` for every `M' ⊨ pairProjTheory`. -/
theorem realize_forgetSortInterp_translateSentence_iff (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] [Language.empty.Structure (SortU M')]
    (σ : Language.empty.Sentence) :
    (forgetSortInterp.translateSentence σ).Realize M' ↔ σ.Realize (SortU M') :=
  forgetSortInterp.realize_translateSentence_iff (forgetSortInterp_interprets_model M') σ

/-- Every semantic consequence of `infSetTheory` translates to a semantic consequence of
`pairProjTheory` under `forgetSortInterp`. -/
theorem entails_forgetSortInterp_translateSentence {σ : Language.empty.Sentence}
    (hσ : infSetTheory ⊨ᵇ σ) :
    pairProjTheory ⊨ᵇ forgetSortInterp.translateSentence σ := by
  rw [Theory.models_sentence_iff] at hσ ⊢
  intro M'
  let _ : Language.empty.Structure (SortU M'.Carrier) := Language.emptyStructure
  have : Nonempty (SortU M'.Carrier) :=
    (infinite_sortU_of_models_pairProjTheory M'.Carrier).nonempty
  have : (SortU M'.Carrier) ⊨ infSetTheory := sortU_models_infSetTheory M'.Carrier
  exact (realize_forgetSortInterp_translateSentence_iff M'.Carrier σ).mpr
    (hσ ⟨SortU M'.Carrier⟩)

/-- Two-dimensional syntactic interpretation `pairCodingInterp` constructing `PairProjCarrier M`
inside $M \times M$ over `Language.empty`, with diagonal pairs $(x, x)$ forming sort $U$,
off-diagonal pairs $(x, y)$ ($x \ne y$) forming sort $V$, $f(x, y) = (x, x)$, and
$g(x, y) = (y, y)$. -/
def pairCodingInterp : Language.empty.SyntacticInterpretationD pairProjLang 2 where
  domFormula := ⊤
  eqFormula :=
    ((Term.var ((0, 0) : Fin 2 × Fin 2)).equal (Term.var (1, 0))) ⊓
      ((Term.var (0, 1)).equal (Term.var (1, 1)))
  funFormula
    | .projF =>
      ((Term.var ((Sum.inr 0, 0) : (Fin 1 ⊕ Fin 1) × Fin 2)).equal
        (Term.var (Sum.inl 0, 0))) ⊓
      ((Term.var (Sum.inr 0, 1)).equal (Term.var (Sum.inl 0, 0)))
    | .projG =>
      ((Term.var ((Sum.inr 0, 0) : (Fin 1 ⊕ Fin 1) × Fin 2)).equal
        (Term.var (Sum.inl 0, 1))) ⊓
      ((Term.var (Sum.inr 0, 1)).equal (Term.var (Sum.inl 0, 1)))
  relFormula
    | .isU => (Term.var ((0, 0) : Fin 1 × Fin 2)).equal (Term.var (0, 1))
    | .isV => ∼((Term.var ((0, 0) : Fin 1 × Fin 2)).equal (Term.var (0, 1)))

/-- Bijection `(Fin 2 → U) ≃ PairProjCarrier U` sending $(x, x)$ to `Sum.inl x` and $(x, y)$ with
$x \ne y$ to `Sum.inr ⟨(x, y), hxy⟩`. -/
noncomputable def pairCodingEquiv (U : Type w) : (Fin 2 → U) ≃ PairProjCarrier U where
  toFun p := by classical exact if h : p 0 = p 1 then Sum.inl (p 0) else Sum.inr ⟨(p 0, p 1), h⟩
  invFun | Sum.inl u => ![u, u] | Sum.inr v => ![v.1.1, v.1.2]
  left_inv p := by
    classical dsimp only; split_ifs with h <;> ext i <;> fin_cases i <;> simp_all
  right_inv m := by
    classical
    rcases m with u | ⟨⟨x, y⟩, hxy⟩
    · simp
    · simp [hxy]

/-- `pairCodingInterp` semantically interprets `PairProjCarrier U` inside $(U, =)^2$ along
`pairCodingEquiv U`. -/
theorem pairCodingInterp_interprets (U : Type w) [Language.empty.Structure U] :
    pairCodingInterp.Interprets U (PairProjCarrier U) (pairCodingEquiv U) := by
  classical
  have hprojF (p : Fin 2 → U) :
      Structure.funMap (L := pairProjLang) PairProjFunc.projF ![pairCodingEquiv U p] =
        Sum.inl (p 0) := by
    simp only [pairCodingEquiv, Equiv.coe_fn_mk]; split_ifs <;> rfl
  have hprojG (p : Fin 2 → U) :
      Structure.funMap (L := pairProjLang) PairProjFunc.projG ![pairCodingEquiv U p] =
        Sum.inl (p 1) := by
    simp only [pairCodingEquiv, Equiv.coe_fn_mk]
    split_ifs with h <;> [exact congrArg Sum.inl h; rfl]
  have hInlEq (u : U) (y : Fin 2 → U) :
      Sum.inl u = pairCodingEquiv U y ↔ y 0 = u ∧ y 1 = u := by
    rw [← (pairCodingEquiv U).symm_apply_eq]; change ![u, u] = y ↔ y 0 = u ∧ y 1 = u
    exact ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
      fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩
  refine ⟨fun b ↦ ⟨(pairCodingEquiv U).symm b, by simp [pairCodingInterp],
      (pairCodingEquiv U).apply_symm_apply b⟩,
    fun {a₁ a₂} _ _ ↦ ?_, fun {m} f zs y _ _ ↦ ?_, fun {m} r zs _ ↦ ?_⟩
  · rw [(pairCodingEquiv U).apply_eq_iff_eq]
    simp only [pairCodingInterp, BoundedFormula.realize_inf, Term.equal,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Term.realize_var, Sum.elim_inl,
      Function.comp_apply, Function.uncurry_apply_pair, Fin.cases_zero,
      show Fin.cases a₁ (fun _ : Fin 1 ↦ a₂) 1 = a₂ from rfl]
    exact ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption,
      fun h ↦ ⟨congrFun h 0, congrFun h 1⟩⟩
  · have hvec1 (u : Fin 1 → Fin 2 → U) :
        (pairCodingEquiv U ∘ u) = ![pairCodingEquiv U (u 0)] := by
      ext i; rw [Fin.eq_zero i]; rfl
    cases f
    · rw [hvec1 zs, hprojF (zs 0), hInlEq (zs 0 0) y]
      simp [pairCodingInterp, Term.equal, Term.realize]
    · rw [hvec1 zs, hprojG (zs 0), hInlEq (zs 0 1) y]
      simp [pairCodingInterp, Term.equal, Term.realize]
  · have hvec1 (u : Fin 1 → Fin 2 → U) :
        (pairCodingEquiv U ∘ u) = ![pairCodingEquiv U (u 0)] := by
      ext i; rw [Fin.eq_zero i]; rfl
    cases r with
    | isU =>
      rw [hvec1 zs]; simp only [pairCodingInterp, Term.equal, BoundedFormula.realize_bdEqual,
        Term.realize_relabel, Term.realize_var, Sum.elim_inl, Function.comp_apply,
        Function.uncurry_apply_pair]
      change zs 0 0 = zs 0 1 ↔ (pairCodingEquiv U (zs 0)).isLeft = true
      simp only [pairCodingEquiv, Equiv.coe_fn_mk]; split_ifs with h <;> simp [h]
    | isV =>
      rw [hvec1 zs]; simp only [pairCodingInterp, BoundedFormula.realize_not, Term.equal,
        BoundedFormula.realize_bdEqual, Term.realize_relabel, Term.realize_var, Sum.elim_inl,
        Function.comp_apply, Function.uncurry_apply_pair]
      change zs 0 0 ≠ zs 0 1 ↔ (pairCodingEquiv U (zs 0)).isRight = true
      simp only [pairCodingEquiv, Equiv.coe_fn_mk]; split_ifs with h <;> simp [h]

/-- For EVERY `M ⊨ infSetTheory`, `PairProjCarrier M` is empty-interpretable in `M`. -/
theorem emptyInterpretable_pairProjCarrier_of_models (M : Type w) [Language.empty.Structure M] :
    EmptyInterpretable pairProjLang (PairProjCarrier M) Language.empty M :=
  (pairCodingInterp_interprets M).emptyInterpretable

private def pairIdx0 {k : ℕ} (j : Fin k) : Fin (2 * k) := ⟨2 * j.1, by omega⟩
private def pairIdx1 {k : ℕ} (j : Fin k) : Fin (2 * k) := ⟨2 * j.1 + 1, by omega⟩

private def pairTermCoords {α : Type*} {k : ℕ} :
    pairProjLang.Term (α ⊕ Fin k) →
      Language.empty.Term ((α × Fin 2) ⊕ Fin (2 * k)) ×
        Language.empty.Term ((α × Fin 2) ⊕ Fin (2 * k))
  | .var (Sum.inl a) => (.var (Sum.inl (a, 0)), .var (Sum.inl (a, 1)))
  | .var (Sum.inr j) => (.var (Sum.inr (pairIdx0 j)), .var (Sum.inr (pairIdx1 j)))
  | .func .projF ts =>
    let p := pairTermCoords (ts 0)
    (p.1, p.1)
  | .func .projG ts =>
    let p := pairTermCoords (ts 0)
    (p.2, p.2)

private lemma realize_pairTermCoords {M : Type w} [Language.empty.Structure M]
    {α : Type*} {k : ℕ} (v : α → Fin 2 → M) (xs : Fin (2 * k) → M)
    (bxs : Fin k → Fin 2 → M)
    (hb : ∀ j : Fin k, xs (pairIdx0 j) = bxs j 0 ∧ xs (pairIdx1 j) = bxs j 1)
    (t : pairProjLang.Term (α ⊕ Fin k)) :
    pairCodingEquiv M
        ![(pairTermCoords t).1.realize (Sum.elim (fun p ↦ v p.1 p.2) xs),
          (pairTermCoords t).2.realize (Sum.elim (fun p ↦ v p.1 p.2) xs)] =
      t.realize (Sum.elim (fun a ↦ pairCodingEquiv M (v a))
        (fun j ↦ pairCodingEquiv M (bxs j))) := by
  classical
  induction t with
  | var x =>
    cases x with
    | inl a =>
      dsimp only [pairTermCoords, Term.realize_var]
      refine congrArg (pairCodingEquiv M) ?_
      ext i; fin_cases i <;> rfl
    | inr j =>
      dsimp only [pairTermCoords, Term.realize_var]
      refine congrArg (pairCodingEquiv M) ?_
      ext i; fin_cases i
      · exact (hb j).1
      · exact (hb j).2
  | @func l f ts ih =>
    match l, f with
    | 0, f => exact nomatch f
    | _ + 2, f => exact nomatch f
    | 1, .projF =>
      change pairCodingEquiv M ![(pairTermCoords (ts 0)).1.realize _,
          (pairTermCoords (ts 0)).1.realize _] =
        Structure.funMap (L := pairProjLang) PairProjFunc.projF
          ![(ts 0).realize (Sum.elim (fun a ↦ pairCodingEquiv M (v a))
            (fun j ↦ pairCodingEquiv M (bxs j)))]
      rw [← ih 0]
      generalize (pairTermCoords (ts 0)).1.realize (Sum.elim (fun p ↦ v p.1 p.2) xs) = x₁
      generalize (pairTermCoords (ts 0)).2.realize (Sum.elim (fun p ↦ v p.1 p.2) xs) = x₂
      simp only [pairCodingEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h12 : x₁ = x₂ <;> simp [h12, Structure.funMap]
    | 1, .projG =>
      change pairCodingEquiv M ![(pairTermCoords (ts 0)).2.realize _,
          (pairTermCoords (ts 0)).2.realize _] =
        Structure.funMap (L := pairProjLang) PairProjFunc.projG
          ![(ts 0).realize (Sum.elim (fun a ↦ pairCodingEquiv M (v a))
            (fun j ↦ pairCodingEquiv M (bxs j)))]
      rw [← ih 0]
      generalize (pairTermCoords (ts 0)).1.realize (Sum.elim (fun p ↦ v p.1 p.2) xs) = x₁
      generalize (pairTermCoords (ts 0)).2.realize (Sum.elim (fun p ↦ v p.1 p.2) xs) = x₂
      simp only [pairCodingEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h12 : x₁ = x₂ <;> simp [h12, Structure.funMap]

/-- Purely syntactic translation of a `pairProjLang`-bounded formula into `Language.empty` along
the 2-dimensional pair interpretation `pairCodingInterp`. -/
def pairCodingTranslateFormula {α : Type*} :
    ∀ {k : ℕ}, pairProjLang.BoundedFormula α k →
      Language.empty.BoundedFormula (α × Fin 2) (2 * k)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    let p₁ := pairTermCoords t₁
    let p₂ := pairTermCoords t₂
    (p₁.1.bdEqual p₂.1) ⊓ (p₁.2.bdEqual p₂.2)
  | _, .rel .isU ts =>
    let p := pairTermCoords (ts 0)
    p.1.bdEqual p.2
  | _, .rel .isV ts =>
    let p := pairTermCoords (ts 0)
    ∼(p.1.bdEqual p.2)
  | _, .imp φ₁ φ₂ => (pairCodingTranslateFormula φ₁).imp (pairCodingTranslateFormula φ₂)
  | _, .all φ => (pairCodingTranslateFormula φ).all.all

/-- Purely syntactic pullback translation of a `pairProjLang`-sentence into `Language.empty` along
`pairCodingInterp`. -/
def pairCodingTranslateSentence (σ : pairProjLang.Sentence) : Language.empty.Sentence :=
  Formula.relabel (fun p : Empty × Fin 2 ↦ p.1)
    (pairCodingTranslateFormula (k := 0) σ : Language.empty.Formula (Empty × Fin 2))

private lemma snoc_snoc_pairIdx {M : Type*} {k : ℕ} (xs : Fin (2 * k) → M)
    (bxs : Fin k → Fin 2 → M)
    (hb : ∀ j : Fin k, xs (pairIdx0 j) = bxs j 0 ∧ xs (pairIdx1 j) = bxs j 1)
    (x₀ x₁ : M) :
    ∀ j : Fin (k + 1),
      Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs x₀) x₁ (pairIdx0 j) =
        Fin.snoc (α := fun _ ↦ Fin 2 → M) bxs ![x₀, x₁] j 0 ∧
      Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs x₀) x₁ (pairIdx1 j) =
        Fin.snoc (α := fun _ ↦ Fin 2 → M) bxs ![x₀, x₁] j 1 := by
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · constructor
    · rw [show pairIdx0 (Fin.last k) = (Fin.last (2 * k)).castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]; rfl
    · rw [show pairIdx1 (Fin.last k) = Fin.last (2 * k + 1) from rfl,
        Fin.snoc_last, Fin.snoc_last]; rfl
  · have hlt0 : 2 * i.1 < 2 * k := by omega
    have hlt1 : 2 * i.1 + 1 < 2 * k := by omega
    have h1 : pairIdx0 (i.castSucc) = ((⟨2 * i.1, hlt0⟩ : Fin (2 * k)).castSucc).castSucc := rfl
    have h2 : pairIdx1 (i.castSucc) = ((⟨2 * i.1 + 1, hlt1⟩ : Fin (2 * k)).castSucc).castSucc :=
      rfl
    rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      Fin.snoc_castSucc]
    exact hb i

private lemma realize_pairCodingTranslateFormula_iff {M : Type w} [Language.empty.Structure M]
    {α : Type*} :
    ∀ {k : ℕ} (φ : pairProjLang.BoundedFormula α k) (v : α → Fin 2 → M)
      (xs : Fin (2 * k) → M) (bxs : Fin k → Fin 2 → M),
      (∀ j : Fin k, xs (pairIdx0 j) = bxs j 0 ∧ xs (pairIdx1 j) = bxs j 1) →
      ((pairCodingTranslateFormula φ).Realize (fun p ↦ v p.1 p.2) xs ↔
        φ.Realize (fun a ↦ pairCodingEquiv M (v a)) (fun j ↦ pairCodingEquiv M (bxs j))) := by
  intro k φ
  induction φ with
  | falsum => intro _ _ _ _; exact Iff.rfl
  | @equal k t₁ t₂ =>
    intro v xs bxs hb
    have h1 := realize_pairTermCoords v xs bxs hb t₁
    have h2 := realize_pairTermCoords v xs bxs hb t₂
    simp only [pairCodingTranslateFormula, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual]
    change _ ↔ t₁.realize (Sum.elim (fun a ↦ pairCodingEquiv M (v a))
        (fun j ↦ pairCodingEquiv M (bxs j))) =
      t₂.realize (Sum.elim (fun a ↦ pairCodingEquiv M (v a))
        (fun j ↦ pairCodingEquiv M (bxs j)))
    rw [← h1, ← h2, (pairCodingEquiv M).apply_eq_iff_eq]
    constructor
    · rintro ⟨ha, hb'⟩; ext i; fin_cases i <;> simp [ha, hb']
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  | @rel k l R ts =>
    intro v xs bxs hb
    cases R with
    | isU =>
      have h0 := realize_pairTermCoords v xs bxs hb (ts 0)
      simp only [pairCodingTranslateFormula, BoundedFormula.realize_bdEqual]
      change _ ↔ Structure.RelMap (L := pairProjLang) PairProjRel.isU
        (fun i : Fin 1 ↦ Term.realize (Sum.elim (fun a ↦ pairCodingEquiv M (v a))
          (fun j ↦ pairCodingEquiv M (bxs j))) (ts i))
      have hvec : (fun i : Fin 1 ↦
          Term.realize (Sum.elim (fun a ↦ pairCodingEquiv M (v a))
            (fun j ↦ pairCodingEquiv M (bxs j))) (ts i)) =
          ![(ts 0).realize (Sum.elim (fun a ↦ pairCodingEquiv M (v a))
            (fun j ↦ pairCodingEquiv M (bxs j)))] := by
        ext i; rw [Fin.eq_zero i]; rfl
      rw [hvec, ← h0]
      change _ ↔ (pairCodingEquiv M _).isLeft = true
      classical simp only [pairCodingEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      split_ifs with h <;> simp [h]
    | isV =>
      have h0 := realize_pairTermCoords v xs bxs hb (ts 0)
      simp only [pairCodingTranslateFormula, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual]
      change _ ↔ Structure.RelMap (L := pairProjLang) PairProjRel.isV
        (fun i : Fin 1 ↦ Term.realize (Sum.elim (fun a ↦ pairCodingEquiv M (v a))
          (fun j ↦ pairCodingEquiv M (bxs j))) (ts i))
      have hvec : (fun i : Fin 1 ↦
          Term.realize (Sum.elim (fun a ↦ pairCodingEquiv M (v a))
            (fun j ↦ pairCodingEquiv M (bxs j))) (ts i)) =
          ![(ts 0).realize (Sum.elim (fun a ↦ pairCodingEquiv M (v a))
            (fun j ↦ pairCodingEquiv M (bxs j)))] := by
        ext i; rw [Fin.eq_zero i]; rfl
      rw [hvec, ← h0]
      change _ ↔ (pairCodingEquiv M _).isRight = true
      classical simp only [pairCodingEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      split_ifs with h <;> simp [h]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro v xs bxs hb
    simp only [pairCodingTranslateFormula, BoundedFormula.realize_imp]
    exact imp_congr (ih₁ v xs bxs hb) (ih₂ v xs bxs hb)
  | @all k φ ih =>
    intro v xs bxs hb
    simp only [pairCodingTranslateFormula, BoundedFormula.realize_all]
    constructor
    · intro h z
      obtain ⟨p, rfl⟩ := (pairCodingEquiv M).surjective z
      have hres := (ih v (Fin.snoc (Fin.snoc xs (p 0)) (p 1))
        (Fin.snoc (α := fun _ ↦ Fin 2 → M) bxs ![p 0, p 1])
        (snoc_snoc_pairIdx xs bxs hb (p 0) (p 1))).mp (h (p 0) (p 1))
      have hcomp : (fun j : Fin (k + 1) ↦
          pairCodingEquiv M (Fin.snoc (α := fun _ ↦ Fin 2 → M) bxs ![p 0, p 1] j)) =
          Fin.snoc (fun j : Fin k ↦ pairCodingEquiv M (bxs j)) (pairCodingEquiv M p) := by
        ext j; refine Fin.lastCases ?_ (fun i ↦ by simp) j
        simp only [Fin.snoc_last]; congr 1; ext i; fin_cases i <;> rfl
      rwa [hcomp] at hres
    · intro h x₀ x₁
      have hres := h (pairCodingEquiv M ![x₀, x₁])
      have hcomp : Fin.snoc (fun j : Fin k ↦ pairCodingEquiv M (bxs j))
          (pairCodingEquiv M ![x₀, x₁]) =
          fun j : Fin (k + 1) ↦
            pairCodingEquiv M (Fin.snoc (α := fun _ ↦ Fin 2 → M) bxs ![x₀, x₁] j) := by
        ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j
      rw [hcomp] at hres
      exact (ih v (Fin.snoc (Fin.snoc xs x₀) x₁)
        (Fin.snoc (α := fun _ ↦ Fin 2 → M) bxs ![x₀, x₁])
        (snoc_snoc_pairIdx xs bxs hb x₀ x₁)).mpr hres

/-- Sentence-translation soundness along `pairCodingTranslateSentence` for every
`Language.empty`-structure `M`. -/
theorem realize_pairCodingTranslateSentence_iff (M : Type w) [Language.empty.Structure M]
    (σ : pairProjLang.Sentence) :
    (pairCodingTranslateSentence σ).Realize M ↔ σ.Realize (PairProjCarrier M) := by
  rw [pairCodingTranslateSentence, Sentence.Realize, Formula.realize_relabel, Formula.Realize]
  have h := realize_pairCodingTranslateFormula_iff (M := M) σ
    (fun e : Empty ↦ (Empty.elim e : Fin 2 → M))
    (Fin.elim0 : Fin (2 * 0) → M) (Fin.elim0 : Fin 0 → Fin 2 → M) (fun j ↦ j.elim0)
  have hL : (default : Empty → M) ∘ (fun p : Empty × Fin 2 ↦ p.1) =
      fun p : Empty × Fin 2 ↦ (Empty.elim p.1 : Fin 2 → M) p.2 := by
    ext ⟨e, _⟩; exact e.elim
  have hL2 : (default : Fin 0 → M) = (Fin.elim0 : Fin (2 * 0) → M) := Subsingleton.elim _ _
  have hR : (fun a : Empty ↦ pairCodingEquiv M (Empty.elim a)) =
      (default : Empty → PairProjCarrier M) := by
    ext e; exact e.elim
  have hfin : (fun j : Fin 0 ↦ pairCodingEquiv M (Fin.elim0 j)) =
      (default : Fin 0 → PairProjCarrier M) := Subsingleton.elim _ _
  rw [hL, hL2, h]
  simp only [hR, hfin]
  exact Eq.to_iff (congrArg (BoundedFormula.Realize σ default) (Subsingleton.elim _ _))

/-- Every semantic consequence of `pairProjTheory` translates to a semantic consequence of
`infSetTheory` under `pairCodingTranslateSentence`. -/
theorem entails_pairCodingTranslateSentence {σ : pairProjLang.Sentence}
    (hσ : pairProjTheory ⊨ᵇ σ) :
    infSetTheory ⊨ᵇ pairCodingTranslateSentence σ := by
  rw [Theory.models_sentence_iff] at hσ ⊢
  intro M
  have : M.Carrier ⊨ infSetTheory := M.is_model
  have : PairProjCarrier M.Carrier ⊨ pairProjTheory :=
    pairProjCarrier_models_pairProjTheory M.Carrier
  exact (realize_pairCodingTranslateSentence_iff M.Carrier σ).mpr (hσ ⟨PairProjCarrier M.Carrier⟩)

/-! ### 2. Definable Round-Trip Isomorphisms on Arbitrary Models (Bi-Interpretability) -/

/-- Canonical `Language.empty`-isomorphism `M ≃[Language.empty] SortU (PairProjCarrier M)`
induced by the round-trip composition $M \mapsto \mathrm{PairProjCarrier}(M) \mapsto U$. -/
def roundTripUEquiv (M : Type w) [Language.empty.Structure M]
    [Language.empty.Structure (SortU (PairProjCarrier M))] :
    M ≃[Language.empty] SortU (PairProjCarrier M) where
  toFun u := ⟨Sum.inl u, rfl⟩
  invFun x := forgetCoord x.1
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨u | v, hx⟩
    · rfl
    · cases hx
  map_fun' f := Empty.elim f
  map_rel' r := Empty.elim r

/-- Parameter-free `Language.empty`-formula $x = y_0 \land x = y_1$ defining the graph of the
round-trip diagonal bijection $u \mapsto (u, u)$ on $M \times M^2$. -/
def roundTripUFormula : Language.empty.Formula (Fin 1 ⊕ Fin 2) :=
  ((Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0))) ⊓
    ((Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 1)))

/-- `roundTripUFormula` defines the diagonal bijection between `M` and `isU`-pairs in `M²`,
identifying `roundTripUEquiv M` with `pairCodingEquiv M` on `forgetSortInterp.domSet`. -/
theorem realize_roundTripUFormula_iff {U : Type w} [Language.empty.Structure U]
    (u : U) (p : Fin 2 → U) :
    roundTripUFormula.Realize (Sum.elim ![u] p) ↔ pairCodingEquiv U p = Sum.inl u := by
  rw [← (pairCodingEquiv U).eq_symm_apply]
  change roundTripUFormula.Realize (Sum.elim ![u] p) ↔ p = ![u, u]
  simp only [roundTripUFormula, Formula.Realize, BoundedFormula.realize_inf, Term.equal,
    BoundedFormula.realize_bdEqual, Term.realize_relabel, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply, Matrix.cons_val_zero]
  exact ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0.symm, h1.symm],
    fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- In every pure equality structure `M` (in particular every `M ⊨ infSetTheory`),
`roundTripUFormula` defines the graph of a bijection between `M` and the `isU`-locus `p 0 = p 1`
in `M²`, realizing `roundTripUEquiv M`. -/
theorem roundTripUFormula_defines_equiv (M : Type w) [Language.empty.Structure M]
    [Language.empty.Structure (SortU (PairProjCarrier M))] :
    (∀ u : M, ∃! p : Fin 2 → M,
      pairCodingEquiv M p ∈ forgetSortInterp.domSet (PairProjCarrier M) ∧
        roundTripUFormula.Realize (Sum.elim ![u] p)) ∧
    (∀ p : Fin 2 → M,
      pairCodingEquiv M p ∈ forgetSortInterp.domSet (PairProjCarrier M) →
        ∃! u : M, roundTripUFormula.Realize (Sum.elim ![u] p)) ∧
    (∀ (u : M) (p : Fin 2 → M) (h : pairCodingEquiv M p ∈ forgetSortInterp.domSet
        (PairProjCarrier M)),
      roundTripUFormula.Realize (Sum.elim ![u] p) ↔
        (⟨pairCodingEquiv M p, (mem_forgetSortInterp_domSet_iff _).mp h⟩ :
          SortU (PairProjCarrier M)) = roundTripUEquiv M u) := by
  refine ⟨fun u ↦ ⟨![u, u], ⟨(mem_forgetSortInterp_domSet_iff _).mpr ?_,
      (realize_roundTripUFormula_iff u ![u, u]).mpr ?_⟩, fun p hp ↦ ?_⟩,
    fun p hp ↦ ?_, fun u p _ ↦ ?_⟩
  · change (pairCodingEquiv M ![u, u]).isLeft = true
    classical simp [pairCodingEquiv]
  · classical simp [pairCodingEquiv]
  · have hEq := (realize_roundTripUFormula_iff u p).mp hp.2
    rw [← (pairCodingEquiv M).eq_symm_apply] at hEq; exact hEq
  · rw [mem_forgetSortInterp_domSet_iff] at hp
    rcases hpc : pairCodingEquiv M p with u | v
    · refine ⟨u, (realize_roundTripUFormula_iff u p).mpr hpc, fun u' hu' ↦ ?_⟩
      exact Sum.inl.inj (((realize_roundTripUFormula_iff u' p).mp hu').symm.trans hpc)
    · rw [hpc] at hp; cases hp
  · rw [realize_roundTripUFormula_iff, Subtype.ext_iff]; rfl

/-- Sentence in `Language.empty` asserting that `roundTripUFormula` gives a bijection between
elements and diagonal pairs (`x = y₀ ∧ x = y₁`). -/
def roundTripUGraphBijSentence : Language.empty.Sentence :=
  (∀' ∃' ∃' ((&1 =' &0) ⊓ (&2 =' &1) ⊓ (&2 =' &0))) ⊓
    (∀' ∀' ((&0 =' &1) ⟹
      ∃' ((&2 =' &0) ⊓ (&2 =' &1) ⊓
        ∀' (((&3 =' &0) ⊓ (&3 =' &1)) ⟹ (&3 =' &2)))))

/-- `infSetTheory` proves `roundTripUGraphBijSentence`. -/
theorem entails_roundTripUGraphBijSentence : infSetTheory ⊨ᵇ roundTripUGraphBijSentence := by
  rw [Theory.models_sentence_iff]
  intro M
  simp only [roundTripUGraphBijSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
  refine ⟨fun x ↦ ⟨x, x, ?_⟩, fun y₀ y₁ hy ↦ ⟨y₀, ?_, fun u hu ↦ ?_⟩⟩
  · exact ⟨⟨rfl, rfl⟩, rfl⟩
  · have hy' : y₀ = y₁ := by
      dsimp only [Function.comp_apply] at hy; rw [Term.realize_var, Term.realize_var,
        Sum.elim_inr, Sum.elim_inr] at hy
      exact hy
    exact ⟨rfl, hy'⟩
  · have hu1 : u = y₀ := by
      have h := hu.1
      dsimp only [Function.comp_apply] at h; rw [Term.realize_var, Term.realize_var,
        Sum.elim_inr, Sum.elim_inr] at h
      exact h
    exact hu1

/-- Canonical `pairProjLang`-isomorphism `M' ≃[pairProjLang] PairProjCarrier (SortU M')` for
EVERY model `M' ⊨ pairProjTheory`. -/
noncomputable def pairProjRoundTripEquiv (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] : M' ≃[pairProjLang] PairProjCarrier (SortU M') := by
  classical
  have hm := (model_pairProjTheory_iff M').mp inferInstance
  let invV (x y : SortU M') (hne : x ≠ y) : {z : M' //
      Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z] ∧
      Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z] = x.1 ∧
      Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z] = y.1} :=
    let h := hm.2.2.2.2.2 x.1 y.1 x.2 y.2 (fun heq ↦ hne (Subtype.ext heq))
    ⟨Classical.choose h, Classical.choose_spec h⟩
  let toFun (m : M') : PairProjCarrier (SortU M') :=
    if hU : Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m] then
      Sum.inl ⟨m, hU⟩
    else
      have hV : Structure.RelMap (L := pairProjLang) PairProjRel.isV ![m] :=
        by_contra fun hnV ↦ hU ((hm.1 m).mpr hnV)
      have hfg := hm.2.2.2.1 m hV
      Sum.inr ⟨(⟨_, hfg.1⟩, ⟨_, hfg.2.1⟩), fun h ↦ hfg.2.2 (congrArg Subtype.val h)⟩
  refine
    { toFun := toFun
      invFun := fun | Sum.inl u => u.1 | Sum.inr p => (invV p.1.1 p.1.2 p.2).1
      left_inv := fun m ↦ ?_
      right_inv := fun p ↦ ?_
      map_fun' := fun {n} fn xs ↦ ?_
      map_rel' := fun {n} r xs ↦ ?_ }
  · dsimp only [toFun]
    split_ifs with hU
    · rfl
    · have hV : Structure.RelMap (L := pairProjLang) PairProjRel.isV ![m] :=
        by_contra fun hnV ↦ hU ((hm.1 m).mpr hnV)
      have hspec := (invV ⟨_, (hm.2.2.2.1 m hV).1⟩ ⟨_, (hm.2.2.2.1 m hV).2.1⟩
        (fun h ↦ (hm.2.2.2.1 m hV).2.2 (congrArg Subtype.val h))).2
      exact hm.2.2.2.2.1 _ m hspec.1 hV hspec.2.1 hspec.2.2
  · rcases p with u | ⟨⟨x, y⟩, hxy⟩
    · simp [toFun, u.2]
    · dsimp only [toFun]
      have hspec := (invV x y hxy).2
      have hnU : ¬ Structure.RelMap (L := pairProjLang) PairProjRel.isU ![(invV x y hxy).1] :=
        fun hU ↦ ((hm.1 _).mp hU) hspec.1
      split_ifs with h
      · exact absurd h hnU
      · exact congrArg Sum.inr
          (Subtype.ext (Prod.ext (Subtype.ext hspec.2.1) (Subtype.ext hspec.2.2)))
  · have hres (m : M') : Structure.RelMap (L := pairProjLang) PairProjRel.isU
        ![Structure.funMap (L := pairProjLang) PairProjFunc.projF ![m] ] ∧
        Structure.RelMap (L := pairProjLang) PairProjRel.isU
          ![Structure.funMap (L := pairProjLang) PairProjFunc.projG ![m] ] := by
      by_cases hU : Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m]
      · have hfg := hm.2.2.1 m hU; rw [hfg.1, hfg.2]; exact ⟨hU, hU⟩
      · have hV : Structure.RelMap (L := pairProjLang) PairProjRel.isV ![m] :=
          by_contra fun hnV ↦ hU ((hm.1 m).mpr hnV)
        have hfg := hm.2.2.2.1 m hV; exact ⟨hfg.1, hfg.2.1⟩
    cases fn with
    | projF =>
      have hx1 : xs = ![xs 0] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      have harg : (fun i : Fin 1 ↦ toFun (xs i)) = ![toFun (xs 0)] :=
        funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      change toFun (Structure.funMap (L := pairProjLang) PairProjFunc.projF xs) =
        Structure.funMap (L := pairProjLang) PairProjFunc.projF (fun i : Fin 1 ↦ toFun (xs i))
      rw [harg]
      have hUout : Structure.RelMap (L := pairProjLang) PairProjRel.isU
          ![Structure.funMap (L := pairProjLang) PairProjFunc.projF xs] := by
        rw [hx1]; exact (hres (xs 0)).1
      dsimp only [toFun]
      split_ifs with hU
      · have hf : Structure.funMap (L := pairProjLang) PairProjFunc.projF xs = xs 0 := by
          rw [hx1]; exact (hm.2.2.1 (xs 0) hU).1
        exact congrArg (fun u ↦ (Sum.inl u : PairProjCarrier (SortU M'))) (Subtype.ext hf)
      · have hf : Structure.funMap (L := pairProjLang) PairProjFunc.projF xs =
            Structure.funMap (L := pairProjLang) PairProjFunc.projF ![xs 0] :=
          congrArg (Structure.funMap (L := pairProjLang) PairProjFunc.projF) hx1
        exact congrArg (fun u ↦ (Sum.inl u : PairProjCarrier (SortU M'))) (Subtype.ext hf)
    | projG =>
      have hx1 : xs = ![xs 0] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      have harg : (fun i : Fin 1 ↦ toFun (xs i)) = ![toFun (xs 0)] :=
        funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      change toFun (Structure.funMap (L := pairProjLang) PairProjFunc.projG xs) =
        Structure.funMap (L := pairProjLang) PairProjFunc.projG (fun i : Fin 1 ↦ toFun (xs i))
      rw [harg]
      have hUout : Structure.RelMap (L := pairProjLang) PairProjRel.isU
          ![Structure.funMap (L := pairProjLang) PairProjFunc.projG xs] := by
        rw [hx1]; exact (hres (xs 0)).2
      dsimp only [toFun]
      split_ifs with hU
      · have hg : Structure.funMap (L := pairProjLang) PairProjFunc.projG xs = xs 0 := by
          rw [hx1]; exact (hm.2.2.1 (xs 0) hU).2
        exact congrArg (fun u ↦ (Sum.inl u : PairProjCarrier (SortU M'))) (Subtype.ext hg)
      · have hg : Structure.funMap (L := pairProjLang) PairProjFunc.projG xs =
            Structure.funMap (L := pairProjLang) PairProjFunc.projG ![xs 0] :=
          congrArg (Structure.funMap (L := pairProjLang) PairProjFunc.projG) hx1
        exact congrArg (fun u ↦ (Sum.inl u : PairProjCarrier (SortU M'))) (Subtype.ext hg)
  · cases r with
    | isU =>
      have hx1 : xs = ![xs 0] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      have harg : (fun i : Fin 1 ↦ toFun (xs i)) = ![toFun (xs 0)] :=
        funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      change Structure.RelMap (L := pairProjLang) PairProjRel.isU (fun i : Fin 1 ↦ toFun (xs i)) ↔
        Structure.RelMap (L := pairProjLang) PairProjRel.isU xs
      rw [harg]
      rw [congrArg (Structure.RelMap (L := pairProjLang) PairProjRel.isU) hx1]
      dsimp only [toFun]; split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false Bool.noConfusion h
    | isV =>
      have hx1 : xs = ![xs 0] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      have harg : (fun i : Fin 1 ↦ toFun (xs i)) = ![toFun (xs 0)] :=
        funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      change Structure.RelMap (L := pairProjLang) PairProjRel.isV (fun i : Fin 1 ↦ toFun (xs i)) ↔
        Structure.RelMap (L := pairProjLang) PairProjRel.isV xs
      rw [harg]
      rw [congrArg (Structure.RelMap (L := pairProjLang) PairProjRel.isV) hx1]
      dsimp only [toFun]; split_ifs with h
      · exact iff_of_false Bool.noConfusion ((hm.1 (xs 0)).mp h)
      · exact iff_of_true rfl (by_contra fun hnV ↦ h ((hm.1 (xs 0)).mpr hnV))

/-- Parameter-free `pairProjLang`-formula $y_0 = f(x) \land y_1 = g(x)$ defining the graph of the
round-trip isomorphism $m \mapsto (f(m), g(m))$ between $M'$ and `(forgetSortInterp.domSet M')²`. -/
def roundTripPairProjFormula : pairProjLang.Formula (Fin 1 ⊕ Fin 2) :=
  ((Term.var (Sum.inr 0)).equal (Term.func PairProjFunc.projF ![Term.var (Sum.inl 0)])) ⊓
    ((Term.var (Sum.inr 1)).equal (Term.func PairProjFunc.projG ![Term.var (Sum.inl 0)]))

/-- Across EVERY model `M' ⊨ pairProjTheory`, `roundTripPairProjFormula` defines the graph of the
round-trip bijection `pairProjRoundTripEquiv M' : M' ≃[pairProjLang] PairProjCarrier (SortU M')`
(via `pairCodingEquiv (SortU M')`). -/
theorem realize_roundTripPairProjFormula_of_models (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] (m : M') (q : Fin 2 → M') :
    roundTripPairProjFormula.Realize (Sum.elim ![m] q) ↔
      ∃ (h₀ : q 0 ∈ forgetSortInterp.domSet M') (h₁ : q 1 ∈ forgetSortInterp.domSet M'),
        pairCodingEquiv (SortU M')
            ![⟨q 0, (mem_forgetSortInterp_domSet_iff _).mp h₀⟩,
              ⟨q 1, (mem_forgetSortInterp_domSet_iff _).mp h₁⟩] =
          pairProjRoundTripEquiv M' m := by
  classical
  have hm := (model_pairProjTheory_iff M').mp inferInstance
  have hreal : roundTripPairProjFormula.Realize (Sum.elim ![m] q) ↔
      q 0 = Structure.funMap (L := pairProjLang) PairProjFunc.projF ![m] ∧
        q 1 = Structure.funMap (L := pairProjLang) PairProjFunc.projG ![m] := by
    simp only [roundTripPairProjFormula, Formula.Realize, BoundedFormula.realize_inf, Term.equal,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Term.realize_var, Term.realize_func,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    have harg (d : Fin 0 → M') :
        (fun i : Fin 1 ↦ Term.realize (L := pairProjLang)
          (Sum.elim (Sum.elim ![m] q) d ∘ Sum.inl) (![Term.var (Sum.inl 0)] i)) = ![m] := by
      ext i; rw [Fin.eq_zero i]; rfl
    rw [harg]
  have hfgU : Structure.RelMap (L := pairProjLang) PairProjRel.isU
        ![Structure.funMap (L := pairProjLang) PairProjFunc.projF ![m] ] ∧
      Structure.RelMap (L := pairProjLang) PairProjRel.isU
        ![Structure.funMap (L := pairProjLang) PairProjFunc.projG ![m] ] := by
    by_cases hU : Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m]
    · have hfg := hm.2.2.1 m hU; rw [hfg.1, hfg.2]; exact ⟨hU, hU⟩
    · have hV : Structure.RelMap (L := pairProjLang) PairProjRel.isV ![m] :=
        by_contra fun hnV ↦ hU ((hm.1 m).mpr hnV)
      exact ⟨(hm.2.2.2.1 m hV).1, (hm.2.2.2.1 m hV).2.1⟩
  rw [hreal]; constructor
  · rintro ⟨hq0, hq1⟩
    have h0 : q 0 ∈ forgetSortInterp.domSet M' := by
      rw [mem_forgetSortInterp_domSet_iff, hq0]; exact hfgU.1
    have h1 : q 1 ∈ forgetSortInterp.domSet M' := by
      rw [mem_forgetSortInterp_domSet_iff, hq1]; exact hfgU.2
    refine ⟨h0, h1, ?_⟩
    by_cases hU : Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m]
    · have hfm : Structure.funMap (L := pairProjLang) PairProjFunc.projF ![m] = m :=
        (hm.2.2.1 m hU).1
      have hgm : Structure.funMap (L := pairProjLang) PairProjFunc.projG ![m] = m :=
        (hm.2.2.1 m hU).2
      have hpeq : (⟨q 0, (mem_forgetSortInterp_domSet_iff _).mp h0⟩ : SortU M') =
          ⟨q 1, (mem_forgetSortInterp_domSet_iff _).mp h1⟩ :=
        Subtype.ext (hq0.trans (hfm.trans (hgm.symm.trans hq1.symm)))
      have heq : pairProjRoundTripEquiv M' m = Sum.inl ⟨m, hU⟩ := by
        change (pairProjRoundTripEquiv M').toFun m = _
        dsimp only [pairProjRoundTripEquiv]; split_ifs; rfl
      rw [heq]; simp only [pairCodingEquiv, Equiv.coe_fn_mk]
      split_ifs with h'
      · exact congrArg (fun x : SortU M' ↦ (Sum.inl x : PairProjCarrier (SortU M')))
          (Subtype.ext (hq0.trans hfm))
      · exact absurd hpeq h'
    · have hV : Structure.RelMap (L := pairProjLang) PairProjRel.isV ![m] :=
        by_contra fun hnV ↦ hU ((hm.1 m).mpr hnV)
      have hne : Structure.funMap (L := pairProjLang) PairProjFunc.projF ![m] ≠
          Structure.funMap (L := pairProjLang) PairProjFunc.projG ![m] :=
        (hm.2.2.2.1 m hV).2.2
      have hpne : (⟨q 0, (mem_forgetSortInterp_domSet_iff _).mp h0⟩ : SortU M') ≠
          ⟨q 1, (mem_forgetSortInterp_domSet_iff _).mp h1⟩ :=
        fun h ↦ hne (hq0.symm.trans ((congrArg Subtype.val h).trans hq1))
      have heq : pairProjRoundTripEquiv M' m =
          Sum.inr ⟨(⟨_, hfgU.1⟩, ⟨_, hfgU.2⟩), fun h ↦ hne (congrArg Subtype.val h)⟩ := by
        change (pairProjRoundTripEquiv M').toFun m = _
        dsimp only [pairProjRoundTripEquiv]; split_ifs; rfl
      rw [heq]; simp only [pairCodingEquiv, Equiv.coe_fn_mk]
      split_ifs with h'
      · exact absurd h' hpne
      · exact congrArg Sum.inr (Subtype.ext (Prod.ext (Subtype.ext hq0) (Subtype.ext hq1)))
  · rintro ⟨h₀, h₁, hpc⟩
    by_cases hU : Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m]
    · have heq : pairProjRoundTripEquiv M' m = Sum.inl ⟨m, hU⟩ := by
        change (pairProjRoundTripEquiv M').toFun m = _
        dsimp only [pairProjRoundTripEquiv]; split_ifs; rfl
      rw [heq] at hpc
      rw [← (pairCodingEquiv (SortU M')).eq_symm_apply] at hpc
      have h0 := congrFun hpc 0; have h1 := congrFun hpc 1
      have h0' : q 0 = m := congrArg Subtype.val h0
      have h1' : q 1 = m := congrArg Subtype.val h1
      rw [h0', h1']; exact ⟨(hm.2.2.1 m hU).1.symm, (hm.2.2.1 m hU).2.symm⟩
    · have heq : pairProjRoundTripEquiv M' m =
          Sum.inr ⟨(⟨_, hfgU.1⟩, ⟨_, hfgU.2⟩), fun h ↦
            (hm.2.2.2.1 m (by_contra fun hnV ↦ hU ((hm.1 m).mpr hnV))).2.2
              (congrArg Subtype.val h)⟩ := by
        change (pairProjRoundTripEquiv M').toFun m = _
        dsimp only [pairProjRoundTripEquiv]; split_ifs; rfl
      rw [heq] at hpc
      rw [← (pairCodingEquiv (SortU M')).eq_symm_apply] at hpc
      have h0 := congrFun hpc 0; have h1 := congrFun hpc 1
      exact ⟨congrArg Subtype.val h0, congrArg Subtype.val h1⟩

/-- Concrete specialization: `roundTripPairProjFormula` defines the inverse bijection between
`PairProjCarrier U` and pairs of `isU`-elements under `pairCodingEquiv U ∘ forgetCoord`. -/
theorem realize_roundTripPairProjFormula_iff {U : Type w} (m : PairProjCarrier U)
    (q : Fin 2 → PairProjCarrier U) :
    roundTripPairProjFormula.Realize (Sum.elim ![m] q) ↔
      (∀ i : Fin 2, q i ∈ forgetSortInterp.domSet (PairProjCarrier U)) ∧
        pairCodingEquiv U (forgetCoord ∘ q) = m := by
  classical
  have hreal : roundTripPairProjFormula.Realize (Sum.elim ![m] q) ↔
      q 0 = Structure.funMap (L := pairProjLang) PairProjFunc.projF ![m] ∧
        q 1 = Structure.funMap (L := pairProjLang) PairProjFunc.projG ![m] := by
    simp only [roundTripPairProjFormula, Formula.Realize, BoundedFormula.realize_inf, Term.equal,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Term.realize_var, Term.realize_func,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    have harg (d : Fin 0 → PairProjCarrier U) :
        (fun i : Fin 1 ↦ Term.realize (L := pairProjLang)
          (Sum.elim (Sum.elim ![m] q) d ∘ Sum.inl) (![Term.var (Sum.inl 0)] i)) = ![m] := by
      ext i; rw [Fin.eq_zero i]; rfl
    rw [harg]
  rw [hreal]; constructor
  · rintro ⟨hq0, hq1⟩
    rcases m with u | ⟨⟨a, b⟩, hab⟩
    · change q 0 = Sum.inl u at hq0; change q 1 = Sum.inl u at hq1
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [mem_forgetSortInterp_domSet_iff]
        fin_cases i
        · change Structure.RelMap (L := pairProjLang) PairProjRel.isU ![q 0]
          rw [hq0]; rfl
        · change Structure.RelMap (L := pairProjLang) PairProjRel.isU ![q 1]
          rw [hq1]; rfl
      · rw [← (pairCodingEquiv U).eq_symm_apply]
        ext i; fin_cases i <;> simp [hq0, hq1, forgetCoord, pairCodingEquiv]
    · change q 0 = Sum.inl a at hq0; change q 1 = Sum.inl b at hq1
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [mem_forgetSortInterp_domSet_iff]
        fin_cases i
        · change Structure.RelMap (L := pairProjLang) PairProjRel.isU ![q 0]
          rw [hq0]; rfl
        · change Structure.RelMap (L := pairProjLang) PairProjRel.isU ![q 1]
          rw [hq1]; rfl
      · rw [← (pairCodingEquiv U).eq_symm_apply]
        ext i; fin_cases i <;> simp [hq0, hq1, forgetCoord, pairCodingEquiv]
  · rintro ⟨hdom, rfl⟩
    let p : Fin 2 → U := forgetCoord ∘ q
    have hinl (i : Fin 2) : q i = Sum.inl (p i) := by
      have hi := (mem_forgetSortInterp_domSet_iff (q i)).mp (hdom i)
      rcases hqi : q i with u | v
      · simp [p, forgetCoord, hqi]
      · rw [hqi] at hi; cases hi
    change q 0 = Structure.funMap (L := pairProjLang) PairProjFunc.projF ![pairCodingEquiv U p] ∧
      q 1 = Structure.funMap (L := pairProjLang) PairProjFunc.projG ![pairCodingEquiv U p]
    rw [hinl 0, hinl 1]; simp only [pairCodingEquiv, Equiv.coe_fn_mk]
    split_ifs with h <;> [exact ⟨rfl, congrArg Sum.inl h.symm⟩; exact ⟨rfl, rfl⟩]

/-- Parameter-free `pairProjLang`-sentence asserting that `roundTripPairProjFormula` defines a
total bijection `M' ↔ (isU)²` (the graph of `x ↦ (projF x, projG x)` is total, unique, and
surjective onto `isU × isU`). -/
def roundTripPairProjBijSentence : pairProjLang.Sentence :=
  (∀' (Relations.boundedFormula₁ PairProjRel.isU (Term.func PairProjFunc.projF ![&0]) ⊓
      Relations.boundedFormula₁ PairProjRel.isU (Term.func PairProjFunc.projG ![&0]))) ⊓
    (∀' ∀' ((Relations.boundedFormula₁ PairProjRel.isU &0 ⊓
        Relations.boundedFormula₁ PairProjRel.isU &1) ⟹
      ∃' ((Term.func PairProjFunc.projF ![&2]).bdEqual &0 ⊓
        (Term.func PairProjFunc.projG ![&2]).bdEqual &1 ⊓
        ∀' (((Term.func PairProjFunc.projF ![&3]).bdEqual &0 ⊓
          (Term.func PairProjFunc.projG ![&3]).bdEqual &1) ⟹ (&3 =' &2)))))

/-- `pairProjTheory` proves `roundTripPairProjBijSentence`. -/
theorem entails_roundTripPairProjBijSentence :
    pairProjTheory ⊨ᵇ roundTripPairProjBijSentence := by
  rw [Theory.models_sentence_iff]
  intro M'
  have : M'.Carrier ⊨ pairProjTheory := M'.is_model
  have hm := (model_pairProjTheory_iff M'.Carrier).mp inferInstance
  simp only [roundTripPairProjBijSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₁]
  constructor
  · intro m
    have hm' : (&0 : pairProjLang.Term (Empty ⊕ Fin 1)).realize
        (Sum.elim default (Fin.snoc default m)) = m := by
      dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
    rw [realize_pairProjFunc1 .projF m _ &0 hm', realize_pairProjFunc1 .projG m _ &0 hm']
    by_cases hU : Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m]
    · have hfg := hm.2.2.1 m hU; rw [hfg.1, hfg.2]; exact ⟨hU, hU⟩
    · have hV : Structure.RelMap (L := pairProjLang) PairProjRel.isV ![m] :=
        by_contra fun hnV ↦ hU ((hm.1 m).mpr hnV)
      exact ⟨(hm.2.2.2.1 m hV).1, (hm.2.2.2.1 m hV).2.1⟩
  · intro x y ⟨hxU, hyU⟩
    have hxU' : Structure.RelMap (L := pairProjLang) PairProjRel.isU ![x] := by
      dsimp only [Function.comp_apply] at hxU; rw [Term.realize_var, Sum.elim_inr] at hxU
      exact hxU
    have hyU' : Structure.RelMap (L := pairProjLang) PairProjRel.isU ![y] := by
      dsimp only [Function.comp_apply] at hyU; rw [Term.realize_var, Sum.elim_inr] at hyU
      exact hyU
    by_cases hxy : x = y
    · subst hxy
      refine ⟨x, ?_, fun z hz ↦ ?_⟩
      · have h0x : (&0 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) x) x)) = x := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        have h1x : (&1 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) x) x)) = x := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        have h2x : (&2 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) x) x)) = x := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        rw [realize_pairProjFunc1 .projF x _ &2 h2x, realize_pairProjFunc1 .projG x _ &2 h2x,
          h0x, h1x]
        exact hm.2.2.1 x hxU'
      · have h0x : (&0 : pairProjLang.Term (Empty ⊕ Fin 4)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) x) x) z)) =
            x := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        have h1x : (&1 : pairProjLang.Term (Empty ⊕ Fin 4)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) x) x) z)) =
            x := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        have h2x : (&2 : pairProjLang.Term (Empty ⊕ Fin 4)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) x) x) z)) =
            x := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        have h3z : (&3 : pairProjLang.Term (Empty ⊕ Fin 4)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) x) x) z)) =
            z := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        rw [realize_pairProjFunc1 .projF z _ &3 h3z, realize_pairProjFunc1 .projG z _ &3 h3z,
          h0x, h1x] at hz
        rw [h3z, h2x]
        by_contra hzx
        have hnU : ¬ Structure.RelMap (L := pairProjLang) PairProjRel.isU ![z] := fun hzU ↦
          hzx ((hm.2.2.1 z hzU).1.symm.trans hz.1)
        have hV : Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z] :=
          by_contra fun hnV ↦ hnU ((hm.1 z).mpr hnV)
        exact (hm.2.2.2.1 z hV).2.2 (hz.1.trans hz.2.symm)
    · obtain ⟨w, hwV, hfw, hgw⟩ := hm.2.2.2.2.2 x y hxU' hyU' hxy
      refine ⟨w, ?_, fun z hz ↦ ?_⟩
      · have h0x : (&0 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) y) w)) = x := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        have h1y : (&1 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) y) w)) = y := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        have h2w : (&2 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) y) w)) = w := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        rw [realize_pairProjFunc1 .projF w _ &2 h2w, realize_pairProjFunc1 .projG w _ &2 h2w,
          h0x, h1y]
        exact ⟨hfw, hgw⟩
      · have h0x : (&0 : pairProjLang.Term (Empty ⊕ Fin 4)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) y) w) z)) =
            x := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        have h1y : (&1 : pairProjLang.Term (Empty ⊕ Fin 4)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) y) w) z)) =
            y := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        have h2w : (&2 : pairProjLang.Term (Empty ⊕ Fin 4)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) y) w) z)) =
            w := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        have h3z : (&3 : pairProjLang.Term (Empty ⊕ Fin 4)).realize
            (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default x) y) w) z)) =
            z := by
          dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
        rw [realize_pairProjFunc1 .projF z _ &3 h3z, realize_pairProjFunc1 .projG z _ &3 h3z,
          h0x, h1y] at hz
        rw [h3z, h2w]
        have hnU : ¬ Structure.RelMap (L := pairProjLang) PairProjRel.isU ![z] := fun hzU ↦
          hxy (((hm.2.2.1 z hzU).1.symm.trans hz.1).symm.trans
            ((hm.2.2.1 z hzU).2.symm.trans hz.2))
        have hV : Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z] :=
          by_contra fun hnV ↦ hnU ((hm.1 z).mpr hnV)
        exact hm.2.2.2.2.1 z w hV hwV (hz.1.trans hfw.symm) (hz.2.trans hgw.symm)

/-! ### 3. Failure of Mutual Algebraicity on Every Model of $T'$ -/

private lemma bc_fin2_color_bad {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {θ : L[[M]].Formula (Fin 2)} (hθ : Formula.IsBooleanCombinationOfMutuallyAlgebraic M θ) :
    ∃ (colors : List (M → Bool)) (bad : M → Set M),
      (∀ x : M, (bad x).Finite) ∧
      (∀ x x' y : M, (∀ c ∈ colors, c x = c x') →
        y ∉ bad x → y ∉ bad x' → (θ.Realize ![x, y] ↔ θ.Realize ![x', y])) := by
  classical
  induction hθ with
  | @of_relabel m χ hχ emb =>
    match m, χ, hχ, emb with
    | 0, χ, _, emb =>
      refine ⟨[], fun _ ↦ ∅, fun _ ↦ Set.finite_empty, fun x x' y _ _ _ ↦ ?_⟩
      rw [Formula.realize_relabel, Formula.realize_relabel,
        Subsingleton.elim (![x, y] ∘ ⇑emb) Fin.elim0,
        Subsingleton.elim (![x', y] ∘ ⇑emb) Fin.elim0]
    | 1, χ, _, emb =>
      have hemb : emb 0 = 0 ∨ emb 0 = 1 := by have hlt := (emb 0).isLt; omega
      have hcomp1 (a b : M) :
          ![a, b] ∘ ⇑emb = fun _ : Fin 1 ↦ (![a, b] : Fin 2 → M) (emb 0) := by
        ext j; rw [Fin.eq_zero j]; rfl
      rcases hemb with h0 | h1
      · refine ⟨[fun z ↦ decide (χ.Realize fun _ ↦ z)], fun _ ↦ ∅,
          fun _ ↦ Set.finite_empty, fun x x' y hc _ _ ↦ ?_⟩
        rw [Formula.realize_relabel, Formula.realize_relabel, hcomp1, hcomp1, h0]
        simpa using congrArg (· = true) (hc _ List.mem_cons_self)
      · refine ⟨[], fun _ ↦ ∅, fun _ ↦ Set.finite_empty, fun x x' y _ _ _ ↦ ?_⟩
        rw [Formula.realize_relabel, Formula.realize_relabel, hcomp1, hcomp1, h1]; rfl
    | 2, χ, hχ, emb =>
      obtain ⟨k, hk⟩ := hχ
      let e : Fin 2 ≃ Fin 2 :=
        Equiv.ofBijective emb (Finite.injective_iff_bijective.mp emb.injective)
      have hk' := (Formula.isMutuallyAlgebraicWithBound_relabel_equiv e χ k).mpr hk
      have hEqRel : χ.relabel ⇑emb = χ.relabel ⇑e := rfl
      refine ⟨[], fun x ↦ {y : M | (χ.relabel emb).Realize ![x, y]}, fun x ↦ ?_,
        fun _ _ _ _ h1 h2 ↦ iff_of_false h1 h2⟩
      let injY : M → (↥(({0} : Set (Fin 2))ᶜ) → M) := fun y _ ↦ y
      have hinj : Function.Injective injY := fun _ _ h ↦ congrFun h ⟨1, by simp⟩
      refine Set.finite_of_encard_le_coe (k := k) ?_
      rw [← hinj.encard_image]
      refine (Set.encard_mono ?_).trans (hk' {0} ⟨0, rfl⟩ ⟨1, by simp⟩ (fun _ ↦ x))
      rintro _ ⟨y, hy, rfl⟩
      have hEq : ![x, y] = Formula.patchTuple ({0} : Set (Fin 2)) (fun _ ↦ x) (injY y) := by
        ext r; fin_cases r <;> simp [injY]
      change (χ.relabel ⇑e).Realize (Formula.patchTuple ({0} : Set (Fin 2)) (fun _ ↦ x) (injY y))
      rw [← hEq, ← hEqRel]; exact hy
    | k' + 3, _, _, emb =>
      have hle := Fintype.card_le_of_injective emb emb.injective
      simp only [Fintype.card_fin] at hle; omega
  | bot => exact ⟨[], fun _ ↦ ∅, fun _ ↦ Set.finite_empty, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨c₁, b₁, hb₁, he₁⟩ := ih₁; obtain ⟨c₂, b₂, hb₂, he₂⟩ := ih₂
    refine ⟨c₁ ++ c₂, fun x ↦ b₁ x ∪ b₂ x, fun x ↦ (hb₁ x).union (hb₂ x),
      fun x x' y hc h1 h2 ↦ ?_⟩
    change (Formula.Realize _ ![x, y] → Formula.Realize _ ![x, y]) ↔
      (Formula.Realize _ ![x', y] → Formula.Realize _ ![x', y])
    rw [he₁ x x' y (fun c hc' ↦ hc c (List.mem_append_left _ hc'))
        (fun h ↦ h1 (Or.inl h)) (fun h ↦ h2 (Or.inl h)),
      he₂ x x' y (fun c hc' ↦ hc c (List.mem_append_right _ hc'))
        (fun h ↦ h1 (Or.inr h)) (fun h ↦ h2 (Or.inr h))]

private theorem not_exists_isBC_of_infinite_disjoint_fibers {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {ι : Type*} [Infinite ι] (idx : ι → M) (φ : L[[M]].Formula (Fin 2))
    (hinf : ∀ i : ι, {y : M | φ.Realize ![idx i, y]}.Infinite)
    (hdisj : ∀ {i j : ι} {y : M}, φ.Realize ![idx i, y] → φ.Realize ![idx j, y] → i = j) :
    ¬ ∃ ψ : L[[M]].Formula (Fin 2),
      (∀ a : Fin 2 → M, φ.Realize a ↔ ψ.Realize a) ∧
        Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ := by
  rintro ⟨ψ, hψeq, hψbc⟩
  obtain ⟨colors, bad, hbad, hinv⟩ := bc_fin2_color_bad hψbc
  let colMap : ι → (Fin colors.length → Bool) := fun i r ↦ colors[r.1] (idx i)
  obtain ⟨i, j, hij, hcol⟩ := Finite.exists_ne_map_eq_of_infinite colMap
  obtain ⟨y, hyφ, hybad⟩ := ((hinf i).sdiff ((hbad (idx i)).union (hbad (idx j)))).nonempty
  have hce (c : M → Bool) (hc : c ∈ colors) : c (idx i) = c (idx j) := by
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
    exact congrFun hcol ⟨r, hr⟩
  have hyψj : ψ.Realize ![idx j, y] :=
    (hinv (idx i) (idx j) y hce (fun h ↦ hybad (Or.inl h)) (fun h ↦ hybad (Or.inr h))).mp
      ((hψeq ![idx i, y]).mp hyφ)
  exact hij (hdisj hyφ ((hψeq ![idx j, y]).mpr hyψj))

/-- Binary `pairProjLang[[M']]`-formula $f(x_1) = x_0$ (`projF(x₁) = x₀`). -/
def projFEqFormula (M' : Type w) : pairProjLang[[M']].Formula (Fin 2) :=
  (pairProjLang.lhomWithConstants M').onFormula
    ((Term.func PairProjFunc.projF ![Term.var 1]).equal (Term.var 0))

/-- Binary `pairProjLang[[M']]`-formula $\mathrm{isV}(x_1) \land f(x_1) = x_0$. -/
def isVProjFEqFormula (M' : Type w) : pairProjLang[[M']].Formula (Fin 2) :=
  ((pairProjLang.lhomWithConstants M').onFormula
    (Relations.formula (L := pairProjLang) PairProjRel.isV ![Term.var 1])) ⊓ projFEqFormula M'

private lemma realize_projFEqFormula {M' : Type w} [pairProjLang.Structure M'] (x y : M') :
    (projFEqFormula M').Realize ![x, y] ↔
      Structure.funMap (L := pairProjLang) PairProjFunc.projF ![y] = x := by
  rw [projFEqFormula, LHom.realize_onFormula]
  simp only [Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel,
    Sum.elim_comp_inl, Term.realize_func, Term.realize_var, Matrix.cons_val_zero]
  have harg : (fun i : Fin 1 ↦ Term.realize (L := pairProjLang) ![x, y] (![Term.var 1] i)) =
      ![y] := by
    ext i; rw [Fin.eq_zero i]; rfl
  rw [harg]

private lemma infinite_sortV_fiber_of_models {M' : Type w} [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] (u : SortU M') :
    ({z : M' | Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z] ∧
      Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z] = u.1}).Infinite := by
  have hm := (model_pairProjTheory_iff M').mp inferInstance
  have hInfU : Infinite (SortU M') := hm.2.1
  have hcompl : ({w : SortU M' | w ≠ u}).Infinite := by
    refine (Set.infinite_univ.sdiff (Set.finite_singleton u)).mono ?_
    intro _ hw; exact hw.2
  have : Infinite {w : SortU M' // w ≠ u} := hcompl.to_subtype
  let chooseZ (w : {w : SortU M' // w ≠ u}) : {z : M' //
      Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z] ∧
      Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z] = u.1 ∧
      Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z] = w.1.1} :=
    let h := hm.2.2.2.2.2 u.1 w.1.1 u.2 w.1.2 (fun heq ↦ w.2.symm (Subtype.ext heq))
    ⟨Classical.choose h, Classical.choose_spec h⟩
  have hemb : Function.Injective (fun w : {w : SortU M' // w ≠ u} ↦ (chooseZ w).1) := by
    intro w₁ w₂ heq
    have h1 := (chooseZ w₁).2.2.2
    have h2 := (chooseZ w₂).2.2.2
    dsimp only at heq
    rw [heq] at h1
    exact Subtype.ext (Subtype.ext (h1.symm.trans h2))
  refine (Set.infinite_range_of_injective hemb).mono ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨(chooseZ w).2.1, (chooseZ w).2.2.1⟩

/-- In EVERY model `M' ⊨ pairProjTheory`, $f(x_1) = x_0$ (`projFEqFormula M'`) is not equivalent
to any Boolean combination of mutually algebraic formulas. -/
theorem not_exists_isBC_projFEqFormula_of_models (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] :
    ¬ ∃ ψ : pairProjLang[[M']].Formula (Fin 2),
      (∀ a : Fin 2 → M', (projFEqFormula M').Realize a ↔ ψ.Realize a) ∧
        Formula.IsBooleanCombinationOfMutuallyAlgebraic M' ψ := by
  have : Infinite (SortU M') := infinite_sortU_of_models_pairProjTheory M'
  refine not_exists_isBC_of_infinite_disjoint_fibers (idx := Subtype.val) (projFEqFormula M')
    (fun u ↦ (infinite_sortV_fiber_of_models u).mono fun y hy ↦ by
      rw [Set.mem_ofPred_eq, realize_projFEqFormula]; exact hy.2)
    (fun {u₁ u₂ y} h₁ h₂ ↦ by
      rw [realize_projFEqFormula] at h₁ h₂; exact Subtype.ext (h₁.symm.trans h₂))

/-- In EVERY model `M' ⊨ pairProjTheory`, $\mathrm{isV}(x_1) \land f(x_1) = x_0$
(`isVProjFEqFormula M'`) is not equivalent to any Boolean combination of mutually algebraic
formulas. -/
theorem not_exists_isBC_isVProjFEqFormula_of_models (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] :
    ¬ ∃ ψ : pairProjLang[[M']].Formula (Fin 2),
      (∀ a : Fin 2 → M', (isVProjFEqFormula M').Realize a ↔ ψ.Realize a) ∧
        Formula.IsBooleanCombinationOfMutuallyAlgebraic M' ψ := by
  have : Infinite (SortU M') := infinite_sortU_of_models_pairProjTheory M'
  have hreal (x y : M') :
      (isVProjFEqFormula M').Realize ![x, y] ↔
        Structure.RelMap (L := pairProjLang) PairProjRel.isV ![y] ∧
        Structure.funMap (L := pairProjLang) PairProjFunc.projF ![y] = x := by
    have hinf : (isVProjFEqFormula M').Realize ![x, y] ↔
        ((pairProjLang.lhomWithConstants M').onFormula
          (Relations.formula (L := pairProjLang) PairProjRel.isV ![Term.var 1])).Realize ![x, y] ∧
        (projFEqFormula M').Realize ![x, y] := by
      simp only [isVProjFEqFormula, Formula.Realize, BoundedFormula.realize_inf]
    rw [hinf, realize_projFEqFormula, LHom.realize_onFormula, Formula.realize_rel]
    have hvec : (fun i : Fin 1 ↦
        Term.realize (L := pairProjLang) ![x, y] (![Term.var 1] i)) = ![y] := by
      ext i; rw [Fin.eq_zero i]; rfl
    rw [hvec]
  refine not_exists_isBC_of_infinite_disjoint_fibers (idx := Subtype.val) (isVProjFEqFormula M')
    (fun u ↦ (infinite_sortV_fiber_of_models u).mono fun y hy ↦ by
      rw [Set.mem_ofPred_eq, hreal]; exact hy)
    (fun {u₁ u₂ y} h₁ h₂ ↦ by rw [hreal] at h₁ h₂; exact Subtype.ext (h₁.2.symm.trans h₂.2))

/-- EVERY model `M' ⊨ pairProjTheory` fails to be mutually algebraic. -/
theorem not_isMutuallyAlgebraic_of_models_pairProjTheory (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] :
    ¬ Structure.IsMutuallyAlgebraic pairProjLang M' :=
  fun hMA ↦ not_exists_isBC_projFEqFormula_of_models M' (hMA 2 (projFEqFormula M'))

/-- Concrete specialization: `PairProjCarrier U` is not mutually algebraic for `[Infinite U]`. -/
theorem not_isMutuallyAlgebraic_pairProjCarrier (U : Type w) [Infinite U] :
    ¬ Structure.IsMutuallyAlgebraic pairProjLang (PairProjCarrier U) := by
  let _ : Language.empty.Structure U := Language.emptyStructure
  have : U ⊨ infSetTheory := (model_infSetTheory_iff U).mpr inferInstance
  have : PairProjCarrier U ⊨ pairProjTheory := pairProjCarrier_models_pairProjTheory U
  exact not_isMutuallyAlgebraic_of_models_pairProjTheory (PairProjCarrier U)

/-- In the unified two-sorted theory `pairProjUnifiedTheory`, the function-graph formula
`f(x₁) = x₀` fails to be a Boolean combination of mutually algebraic formulas, so EVERY model
`W ⊨ pairProjUnifiedTheory` fails to be mutually algebraic. -/
theorem not_isMutuallyAlgebraic_of_models_pairProjUnifiedTheory (W : Type w)
    [pairProjMSLang.unifySorts.Structure W] [hWmod : W ⊨ pairProjUnifiedTheory] :
    ¬ Structure.IsMutuallyAlgebraic pairProjMSLang.unifySorts W := by
  obtain ⟨hW, hrec⟩ := recoverSort_models_of_models_pairProjUnifiedTheory W
  let _ : pairProjMSLang.MSStructure (MSLanguage.RecoverSort pairProjMSLang W) :=
    hW.recoverMSStructure
  have hm := (models_pairProjMSTheory_iff (MSLanguage.RecoverSort pairProjMSLang W)).mp hrec
  have : Infinite (MSLanguage.RecoverSort pairProjMSLang W .u) := hm.1
  let fGraphFormula : pairProjMSLang.unifySorts[[W]].Formula (Fin 2) :=
    (pairProjMSLang.unifySorts.lhomWithConstants W).onFormula
      (Relations.formula (MSLanguage.unifiedFunGraph (L := pairProjMSLang) PairMSFunc.f)
        ![Term.var 1, Term.var 0])
  have hreal (x y : W) :
      fGraphFormula.Realize ![x, y] ↔
        Structure.RelMap (L := pairProjMSLang.unifySorts)
          (MSLanguage.unifiedFunGraph (L := pairProjMSLang) PairMSFunc.f) ![y, x] := by
    rw [LHom.realize_onFormula, Formula.realize_rel]
    have hvec : (fun i : Fin 2 ↦
        Term.realize (L := pairProjMSLang.unifySorts) ![x, y] (![Term.var 1, Term.var 0] i)) =
        ![y, x] := by
      ext i; fin_cases i <;> rfl
    rw [hvec]
  intro hMA
  refine not_exists_isBC_of_infinite_disjoint_fibers
    (idx := fun u : MSLanguage.RecoverSort pairProjMSLang W .u ↦ u.1) fGraphFormula
    (fun u ↦ ?_) (fun {u₁ u₂ y} h₁ h₂ ↦ ?_) (hMA 2 fGraphFormula)
  · have hcompl : ({w : MSLanguage.RecoverSort pairProjMSLang W .u | w ≠ u}).Infinite := by
      refine (Set.infinite_univ.sdiff (Set.finite_singleton u)).mono ?_
      intro _ hw; exact hw.2
    have : Infinite {w : MSLanguage.RecoverSort pairProjMSLang W .u // w ≠ u} :=
      hcompl.to_subtype
    let chooseV (w : {w : MSLanguage.RecoverSort pairProjMSLang W .u // w ≠ u}) :=
      hm.2.2.2 u w.1 w.2.symm
    have hemb : Function.Injective
        (fun w : {w : MSLanguage.RecoverSort pairProjMSLang W .u // w ≠ u} ↦
          (Classical.choose (chooseV w)).1) := by
      intro w₁ w₂ heq
      have h1 := (Classical.choose_spec (chooseV w₁)).2
      have h2 := (Classical.choose_spec (chooseV w₂)).2
      have hsub : Classical.choose (chooseV w₁) = Classical.choose (chooseV w₂) :=
        Subtype.ext heq
      rw [hsub] at h1
      exact Subtype.ext (h1.symm.trans h2)
    refine (Set.infinite_range_of_injective hemb).mono ?_
    rintro _ ⟨w, rfl⟩
    rw [Set.mem_ofPred_eq, hreal]
    have hspec := (Classical.choose_spec (chooseV w)).1
    have hrel := (hW.recoverMSStructure_funMap_eq_iff PairMSFunc.f
      (fun _ ↦ Classical.choose (chooseV w)) u).mp hspec
    exact Eq.mp (congrArg (Structure.RelMap (L := pairProjMSLang.unifySorts)
      (MSLanguage.unifiedFunGraph (L := pairProjMSLang) PairMSFunc.f))
      (show Fin.snoc (fun _ : Fin 1 ↦ (Classical.choose (chooseV w)).1) u.1 =
          ![(Classical.choose (chooseV w)).1, u.1] from by ext i; fin_cases i <;> rfl)) hrel
  · rw [hreal] at h₁ h₂
    have hsort := (MSLanguage.isSortTyped_iff_realize_sortTypingTheory W).mp hW
    have huniq := (MSLanguage.realize_funGraphTotalUniqueSentence_iff
      (L := pairProjMSLang) (W := W) PairMSFunc.f).mp
      (hsort _ (MSLanguage.funGraphTotalUniqueSentence_mem_sortTypingTheory
        (L := pairProjMSLang) PairMSFunc.f))
    have htyp := (MSLanguage.realize_funGraphTypingSentence_iff
      (L := pairProjMSLang) (W := W) PairMSFunc.f).mp
      (hsort _ (MSLanguage.funGraphTypingSentence_mem_sortTypingTheory
        (L := pairProjMSLang) PairMSFunc.f))
    have hy_v : Structure.RelMap (MSLanguage.sortPredRel (L := pairProjMSLang) .v) ![y] :=
      (htyp ![y, u₁.1] h₁).1 0
    have h1' : Structure.RelMap (MSLanguage.unifiedFunGraph (L := pairProjMSLang) PairMSFunc.f)
        (Fin.snoc ![y] u₁.1) := by
      have hsnoc : Fin.snoc ![y] u₁.1 = ![y, u₁.1] := by ext i; fin_cases i <;> rfl
      rwa [hsnoc]
    have h2' : Structure.RelMap (MSLanguage.unifiedFunGraph (L := pairProjMSLang) PairMSFunc.f)
        (Fin.snoc ![y] u₂.1) := by
      have hsnoc : Fin.snoc ![y] u₂.1 = ![y, u₂.1] := by ext i; fin_cases i <;> rfl
      rwa [hsnoc]
    have hEx := huniq ![y] (fun i ↦ by rw [Fin.eq_zero i]; exact hy_v)
    exact Subtype.ext ((hEx.unique h1' h2').symm ▸ rfl)

/-- Joint non-vacuity witness on `ℕ`: `(ℕ, =)` models `infSetTheory` and is mutually algebraic,
while `PairProjCarrier ℕ` models `pairProjTheory` and `(Σ s, pairProjMSPair ℕ s)` models
`pairProjUnifiedTheory` and both fail mutual algebraicity. -/
theorem exists_biInterpretable_ma_separation_witness :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    ℕ ⊨ infSetTheory ∧
    Structure.IsMutuallyAlgebraic Language.empty ℕ ∧
    PairProjCarrier ℕ ⊨ pairProjTheory ∧
    ¬ Structure.IsMutuallyAlgebraic pairProjLang (PairProjCarrier ℕ) ∧
    (Σ s : PairSort, pairProjMSPair ℕ s) ⊨ pairProjUnifiedTheory ∧
    ¬ Structure.IsMutuallyAlgebraic pairProjMSLang.unifySorts
        (Σ s : PairSort, pairProjMSPair ℕ s) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have : ℕ ⊨ infSetTheory := (model_infSetTheory_iff ℕ).mpr inferInstance
  have : PairProjCarrier ℕ ⊨ pairProjTheory := pairProjCarrier_models_pairProjTheory ℕ
  have : (Σ s : PairSort, pairProjMSPair ℕ s) ⊨ pairProjUnifiedTheory :=
    unified_pairProjMSPair_models ℕ
  exact ⟨inferInstance, isMutuallyAlgebraic_emptyStructure ℕ, inferInstance,
    not_isMutuallyAlgebraic_of_models_pairProjTheory (PairProjCarrier ℕ), inferInstance,
    not_isMutuallyAlgebraic_of_models_pairProjUnifiedTheory (Σ s : PairSort, pairProjMSPair ℕ s)⟩

end Papers.arxiv_2309_11598
