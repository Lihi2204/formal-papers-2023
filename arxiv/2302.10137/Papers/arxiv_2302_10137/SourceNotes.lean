module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Dominic P. Mulligan, "A
   modest proposal: explicit support for foundational pluralism", arXiv:2302.10137,
   https://arxiv.org/abs/2302.10137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10137.Soundness

/-!
# Source Discrepancy Witnesses and Non-Vacuity Examples

This module provides compiling witnesses under standard Lean axioms for the Figure 2 formalization
notes documented in `Papers/arxiv_2302_10137/README.md`, together with unconditional
non-degenerate joint-hypothesis witnesses for the main structures and headline theorems of the
formalization.

Specifically, `LiteralND` encodes Figure 2 of `main.tex`
(`main.tex:575-854`) verbatim without the four side-condition repairs incorporated in `ND`:

1. `(Nlcong)` (`main.tex:636-643`) omits `⊢ τ : ⋆`, violating `main.tex:859`
   (`literalND_not_wellTyped_of_lamCong`).
2. `(NallI)` (`main.tex:825-832`) omits `⊢ τ : ⋆`, violating `main.tex:859`
   (`literalND_not_wellTyped_of_allI`).
3. `(NexI)` (`main.tex:834-839`) omits `⊢ r : τ`, violating `main.tex:859` even when `τ = Prop`
   is well-kinded (`literalND_not_wellTyped_of_exI`).
4. `(NexE)` (`main.tex:841-850`) omits `y:τ ∉ fv(ψ)`, making the unamended calculus logically
   inconsistent (`literalND_inconsistent`: `∅ ⊢ ⊥ : I`).

The three Figure 1 counterexamples (absence of `(Lcomm)` in `main.tex:466-523`) are proved in
`Papers.arxiv_2302_10137.Taint` (`literalTaintLe_not_antisymm`,
`literalTaintLe_not_respects_join`, `literalTaintLe_not_le_join_right`).

## Main definitions

* `Papers.arxiv_2302_10137.LiteralND`: verbatim unamended Figure 2 Natural Deduction relation
  (`main.tex:575-854`).

## Main results

* `literalND_not_wellTyped_of_lamCong`: disproof of `main.tex:859` via unamended `(Nlcong)`.
* `literalND_not_wellTyped_of_allI`: disproof of `main.tex:859` via unamended `(NallI)`.
* `literalND_not_wellTyped_of_exI`: disproof of `main.tex:859` via unamended `(NexI)`.
* `literalND_inconsistent`: derivation of `∅ ⊢ ⊥ : I` in unamended Figure 2 via `(NexE)`.
* Non-vacuity witness theorems instantiating `ND`, `ClassicalND`, `PluralND`, `PluralBoolND`,
  `HOLModel`, `unwinding_classical`, `unwinding_plural`, and the Section 3 set/`Bool` theorems on
  concrete non-trivial terms and contexts.
-/

public section

namespace Papers.arxiv_2302_10137

universe u

/-- Verbatim unamended Figure 2 Natural Deduction relation (`main.tex:575-854`), omitting:
- `HasKind τ .star` in `(Nlcong)` (`main.tex:636-643`) and `(NallI)` (`main.tex:825-832`),
- `HasType r τ` in `(NexI)` (`main.tex:834-839`),
- `⟨y, τ⟩ ∉ ψ.fv` in `(NexE)` (`main.tex:841-850`). -/
inductive LiteralND {α : Type u} (A : TaintAlgebra α) (extraEq : α → α → Prop) :
    Context → Term → α → Prop
  | init {Γ : Context} {φ : Term} :
      Context.Valid Γ → φ ∈ Γ → LiteralND A extraEq Γ φ A.base
  | trueI {Γ : Context} :
      Context.Valid Γ → LiteralND A extraEq Γ Term.top A.base
  | falseE {Γ : Context} {φ : Term} {ℓ : α} :
      LiteralND A extraEq Γ Term.bot ℓ → HasType φ .prop → LiteralND A extraEq Γ φ ℓ
  | lift {Γ : Context} {φ : Term} {ℓ ℓ' : α} :
      LiteralND A extraEq Γ φ ℓ → TaintLe A extraEq ℓ ℓ' → LiteralND A extraEq Γ φ ℓ'
  | refl {Γ : Context} {r : Term} {τ : PreType} :
      Context.Valid Γ → HasType r τ → LiteralND A extraEq Γ (Term.eq τ r r) A.base
  | sym {Γ : Context} {r s : Term} {τ : PreType} {ℓ : α} :
      LiteralND A extraEq Γ (Term.eq τ r s) ℓ → LiteralND A extraEq Γ (Term.eq τ s r) ℓ
  | trans {Γ : Context} {r s t : Term} {τ : PreType} {ℓ : α} :
      LiteralND A extraEq Γ (Term.eq τ r s) ℓ →
      LiteralND A extraEq Γ (Term.eq τ s t) ℓ →
      LiteralND A extraEq Γ (Term.eq τ r t) ℓ
  | lamCong {Γ : Context} {r s : Term} {x : ℕ} {τ τ' : PreType} {ℓ : α} :
      LiteralND A extraEq Γ (Term.eq τ' r s) ℓ →
      ⟨x, τ⟩ ∉ Γ.fv →
      LiteralND A extraEq Γ (Term.eq (τ.arrow τ') (Term.lam x τ r) (Term.lam x τ s)) ℓ
  | appCong {Γ : Context} {f g r s : Term} {τ τ' : PreType} {ℓ : α} :
      LiteralND A extraEq Γ (Term.eq (τ.arrow τ') f g) ℓ →
      LiteralND A extraEq Γ (Term.eq τ r s) ℓ →
      HasType (Term.app f r) τ' →
      LiteralND A extraEq Γ (Term.eq τ' (Term.app f r) (Term.app g s)) ℓ
  | subst {Γ : Context} {φ r : Term} {x : ℕ} {τ : PreType} {ℓ : α} :
      LiteralND A extraEq Γ φ ℓ →
      HasType r τ →
      LiteralND A extraEq (Γ.subst ⟨x, τ⟩ r) (φ.subst ⟨x, τ⟩ r) ℓ
  | beta {Γ : Context} {r s : Term} {x : ℕ} {τ τ' : PreType} :
      Context.Valid Γ →
      HasType (Term.lam x τ r) (τ.arrow τ') →
      HasType s τ →
      LiteralND A extraEq Γ
        (Term.eq τ' (Term.app (Term.lam x τ r) s) (r.subst ⟨x, τ⟩ s)) A.base
  | tySubst {Γ : Context} {φ : Term} {β : ℕ} {τ : PreType} {ℓ : α} :
      LiteralND A extraEq Γ φ ℓ →
      HasKind τ .star →
      LiteralND A extraEq (Γ.typeSubst β τ) (φ.typeSubst β τ) ℓ
  | eta {Γ : Context} {f : Term} {x : ℕ} {τ τ' : PreType} :
      Context.Valid Γ →
      HasType (Term.lam x τ (Term.app f (Term.var x τ))) (τ.arrow τ') →
      ⟨x, τ⟩ ∉ f.fv →
      LiteralND A extraEq Γ
        (Term.eq (τ.arrow τ') (Term.lam x τ (Term.app f (Term.var x τ))) f) A.base
  | negI {Γ : Context} {φ : Term} {ℓ : α} :
      LiteralND A extraEq (Γ ∪ {φ}) Term.bot ℓ → LiteralND A extraEq Γ φ.not ℓ
  | negE {Γ : Context} {φ : Term} {ℓ : α} :
      LiteralND A extraEq Γ φ ℓ → LiteralND A extraEq Γ φ.not ℓ → LiteralND A extraEq Γ Term.bot ℓ
  | iffE1 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      LiteralND A extraEq Γ (φ.iff ψ) ℓ → LiteralND A extraEq Γ φ ℓ → LiteralND A extraEq Γ ψ ℓ
  | wk {Γ : Context} {φ ψ : Term} {ℓ : α} :
      LiteralND A extraEq Γ φ ℓ → HasType ψ .prop → LiteralND A extraEq (Γ ∪ {ψ}) φ ℓ
  | iffE2 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      LiteralND A extraEq Γ (φ.iff ψ) ℓ → LiteralND A extraEq Γ ψ ℓ → LiteralND A extraEq Γ φ ℓ
  | iffI {Γ : Context} {φ ψ : Term} {ℓ : α} :
      LiteralND A extraEq (Γ ∪ {ψ}) φ ℓ →
      LiteralND A extraEq (Γ ∪ {φ}) ψ ℓ →
      LiteralND A extraEq Γ (φ.iff ψ) ℓ
  | conjI {Γ : Context} {φ ψ : Term} {ℓ : α} :
      LiteralND A extraEq Γ φ ℓ → LiteralND A extraEq Γ ψ ℓ → LiteralND A extraEq Γ (φ.and ψ) ℓ
  | conjE1 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      LiteralND A extraEq Γ (φ.and ψ) ℓ → LiteralND A extraEq Γ φ ℓ
  | conjE2 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      LiteralND A extraEq Γ (φ.and ψ) ℓ → LiteralND A extraEq Γ ψ ℓ
  | disjI1 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      LiteralND A extraEq Γ φ ℓ → HasType ψ .prop → LiteralND A extraEq Γ (φ.or ψ) ℓ
  | disjE {Γ : Context} {φ ψ χ : Term} {ℓ : α} :
      LiteralND A extraEq Γ (φ.or ψ) ℓ →
      LiteralND A extraEq (Γ ∪ {φ}) χ ℓ →
      LiteralND A extraEq (Γ ∪ {ψ}) χ ℓ →
      LiteralND A extraEq Γ χ ℓ
  | disjI2 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      LiteralND A extraEq Γ ψ ℓ → HasType φ .prop → LiteralND A extraEq Γ (φ.or ψ) ℓ
  | impI {Γ : Context} {φ ψ : Term} {ℓ : α} :
      LiteralND A extraEq (Γ ∪ {φ}) ψ ℓ → LiteralND A extraEq Γ (φ.imp ψ) ℓ
  | impE {Γ : Context} {φ ψ : Term} {ℓ : α} :
      LiteralND A extraEq Γ (φ.imp ψ) ℓ → LiteralND A extraEq Γ φ ℓ → LiteralND A extraEq Γ ψ ℓ
  | allE {Γ : Context} {φ r : Term} {x : ℕ} {τ : PreType} {ℓ : α} :
      LiteralND A extraEq Γ (Term.all x τ φ) ℓ →
      HasType r τ →
      LiteralND A extraEq Γ (φ.subst ⟨x, τ⟩ r) ℓ
  | allI {Γ : Context} {φ : Term} {x : ℕ} {τ : PreType} {ℓ : α} :
      LiteralND A extraEq Γ φ ℓ →
      ⟨x, τ⟩ ∉ Γ.fv →
      LiteralND A extraEq Γ (Term.all x τ φ) ℓ
  | exI {Γ : Context} {φ r : Term} {x : ℕ} {τ : PreType} {ℓ : α} :
      LiteralND A extraEq Γ (φ.subst ⟨x, τ⟩ r) ℓ →
      LiteralND A extraEq Γ (Term.ex x τ φ) ℓ
  | exE {Γ : Context} {φ ψ : Term} {x y : ℕ} {τ : PreType} {ℓ : α} :
      LiteralND A extraEq Γ (Term.ex x τ φ) ℓ →
      LiteralND A extraEq (Γ ∪ {φ.subst ⟨x, τ⟩ (Term.var y τ)}) ψ ℓ →
      ⟨y, τ⟩ ∉ Γ.fv ∪ φ.fv →
      LiteralND A extraEq Γ ψ ℓ

/-! ### Disproofs of unamended Figure 2 claims -/

private theorem not_hasKind_arrFormer_star : ¬ HasKind PreType.arrFormer .star := by
  intro h
  cases h

/-- Counterexample to Lemma @ `main.tex:859` under unamended Figure 2 `(Nlcong)`
(`main.tex:636-643`): omitting `⊢ τ : ⋆` allows deriving an ill-typed lambda equality
`(λ 0:(→). ⊤) = (λ 0:(→). ⊤)` in the empty context. -/
theorem literalND_not_wellTyped_of_lamCong {α : Type u}
    (A : TaintAlgebra α) (extraEq : α → α → Prop) :
    ∃ Γ φ ℓ, LiteralND A extraEq Γ φ ℓ ∧ ¬ HasType φ .prop := by
  let τ : PreType := PreType.arrFormer
  let φ : Term := Term.eq (τ.arrow .prop) (Term.lam 0 τ Term.top) (Term.lam 0 τ Term.top)
  refine ⟨∅, φ, A.base, ?_, ?_⟩
  · have hrefl : LiteralND A extraEq ∅ (Term.eq .prop Term.top Term.top) A.base :=
      LiteralND.refl Context.valid_empty HasType.top
    exact LiteralND.lamCong (x := 0) (τ := τ) hrefl (by simp)
  · intro hty
    obtain ⟨hlam, _, _⟩ := HasType.eq_inv hty
    obtain ⟨_, _, _, hτ⟩ := HasType.lam_inv hlam
    exact not_hasKind_arrFormer_star hτ

/-- Counterexample to Lemma @ `main.tex:859` under unamended Figure 2 `(NallI)`
(`main.tex:825-832`): omitting `⊢ τ : ⋆` allows deriving the ill-typed universally quantified
formula `∀ 0:(→). ⊤` in the empty context. -/
theorem literalND_not_wellTyped_of_allI {α : Type u}
    (A : TaintAlgebra α) (extraEq : α → α → Prop) :
    ∃ Γ φ ℓ, LiteralND A extraEq Γ φ ℓ ∧ ¬ HasType φ .prop := by
  let τ : PreType := PreType.arrFormer
  refine ⟨∅, Term.all 0 τ Term.top, A.base, ?_, ?_⟩
  · exact LiteralND.allI (x := 0) (τ := τ) (LiteralND.trueI Context.valid_empty) (by simp)
  · intro hty
    obtain ⟨_, hτ⟩ := HasType.all_inv hty
    exact not_hasKind_arrFormer_star hτ

/-- Counterexample to Lemma @ `main.tex:859` under unamended Figure 2 `(NexI)`
(`main.tex:834-839`): even when `τ = Prop` is well-kinded, omitting `⊢ r : τ` allows abstracting
a well-typed substitution instance `(λ 1:Prop. 1:Prop) ⊤` into the ill-typed formula
`∃ 0:Prop. (0:Prop) ⊤`. -/
theorem literalND_not_wellTyped_of_exI {α : Type u}
    (A : TaintAlgebra α) (extraEq : α → α → Prop) :
    ∃ Γ φ ℓ, LiteralND A extraEq Γ φ ℓ ∧ ¬ HasType φ .prop := by
  let φ₀ : Term := Term.app (Term.var 0 .prop) Term.top
  let r : Term := Term.lam 1 .prop (Term.var 1 .prop)
  let inst : Term := φ₀.subst ⟨0, .prop⟩ r
  have hinst_eq : inst = Term.app r Term.top := by
    simp [inst, φ₀]
  have hinst_ty : HasType inst .prop := by
    rw [hinst_eq]
    exact HasType.app (HasType.lam (HasType.var HasKind.prop) HasKind.prop) HasType.top
  refine ⟨{inst}, Term.ex 0 .prop φ₀, A.base, ?_, ?_⟩
  · exact LiteralND.exI (r := r)
      (LiteralND.init (Context.valid_singleton hinst_ty) (Finset.mem_singleton_self inst))
  · intro hty
    obtain ⟨hφ₀, _⟩ := HasType.ex_inv hty
    obtain ⟨σ, hvar, _⟩ := HasType.app_inv hφ₀
    obtain ⟨heq, _⟩ := HasType.var_inv hvar
    exact absurd heq (by intro h; cases h)

/-- Logical inconsistency of unamended Figure 2 (`main.tex:841-850`): omitting the side condition
`y:τ ∉ fv(ψ)` in `(NexE)` permits deriving `∅ ⊢ ⊥ : I` over every taint algebra `A`. -/
theorem literalND_inconsistent {α : Type u}
    (A : TaintAlgebra α) (extraEq : α → α → Prop) :
    LiteralND A extraEq ∅ Term.bot A.base := by
  have htop : LiteralND A extraEq ∅ Term.top A.base :=
    LiteralND.trueI Context.valid_empty
  have hex : LiteralND A extraEq ∅ (Term.ex 0 .prop (Term.var 0 .prop)) A.base := by
    have hsub : (Term.var 0 .prop).subst ⟨0, .prop⟩ Term.top = Term.top := by simp
    exact LiteralND.exI (r := Term.top) (hsub.symm ▸ htop)
  have hsub_y : (Term.var 0 .prop).subst ⟨0, .prop⟩ (Term.var 1 .prop) = Term.var 1 .prop := by
    simp
  have hctx : ({Term.var 1 .prop} : Context) =
      ∅ ∪ {(Term.var 0 .prop).subst ⟨0, .prop⟩ (Term.var 1 .prop)} := by
    simp [hsub_y]
  have hprem : LiteralND A extraEq
      (∅ ∪ {(Term.var 0 .prop).subst ⟨0, .prop⟩ (Term.var 1 .prop)})
      (Term.var 1 .prop) A.base := by
    rw [← hctx]
    exact LiteralND.init (Context.valid_singleton (HasType.var HasKind.prop)) (by simp)
  have hnotfv : (⟨1, .prop⟩ : TermVar) ∉ Context.fv ∅ ∪ (Term.var 0 .prop).fv := by
    simp
  have hfree : LiteralND A extraEq ∅ (Term.var 1 .prop) A.base :=
    LiteralND.exE hex hprem hnotfv
  have hbot := LiteralND.subst (x := 1) (τ := .prop) (r := Term.bot) hfree HasType.bot
  simpa using hbot

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness for `PluralLabel` strict hierarchy `I < W < C < Ch` and `CoreND`
consistency on a non-trivial concrete taint algebra. -/
theorem witness_taint_hierarchy_and_consistency :
    (TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.I PluralLabel.W ∧
      TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.W PluralLabel.C ∧
      TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.C PluralLabel.Ch) ∧
    (¬ TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.W PluralLabel.I ∧
      ¬ TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.C PluralLabel.W ∧
      ¬ TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.Ch PluralLabel.C) ∧
    ¬ PluralBoolND ∅ Term.bot PluralLabel.Ch :=
  ⟨plural_chain_le, plural_strict_separation, pluralBoolND_consistent PluralLabel.Ch⟩

/-- Non-vacuity witness for `ClassicalND.peirce`, `unwinding_classical_to_core`, and
`pluralBoolND_sound` on concrete non-trivial free variables `p = 0:Prop` and `q = 1:Prop`. -/
theorem witness_classical_peirce_and_unwinding :
    let p := Term.var 0 .prop
    let q := Term.var 1 .prop
    let peirceFormula := ((p.imp q).imp p).imp p
    ClassicalND ∅ peirceFormula ClassicalLabel.C ∧
      CoreND (TaintExpr.algebra Unit) ClassicalEq ∅
        (emFormula.imp peirceFormula) ClassicalLabel.I ∧
      ∀ (M : HOLModel) (env : SemEnv M),
        evalFormula M env peirceFormula := by
  intro p q peirceFormula
  have hp : HasType p .prop := HasType.var HasKind.prop
  have hq : HasType q .prop := HasType.var HasKind.prop
  have hpeirce : ClassicalND ∅ peirceFormula ClassicalLabel.C :=
    ClassicalND.peirce hp hq
  have hunw : CoreND (TaintExpr.algebra Unit) ClassicalEq ∅
      (emFormula.imp peirceFormula) ClassicalLabel.I :=
    unwinding_classical_to_core hpeirce
  refine ⟨hpeirce, hunw, fun M env => ?_⟩
  have hpeirce_pl : PluralND ∅ peirceFormula PluralLabel.C := by
    have hlem : PluralND ∅ (p.or p.not) PluralLabel.C :=
      ND.ax (PluralAx.lem Context.valid_empty hp)
    have h1 : PluralND ({((p.imp q).imp p)} ∪ {p}) p PluralLabel.C :=
      ND.lift (ND.init (Context.valid_union
        (Context.valid_singleton (HasType.imp (HasType.imp hp hq) hp))
        (Context.valid_singleton hp)) (by simp))
        (TaintLe.base_le trivial)
    have h2 : PluralND ({((p.imp q).imp p)} ∪ {p.not}) p PluralLabel.C := by
      have hv : Context.Valid ({((p.imp q).imp p)} ∪ {p.not}) :=
        Context.valid_union
          (Context.valid_singleton (HasType.imp (HasType.imp hp hq) hp))
          (Context.valid_singleton (HasType.not hp))
      have hbot : PluralND (({((p.imp q).imp p)} ∪ {p.not}) ∪ {p}) Term.bot PluralLabel.I :=
        ND.negE (φ := p)
          (ND.init (Context.valid_union hv (Context.valid_singleton hp)) (by simp))
          (ND.init (Context.valid_union hv (Context.valid_singleton hp)) (by simp))
      have hpq : PluralND ({((p.imp q).imp p)} ∪ {p.not}) (p.imp q) PluralLabel.I :=
        ND.impI (ND.falseE hbot hq)
      exact ND.lift (ND.impE (ND.init hv (by simp)) hpq) (TaintLe.base_le trivial)
    have hlem' : PluralND {((p.imp q).imp p)} (p.or p.not) PluralLabel.C := by
      simpa using ND.wk hlem (HasType.imp (HasType.imp hp hq) hp)
    have hd : PluralND {((p.imp q).imp p)} p PluralLabel.C := ND.disjE hlem' h1 h2
    simpa using ND.impI (Γ := ∅) (by simpa using hd)
  have htr : PluralBoolND ∅ peirceFormula PluralLabel.C :=
    ND.mono (fun _ _ e => e) (fun _ _ _ a => PluralBoolAx.plural a) hpeirce_pl
  exact pluralBoolND_sound htr M env (fun _ h => by cases h)

/-- Non-vacuity witness for Section 3 set constructions (`setUnion_comm_I`,
`setCmpl_comp_setCmpl_C`) and `Bool` examples (`exists_drop_Ch`) on a concrete type variable
`α = 0` and concrete set variables `S`, `T`. -/
theorem witness_section3_sets_and_bool :
    let α := PreType.var 0
    let S := Term.var 1 (α.arrow .prop)
    let T := Term.var 2 (α.arrow .prop)
    CoreND (TaintExpr.algebra PluralAtom) PluralEq ∅
      (Term.eq (α.arrow .prop) (Term.setUnion α S T) (Term.setUnion α T S)) PluralLabel.I ∧
    ClassicalND ∅ (Term.eq ((α.arrow .prop).arrow (α.arrow .prop))
      (Term.comp (α.arrow .prop) (Term.setCmpl α) (Term.setCmpl α))
      (Term.idTerm (α.arrow .prop))) ClassicalLabel.C ∧
    PluralBoolND ∅
      (Term.ex 4 (PreType.prop.arrow .bool)
        (Term.all 2 .prop
          (Term.app (Term.app Term.propBoolRel (Term.var 2 .prop))
            (Term.app (Term.var 4 (PreType.prop.arrow .bool)) (Term.var 2 .prop)))))
      PluralLabel.Ch := by
  intro α S T
  have hα : HasKind α .star := HasKind.var 0
  have hS : HasType S (α.arrow .prop) := HasType.var (HasKind.arrow hα HasKind.prop)
  have hT : HasType T (α.arrow .prop) := HasType.var (HasKind.arrow hα HasKind.prop)
  exact ⟨setUnion_comm_I Context.valid_empty hS hT,
    setCmpl_comp_setCmpl_C Context.valid_empty hα,
    exists_drop_Ch Context.valid_empty⟩

/-- Non-vacuity witness for `unwinding_plural` on a concrete classical theorem
(`¬¬p ⟶ p` for `p = 0:Prop`). -/
theorem witness_unwinding_plural :
    let p := Term.var 0 .prop
    PluralND ∅ (p.not.not.imp p) PluralLabel.C ∧
      PluralND ∅ (emFormula.imp (p.not.not.imp p)) PluralLabel.I := by
  intro p
  have hp : HasType p .prop := HasType.var HasKind.prop
  have hdne : PluralND ∅ (p.not.not.imp p) PluralLabel.C := by
    have hlem : PluralND {p.not.not} (p.or p.not) PluralLabel.C :=
      ND.ax (PluralAx.lem (Context.valid_singleton (HasType.not (HasType.not hp))) hp)
    have h1 : PluralND ({p.not.not} ∪ {p}) p PluralLabel.C :=
      ND.lift (ND.init (Context.valid_union
        (Context.valid_singleton (HasType.not (HasType.not hp)))
        (Context.valid_singleton hp)) (by simp))
        (TaintLe.base_le trivial)
    have h2 : PluralND ({p.not.not} ∪ {p.not}) p PluralLabel.C := by
      have hv : Context.Valid ({p.not.not} ∪ {p.not}) :=
        Context.valid_union
          (Context.valid_singleton (HasType.not (HasType.not hp)))
          (Context.valid_singleton (HasType.not hp))
      have hnp : PluralND ({p.not.not} ∪ {p.not}) p.not PluralLabel.I :=
        ND.init hv (Finset.mem_union_right _ (Finset.mem_singleton_self p.not))
      have hnnp : PluralND ({p.not.not} ∪ {p.not}) p.not.not PluralLabel.I :=
        ND.init hv (Finset.mem_union_left _ (Finset.mem_singleton_self p.not.not))
      exact ND.lift (ND.falseE (ND.negE hnp hnnp) hp) (TaintLe.base_le trivial)
    have hd : PluralND {p.not.not} p PluralLabel.C := ND.disjE hlem h1 h2
    exact ND.impI (Γ := ∅) (by simpa using hd)
  exact ⟨hdne, unwinding_plural hdne⟩

end Papers.arxiv_2302_10137

end
