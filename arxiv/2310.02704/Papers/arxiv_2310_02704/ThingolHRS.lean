module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terru Stübinger, Lars Hupel, "Extending
   Isabelle/HOL's Code Generator with support for the Go programming language",
   arXiv:2310.02704, https://arxiv.org/abs/2310.02704, DOI:
   https://doi.org/10.1007/978-3-031-71177-0_1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Relation
public import Papers.arxiv_2310_02704.Thingol

/-!
# Thingol Determinism, Evaluator Soundness, and Higher-Order Rewrite System (HRS)

Establishes the metatheory of Thingol from Section 2 (`\label{sec:thingol}`, `main.tex:167-170`)
of Terru Stübinger and Lars Hupel, *Extending Isabelle/HOL's Code Generator with support for the
Go programming language* (`arXiv:2310.02704`):

- Determinism of Thingol's call-by-value big-step semantics (`thingolEval_deterministic`).
- Soundness of the computable fuel-bounded evaluator (`evalThingolFuel_sound`).
- Formalization of Thingol's non-deterministic Higher-Order Rewrite System (`HrsStep`, `hrsLTS`,
  `HrsMulti`) packaged via `Cslib.LTS`.
- Consistency of the HRS on saturated algebraic data values (`wellArityDataVal_hrs_normal`,
  `wellArityDataVal_hrsMulti_eq`).
- Soundness of closed call-by-value Thingol evaluation with respect to the HRS
  (`thingolEval_sound_hrs`).

## Main definitions

- `HrsDictStep`, `HrsStep`: one-step HRS rewrite relations on dictionary expressions and terms.
- `hrsLTS`, `HrsMulti`: `Cslib.LTS`-packaged HRS and its reflexive-transitive reachability.
- `WellArityDataVal`: saturated first-order algebraic data values.

## Main results

- `thingolEval_deterministic`: call-by-value Thingol evaluation is deterministic.
- `evalThingolFuel_sound`: computable Thingol evaluation is sound wrt `ThingolEval`.
- `hrsMulti_iff_reflTransGen`: `HrsMulti` agrees with `Relation.ReflTransGen (HrsStep P)`.
- `wellArityDataVal_hrs_normal`: well-saturated data values are strict HRS normal forms.
- `wellArityDataVal_hrsMulti_eq`: HRS consistency on saturated data values.
-/

namespace Papers.arxiv_2310_02704

public section

/-! ### Determinism of Thingol Call-by-Value Big-Step Semantics -/

mutual
  /-- `ThingolEval` is deterministic: any two evaluations of the same term yield equal values. -/
  theorem thingolEval_deterministic {P : ThingolProg} {ρ : ThingolEnv} {t : ThingolTerm}
      {v₁ : ThingolVal} (h₁ : ThingolEval P ρ t v₁) :
      ∀ {v₂ : ThingolVal}, ThingolEval P ρ t v₂ → v₁ = v₂ := by
    match h₁ with
    | .var hlk =>
        intro _ h₂
        cases h₂ with
        | var hlk₂ => exact Option.some.inj (hlk.symm.trans hlk₂)
        | constApp hsp | constUnsat hsp | conApp hsp | conUnsat hsp
        | classOpApp hsp | classOpUnsat hsp => simp [ThingolTerm.splitApp] at hsp
    | .lam =>
        intro _ h₂
        cases h₂ with
        | lam => rfl
        | constApp hsp | constUnsat hsp | conApp hsp | conUnsat hsp
        | classOpApp hsp | classOpUnsat hsp => simp [ThingolTerm.splitApp] at hsp
    | .constApp hsp hfun hle hdvs _ hvs hfc hbd happ =>
        intro _ h₂
        cases h₂ with
        | var | lam | case_ => simp [ThingolTerm.splitApp] at hsp
        | lamApp hnot => rw [hsp] at hnot; exact False.elim hnot
        | constUnsat hsp₂ hfun₂ hlt₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hfun] at hfun₂; cases hfun₂; omega
        | conApp hsp₂ | conUnsat hsp₂ | classOpApp hsp₂ | classOpUnsat hsp₂ =>
            rw [hsp] at hsp₂; cases hsp₂
        | constApp hsp₂ hfun₂ _ hdvs₂ _ hvs₂ hfc₂ hbd₂ happ₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hfun] at hfun₂; cases hfun₂
            have hdEq := dictListEval_deterministic hdvs hdvs₂; subst hdEq
            have hvsEq := thingolListEval_deterministic hvs hvs₂; subst hvsEq
            rw [hfc] at hfc₂; cases hfc₂
            have hvFunEq := thingolEval_deterministic hbd hbd₂; subst hvFunEq
            exact thingolApplyList_deterministic happ happ₂
    | .constUnsat hsp hfun hlt he =>
        intro _ h₂
        cases h₂ with
        | var | lam | case_ => simp [ThingolTerm.splitApp] at hsp
        | lamApp hnot => rw [hsp] at hnot; exact False.elim hnot
        | constApp hsp₂ hfun₂ hle₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hfun] at hfun₂; cases hfun₂; omega
        | conApp hsp₂ | conUnsat hsp₂ | classOpApp hsp₂ | classOpUnsat hsp₂ =>
            rw [hsp] at hsp₂; cases hsp₂
        | constUnsat hsp₂ hfun₂ _ he₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hfun] at hfun₂; cases hfun₂
            exact thingolEval_deterministic he he₂
    | .conApp hsp hct heq hvs =>
        intro _ h₂
        cases h₂ with
        | var | lam | case_ => simp [ThingolTerm.splitApp] at hsp
        | lamApp hnot => rw [hsp] at hnot; exact False.elim hnot
        | constApp hsp₂ | constUnsat hsp₂ | classOpApp hsp₂ | classOpUnsat hsp₂ =>
            rw [hsp] at hsp₂; cases hsp₂
        | conUnsat hsp₂ hct₂ hlt₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hct] at hct₂; cases hct₂; omega
        | conApp hsp₂ hct₂ _ hvs₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hct] at hct₂; cases hct₂
            rw [thingolListEval_deterministic hvs hvs₂]
    | .conUnsat hsp hct hlt he =>
        intro _ h₂
        cases h₂ with
        | var | lam | case_ => simp [ThingolTerm.splitApp] at hsp
        | lamApp hnot => rw [hsp] at hnot; exact False.elim hnot
        | constApp hsp₂ | constUnsat hsp₂ | classOpApp hsp₂ | classOpUnsat hsp₂ =>
            rw [hsp] at hsp₂; cases hsp₂
        | conApp hsp₂ hct₂ heq₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hct] at hct₂; cases hct₂; omega
        | conUnsat hsp₂ hct₂ _ he₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hct] at hct₂; cases hct₂
            exact thingolEval_deterministic he he₂
    | .classOpApp hsp hms hle hd hm _ hvs hb happ =>
        intro _ h₂
        cases h₂ with
        | var | lam | case_ => simp [ThingolTerm.splitApp] at hsp
        | lamApp hnot => rw [hsp] at hnot; exact False.elim hnot
        | constApp hsp₂ | constUnsat hsp₂ | conApp hsp₂ | conUnsat hsp₂ =>
            rw [hsp] at hsp₂; cases hsp₂
        | classOpUnsat hsp₂ hms₂ hlt₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hms] at hms₂; cases hms₂; omega
        | classOpApp hsp₂ hms₂ _ hd₂ hm₂ _ hvs₂ hb₂ happ₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hms] at hms₂; cases hms₂
            have hdEq := dictEval_deterministic hd hd₂; cases hdEq
            rw [hm] at hm₂; cases hm₂
            have hvsEq := thingolListEval_deterministic hvs hvs₂; subst hvsEq
            have hvResEq := thingolEval_deterministic hb hb₂; subst hvResEq
            exact thingolApplyList_deterministic happ happ₂
    | .classOpUnsat hsp hms hlt he =>
        intro _ h₂
        cases h₂ with
        | var | lam | case_ => simp [ThingolTerm.splitApp] at hsp
        | lamApp hnot => rw [hsp] at hnot; exact False.elim hnot
        | constApp hsp₂ | constUnsat hsp₂ | conApp hsp₂ | conUnsat hsp₂ =>
            rw [hsp] at hsp₂; cases hsp₂
        | classOpApp hsp₂ hms₂ hle₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hms] at hms₂; cases hms₂; omega
        | classOpUnsat hsp₂ hms₂ _ he₂ =>
            rw [hsp] at hsp₂; cases hsp₂; rw [hms] at hms₂; cases hms₂
            exact thingolEval_deterministic he he₂
    | .lamApp hnot h1 h2 hb =>
        intro _ h₂
        cases h₂ with
        | constApp hsp₂ | constUnsat hsp₂ | conApp hsp₂ | conUnsat hsp₂
        | classOpApp hsp₂ | classOpUnsat hsp₂ => rw [hsp₂] at hnot; exact False.elim hnot
        | lamApp _ h1₂ h2₂ hb₂ =>
            have hclo := thingolEval_deterministic h1 h1₂; cases hclo
            have hv2 := thingolEval_deterministic h2 h2₂; subst hv2
            exact thingolEval_deterministic hb hb₂
    | .case_ hs hbr hb =>
        intro _ h₂
        cases h₂ with
        | constApp hsp₂ | constUnsat hsp₂ | conApp hsp₂ | conUnsat hsp₂
        | classOpApp hsp₂ | classOpUnsat hsp₂ => simp [ThingolTerm.splitApp] at hsp₂
        | case_ hs₂ hbr₂ hb₂ =>
            have hvs := thingolEval_deterministic hs hs₂; subst hvs
            rw [hbr] at hbr₂; cases hbr₂
            exact thingolEval_deterministic hb hb₂
  termination_by structural h₁

  /-- `ThingolApplyList` is deterministic. -/
  theorem thingolApplyList_deterministic {P : ThingolProg} {ρ : ThingolEnv} {vf : ThingolVal}
      {ts : List ThingolTerm} {v₁ : ThingolVal} (h₁ : ThingolApplyList P ρ vf ts v₁) :
      ∀ {v₂ : ThingolVal}, ThingolApplyList P ρ vf ts v₂ → v₁ = v₂ := by
    match h₁ with
    | .nil => intro _ h₂; cases h₂; rfl
    | .cons ha hb hrest =>
        intro _ h₂
        cases h₂ with
        | cons ha₂ hb₂ hrest₂ =>
            have hva := thingolEval_deterministic ha ha₂; subst hva
            have hvm := thingolEval_deterministic hb hb₂; subst hvm
            exact thingolApplyList_deterministic hrest hrest₂
  termination_by structural h₁

  /-- `ThingolListEval` is deterministic. -/
  theorem thingolListEval_deterministic {P : ThingolProg} {ρ : ThingolEnv} {ts : List ThingolTerm}
      {vs₁ : List ThingolVal} (h₁ : ThingolListEval P ρ ts vs₁) :
      ∀ {vs₂ : List ThingolVal}, ThingolListEval P ρ ts vs₂ → vs₁ = vs₂ := by
    match h₁ with
    | .nil => intro _ h₂; cases h₂; rfl
    | .cons h1 h2 =>
        intro _ h₂
        cases h₂ with
        | cons h1₂ h2₂ =>
            rw [thingolEval_deterministic h1 h1₂, thingolListEval_deterministic h2 h2₂]
  termination_by structural h₁

  /-- `DictEval` is deterministic. -/
  theorem dictEval_deterministic {P : ThingolProg} {ρ : ThingolEnv} {d : DictExpr}
      {v₁ : ThingolVal} (h₁ : DictEval P ρ d v₁) :
      ∀ {v₂ : ThingolVal}, DictEval P ρ d v₂ → v₁ = v₂ := by
    match h₁ with
    | .dVar hlk =>
        intro _ h₂
        cases h₂ with
        | dVar hlk₂ => exact Option.some.inj (hlk.symm.trans hlk₂)
    | .dSuper hin hsup =>
        intro _ h₂
        cases h₂ with
        | dSuper hin₂ hsup₂ =>
            have heq := dictEval_deterministic hin hin₂; cases heq
            exact Option.some.inj (hsup.symm.trans hsup₂)
    | .dInst hinst hsub _ hsup =>
        intro _ h₂
        cases h₂ with
        | dInst hinst₂ hsub₂ _ hsup₂ =>
            rw [hinst] at hinst₂; cases hinst₂
            have hsubEq := dictListEval_deterministic hsub hsub₂; subst hsubEq
            have hsupEq := dictListEval_deterministic hsup hsup₂; subst hsupEq
            rfl
  termination_by structural h₁

  /-- `DictListEval` is deterministic. -/
  theorem dictListEval_deterministic {P : ThingolProg} {ρ : ThingolEnv} {ds : List DictExpr}
      {vs₁ : List ThingolVal} (h₁ : DictListEval P ρ ds vs₁) :
      ∀ {vs₂ : List ThingolVal}, DictListEval P ρ ds vs₂ → vs₁ = vs₂ := by
    match h₁ with
    | .nil => intro _ h₂; cases h₂; rfl
    | .cons h1 h2 =>
        intro _ h₂
        cases h₂ with
        | cons h1₂ h2₂ =>
            rw [dictEval_deterministic h1 h1₂, dictListEval_deterministic h2 h2₂]
  termination_by structural h₁
end

/-! ### Soundness of the Computable Fuel-Bounded Thingol Evaluator -/

/-- Soundness of the computable fuel-bounded evaluator with respect to `ThingolEval`. -/
theorem evalThingolFuel_sound_all (fuel : ℕ) (P : ThingolProg) :
    (∀ ρ t v, evalThingolFuel fuel P ρ t = some v → ThingolEval P ρ t v) ∧
    (∀ ρ vf ts v, evalApplyListFuel fuel P ρ vf ts = some v → ThingolApplyList P ρ vf ts v) ∧
    (∀ ρ ts vs, evalThingolListFuel fuel P ρ ts = some vs → ThingolListEval P ρ ts vs) ∧
    (∀ ρ d v, evalDictFuel fuel P ρ d = some v → DictEval P ρ d v) ∧
    (∀ ρ ds vs, evalDictListFuel fuel P ρ ds = some vs → DictListEval P ρ ds vs) := by
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ _ h; simp [evalThingolFuel] at h
      · intro ρ vf ts v h
        cases ts with
        | nil => simp only [evalApplyListFuel, Option.some.injEq] at h; subst h; exact .nil
        | cons _ _ => simp [evalApplyListFuel] at h
      · intro ρ ts vs h
        cases ts with
        | nil => simp only [evalThingolListFuel, Option.some.injEq] at h; subst h; exact .nil
        | cons _ _ => simp [evalThingolListFuel] at h
      · intro _ _ _ h; simp [evalDictFuel] at h
      · intro ρ ds vs h
        cases ds with
        | nil => simp only [evalDictListFuel, Option.some.injEq] at h; subst h; exact .nil
        | cons _ _ => simp [evalDictListFuel] at h
  | succ n ih =>
      obtain ⟨ihT, ihA, ihTL, ihD, ihDL⟩ := ih
      have hT : ∀ ρ t v, evalThingolFuel (n + 1) P ρ t = some v → ThingolEval P ρ t v := by
        intro ρ t v h
        unfold evalThingolFuel at h
        cases hsp : t.splitApp with
        | mk hd args =>
            rw [hsp] at h
            cases hd with
            | const f τs ds =>
                cases hfun : P.lookupFun f with
                | none => simp [hfun] at h
                | some fd =>
                    simp only [hfun] at h
                    by_cases hle : fd.paramTys.length ≤ args.length
                    · simp only [hle, ↓reduceIte] at h
                      cases hdvs : evalDictListFuel n P ρ ds with
                      | none => simp [hdvs] at h
                      | some dvs =>
                          simp only [hdvs] at h
                          by_cases hdlen : dvs.length = fd.dictParams.length
                          · simp only [hdlen, ↓reduceIte] at h
                            cases hvs : evalThingolListFuel n P ρ
                                (args.take fd.paramTys.length) with
                            | none => simp [hvs] at h
                            | some vs =>
                                simp only [hvs] at h
                                cases hfc : findMatchingClause (fd.tyParams.zip τs)
                                    fd.clauses vs with
                                | none => simp [hfc] at h
                                | some p =>
                                    rcases p with ⟨σ, rhs⟩
                                    simp only [hfc] at h
                                    cases hbd : evalThingolFuel n P
                                        (σ ++ (fd.dictParams.map Prod.fst).zip dvs) rhs with
                                    | none => simp [hbd] at h
                                    | some vFun =>
                                        simp only [hbd] at h
                                        exact .constApp hsp hfun hle (ihDL _ _ _ hdvs) hdlen
                                          (ihTL _ _ _ hvs) hfc (ihT _ _ _ hbd)
                                          (ihA _ _ _ _ h)
                          · simp [hdlen] at h
                    · simp only [hle, ↓reduceIte] at h
                      exact .constUnsat hsp hfun (Nat.lt_of_not_ge hle) (ihT _ _ _ h)
            | con c τs =>
                cases hct : P.lookupCtor c with
                | none => simp [hct] at h
                | some pair =>
                    rcases pair with ⟨dt, cd⟩
                    simp only [hct] at h
                    by_cases heq : args.length = cd.argTys.length
                    · simp only [heq, ↓reduceIte, Option.map_eq_some_iff] at h
                      rcases h with ⟨vs, hvs, rfl⟩
                      exact .conApp hsp hct heq (ihTL _ _ _ hvs)
                    · simp only [heq, ↓reduceIte] at h
                      by_cases hlt : args.length < cd.argTys.length
                      · simp only [hlt, ↓reduceIte] at h
                        exact .conUnsat hsp hct hlt (ihT _ _ _ h)
                      · simp [hlt] at h
            | classOp cls m d =>
                cases hms : P.lookupMethodSig cls m with
                | none => simp [hms] at h
                | some ms =>
                    simp only [hms] at h
                    by_cases hle : ms.arity ≤ args.length
                    · simp only [hle, ↓reduceIte] at h
                      cases hd : evalDictFuel n P ρ d with
                      | none => simp [hd] at h
                      | some dv =>
                          cases dv with
                          | conVal _ _ _ | clos _ _ _ _ _ => simp [hd] at h
                          | dictVal instName cls' tyArgs subDicts supers methods =>
                              simp only [hd] at h
                              by_cases hcls : cls' = cls
                              · subst hcls
                                simp only [↓reduceIte] at h
                                cases hm : methods.lookup m with
                                | none => simp [hm] at h
                                | some entry =>
                                    rcases entry with ⟨params, retTy, body, mEnv⟩
                                    simp only [hm] at h
                                    by_cases hplen : params.length = ms.arity
                                    · simp only [hplen, ↓reduceIte] at h
                                      cases hvs : evalThingolListFuel n P ρ
                                          (args.take ms.arity) with
                                      | none => simp [hvs] at h
                                      | some vs =>
                                          simp only [hvs] at h
                                          cases hbd : evalThingolFuel n P
                                              ((params.map Prod.fst).zip vs ++ mEnv) body with
                                          | none => simp [hbd] at h
                                          | some vRes =>
                                              simp only [hbd] at h
                                              exact .classOpApp hsp hms hle (ihD _ _ _ hd) hm hplen
                                                (ihTL _ _ _ hvs) (ihT _ _ _ hbd) (ihA _ _ _ _ h)
                                    · simp [hplen] at h
                              · simp [hcls] at h
                    · simp only [hle, ↓reduceIte] at h
                      exact .classOpUnsat hsp hms (Nat.lt_of_not_ge hle) (ihT _ _ _ h)
            | var _ | lam _ _ _ _ | app _ _ | case_ _ _ _ _ =>
                cases t with
                | var x => exact .var h
                | lam x τ γ body =>
                    simp only [Option.some.injEq] at h
                    subst h
                    exact .lam
                | app t₁ t₂ =>
                    cases h1 : evalThingolFuel n P ρ t₁ with
                    | none => simp [h1] at h
                    | some v1 =>
                        cases v1 with
                        | conVal _ _ _ | dictVal _ _ _ _ _ _ => simp [h1] at h
                        | clos x τ γ body ρClo =>
                            cases h2 : evalThingolFuel n P ρ t₂ with
                            | none => simp [h1, h2] at h
                            | some v2 =>
                                simp only [h1, h2] at h
                                have hnot : (match (ThingolTerm.app t₁ t₂).splitApp.1 with
                                  | .const _ _ _ | .con _ _ | .classOp _ _ _ => False
                                  | _ => True) := by
                                  rw [hsp]; trivial
                                exact .lamApp hnot (ihT _ _ _ h1) (ihT _ _ _ h2) (ihT _ _ _ h)
                | case_ scrut τ γ branches =>
                    cases hs : evalThingolFuel n P ρ scrut with
                    | none => simp [hs] at h
                    | some vs =>
                        simp only [hs] at h
                        cases hbr : findMatchingBranch branches vs with
                        | none => simp [hbr] at h
                        | some p =>
                            rcases p with ⟨σ, body⟩
                            simp only [hbr] at h
                            exact .case_ (ihT _ _ _ hs) hbr (ihT _ _ _ h)
                | const _ _ _ | con _ _ | classOp _ _ _ => simp at h
      have hA : ∀ ρ vf ts v, evalApplyListFuel (n + 1) P ρ vf ts = some v →
          ThingolApplyList P ρ vf ts v := by
        intro ρ vf ts v h
        cases ts with
        | nil => simp only [evalApplyListFuel, Option.some.injEq] at h; subst h; exact .nil
        | cons a rest =>
            cases vf with
            | conVal _ _ _ | dictVal _ _ _ _ _ _ => simp [evalApplyListFuel] at h
            | clos x τ γ body ρClo =>
                simp only [evalApplyListFuel] at h
                cases ha : evalThingolFuel n P ρ a with
                | none => simp [ha] at h
                | some va =>
                    simp only [ha] at h
                    cases hbd : evalThingolFuel n P ((x, va) :: ρClo) body with
                    | none => simp [hbd] at h
                    | some vMid =>
                        simp only [hbd] at h
                        exact .cons (ihT _ _ _ ha) (ihT _ _ _ hbd) (ihA _ _ _ _ h)
      have hTL : ∀ ρ ts vs, evalThingolListFuel (n + 1) P ρ ts = some vs →
          ThingolListEval P ρ ts vs := by
        intro ρ ts vs h
        cases ts with
        | nil => simp only [evalThingolListFuel, Option.some.injEq] at h; subst h; exact .nil
        | cons t ts =>
            simp only [evalThingolListFuel] at h
            cases ht : evalThingolFuel n P ρ t with
            | none => simp [ht] at h
            | some v =>
                cases hts : evalThingolListFuel n P ρ ts with
                | none => simp [ht, hts] at h
                | some vs' =>
                    simp only [ht, hts, Option.some.injEq] at h; subst h
                    exact .cons (ihT _ _ _ ht) (ihTL _ _ _ hts)
      have hD : ∀ ρ d v, evalDictFuel (n + 1) P ρ d = some v → DictEval P ρ d v := by
        intro ρ d v h
        cases d with
        | dVar x => simp only [evalDictFuel] at h; exact .dVar h
        | dSuper cls superCls inner =>
            simp only [evalDictFuel] at h
            cases hin : evalDictFuel n P ρ inner with
            | none => simp [hin] at h
            | some dv =>
                cases dv with
                | conVal _ _ _ | clos _ _ _ _ _ => simp [hin] at h
                | dictVal instName cls' tyArgs subDicts supers methods =>
                    simp only [hin] at h
                    by_cases hcls : cls' = cls
                    · subst hcls
                      simp only [↓reduceIte] at h
                      exact .dSuper (ihD _ _ _ hin) h
                    · simp [hcls] at h
        | dInst instName τs subDicts =>
            simp only [evalDictFuel] at h
            cases hinst : P.lookupInstance instName with
            | none => simp [hinst] at h
            | some inst =>
                simp only [hinst] at h
                cases hsub : evalDictListFuel n P ρ subDicts with
                | none => simp [hsub] at h
                | some subVals =>
                    simp only [hsub] at h
                    by_cases hlen : subVals.length = inst.dictParams.length
                    · simp only [hlen, ↓reduceIte] at h
                      cases hsup : evalDictListFuel n P
                          ((inst.dictParams.map Prod.fst).zip subVals)
                          (inst.superDicts.map fun p ↦ p.2.substTy (inst.tyParams.zip τs)) with
                      | none => simp [hsup] at h
                      | some superVals =>
                          simp only [hsup, Option.some.injEq] at h; subst h
                          exact .dInst hinst (ihDL _ _ _ hsub) hlen (ihDL _ _ _ hsup)
                    · simp [hlen] at h
      have hDL : ∀ ρ ds vs, evalDictListFuel (n + 1) P ρ ds = some vs →
          DictListEval P ρ ds vs := by
        intro ρ ds vs h
        cases ds with
        | nil => simp only [evalDictListFuel, Option.some.injEq] at h; subst h; exact .nil
        | cons d ds =>
            simp only [evalDictListFuel] at h
            cases hd : evalDictFuel n P ρ d with
            | none => simp [hd] at h
            | some v =>
                cases hds : evalDictListFuel n P ρ ds with
                | none => simp [hd, hds] at h
                | some vs' =>
                    simp only [hd, hds, Option.some.injEq] at h; subst h
                    exact .cons (ihD _ _ _ hd) (ihDL _ _ _ hds)
      exact ⟨hT, hA, hTL, hD, hDL⟩

/-- Soundness corollary for term evaluation via `evalThingolFuel`. -/
theorem evalThingolFuel_sound {fuel : ℕ} {P : ThingolProg} {ρ : ThingolEnv} {t : ThingolTerm}
    {v : ThingolVal} (h : evalThingolFuel fuel P ρ t = some v) : ThingolEval P ρ t v :=
  (evalThingolFuel_sound_all fuel P).1 ρ t v h

/-! ### Higher-Order Rewrite System (HRS) Semantics via `Cslib.LTS` (`§2, main.tex:167-170`) -/

/-- Pattern matching on closed syntactic terms for Thingol's Higher-Order Rewrite System. -/
@[expose]
def matchPatTerm : ThingolPat → ThingolTerm → Option (List (String × ThingolTerm))
  | .pvar x, t => some [(x, t)]
  | .pcon c τs pats, t =>
      match t.splitApp with
      | (.con c' τs', args) =>
          if c == c' && τs == τs' && pats.length == args.length then
            matchPatsTerm pats args
          else none
      | _ => none
where
  /-- Pointwise syntactic pattern matching on lists of Thingol patterns and terms. -/
  matchPatsTerm : List ThingolPat → List ThingolTerm → Option (List (String × ThingolTerm))
    | [], [] => some []
    | p :: ps, t :: ts =>
        (matchPatTerm p t).bind fun b1 ↦
          (matchPatsTerm ps ts).map fun b2 ↦ b2 ++ b1
    | _, _ => none

/-- First matching branch in a syntactic `case` expression under HRS rewriting. -/
@[expose]
def findMatchingBranchTerm (branches : List (ThingolPat × ThingolTerm)) (scrut : ThingolTerm) :
    Option (List (String × ThingolTerm) × ThingolTerm) :=
  match branches with
  | [] => none
  | (p, b) :: rest =>
      match matchPatTerm p scrut with
      | some σ => some (σ, b)
      | none => findMatchingBranchTerm rest scrut

/-- First matching clause of a top-level function under HRS rewriting. -/
@[expose]
def findMatchingClauseTerm (θ : List (String × ThingolTy)) (clauses : List FunClause)
    (args : List ThingolTerm) : Option (List (String × ThingolTerm) × ThingolTerm) :=
  match clauses with
  | [] => none
  | cl :: rest =>
      match matchPatTerm.matchPatsTerm (ThingolPat.substTy.substTyList θ cl.pats) args with
      | some σ => some (σ, cl.rhs.substTy θ)
      | none => findMatchingClauseTerm θ rest args

/-- One-step reduction of dictionary expressions inside Thingol's HRS (superclass projection
on an instance dictionary). -/
inductive HrsDictStep (P : ThingolProg) : DictExpr → DictExpr → Prop where
  /-- Superclass projection `dSuper cls superCls (dInst instName τs subDicts)` reduces to the
  instantiated superclass dictionary expression. -/
  | dSuper {cls superCls instName τs subDicts inst superExpr} :
      P.lookupInstance instName = some inst →
      inst.clsName = cls →
      subDicts.length = inst.dictParams.length →
      inst.superDicts.lookup superCls = some superExpr →
      HrsDictStep P (.dSuper cls superCls (.dInst instName τs subDicts))
        ((superExpr.substTy (inst.tyParams.zip τs)).substDict
          ((inst.dictParams.map Prod.fst).zip subDicts))
  /-- Congruence under `dSuper`. -/
  | congSuper {cls superCls d₁ d₂} :
      HrsDictStep P d₁ d₂ →
      HrsDictStep P (.dSuper cls superCls d₁) (.dSuper cls superCls d₂)
  /-- Congruence inside an instance dictionary's sub-dictionaries. -/
  | congInst {instName τs pre d₁ d₂ post} :
      HrsDictStep P d₁ d₂ →
      HrsDictStep P (.dInst instName τs (pre ++ d₁ :: post))
        (.dInst instName τs (pre ++ d₂ :: post))

/-- Non-deterministic one-step Higher-Order Rewrite System (HRS) reduction on Thingol terms
(`§2, main.tex:167-170`). Redexes may fire in arbitrary evaluation order (including call-by-name
outermost redexes whose arguments diverge under call-by-value). -/
inductive HrsStep (P : ThingolProg) : ThingolTerm → ThingolTerm → Prop where
  /-- β-reduction `(λ x. body) arg → body[x := arg]`. -/
  | beta {x τ γ body arg} :
      HrsStep P (.app (.lam x τ γ body) arg) (body.subst [(x, arg)] [])
  /-- Top-level function equation rewrite (supports call-by-name on arbitrary argument terms). -/
  | funRule {f τs ds args fd σ rhs} :
      P.lookupFun f = some fd →
      args.length = fd.paramTys.length →
      ds.length = fd.dictParams.length →
      findMatchingClauseTerm (fd.tyParams.zip τs) fd.clauses args = some (σ, rhs) →
      HrsStep P (ThingolTerm.mkApps (.const f τs ds) args)
        (rhs.subst σ ((fd.dictParams.map Prod.fst).zip ds))
  /-- Case expression reduction when a branch pattern matches the scrutinee. -/
  | caseRule {scrut τ γ branches σ body} :
      findMatchingBranchTerm branches scrut = some (σ, body) →
      HrsStep P (.case_ scrut τ γ branches) (body.subst σ [])
  /-- Type-class method dispatch on an instance dictionary. -/
  | classOpRule {cls m instName τs subDicts args ms inst mi} :
      P.lookupMethodSig cls m = some ms →
      P.lookupInstance instName = some inst →
      inst.clsName = cls →
      subDicts.length = inst.dictParams.length →
      inst.methods.find? (fun x ↦ x.name == m) = some mi →
      args.length = ms.arity →
      mi.params.length = ms.arity →
      HrsStep P (ThingolTerm.mkApps (.classOp cls m (.dInst instName τs subDicts)) args)
        ((mi.body.substTy (inst.tyParams.zip τs)).subst
          ((mi.params.map Prod.fst).zip args)
          ((inst.dictParams.map Prod.fst).zip subDicts))
  /-- η-expansion of an unsaturated top-level function, constructor, or class-method
  application using fresh variable names avoiding `t.freeVars`. -/
  | etaUnsat {t base remTys retTy} :
      (∀ y ∈ freshVars base 0 remTys.length, y ∉ t.freeVars) →
      (match t.splitApp with
       | (.const f τs _, args) =>
           ∃ fd, P.lookupFun f = some fd ∧ args.length < fd.paramTys.length ∧
             remTys =
               (ThingolTy.subst.substList (fd.tyParams.zip τs) fd.paramTys).drop args.length ∧
             retTy = fd.retTy.subst (fd.tyParams.zip τs)
       | (.con c τs, args) =>
           ∃ dt cd, P.lookupCtor c = some (dt, cd) ∧ args.length < cd.argTys.length ∧
             remTys =
               (ThingolTy.subst.substList (dt.tyParams.zip τs) cd.argTys).drop args.length ∧
             retTy = .tcon dt.name τs
       | (.classOp cls m _, args) =>
           ∃ ms, P.lookupMethodSig cls m = some ms ∧ args.length < ms.arity ∧
             remTys = (ms.ty.splitArrows.1.take ms.arity).drop args.length ∧
             retTy = ThingolTy.mkArrows (ms.ty.splitArrows.1.drop ms.arity) ms.ty.splitArrows.2
       | _ => False) →
      HrsStep P t (etaWrap base t.splitApp.1 t.splitApp.2 remTys retTy)
  /-- Congruence on dictionary arguments of a top-level constant/function. -/
  | congConstDict {f τs pre d₁ d₂ post} :
      HrsDictStep P d₁ d₂ →
      HrsStep P (.const f τs (pre ++ d₁ :: post)) (.const f τs (pre ++ d₂ :: post))
  /-- Congruence on the dictionary argument of a class operation. -/
  | congClassOpDict {cls m d₁ d₂} :
      HrsDictStep P d₁ d₂ →
      HrsStep P (.classOp cls m d₁) (.classOp cls m d₂)
  /-- Congruence inside a constructor's argument list. -/
  | conArg {c τs pre a₁ a₂ post} :
      HrsStep P a₁ a₂ →
      HrsStep P (ThingolTerm.mkApps (.con c τs) (pre ++ a₁ :: post))
        (ThingolTerm.mkApps (.con c τs) (pre ++ a₂ :: post))
  /-- Left application congruence (excluding constructor heads, whose arguments reduce via
  `conArg`). -/
  | appL {f₁ f₂ a} :
      (∀ c τs args, f₁.splitApp ≠ (.con c τs, args)) →
      HrsStep P f₁ f₂ →
      HrsStep P (.app f₁ a) (.app f₂ a)
  /-- Right application congruence. -/
  | appR {f a₁ a₂} : HrsStep P a₁ a₂ → HrsStep P (.app f a₁) (.app f a₂)
  /-- Case scrutinee congruence. -/
  | caseScrut {s₁ s₂ τ γ brs} :
      HrsStep P s₁ s₂ → HrsStep P (.case_ s₁ τ γ brs) (.case_ s₂ τ γ brs)

/-- Packages Thingol's Higher-Order Rewrite System as a `Cslib.LTS ThingolTerm Unit`. -/
@[expose]
def hrsLTS (P : ThingolProg) : Cslib.LTS ThingolTerm Unit where
  Tr t₁ _ t₂ := HrsStep P t₁ t₂

/-- Multi-step Thingol HRS reduction `t₁ →*_HRS t₂`, defined via `Cslib.LTS.CanReach`. -/
def HrsMulti (P : ThingolProg) (t₁ t₂ : ThingolTerm) : Prop :=
  (hrsLTS P).CanReach t₁ t₂

/-- Characterization of `HrsMulti` as the reflexive-transitive closure of `HrsStep` via
`Cslib.LTS.reflTransGen_unlabelledTr_iff`. -/
theorem hrsMulti_iff_reflTransGen (P : ThingolProg) (t₁ t₂ : ThingolTerm) :
    HrsMulti P t₁ t₂ ↔ Relation.ReflTransGen (HrsStep P) t₁ t₂ := by
  have hunl : (hrsLTS P).UnlabelledTr = HrsStep P := by
    funext a b
    exact propext ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩
  rw [HrsMulti, ← Cslib.LTS.reflTransGen_unlabelledTr_iff, hunl]

/-- Reflexivity of `HrsMulti`. -/
theorem hrsMulti_refl (P : ThingolProg) (t : ThingolTerm) : HrsMulti P t t :=
  (hrsMulti_iff_reflTransGen P t t).mpr .refl

/-- Single step into `HrsMulti`. -/
theorem hrsMulti_single {P : ThingolProg} {t₁ t₂ : ThingolTerm} (h : HrsStep P t₁ t₂) :
    HrsMulti P t₁ t₂ :=
  (hrsMulti_iff_reflTransGen P t₁ t₂).mpr (.single h)

/-- Transitivity of `HrsMulti`. -/
theorem hrsMulti_trans {P : ThingolProg} {t₁ t₂ t₃ : ThingolTerm}
    (h₁ : HrsMulti P t₁ t₂) (h₂ : HrsMulti P t₂ t₃) : HrsMulti P t₁ t₃ :=
  (hrsMulti_iff_reflTransGen P t₁ t₃).mpr
    (Relation.ReflTransGen.trans ((hrsMulti_iff_reflTransGen P t₁ t₂).mp h₁)
      ((hrsMulti_iff_reflTransGen P t₂ t₃).mp h₂))

/-- Multi-step right application congruence in `HrsMulti`. -/
theorem hrsMulti_appR {P : ThingolProg} {f a₁ a₂ : ThingolTerm} (h : HrsMulti P a₁ a₂) :
    HrsMulti P (.app f a₁) (.app f a₂) := by
  rw [hrsMulti_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.appR hstep)

/-- Multi-step case scrutinee congruence in `HrsMulti`. -/
theorem hrsMulti_caseScrut {P : ThingolProg} {s₁ s₂ : ThingolTerm} {τ γ : ThingolTy}
    {brs : List (ThingolPat × ThingolTerm)} (h : HrsMulti P s₁ s₂) :
    HrsMulti P (.case_ s₁ τ γ brs) (.case_ s₂ τ γ brs) := by
  rw [hrsMulti_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.caseScrut hstep)

/-- `splitApp` on `mkApps (.con c τs) args` yields `(.con c τs, args)`. -/
theorem splitApp_mkApps_con (c : String) (τs : List ThingolTy) (args : List ThingolTerm) :
    (ThingolTerm.mkApps (.con c τs) args).splitApp = (.con c τs, args) := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
      rw [ThingolTerm.mkApps_append]
      change (ThingolTerm.app (ThingolTerm.mkApps (.con c τs) xs) x).splitApp = _
      simp only [ThingolTerm.splitApp_app, ih]

/-- `splitApp` on `mkApps (.const f τs ds) args` yields `(.const f τs ds, args)`. -/
theorem splitApp_mkApps_const (f : String) (τs : List ThingolTy) (ds : List DictExpr)
    (args : List ThingolTerm) :
    (ThingolTerm.mkApps (.const f τs ds) args).splitApp = (.const f τs ds, args) := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
      rw [ThingolTerm.mkApps_append]
      change (ThingolTerm.app (ThingolTerm.mkApps (.const f τs ds) xs) x).splitApp = _
      simp only [ThingolTerm.splitApp_app, ih]

/-- `splitApp` on `mkApps (.classOp cls m d) args` yields `(.classOp cls m d, args)`. -/
theorem splitApp_mkApps_classOp (cls m : String) (d : DictExpr) (args : List ThingolTerm) :
    (ThingolTerm.mkApps (.classOp cls m d) args).splitApp = (.classOp cls m d, args) := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
      rw [ThingolTerm.mkApps_append]
      change (ThingolTerm.app (ThingolTerm.mkApps (.classOp cls m d) xs) x).splitApp = _
      simp only [ThingolTerm.splitApp_app, ih]

/-- Multi-step argument congruence for constructor applications in `HrsMulti`. -/
theorem hrsMulti_mkApps_con {P : ThingolProg} {c : String} {τs : List ThingolTy}
    {xs ys : List ThingolTerm} (hargs : List.Forall₂ (HrsMulti P) xs ys) :
    HrsMulti P (ThingolTerm.mkApps (.con c τs) xs) (ThingolTerm.mkApps (.con c τs) ys) := by
  have aux : ∀ (pre : List ThingolTerm) {xs ys : List ThingolTerm},
      List.Forall₂ (HrsMulti P) xs ys →
      HrsMulti P (ThingolTerm.mkApps (.con c τs) (pre ++ xs))
        (ThingolTerm.mkApps (.con c τs) (pre ++ ys)) := by
    intro pre xs ys h
    induction h generalizing pre with
    | nil => exact hrsMulti_refl P _
    | cons hx hrest ih =>
        rename_i x y xs' ys'
        have h1 : HrsMulti P (ThingolTerm.mkApps (.con c τs) (pre ++ x :: xs'))
            (ThingolTerm.mkApps (.con c τs) (pre ++ y :: xs')) := by
          rw [hrsMulti_iff_reflTransGen] at hx ⊢
          induction hx with
          | refl => exact .refl
          | tail _ hstep ihs => exact .tail ihs (.conArg hstep)
        have h2 : HrsMulti P (ThingolTerm.mkApps (.con c τs) ((pre ++ [y]) ++ xs'))
            (ThingolTerm.mkApps (.con c τs) ((pre ++ [y]) ++ ys')) := ih (pre ++ [y])
        simp only [List.append_assoc, List.singleton_append] at h2
        exact hrsMulti_trans h1 h2
  simpa using aux [] hargs

/-- A well-saturated constructor data value (where every constructor application has exact
declared arity). -/
inductive WellArityDataVal (P : ThingolProg) : ThingolVal → Prop where
  /-- A saturated constructor applied to well-arity data values. -/
  | conVal {c τs vs dt cd} :
      P.lookupCtor c = some (dt, cd) →
      vs.length = cd.argTys.length →
      (∀ v ∈ vs, WellArityDataVal P v) →
      WellArityDataVal P (.conVal c τs vs)

/-- `ThingolVal.toTermList` has the same length as its input list. -/
@[simp]
theorem length_toTermList (vs : List ThingolVal) :
    (ThingolVal.toTermList vs).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => simp [ThingolVal.toTermList, ih]

/-- Membership in `ThingolVal.toTermList` corresponds to membership in the value list. -/
theorem mem_toTermList {t : ThingolTerm} {vs : List ThingolVal} :
    t ∈ ThingolVal.toTermList vs ↔ ∃ v ∈ vs, v.toTerm = t := by
  induction vs with
  | nil => simp [ThingolVal.toTermList]
  | cons v vs ih =>
      simp only [ThingolVal.toTermList, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨v, Or.inl rfl, rfl⟩
        · exact ⟨w, Or.inr hw, rfl⟩
      · rintro ⟨w, (rfl | hw), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨w, hw, rfl⟩

/-- Every well-saturated constructor data value is a strict normal form under `HrsStep`. -/
theorem wellArityDataVal_hrs_normal {P : ThingolProg} {v : ThingolVal}
    (hv : WellArityDataVal P v) : ∀ t', ¬ HrsStep P v.toTerm t' := by
  induction hv with
  | @conVal c τs vs dt cd hct hlen _ ih =>
      intro t' hstep
      have harg_nf : ∀ t ∈ ThingolVal.toTermList vs, ∀ u, ¬ HrsStep P t u := by
        intro t ht u hu
        rcases mem_toTermList.mp ht with ⟨w, hw, rfl⟩
        exact ih w hw u hu
      have hts_len : (ThingolVal.toTermList vs).length = cd.argTys.length := by
        rw [length_toTermList, hlen]
      change HrsStep P (ThingolTerm.mkApps (.con c τs) (ThingolVal.toTermList vs)) t' at hstep
      generalize hEq0 : ThingolTerm.mkApps (.con c τs) (ThingolVal.toTermList vs) = t0 at hstep
      cases hstep with
      | beta =>
          have h1 := congrArg ThingolTerm.splitApp hEq0
          rw [splitApp_mkApps_con] at h1
          simp only [ThingolTerm.splitApp_app, ThingolTerm.splitApp_lam] at h1
          cases h1
      | funRule =>
          have h1 := congrArg ThingolTerm.splitApp hEq0
          rw [splitApp_mkApps_con, splitApp_mkApps_const] at h1
          cases h1
      | classOpRule =>
          have h1 := congrArg ThingolTerm.splitApp hEq0
          rw [splitApp_mkApps_con, splitApp_mkApps_classOp] at h1
          cases h1
      | etaUnsat _ hcond =>
          rw [← hEq0, splitApp_mkApps_con] at hcond
          rcases hcond with ⟨dt', cd', hct', hlt, _, _⟩
          rw [hct] at hct'
          cases hct'
          omega
      | conArg hstepA =>
          rename_i c' τs' pre a₁ a₂ post
          have h1 := congrArg ThingolTerm.splitApp hEq0
          rw [splitApp_mkApps_con, splitApp_mkApps_con] at h1
          simp only [Prod.mk.injEq] at h1
          exact harg_nf a₁ (by rw [h1.2]; simp) a₂ hstepA
      | @appL f₁ f₂ a hnot _ =>
          have h1 := congrArg ThingolTerm.splitApp hEq0
          rw [splitApp_mkApps_con] at h1
          simp only [ThingolTerm.splitApp_app] at h1
          cases hsp : f₁.splitApp with
          | mk hd args =>
              rw [hsp] at h1
              simp only [Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, _⟩
              exact hnot _ _ args hsp
      | @appR f a₁ a₂ hstepR =>
          have h1 := congrArg ThingolTerm.splitApp hEq0
          rw [splitApp_mkApps_con] at h1
          simp only [ThingolTerm.splitApp_app] at h1
          cases hsp : f.splitApp with
          | mk hd args =>
              rw [hsp] at h1
              simp only [Prod.mk.injEq] at h1
              rcases h1 with ⟨_, hargs⟩
              exact harg_nf a₁ (by rw [hargs]; simp) a₂ hstepR
      | caseRule | congConstDict | congClassOpDict | caseScrut =>
          have h1 := congrArg ThingolTerm.splitApp hEq0
          rw [splitApp_mkApps_con] at h1
          simp only [ThingolTerm.splitApp_case_, ThingolTerm.splitApp_const,
            ThingolTerm.splitApp_classOp] at h1
          cases h1

/-- Consistency of Thingol's HRS on data values: a well-saturated data value can only reach
itself under `HrsMulti`. -/
theorem wellArityDataVal_hrsMulti_eq {P : ThingolProg} {v : ThingolVal}
    (hv : WellArityDataVal P v) {t : ThingolTerm} (h : HrsMulti P v.toTerm t) :
    t = v.toTerm := by
  rw [hrsMulti_iff_reflTransGen] at h
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ => exact False.elim (wellArityDataVal_hrs_normal hv _ hstep)

end

end Papers.arxiv_2310_02704
