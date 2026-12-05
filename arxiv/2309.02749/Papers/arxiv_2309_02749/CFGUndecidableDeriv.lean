module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.CFGUndecidableSim

/-!
# Section 3 (Part 6b): Forward Derivations of `tm0SemCFG`

Forward derivation builders and structural helpers for the semantic linear context-free grammar
`tm0SemCFG` from `CFGUndecidableSim`, supporting the soundness and undecidability modules
`CFGUndecidableSound` and `CFGUndecidable` (`arXiv:2309.02749`, `main.tex:235-238`).

## Main results

* `tmCfgDeriv_univ`, `tmCfgDeriv_fmt_of_ne`, `tmCfgDeriv_initPref_of_not_prefix`,
  `tmCfgDeriv_skipL`, `tmCfgDeriv_skipBlocks`, `tmCfgDeriv_cmpStart_of_ne`,
  `tmCfgDeriv_eqCmp_of_ne`: explicit low-`dnreg` derivations for each complementation branch.
-/

public section

namespace Papers.arxiv_2309_02749

open Turing

/-! ### Semantic linear CFG rule definitions and linearity -/

/-- Nonterminals of the semantic linear CFG for a `TM0` input prefix of length `m`. -/
abbrev TMSemNT (Γ Λ : Type*) (m : ℕ) := TMConstNT Γ Λ ⊕ Fin m

/-- Base, universal-sink, and format-complement rules (Branch 0a). -/
@[expose] noncomputable def tmConstRulesBase {Γ Λ : Type} [Inhabited Λ] [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (m : ℕ) :
    List (ContextFreeRule (TMSym Γ Λ) (TMSemNT Γ Λ m)) :=
  let allSyms : List (TMSym Γ Λ) := (Finset.univ : Finset (TMSym Γ Λ)).toList
  let allFmt : List TMFmtState := (Finset.univ : Finset TMFmtState).toList
  [ ⟨.inl .start, [.nonterminal (.inl (.fmt .start))]⟩,
    ⟨.inl .start, [.nonterminal (.inl .skipStep)]⟩,
    ⟨.inl .start, [.nonterminal (.inl .skipCopy0)]⟩,
    ⟨.inl .start, [.nonterminal (.inl .skipCount)]⟩,
    ⟨.inl .univ, []⟩ ] ++
  (allSyms.map fun z ↦ ⟨.inl .univ, [.terminal z, .nonterminal (.inl .univ)]⟩) ++
  (allFmt.flatMap fun s ↦
    (allSyms.map fun x ↦
      ⟨.inl (.fmt s), [.terminal x, .nonterminal (.inl (.fmt (tmFmtStep M s x)))]⟩) ++
    (if s ≠ .afterBlockV then [⟨.inl (.fmt s), []⟩] else []))

/-- Expansion formula for `tmConstRulesBase`. -/
theorem tmConstRulesBase_eq {Γ Λ : Type} [Inhabited Λ] [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (m : ℕ) :
    tmConstRulesBase M m =
      let allSyms : List (TMSym Γ Λ) := (Finset.univ : Finset (TMSym Γ Λ)).toList
      let allFmt : List TMFmtState := (Finset.univ : Finset TMFmtState).toList
      [ ⟨.inl .start, [.nonterminal (.inl (.fmt .start))]⟩,
        ⟨.inl .start, [.nonterminal (.inl .skipStep)]⟩,
        ⟨.inl .start, [.nonterminal (.inl .skipCopy0)]⟩,
        ⟨.inl .start, [.nonterminal (.inl .skipCount)]⟩,
        ⟨.inl .univ, []⟩ ] ++
      (allSyms.map fun z ↦ ⟨.inl .univ, [.terminal z, .nonterminal (.inl .univ)]⟩) ++
      (allFmt.flatMap fun s ↦
        (allSyms.map fun x ↦
          ⟨.inl (.fmt s), [.terminal x, .nonterminal (.inl (.fmt (tmFmtStep M s x)))]⟩) ++
        (if s ≠ .afterBlockV then [⟨.inl (.fmt s), []⟩] else [])) := rfl

/-- Transition-mismatch rules (Branch 1). -/
@[expose] noncomputable def tmConstRulesStep {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
    (M : TM0.Machine Γ Λ) (m : ℕ) :
    List (ContextFreeRule (TMSym Γ Λ) (TMSemNT Γ Λ m)) :=
  let bodySyms : List (TMSym Γ Λ) :=
    (Finset.univ : Finset (TMSym Γ Λ)).toList.filter (tmIsBodySym ·)
  [ ⟨.inl .skipStep, [.terminal .sep, .nonterminal (.inl .skipStepL), .terminal .sep]⟩,
    ⟨.inl .skipStep, [.terminal .sep, .nonterminal (.inl .cmpStart), .terminal .sep]⟩,
    ⟨.inl .skipStepL, [.nonterminal (.inl .skipStepR)]⟩,
    ⟨.inl .skipStepR, [.nonterminal (.inl .skipStep)]⟩ ] ++
  (bodySyms.map fun x ↦ ⟨.inl .skipStepL, [.terminal x, .nonterminal (.inl .skipStepL)]⟩) ++
  (bodySyms.map fun y ↦ ⟨.inl .skipStepR, [.nonterminal (.inl .skipStepR), .terminal y]⟩) ++
  (bodySyms.flatMap fun x ↦ bodySyms.map fun y ↦
    if y = tmStepSym M none (.tape default) (some x) then
      ⟨.inl .cmpStart, [.terminal x, .nonterminal (.inl (.cmpScan (.tape default) x)), .terminal y]⟩
    else ⟨.inl .cmpStart, [.terminal x, .nonterminal (.inl .univ), .terminal y]⟩) ++
  (bodySyms.flatMap fun p ↦ bodySyms.flatMap fun q ↦
    (bodySyms.flatMap fun x ↦ bodySyms.map fun y ↦
      if y = tmStepSym M (some p) q (some x) then
        ⟨.inl (.cmpScan p q), [.terminal x, .nonterminal (.inl (.cmpScan q x)), .terminal y]⟩
      else ⟨.inl (.cmpScan p q), [.terminal x, .nonterminal (.inl .univ), .terminal y]⟩) ++
    (bodySyms.map fun x ↦
      ⟨.inl (.cmpScan p q), [.terminal x, .nonterminal (.inl .univ), .terminal .sep]⟩) ++
    [ ⟨.inl (.cmpScan p q), [.terminal .sep, .nonterminal (.inl .univ), .terminal .sep]⟩ ] ++
    (bodySyms.map fun y ↦
      if y = tmStepSym M (some p) q (some (.tape default)) then
        ⟨.inl (.cmpScan p q), [.terminal .sep, .nonterminal (.inl (.cmpEnd q)), .terminal y]⟩
      else ⟨.inl (.cmpScan p q), [.terminal .sep, .nonterminal (.inl .univ), .terminal y]⟩)) ++
  (bodySyms.flatMap fun q ↦
    [ ⟨.inl (.cmpEnd q), [.nonterminal (.inl .univ), .terminal .sep]⟩ ] ++
    (bodySyms.map fun y ↦
      if y = tmStepSym M (some q) (.tape default) none then
        ⟨.inl (.cmpEnd q), [.nonterminal (.inl .cmpFinal), .terminal y]⟩
      else ⟨.inl (.cmpEnd q), [.nonterminal (.inl .univ), .terminal y]⟩)) ++
  (bodySyms.map fun y ↦ ⟨.inl .cmpFinal, [.nonterminal (.inl .univ), .terminal y]⟩)

/-- Expansion formula for `tmConstRulesStep`. -/
theorem tmConstRulesStep_eq {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
    (M : TM0.Machine Γ Λ) (m : ℕ) :
    tmConstRulesStep M m =
      let bodySyms : List (TMSym Γ Λ) :=
        (Finset.univ : Finset (TMSym Γ Λ)).toList.filter (tmIsBodySym ·)
      [ ⟨.inl .skipStep, [.terminal .sep, .nonterminal (.inl .skipStepL), .terminal .sep]⟩,
        ⟨.inl .skipStep, [.terminal .sep, .nonterminal (.inl .cmpStart), .terminal .sep]⟩,
        ⟨.inl .skipStepL, [.nonterminal (.inl .skipStepR)]⟩,
        ⟨.inl .skipStepR, [.nonterminal (.inl .skipStep)]⟩ ] ++
      (bodySyms.map fun x ↦ ⟨.inl .skipStepL, [.terminal x, .nonterminal (.inl .skipStepL)]⟩) ++
      (bodySyms.map fun y ↦ ⟨.inl .skipStepR, [.nonterminal (.inl .skipStepR), .terminal y]⟩) ++
      (bodySyms.flatMap fun x ↦ bodySyms.map fun y ↦
        if y = tmStepSym M none (.tape default) (some x) then
          ⟨.inl .cmpStart,
            [.terminal x, .nonterminal (.inl (.cmpScan (.tape default) x)), .terminal y]⟩
        else ⟨.inl .cmpStart, [.terminal x, .nonterminal (.inl .univ), .terminal y]⟩) ++
      (bodySyms.flatMap fun p ↦ bodySyms.flatMap fun q ↦
        (bodySyms.flatMap fun x ↦ bodySyms.map fun y ↦
          if y = tmStepSym M (some p) q (some x) then
            ⟨.inl (.cmpScan p q),
              [.terminal x, .nonterminal (.inl (.cmpScan q x)), .terminal y]⟩
          else ⟨.inl (.cmpScan p q), [.terminal x, .nonterminal (.inl .univ), .terminal y]⟩) ++
        (bodySyms.map fun x ↦
          ⟨.inl (.cmpScan p q), [.terminal x, .nonterminal (.inl .univ), .terminal .sep]⟩) ++
        [ ⟨.inl (.cmpScan p q), [.terminal .sep, .nonterminal (.inl .univ), .terminal .sep]⟩ ] ++
        (bodySyms.map fun y ↦
          if y = tmStepSym M (some p) q (some (.tape default)) then
            ⟨.inl (.cmpScan p q), [.terminal .sep, .nonterminal (.inl (.cmpEnd q)), .terminal y]⟩
          else ⟨.inl (.cmpScan p q), [.terminal .sep, .nonterminal (.inl .univ), .terminal y]⟩)) ++
      (bodySyms.flatMap fun q ↦
        [ ⟨.inl (.cmpEnd q), [.nonterminal (.inl .univ), .terminal .sep]⟩ ] ++
        (bodySyms.map fun y ↦
          if y = tmStepSym M (some q) (.tape default) none then
            ⟨.inl (.cmpEnd q), [.nonterminal (.inl .cmpFinal), .terminal y]⟩
          else ⟨.inl (.cmpEnd q), [.nonterminal (.inl .univ), .terminal y]⟩)) ++
      (bodySyms.map fun y ↦ ⟨.inl .cmpFinal, [.nonterminal (.inl .univ), .terminal y]⟩) := rfl

/-- Copy-mismatch rules (Branch 2). -/
@[expose] noncomputable def tmConstRulesCopy {Γ Λ : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] (m : ℕ) :
    List (ContextFreeRule (TMSym Γ Λ) (TMSemNT Γ Λ m)) :=
  let bodySyms : List (TMSym Γ Λ) :=
    (Finset.univ : Finset (TMSym Γ Λ)).toList.filter (tmIsBodySym ·)
  [ ⟨.inl .skipCopy0, [.terminal .sep, .nonterminal (.inl .skipCopy0L)]⟩,
    ⟨.inl .skipCopy0L, [.nonterminal (.inl .skipCopy)]⟩,
    ⟨.inl .skipCopy, [.terminal .sep, .nonterminal (.inl .skipCopyL), .terminal .sep]⟩,
    ⟨.inl .skipCopy, [.terminal .sep, .nonterminal (.inl .eqCmp), .terminal .sep]⟩,
    ⟨.inl .skipCopyL, [.nonterminal (.inl .skipCopyR)]⟩,
    ⟨.inl .skipCopyR, [.nonterminal (.inl .skipCopy)]⟩ ] ++
  (bodySyms.map fun x ↦ ⟨.inl .skipCopy0L, [.terminal x, .nonterminal (.inl .skipCopy0L)]⟩) ++
  (bodySyms.map fun x ↦ ⟨.inl .skipCopyL, [.terminal x, .nonterminal (.inl .skipCopyL)]⟩) ++
  (bodySyms.map fun y ↦ ⟨.inl .skipCopyR, [.nonterminal (.inl .skipCopyR), .terminal y]⟩) ++
  (bodySyms.flatMap fun x ↦ bodySyms.map fun y ↦
    if x = y then ⟨.inl .eqCmp, [.terminal x, .nonterminal (.inl .eqCmp), .terminal y]⟩
    else ⟨.inl .eqCmp, [.terminal x, .nonterminal (.inl .univ), .terminal y]⟩) ++
  (bodySyms.map fun x ↦ ⟨.inl .eqCmp, [.terminal x, .nonterminal (.inl .univ), .terminal .sep]⟩) ++
  (bodySyms.map fun y ↦ ⟨.inl .eqCmp, [.terminal .sep, .nonterminal (.inl .univ), .terminal y]⟩)

/-- Expansion formula for `tmConstRulesCopy`. -/
theorem tmConstRulesCopy_eq {Γ Λ : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] (m : ℕ) :
    tmConstRulesCopy (Γ := Γ) (Λ := Λ) m =
      let bodySyms : List (TMSym Γ Λ) :=
        (Finset.univ : Finset (TMSym Γ Λ)).toList.filter (tmIsBodySym ·)
      [ ⟨.inl .skipCopy0, [.terminal .sep, .nonterminal (.inl .skipCopy0L)]⟩,
        ⟨.inl .skipCopy0L, [.nonterminal (.inl .skipCopy)]⟩,
        ⟨.inl .skipCopy, [.terminal .sep, .nonterminal (.inl .skipCopyL), .terminal .sep]⟩,
        ⟨.inl .skipCopy, [.terminal .sep, .nonterminal (.inl .eqCmp), .terminal .sep]⟩,
        ⟨.inl .skipCopyL, [.nonterminal (.inl .skipCopyR)]⟩,
        ⟨.inl .skipCopyR, [.nonterminal (.inl .skipCopy)]⟩ ] ++
      (bodySyms.map fun x ↦ ⟨.inl .skipCopy0L, [.terminal x, .nonterminal (.inl .skipCopy0L)]⟩) ++
      (bodySyms.map fun x ↦ ⟨.inl .skipCopyL, [.terminal x, .nonterminal (.inl .skipCopyL)]⟩) ++
      (bodySyms.map fun y ↦ ⟨.inl .skipCopyR, [.nonterminal (.inl .skipCopyR), .terminal y]⟩) ++
      (bodySyms.flatMap fun x ↦ bodySyms.map fun y ↦
        if x = y then ⟨.inl .eqCmp, [.terminal x, .nonterminal (.inl .eqCmp), .terminal y]⟩
        else ⟨.inl .eqCmp, [.terminal x, .nonterminal (.inl .univ), .terminal y]⟩) ++
      (bodySyms.map fun x ↦
        ⟨.inl .eqCmp, [.terminal x, .nonterminal (.inl .univ), .terminal .sep]⟩) ++
      (bodySyms.map fun y ↦
        ⟨.inl .eqCmp, [.terminal .sep, .nonterminal (.inl .univ), .terminal y]⟩) := rfl

/-- Block-count-mismatch rules (Branch 3). -/
@[expose] noncomputable def tmConstRulesCount {Γ Λ : Type} [Fintype Γ] [Fintype Λ] (m : ℕ) :
    List (ContextFreeRule (TMSym Γ Λ) (TMSemNT Γ Λ m)) :=
  let bodySyms : List (TMSym Γ Λ) :=
    (Finset.univ : Finset (TMSym Γ Λ)).toList.filter (tmIsBodySym ·)
  [ ⟨.inl .skipCount, [.terminal .sep, .nonterminal (.inl .skipCountL), .terminal .sep]⟩,
    ⟨.inl .skipCount, [.terminal .sep, .nonterminal (.inl .countCheck), .terminal .sep]⟩,
    ⟨.inl .skipCountL, [.nonterminal (.inl .skipCountR)]⟩,
    ⟨.inl .skipCountR, [.nonterminal (.inl .skipCount)]⟩ ] ++
  (bodySyms.map fun x ↦ ⟨.inl .skipCountL, [.terminal x, .nonterminal (.inl .skipCountL)]⟩) ++
  (bodySyms.map fun y ↦ ⟨.inl .skipCountR, [.nonterminal (.inl .skipCountR), .terminal y]⟩) ++
  (bodySyms.map fun y ↦
    ⟨.inl .countCheck, [.terminal .mid, .nonterminal (.inl .univ), .terminal y]⟩) ++
  (bodySyms.map fun x ↦
    ⟨.inl .countCheck, [.terminal x, .nonterminal (.inl .univ), .terminal .mid]⟩)

/-- Expansion formula for `tmConstRulesCount`. -/
theorem tmConstRulesCount_eq {Γ Λ : Type} [Fintype Γ] [Fintype Λ] (m : ℕ) :
    tmConstRulesCount (Γ := Γ) (Λ := Λ) m =
      let bodySyms : List (TMSym Γ Λ) :=
        (Finset.univ : Finset (TMSym Γ Λ)).toList.filter (tmIsBodySym ·)
      [ ⟨.inl .skipCount, [.terminal .sep, .nonterminal (.inl .skipCountL), .terminal .sep]⟩,
        ⟨.inl .skipCount, [.terminal .sep, .nonterminal (.inl .countCheck), .terminal .sep]⟩,
        ⟨.inl .skipCountL, [.nonterminal (.inl .skipCountR)]⟩,
        ⟨.inl .skipCountR, [.nonterminal (.inl .skipCount)]⟩ ] ++
      (bodySyms.map fun x ↦ ⟨.inl .skipCountL, [.terminal x, .nonterminal (.inl .skipCountL)]⟩) ++
      (bodySyms.map fun y ↦ ⟨.inl .skipCountR, [.nonterminal (.inl .skipCountR), .terminal y]⟩) ++
      (bodySyms.map fun y ↦
        ⟨.inl .countCheck, [.terminal .mid, .nonterminal (.inl .univ), .terminal y]⟩) ++
      (bodySyms.map fun x ↦
        ⟨.inl .countCheck, [.terminal x, .nonterminal (.inl .univ), .terminal .mid]⟩) := rfl

/-- Constant (input-independent) rules of the semantic linear CFG. -/
@[expose] noncomputable def tmConstSemRules {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
    (M : TM0.Machine Γ Λ) (m : ℕ) :
    List (ContextFreeRule (TMSym Γ Λ) (TMSemNT Γ Λ m)) :=
  tmConstRulesBase M m ++ tmConstRulesStep M m ++ tmConstRulesCopy m ++ tmConstRulesCount m

/-- Expansion formula for `tmConstSemRules`. -/
theorem tmConstSemRules_eq {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
    (M : TM0.Machine Γ Λ) (m : ℕ) :
    tmConstSemRules M m =
      tmConstRulesBase M m ++ tmConstRulesStep M m ++ tmConstRulesCopy m ++
        tmConstRulesCount m := rfl

/-- Prefix-mismatch right-linear rules for `pref = .sep :: tmInitCfgWord l ++ [.sep]`. -/
@[expose] noncomputable def tmInitPrefSemRules {Γ Λ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Λ] [DecidableEq Λ] (pref : List (TMSym Γ Λ)) (hpos : 0 < pref.length) :
    List (ContextFreeRule (TMSym Γ Λ) (TMSemNT Γ Λ pref.length)) :=
  let allSyms : List (TMSym Γ Λ) := (Finset.univ : Finset (TMSym Γ Λ)).toList
  ⟨.inl .start, [.nonterminal (.inr ⟨0, hpos⟩)]⟩ ::
  (List.finRange pref.length).flatMap fun i ↦
    ⟨.inr i, []⟩ ::
    allSyms.flatMap fun b ↦
      if b ≠ pref[i.val] then
        [⟨.inr i, [.terminal b, .nonterminal (.inl .univ)]⟩]
      else if hnext : i.val + 1 < pref.length then
        [⟨.inr i, [.terminal b, .nonterminal (.inr ⟨i.val + 1, hnext⟩)]⟩]
      else []

/-- Expansion formula for `tmInitPrefSemRules`. -/
theorem tmInitPrefSemRules_eq {Γ Λ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Λ] [DecidableEq Λ] (pref : List (TMSym Γ Λ)) (hpos : 0 < pref.length) :
    tmInitPrefSemRules pref hpos =
      let allSyms : List (TMSym Γ Λ) := (Finset.univ : Finset (TMSym Γ Λ)).toList
      ⟨.inl .start, [.nonterminal (.inr ⟨0, hpos⟩)]⟩ ::
      (List.finRange pref.length).flatMap fun i ↦
        ⟨.inr i, []⟩ ::
        allSyms.flatMap fun b ↦
          if b ≠ pref[i.val] then
            [⟨.inr i, [.terminal b, .nonterminal (.inl .univ)]⟩]
          else if hnext : i.val + 1 < pref.length then
            [⟨.inr i, [.terminal b, .nonterminal (.inr ⟨i.val + 1, hnext⟩)]⟩]
          else [] := rfl

/-- Semantic linear CFG for `TM0` machine `M` and input `l`. -/
@[expose] noncomputable def tm0SemCFG {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ) :
    ContextFreeGrammar (TMSym Γ Λ) where
  NT := TMSemNT Γ Λ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length
  initial := .inl .start
  rules := (tmConstSemRules M (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length ++
    tmInitPrefSemRules (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]) (by simp)).toFinset

/-- Rule membership characterization for `tm0SemCFG`. -/
theorem mem_tm0SemCFG_rules {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ)
    (r : ContextFreeRule (TMSym Γ Λ)
      (TMSemNT Γ Λ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length)) :
    r ∈ (tm0SemCFG M l).rules ↔
      r ∈ tmConstSemRules M (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length ∨
      r ∈ tmInitPrefSemRules (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]) (by simp) :=
  List.mem_toFinset.trans List.mem_append

/-- Every `tm0SemCFG M l` is a linear context-free grammar. -/
theorem tm0SemCFG_isLinear {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ) :
    IsLinearCFG (tm0SemCFG M l) := by
  intro (r : ContextFreeRule (TMSym Γ Λ)
      (TMSemNT Γ Λ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length)) hr
  replace hr := (mem_tm0SemCFG_rules M l r).mp hr
  rcases hr with hr | hr
  · simp only [tmConstSemRules, List.mem_append] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · simp only [tmConstRulesBase, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap] at hr
      rcases hr with ((rfl | rfl | rfl | rfl | rfl) | ⟨z, _, rfl⟩) | ⟨s, _, ⟨x, _, rfl⟩ | h⟩
      · exact Or.inr ⟨[], [], _, rfl⟩
      · exact Or.inr ⟨[], [], _, rfl⟩
      · exact Or.inr ⟨[], [], _, rfl⟩
      · exact Or.inr ⟨[], [], _, rfl⟩
      · exact Or.inl ⟨[], rfl⟩
      · exact Or.inr ⟨[z], [], _, rfl⟩
      · exact Or.inr ⟨[x], [], _, rfl⟩
      · split_ifs at h with hs
        · rcases List.mem_singleton.mp h with rfl; exact Or.inl ⟨[], rfl⟩
        · cases h
    · simp only [tmConstRulesStep, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap] at hr
      rcases hr with (((((hr | ⟨x, _, rfl⟩) | ⟨y, _, rfl⟩) | ⟨x, _, y, _, rfl⟩) |
        ⟨p, _, q, _, ((⟨x, _, y, _, rfl⟩ | ⟨x, _, rfl⟩) | rfl) | ⟨y, _, rfl⟩⟩) |
        ⟨q, _, rfl | ⟨y, _, rfl⟩⟩) | ⟨y, _, rfl⟩
      · rcases hr with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨[.sep], [.sep], _, rfl⟩
        · exact Or.inr ⟨[.sep], [.sep], _, rfl⟩
        · exact Or.inr ⟨[], [], _, rfl⟩
        · exact Or.inr ⟨[], [], _, rfl⟩
      · exact Or.inr ⟨[x], [], _, rfl⟩
      · exact Or.inr ⟨[], [y], _, rfl⟩
      · split_ifs <;> exact Or.inr ⟨[x], [y], _, rfl⟩
      · split_ifs <;> exact Or.inr ⟨[x], [y], _, rfl⟩
      · exact Or.inr ⟨[x], [.sep], _, rfl⟩
      · exact Or.inr ⟨[.sep], [.sep], _, rfl⟩
      · split_ifs <;> exact Or.inr ⟨[.sep], [y], _, rfl⟩
      · exact Or.inr ⟨[], [.sep], _, rfl⟩
      · split_ifs <;> exact Or.inr ⟨[], [y], _, rfl⟩
      · exact Or.inr ⟨[], [y], _, rfl⟩
    · simp only [tmConstRulesCopy, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap] at hr
      rcases hr with (((((hr | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨y, _, rfl⟩) |
        ⟨x, _, y, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨y, _, rfl⟩
      · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨[.sep], [], _, rfl⟩
        · exact Or.inr ⟨[], [], _, rfl⟩
        · exact Or.inr ⟨[.sep], [.sep], _, rfl⟩
        · exact Or.inr ⟨[.sep], [.sep], _, rfl⟩
        · exact Or.inr ⟨[], [], _, rfl⟩
        · exact Or.inr ⟨[], [], _, rfl⟩
      · exact Or.inr ⟨[x], [], _, rfl⟩
      · exact Or.inr ⟨[x], [], _, rfl⟩
      · exact Or.inr ⟨[], [y], _, rfl⟩
      · split_ifs <;> exact Or.inr ⟨[x], [y], _, rfl⟩
      · exact Or.inr ⟨[x], [.sep], _, rfl⟩
      · exact Or.inr ⟨[.sep], [y], _, rfl⟩
    · simp only [tmConstRulesCount, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hr
      rcases hr with (((hr | ⟨x, _, rfl⟩) | ⟨y, _, rfl⟩) | ⟨y, _, rfl⟩) | ⟨x, _, rfl⟩
      · rcases hr with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨[.sep], [.sep], _, rfl⟩
        · exact Or.inr ⟨[.sep], [.sep], _, rfl⟩
        · exact Or.inr ⟨[], [], _, rfl⟩
        · exact Or.inr ⟨[], [], _, rfl⟩
      · exact Or.inr ⟨[x], [], _, rfl⟩
      · exact Or.inr ⟨[], [y], _, rfl⟩
      · exact Or.inr ⟨[.mid], [y], _, rfl⟩
      · exact Or.inr ⟨[x], [.mid], _, rfl⟩
  · simp only [tmInitPrefSemRules, List.mem_cons, List.mem_flatMap] at hr
    rcases hr with rfl | ⟨i, _, rfl | ⟨b, _, hb⟩⟩
    · exact Or.inr ⟨[], [], _, rfl⟩
    · exact Or.inl ⟨[], rfl⟩
    · split_ifs at hb
      · rcases List.mem_singleton.mp hb with rfl; exact Or.inr ⟨[b], [], _, rfl⟩
      · rcases List.mem_singleton.mp hb with rfl; exact Or.inr ⟨[b], [], _, rfl⟩
      · cases hb

/-! ### Section-variable-free structural helpers -/

/-- Any rule of the form `A → u B y` is non-regular. -/
theorem not_isRegularRule_rightTerm {T N : Type*} (A B : N) (u : List T) (y : T) :
    ¬ IsRegularRule (⟨A, u.map .terminal ++ [.nonterminal B, .terminal y]⟩ :
      ContextFreeRule T N) := by
  rw [isRegularRule_iff]
  rintro (⟨w, hw⟩ | ⟨w, C, hw⟩)
  · have hmem : Symbol.nonterminal B ∈ w.map Symbol.terminal := by rw [← hw]; simp
    simp at hmem
  · have hlast := congrArg List.getLast? hw
    simp at hlast

/-- Apply a single regular rule `A → rhs` at the head of a derivation. -/
theorem tmRegStep {T : Type*} {G : ContextFreeGrammar T} {A : G.NT}
    {rhs out : List (Symbol T G.NT)} {k : ℕ}
    (hr : (⟨A, rhs⟩ : ContextFreeRule T G.NT) ∈ G.rules)
    (hreg : IsRegularRule (⟨A, rhs⟩ : ContextFreeRule T G.NT))
    (hrest : CFGDeriv G rhs out k) : CFGDeriv G [.nonterminal A] out k :=
  CFGDeriv.reg hr hreg
    (by simpa using ContextFreeRule.Rewrites.head (r := (⟨A, rhs⟩ : ContextFreeRule T G.NT)) [])
    hrest

/-- Apply a single non-regular rule `A → rhs` at the head of a derivation. -/
theorem tmNonregStep {T : Type*} {G : ContextFreeGrammar T} {A : G.NT}
    {rhs out : List (Symbol T G.NT)} {k : ℕ}
    (hr : (⟨A, rhs⟩ : ContextFreeRule T G.NT) ∈ G.rules)
    (hnr : ¬ IsRegularRule (⟨A, rhs⟩ : ContextFreeRule T G.NT))
    (hrest : CFGDeriv G rhs out k) : CFGDeriv G [.nonterminal A] out (k + 1) :=
  CFGDeriv.nonreg hr hnr
    (by simpa using ContextFreeRule.Rewrites.head (r := (⟨A, rhs⟩ : ContextFreeRule T G.NT)) [])
    hrest

/-- `tmJoinSep Ls` starts with `TMSym.sep` followed by `Ls.flatMap (· ++ [TMSym.sep])`. -/
theorem tmJoinSep_eq_sep_cons {Γ Λ : Type*} (Ls : List (List (TMSym Γ Λ))) :
    tmJoinSep Ls = TMSym.sep :: (Ls.flatMap fun B ↦ B ++ [TMSym.sep]) := by
  induction Ls with
  | nil => rfl
  | cons B rest ih => simp [tmJoinSep_cons, ih, List.append_assoc]

/-- `(tmJoinSep Ls).reverse` equals `(Ls.flatMap (· ++ [TMSym.sep])).reverse ++ [TMSym.sep]`. -/
theorem tmJoinSep_reverse_eq_append_sep {Γ Λ : Type*} (Ls : List (List (TMSym Γ Λ))) :
    (tmJoinSep Ls).reverse =
      (Ls.flatMap fun D ↦ D ++ [TMSym.sep]).reverse ++ [TMSym.sep] := by
  rw [tmJoinSep_eq_sep_cons, List.reverse_cons]

/-- Uniqueness of splitting a body prefix before the first `TMSym.sep`. -/
theorem tmSplit_body_sep {Γ Λ : Type*} {u B r₁ r₂ : List (TMSym Γ Λ)}
    (hu : ∀ x ∈ u, tmIsBodySym x = true) (hB : ∀ x ∈ B, tmIsBodySym x = true)
    (heq : u ++ TMSym.sep :: r₁ = B ++ TMSym.sep :: r₂) : u = B ∧ r₁ = r₂ := by
  induction u generalizing B with
  | nil =>
    cases B with
    | nil => simpa using heq
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      have hb := hB b (by simp); rw [← heq.1] at hb; simp at hb
  | cons a as ih =>
    cases B with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      have ha := hu a (by simp); rw [heq.1] at ha; simp at ha
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases ih (fun z hz ↦ hu z (by simp [hz])) (fun z hz ↦ hB z (by simp [hz])) heq.2 with
        ⟨rfl, rfl⟩
      exact ⟨congrArg (· :: _) heq.1, rfl⟩

/-- Uniqueness of splitting a reversed body suffix after the last `TMSym.sep`. -/
theorem tmSplit_body_sep_rev {Γ Λ : Type*} {v D r₁ r₂ : List (TMSym Γ Λ)}
    (hv : ∀ y ∈ v, tmIsBodySym y = true) (hD : ∀ y ∈ D, tmIsBodySym y = true)
    (heq : r₁ ++ [TMSym.sep] ++ v.reverse = r₂ ++ [TMSym.sep] ++ D.reverse) :
    v = D ∧ r₁ = r₂ := by
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons,
    List.append_assoc, List.singleton_append] at hrev
  rcases tmSplit_body_sep hv hD hrev with ⟨rfl, hr⟩
  exact ⟨rfl, List.reverse_injective hr⟩

section TM0Deriv

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
variable [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]

/-! ### Rule-membership helpers -/

/-- Definitional view of a rule of `tm0SemCFG M l` at the explicit nonterminal type `TMSemNT`. -/
abbrev tmSemRuleView (M : TM0.Machine Γ Λ) (l : List Γ)
    (r : ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) :
    ContextFreeRule (TMSym Γ Λ)
      (TMSemNT Γ Λ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length) := r

/-- Convenience membership helper for `tmConstRulesBase`. -/
theorem mem_tm0SemCFG_base (M : TM0.Machine Γ Λ) (l : List Γ)
    {A : (tm0SemCFG M l).NT} {rhs : List (Symbol (TMSym Γ Λ) (tm0SemCFG M l).NT)}
    (hr : tmSemRuleView M l ⟨A, rhs⟩ ∈
      tmConstRulesBase M (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length) :
    (⟨A, rhs⟩ : ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) ∈ (tm0SemCFG M l).rules :=
  (mem_tm0SemCFG_rules M l _).mpr (Or.inl (by
    change tmSemRuleView M l ⟨A, rhs⟩ ∈ _
    simp only [tmConstSemRules, List.mem_append]; exact Or.inl (Or.inl (Or.inl hr))))

/-- Convenience membership helper for `tmConstRulesStep`. -/
theorem mem_tm0SemCFG_step (M : TM0.Machine Γ Λ) (l : List Γ)
    {A : (tm0SemCFG M l).NT} {rhs : List (Symbol (TMSym Γ Λ) (tm0SemCFG M l).NT)}
    (hr : tmSemRuleView M l ⟨A, rhs⟩ ∈
      tmConstRulesStep M (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length) :
    (⟨A, rhs⟩ : ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) ∈ (tm0SemCFG M l).rules :=
  (mem_tm0SemCFG_rules M l _).mpr (Or.inl (by
    change tmSemRuleView M l ⟨A, rhs⟩ ∈ _
    simp only [tmConstSemRules, List.mem_append]; exact Or.inl (Or.inl (Or.inr hr))))

/-- Convenience membership helper for `tmConstRulesCopy`. -/
theorem mem_tm0SemCFG_copy (M : TM0.Machine Γ Λ) (l : List Γ)
    {A : (tm0SemCFG M l).NT} {rhs : List (Symbol (TMSym Γ Λ) (tm0SemCFG M l).NT)}
    (hr : tmSemRuleView M l ⟨A, rhs⟩ ∈
      tmConstRulesCopy (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length) :
    (⟨A, rhs⟩ : ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) ∈ (tm0SemCFG M l).rules :=
  (mem_tm0SemCFG_rules M l _).mpr (Or.inl (by
    change tmSemRuleView M l ⟨A, rhs⟩ ∈ _
    simp only [tmConstSemRules, List.mem_append]; exact Or.inl (Or.inr hr)))

/-- Convenience membership helper for `tmConstRulesCount`. -/
theorem mem_tm0SemCFG_count (M : TM0.Machine Γ Λ) (l : List Γ)
    {A : (tm0SemCFG M l).NT} {rhs : List (Symbol (TMSym Γ Λ) (tm0SemCFG M l).NT)}
    (hr : tmSemRuleView M l ⟨A, rhs⟩ ∈
      tmConstRulesCount (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length) :
    (⟨A, rhs⟩ : ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) ∈ (tm0SemCFG M l).rules :=
  (mem_tm0SemCFG_rules M l _).mpr (Or.inl (by
    change tmSemRuleView M l ⟨A, rhs⟩ ∈ _
    simp only [tmConstSemRules, List.mem_append]; exact Or.inr hr))

/-- Convenience membership helper for `tmInitPrefSemRules`. -/
theorem mem_tm0SemCFG_initPref (M : TM0.Machine Γ Λ) (l : List Γ)
    {A : (tm0SemCFG M l).NT} {rhs : List (Symbol (TMSym Γ Λ) (tm0SemCFG M l).NT)}
    (hr : tmSemRuleView M l ⟨A, rhs⟩ ∈
      tmInitPrefSemRules (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]) (by simp)) :
    (⟨A, rhs⟩ : ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) ∈ (tm0SemCFG M l).rules :=
  (mem_tm0SemCFG_rules M l _).mpr (Or.inr hr)

/-! ### Forward derivations in `tm0SemCFG` -/

/-- Right-linear universal derivation from `univ` with `0` non-regular rules. -/
theorem tmCfgDeriv_univ (M : TM0.Machine Γ Λ) (l : List Γ) (w : List (TMSym Γ Λ)) :
    CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .univ)] (w.map .terminal) 0 := by
  induction w with
  | nil =>
    have hr := mem_tm0SemCFG_base M l (A := .inl .univ) (rhs := []) (by
      simp only [tmConstRulesBase, List.mem_append, List.mem_cons]
      left; left; right; right; right; right; left; rfl)
    exact tmRegStep hr ((isRegularRule_iff _).mpr (Or.inl ⟨[], rfl⟩)) (CFGDeriv.refl _)
  | cons z zs ih =>
    have hr := mem_tm0SemCFG_base M l (A := .inl .univ)
      (rhs := [.terminal z, .nonterminal (.inl .univ)]) (by
      simp only [tmConstRulesBase, List.mem_append, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and]
      left; right; exact ⟨z, rfl⟩)
    exact tmRegStep hr ((isRegularRule_iff _).mpr (Or.inr ⟨[z], .inl .univ, rfl⟩))
      (by simpa [List.map_cons] using ih.append_left [.terminal z])

/-- Format-complement derivation from `fmt s` with `0` non-regular rules. -/
theorem tmCfgDeriv_fmt_of_ne (M : TM0.Machine Γ Λ) (l : List Γ)
    (s : TMFmtState) (w : List (TMSym Γ Λ)) (hne : tmFmtEval M s w ≠ .afterBlockV) :
    CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl (.fmt s))] (w.map .terminal) 0 := by
  induction w generalizing s with
  | nil =>
    have hr := mem_tm0SemCFG_base M l (A := .inl (.fmt s)) (rhs := []) (by
      simp only [tmConstRulesBase, List.mem_append, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, true_and]
      right; exact ⟨s, Or.inr (by
        rw [ite_eq_left (show s ≠ .afterBlockV from hne)]; exact List.mem_singleton.mpr rfl)⟩)
    exact tmRegStep hr ((isRegularRule_iff _).mpr (Or.inl ⟨[], rfl⟩)) (CFGDeriv.refl _)
  | cons x xs ih =>
    have hr := mem_tm0SemCFG_base M l (A := .inl (.fmt s))
      (rhs := [.terminal x, .nonterminal (.inl (.fmt (tmFmtStep M s x)))]) (by
      simp only [tmConstRulesBase, List.mem_append, List.mem_flatMap, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and]
      right; exact ⟨s, Or.inl ⟨x, rfl⟩⟩)
    exact tmRegStep hr
      ((isRegularRule_iff _).mpr (Or.inr ⟨[x], .inl (.fmt (tmFmtStep M s x)), rfl⟩))
      (by simpa [List.map_cons] using (ih (tmFmtStep M s x) hne).append_left [.terminal x])

/-- Initial-prefix-mismatch derivation from `start` with `0` non-regular rules. -/
theorem tmCfgDeriv_initPref_of_not_prefix (M : TM0.Machine Γ Λ) (l : List Γ)
    (w : List (TMSym Γ Λ)) (hnp : ¬ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep] <+: w)) :
    CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .start)] (w.map .terminal) 0 := by
  let pref : List (TMSym Γ Λ) := TMSym.sep :: tmInitCfgWord l ++ [TMSym.sep]
  have hpos : 0 < pref.length := by simp [pref]
  have hstart := mem_tm0SemCFG_initPref M l (A := .inl .start)
    (rhs := [.nonterminal (.inr ⟨0, hpos⟩)]) (by
      change _ ∈ tmInitPrefSemRules pref hpos
      exact List.mem_cons_self)
  refine tmRegStep hstart ((isRegularRule_iff _).mpr (Or.inr ⟨[], .inr ⟨0, hpos⟩, rfl⟩)) ?_
  have hrec : ∀ (k : ℕ) (i : Fin pref.length) (u : List (TMSym Γ Λ)),
      pref.length - i.val = k → ¬ (pref.drop i.val <+: u) →
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inr i)] (u.map .terminal) 0 := by
    intro k
    induction k with
    | zero => intro i _ hk; omega
    | succ k ihk =>
      intro i u hk hnu
      cases u with
      | nil =>
        have hr := mem_tm0SemCFG_initPref M l (A := .inr i) (rhs := []) (by
          change _ ∈ tmInitPrefSemRules pref hpos
          simp only [tmInitPrefSemRules, List.mem_cons, List.mem_flatMap]
          right; exact ⟨i, List.mem_finRange i, Or.inl rfl⟩)
        exact tmRegStep hr ((isRegularRule_iff _).mpr (Or.inl ⟨[], rfl⟩)) (CFGDeriv.refl _)
      | cons b bs =>
        by_cases hbe : b ≠ pref[i.val]
        · have hr := mem_tm0SemCFG_initPref M l (A := .inr i)
            (rhs := [.terminal b, .nonterminal (.inl .univ)]) (by
            change _ ∈ tmInitPrefSemRules pref hpos
            simp only [tmInitPrefSemRules, List.mem_cons, List.mem_flatMap]
            right
            exact ⟨i, List.mem_finRange i, Or.inr ⟨b, by simp, by
              rw [ite_eq_left hbe]; exact List.mem_singleton.mpr rfl⟩⟩)
          exact tmRegStep hr ((isRegularRule_iff _).mpr (Or.inr ⟨[b], .inl .univ, rfl⟩))
            (by simpa [List.map_cons] using (tmCfgDeriv_univ M l bs).append_left [.terminal b])
        · push Not at hbe
          by_cases hnext : i.val + 1 < pref.length
          · have hr := mem_tm0SemCFG_initPref M l (A := .inr i)
              (rhs := [.terminal b, .nonterminal (.inr ⟨i.val + 1, hnext⟩)]) (by
              change _ ∈ tmInitPrefSemRules pref hpos
              simp only [tmInitPrefSemRules, List.mem_cons, List.mem_flatMap]
              right
              exact ⟨i, List.mem_finRange i, Or.inr ⟨b, by simp, by
                rw [ite_eq_right (not_not.mpr hbe), dite_eq_left hnext]
                exact List.mem_singleton.mpr rfl⟩⟩)
            have hnu' : ¬ (pref.drop (i.val + 1) <+: bs) := by
              intro hp; apply hnu
              rw [List.drop_eq_getElem_cons i.isLt, ← hbe]
              exact List.cons_prefix_cons.mpr ⟨rfl, hp⟩
            exact tmRegStep hr
              ((isRegularRule_iff _).mpr (Or.inr ⟨[b], .inr ⟨i.val + 1, hnext⟩, rfl⟩))
              (by simpa [List.map_cons] using
                (ihk ⟨i.val + 1, hnext⟩ bs (by dsimp; omega) hnu').append_left [.terminal b])
          · exfalso; apply hnu
            rw [List.drop_eq_getElem_cons i.isLt, List.drop_eq_nil_of_le (by omega), ← hbe]
            exact ⟨bs, rfl⟩
  exact hrec pref.length ⟨0, hpos⟩ w (by simp) (by simpa [pref] using hnp)

/-- Left body-block skipper derivation with `0` non-regular rules. -/
theorem tmCfgDeriv_skipL (M : TM0.Machine Γ Λ) (l : List Γ) (A B : TMConstNT Γ Λ)
    (hstep : ∀ x, tmIsBodySym x = true →
      ⟨.inl A, [.terminal x, .nonterminal (.inl A)]⟩ ∈ (tm0SemCFG M l).rules)
    (hend : ⟨.inl A, [.nonterminal (.inl B)]⟩ ∈ (tm0SemCFG M l).rules)
    (u : List (TMSym Γ Λ)) (hu : ∀ x ∈ u, tmIsBodySym x = true) :
    CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl A)]
      (u.map .terminal ++ [.nonterminal (.inl B)]) 0 := by
  induction u with
  | nil =>
    exact tmRegStep hend ((isRegularRule_iff _).mpr (Or.inr ⟨[], .inl B, rfl⟩)) (CFGDeriv.refl _)
  | cons x xs ih =>
    exact tmRegStep (hstep x (hu x (by simp)))
      ((isRegularRule_iff _).mpr (Or.inr ⟨[x], .inl A, rfl⟩))
      (by simpa [List.map_cons, List.cons_append] using
        (ih fun z hz ↦ hu z (by simp [hz])).append_left [.terminal x])

private lemma tmCfgDeriv_skipR (M : TM0.Machine Γ Λ) (l : List Γ) (A B : TMConstNT Γ Λ)
    (hstep : ∀ y, tmIsBodySym y = true →
      ⟨.inl A, [.nonterminal (.inl A), .terminal y]⟩ ∈ (tm0SemCFG M l).rules)
    (hend : ⟨.inl A, [.nonterminal (.inl B)]⟩ ∈ (tm0SemCFG M l).rules)
    (v : List (TMSym Γ Λ)) (hv : ∀ y ∈ v, tmIsBodySym y = true) :
    CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl A)]
      ([.nonterminal (.inl B)] ++ v.reverse.map .terminal) v.length := by
  induction v with
  | nil =>
    exact tmRegStep hend ((isRegularRule_iff _).mpr (Or.inr ⟨[], .inl B, rfl⟩)) (CFGDeriv.refl _)
  | cons y ys ih =>
    have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
      (.inl A) (.inl A) [] y
    refine tmNonregStep (hstep y (hv y (by simp))) hnr ?_
    have hrest := (ih fun z hz ↦ hv z (by simp [hz])).append_right [.terminal y]
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hrest

/-- Generic block-pair skipper derivation paying exactly
`(Ds.flatMap (fun D ↦ TMSym.sep :: D)).length` non-regular rules. -/
theorem tmCfgDeriv_skipBlocks (M : TM0.Machine Γ Λ) (l : List Γ)
    (A AL AR : TMConstNT Γ Λ)
    (hsep : ⟨.inl A, [.terminal .sep, .nonterminal (.inl AL), .terminal .sep]⟩ ∈
      (tm0SemCFG M l).rules)
    (hL : ∀ x, tmIsBodySym x = true →
      ⟨.inl AL, [.terminal x, .nonterminal (.inl AL)]⟩ ∈ (tm0SemCFG M l).rules)
    (hLR : ⟨.inl AL, [.nonterminal (.inl AR)]⟩ ∈ (tm0SemCFG M l).rules)
    (hR : ∀ y, tmIsBodySym y = true →
      ⟨.inl AR, [.nonterminal (.inl AR), .terminal y]⟩ ∈ (tm0SemCFG M l).rules)
    (hRA : ⟨.inl AR, [.nonterminal (.inl A)]⟩ ∈ (tm0SemCFG M l).rules)
    (Bs Ds : List (List (TMSym Γ Λ))) (hlen : Bs.length = Ds.length)
    (hB : ∀ B ∈ Bs, ∀ x ∈ B, tmIsBodySym x = true)
    (hD : ∀ D ∈ Ds, ∀ y ∈ D, tmIsBodySym y = true) :
    CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl A)]
      ((Bs.flatMap fun B ↦ TMSym.sep :: B).map .terminal ++ [.nonterminal (.inl A)] ++
       (Ds.flatMap fun D ↦ TMSym.sep :: D).reverse.map .terminal)
      (Ds.flatMap fun D ↦ TMSym.sep :: D).length := by
  induction Bs generalizing Ds with
  | nil =>
    cases Ds with
    | nil => exact CFGDeriv.refl _
    | cons _ _ => simp at hlen
  | cons B Bs' ih =>
    cases Ds with
    | nil => simp at hlen
    | cons D Ds' =>
      have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
        (.inl A) (.inl AL) [TMSym.sep] .sep
      have h1 := tmCfgDeriv_skipL M l AL AR hL hLR B (hB B (by simp))
      have h2 := tmCfgDeriv_skipR M l AR A hR hRA D (hD D (by simp))
      have h3 := ih Ds' (by simpa using hlen) (fun x hx ↦ hB x (by simp [hx]))
        (fun y hy ↦ hD y (by simp [hy]))
      have h3' : CFGDeriv (tm0SemCFG M l)
          (B.map .terminal ++ ([.nonterminal (.inl A)] ++ D.reverse.map .terminal))
          ((B.map .terminal ++
            ((Bs'.flatMap fun B ↦ TMSym.sep :: B).map .terminal ++ [.nonterminal (.inl A)] ++
             (Ds'.flatMap fun D ↦ TMSym.sep :: D).reverse.map .terminal)) ++
           D.reverse.map .terminal)
          (Ds'.flatMap fun D ↦ TMSym.sep :: D).length := by
        rw [← List.append_assoc]
        exact (h3.append_left (B.map .terminal)).append_right (D.reverse.map .terminal)
      have hcomb := (((h1.trans (h2.append_left _)).trans h3').append_left
        [.terminal .sep]).append_right [.terminal .sep]
      have hstep := tmNonregStep hsep hnr hcomb
      have hcnt : 0 + D.length + (Ds'.flatMap fun D ↦ TMSym.sep :: D).length + 1 =
          ((D :: Ds').flatMap fun D ↦ TMSym.sep :: D).length := by
        simp [List.flatMap_cons]
      rw [hcnt] at hstep
      simpa [List.flatMap_cons, List.reverse_append, List.map_append, List.append_assoc] using hstep

/-- Exact transition-mismatch derivation from `cmpStart` when `D ≠ tmStepWord M B`, paying at most
`(tmStepWord M B).length + 1` non-regular rules. -/
theorem tmCfgDeriv_cmpStart_of_ne (M : TM0.Machine Γ Λ) (l : List Γ)
    {B D : List (TMSym Γ Λ)} (hBne : B ≠ []) (hDne : D ≠ [])
    (hB : ∀ x ∈ B, tmIsBodySym x = true) (hD : ∀ y ∈ D, tmIsBodySym y = true)
    (hne : D ≠ tmStepWord M B) (midW : List (TMSym Γ Λ)) :
    ∃ k ≤ (tmStepWord M B).length + 1,
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .cmpStart)]
        ((B ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ D.reverse).map .terminal) k := by
  have hmem_body : ∀ x, tmIsBodySym x = true →
      x ∈ (Finset.univ : Finset (TMSym Γ Λ)).toList.filter (tmIsBodySym ·) := fun x hx ↦ by
    simp [hx]
  have hFinal : ∀ (dRest : List (TMSym Γ Λ)), dRest ≠ [] →
      (∀ y ∈ dRest, tmIsBodySym y = true) → ∀ (mW : List (TMSym Γ Λ)),
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .cmpFinal)]
        ((mW ++ [TMSym.sep] ++ dRest.reverse).map .terminal) 1 := by
    intro dRest dRestNe hdRest mW
    cases dRest with
    | nil => exact absurd rfl dRestNe
    | cons y ys =>
      have hy : tmIsBodySym y = true := hdRest y (by simp)
      have hr := mem_tm0SemCFG_step M l (A := .inl .cmpFinal)
        (rhs := [.nonterminal (.inl .univ), .terminal y]) (by
        simp only [tmConstRulesStep, List.mem_append, List.mem_map]
        right; exact ⟨y, hmem_body y hy, rfl⟩)
      have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
        (.inl .cmpFinal) (.inl .univ) [] y
      refine tmNonregStep hr hnr ?_
      have hu := (tmCfgDeriv_univ M l (mW ++ [TMSym.sep] ++ ys.reverse)).append_right [.terminal y]
      simpa [List.reverse_cons, List.map_append, List.append_assoc] using hu
  have hEnd : ∀ (q : TMSym Γ Λ), tmIsBodySym q = true → ∀ (dRest : List (TMSym Γ Λ)),
      (∀ y ∈ dRest, tmIsBodySym y = true) →
      dRest ≠ [tmStepSym M (some q) (.tape default) none] → ∀ (mW : List (TMSym Γ Λ)),
      ∃ k ≤ 2, CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl (.cmpEnd q))]
        ((mW ++ [TMSym.sep] ++ dRest.reverse).map .terminal) k := by
    intro q hq dRest hdRest hneE mW
    cases dRest with
    | nil =>
      have hr := mem_tm0SemCFG_step M l (A := .inl (.cmpEnd q))
        (rhs := [.nonterminal (.inl .univ), .terminal .sep]) (by
        simp only [tmConstRulesStep, List.mem_append, List.mem_flatMap, List.mem_cons]
        left; right; exact ⟨q, hmem_body q hq, Or.inl (Or.inl rfl)⟩)
      have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
        (.inl (.cmpEnd q)) (.inl .univ) [] .sep
      refine ⟨1, by omega, tmNonregStep hr hnr ?_⟩
      simpa [List.map_append, List.append_assoc] using
        (tmCfgDeriv_univ M l mW).append_right [.terminal .sep]
    | cons y ys =>
      have hy : tmIsBodySym y = true := hdRest y (by simp)
      by_cases hyv : y = tmStepSym M (some q) (.tape default) none
      · have hysNe : ys ≠ [] := fun h0 ↦ hneE (by simp [hyv, h0])
        have hr := mem_tm0SemCFG_step M l (A := .inl (.cmpEnd q))
          (rhs := [.nonterminal (.inl .cmpFinal), .terminal y]) (by
          simp only [tmConstRulesStep, List.mem_append, List.mem_flatMap, List.mem_cons,
            List.mem_map]
          left; right
          exact ⟨q, hmem_body q hq, Or.inr ⟨y, hmem_body y hy, by simp [tmSemRuleView, hyv]; rfl⟩⟩)
        have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
          (.inl (.cmpEnd q)) (.inl .cmpFinal) [] y
        refine ⟨2, le_rfl, tmNonregStep hr hnr ?_⟩
        simpa [List.reverse_cons, List.map_append, List.append_assoc] using
          (hFinal ys hysNe (fun z hz ↦ hdRest z (by simp [hz])) mW).append_right [.terminal y]
      · have hr := mem_tm0SemCFG_step M l (A := .inl (.cmpEnd q))
          (rhs := [.nonterminal (.inl .univ), .terminal y]) (by
          simp only [tmConstRulesStep, List.mem_append, List.mem_flatMap, List.mem_cons,
            List.mem_map]
          left; right
          exact ⟨q, hmem_body q hq, Or.inr ⟨y, hmem_body y hy, by simp [tmSemRuleView, hyv]; rfl⟩⟩)
        have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
          (.inl (.cmpEnd q)) (.inl .univ) [] y
        refine ⟨1, by omega, tmNonregStep hr hnr ?_⟩
        have hu := (tmCfgDeriv_univ M l (mW ++ [TMSym.sep] ++ ys.reverse)).append_right
          [.terminal y]
        simpa [List.reverse_cons, List.map_append, List.append_assoc] using hu
  have hScan : ∀ (bRest dRest : List (TMSym Γ Λ)) (p q : TMSym Γ Λ),
      tmIsBodySym p = true → tmIsBodySym q = true →
      (∀ x ∈ bRest, tmIsBodySym x = true) → (∀ y ∈ dRest, tmIsBodySym y = true) →
      dRest ≠ tmStepScan M p q bRest → ∀ (mW : List (TMSym Γ Λ)),
      ∃ k ≤ bRest.length + 3, CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl (.cmpScan p q))]
        ((bRest ++ [TMSym.sep] ++ mW ++ [TMSym.sep] ++ dRest.reverse).map .terminal) k := by
    intro bRest
    induction bRest with
    | nil =>
      intro dRest p q hp hq _ hd hneS mW
      cases dRest with
      | nil =>
        have hr := mem_tm0SemCFG_step M l (A := .inl (.cmpScan p q))
          (rhs := [.terminal .sep, .nonterminal (.inl .univ), .terminal .sep]) (by
          simp only [tmConstRulesStep, List.mem_append, List.mem_flatMap, List.mem_cons]
          left; left; right
          exact ⟨p, hmem_body p hp, q, hmem_body q hq, Or.inl (Or.inr (Or.inl rfl))⟩)
        have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
          (.inl (.cmpScan p q)) (.inl .univ) [TMSym.sep] .sep
        refine ⟨1, by omega, tmNonregStep hr hnr ?_⟩
        have hu := ((tmCfgDeriv_univ M l mW).append_left [.terminal .sep]).append_right
          [.terminal .sep]
        simpa [List.map_append, List.append_assoc] using hu
      | cons y ys =>
        have hy : tmIsBodySym y = true := hd y (by simp)
        by_cases hyv : y = tmStepSym M (some p) q (some (.tape default))
        · have hneE : ys ≠ [tmStepSym M (some q) (.tape default) none] := fun h0 ↦
            hneS (by simp [tmStepScan_nil, hyv, h0])
          have hr := mem_tm0SemCFG_step M l (A := .inl (.cmpScan p q))
            (rhs := [.terminal .sep, .nonterminal (.inl (.cmpEnd q)), .terminal y]) (by
            simp only [tmConstRulesStep, List.mem_append, List.mem_flatMap, List.mem_map]
            left; left; right
            exact ⟨p, hmem_body p hp, q, hmem_body q hq,
              Or.inr ⟨y, hmem_body y hy, by simp [tmSemRuleView, hyv]; rfl⟩⟩)
          have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
            (.inl (.cmpScan p q)) (.inl (.cmpEnd q)) [TMSym.sep] y
          rcases hEnd q hq ys (fun z hz ↦ hd z (by simp [hz])) hneE mW with ⟨k, hk, hd'⟩
          refine ⟨k + 1, by omega, tmNonregStep hr hnr ?_⟩
          have hu := (hd'.append_left [.terminal .sep]).append_right [.terminal y]
          simpa [List.reverse_cons, List.map_append, List.append_assoc] using hu
        · have hr := mem_tm0SemCFG_step M l (A := .inl (.cmpScan p q))
            (rhs := [.terminal .sep, .nonterminal (.inl .univ), .terminal y]) (by
            simp only [tmConstRulesStep, List.mem_append, List.mem_flatMap, List.mem_map]
            left; left; right
            exact ⟨p, hmem_body p hp, q, hmem_body q hq,
              Or.inr ⟨y, hmem_body y hy, by simp [tmSemRuleView, hyv]; rfl⟩⟩)
          have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
            (.inl (.cmpScan p q)) (.inl .univ) [TMSym.sep] y
          refine ⟨1, by omega, tmNonregStep hr hnr ?_⟩
          have hu := ((tmCfgDeriv_univ M l (mW ++ [TMSym.sep] ++ ys.reverse)).append_left
            [.terminal .sep]).append_right [.terminal y]
          simpa [List.reverse_cons, List.map_append, List.append_assoc] using hu
    | cons x xs ih =>
      intro dRest p q hp hq hb hd hneS mW
      have hx : tmIsBodySym x = true := hb x (by simp)
      cases dRest with
      | nil =>
        have hr := mem_tm0SemCFG_step M l (A := .inl (.cmpScan p q))
          (rhs := [.terminal x, .nonterminal (.inl .univ), .terminal .sep]) (by
          simp only [tmConstRulesStep, List.mem_append, List.mem_flatMap, List.mem_map]
          left; left; right
          exact ⟨p, hmem_body p hp, q, hmem_body q hq,
            Or.inl (Or.inl (Or.inr ⟨x, hmem_body x hx, rfl⟩))⟩)
        have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
          (.inl (.cmpScan p q)) (.inl .univ) [x] .sep
        refine ⟨1, by simp, tmNonregStep hr hnr ?_⟩
        have hu := ((tmCfgDeriv_univ M l (xs ++ [TMSym.sep] ++ mW)).append_left
          [.terminal x]).append_right [.terminal .sep]
        simpa [List.map_append, List.append_assoc] using hu
      | cons y ys =>
        have hy : tmIsBodySym y = true := hd y (by simp)
        by_cases hyv : y = tmStepSym M (some p) q (some x)
        · have hneS' : ys ≠ tmStepScan M q x xs :=
            fun h0 ↦ hneS (by simp [tmStepScan_cons, hyv, h0])
          have hr := mem_tm0SemCFG_step M l (A := .inl (.cmpScan p q))
            (rhs := [.terminal x, .nonterminal (.inl (.cmpScan q x)), .terminal y]) (by
            simp only [tmConstRulesStep, List.mem_append, List.mem_flatMap, List.mem_map]
            left; left; right
            exact ⟨p, hmem_body p hp, q, hmem_body q hq,
              Or.inl (Or.inl (Or.inl
                ⟨x, hmem_body x hx, y, hmem_body y hy, by simp [tmSemRuleView, hyv]; rfl⟩))⟩)
          have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
            (.inl (.cmpScan p q)) (.inl (.cmpScan q x)) [x] y
          rcases ih ys q x hq hx (fun z hz ↦ hb z (by simp [hz]))
            (fun z hz ↦ hd z (by simp [hz])) hneS' mW with ⟨k, hk, hd'⟩
          refine ⟨k + 1, by simp; omega, tmNonregStep hr hnr ?_⟩
          have hu := (hd'.append_left [.terminal x]).append_right [.terminal y]
          simpa [List.reverse_cons, List.map_append, List.append_assoc] using hu
        · have hr := mem_tm0SemCFG_step M l (A := .inl (.cmpScan p q))
            (rhs := [.terminal x, .nonterminal (.inl .univ), .terminal y]) (by
            simp only [tmConstRulesStep, List.mem_append, List.mem_flatMap, List.mem_map]
            left; left; right
            exact ⟨p, hmem_body p hp, q, hmem_body q hq,
              Or.inl (Or.inl (Or.inl
                ⟨x, hmem_body x hx, y, hmem_body y hy, by simp [tmSemRuleView, hyv]; rfl⟩))⟩)
          have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
            (.inl (.cmpScan p q)) (.inl .univ) [x] y
          refine ⟨1, by simp, tmNonregStep hr hnr ?_⟩
          have hu := ((tmCfgDeriv_univ M l
            (xs ++ [TMSym.sep] ++ mW ++ [TMSym.sep] ++ ys.reverse)).append_left
            [.terminal x]).append_right [.terminal y]
          simpa [List.reverse_cons, List.map_append, List.append_assoc] using hu
  cases B with
  | nil => exact absurd rfl hBne
  | cons x xs =>
    cases D with
    | nil => exact absurd rfl hDne
    | cons y ys =>
      have hx : tmIsBodySym x = true := hB x (by simp)
      have hy : tmIsBodySym y = true := hD y (by simp)
      rw [tmStepWord_cons] at hne
      by_cases hyv : y = tmStepSym M none (.tape default) (some x)
      · have hneS : ys ≠ tmStepScan M (.tape default) x xs := fun h0 ↦ hne (by simp [hyv, h0])
        have hr := mem_tm0SemCFG_step M l (A := .inl .cmpStart)
          (rhs := [.terminal x, .nonterminal (.inl (.cmpScan (.tape default) x)), .terminal y]) (by
          simp only [tmConstRulesStep, List.mem_append, List.mem_flatMap, List.mem_map]
          left; left; left; right
          exact ⟨x, hmem_body x hx, y, hmem_body y hy, by simp [tmSemRuleView, hyv]; rfl⟩)
        have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
          (.inl .cmpStart) (.inl (.cmpScan (.tape default) x)) [x] y
        rcases hScan xs ys (TMSym.tape default) x rfl hx (fun z hz ↦ hB z (by simp [hz]))
          (fun z hz ↦ hD z (by simp [hz])) hneS midW with ⟨k, hk, hd'⟩
        refine ⟨k + 1, by simp [tmStepWord_length]; omega, tmNonregStep hr hnr ?_⟩
        have hu := (hd'.append_left [.terminal x]).append_right [.terminal y]
        simpa [List.reverse_cons, List.map_append, List.append_assoc] using hu
      · have hr := mem_tm0SemCFG_step M l (A := .inl .cmpStart)
          (rhs := [.terminal x, .nonterminal (.inl .univ), .terminal y]) (by
          simp only [tmConstRulesStep, List.mem_append, List.mem_flatMap, List.mem_map]
          left; left; left; right
          exact ⟨x, hmem_body x hx, y, hmem_body y hy, by simp [tmSemRuleView, hyv]; rfl⟩)
        have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
          (.inl .cmpStart) (.inl .univ) [x] y
        refine ⟨1, by simp [tmStepWord_length], tmNonregStep hr hnr ?_⟩
        have hu := ((tmCfgDeriv_univ M l
          (xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ ys.reverse)).append_left
          [.terminal x]).append_right [.terminal y]
        simpa [List.reverse_cons, List.map_append, List.append_assoc] using hu

/-- Exact copy-mismatch derivation from `eqCmp` when `B ≠ D`, paying at most `D.length + 1`
non-regular rules. -/
theorem tmCfgDeriv_eqCmp_of_ne (M : TM0.Machine Γ Λ) (l : List Γ)
    {B D : List (TMSym Γ Λ)}
    (hB : ∀ x ∈ B, tmIsBodySym x = true) (hD : ∀ y ∈ D, tmIsBodySym y = true)
    (hne : B ≠ D) (midW : List (TMSym Γ Λ)) :
    ∃ k ≤ D.length + 1,
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .eqCmp)]
        ((B ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ D.reverse).map .terminal) k := by
  have hmem_body : ∀ x, tmIsBodySym x = true →
      x ∈ (Finset.univ : Finset (TMSym Γ Λ)).toList.filter (tmIsBodySym ·) := fun x hx ↦ by
    simp [hx]
  induction B generalizing D with
  | nil =>
    cases D with
    | nil => exact absurd rfl hne
    | cons y ys =>
      have hy : tmIsBodySym y = true := hD y (by simp)
      have hr := mem_tm0SemCFG_copy M l (A := .inl .eqCmp)
        (rhs := [.terminal .sep, .nonterminal (.inl .univ), .terminal y]) (by
        simp only [tmConstRulesCopy, List.mem_append, List.mem_map]
        right; exact ⟨y, hmem_body y hy, rfl⟩)
      have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
        (.inl .eqCmp) (.inl .univ) [TMSym.sep] y
      refine ⟨1, by simp, tmNonregStep hr hnr ?_⟩
      have hu := ((tmCfgDeriv_univ M l (midW ++ [TMSym.sep] ++ ys.reverse)).append_left
        [.terminal .sep]).append_right [.terminal y]
      simpa [List.reverse_cons, List.map_append, List.append_assoc] using hu
  | cons x xs ih =>
    have hx : tmIsBodySym x = true := hB x (by simp)
    cases D with
    | nil =>
      have hr := mem_tm0SemCFG_copy M l (A := .inl .eqCmp)
        (rhs := [.terminal x, .nonterminal (.inl .univ), .terminal .sep]) (by
        simp only [tmConstRulesCopy, List.mem_append, List.mem_map]
        left; right; exact ⟨x, hmem_body x hx, rfl⟩)
      have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
        (.inl .eqCmp) (.inl .univ) [x] .sep
      refine ⟨1, le_rfl, tmNonregStep hr hnr ?_⟩
      have hu := ((tmCfgDeriv_univ M l (xs ++ [TMSym.sep] ++ midW)).append_left
        [.terminal x]).append_right [.terminal .sep]
      simpa [List.map_append, List.append_assoc] using hu
    | cons y ys =>
      have hy : tmIsBodySym y = true := hD y (by simp)
      by_cases hxy : x = y
      · subst hxy
        have hne' : xs ≠ ys := fun h0 ↦ hne (by simp [h0])
        have hr := mem_tm0SemCFG_copy M l (A := .inl .eqCmp)
          (rhs := [.terminal x, .nonterminal (.inl .eqCmp), .terminal x]) (by
          simp only [tmConstRulesCopy, List.mem_append, List.mem_flatMap, List.mem_map]
          left; left; right
          exact ⟨x, hmem_body x hx, x, hmem_body x hx, by simp [tmSemRuleView]; rfl⟩)
        have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
          (.inl .eqCmp) (.inl .eqCmp) [x] x
        rcases ih (fun z hz ↦ hB z (by simp [hz])) (fun z hz ↦ hD z (by simp [hz])) hne' with
          ⟨k, hk, hd'⟩
        refine ⟨k + 1, by simp; omega, tmNonregStep hr hnr ?_⟩
        have hu := (hd'.append_left [.terminal x]).append_right [.terminal x]
        simpa [List.reverse_cons, List.map_append, List.append_assoc] using hu
      · have hr := mem_tm0SemCFG_copy M l (A := .inl .eqCmp)
          (rhs := [.terminal x, .nonterminal (.inl .univ), .terminal y]) (by
          simp only [tmConstRulesCopy, List.mem_append, List.mem_flatMap, List.mem_map]
          left; left; right
          exact ⟨x, hmem_body x hx, y, hmem_body y hy, by simp [tmSemRuleView, hxy]; rfl⟩)
        have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
          (.inl .eqCmp) (.inl .univ) [x] y
        refine ⟨1, by simp, tmNonregStep hr hnr ?_⟩
        have hu := ((tmCfgDeriv_univ M l
          (xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ ys.reverse)).append_left
          [.terminal x]).append_right [.terminal y]
        simpa [List.reverse_cons, List.map_append, List.append_assoc] using hu

end TM0Deriv

end Papers.arxiv_2309_02749
