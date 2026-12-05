module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Heisinger, Irfansha Shaik,
   Martina Seidl, Jaco van de Pol, "Search-Space Pruning with Int-Splits for Faster QBF
   Solving", arXiv:2304.08308, https://arxiv.org/abs/2304.08308. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.Dimacs
public import Papers.arxiv_2304_08308.SplittingAndMerging

import Mathlib.Tactic.NormNum

/-!
# Extended `(Q)DIMACS` Syntax, Backward Compatibility & Joint Non-Vacuity (`arXiv:2304.08308`)

This module formalizes Section 5.1 (*`(Q)DIMACS` Format Extension*) and Appendix A (*Grammar of
our `(Q)DIMACS` Syntax Extension*, `main.tex:604-627, 843-902`) of Heisinger, Shaik, Seidl, and
van de Pol (`arXiv:2304.08308`), proves backward compatibility of `cs int ...` annotations with
the verified DIMACS parser `Cslib.Logic.PL.CNF.ofDIMACS`, and provides an unconditional
non-degenerate joint-hypothesis witness exercising the entire formalization end to end.

## Main definitions

* `Papers.arxiv_2304_08308.DimacsIntSplit`, `DimacsSplitDirective`, `DimacsPreambleLine`,
  `ExtQDimacs`: AST for the extended `(Q)DIMACS` grammar (`main.tex:843-902`).
* `Papers.arxiv_2304_08308.toExtDimacs`: Comment-based serializer emitting `c` and `cs int ...`
  preamble lines followed by `Cslib.Logic.PL.CNF.toDIMACS`.

## Main results

* `Papers.arxiv_2304_08308.ofDIMACS_toExtDimacs_eq`: Backward compatibility with
  `Cslib.Logic.PL.CNF.ofDIMACS` (`main.tex:579-581, 607-609`).
* `Papers.arxiv_2304_08308.nonvacuity_end_to_end_intSplit`: Unconditional non-degenerate witness
  jointly inhabiting `WellFormed`, `NonemptyAccounted`, `CorrectIntSplits`, efficiency sorting,
  offline splitting, bottom-up tree merging, and extended DIMACS backward compatibility.
-/

public section

namespace Papers.arxiv_2304_08308

open Cslib
open Cslib.Logic.PL
open Cslib.BitString

/-! ### Appendix A: Grammar of the `(Q)DIMACS` Extension & Backward Compatibility -/

/-- An atomic int-split clause in the Appendix A grammar (`main.tex:869-871`):
`< <pnum>`, `> <pnum>`, or `= { <bit pattern>+ }`. -/
inductive DimacsIntSplit where
  /-- `< <pnum>`. -/
  | lt (v : ℕ+)
  /-- `> <pnum>`. -/
  | gt (v : ℕ+)
  /-- `= { <bit pattern>+ }` (each pattern is a non-empty list of bits). -/
  | eqPatterns (patterns : List (List Bool))
  deriving DecidableEq

/-- A `cs int [vars] splits` directive (`main.tex:863-867`). -/
@[ext]
structure DimacsSplitDirective where
  /-- Optional explicit 1-based DIMACS variable list `[ <pnum>+ ]`. -/
  vars : Option (List ℕ+)
  /-- Semicolon-separated list of int-split constraints. -/
  splits : List DimacsIntSplit
  deriving DecidableEq

/-- A preamble line in the extended `(Q)DIMACS` grammar (`main.tex:852-855`):
either a standard comment `c <text>` or an int-split comment `cs <split>`. -/
inductive DimacsPreambleLine where
  /-- Standard comment line `c <text>`. -/
  | comment (text : String)
  /-- Int-split annotation line `cs <split>`. -/
  | split (directive : DimacsSplitDirective)
  deriving DecidableEq

/-- Extended `(Q)DIMACS` formula AST matching Appendix A (`main.tex:848-890`). -/
@[ext]
structure ExtQDimacs where
  /-- Preamble of `c` and `cs` comment lines preceding `p cnf V C`. -/
  preamble : List DimacsPreambleLine
  /-- Optional quantifier prefix (`some` for QDIMACS, `none` for DIMACS, `main.tex:625-626`). -/
  qprefix : Option (List (Quantifier × List ℕ+))
  /-- Clause matrix (`Cslib.Logic.PL.CNF ℕ`). -/
  matrix : CNF ℕ

/-- Render a bit pattern as `'0'`/`'1'` characters (`main.tex:900-901`). -/
def bitPatternChars (bs : List Bool) : List Char :=
  bs.map (fun b ↦ if b then '1' else '0')

/-- Render a single `DimacsIntSplit` (`main.tex:869-871`). -/
def DimacsIntSplit.toChars : DimacsIntSplit → List Char
  | .lt v => '<' :: Nat.toDecimal (v : ℕ)
  | .gt v => '>' :: Nat.toDecimal (v : ℕ)
  | .eqPatterns pats =>
      ['=', '{'] ++ ((pats.map bitPatternChars).intersperse [' ']).flatten ++ ['}']

/-- Render a `DimacsSplitDirective` as `int [vars] splits` (`main.tex:863-867`). -/
def DimacsSplitDirective.toChars (d : DimacsSplitDirective) : List Char :=
  let varPart : List Char :=
    match d.vars with
    | none => []
    | some vs =>
        [' ', '['] ++ ((vs.map (fun v ↦ Nat.toDecimal (v : ℕ))).intersperse [' ']).flatten ++ [']']
  let splitPart : List Char :=
    ((d.splits.map DimacsIntSplit.toChars).intersperse [';']).flatten
  ['i', 'n', 't'] ++ varPart ++ [' '] ++ splitPart

/-- Render a single preamble line (without trailing newline) as `c <text>` or `cs <split>`
(`main.tex:854-855`). -/
def DimacsPreambleLine.bodyChars : DimacsPreambleLine → List Char
  | .comment text => ['c', ' '] ++ text.toList.filter (· ≠ '\n')
  | .split dir => ['c', 's', ' '] ++ dir.toChars

/-- Serialize an extended DIMACS formula (preamble `c`/`cs` lines followed by standard DIMACS
`p cnf V C` header and clauses via `Cslib.Logic.PL.CNF.toDIMACS`, `main.tex:604-626, 848-890`). -/
def toExtDimacs (preamble : List DimacsPreambleLine) (φ : CNF ℕ) : String :=
  String.ofList (preamble.flatMap (fun l ↦ l.bodyChars ++ ['\n']) ++ φ.toDIMACS.toList)

private theorem no_newline_toDecimal (n : ℕ) : ∀ c ∈ Nat.toDecimal n, c ≠ '\n' := by
  intro c hc hnl
  subst hnl
  exact absurd (Nat.isDigit_of_mem_toDecimal hc) (by decide)

private theorem no_newline_bitPatternChars (bs : List Bool) :
    ∀ c ∈ bitPatternChars bs, c ≠ '\n' := by
  intro c hc
  rw [bitPatternChars, List.mem_map] at hc
  rcases hc with ⟨b, _, rfl⟩
  cases b <;> decide

private theorem mem_intersperse_imp {α : Type*} {sep : α} :
    ∀ {l : List α} {x : α}, x ∈ l.intersperse sep → x = sep ∨ x ∈ l
  | [], _, h => by simp at h
  | [a], _, h => by simp only [List.intersperse, List.mem_singleton] at h; right; simp [h]
  | a :: b :: rest, x, h => by
      simp only [List.intersperse, List.mem_cons] at h
      rcases h with rfl | rfl | htl
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
      · rcases mem_intersperse_imp htl with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem no_newline_dimacsIntSplit (s : DimacsIntSplit) :
    ∀ c ∈ s.toChars, c ≠ '\n' := by
  cases s with
  | lt v =>
      intro c hc
      simp only [DimacsIntSplit.toChars, List.mem_cons] at hc
      rcases hc with rfl | hdec
      · decide
      · exact no_newline_toDecimal _ c hdec
  | gt v =>
      intro c hc
      simp only [DimacsIntSplit.toChars, List.mem_cons] at hc
      rcases hc with rfl | hdec
      · decide
      · exact no_newline_toDecimal _ c hdec
  | eqPatterns pats =>
      intro c hc
      simp only [DimacsIntSplit.toChars, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_flatten] at hc
      rcases hc with ((rfl | rfl) | ⟨l, hl, hcl⟩) | rfl
      · decide
      · decide
      · rcases mem_intersperse_imp hl with rfl | hmap
        · simp only [List.mem_singleton] at hcl
          subst hcl
          decide
        · rw [List.mem_map] at hmap
          rcases hmap with ⟨bs, _, rfl⟩
          exact no_newline_bitPatternChars bs c hcl
      · decide

private theorem no_newline_bodyChars (l : DimacsPreambleLine) :
    ∀ c ∈ l.bodyChars, c ≠ '\n' := by
  cases l with
  | comment text =>
      intro c hc
      simp only [DimacsPreambleLine.bodyChars, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_filter] at hc
      rcases hc with (rfl | rfl) | ⟨_, hne⟩
      · decide
      · decide
      · exact of_decide_eq_true hne
  | split dir =>
      intro c hc
      simp only [DimacsPreambleLine.bodyChars, DimacsSplitDirective.toChars, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | rfl | rfl) | (((rfl | rfl | rfl) | hvar) | rfl) | hsp
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · cases hdv : dir.vars with
        | none => simp [hdv] at hvar
        | some vs =>
            simp only [hdv, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_flatten] at hvar
            rcases hvar with ((rfl | rfl) | ⟨w, hw, hcw⟩) | rfl
            · decide
            · decide
            · rcases mem_intersperse_imp hw with rfl | hmap
              · simp only [List.mem_singleton] at hcw
                subst hcw
                decide
              · rw [List.mem_map] at hmap
                rcases hmap with ⟨v, _, rfl⟩
                exact no_newline_toDecimal _ c hcw
            · decide
      · decide
      · rw [List.mem_flatten] at hsp
        rcases hsp with ⟨w, hw, hcw⟩
        rcases mem_intersperse_imp hw with rfl | hmap
        · simp only [List.mem_singleton] at hcw
          subst hcw
          decide
        · rw [List.mem_map] at hmap
          rcases hmap with ⟨s, _, rfl⟩
          exact no_newline_dimacsIntSplit s c hcw

private theorem words_bodyChars_starts_with_c (l : DimacsPreambleLine) :
    ∃ tok toks, Dimacs.words l.bodyChars [] = tok :: toks ∧ tok.head? = some 'c' := by
  cases l with
  | comment text =>
      refine ⟨['c'], Dimacs.words (text.toList.filter (· ≠ '\n')) [], ?_, rfl⟩
      simp only [DimacsPreambleLine.bodyChars, List.cons_append, List.nil_append, Dimacs.words,
        show ('c' : Char).isWhitespace = false by decide,
        show (' ' : Char).isWhitespace = true by decide, ↓reduceIte, Dimacs.flushWord,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      rfl
  | split dir =>
      refine ⟨['c', 's'], Dimacs.words dir.toChars [], ?_, rfl⟩
      simp only [DimacsPreambleLine.bodyChars, List.cons_append, List.nil_append, Dimacs.words,
        show ('c' : Char).isWhitespace = false by decide,
        show ('s' : Char).isWhitespace = false by decide,
        show (' ' : Char).isWhitespace = true by decide, ↓reduceIte, Dimacs.flushWord,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      rfl

/-- **Backward Compatibility of Extended DIMACS (`main.tex:579-581, 607-609, 843-902`)**:
prepending any sequence of standard `c` comments and `cs int ...` int-split directives to a
DIMACS formula is transparently ignored by the standard DIMACS parser `Cslib.Logic.PL.CNF.ofDIMACS`,
which recovers the exact underlying `CNF ℕ`. -/
theorem ofDIMACS_toExtDimacs_eq (preamble : List DimacsPreambleLine) (φ : CNF ℕ) :
    CNF.ofDIMACS (toExtDimacs preamble φ) = .ok φ := by
  have hread :
      Dimacs.readLines none #[] #[]
          (((preamble.flatMap (fun l ↦ l.bodyChars ++ ['\n']) ++ φ.toDIMACS.toList).splitOn
            '\n').map String.ofList) =
        Dimacs.readLines none #[] #[] ((φ.toDIMACS.toList.splitOn '\n').map String.ofList) := by
    induction preamble with
    | nil => simp
    | cons l rest ih =>
        have hcat :
            (l :: rest).flatMap (fun l' ↦ l'.bodyChars ++ ['\n']) ++ φ.toDIMACS.toList =
              l.bodyChars ++ '\n' ::
                (rest.flatMap (fun l' ↦ l'.bodyChars ++ ['\n']) ++ φ.toDIMACS.toList) := by
          simp [List.append_assoc]
        rw [hcat, Dimacs.splitOn_newline _ (no_newline_bodyChars l), List.map_cons,
          Dimacs.readLines, String.toList_ofList]
        obtain ⟨tok, toks, hwords, hhead⟩ := words_bodyChars_starts_with_c l
        rw [hwords]
        simp only [hhead, ↓reduceIte]
        exact ih
  have hof : CNF.ofDIMACS (toExtDimacs preamble φ) = CNF.ofDIMACS φ.toDIMACS := by
    rw [CNF.ofDIMACS, CNF.ofDIMACS, toExtDimacs, String.toList_split_char,
      String.toList_split_char, String.toList_ofList, hread]
  rw [hof, CNF.ofDIMACS_toDIMACS]

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witness -/

/-- Unconditional non-degenerate intended-domain witness jointly inhabiting `WellFormed`,
`NonemptyAccounted`, `CorrectIntSplits`, efficiency sorting, offline splitting (`d = 4`),
bottom-up tree merging (`offlineSplit_merge_sound_of_correct`), and extended DIMACS backward
compatibility on a 6-variable alternating QBF `∃(x₀,x₁)_{<3} ∃(x₂,x₃)_{<2} ∀(y₀,y₁)_{<3}. φ`
with two distinct efficiencies (`1/3 < 1`) within the outermost existential block. -/
theorem nonvacuity_end_to_end_intSplit :
    ∃ Φ : IntSplitQBF ℕ,
      Φ.WellFormed ∧
      Φ.NonemptyAccounted ∧
      Φ.CorrectIntSplits ∧
      Φ.eval = 1 ∧
      (∀ σ : ℕ → Bool, Φ.toQBF.eval σ = true) ∧
      (offlineSplit Φ 4).length = 6 ∧
      (∃ root : ℕ × ℚ,
        mergeTree (offlineSplitLayers Φ 4)
          ((offlineSplit Φ 4).map fun sub ↦ (sub.eval, (1 : ℚ))) = [root] ∧
        root.1 = 1) ∧
      CNF.ofDIMACS
        (toExtDimacs
          [ .comment "Int-split witness",
            .split ⟨some [1, 2], [.lt 3]⟩,
            .split ⟨some [3, 4], [.lt 2]⟩,
            .split ⟨some [5, 6], [.lt 3]⟩ ]
          Φ.matrix) = .ok Φ.matrix := by
  let q₁ : AnnotatedQuantifier ℕ := ⟨.ex, [0, 1], .lt 3⟩
  let q₂ : AnnotatedQuantifier ℕ := ⟨.ex, [2, 3], .lt 2⟩
  let q₃ : AnnotatedQuantifier ℕ := ⟨.all, [4, 5], .lt 3⟩
  let φ : CNF ℕ :=
    [ [(0, false), (1, false)],
      [(2, false)],
      [(3, true), (3, false)],
      [(4, true), (4, false), (5, true), (5, false)] ]
  let Φ : IntSplitQBF ℕ := ⟨[q₁, q₂, q₃], φ⟩
  have hwf : Φ.WellFormed := by
    rw [IntSplitQBF.wellFormed_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      simp only [Φ, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> decide
    · simp only [IntSplitQBF.boundVars_eq, Φ, q₁, q₂, q₃]
      decide
    · intro v hv
      simp only [Φ, φ, IntSplitQBF.boundVars_eq, q₁, q₂, q₃, CNF.mem_vars, List.mem_cons,
        List.not_mem_nil, or_false] at hv ⊢
      rcases hv with ⟨c, rfl | rfl | rfl | rfl, b, hb⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      · rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      · rcases hb with ⟨rfl, _⟩; decide
      · rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      · rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hne : Φ.NonemptyAccounted := by
    rw [IntSplitQBF.nonemptyAccounted_iff]
    intro q hq
    simp only [Φ, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact AnnotatedQuantifier.aeCount_pos_lt .ex [0, 1] 3
    · exact AnnotatedQuantifier.aeCount_pos_lt .ex [2, 3] 2
    · exact AnnotatedQuantifier.aeCount_pos_lt .all [4, 5] 3
  have hqbf_true : ∀ σ : ℕ → Bool, Φ.toQBF.eval σ = true := by
    intro σ
    rw [IntSplitQBF.toQBF_eq]
    simp only [Φ, q₁, q₂, q₃, IntSplitQBF.toQBFPrefix_cons_ex, IntSplitQBF.toQBFPrefix_cons_all,
      IntSplitQBF.toQBFPrefix_nil, QBF.eval_exs_eq_true_iff, QBF.eval_alls_eq_true_iff]
    refine ⟨fun v ↦ if v = 0 ∨ v = 1 then false else σ v, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [hx.1, hx.2]
    · refine ⟨fun v ↦ if v = 2 ∨ v = 3 then false else if v = 0 ∨ v = 1 then false else σ v,
        ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [hx.1, hx.2]
      · intro τ hτ
        rw [QBF.eval_ofCNF]
        have h0 : τ 0 = false := by
          simpa using hτ 0 (by decide)
        have h2 : τ 2 = false := by
          simpa using hτ 2 (by decide)
        simp only [φ, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
          Literal.eval_mk, h0, h2, Bool.and_true, Bool.or_false]
        cases τ 3 <;> cases τ 4 <;> rfl
  have hstrip1 : Φ.stripConstraints.eval = 1 :=
    (IntSplitQBF.eval_stripConstraints_eq_one_iff_toQBF hwf (fun _ ↦ false)).mpr
      (hqbf_true (fun _ ↦ false))
  have heval1 : Φ.eval = 1 := by
    rw [IntSplitQBF.eval_eq_evalPrefix]
    simp only [Φ, q₁, q₂, q₃]
    rw [IntSplitQBF.evalPrefix_cons_ex_eq_one_iff]
    refine ⟨fun _ ↦ false, ?_, ?_⟩
    · rw [AnnotatedQuantifier.mem_accountedBitVectors]
      simp only [IntSplitConstraint.sat_lt]
      decide
    · rw [IntSplitQBF.evalPrefix_cons_ex_eq_one_iff]
      refine ⟨fun _ ↦ false, ?_, ?_⟩
      · rw [AnnotatedQuantifier.mem_accountedBitVectors]
        simp only [IntSplitConstraint.sat_lt]
        decide
      · rw [IntSplitQBF.evalPrefix_cons_all_eq_one_iff]
        intro b _
        rw [IntSplitQBF.evalPrefix_nil]
        have hsat :
            (((φ.restrictList
                ([0, 1].zip (List.ofFn (fun _ : Fin [0, 1].length ↦ false)))).restrictList
              ([2, 3].zip (List.ofFn (fun _ : Fin [2, 3].length ↦ false)))).restrictList
                ([4, 5].zip (List.ofFn b))).eval (fun _ ↦ false) = true := by
          rw [CNF.eval_restrictList, CNF.eval_restrictList, CNF.eval_restrictList]
          set ρ :=
            CNF.applyAssignList ([0, 1].zip (List.ofFn (fun _ : Fin [0, 1].length ↦ false)))
              (CNF.applyAssignList ([2, 3].zip (List.ofFn (fun _ : Fin [2, 3].length ↦ false)))
                (CNF.applyAssignList ([4, 5].zip (List.ofFn b)) (fun _ ↦ false)))
          have h0 : ρ 0 = false := by
            have hfst :
                (([0, 1].zip
                  (List.ofFn (fun _ : Fin [0, 1].length ↦ false))).map Prod.fst).Nodup := by
              decide
            exact CNF.applyAssignList_eq_of_nodup hfst _ (l := (0, false)) (by decide)
          have h2 : ρ 2 = false := by
            have hfst :
                (([2, 3].zip
                  (List.ofFn (fun _ : Fin [2, 3].length ↦ false))).map Prod.fst).Nodup := by
              decide
            have hstep : ρ 2 =
                CNF.applyAssignList ([2, 3].zip (List.ofFn (fun _ : Fin [2, 3].length ↦ false)))
                  (CNF.applyAssignList ([4, 5].zip (List.ofFn b)) (fun _ ↦ false)) 2 := by
              dsimp only [ρ]
              simp [CNF.applyAssignList_cons, List.ofFn_succ]
            rw [hstep]
            exact CNF.applyAssignList_eq_of_nodup hfst _ (l := (2, false)) (by decide)
          simp only [φ, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
            Literal.eval_mk, h0, h2, Bool.and_true, Bool.or_false]
          cases ρ 3 <;> cases ρ 4 <;> rfl
        simp only [hsat, ↓reduceIte]
  have hcorr : Φ.CorrectIntSplits := by
    rw [IntSplitQBF.correctIntSplits_iff, heval1, hstrip1]
  have hlen6 : (offlineSplit Φ 4).length = 6 := by
    rw [(offlineSplit_length Φ 4).1]
    have hq1_ae : q₁.aeCount = 3 := by rw [AnnotatedQuantifier.aeCount_lt]; decide
    have hq2_ae : q₂.aeCount = 2 := by rw [AnnotatedQuantifier.aeCount_lt]; decide
    have hq1_eff : q₁.efficiency = 1 / 3 := AnnotatedQuantifier.efficiency_example_lt3 .ex 0 1
    have hq2_eff : q₂.efficiency = 1 := by
      have hq2_ue : q₂.ueCount = 2 := by rw [AnnotatedQuantifier.ueCount_eq_sub, hq2_ae]; decide
      rw [AnnotatedQuantifier.efficiency_eq_div, hq2_ue, hq2_ae]
      norm_num
    have hgrp3 : groupByQuantifier [q₃] = [[q₃]] := groupByQuantifier_singleton q₃
    have hgrp23 : groupByQuantifier [q₂, q₃] = [[q₂], [q₃]] :=
      groupByQuantifier_cons_ne hgrp3 (by decide)
    have hgrp : groupByQuantifier Φ.qprefix = [[q₁, q₂], [q₃]] :=
      groupByQuantifier_cons_same hgrp23 rfl
    have hsort_blk : sortBlockByEfficiency [q₁, q₂] = [q₂, q₁] :=
      sortBlockByEfficiency_pair_of_lt (by rw [hq1_eff, hq2_eff]; norm_num)
    have hsort : Φ.sortByEfficiency.qprefix = [q₂, q₁, q₃] := by
      rw [IntSplitQBF.qprefix_sortByEfficiency, sortPrefixByEfficiency_eq, hgrp]
      simp [hsort_blk]
    have htake : takeByDepth 4 Φ.sortByEfficiency.qprefix = [q₂, q₁] := by
      rw [hsort]
      have hw2 : q₂.width = 2 := by simp [q₂]
      have hw1 : q₁.width = 2 := by simp [q₁]
      have hw3 : q₃.width = 2 := by simp [q₃]
      rw [takeByDepth_cons, hw2]
      simp only [show (2 : ℕ) ≤ 4 by decide, ↓reduceIte, show (4 : ℕ) - 2 = 2 by decide]
      rw [takeByDepth_cons, hw1]
      simp only [show (2 : ℕ) ≤ 2 by decide, ↓reduceIte, Nat.sub_self]
      rw [takeByDepth_cons, hw3]
      simp only [show ¬ (2 : ℕ) ≤ 0 by decide, ↓reduceIte]
    rw [htake]
    simp [intSplitSubproblems_cons, hq2_ae, hq1_ae]
  obtain ⟨root, hmerge, hroot1, _⟩ := offlineSplit_merge_sound hwf hne 4 (fun _ ↦ (1 : ℚ))
  refine ⟨Φ, hwf, hne, hcorr, heval1, hqbf_true, hlen6, ⟨root, hmerge, hroot1.trans heval1⟩, ?_⟩
  exact ofDIMACS_toExtDimacs_eq _ _

end Papers.arxiv_2304_08308
