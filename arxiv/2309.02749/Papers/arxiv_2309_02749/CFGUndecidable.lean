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

public import Papers.arxiv_2309_02749.CFGUndecidableSound
public import Papers.arxiv_2309_02749.FinAutomata
import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.List

/-!
# Section 3 (Part 6c): Undecidability of `dnreg_G(n) ∈ O(1)` for Linear CFGs

Formalization of the undecidability theorem in Section 3 of Victor Mitrana and Mihaela Păun,
*"On the Degree of Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`,
`main.tex:235-238`): it is undecidable whether `dnreg_G(n) ∈ O(1)` for an arbitrary linear
context-free grammar `G`.

The reduction maps the halting problem on `0` for Mathlib's partial recursive codes
(`ComputablePred.halting_problem 0`) through the universal finite-state `TM0` machine
`Turing.TM0.Universal.M₀'` to the linear context-free grammar `tm0SemCFG M₀' (input n)` encoded
effectively as `tm0LinearCFG n : FinCFG`. On halting inputs `M₀'` reaches a halting configuration
at finite step `T`, uniformly bounding `dnregGrammar` by the prefix cost up to step `T`; on
diverging inputs, arbitrarily long valid prefix traces whose final step is corrupted force
arbitrarily large `dnregWord`.

## Main definitions

* `Papers.arxiv_2309_02749.tm0LinearCFG`: primitive recursive reduction `ℕ → FinCFG` producing a
  linear CFG whose `dnreg` is `O(1)` iff `Turing.TM0.Universal.M₀'` halts on `input n`.

## Main results

* `tm0SemCFG_bounded_of_halts`: if `TM0.Halts M l`, then `dnregGrammar (tm0SemCFG M l) ∈ O(1)`.
* `tm0SemCFG_unbounded_of_not_halts`: if `¬ TM0.Halts M l`, then
  `¬ IsBigO (dnregGrammar (tm0SemCFG M l)) (fun _ ↦ 1)`.
* `FinCFG.not_exists_computable_decider_linear_dnreg_bigO_one` (`main.tex:235-238`): no computable
  Boolean decider decides `dnreg_G(n) ∈ O(1)` on linear `FinCFG`s.
* `FinCFG.not_computablePred_linear_dnreg_bigO_one`, `FinCFG.not_computablePred_dnreg_bigO_one`:
  `ComputablePred` undecidability formulations.
-/

public section

namespace Papers.arxiv_2309_02749

open Turing

section TM0Dichotomy

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
variable [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]

/-- Direction 1 (Halting ⇒ `O(1)`): if `M` halts on `l`, then `dnregGrammar (tm0SemCFG M l)` is
uniformly bounded by a constant `B₀`. -/
theorem tm0SemCFG_bounded_of_halts (M : TM0.Machine Γ Λ) (l : List Γ)
    (hH : TM0.Halts M l) :
    ∃ B₀ : ℕ, ∀ n, dnregGrammar (tm0SemCFG M l) n ≤ B₀ := by
  classical
  have hex : ∃ t, ¬ TMIsValidNonHaltingBlock M (tmCfgSeq M l t) :=
    (tm0_halts_iff_exists_halting_cfgSeq M l).mp hH
  let T := Nat.find hex
  have hT_bad : ¬ TMIsValidNonHaltingBlock M (tmCfgSeq M l T) := Nat.find_spec hex
  let L0 := ((List.range (T + 2)).map fun j ↦ (tmCfgSeq M l j).length + 1).sum + 4
  have hsum_le : ∀ r ≤ T + 1,
      ((List.range r).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1).sum + 4 ≤ L0 := by
    intro r hr
    have h1 : ((List.range r).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1).sum ≤
        ((List.range (T + 1)).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1).sum := by
      have hsplit : List.range (T + 1) = List.range r ++ (List.range (T + 1 - r)).map (· + r) := by
        have := List.range_add (n := r) (m := T + 1 - r)
        rw [Nat.add_sub_cancel' hr] at this
        simpa [Nat.add_comm] using this
      rw [hsplit, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    have h2 : ((List.range (T + 1)).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1).sum ≤
        ((List.range (T + 2)).map fun j ↦ (tmCfgSeq M l j).length + 1).sum := by
      conv_rhs =>
        rw [show T + 2 = (T + 1) + 1 by omega, List.range_succ_eq_map, List.map_cons,
          List.map_map, List.sum_cons]
      exact Nat.le_add_left _ _
    dsimp only [L0]; omega
  refine ⟨L0, fun n ↦ ?_⟩
  rw [dnregGrammar_le_iff]
  intro w _ _
  by_cases hwG : w ∈ (tm0SemCFG M l).language
  swap
  · rw [dnregWord_eq_zero_of_not_mem _ hwG]; exact Nat.zero_le _
  by_cases hfmt : tmFmtEval M .start w = .afterBlockV
  swap
  · have hr0 := mem_tm0SemCFG_base M l (A := .inl .start)
      (rhs := [.nonterminal (.inl (.fmt .start))]) (by
        simp only [tmConstRulesBase_eq, List.mem_append, List.mem_cons]; left; left; left; rfl)
    have hd := tmRegStep hr0 ((isRegularRule_iff _).mpr (Or.inr ⟨[], .inl (.fmt .start), rfl⟩))
      (tmCfgDeriv_fmt_of_ne M l .start w hfmt)
    exact le_trans (dnregWord_le_of_deriv _ hd) (Nat.zero_le _)
  by_cases hpref : TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep] <+: w
  swap
  · exact le_trans (dnregWord_le_of_deriv _ (tmCfgDeriv_initPref_of_not_prefix M l w hpref))
      (Nat.zero_le _)
  rcases exists_blocks_of_tmFmtEval M w hfmt with ⟨Bs, Ds, hBs_ne, hDs_ne, hBval, hDval, rfl⟩
  have hBbody : ∀ B ∈ Bs, ∀ x ∈ B, tmIsBodySym x = true := by
    intro B hB x hx
    rcases hBval B hB with ⟨L, R, q, a, rfl, _⟩
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;> rfl
  have hB0 : Bs[0]'(List.length_pos_of_ne_nil hBs_ne) = tmCfgSeq M l 0 := by
    cases Bs with
    | nil => exact absurd rfl hBs_ne
    | cons B₀ rest =>
      simp only [tmJoinSep_cons, tmJoinSep_eq_sep_cons rest, List.cons_append,
        List.cons_prefix_cons, true_and] at hpref
      rcases hpref with ⟨s, hs⟩
      have hinitBody : ∀ x ∈ tmInitCfgWord (Λ := Λ) l, tmIsBodySym x = true := by
        intro x hx
        simp only [tmInitCfgWord_eq, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨_, _, rfl⟩ <;> rfl
      have hs' : tmInitCfgWord (Λ := Λ) l ++ TMSym.sep :: s =
          B₀ ++ TMSym.sep :: ((rest.flatMap fun E ↦ E ++ [TMSym.sep]) ++ [TMSym.mid] ++
            (tmJoinSep Ds).reverse) :=
        by simpa [List.append_assoc] using hs
      exact (tmSplit_body_sep hinitBody (hBbody B₀ (by simp)) hs').1.symm
  have hBranch1 : ∀ i (hiB : i < Bs.length) (hiD : i < Ds.length),
      (∀ j (_ : j < i), Ds[j]'(by omega) = tmCfgSeq M l (j + 1)) →
      Bs[i]'hiB = tmCfgSeq M l i →
      Ds[i]'hiD ≠ tmStepWord M (Bs[i]'hiB) →
      i ≤ T →
      dnregWord (tm0SemCFG M l) (tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse) ≤ L0 := by
    intro i hiB hiD hDprev hBi hDne hiT
    have hBs_split : Bs = Bs.take i ++ Bs[i]'hiB :: Bs.drop (i + 1) := by
      rw [List.cons_getElem_drop_succ (h := hiB), List.take_append_drop]
    have hDs_split : Ds = Ds.take i ++ Ds[i]'hiD :: Ds.drop (i + 1) := by
      rw [List.cons_getElem_drop_succ (h := hiD), List.take_append_drop]
    have hskip := tmCfgDeriv_skipBlocks M l .skipStep .skipStepL .skipStepR
      (mem_tm0SemCFG_step M l (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons]
        left; left; left; left; left; left; left; rfl))
      (fun x hx ↦ mem_tm0SemCFG_step M l (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_map, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and]
        left; left; left; left; left; right; exact ⟨x, hx, rfl⟩))
      (mem_tm0SemCFG_step M l (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons]
        left; left; left; left; left; left; right; right; left; rfl))
      (fun y hy ↦ mem_tm0SemCFG_step M l (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_map, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and]
        left; left; left; left; right; exact ⟨y, hy, rfl⟩))
      (mem_tm0SemCFG_step M l (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons]
        left; left; left; left; left; left; right; right; right; left; rfl))
      (Bs.take i) (Ds.take i) (by simp; omega)
      (fun B hB ↦ hBbody B (List.mem_of_mem_take hB))
      (fun D hD ↦ (hDval D (List.mem_of_mem_take hD)).2)
    have hBi_ne : Bs[i]'hiB ≠ [] := by
      rcases hBval (Bs[i]'hiB) (List.getElem_mem hiB) with ⟨L, R, q, a, heq, _⟩
      rw [heq]; simp
    have hDi_val := hDval (Ds[i]'hiD) (List.getElem_mem hiD)
    let midW := (Bs.drop (i + 1)).flatMap (fun B ↦ B ++ [TMSym.sep]) ++ [TMSym.mid] ++
      ((Ds.drop (i + 1)).flatMap fun D ↦ D ++ [TMSym.sep]).reverse
    rcases tmCfgDeriv_cmpStart_of_ne M l hBi_ne hDi_val.1
      (hBbody _ (List.getElem_mem hiB)) hDi_val.2 hDne midW with ⟨k, hk, hcmp⟩
    have hr_start := mem_tm0SemCFG_base M l (A := .inl .start)
      (rhs := [.nonterminal (.inl .skipStep)]) (by
        simp only [tmConstRulesBase_eq, List.mem_append, List.mem_cons]
        left; left; right; left; rfl)
    have hr_cmp := mem_tm0SemCFG_step M l (A := .inl .skipStep)
      (rhs := [.terminal .sep, .nonterminal (.inl .cmpStart), .terminal .sep]) (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons]
        left; left; left; left; left; left; right; left; rfl)
    have hnr_cmp := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
      (.inl .skipStep) (.inl .cmpStart) [TMSym.sep] .sep
    have hstep_cmp := tmNonregStep hr_cmp hnr_cmp
      ((hcmp.append_left [.terminal .sep]).append_right [.terminal .sep])
    have hfull := tmRegStep hr_start ((isRegularRule_iff _).mpr (Or.inr ⟨[], .inl .skipStep, rfl⟩))
      (hskip.trans ((hstep_cmp.append_left _).append_right _))
    have hw_eq : (Bs.take i).flatMap (fun B ↦ TMSym.sep :: B) ++
        [TMSym.sep] ++ (Bs[i]'hiB ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++
          (Ds[i]'hiD).reverse) ++ [TMSym.sep] ++
        ((Ds.take i).flatMap fun D ↦ TMSym.sep :: D).reverse =
        tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse := by
      conv_rhs => rw [hBs_split, hDs_split, tmJoinSep_append, tmJoinSep_append, tmJoinSep_cons,
        tmJoinSep_cons, tmJoinSep_eq_sep_cons (Bs.drop (i + 1)), List.reverse_append,
        List.reverse_append, List.reverse_cons, tmJoinSep_reverse_eq_append_sep (Ds.drop (i + 1))]
      simp [midW, List.append_assoc]
    have hfull' : CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .start)]
        ((tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse).map .terminal)
        (((Ds.take i).flatMap fun D ↦ TMSym.sep :: D).length + (k + 1)) := by
      simpa [← hw_eq, List.map_append, List.append_assoc] using hfull
    refine le_trans (dnregWord_le_of_deriv _ hfull') ?_
    have hlen_take : ((Ds.take i).flatMap fun D ↦ TMSym.sep :: D).length =
        ((List.range i).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1).sum := by
      have h1 : (Ds.take i).map (fun D ↦ D.length + 1) =
          (List.range i).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1 := by
        apply List.ext_getElem (by simp; omega)
        intro j hj₁ hj₂
        simp only [List.getElem_map, List.getElem_take, List.getElem_range]
        rw [hDprev j (by simpa using hj₂)]
      rw [List.length_flatMap, ← h1]; rfl
    have hsw : (tmStepWord M (Bs[i]'hiB)).length = (tmCfgSeq M l (i + 1)).length := by
      rw [hBi]; rfl
    have htot : ((List.range i).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1).sum +
        ((tmCfgSeq M l (i + 1)).length + 1) =
        ((List.range (i + 1)).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1).sum := by
      rw [List.range_succ, List.map_append, List.sum_append]; simp
    have hle := hsum_le (i + 1) (by omega)
    omega
  have hBranch2 : ∀ i (hiB : i + 1 < Bs.length) (hiD : i < Ds.length),
      (∀ j (_ : j ≤ i), Ds[j]'(by omega) = tmCfgSeq M l (j + 1)) →
      Bs[i + 1]'hiB ≠ Ds[i]'hiD →
      i ≤ T →
      dnregWord (tm0SemCFG M l) (tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse) ≤ L0 := by
    intro i hiB hiD hDprev hBne hiT
    cases Bs with
    | nil => exact absurd rfl hBs_ne
    | cons B₀ Bs' =>
      have hiB' : i < Bs'.length := by simpa using hiB
      have hBs'_split : Bs' = Bs'.take i ++ Bs'[i]'hiB' :: Bs'.drop (i + 1) := by
        rw [List.cons_getElem_drop_succ (h := hiB'), List.take_append_drop]
      have hDs_split : Ds = Ds.take i ++ Ds[i]'hiD :: Ds.drop (i + 1) := by
        rw [List.cons_getElem_drop_succ (h := hiD), List.take_append_drop]
      have hskip0 := tmCfgDeriv_skipL M l .skipCopy0L .skipCopy
        (fun x hx ↦ mem_tm0SemCFG_copy M l (by
          simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_map, List.mem_filter,
            Finset.mem_toList, Finset.mem_univ, true_and]
          left; left; left; left; left; right; exact ⟨x, hx, rfl⟩))
        (mem_tm0SemCFG_copy M l (by
          simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons]
          left; left; left; left; left; left; right; left; rfl))
        B₀ (hBbody B₀ (by simp))
      have hskip := tmCfgDeriv_skipBlocks M l .skipCopy .skipCopyL .skipCopyR
        (mem_tm0SemCFG_copy M l (by
          simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons]
          left; left; left; left; left; left; right; right; left; rfl))
        (fun x hx ↦ mem_tm0SemCFG_copy M l (by
          simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_map, List.mem_filter,
            Finset.mem_toList, Finset.mem_univ, true_and]
          left; left; left; left; right; exact ⟨x, hx, rfl⟩))
        (mem_tm0SemCFG_copy M l (by
          simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons]
          left; left; left; left; left; left; right; right; right; right; left; rfl))
        (fun y hy ↦ mem_tm0SemCFG_copy M l (by
          simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_map, List.mem_filter,
            Finset.mem_toList, Finset.mem_univ, true_and]
          left; left; left; right; exact ⟨y, hy, rfl⟩))
        (mem_tm0SemCFG_copy M l (by
          simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons]
          left; left; left; left; left; left; right; right; right; right; right; left; rfl))
        (Bs'.take i) (Ds.take i) (by simp; omega)
        (fun B hB ↦ hBbody B (by simp [List.mem_of_mem_take hB]))
        (fun D hD ↦ (hDval D (List.mem_of_mem_take hD)).2)
      let midW := (Bs'.drop (i + 1)).flatMap (fun B ↦ B ++ [TMSym.sep]) ++ [TMSym.mid] ++
        ((Ds.drop (i + 1)).flatMap fun D ↦ D ++ [TMSym.sep]).reverse
      rcases tmCfgDeriv_eqCmp_of_ne M l
        (hBbody (Bs'[i]'hiB') (List.mem_cons_of_mem _ (List.getElem_mem hiB')))
        (hDval _ (List.getElem_mem hiD)).2 (by simpa using hBne) midW with ⟨k, hk, heqC⟩
      have hr_start := mem_tm0SemCFG_base M l (A := .inl .start)
        (rhs := [.nonterminal (.inl .skipCopy0)]) (by
          simp only [tmConstRulesBase_eq, List.mem_append, List.mem_cons]
          left; left; right; right; left; rfl)
      have hr_sep0 := mem_tm0SemCFG_copy M l (A := .inl .skipCopy0)
        (rhs := [.terminal .sep, .nonterminal (.inl .skipCopy0L)]) (by
          simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons]
          left; left; left; left; left; left; left; rfl)
      have hr_eq := mem_tm0SemCFG_copy M l (A := .inl .skipCopy)
        (rhs := [.terminal .sep, .nonterminal (.inl .eqCmp), .terminal .sep]) (by
          simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons]
          left; left; left; left; left; left; right; right; right; left; rfl)
      have hnr_eq := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
        (.inl .skipCopy) (.inl .eqCmp) [TMSym.sep] .sep
      have hstep_eq := tmNonregStep hr_eq hnr_eq
        ((heqC.append_left [.terminal .sep]).append_right [.terminal .sep])
      have hfull := tmRegStep hr_start
        ((isRegularRule_iff _).mpr (Or.inr ⟨[], .inl .skipCopy0, rfl⟩))
        (tmRegStep hr_sep0 ((isRegularRule_iff _).mpr (Or.inr ⟨[TMSym.sep], .inl .skipCopy0L, rfl⟩))
          ((hskip0.trans ((hskip.trans ((hstep_eq.append_left _).append_right _)).append_left
            _)).append_left [.terminal .sep]))
      have hw_eq : [TMSym.sep] ++ B₀ ++ (Bs'.take i).flatMap (fun B ↦ TMSym.sep :: B) ++
          [TMSym.sep] ++ (Bs'[i]'hiB' ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++
            (Ds[i]'hiD).reverse) ++ [TMSym.sep] ++
          ((Ds.take i).flatMap fun D ↦ TMSym.sep :: D).reverse =
          tmJoinSep (B₀ :: Bs') ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse := by
        conv_rhs => rw [tmJoinSep_cons, hBs'_split, hDs_split, tmJoinSep_append, tmJoinSep_append,
          tmJoinSep_cons, tmJoinSep_cons, tmJoinSep_eq_sep_cons (Bs'.drop (i + 1)),
          List.reverse_append, List.reverse_append, List.reverse_cons,
          tmJoinSep_reverse_eq_append_sep (Ds.drop (i + 1))]
        simp [midW, List.append_assoc]
      have hfull' : CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .start)]
          ((tmJoinSep (B₀ :: Bs') ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse).map .terminal)
          (0 + (((Ds.take i).flatMap fun D ↦ TMSym.sep :: D).length + (k + 1))) := by
        simpa [← hw_eq, List.map_append, List.append_assoc] using hfull
      refine le_trans (dnregWord_le_of_deriv _ hfull') ?_
      have hlen_take : ((Ds.take i).flatMap fun D ↦ TMSym.sep :: D).length =
          ((List.range i).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1).sum := by
        have h1 : (Ds.take i).map (fun D ↦ D.length + 1) =
            (List.range i).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1 := by
          apply List.ext_getElem (by simp; omega)
          intro j hj₁ hj₂
          simp only [List.getElem_map, List.getElem_take, List.getElem_range]
          rw [hDprev j (by simp at hj₂; omega)]
        rw [List.length_flatMap, ← h1]; rfl
      have hDi_eq : (Ds[i]'hiD).length = (tmCfgSeq M l (i + 1)).length := by
        rw [hDprev i le_rfl]
      have htot : ((List.range i).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1).sum +
          ((tmCfgSeq M l (i + 1)).length + 1) =
          ((List.range (i + 1)).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1).sum := by
        rw [List.range_succ, List.map_append, List.sum_append]; simp
      have hle := hsum_le (i + 1) (by omega)
      omega
  have hBranch3 : ∀ (r : ℕ) (hr : r = min Bs.length Ds.length), Bs.length ≠ Ds.length →
      (∀ j (_ : j < r), Ds[j]'(by omega) = tmCfgSeq M l (j + 1)) → r ≤ T + 1 →
      dnregWord (tm0SemCFG M l) (tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse) ≤ L0 := by
    intro r hr hneLen hDprev hrT
    have hskip := tmCfgDeriv_skipBlocks M l .skipCount .skipCountL .skipCountR
      (mem_tm0SemCFG_count M l (by
        simp only [tmConstRulesCount_eq, List.mem_append, List.mem_cons]
        left; left; left; left; left; rfl))
      (fun x hx ↦ mem_tm0SemCFG_count M l (by
        simp only [tmConstRulesCount_eq, List.mem_append, List.mem_map, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and]
        left; left; left; right; exact ⟨x, hx, rfl⟩))
      (mem_tm0SemCFG_count M l (by
        simp only [tmConstRulesCount_eq, List.mem_append, List.mem_cons]
        left; left; left; left; right; right; left; rfl))
      (fun y hy ↦ mem_tm0SemCFG_count M l (by
        simp only [tmConstRulesCount_eq, List.mem_append, List.mem_map, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and]
        left; left; right; exact ⟨y, hy, rfl⟩))
      (mem_tm0SemCFG_count M l (by
        simp only [tmConstRulesCount_eq, List.mem_append, List.mem_cons]
        left; left; left; left; right; right; right; left; rfl))
      (Bs.take r) (Ds.take r) (by simp; omega)
      (fun B hB ↦ hBbody B (List.mem_of_mem_take hB))
      (fun D hD ↦ (hDval D (List.mem_of_mem_take hD)).2)
    have hr_start := mem_tm0SemCFG_base M l (A := .inl .start)
      (rhs := [.nonterminal (.inl .skipCount)]) (by
        simp only [tmConstRulesBase_eq, List.mem_append, List.mem_cons]
        left; left; right; right; right; left; rfl)
    have hr_chk := mem_tm0SemCFG_count M l (A := .inl .skipCount)
      (rhs := [.terminal .sep, .nonterminal (.inl .countCheck), .terminal .sep]) (by
        simp only [tmConstRulesCount_eq, List.mem_append, List.mem_cons]
        left; left; left; left; right; left; rfl)
    have hnr_chk := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
      (.inl .skipCount) (.inl .countCheck) [TMSym.sep] .sep
    have hBs_split : Bs = Bs.take r ++ Bs.drop r := (List.take_append_drop r Bs).symm
    have hDs_split : Ds = Ds.take r ++ Ds.drop r := (List.take_append_drop r Ds).symm
    have hlen_take : ((Ds.take r).flatMap fun D ↦ TMSym.sep :: D).length =
        ((List.range r).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1).sum := by
      have h1 : (Ds.take r).map (fun D ↦ D.length + 1) =
          (List.range r).map fun j ↦ (tmCfgSeq M l (j + 1)).length + 1 := by
        apply List.ext_getElem (by simp; omega)
        intro j hj₁ hj₂
        simp only [List.getElem_map, List.getElem_take, List.getElem_range]
        rw [hDprev j (by simpa using hj₂)]
      rw [List.length_flatMap, ← h1]; rfl
    rcases lt_or_gt_of_ne hneLen with hlt | hgt
    · have hBdrop : Bs.drop r = [] := List.drop_eq_nil_of_le (by omega)
      have hDr_lt : r < Ds.length := by omega
      have hDdrop : Ds.drop r = Ds[r]'hDr_lt :: Ds.drop (r + 1) :=
        (List.cons_getElem_drop_succ (h := hDr_lt)).symm
      have hDr_val := hDval (Ds[r]'hDr_lt) (List.getElem_mem hDr_lt)
      cases hDr_eq : Ds[r]'hDr_lt with
      | nil => exact absurd hDr_eq hDr_val.1
      | cons y ys =>
        have hy : tmIsBodySym y = true := hDr_val.2 y (by simp [hDr_eq])
        have hr_cc := mem_tm0SemCFG_count M l (A := .inl .countCheck)
          (rhs := [.terminal .mid, .nonterminal (.inl .univ), .terminal y]) (by
          simp only [tmConstRulesCount_eq, List.mem_append, List.mem_map, List.mem_filter,
            Finset.mem_toList, Finset.mem_univ, true_and]
          left; right; exact ⟨y, hy, rfl⟩)
        have hnr_cc := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
          (.inl .countCheck) (.inl .univ) [TMSym.mid] y
        let midW := (tmJoinSep (Ds.drop (r + 1))).reverse ++ ys.reverse
        have hcc := tmNonregStep hr_cc hnr_cc
          (((tmCfgDeriv_univ M l midW).append_left [.terminal .mid]).append_right [.terminal y])
        have hstep_chk := tmNonregStep hr_chk hnr_chk
          ((hcc.append_left [.terminal .sep]).append_right [.terminal .sep])
        have hfull := tmRegStep hr_start
          ((isRegularRule_iff _).mpr (Or.inr ⟨[], .inl .skipCount, rfl⟩))
          (hskip.trans ((hstep_chk.append_left _).append_right _))
        have hw_eq : (Bs.take r).flatMap (fun B ↦ TMSym.sep :: B) ++
            [TMSym.sep] ++ ([TMSym.mid] ++ midW ++ [y]) ++ [TMSym.sep] ++
            ((Ds.take r).flatMap fun D ↦ TMSym.sep :: D).reverse =
            tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse := by
          conv_rhs => rw [hBs_split, hDs_split, hBdrop, hDdrop, hDr_eq, tmJoinSep_append,
            tmJoinSep_append, tmJoinSep_cons]
          simp [tmJoinSep_nil, midW, List.reverse_append, List.reverse_cons, List.append_assoc]
        have hfull' : CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .start)]
            ((tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse).map .terminal)
            (((Ds.take r).flatMap fun D ↦ TMSym.sep :: D).length + 2) := by
          simpa [← hw_eq, List.map_append, List.append_assoc] using hfull
        refine le_trans (dnregWord_le_of_deriv _ hfull') ?_
        have hle := hsum_le r hrT
        omega
    · have hDdrop : Ds.drop r = [] := List.drop_eq_nil_of_le (by omega)
      have hBr_lt : r < Bs.length := by omega
      have hBdrop : Bs.drop r = Bs[r]'hBr_lt :: Bs.drop (r + 1) :=
        (List.cons_getElem_drop_succ (h := hBr_lt)).symm
      have hBr_ne : Bs[r]'hBr_lt ≠ [] := by
        rcases hBval (Bs[r]'hBr_lt) (List.getElem_mem hBr_lt) with ⟨L, R, q, a, heq, _⟩
        rw [heq]; simp
      cases hBr_eq : Bs[r]'hBr_lt with
      | nil => exact absurd hBr_eq hBr_ne
      | cons x xs =>
        have hx : tmIsBodySym x = true := hBbody _ (List.getElem_mem hBr_lt) x (by simp [hBr_eq])
        have hr_cc := mem_tm0SemCFG_count M l (A := .inl .countCheck)
          (rhs := [.terminal x, .nonterminal (.inl .univ), .terminal .mid]) (by
          simp only [tmConstRulesCount_eq, List.mem_append, List.mem_map, List.mem_filter,
            Finset.mem_toList, Finset.mem_univ, true_and]
          right; exact ⟨x, hx, rfl⟩)
        have hnr_cc := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
          (.inl .countCheck) (.inl .univ) [x] .mid
        let midW := xs ++ tmJoinSep (Bs.drop (r + 1))
        have hcc := tmNonregStep hr_cc hnr_cc
          (((tmCfgDeriv_univ M l midW).append_left [.terminal x]).append_right [.terminal .mid])
        have hstep_chk := tmNonregStep hr_chk hnr_chk
          ((hcc.append_left [.terminal .sep]).append_right [.terminal .sep])
        have hfull := tmRegStep hr_start
          ((isRegularRule_iff _).mpr (Or.inr ⟨[], .inl .skipCount, rfl⟩))
          (hskip.trans ((hstep_chk.append_left _).append_right _))
        have hw_eq : (Bs.take r).flatMap (fun B ↦ TMSym.sep :: B) ++
            [TMSym.sep] ++ ([x] ++ midW ++ [TMSym.mid]) ++ [TMSym.sep] ++
            ((Ds.take r).flatMap fun D ↦ TMSym.sep :: D).reverse =
            tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse := by
          conv_rhs => rw [hBs_split, hDs_split, hBdrop, hDdrop, hBr_eq, tmJoinSep_append,
            tmJoinSep_append, tmJoinSep_cons]
          simp [tmJoinSep_nil, midW, List.reverse_append, List.append_assoc]
        have hfull' : CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .start)]
            ((tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse).map .terminal)
            (((Ds.take r).flatMap fun D ↦ TMSym.sep :: D).length + 2) := by
          simpa [← hw_eq, List.map_append, List.append_assoc] using hfull
        refine le_trans (dnregWord_le_of_deriv _ hfull') ?_
        have hle := hsum_le r hrT
        omega
  by_cases hT0 : T = 0
  · exfalso
    have h0 := hBval (Bs[0]'(List.length_pos_of_ne_nil hBs_ne)) (List.getElem_mem _)
    rw [hB0, ← hT0] at h0
    exact hT_bad h0
  have hwalk : ∀ k m, T - m = k → m ≤ T →
      (∀ j < m, (hjB : j < Bs.length) → Bs[j]'hjB = tmCfgSeq M l j) →
      (∀ j < m, (hjD : j < Ds.length) → Ds[j]'hjD = tmCfgSeq M l (j + 1)) →
      m ≤ Bs.length → m ≤ Ds.length →
      dnregWord (tm0SemCFG M l) (tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse) ≤ L0 ∨
      (∀ j < T, ∃ (hjB : j < Bs.length) (hjD : j < Ds.length),
        Bs[j]'hjB = tmCfgSeq M l j ∧ Ds[j]'hjD = tmCfgSeq M l (j + 1)) ∧
      T ≤ Bs.length ∧ T ≤ Ds.length := by
    intro k
    induction k with
    | zero =>
      intro m hkm hmT hBm hDm hmB hmD
      have hmEq : m = T := by omega
      subst hmEq
      exact Or.inr ⟨fun j hj ↦ ⟨by omega, by omega, hBm j hj _, hDm j hj _⟩, hmB, hmD⟩
    | succ k ihk =>
      intro m hkm hmT hBm hDm hmB hmD
      by_cases hmB_eq : m = Bs.length
      · by_cases hmD_eq : m = Ds.length
        · exfalso
          rcases derives_iff_exists_cfgDeriv.mp hwG with ⟨kG, hdG⟩
          rcases tm0SemCFG_deriv_sound M l hBs_ne hDs_ne hBval hDval hB0 hdG with
            ⟨i, hiB, hiD, hne, _⟩ | ⟨i, hiB, hiD, hne⟩ | hneLen
          · rw [hBm i (by omega) hiB, hDm i (by omega) hiD] at hne
            exact hne rfl
          · rw [hBm (i + 1) (by omega) hiB, hDm i (by omega) hiD] at hne
            exact hne rfl
          · exact hneLen (by omega)
        · exact Or.inl (hBranch3 m (by omega) (by omega) (fun j hj ↦ hDm j hj _) (by omega))
      · have hmB_lt : m < Bs.length := by omega
        by_cases hBmeq : Bs[m]'hmB_lt = tmCfgSeq M l m
        · by_cases hmD_eq : m = Ds.length
          · exact Or.inl (hBranch3 m (by omega) (by omega) (fun j hj ↦ hDm j hj _) (by omega))
          · have hmD_lt : m < Ds.length := by omega
            by_cases hDmeq : Ds[m]'hmD_lt = tmCfgSeq M l (m + 1)
            · exact ihk (m + 1) (by omega) (by omega)
                (fun j hj hjB ↦ by
                  by_cases hjm : j < m
                  · exact hBm j hjm hjB
                  · have : j = m := by omega
                    subst this; exact hBmeq)
                (fun j hj hjD ↦ by
                  by_cases hjm : j < m
                  · exact hDm j hjm hjD
                  · have : j = m := by omega
                    subst this; exact hDmeq)
                (by omega) (by omega)
            · exact Or.inl (hBranch1 m hmB_lt hmD_lt (fun j hj ↦ hDm j hj _) hBmeq
                (by simpa [tmCfgSeq_succ, hBmeq] using hDmeq) (by omega))
        · have hmpos : 0 < m := by
            by_contra h0; push Not at h0
            have hm0 : m = 0 := by omega
            subst hm0; exact hBmeq hB0
          have hDm1 : m - 1 < Ds.length := by omega
          have hBmeq' : Bs[m - 1 + 1]'(by omega) ≠ Ds[m - 1]'hDm1 := by
            rw [hDm (m - 1) (by omega) hDm1]
            simpa [Nat.sub_add_cancel hmpos] using hBmeq
          exact Or.inl (hBranch2 (m - 1) (by omega) hDm1
            (fun j hj ↦ hDm j (by omega) _) hBmeq' (by omega))
  rcases hwalk T 0 (by omega) (Nat.zero_le _) (fun _ h ↦ by omega) (fun _ h ↦ by omega)
      (Nat.zero_le _) (Nat.zero_le _) with hle | ⟨hall, hTB, hTD⟩
  · exact hle
  · by_cases hTB_eq : T = Bs.length
    · by_cases hTD_eq : T = Ds.length
      · exfalso
        rcases derives_iff_exists_cfgDeriv.mp hwG with ⟨kG, hdG⟩
        rcases tm0SemCFG_deriv_sound M l hBs_ne hDs_ne hBval hDval hB0 hdG with
          ⟨i, hiB, hiD, hne, _⟩ | ⟨i, hiB, hiD, hne⟩ | hneLen
        · rcases hall i (by omega) with ⟨_, _, hBi, hDi⟩
          rw [hBi, hDi] at hne; exact hne rfl
        · rcases hall (i + 1) (by omega) with ⟨_, _, hBi1, _⟩
          rcases hall i (by omega) with ⟨_, _, _, hDi⟩
          rw [hBi1, hDi] at hne; exact hne rfl
        · exact hneLen (by omega)
      · exact hBranch3 T (by omega) (by omega)
          (fun j hj ↦ (hall j hj).choose_spec.choose_spec.2) (by omega)
    · have hTB_lt : T < Bs.length := by omega
      have hBneT : Bs[T]'hTB_lt ≠ tmCfgSeq M l T := fun heq ↦
        hT_bad (heq ▸ hBval _ (List.getElem_mem hTB_lt))
      have hTm1 : T - 1 < Ds.length := by omega
      have hBne' : Bs[(T - 1) + 1]'(by omega) ≠ Ds[T - 1]'hTm1 := by
        have hDm1 := (hall (T - 1) (by omega)).choose_spec.choose_spec.2
        rw [hDm1]
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hT0)] using hBneT
      exact hBranch2 (T - 1) (by omega) hTm1
        (fun j hj ↦ (hall j (by omega)).choose_spec.choose_spec.2) hBne' (by omega)

private def flipBodySym : TMSym Γ Λ → TMSym Γ Λ
  | .tape _ => .head default default
  | .head _ _ => .tape default
  | s => s

private def corruptBlock : List (TMSym Γ Λ) → List (TMSym Γ Λ)
  | [] => [.tape default]
  | x :: xs => flipBodySym x :: xs

/-- Direction 2 (Non-halting ⇒ `∉ O(1)`): if `M` does not halt on `l`, then
`dnregGrammar (tm0SemCFG M l)` is unbounded. -/
theorem tm0SemCFG_unbounded_of_not_halts (M : TM0.Machine Γ Λ) (l : List Γ)
    (hNH : ¬ TM0.Halts M l) :
    ¬ IsBigO (dnregGrammar (tm0SemCFG M l)) (fun _ ↦ 1) := by
  have hall : ∀ t, TMIsValidNonHaltingBlock M (tmCfgSeq M l t) := by
    intro t; by_contra hnt
    exact hNH ((tm0_halts_iff_exists_halting_cfgSeq M l).mpr ⟨t, hnt⟩)
  have hbody : ∀ t, (tmCfgSeq M l t) ≠ [] ∧ ∀ x ∈ tmCfgSeq M l t, tmIsBodySym x = true := by
    intro t
    rcases hall t with ⟨L, R, q, a, heq, _⟩
    rw [heq]
    refine ⟨by simp, fun x hx ↦ ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;> rfl
  rw [isBigO_iff]
  rintro ⟨c, hc, n₀, hn₀, hle⟩
  let N := max c n₀ + 1
  let Bs : List (List (TMSym Γ Λ)) := (List.range (N + 1)).map (tmCfgSeq M l)
  let Ds : List (List (TMSym Γ Λ)) :=
    (List.range N).map (fun j ↦ tmCfgSeq M l (j + 1)) ++ [corruptBlock (tmCfgSeq M l (N + 1))]
  have hBs_len : Bs.length = N + 1 := by simp [Bs]
  have hDs_len : Ds.length = N + 1 := by simp [Ds]
  have hBs_ne : Bs ≠ [] := by simp [Bs]
  have hDs_ne : Ds ≠ [] := by simp [Ds]
  have hBs_get : ∀ j (hj : j < Bs.length), Bs[j]'hj = tmCfgSeq M l j := by
    intro j hj; simp [Bs]
  have hDs_get_lt : ∀ j (hj : j < N), Ds[j]'(by omega) = tmCfgSeq M l (j + 1) := by
    intro j hj; dsimp only [Ds]; rw [List.getElem_append_left (by simp; omega)]; simp
  have hDs_get_N : Ds[N]'(by omega) = corruptBlock (tmCfgSeq M l (N + 1)) := by
    dsimp only [Ds]; rw [List.getElem_append_right (by simp)]; simp
  have hcorrupt_ne : corruptBlock (tmCfgSeq M l (N + 1)) ≠ tmCfgSeq M l (N + 1) := by
    cases hC : tmCfgSeq M l (N + 1) with
    | nil => exact absurd hC (hbody (N + 1)).1
    | cons x xs =>
      simp only [corruptBlock, ne_eq, List.cons.injEq, not_and]
      intro hx _
      have hxb := (hbody (N + 1)).2 x (by simp [hC])
      cases x with
      | tape _ => simp [flipBodySym] at hx
      | head _ _ => simp [flipBodySym] at hx
      | sep | mid => simp at hxb
  have hcorrupt_body : corruptBlock (tmCfgSeq M l (N + 1)) ≠ [] ∧
      ∀ y ∈ corruptBlock (tmCfgSeq M l (N + 1)), tmIsBodySym y = true := by
    cases hC : tmCfgSeq M l (N + 1) with
    | nil => exact absurd hC (hbody (N + 1)).1
    | cons x xs =>
      refine ⟨by simp [corruptBlock], fun y hy ↦ ?_⟩
      simp only [corruptBlock, List.mem_cons] at hy
      rcases hy with rfl | hy
      · have hxb := (hbody (N + 1)).2 x (by simp [hC])
        cases x <;> simp at hxb <;> rfl
      · exact (hbody (N + 1)).2 y (by simp [hC, hy])
  have hBval : ∀ B ∈ Bs, TMIsValidNonHaltingBlock M B := by
    intro B hB
    simp only [Bs, List.mem_map, List.mem_range] at hB
    rcases hB with ⟨j, _, rfl⟩; exact hall j
  have hDval : ∀ D ∈ Ds, D ≠ [] ∧ ∀ y ∈ D, tmIsBodySym y = true := by
    intro D hD
    simp only [Ds, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hD
    rcases hD with ⟨j, _, rfl⟩ | rfl
    · exact hbody (j + 1)
    · exact hcorrupt_body
  let w := tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse
  have hw_mem : w ∈ (tm0SemCFG M l).language := by
    have hBs_split : Bs = Bs.take N ++ Bs[N]'(by omega) :: Bs.drop (N + 1) := by
      rw [List.cons_getElem_drop_succ (h := by omega), List.take_append_drop]
    have hDs_split : Ds = Ds.take N ++ Ds[N]'(by omega) :: Ds.drop (N + 1) := by
      rw [List.cons_getElem_drop_succ (h := by omega), List.take_append_drop]
    have hskip := tmCfgDeriv_skipBlocks M l .skipStep .skipStepL .skipStepR
      (mem_tm0SemCFG_step M l (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons]
        left; left; left; left; left; left; left; rfl))
      (fun x hx ↦ mem_tm0SemCFG_step M l (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_map, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and]
        left; left; left; left; left; right; exact ⟨x, hx, rfl⟩))
      (mem_tm0SemCFG_step M l (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons]
        left; left; left; left; left; left; right; right; left; rfl))
      (fun y hy ↦ mem_tm0SemCFG_step M l (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_map, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and]
        left; left; left; left; right; exact ⟨y, hy, rfl⟩))
      (mem_tm0SemCFG_step M l (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons]
        left; left; left; left; left; left; right; right; right; left; rfl))
      (Bs.take N) (Ds.take N) (by simp [hBs_len, hDs_len])
      (fun B hB ↦ by
        rcases List.mem_map.mp (List.mem_of_mem_take hB) with ⟨j, _, rfl⟩; exact (hbody j).2)
      (fun D hD ↦ (hDval D (List.mem_of_mem_take hD)).2)
    let midW := (Bs.drop (N + 1)).flatMap (fun B ↦ B ++ [TMSym.sep]) ++ [TMSym.mid] ++
      ((Ds.drop (N + 1)).flatMap fun D ↦ D ++ [TMSym.sep]).reverse
    have hneN : Ds[N]'(by omega) ≠ tmStepWord M (Bs[N]'(by omega)) := by
      rw [hDs_get_N, hBs_get N (by omega)]; exact hcorrupt_ne
    rcases tmCfgDeriv_cmpStart_of_ne M l (by rw [hBs_get N (by omega)]; exact (hbody N).1)
      (hDval _ (List.getElem_mem (by omega))).1
      (by rw [hBs_get N (by omega)]; exact (hbody N).2)
      (hDval _ (List.getElem_mem (by omega))).2 hneN midW with ⟨k, _, hcmp⟩
    have hr_start := mem_tm0SemCFG_base M l (A := .inl .start)
      (rhs := [.nonterminal (.inl .skipStep)]) (by
        simp only [tmConstRulesBase_eq, List.mem_append, List.mem_cons]
        left; left; right; left; rfl)
    have hr_cmp := mem_tm0SemCFG_step M l (A := .inl .skipStep)
      (rhs := [.terminal .sep, .nonterminal (.inl .cmpStart), .terminal .sep]) (by
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons]
        left; left; left; left; left; left; right; left; rfl)
    have hnr_cmp := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
      (.inl .skipStep) (.inl .cmpStart) [TMSym.sep] .sep
    have hstep_cmp := tmNonregStep hr_cmp hnr_cmp
      ((hcmp.append_left [.terminal .sep]).append_right [.terminal .sep])
    have hfull := tmRegStep hr_start ((isRegularRule_iff _).mpr (Or.inr ⟨[], .inl .skipStep, rfl⟩))
      (hskip.trans ((hstep_cmp.append_left _).append_right _))
    have hw_eq : (Bs.take N).flatMap (fun B ↦ TMSym.sep :: B) ++
        [TMSym.sep] ++ (Bs[N]'(by omega) ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++
          (Ds[N]'(by omega)).reverse) ++
        [TMSym.sep] ++ ((Ds.take N).flatMap fun D ↦ TMSym.sep :: D).reverse = w := by
      dsimp only [w]
      conv_rhs => rw [hBs_split, hDs_split, tmJoinSep_append, tmJoinSep_append, tmJoinSep_cons,
        tmJoinSep_cons, tmJoinSep_eq_sep_cons (Bs.drop (N + 1)), List.reverse_append,
        List.reverse_append, List.reverse_cons, tmJoinSep_reverse_eq_append_sep (Ds.drop (N + 1))]
      simp [midW, List.append_assoc]
    exact derives_iff_exists_cfgDeriv.mpr ⟨_, by
      change CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .start)] (w.map .terminal) _
      simpa [← hw_eq, List.map_append, List.append_assoc] using hfull⟩
  have hge : N ≤ dnregWord (tm0SemCFG M l) w := by
    have hd := exists_deriv_dnregWord (tm0SemCFG M l) hw_mem
    rcases tm0SemCFG_deriv_sound M l hBs_ne hDs_ne hBval hDval (by simp [Bs, tmCfgSeq_zero]) hd with
      ⟨i, hiB, hiD, hne, hcost⟩ | ⟨i, hiB, hiD, hne⟩ | hneLen
    · have hiEq : i = N := by
        by_contra hneN
        have hilt : i < N := by omega
        rw [hDs_get_lt i hilt, hBs_get i hiB] at hne
        exact hne rfl
      subst hiEq
      have hlen_ge : N ≤ ((Ds.take N).flatMap fun D ↦ TMSym.sep :: D).length := by
        have ht : Ds.take N = (List.range N).map (fun j ↦ tmCfgSeq M l (j + 1)) := by
          dsimp only [Ds]; rw [List.take_left' (by simp)]
        rw [ht, List.length_flatMap]
        simp [Function.comp_def, List.map_map]
      omega
    · have hilt : i < N := by omega
      rw [hBs_get (i + 1) hiB, hDs_get_lt i hilt] at hne
      exact absurd rfl hne
    · exact absurd (by omega) hneLen
  have hw_len_ge : N ≤ w.length := by
    have hjs : ∀ Ls : List (List (TMSym Γ Λ)), Ls.length ≤ (tmJoinSep Ls).length := by
      intro Ls; induction Ls with
      | nil => simp [tmJoinSep_nil]
      | cons B rest ih => simp only [tmJoinSep_cons, List.length_cons, List.length_append]; omega
    have hBs_js := hjs Bs
    simp only [w, List.length_append, List.length_singleton]
    omega
  have hw_ne : w ≠ [] := by intro h; rw [h] at hw_len_ge; simp [N] at hw_len_ge
  have h1 := dnregWord_le_dnregGrammar (tm0SemCFG M l) hw_ne
  have h2 := hle w.length (by dsimp only [N] at hw_len_ge ⊢; omega)
  dsimp only [N] at hge
  omega

end TM0Dichotomy

/-! ### Grammar isomorphism and effective `Primrec` encoding of `M₀'` -/

private def mapSymbol {T₁ T₂ N₁ N₂ : Type*} (fT : T₁ → T₂) (fN : N₁ → N₂) :
    Symbol T₁ N₁ → Symbol T₂ N₂
  | .terminal a => .terminal (fT a)
  | .nonterminal A => .nonterminal (fN A)

private lemma cfgDeriv_map_equiv {T₁ T₂ : Type*} {G₁ : ContextFreeGrammar T₁}
    {G₂ : ContextFreeGrammar T₂} (eT : T₁ ≃ T₂) (eN : G₁.NT ≃ G₂.NT)
    (hrules : ∀ r : ContextFreeRule T₁ G₁.NT,
      r ∈ G₁.rules ↔ ⟨eN r.input, r.output.map (mapSymbol eT eN)⟩ ∈ G₂.rules) :
    ∀ {u v : List (Symbol T₁ G₁.NT)} {k : ℕ},
      CFGDeriv G₁ u v k →
      CFGDeriv G₂ (u.map (mapSymbol eT eN)) (v.map (mapSymbol eT eN)) k := by
  let mapS : Symbol T₁ G₁.NT → Symbol T₂ G₂.NT := mapSymbol eT eN
  have hrew : ∀ {r : ContextFreeRule T₁ G₁.NT} {u v : List (Symbol T₁ G₁.NT)},
      r.Rewrites u v →
      (⟨eN r.input, r.output.map mapS⟩ : ContextFreeRule T₂ G₂.NT).Rewrites
        (u.map mapS) (v.map mapS) := by
    intro r u v h
    induction h with
    | head s =>
      simpa [mapS, mapSymbol] using
        (ContextFreeRule.Rewrites.head (s := s.map mapS)
          (r := (⟨eN r.input, r.output.map mapS⟩ : ContextFreeRule T₂ G₂.NT)))
    | cons s _ ih => exact ContextFreeRule.Rewrites.cons (mapS s) ih
  have hreg : ∀ r : ContextFreeRule T₁ G₁.NT,
      IsRegularRule (⟨eN r.input, r.output.map mapS⟩ : ContextFreeRule T₂ G₂.NT) ↔
      IsRegularRule r := by
    let mapSInv : Symbol T₂ G₂.NT → Symbol T₁ G₁.NT := mapSymbol eT.symm eN.symm
    have hback : ∀ l : List (Symbol T₁ G₁.NT), (l.map mapS).map mapSInv = l := fun l ↦ by
      rw [List.map_map]
      have : mapSInv ∘ mapS = id := funext fun s ↦ by cases s <;> simp [mapS, mapSInv, mapSymbol]
      rw [this, List.map_id]
    intro r
    rw [isRegularRule_iff, isRegularRule_iff]
    dsimp only
    constructor
    · rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
      · left; refine ⟨w.map eT.symm, ?_⟩
        have h := congrArg (List.map mapSInv) hw
        rw [hback] at h; simpa [mapSInv, mapSymbol, List.map_map, Function.comp_def] using h
      · right; refine ⟨w.map eT.symm, eN.symm B, ?_⟩
        have h := congrArg (List.map mapSInv) hw
        rw [hback] at h
        simpa [mapSInv, mapSymbol, List.map_append, List.map_map, Function.comp_def] using h
    · rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
      · left; exact ⟨w.map eT, by rw [hw]; simp [mapS, mapSymbol, List.map_map, Function.comp_def]⟩
      · right; exact ⟨w.map eT, eN B, by
          rw [hw]; simp [mapS, mapSymbol, List.map_append, List.map_map, Function.comp_def]⟩
  intro u v k hd
  induction hd with
  | refl _ => exact CFGDeriv.refl _
  | reg hr hrg hrw _ ih =>
    exact CFGDeriv.reg ((hrules _).mp hr) ((hreg _).mpr hrg) (hrew hrw) ih
  | nonreg hr hnr hrw _ ih =>
    exact CFGDeriv.nonreg ((hrules _).mp hr) (fun h ↦ hnr ((hreg _).mp h)) (hrew hrw) ih

private lemma dnregGrammar_eq_of_equiv {T₁ T₂ : Type*} [Finite T₁] [Finite T₂]
    {G₁ : ContextFreeGrammar T₁} {G₂ : ContextFreeGrammar T₂}
    (eT : T₁ ≃ T₂) (eN : G₁.NT ≃ G₂.NT)
    (hinit : eN G₁.initial = G₂.initial)
    (hrules : ∀ r : ContextFreeRule T₁ G₁.NT,
      r ∈ G₁.rules ↔ ⟨eN r.input, r.output.map (mapSymbol eT eN)⟩ ∈ G₂.rules) :
    dnregGrammar G₁ = dnregGrammar G₂ := by
  let mapS : Symbol T₁ G₁.NT → Symbol T₂ G₂.NT := mapSymbol eT eN
  let mapSInv : Symbol T₂ G₂.NT → Symbol T₁ G₁.NT := mapSymbol eT.symm eN.symm
  have hrulesInv : ∀ r : ContextFreeRule T₂ G₂.NT,
      r ∈ G₂.rules ↔ ⟨eN.symm r.input, r.output.map mapSInv⟩ ∈ G₁.rules := by
    intro r
    have hback : (⟨eN (eN.symm r.input), (r.output.map mapSInv).map mapS⟩ :
        ContextFreeRule T₂ G₂.NT) = r := by
      cases r with | mk lhs rhs =>
      simp only [Equiv.apply_symm_apply, List.map_map, ContextFreeRule.mk.injEq, true_and]
      have hid : mapS ∘ mapSInv = id := by funext s; cases s <;> simp [mapS, mapSInv, mapSymbol]
      rw [hid, List.map_id]
    rw [hrules ⟨eN.symm r.input, r.output.map mapSInv⟩, hback]
  have hderiv : ∀ (w : List T₁) (k : ℕ),
      CFGDeriv G₁ [.nonterminal G₁.initial] (w.map .terminal) k ↔
      CFGDeriv G₂ [.nonterminal G₂.initial] ((w.map eT).map .terminal) k := by
    intro w k
    constructor
    · intro h
      have h' := cfgDeriv_map_equiv eT eN hrules h
      have h1 : ([Symbol.nonterminal G₁.initial] : List (Symbol T₁ G₁.NT)).map (mapSymbol eT eN) =
          [Symbol.nonterminal G₂.initial] := by simp [mapSymbol, hinit]
      have h2 : (w.map Symbol.terminal).map (mapSymbol eT eN) =
          (w.map eT).map Symbol.terminal := by simp [mapSymbol, List.map_map, Function.comp_def]
      rwa [h1, h2] at h'
    · intro h
      have h' := cfgDeriv_map_equiv eT.symm eN.symm hrulesInv h
      have hinvInit : eN.symm G₂.initial = G₁.initial := by rw [← hinit, Equiv.symm_apply_apply]
      have h1 : ([Symbol.nonterminal G₂.initial] : List (Symbol T₂ G₂.NT)).map
          (mapSymbol eT.symm eN.symm) = [Symbol.nonterminal G₁.initial] := by
        simp [mapSymbol, hinvInit]
      have h2 : ((w.map eT).map Symbol.terminal).map (mapSymbol eT.symm eN.symm) =
          w.map Symbol.terminal := by simp [mapSymbol, List.map_map, Function.comp_def]
      rwa [h1, h2] at h'
  have hmem : ∀ w : List T₁, w ∈ G₁.language ↔ w.map eT ∈ G₂.language := fun w ↦ by
    change G₁.Derives _ _ ↔ G₂.Derives _ _
    simp only [derives_iff_exists_cfgDeriv, hderiv]
  have hword : ∀ w : List T₁, dnregWord G₁ w = dnregWord G₂ (w.map eT) := by
    intro w
    by_cases hw : w ∈ G₁.language
    · have hw₂ : w.map eT ∈ G₂.language := (hmem w).mp hw
      apply le_antisymm
      · exact dnregWord_le_of_deriv G₁ ((hderiv w _).mpr (exists_deriv_dnregWord G₂ hw₂))
      · exact dnregWord_le_of_deriv G₂ ((hderiv w _).mp (exists_deriv_dnregWord G₁ hw))
    · rw [dnregWord_eq_zero_of_not_mem _ hw,
        dnregWord_eq_zero_of_not_mem _ (fun h ↦ hw ((hmem w).mpr h))]
  funext n
  apply le_antisymm
  · rw [dnregGrammar_le_iff]
    intro w hlen hne
    rw [hword w]
    have := dnregWord_le_dnregGrammar G₂ (w := w.map eT) (by simpa using hne)
    simpa [hlen] using this
  · rw [dnregGrammar_le_iff]
    intro w hlen hne
    have hwEq : (w.map eT.symm).map eT = w := by simp [List.map_map]
    rw [← hwEq, ← hword (w.map eT.symm)]
    have := dnregWord_le_dnregGrammar G₁ (w := w.map eT.symm) (by simpa using hne)
    simpa [hlen] using this

/-! ### Universal `TM0` reduction to `FinCFG` (`main.tex:235-238`) -/

section UniversalTM0

private abbrev UΓ : Type := TM2to1.Γ' PartrecToTM2.K' fun _ ↦ PartrecToTM2.Γ'
private abbrev UΛ : Type := (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁))

private noncomputable def uSymCard : ℕ := by classical exact Fintype.card (TMSym UΓ UΛ)
private noncomputable def uConstCard : ℕ := by classical exact Fintype.card (TMConstNT UΓ UΛ)
private noncomputable def uSymEquiv : TMSym UΓ UΛ ≃ Fin uSymCard := by
  classical exact Fintype.equivFin _
private noncomputable def uConstEquiv : TMConstNT UΓ UΛ ≃ Fin uConstCard := by
  classical exact Fintype.equivFin _

private lemma uConstCard_pos : 0 < uConstCard := by
  classical
  exact Fintype.card_pos_iff.mpr ⟨(TMConstNT.start : TMConstNT UΓ UΛ)⟩

private noncomputable def uConstRulesRaw : List (ℕ × List (Bool × ℕ)) := by
  classical
  exact (tmConstSemRules TM0.Universal.M₀' 0).map fun r ↦
    let encN : TMSemNT UΓ UΛ 0 → ℕ := fun A ↦ match A with
      | .inl c => (uConstEquiv c).val
      | .inr i => Fin.elim0 i
    let encS : Symbol (TMSym UΓ UΛ) (TMSemNT UΓ UΛ 0) → Bool × ℕ := fun s ↦ match s with
      | .terminal a => (false, (uSymEquiv a).val)
      | .nonterminal A => (true, encN A)
    (encN r.input, r.output.map encS)

private noncomputable def uPrefCodes (n : ℕ) : List ℕ :=
  let l := TM0.Universal.input n
  (uSymEquiv .sep).val ::
    (tmInitCfgWord (Λ := UΛ) l).map (fun s ↦ (uSymEquiv s).val) ++ [(uSymEquiv .sep).val]

private noncomputable def uPrefRulesRaw (pref : List ℕ) : List (ℕ × List (Bool × ℕ)) :=
  ((uConstEquiv .start).val, [(true, uConstCard)]) ::
  (List.range pref.length).flatMap fun i ↦
    (uConstCard + i, []) ::
    (List.range uSymCard).flatMap fun b ↦
      if b ≠ pref.getD i 0 then
        [(uConstCard + i, [(false, b), (true, (uConstEquiv .univ).val)])]
      else if i + 1 < pref.length then
        [(uConstCard + i, [(false, b), (true, uConstCard + (i + 1))])]
      else []

/-- Primitive recursive reduction `ℕ → FinCFG` mapping code index `n` to a linear CFG whose degree
of non-regularity is `O(1)` iff `Turing.TM0.Universal.M₀'` halts on `input n`. -/
noncomputable def tm0LinearCFG (n : ℕ) : FinCFG :=
  let pref := uPrefCodes n
  { numNT := uConstCard + pref.length - 1
    numT := uSymCard
    initial := (uConstEquiv .start).val
    rules := uConstRulesRaw ++ uPrefRulesRaw pref }

private lemma primrec_uPrefCodes : Primrec uPrefCodes := by
  have hhd : Primrec (fun l : List UΓ ↦ (uSymEquiv (.head (default : UΛ) l.headI)).val) :=
    (Primrec.dom_finite (fun a : UΓ ↦ (uSymEquiv (.head (default : UΛ) a)).val)).comp
      Primrec.list_headI
  have htp : Primrec (fun a : UΓ ↦ (uSymEquiv (.tape (Λ := UΛ) a)).val) :=
    Primrec.dom_finite _
  have htl : Primrec (fun l : List UΓ ↦ l.tail.map fun a ↦ (uSymEquiv (.tape (Λ := UΛ) a)).val) :=
    Primrec.list_map Primrec.list_tail (htp.comp Primrec.snd).to₂
  have hbody : Primrec (fun l : List UΓ ↦
      (tmInitCfgWord (Λ := UΛ) l).map fun s ↦ (uSymEquiv s).val) :=
    (Primrec.list_cons.comp hhd htl).of_eq fun l ↦ by
      simp [tmInitCfgWord_eq, List.map_map, Function.comp_def]
  exact (Primrec.list_cons.comp (Primrec.const (uSymEquiv .sep).val)
    (Primrec.list_append.comp (hbody.comp TM0.Universal.primrec_input)
      (Primrec.const [(uSymEquiv .sep).val]))).of_eq fun _ ↦ rfl

private lemma primrec_uPrefRulesRaw : Primrec uPrefRulesRaw := by
  have hgetD : Primrec₂ (fun (pref : List ℕ) (i : ℕ) ↦ pref.getD i 0) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const 0)).to₂.of_eq fun pref i ↦ by
        simp [List.getD_eq_getElem?_getD]
  have hinner : Primrec₂ (fun (p : List ℕ × ℕ) (b : ℕ) ↦
      if b ≠ p.1.getD p.2 0 then
        [(uConstCard + p.2, [(false, b), (true, (uConstEquiv .univ).val)])]
      else if p.2 + 1 < p.1.length then
        [(uConstCard + p.2, [(false, b), (true, uConstCard + (p.2 + 1))])]
      else []) := by
    have hp1 : Primrec (fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1) := Primrec.fst.comp Primrec.fst
    have hp2 : Primrec (fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2) := Primrec.snd.comp Primrec.fst
    have hb : Primrec (fun q : (List ℕ × ℕ) × ℕ ↦ q.2) := Primrec.snd
    have hcond1 : PrimrecPred (fun q : (List ℕ × ℕ) × ℕ ↦ q.2 ≠ q.1.1.getD q.1.2 0) :=
      (PrimrecRel.comp Primrec.eq hb (hgetD.comp hp1 hp2)).not
    have hcond2 : PrimrecPred (fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2 + 1 < q.1.1.length) :=
      PrimrecRel.comp Primrec.nat_lt (Primrec.succ.comp hp2) (Primrec.list_length.comp hp1)
    have hbr1 : Primrec (fun q : (List ℕ × ℕ) × ℕ ↦
        [(uConstCard + q.1.2, [(false, q.2), (true, (uConstEquiv .univ).val)])]) :=
      Primrec.list_cons.comp
        ((Primrec.nat_add.comp (Primrec.const uConstCard) hp2).pair
          (Primrec.list_cons.comp ((Primrec.const false).pair hb)
            (Primrec.const [(true, (uConstEquiv .univ).val)])))
        (Primrec.const [])
    have hbr2 : Primrec (fun q : (List ℕ × ℕ) × ℕ ↦
        [(uConstCard + q.1.2, [(false, q.2), (true, uConstCard + (q.1.2 + 1))])]) :=
      Primrec.list_cons.comp
        ((Primrec.nat_add.comp (Primrec.const uConstCard) hp2).pair
          (Primrec.list_cons.comp ((Primrec.const false).pair hb)
            (Primrec.list_cons.comp
              ((Primrec.const true).pair
                (Primrec.nat_add.comp (Primrec.const uConstCard) (Primrec.succ.comp hp2)))
              (Primrec.const []))))
        (Primrec.const [])
    exact (Primrec.ite hcond1 hbr1 (Primrec.ite hcond2 hbr2 (Primrec.const []))).to₂
  have hrow : Primrec₂ (fun (pref : List ℕ) (i : ℕ) ↦
      (uConstCard + i, []) ::
      (List.range uSymCard).flatMap fun b ↦
        if b ≠ pref.getD i 0 then
          [(uConstCard + i, [(false, b), (true, (uConstEquiv .univ).val)])]
        else if i + 1 < pref.length then
          [(uConstCard + i, [(false, b), (true, uConstCard + (i + 1))])]
        else []) := by
    have hfm := (Primrec.list_flatMap (Primrec.const (List.range uSymCard)) hinner).comp
      (Primrec.fst.pair Primrec.snd)
    exact (Primrec.list_cons.comp
      ((Primrec.nat_add.comp (Primrec.const uConstCard) Primrec.snd).pair (Primrec.const []))
      hfm).to₂
  have hall := Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) hrow
  exact (Primrec.list_cons.comp (Primrec.const ((uConstEquiv .start).val, [(true, uConstCard)]))
    hall).of_eq fun _ ↦ rfl

/-- `tm0LinearCFG` is primitive recursive. -/
theorem primrec_tm0LinearCFG : Primrec tm0LinearCFG := by
  have hraw : Primrec (fun n : ℕ ↦ FinCFG.equivTuple (tm0LinearCFG n)) := by
    have hlen := Primrec.list_length.comp primrec_uPrefCodes
    have hnumNT := Primrec.nat_sub.comp
      (Primrec.nat_add.comp (Primrec.const uConstCard) hlen) (Primrec.const 1)
    have hrules := Primrec.list_append.comp (Primrec.const uConstRulesRaw)
      (primrec_uPrefRulesRaw.comp primrec_uPrefCodes)
    exact (hnumNT.pair ((Primrec.const uSymCard).pair
      ((Primrec.const (uConstEquiv .start).val).pair hrules))).of_eq fun _ ↦ rfl
  exact (Primrec.of_equiv_symm.comp hraw).of_eq fun _ ↦ rfl

private lemma tm0LinearCFG_equiv (n : ℕ) :
    IsLinearCFG (tm0LinearCFG n).toCFG ∧
      (IsBigO (dnregGrammar (tm0LinearCFG n).toCFG) (fun _ ↦ 1) ↔
        ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom) := by
  classical
  let l : List UΓ := TM0.Universal.input n
  let G₁ : ContextFreeGrammar (TMSym UΓ UΛ) := tm0SemCFG TM0.Universal.M₀' l
  let G₂ : ContextFreeGrammar (Fin (tm0LinearCFG n).numT) := (tm0LinearCFG n).toCFG
  let pref : List (TMSym UΓ UΛ) := TMSym.sep :: tmInitCfgWord (Λ := UΛ) l ++ [TMSym.sep]
  have hprefLen : (uPrefCodes n).length = pref.length := by simp [uPrefCodes, pref, l]
  have hnumNT : (tm0LinearCFG n).numNT + 1 = uConstCard + pref.length := by
    have hpos := uConstCard_pos
    simp only [tm0LinearCFG, hprefLen]; omega
  let eT : TMSym UΓ UΛ ≃ Fin (tm0LinearCFG n).numT := uSymEquiv
  let eN0 : TMSemNT UΓ UΛ pref.length ≃ Fin ((tm0LinearCFG n).numNT + 1) :=
    (Equiv.sumCongr uConstEquiv (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr hnumNT.symm))
  let eN : G₁.NT ≃ G₂.NT := eN0
  have heN_inl : ∀ c, (eN0 (.inl c)).val = (uConstEquiv c).val := fun c ↦ by
    simp [eN0, finSumFinEquiv]
  have heN_inr : ∀ i, (eN0 (.inr i)).val = uConstCard + i.val := fun i ↦ by
    simp [eN0, finSumFinEquiv]
  have hinit : eN G₁.initial = G₂.initial := by
    apply Fin.ext
    change (eN0 (.inl .start)).val = (uConstEquiv .start).val % ((tm0LinearCFG n).numNT + 1)
    rw [heN_inl, Nat.mod_eq_of_lt]
    have := (uConstEquiv .start).isLt; omega
  have hrules : ∀ r : ContextFreeRule (TMSym UΓ UΛ) G₁.NT,
      r ∈ G₁.rules ↔ ⟨eN r.input, r.output.map (mapSymbol eT eN)⟩ ∈ G₂.rules := by
    intro r0
    let r : ContextFreeRule (TMSym UΓ UΛ) (TMSemNT UΓ UΛ pref.length) := r0
    have hlhs : r0 ∈ G₁.rules ↔ r ∈ tmConstSemRules TM0.Universal.M₀' pref.length ∨
        r ∈ tmInitPrefSemRules pref (by simp [pref]) :=
      mem_tm0SemCFG_rules TM0.Universal.M₀' l r
    let r2 : ContextFreeRule (Fin (tm0LinearCFG n).numT) (Fin ((tm0LinearCFG n).numNT + 1)) :=
      ⟨eN0 r.input, r.output.map (mapSymbol eT eN0)⟩
    have hrhs : ⟨eN r0.input, r0.output.map (mapSymbol eT eN)⟩ ∈ G₂.rules ↔
        FinCFG.encodeRule r2 ∈ uConstRulesRaw ++ uPrefRulesRaw (uPrefCodes n) :=
      FinCFG.mem_toCFG_rules_iff (tm0LinearCFG n) r2
    rw [hlhs, hrhs, List.mem_append]
    let mapN : TMSemNT UΓ UΛ pref.length → ℕ := fun A ↦ (eN0 A).val
    let mapS : Symbol (TMSym UΓ UΛ) (TMSemNT UΓ UΛ pref.length) → Bool × ℕ := fun s ↦ match s with
      | .terminal a => (false, (uSymEquiv a).val)
      | .nonterminal A => (true, mapN A)
    have henc : FinCFG.encodeRule r2 = (mapN r.input, r.output.map mapS) := by
      simp only [r2, FinCFG.encodeRule_eq, mapN, List.map_map, Prod.mk.injEq, true_and]
      congr 1; funext s; cases s <;> rfl
    rw [henc]
    have hmap_inj : Function.Injective (fun r' : ContextFreeRule (TMSym UΓ UΛ)
        (TMSemNT UΓ UΛ pref.length) ↦ (mapN r'.input, r'.output.map mapS)) := by
      intro r₁ r₂ h
      rcases r₁ with ⟨A₁, o₁⟩; rcases r₂ with ⟨A₂, o₂⟩
      simp only [Prod.mk.injEq] at h
      have hA : A₁ = A₂ := eN0.injective (Fin.ext h.1)
      have hS_inj : Function.Injective mapS := by
        intro s₁ s₂ hs
        cases s₁ <;> cases s₂ <;> simp only [mapS, Prod.mk.injEq, reduceCtorEq, false_and] at hs
        · exact congrArg Symbol.terminal (uSymEquiv.injective (Fin.ext hs.2))
        · exact congrArg Symbol.nonterminal (eN0.injective (Fin.ext hs.2))
      exact congrArg₂ ContextFreeRule.mk hA (List.map_injective_iff.mpr hS_inj h.2)
    have hconst_iff : r ∈ tmConstSemRules TM0.Universal.M₀' pref.length ↔
        (mapN r.input, r.output.map mapS) ∈ uConstRulesRaw := by
      let liftR : ContextFreeRule (TMSym UΓ UΛ) (TMSemNT UΓ UΛ 0) →
          ContextFreeRule (TMSym UΓ UΛ) (TMSemNT UΓ UΛ pref.length) := fun r₀ ↦
        let liftN : TMSemNT UΓ UΛ 0 → TMSemNT UΓ UΛ pref.length := fun A ↦ match A with
          | .inl c => .inl c
          | .inr i => Fin.elim0 i
        ⟨liftN r₀.input, r₀.output.map fun s ↦ match s with
          | .terminal a => .terminal a
          | .nonterminal A => .nonterminal (liftN A)⟩
      have hbase : tmConstRulesBase TM0.Universal.M₀' pref.length =
          (tmConstRulesBase TM0.Universal.M₀' 0).map liftR := by
        simp [tmConstRulesBase_eq, liftR, List.map_append, List.map_flatMap, List.map_map,
          Function.comp_def, apply_ite]
      have hstep : tmConstRulesStep TM0.Universal.M₀' pref.length =
          (tmConstRulesStep TM0.Universal.M₀' 0).map liftR := by
        simp [tmConstRulesStep_eq, liftR, List.map_append, List.map_flatMap, List.map_map,
          Function.comp_def, apply_ite]
      have hcopy : tmConstRulesCopy (Γ := UΓ) (Λ := UΛ) pref.length =
          (tmConstRulesCopy 0).map liftR := by
        simp [tmConstRulesCopy_eq, liftR, List.map_append, List.map_flatMap, List.map_map,
          Function.comp_def, apply_ite]
      have hcount : tmConstRulesCount (Γ := UΓ) (Λ := UΛ) pref.length =
          (tmConstRulesCount 0).map liftR := by
        simp [tmConstRulesCount_eq, liftR, List.map_append, List.map_map, Function.comp_def]
      have hconst_eq : tmConstSemRules TM0.Universal.M₀' pref.length =
          (tmConstSemRules TM0.Universal.M₀' 0).map liftR := by
        simp only [tmConstSemRules_eq, List.map_append, hbase, hstep, hcopy, hcount]
      have hraw_eq : uConstRulesRaw = (tmConstSemRules TM0.Universal.M₀' pref.length).map
          (fun r' ↦ (mapN r'.input, r'.output.map mapS)) := by
        rw [hconst_eq, List.map_map]
        unfold uConstRulesRaw
        congr 1; funext r₀
        cases r₀ with | mk A₀ o₀ =>
        cases A₀ with
        | inr i => exact Fin.elim0 i
        | inl c =>
          simp only [Function.comp_def, liftR, mapN, heN_inl, List.map_map, Prod.mk.injEq, true_and]
          congr 1; funext s
          cases s with
          | terminal a => rfl
          | nonterminal B =>
            cases B with
            | inr i => exact Fin.elim0 i
            | inl d => simp [mapS, mapN, heN_inl]
      rw [hraw_eq, List.mem_map_of_injective hmap_inj]
    have hpref_iff : ∀ r' : ContextFreeRule (TMSym UΓ UΛ) (TMSemNT UΓ UΛ pref.length),
        r' ∈ tmInitPrefSemRules pref (by simp [pref]) ↔
          (mapN r'.input, r'.output.map mapS) ∈ uPrefRulesRaw (uPrefCodes n) := by
      intro r'
      have hpref_code : ∀ (i : Fin pref.length),
          (uPrefCodes n).getD i.val 0 = (uSymEquiv pref[i.val]).val := by
        intro i
        have hu : uPrefCodes n = pref.map (fun s ↦ (uSymEquiv s).val) := by
          simp [uPrefCodes, pref, l]
        rw [hu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
        simp
      constructor
      · intro hr
        simp only [tmInitPrefSemRules_eq, List.mem_cons, List.mem_flatMap] at hr
        simp only [uPrefRulesRaw, List.mem_cons, List.mem_flatMap, List.mem_range, hprefLen]
        rcases hr with rfl | ⟨i, _, rfl | ⟨b, _, hb⟩⟩
        · left; simp [mapN, mapS, heN_inl, heN_inr]
        · right; exact ⟨i.val, i.isLt, Or.inl (by simp [mapN, heN_inr])⟩
        · right
          refine ⟨i.val, i.isLt, Or.inr ⟨(uSymEquiv b).val, (uSymEquiv b).isLt, ?_⟩⟩
          rw [hpref_code i]
          have hne_iff : ((uSymEquiv b).val ≠ (uSymEquiv pref[i.val]).val) ↔ b ≠ pref[i.val] :=
            ⟨fun h h' ↦ h (by rw [h']), fun h h' ↦ h (uSymEquiv.injective (Fin.ext h'))⟩
          split_ifs at hb with h1 h2
          · rcases List.mem_singleton.mp hb with rfl
            simp [hne_iff.mpr h1, mapN, mapS, heN_inl, heN_inr]
          · rcases List.mem_singleton.mp hb with rfl
            simp [show ¬ ((uSymEquiv b).val ≠ (uSymEquiv pref[i.val]).val) from
              fun h ↦ h1 (hne_iff.mp h), h2, mapN, mapS, heN_inr]
          · cases hb
      · intro hr
        simp only [uPrefRulesRaw, List.mem_cons, List.mem_flatMap, List.mem_range, hprefLen] at hr
        rcases hr with h0 | ⟨i, hi, h1 | ⟨b, hb, h2⟩⟩
        · have : r' = ⟨.inl .start, [.nonterminal (.inr ⟨0, by simp [pref]⟩)]⟩ :=
            hmap_inj (by simpa [mapN, mapS, heN_inl, heN_inr] using h0)
          subst this; simp [tmInitPrefSemRules_eq]
        · have : r' = ⟨.inr ⟨i, hi⟩, []⟩ :=
            hmap_inj (by simpa [mapN, mapS, heN_inr] using h1)
          subst this
          simp only [tmInitPrefSemRules_eq, List.mem_cons, List.mem_flatMap]
          right; exact ⟨⟨i, hi⟩, List.mem_finRange _, Or.inl rfl⟩
        · let bSym : TMSym UΓ UΛ := uSymEquiv.symm ⟨b, hb⟩
          have hb_eq : (uSymEquiv bSym).val = b := by simp [bSym]
          rw [hpref_code ⟨i, hi⟩] at h2
          split_ifs at h2 with hne hnext
          · rcases List.mem_singleton.mp h2 with h2
            have hr_eq : r' = ⟨.inr ⟨i, hi⟩, [.terminal bSym, .nonterminal (.inl .univ)]⟩ :=
              hmap_inj (by simpa [mapN, mapS, heN_inl, heN_inr, hb_eq] using h2)
            subst hr_eq
            have hne' : bSym ≠ pref[i] := fun h ↦ hne (by rw [← hb_eq, h])
            simp only [tmInitPrefSemRules_eq, List.mem_cons, List.mem_flatMap]
            right; exact ⟨⟨i, hi⟩, List.mem_finRange _,
              Or.inr ⟨bSym, by simp, by simp [hne']⟩⟩
          · rcases List.mem_singleton.mp h2 with h2
            have hr_eq : r' =
                ⟨.inr ⟨i, hi⟩, [.terminal bSym, .nonterminal (.inr ⟨i + 1, hnext⟩)]⟩ :=
              hmap_inj (by simpa [mapN, mapS, heN_inr, hb_eq] using h2)
            subst hr_eq
            have heq' : bSym = pref[i] := by
              push Not at hne; exact uSymEquiv.injective (Fin.ext (hb_eq.trans hne))
            simp only [tmInitPrefSemRules_eq, List.mem_cons, List.mem_flatMap]
            right; exact ⟨⟨i, hi⟩, List.mem_finRange _,
              Or.inr ⟨bSym, by simp, by simp [heq', hnext]⟩⟩
          · cases h2
    exact or_congr hconst_iff (hpref_iff r)
  have hdnreg : dnregGrammar G₁ = dnregGrammar G₂ := dnregGrammar_eq_of_equiv eT eN hinit hrules
  refine ⟨?_, ?_⟩
  · intro r₂ hr₂
    let fwdS : Symbol (TMSym UΓ UΛ) G₁.NT → Symbol (Fin (tm0LinearCFG n).numT) G₂.NT :=
      mapSymbol eT eN
    let bwdS : Symbol (Fin (tm0LinearCFG n).numT) G₂.NT → Symbol (TMSym UΓ UΛ) G₁.NT :=
      mapSymbol eT.symm eN.symm
    have hfb : ∀ l₂ : List (Symbol (Fin (tm0LinearCFG n).numT) G₂.NT),
        (l₂.map bwdS).map fwdS = l₂ := fun l₂ ↦ by
      rw [List.map_map]
      have hid : fwdS ∘ bwdS = id := funext fun s ↦ by cases s <;> simp [fwdS, bwdS, mapSymbol]
      rw [hid, List.map_id]
    let r₁ : ContextFreeRule (TMSym UΓ UΛ) G₁.NT := ⟨eN.symm r₂.input, r₂.output.map bwdS⟩
    have hr₁ : r₁ ∈ G₁.rules := by
      rw [hrules r₁]
      have hback : (⟨eN r₁.input, r₁.output.map fwdS⟩ :
          ContextFreeRule (Fin (tm0LinearCFG n).numT) G₂.NT) = r₂ := by
        cases r₂ with | mk lhs rhs =>
        exact congrArg₂ ContextFreeRule.mk (eN.apply_symm_apply lhs) (hfb rhs)
      change (⟨eN r₁.input, r₁.output.map fwdS⟩ : ContextFreeRule _ G₂.NT) ∈ G₂.rules
      rwa [hback]
    have hlin₁ := tm0SemCFG_isLinear TM0.Universal.M₀' l r₁ hr₁
    rcases hlin₁ with ⟨w, hw⟩ | ⟨u, v, B, huv⟩
    · left; refine ⟨w.map eT, ?_⟩
      have h := congrArg (List.map fwdS) hw
      rw [hfb r₂.output] at h
      simpa [fwdS, mapSymbol, List.map_map, Function.comp_def] using h
    · right; refine ⟨u.map eT, v.map eT, eN B, ?_⟩
      have h := congrArg (List.map fwdS) huv
      rw [hfb r₂.output] at h
      simpa [fwdS, mapSymbol, List.map_append, List.map_map, Function.comp_def] using h
  · rw [← hdnreg, ← TM0.Universal.eval_dom_iff n, TM0.eval_dom_iff]
    constructor
    · intro hbig
      by_contra hnh
      exact tm0SemCFG_unbounded_of_not_halts TM0.Universal.M₀' (TM0.Universal.input n) hnh hbig
    · intro hH
      rcases tm0SemCFG_bounded_of_halts TM0.Universal.M₀' (TM0.Universal.input n) hH with ⟨B₀, hB₀⟩
      rw [isBigO_iff]
      exact ⟨B₀ + 1, by omega, 1, le_rfl, fun m _ ↦ by simpa using le_trans (hB₀ m) (by omega)⟩

/-- Every grammar produced by `tm0LinearCFG` is linear. -/
theorem tm0LinearCFG_isLinear (n : ℕ) : IsLinearCFG (tm0LinearCFG n).toCFG :=
  (tm0LinearCFG_equiv n).1

/-- Equivalence between `dnreg ∈ O(1)` for `tm0LinearCFG n` and halting of the `n`-th partial
recursive code on `0`. -/
theorem tm0LinearCFG_dnreg_bigO_one_iff (n : ℕ) :
    IsBigO (dnregGrammar (tm0LinearCFG n).toCFG) (fun _ ↦ 1) ↔
      ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom :=
  (tm0LinearCFG_equiv n).2

/-- **Theorem (`main.tex:235-238`)**: It is undecidable whether or not `dnreg_G(n) ∈ O(1)` for an
arbitrary linear context-free grammar `G` — no computable total decider decides this property on
linear `FinCFG`s. -/
theorem FinCFG.not_exists_computable_decider_linear_dnreg_bigO_one :
    ¬ ∃ f : FinCFG → Bool, Computable f ∧
      ∀ G : FinCFG, IsLinearCFG G.toCFG →
        (f G = true ↔ IsBigO (dnregGrammar G.toCFG) (fun _ ↦ 1)) := by
  rintro ⟨f, hf, hspec⟩
  have hcomp : ComputablePred (fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom) := by
    have hcomp_bool : Computable (fun c : Nat.Partrec.Code ↦
        f (tm0LinearCFG (Encodable.encode c))) :=
      hf.comp (primrec_tm0LinearCFG.to_comp.comp Primrec.encode.to_comp)
    rw [ComputablePred.computable_iff]
    refine ⟨fun c ↦ f (tm0LinearCFG (Encodable.encode c)), hcomp_bool, funext fun c ↦ propext ?_⟩
    rw [hspec (tm0LinearCFG (Encodable.encode c)) (tm0LinearCFG_isLinear _),
      tm0LinearCFG_dnreg_bigO_one_iff, Denumerable.ofNat_encode]
  exact ComputablePred.halting_problem 0 hcomp

/-- **Theorem (`main.tex:235-238`, `ComputablePred` form on linear CFGs)**: The predicate
`IsLinearCFG G.toCFG ∧ IsBigO (dnregGrammar G.toCFG) (fun _ ↦ 1)` is not computable. -/
theorem FinCFG.not_computablePred_linear_dnreg_bigO_one :
    ¬ ComputablePred (fun G : FinCFG ↦
      IsLinearCFG G.toCFG ∧ IsBigO (dnregGrammar G.toCFG) (fun _ ↦ 1)) := by
  intro h
  have hred : (fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom) ≤₀
      (fun G : FinCFG ↦ IsLinearCFG G.toCFG ∧ IsBigO (dnregGrammar G.toCFG) (fun _ ↦ 1)) :=
    ⟨fun c ↦ tm0LinearCFG (Encodable.encode c),
      primrec_tm0LinearCFG.to_comp.comp Primrec.encode.to_comp, fun c ↦ by
        simp [tm0LinearCFG_isLinear, tm0LinearCFG_dnreg_bigO_one_iff, Denumerable.ofNat_encode]⟩
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred h)

/-- **Theorem (`main.tex:235-238`, general `ComputablePred` form)**: The predicate
`IsBigO (dnregGrammar G.toCFG) (fun _ ↦ 1)` on `FinCFG` is not computable. -/
theorem FinCFG.not_computablePred_dnreg_bigO_one :
    ¬ ComputablePred (fun G : FinCFG ↦ IsBigO (dnregGrammar G.toCFG) (fun _ ↦ 1)) := by
  intro h
  have hred : (fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom) ≤₀
      (fun G : FinCFG ↦ IsBigO (dnregGrammar G.toCFG) (fun _ ↦ 1)) :=
    ⟨fun c ↦ tm0LinearCFG (Encodable.encode c),
      primrec_tm0LinearCFG.to_comp.comp Primrec.encode.to_comp, fun c ↦ by
        simp [tm0LinearCFG_dnreg_bigO_one_iff, Denumerable.ofNat_encode]⟩
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred h)

end UniversalTM0

end Papers.arxiv_2309_02749
