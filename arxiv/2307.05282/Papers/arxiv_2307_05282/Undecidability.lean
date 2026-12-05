module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Gerlach, Oyendrila Dobe, Erika
   Ábrahám, Ezio Bartocci, Borzoo Bonakdarpour, "Introducing Asynchronicity to Probabilistic
   Hyperproperties", arXiv:2307.05282, https://arxiv.org/abs/2307.05282. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05282.PCPReduction
import CslibFrontier.Computability.PostCorrespondence.Undecidable

/-!
# Theorem 1: Undecidability of AHyperPCTL Model Checking

This module proves **Theorem 1** (`main.tex:1009-1014`): the AHyperPCTL model checking problem is
undecidable. Using the PCP gadget MDP `pcpToRatMDP` and fixed rational HyperPCTL formula
`pcpHyperPCTLFormula` from `PCPReduction.lean`, we prove faithfulness of the PCP reduction
(`solvable_iff_pcpRatMDP_satisfies_hyperPCTL`), deduce undecidability of HyperPCTL model checking
(`hyperPCTL_modelChecking_undecidable`) from
`Cslib.PostCorrespondence.not_computablePred_solvable_bool`, and compose with the
primitive-recursive bipartite embedding from `RatMDP.lean` (Lemma 1) to conclude
`aHyperPCTL_modelChecking_undecidable`.

## Main results

* `Papers.arxiv_2307_05282.solvable_iff_pcpRatMDP_satisfies_hyperPCTL`:
  `Cslib.PostCorrespondence.Solvable P ↔
    HyperPCTLModelChecking (pcpToRatMDP P, pcpHyperPCTLFormula)`.
* `Papers.arxiv_2307_05282.hyperPCTL_modelChecking_undecidable`:
  `¬ ComputablePred HyperPCTLModelChecking`.
* `Papers.arxiv_2307_05282.aHyperPCTL_modelChecking_undecidable` (**Theorem 1**,
  `main.tex:1009-1014`): `¬ ComputablePred AHyperPCTLModelChecking`.
-/

public section

namespace Papers.arxiv_2307_05282

open Cslib.PostCorrespondence

/-! ### Forward Direction: `Solvable P → HyperPCTLModelChecking` -/

section Forward

/-- Build an explicit finite action script for nonempty `is : List (Fin k)`:
for each non-final `j`, skip `j.1` times, pick `1` (`pickCont`), then `0`;
for the final `j_last`, skip `j_last.1` times, pick `2` (`pickStop`), then `0`. -/
private def pcpScript {k : ℕ} : List (Fin k) → List (Fin 3)
  | [] => []
  | [j] => List.replicate j.1 0 ++ [2, 0]
  | j :: j' :: rest => List.replicate j.1 0 ++ [1, 0] ++ pcpScript (j' :: rest)

/-- Action distribution for the deterministic step-counting script scheduler. -/
private def pcpScriptAct (P : List (Domino Bool)) (script : List (Fin 3))
    (q : ℕ) (s : Fin (6 * P.length + 2)) (a : Fin 3) : ℝ :=
  let chosen : Fin 3 :=
    if s.1 < P.length ∨ (3 * P.length ≤ s.1 ∧ s.1 < 4 * P.length) then script.getD q 0 else 0
  if a = chosen then 1 else 0

private theorem pcpScriptAct_nonneg (P : List (Domino Bool)) (script : List (Fin 3))
    (q : ℕ) (s : Fin (6 * P.length + 2)) (a : Fin 3) : 0 ≤ pcpScriptAct P script q s a := by
  unfold pcpScriptAct; dsimp only; split_ifs <;> norm_num

private theorem pcpScriptAct_sum (P : List (Domino Bool)) (script : List (Fin 3))
    (q : ℕ) (s : Fin (6 * P.length + 2)) : ∑ a : Fin 3, pcpScriptAct P script q s a = 1 := by
  unfold pcpScriptAct; dsimp only
  let chosen : Fin 3 :=
    if s.1 < P.length ∨ (3 * P.length ≤ s.1 ∧ s.1 < 4 * P.length) then script.getD q 0 else 0
  rw [Finset.sum_eq_single chosen]
  · exact ite_eq_left rfl
  · intro b _ hb; exact ite_eq_right hb
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem pcpScriptAct_not_enabled (P : List (Domino Bool)) (script : List (Fin 3))
    (q : ℕ) (s : Fin (6 * P.length + 2)) (a : Fin 3) (hnot : a ∉ (pcpMDP P).enabledActions s) :
    pcpScriptAct P script q s a = 0 := by
  unfold pcpScriptAct; dsimp only
  have hnotChoose : ¬ (s.1 < P.length ∨ (3 * P.length ≤ s.1 ∧ s.1 < 4 * P.length)) := by
    intro hc; apply hnot
    rw [MDP.mem_enabledActions_iff]
    simp_rw [pcpMDP_trans]
    rw [← Rat.cast_sum]
    rcases hc with h1 | ⟨h3, h4⟩
    · rcases a with ⟨a, ha⟩
      interval_cases a
      · change ((∑ s' : Fin (6 * P.length + 2), pcpTrans P s 0 s' : ℚ) : ℝ) = 1
        rw [pcpTrans_sum_act_zero]; norm_num
      · simp_rw [pcpTrans_chooseT P s _ ⟨1, by omega⟩ h1]
        simp only [one_ne_zero, ↓reduceIte]
        rw [sum_fin_ite_one (P.length + s.1) (by omega)]; norm_num
      · simp_rw [pcpTrans_chooseT P s _ ⟨2, by omega⟩ h1]
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        rw [sum_fin_ite_one (2 * P.length + s.1) (by omega)]; norm_num
    · rcases a with ⟨a, ha⟩
      interval_cases a
      · change ((∑ s' : Fin (6 * P.length + 2), pcpTrans P s 0 s' : ℚ) : ℝ) = 1
        rw [pcpTrans_sum_act_zero]; norm_num
      · simp_rw [pcpTrans_chooseB P s _ ⟨1, by omega⟩ h3 h4]
        simp only [one_ne_zero, ↓reduceIte]
        rw [sum_fin_ite_one (4 * P.length + (s.1 - 3 * P.length)) (by omega)]; norm_num
      · simp_rw [pcpTrans_chooseB P s _ ⟨2, by omega⟩ h3 h4]
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        rw [sum_fin_ite_one (5 * P.length + (s.1 - 3 * P.length)) (by omega)]; norm_num
  simp only [hnotChoose, ↓reduceIte]
  have ha0 : a ≠ 0 := by
    intro h0; subst h0; apply hnot
    rw [MDP.mem_enabledActions_iff]
    simp_rw [pcpMDP_trans]
    rw [← Rat.cast_sum, pcpTrans_sum_act_zero]; norm_num
  simp [ha0]

/-- Deterministic step-counting scheduler executing `script : List (Fin 3)`. -/
private abbrev pcpScriptScheduler (P : List (Domino Bool)) (script : List (Fin 3)) :
    Scheduler.{0} (pcpMDP P) where
  Mode := ℕ
  modef q _ := q + 1
  init _ := 0
  act := pcpScriptAct P script
  act_nonneg := pcpScriptAct_nonneg P script
  sum_act_eq_one := pcpScriptAct_sum P script
  act_eq_zero_of_not_enabled := pcpScriptAct_not_enabled P script

private theorem pcpScriptScheduler_act_choose (P : List (Domino Bool)) (script : List (Fin 3))
    (q : ℕ) (s : Fin (6 * P.length + 2))
    (hc : s.1 < P.length ∨ (3 * P.length ≤ s.1 ∧ s.1 < 4 * P.length))
    (a : Fin 3) (ha : script.getD q 0 = a) :
    (pcpScriptScheduler P script).act q s a = 1 := by
  simp only [pcpScriptAct, hc, ha, ↓reduceIte]

private theorem pcpTrans_choose_det (P : List (Domino Bool)) (hk : 0 < P.length)
    (j : Fin P.length) (a : Fin 3) (isBot : Bool) (t : Fin (6 * P.length + 2)) :
    let src : Fin (6 * P.length + 2) :=
      if isBot then ⟨3 * P.length + j.1, by omega⟩ else ⟨j.1, by omega⟩
    let dst : Fin (6 * P.length + 2) :=
      if isBot then
        if a = 0 then
          ⟨3 * P.length + (j.1 + 1) % P.length, by have := Nat.mod_lt (j.1 + 1) hk; omega⟩
        else if a = 1 then ⟨4 * P.length + j.1, by omega⟩ else ⟨5 * P.length + j.1, by omega⟩
      else
        if a = 0 then ⟨(j.1 + 1) % P.length, by have := Nat.mod_lt (j.1 + 1) hk; omega⟩
        else if a = 1 then ⟨P.length + j.1, by omega⟩ else ⟨2 * P.length + j.1, by omega⟩
    pcpTrans P src a t = if t = dst then 1 else 0 := by
  intro src dst
  cases isBot
  · have hsrc : src = ⟨j.1, by omega⟩ := rfl
    rw [hsrc, pcpTrans_chooseT P ⟨j.1, by omega⟩ _ a j.2]
    rcases a with ⟨a, ha'⟩; interval_cases a
    · simp only [↓reduceIte, dst, Bool.false_eq_true, Fin.mk_eq_zero]
      by_cases ht : t = ⟨(j.1 + 1) % P.length, by have := Nat.mod_lt (j.1 + 1) hk; omega⟩
      · subst ht; simp
      · simp [ht, show t.1 ≠ (j.1 + 1) % P.length from fun h => ht (Fin.ext h)]
    · simp only [one_ne_zero, ↓reduceIte, dst, Bool.false_eq_true]
      by_cases ht : t = ⟨P.length + j.1, by omega⟩
      · subst ht; simp
      · simp [ht, show t.1 ≠ P.length + j.1 from fun h => ht (Fin.ext h)]
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, dst, Bool.false_eq_true]
      by_cases ht : t = ⟨2 * P.length + j.1, by omega⟩
      · subst ht; simp
      · simp [ht, show t.1 ≠ 2 * P.length + j.1 from fun h => ht (Fin.ext h)]
  · have hsrc : src = ⟨3 * P.length + j.1, by omega⟩ := rfl
    rw [hsrc, pcpTrans_chooseB P _ t a (by dsimp; omega) (by dsimp; omega)]
    simp only [Nat.add_sub_cancel_left]
    rcases a with ⟨a, ha'⟩; interval_cases a
    · simp only [↓reduceIte, dst, Fin.mk_eq_zero]
      by_cases ht : t = ⟨3 * P.length + (j.1 + 1) % P.length,
          by have := Nat.mod_lt (j.1 + 1) hk; omega⟩
      · subst ht; simp
      · simp [ht, show t.1 ≠ 3 * P.length + (j.1 + 1) % P.length from fun h => ht (Fin.ext h)]
    · simp only [one_ne_zero, ↓reduceIte, dst]
      by_cases ht : t = ⟨4 * P.length + j.1, by omega⟩
      · subst ht; simp
      · simp [ht, show t.1 ≠ 4 * P.length + j.1 from fun h => ht (Fin.ext h)]
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, dst]
      by_cases ht : t = ⟨5 * P.length + j.1, by omega⟩
      · subst ht; simp
      · simp [ht, show t.1 ≠ 5 * P.length + j.1 from fun h => ht (Fin.ext h)]

private theorem pcp_skip_chain_prob (P : List (Domino Bool)) (script : List (Fin 3))
    (isBot : Bool) (m q₀ : ℕ) (start : ℕ) (hbound : start + m < P.length)
    (hskips : ∀ r < m, script.getD (q₀ + r) 0 = 0)
    (P₂ : ℕ × Fin (6 * P.length + 2) → Prop)
    (hnot : ∀ r (hr : r < m), ¬ P₂ (q₀ + r,
      if isBot then ⟨3 * P.length + (start + r), by omega⟩ else ⟨start + r, by omega⟩)) :
    ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).pathProb
        (q₀, if isBot then ⟨3 * P.length + start, by omega⟩ else ⟨start, by omega⟩)
        (DTMC.untilEvent (fun _ => True) P₂) =
      ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).pathProb
        (q₀ + m, if isBot then ⟨3 * P.length + (start + m), by omega⟩ else ⟨start + m, by omega⟩)
        (DTMC.untilEvent (fun _ => True) P₂) := by
  induction m generalizing q₀ start with
  | zero => simp
  | succ m ih =>
    let sStart : Fin (6 * P.length + 2) :=
      if isBot then ⟨3 * P.length + start, by omega⟩ else ⟨start, by omega⟩
    let sNext : Fin (6 * P.length + 2) :=
      if isBot then ⟨3 * P.length + (start + 1), by omega⟩ else ⟨start + 1, by omega⟩
    have hact : (pcpScriptScheduler P script).act q₀ sStart 0 = 1 :=
      pcpScriptScheduler_act_choose P script q₀ sStart
        (by cases isBot <;> simp [sStart] <;> omega) 0 (hskips 0 (Nat.zero_lt_succ m))
    have htrans : ∀ t, pcpTrans P sStart 0 t = if t = sNext then 1 else 0 := fun t => by
      have h := pcpTrans_choose_det P (by omega) ⟨start, by omega⟩ 0 isBot t
      have hmod : (start + 1) % P.length = start + 1 := Nat.mod_eq_of_lt (by omega)
      simpa only [↓reduceIte, hmod] using h
    have hnot0 : ¬ P₂ (q₀, sStart) := by
      simpa only [Nat.add_zero] using hnot 0 (Nat.zero_lt_succ m)
    have hstep := pcp_until_prob_step_det P (pcpScriptScheduler P script) q₀ sStart sNext 0
      hact htrans P₂ hnot0
    have hih := ih (q₀ + 1) (start + 1) (by omega)
      (fun r hr => by simpa [Nat.add_assoc, Nat.add_comm 1 r] using hskips (r + 1) (by omega))
      (fun r hr => by
        have := hnot (r + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 r] using this)
    rw [hstep, hih]
    congr 1
    refine Prod.ext (Nat.add_right_comm q₀ 1 m) ?_
    cases isBot
    · exact Fin.ext (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    · exact Fin.ext (by simp only [↓reduceIte]; omega)

private theorem pcp_script_win_prob (P : List (Domino Bool)) (is : List (Fin P.length))
    (hne : is ≠ []) (isBot : Bool) (prefixScript : List (Fin 3)) :
    let script := prefixScript ++ pcpScript is
    let c0 : Fin (6 * P.length + 2) :=
      if isBot then ⟨3 * P.length, by omega⟩ else ⟨0, by omega⟩
    ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).pathProb (prefixScript.length, c0)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2.1 = 6 * P.length)) =
      (wordVal (if isBot then bottoms (is.map P.get) else tops (is.map P.get)) : ℝ) := by
  induction is generalizing prefixScript with
  | nil => exact (hne rfl).elim
  | cons j rest ih =>
    intro script c0
    let P₂ : ℕ × Fin (6 * P.length + 2) → Prop := fun x => x.2.1 = 6 * P.length
    have hget_prefix : ∀ (suf : List (Fin 3)) (r : ℕ), r < j.1 →
        (prefixScript ++ (List.replicate j.1 (0 : Fin 3) ++ suf)).getD
          (prefixScript.length + r) 0 = 0 := by
      intro suf r hr
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [hr]), List.getElem?_replicate, ite_eq_left hr]
      rfl
    cases rest with
    | nil =>
      have hskip := pcp_skip_chain_prob P script isBot j.1 prefixScript.length 0 (by omega)
        (fun r hr => by simpa [script, pcpScript] using hget_prefix [2, 0] r hr)
        P₂ (fun r hr => by cases isBot <;> simp [P₂] <;> omega)
      let sj : Fin (6 * P.length + 2) :=
        if isBot then ⟨3 * P.length + j.1, by omega⟩ else ⟨j.1, by omega⟩
      let sStop : Fin (6 * P.length + 2) :=
        if isBot then ⟨5 * P.length + j.1, by omega⟩ else ⟨2 * P.length + j.1, by omega⟩
      have hget2 : script.getD (prefixScript.length + j.1) 0 = 2 := by
        simp only [script, pcpScript]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_right (by simp), List.length_replicate,
          Nat.sub_self]
        rfl
      have hact2 : (pcpScriptScheduler P script).act (prefixScript.length + j.1) sj 2 = 1 :=
        pcpScriptScheduler_act_choose P script _ sj
          (by cases isBot <;> simp [sj]; omega) 2 hget2
      have htrans2 : ∀ t, pcpTrans P sj 2 t = if t = sStop then 1 else 0 := fun t => by
        simpa only [Fin.reduceEq, ↓reduceIte] using
          pcpTrans_choose_det P (by have := j.2; omega) j 2 isBot t
      have hstep2 := pcp_until_prob_step_det P (pcpScriptScheduler P script)
        (prefixScript.length + j.1) sj sStop 2 hact2 htrans2 P₂
        (by cases isBot <;> simp only [P₂, sj, Bool.false_eq_true, ↓reduceIte] <;> omega)
      have hstop := pcp_until_prob_pickedStop P (pcpScriptScheduler P script)
        (prefixScript.length + j.1 + 1) j isBot
      have hc0eq : (if isBot then (⟨3 * P.length + 0, by omega⟩ : Fin (6 * P.length + 2))
          else ⟨0, by omega⟩) = c0 := by cases isBot <;> simp [c0]
      have hsjeq : (if isBot then (⟨3 * P.length + (0 + j.1), by omega⟩ : Fin (6 * P.length + 2))
          else ⟨0 + j.1, by omega⟩) = sj := by cases isBot <;> simp [sj]
      rw [hc0eq, hsjeq] at hskip
      rw [hskip, hstep2]
      exact hstop.trans (by cases isBot <;> simp)
    | cons j' rest' =>
      have hskip := pcp_skip_chain_prob P script isBot j.1 prefixScript.length 0 (by omega)
        (fun r hr => by
          simpa [script, pcpScript, List.append_assoc] using
            hget_prefix (1 :: 0 :: pcpScript (j' :: rest')) r hr)
        P₂ (fun r hr => by cases isBot <;> simp [P₂] <;> omega)
      let sj : Fin (6 * P.length + 2) :=
        if isBot then ⟨3 * P.length + j.1, by omega⟩ else ⟨j.1, by omega⟩
      let sCont : Fin (6 * P.length + 2) :=
        if isBot then ⟨4 * P.length + j.1, by omega⟩ else ⟨P.length + j.1, by omega⟩
      have hget1 : script.getD (prefixScript.length + j.1) 0 = 1 := by
        simp only [script, pcpScript, List.append_assoc]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_right (by simp), List.length_replicate,
          Nat.sub_self]
        rfl
      have hact1 : (pcpScriptScheduler P script).act (prefixScript.length + j.1) sj 1 = 1 :=
        pcpScriptScheduler_act_choose P script _ sj
          (by cases isBot <;> simp [sj]; omega) 1 hget1
      have htrans1 : ∀ t, pcpTrans P sj 1 t = if t = sCont then 1 else 0 := fun t => by
        simpa only [Fin.reduceEq, ↓reduceIte] using
          pcpTrans_choose_det P (by have := j.2; omega) j 1 isBot t
      have hstep1 := pcp_until_prob_step_det P (pcpScriptScheduler P script)
        (prefixScript.length + j.1) sj sCont 1 hact1 htrans1 P₂
        (by cases isBot <;> simp only [P₂, sj, Bool.false_eq_true, ↓reduceIte] <;> omega)
      have hcont := pcp_until_prob_pickedCont P (pcpScriptScheduler P script)
        (prefixScript.length + j.1 + 1) j isBot
      let pref' := prefixScript ++ List.replicate j.1 0 ++ [1, 0]
      have hscript_eq : pref' ++ pcpScript (j' :: rest') = script := by
        simp [pref', script, pcpScript, List.append_assoc]
      have hlen' : pref'.length = prefixScript.length + j.1 + 1 + 1 := by
        simp [pref']; omega
      have hih := ih (List.cons_ne_nil j' rest') pref'
      dsimp only at hih
      rw [hscript_eq, hlen'] at hih
      have hc0eq : (if isBot then (⟨3 * P.length + 0, by omega⟩ : Fin (6 * P.length + 2))
          else ⟨0, by omega⟩) = c0 := by cases isBot <;> simp [c0]
      have hsjeq : (if isBot then (⟨3 * P.length + (0 + j.1), by omega⟩ : Fin (6 * P.length + 2))
          else ⟨0 + j.1, by omega⟩) = sj := by cases isBot <;> simp [sj]
      rw [hc0eq, hsjeq] at hskip
      rw [hskip, hstep1]
      dsimp only at hcont
      rw [hcont, hih]
      cases isBot <;> simp [wordVal_append]

private theorem pcp_script_reaches_stop (P : List (Domino Bool)) (is : List (Fin P.length))
    (hne : is ≠ []) (prefixScript : List (Fin 3)) :
    let script := prefixScript ++ pcpScript is
    ∃ w : DTMC.FinitePath ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script))
        (prefixScript.length, ⟨0, by omega⟩),
      4 ∈ pcpLabels P (w.states (Fin.last w.len)).2 := by
  suffices hreach : ∃ (q : ℕ) (s : Fin (6 * P.length + 2)),
      ((pcpMDP P).inducedDTMC (pcpScriptScheduler P (prefixScript ++ pcpScript is))).Reachable
        (prefixScript.length, ⟨0, by omega⟩) (q, s) ∧
        4 ∈ pcpLabels P s by
    rcases hreach with ⟨q, s, hr, h4⟩
    rw [DTMC.reachable_iff] at hr
    rcases hr with ⟨w, hlast⟩
    exact ⟨w, by rw [hlast]; exact h4⟩
  induction is generalizing prefixScript with
  | nil => exact (hne rfl).elim
  | cons j rest ih =>
    let script := prefixScript ++ pcpScript (j :: rest)
    have hwalk : ∀ (m : ℕ) (hm : m ≤ j.1),
        ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).Reachable
          (prefixScript.length, ⟨0, by omega⟩) (prefixScript.length + m, ⟨m, by omega⟩) := by
      intro m hm
      induction m with
      | zero => exact DTMC.reachable_refl _ _
      | succ m ihw =>
        refine DTMC.reachable_step (ihw (by omega)) ?_
        have hget : script.getD (prefixScript.length + m) 0 = 0 := by
          have hpref : ∃ suf, script = prefixScript ++ (List.replicate j.1 (0 : Fin 3) ++ suf) := by
            cases rest with
            | nil => exact ⟨[2, 0], by simp [script, pcpScript]⟩
            | cons j' rest' =>
              exact ⟨[1, 0] ++ pcpScript (j' :: rest'),
                by simp [script, pcpScript, List.append_assoc]⟩
          rcases hpref with ⟨suf, hsuf⟩
          rw [hsuf, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate, ite_eq_left (by omega)]
          rfl
        have hact : (pcpScriptScheduler P script).act
            (prefixScript.length + m) ⟨m, by omega⟩ 0 = 1 :=
          pcpScriptScheduler_act_choose P script _ _ (Or.inl (by dsimp; omega)) 0 hget
        rw [pcp_induced_prob_eq_of_act_one P (pcpScriptScheduler P script) _ _ 0 hact,
          ite_eq_left (by omega : prefixScript.length + (m + 1) = prefixScript.length + m + 1)]
        have hlt : m < P.length := by omega
        have hmod : (m + 1) % P.length = m + 1 := Nat.mod_eq_of_lt (by omega)
        rw [pcpTrans_chooseT P _ _ 0 hlt]
        simp [hmod]
    have hrj := hwalk j.1 le_rfl
    cases rest with
    | nil =>
      let sStop : Fin (6 * P.length + 2) := ⟨2 * P.length + j.1, by omega⟩
      refine ⟨prefixScript.length + j.1 + 1, sStop, DTMC.reachable_step hrj ?_, ?_⟩
      · have hget2 : script.getD (prefixScript.length + j.1) 0 = 2 := by
          simp only [script, pcpScript]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_right (by simp), List.length_replicate,
            Nat.sub_self]
          rfl
        have hact2 : (pcpScriptScheduler P script).act
            (prefixScript.length + j.1) ⟨j.1, by omega⟩ 2 = 1 :=
          pcpScriptScheduler_act_choose P script _ _ (Or.inl j.2) 2 hget2
        rw [pcp_induced_prob_eq_of_act_one P (pcpScriptScheduler P script) _ _ 2 hact2,
          ite_eq_left rfl, pcpTrans_chooseT P _ _ 2 j.2]
        simp [sStop]
      · rw [pcpLabels_mem_four_iff]
        left; simp [sStop]; omega
    | cons j' rest' =>
      let sCont : Fin (6 * P.length + 2) := ⟨P.length + j.1, by omega⟩
      have hrCont : ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).Reachable
          (prefixScript.length, ⟨0, by omega⟩) (prefixScript.length + j.1 + 1, sCont) := by
        refine DTMC.reachable_step hrj ?_
        have hget1 : script.getD (prefixScript.length + j.1) 0 = 1 := by
          simp only [script, pcpScript, List.append_assoc]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_right (by simp), List.length_replicate,
            Nat.sub_self]
          rfl
        have hact1 : (pcpScriptScheduler P script).act
            (prefixScript.length + j.1) ⟨j.1, by omega⟩ 1 = 1 :=
          pcpScriptScheduler_act_choose P script _ _ (Or.inl j.2) 1 hget1
        rw [pcp_induced_prob_eq_of_act_one P (pcpScriptScheduler P script) _ _ 1 hact1,
          ite_eq_left rfl, pcpTrans_chooseT P _ _ 1 j.2]
        simp [sCont]
      have hrNext : ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).Reachable
          (prefixScript.length, ⟨0, by omega⟩)
          (prefixScript.length + j.1 + 1 + 1, ⟨0, by omega⟩) := by
        refine DTMC.reachable_step hrCont ?_
        have hact0 : (pcpScriptScheduler P script).act
            (prefixScript.length + j.1 + 1) sCont 0 = 1 :=
          pcp_act_zero_eq_one P (pcpScriptScheduler P script) _ sCont
            ⟨by simp [sCont], by simp [sCont]; omega⟩
        rw [pcp_induced_prob_eq_of_act_one P (pcpScriptScheduler P script) _ _ 0 hact0,
          ite_eq_left rfl,
          pcpTrans_contT P sCont _ (by simp [sCont]) (by simp [sCont]; omega)]
        have hne0 : (0 : ℕ) ≠ 6 * P.length := by have := j.2; omega
        simp only [hne0, ↓reduceIte]
        exact_mod_cast wordScale_pos _
      let pref' := prefixScript ++ List.replicate j.1 0 ++ [1, 0]
      have hscript_eq : pref' ++ pcpScript (j' :: rest') = script := by
        simp [pref', script, pcpScript, List.append_assoc]
      have hlen' : pref'.length = prefixScript.length + j.1 + 1 + 1 := by simp [pref']; omega
      obtain ⟨qf, sf, hrf, h4f⟩ := ih (List.cons_ne_nil j' rest') pref'
      rw [hscript_eq, hlen'] at hrf
      exact ⟨qf, sf, DTMC.reachable_trans hrNext hrf, h4f⟩

private theorem pcp_script_lockstep (P : List (Domino Bool)) (script : List (Fin 3))
    (hk : 0 < P.length) :
    let D₂ := (pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => pcpScriptScheduler P script)
    let x₀ : Fin 2 → ℕ × Fin (6 * P.length + 2) :=
      Fin.cons (0, ⟨0, by omega⟩) (Fin.cons (0, ⟨3 * P.length, by omega⟩) Fin.elim0)
    D₂.pathProb x₀ (DTMC.untilEvent (fun _ => True)
        (fun y => ¬ D₂.satNQ y pcpLockstepNQ.toNQ)) = 0 := by
  intro D₂ x₀
  apply le_antisymm _ (D₂.pathProb_nonneg _ _)
  by_contra hpos
  push Not at hpos
  obtain ⟨w, hbad, _⟩ := (D₂.pathProb_until_pos_iff _ _ _).mp hpos
  have hinv : ∀ i : Fin (w.len + 1),
      let y := w.states i
      6 * P.length ≤ (y 0).2.1 ∨ 6 * P.length ≤ (y 1).2.1 ∨
        ((y 0).1 = (y 1).1 ∧ (y 0).2.1 < 3 * P.length ∧ (y 1).2.1 = (y 0).2.1 + 3 * P.length) := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      have h0 : w.states ⟨0, hi⟩ = x₀ := w.start_eq
      right; right; rw [h0]; simp [x₀, hk]
    | succ i ih =>
      have hstep := w.step_pos ⟨i, by omega⟩
      have hcast : (⟨i, by omega⟩ : Fin w.len).castSucc = ⟨i, by omega⟩ := rfl
      have hsucc : (⟨i, by omega⟩ : Fin w.len).succ = ⟨i + 1, hi⟩ := rfl
      rw [hcast, hsucc, MDP.hyperInducedProductDTMC_prob, Fin.prod_univ_two] at hstep
      have hpos0 : 0 < ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).prob
          (w.states ⟨i, by omega⟩ 0) (w.states ⟨i + 1, hi⟩ 0) := by
        by_contra hle; push Not at hle
        have h0 : ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).prob
            (w.states ⟨i, by omega⟩ 0) (w.states ⟨i + 1, hi⟩ 0) = 0 :=
          le_antisymm hle (DTMC.prob_nonneg _ _ _)
        rw [h0, zero_mul] at hstep; linarith
      have hpos1 : 0 < ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).prob
          (w.states ⟨i, by omega⟩ 1) (w.states ⟨i + 1, hi⟩ 1) := by
        by_contra hle; push Not at hle
        have h0 : ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).prob
            (w.states ⟨i, by omega⟩ 1) (w.states ⟨i + 1, hi⟩ 1) = 0 :=
          le_antisymm hle (DTMC.prob_nonneg _ _ _)
        rw [h0, mul_zero] at hstep; linarith
      have hterm_stay : ∀ (q q' : ℕ) (s s' : Fin (6 * P.length + 2)),
          6 * P.length ≤ s.1 →
          0 < ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).prob (q, s) (q', s') →
          6 * P.length ≤ s'.1 := by
        intro q q' s s' hge hp
        have hact0 := pcp_act_zero_eq_one P (pcpScriptScheduler P script) q s
          ⟨by omega, by omega⟩
        rw [pcp_induced_prob_eq_of_act_one P (pcpScriptScheduler P script) q s 0 hact0] at hp
        by_contra hlt; push Not at hlt
        have h0 : pcpTrans P s 0 s' = 0 := by
          rw [pcpTrans_of_term P s s' hge]; simp [show s'.1 ≠ s.1 by omega]
        split_ifs at hp <;> simp_all
      rcases ih (by omega) with ht0 | ht1 | ⟨hqeq, hlt3, hshift⟩
      · exact Or.inl (hterm_stay _ _ _ _ ht0 hpos0)
      · exact Or.inr (Or.inl (hterm_stay _ _ _ _ ht1 hpos1))
      · set s₀ : Fin (6 * P.length + 2) := (w.states ⟨i, by omega⟩ 0).2
        set s₁ : Fin (6 * P.length + 2) := (w.states ⟨i, by omega⟩ 1).2
        set q : ℕ := (w.states ⟨i, by omega⟩ 0).1
        set s'₀ : Fin (6 * P.length + 2) := (w.states ⟨i + 1, hi⟩ 0).2
        set s'₁ : Fin (6 * P.length + 2) := (w.states ⟨i + 1, hi⟩ 1).2
        set q'₀ : ℕ := (w.states ⟨i + 1, hi⟩ 0).1
        set q'₁ : ℕ := (w.states ⟨i + 1, hi⟩ 1).1
        have hq1_eq : (w.states ⟨i, by omega⟩ 1).1 = q := hqeq.symm
        by_cases hc : s₀.1 < P.length
        · have hc1 : 3 * P.length ≤ s₁.1 ∧ s₁.1 < 4 * P.length := by omega
          let a := script.getD q 0
          have hact0 : (pcpScriptScheduler P script).act q s₀ a = 1 :=
            pcpScriptScheduler_act_choose P script q s₀ (Or.inl hc) a rfl
          have hact1 : (pcpScriptScheduler P script).act q s₁ a = 1 :=
            pcpScriptScheduler_act_choose P script q s₁ (Or.inr hc1) a rfl
          have hp0' : 0 < ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).prob
              (q, s₀) (q'₀, s'₀) := hpos0
          have hp1' : 0 < ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).prob
              (q, s₁) (q'₁, s'₁) := by
            have h1eq : w.states ⟨i, by omega⟩ 1 = (q, s₁) := Prod.ext hq1_eq rfl
            rw [h1eq] at hpos1; exact hpos1
          rw [pcp_induced_prob_eq_of_act_one P (pcpScriptScheduler P script) q s₀ a hact0] at hp0'
          rw [pcp_induced_prob_eq_of_act_one P (pcpScriptScheduler P script) q s₁ a hact1] at hp1'
          have hq0' : q'₀ = q + 1 := by by_contra h; rw [ite_eq_right h] at hp0'; linarith
          have hq1' : q'₁ = q + 1 := by by_contra h; rw [ite_eq_right h] at hp1'; linarith
          rw [ite_eq_left hq0'] at hp0'; rw [ite_eq_left hq1'] at hp1'
          have ht0 : 0 < pcpTrans P s₀ a s'₀ := by exact_mod_cast hp0'
          have ht1 : 0 < pcpTrans P s₁ a s'₁ := by exact_mod_cast hp1'
          rw [pcpTrans_chooseB P s₁ s'₁ a hc1.1 hc1.2] at ht1
          have hsub : s₁.1 - 3 * P.length = s₀.1 := by omega
          rw [hsub] at ht1
          rw [pcpTrans_chooseT P s₀ s'₀ a hc] at ht0
          right; right
          change q'₀ = q'₁ ∧ s'₀.1 < 3 * P.length ∧ s'₁.1 = s'₀.1 + 3 * P.length
          refine ⟨by rw [hq0', hq1'], ?_, ?_⟩
          · rcases a with ⟨a, ha⟩
            interval_cases a
            · simp only [↓reduceIte] at ht0
              split_ifs at ht0 with heq
              · have := Nat.mod_lt (s₀.1 + 1) hk; omega
              · linarith
            · simp only [one_ne_zero, ↓reduceIte] at ht0
              split_ifs at ht0 <;> first | omega | linarith
            · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at ht0
              split_ifs at ht0 <;> first | omega | linarith
          · rcases a with ⟨a, ha⟩
            interval_cases a
            · simp only [↓reduceIte] at ht0 ht1
              split_ifs at ht0 <;> split_ifs at ht1 <;> first | omega | linarith
            · simp only [one_ne_zero, ↓reduceIte] at ht0 ht1
              split_ifs at ht0 <;> split_ifs at ht1 <;> first | omega | linarith
            · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at ht0 ht1
              split_ifs at ht0 <;> split_ifs at ht1 <;> first | omega | linarith
        · have hact0 : (pcpScriptScheduler P script).act q s₀ 0 = 1 :=
            pcp_act_zero_eq_one P (pcpScriptScheduler P script) q s₀ ⟨hc, by omega⟩
          have hact1 : (pcpScriptScheduler P script).act q s₁ 0 = 1 :=
            pcp_act_zero_eq_one P (pcpScriptScheduler P script) q s₁ ⟨by omega, by omega⟩
          have hp0' : 0 < ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).prob
              (q, s₀) (q'₀, s'₀) := hpos0
          have hp1' : 0 < ((pcpMDP P).inducedDTMC (pcpScriptScheduler P script)).prob
              (q, s₁) (q'₁, s'₁) := by
            have h1eq : w.states ⟨i, by omega⟩ 1 = (q, s₁) := Prod.ext hq1_eq rfl
            rw [h1eq] at hpos1; exact hpos1
          rw [pcp_induced_prob_eq_of_act_one P (pcpScriptScheduler P script) q s₀ 0 hact0] at hp0'
          rw [pcp_induced_prob_eq_of_act_one P (pcpScriptScheduler P script) q s₁ 0 hact1] at hp1'
          have hq0' : q'₀ = q + 1 := by by_contra h; rw [ite_eq_right h] at hp0'; linarith
          have hq1' : q'₁ = q + 1 := by by_contra h; rw [ite_eq_right h] at hp1'; linarith
          rw [ite_eq_left hq0'] at hp0'; rw [ite_eq_left hq1'] at hp1'
          have ht0 : 0 < pcpTrans P s₀ 0 s'₀ := by exact_mod_cast hp0'
          have ht1 : 0 < pcpTrans P s₁ 0 s'₁ := by exact_mod_cast hp1'
          by_cases hterm0 : 6 * P.length ≤ s'₀.1
          · exact Or.inl hterm0
          · by_cases hterm1 : 6 * P.length ≤ s'₁.1
            · exact Or.inr (Or.inl hterm1)
            · right; right
              change q'₀ = q'₁ ∧ s'₀.1 < 3 * P.length ∧ s'₁.1 = s'₀.1 + 3 * P.length
              refine ⟨by rw [hq0', hq1'], ?_, ?_⟩
              · by_cases h2 : s₀.1 < 2 * P.length
                · rw [pcpTrans_contT P s₀ s'₀ (by omega) h2] at ht0
                  dsimp only at ht0; split_ifs at ht0 <;> first | omega | linarith
                · rw [pcpTrans_stopT P s₀ s'₀ (by omega) hlt3] at ht0
                  dsimp only at ht0; split_ifs at ht0 <;> first | omega | linarith
              · by_cases h2 : s₀.1 < 2 * P.length
                · rw [pcpTrans_contT P s₀ s'₀ (by omega) h2] at ht0
                  rw [pcpTrans_contB P s₁ s'₁ (by omega) (by omega)] at ht1
                  dsimp only at ht0 ht1
                  split_ifs at ht0 <;> split_ifs at ht1 <;> first | omega | linarith
                · rw [pcpTrans_stopT P s₀ s'₀ (by omega) hlt3] at ht0
                  rw [pcpTrans_stopB P s₁ s'₁ (by omega) (by omega)] at ht1
                  dsimp only at ht0 ht1
                  split_ifs at ht0 <;> split_ifs at ht1 <;> first | omega | linarith
  apply hbad
  have hlast := hinv (Fin.last w.len)
  set y := w.states (Fin.last w.len)
  rw [DTMC.satNQ_pcpLockstepNQ_iff]
  simp only [D₂, MDP.hyperInducedProductDTMC_label_iff, pcpMDP_label_iff,
    pcpLabels_mem_six_iff, pcpLabels_mem_two_iff, pcpLabels_mem_three_iff, pcpLabels_mem_four_iff]
  rintro ⟨hnt0, hnt1⟩
  rcases hlast with h0 | h1 | ⟨_, hlt3, hshift⟩
  · exact (hnt0 h0).elim
  · exact (hnt1 h1).elim
  · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

end Forward

/-! ### Backward Direction: `HyperPCTLModelChecking → Solvable P` -/

section Backward

private theorem fin3_det_pair_of_no_cross {p q : Fin 3 → ℝ}
    (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a : Fin 3, p a = 1) (hq1 : ∑ a : Fin 3, q a = 1)
    (hcross : ∀ a b : Fin 3, a ≠ b → p a * q b = 0) :
    ∃ a : Fin 3, p a = 1 ∧ q a = 1 := by
  have hex : ∃ a : Fin 3, 0 < p a := by
    by_contra hall; push Not at hall
    have h0 : ∑ a : Fin 3, p a = 0 :=
      Finset.sum_eq_zero fun a _ => le_antisymm (hall a) (hp0 a)
    linarith
  obtain ⟨a, ha⟩ := hex
  have hqb : ∀ b : Fin 3, b ≠ a → q b = 0 := fun b hba =>
    (mul_eq_zero.mp (hcross a b hba.symm)).resolve_left (ne_of_gt ha)
  have hqa : q a = 1 := by
    rw [← hq1, Finset.sum_eq_single a (fun b _ hba => hqb b hba)
      (fun h => (h (Finset.mem_univ _)).elim)]
  have hpb : ∀ b : Fin 3, b ≠ a → p b = 0 := fun b hba => by
    have h0 := hcross b a hba
    rw [hqa, mul_one] at h0; exact h0
  have hpa : p a = 1 := by
    rw [← hp1, Finset.sum_eq_single a (fun b _ hba => hpb b hba)
      (fun h => (h (Finset.mem_univ _)).elim)]
  exact ⟨a, hpa, hqa⟩

/-- Tag for the active paired state in the backward PCP trace extraction. -/
private inductive PCPTag (k : ℕ) where
  | choose : Fin k → PCPTag k
  | cont : Fin k → PCPTag k
  | stop : Fin k → PCPTag k

private def PCPTag.topState {k : ℕ} : PCPTag k → Fin (6 * k + 2)
  | .choose i => ⟨i.1, by omega⟩
  | .cont i => ⟨k + i.1, by omega⟩
  | .stop i => ⟨2 * k + i.1, by omega⟩

private def PCPTag.botState {k : ℕ} : PCPTag k → Fin (6 * k + 2)
  | .choose i => ⟨3 * k + i.1, by omega⟩
  | .cont i => ⟨4 * k + i.1, by omega⟩
  | .stop i => ⟨5 * k + i.1, by omega⟩

private noncomputable def pcpActiveTrace (P : List (Domino Bool)) (hk : 0 < P.length)
    (σ : Scheduler.{0} (pcpMDP P)) :
    ℕ → Option ((σ.Mode × σ.Mode) × PCPTag P.length)
  | 0 => some ((σ.init ⟨0, by omega⟩, σ.init ⟨3 * P.length, by omega⟩), .choose ⟨0, hk⟩)
  | t + 1 =>
    match pcpActiveTrace P hk σ t with
    | none => none
    | some ((q₁, q₂), tag) =>
      let q'₁ := σ.modef q₁ tag.topState
      let q'₂ := σ.modef q₂ tag.botState
      match tag with
      | .choose i =>
        by classical
           exact
             if σ.act q₁ tag.topState 0 = 1 then
               some ((q'₁, q'₂), .choose ⟨(i.1 + 1) % P.length, Nat.mod_lt _ hk⟩)
             else if σ.act q₁ tag.topState 1 = 1 then
               some ((q'₁, q'₂), .cont i)
             else
               some ((q'₁, q'₂), .stop i)
      | .cont _ => some ((q'₁, q'₂), .choose ⟨0, hk⟩)
      | .stop _ => none

private theorem pcp_pair_det_at_choose (P : List (Domino Bool)) (hk : 0 < P.length)
    (σ : Scheduler.{0} (pcpMDP P))
    (hlock : ∀ y : Fin 2 → σ.Mode × Fin (6 * P.length + 2),
      ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).Reachable
        (Fin.cons (σ.init ⟨0, by omega⟩, ⟨0, by omega⟩)
          (Fin.cons (σ.init ⟨3 * P.length, by omega⟩, ⟨3 * P.length, by omega⟩) Fin.elim0)) y →
      ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).satNQ y
        pcpLockstepNQ.toNQ)
    (q₁ q₂ : σ.Mode) (i : Fin P.length)
    (hreach : ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).Reachable
      (Fin.cons (σ.init ⟨0, by omega⟩, ⟨0, by omega⟩)
        (Fin.cons (σ.init ⟨3 * P.length, by omega⟩, ⟨3 * P.length, by omega⟩) Fin.elim0))
      (Fin.cons (q₁, (PCPTag.choose i).topState)
        (Fin.cons (q₂, (PCPTag.choose i).botState) Fin.elim0))) :
    ∃ a : Fin 3,
      σ.act q₁ (PCPTag.choose i).topState a = 1 ∧
      σ.act q₂ (PCPTag.choose i).botState a = 1 := by
  let D₂ := (pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)
  let s₁ := (PCPTag.choose i).topState
  let s₂ := (PCPTag.choose i).botState
  refine fin3_det_pair_of_no_cross (σ.act_nonneg q₁ s₁)
    (σ.sum_act_eq_one q₁ s₁) (σ.sum_act_eq_one q₂ s₂) fun a b hab => ?_
  by_contra hne
  have ha : 0 < σ.act q₁ s₁ a := by
    rcases eq_or_lt_of_le (σ.act_nonneg q₁ s₁ a) with h0 | hp
    · exact (hne (by rw [← h0, zero_mul])).elim
    · exact hp
  have hb : 0 < σ.act q₂ s₂ b := by
    rcases eq_or_lt_of_le (σ.act_nonneg q₂ s₂ b) with h0 | hp
    · exact (hne (by rw [← h0, mul_zero])).elim
    · exact hp
  let nextT : Fin 3 → Fin (6 * P.length + 2) := fun c =>
    if c = 0 then ⟨(i.1 + 1) % P.length, by have := Nat.mod_lt (i.1 + 1) hk; omega⟩
    else if c = 1 then ⟨P.length + i.1, by omega⟩
    else ⟨2 * P.length + i.1, by omega⟩
  let nextB : Fin 3 → Fin (6 * P.length + 2) := fun c =>
    if c = 0 then ⟨3 * P.length + (i.1 + 1) % P.length, by have := Nat.mod_lt (i.1 + 1) hk; omega⟩
    else if c = 1 then ⟨4 * P.length + i.1, by omega⟩
    else ⟨5 * P.length + i.1, by omega⟩
  let y' : Fin 2 → σ.Mode × Fin (6 * P.length + 2) :=
    Fin.cons (σ.modef q₁ s₁, nextT a) (Fin.cons (σ.modef q₂ s₂, nextB b) Fin.elim0)
  have hstep : 0 < D₂.prob (Fin.cons (q₁, s₁) (Fin.cons (q₂, s₂) Fin.elim0)) y' := by
    rw [MDP.hyperInducedProductDTMC_prob, Fin.prod_univ_two]
    refine mul_pos ?_ ?_
    · classical
      simp only [y', Fin.cons_zero]
      rw [MDP.inducedDTMC_prob, ite_eq_left rfl]
      have hterm : σ.act q₁ s₁ a * (pcpMDP P).trans s₁ a (nextT a) ≤
          ∑ c : Fin 3, σ.act q₁ s₁ c * (pcpMDP P).trans s₁ c (nextT a) :=
        Finset.single_le_sum (f := fun c => σ.act q₁ s₁ c * (pcpMDP P).trans s₁ c (nextT a))
          (fun c _ => mul_nonneg (σ.act_nonneg _ _ _) (MDP.trans_nonneg _ _ _ _))
          (Finset.mem_univ a)
      have hta : (pcpMDP P).trans s₁ a (nextT a) = 1 := by
        rw [pcpMDP_trans, pcpTrans_chooseT P s₁ (nextT a) a (by simp [s₁, PCPTag.topState, i.2])]
        rcases a with ⟨a, ha'⟩; interval_cases a <;> simp [s₁, PCPTag.topState, nextT]
      rw [hta, mul_one] at hterm; linarith
    · classical
      simp only [y', Fin.cons_one, Fin.cons_zero]
      rw [MDP.inducedDTMC_prob, ite_eq_left rfl]
      have hterm : σ.act q₂ s₂ b * (pcpMDP P).trans s₂ b (nextB b) ≤
          ∑ c : Fin 3, σ.act q₂ s₂ c * (pcpMDP P).trans s₂ c (nextB b) :=
        Finset.single_le_sum (f := fun c => σ.act q₂ s₂ c * (pcpMDP P).trans s₂ c (nextB b))
          (fun c _ => mul_nonneg (σ.act_nonneg _ _ _) (MDP.trans_nonneg _ _ _ _))
          (Finset.mem_univ b)
      have htb : (pcpMDP P).trans s₂ b (nextB b) = 1 := by
        rw [pcpMDP_trans]
        rw [pcpTrans_chooseB P s₂ (nextB b) b (by simp [s₂, PCPTag.botState])
          (by simp [s₂, PCPTag.botState]; omega)]
        have hsub : s₂.1 - 3 * P.length = i.1 := by simp [s₂, PCPTag.botState]
        rw [hsub]
        rcases b with ⟨b, hb'⟩; interval_cases b <;> simp [nextB]
      rw [htb, mul_one] at hterm; linarith
  have hsat := hlock y' (DTMC.reachable_step hreach hstep)
  rw [DTMC.satNQ_pcpLockstepNQ_iff] at hsat
  simp only [MDP.hyperInducedProductDTMC_label_iff, pcpMDP_label_iff, y',
    Fin.cons_zero, Fin.cons_one, pcpLabels_mem_six_iff, pcpLabels_mem_two_iff,
    pcpLabels_mem_three_iff, pcpLabels_mem_four_iff] at hsat
  have hm := Nat.mod_lt (i.1 + 1) hk
  have hnt0 : ¬ 6 * P.length ≤ (nextT a).1 := by
    rcases a with ⟨a, ha'⟩; interval_cases a <;> simp [nextT] <;> omega
  have hnt1 : ¬ 6 * P.length ≤ (nextB b).1 := by
    rcases b with ⟨b, hb'⟩; interval_cases b <;> simp [nextB] <;> omega
  obtain ⟨⟨h2l, _⟩, ⟨h3l, _⟩, ⟨h4l, _⟩⟩ := hsat ⟨hnt0, hnt1⟩
  rcases a with ⟨a, ha'⟩; rcases b with ⟨b, hb'⟩
  interval_cases a <;> interval_cases b
  all_goals try exact (hab rfl).elim
  all_goals
    simp only [nextT, nextB, Fin.ext_iff, Fin.val_zero, Fin.val_one] at h2l h3l h4l
    norm_num at h2l h3l h4l
  · have := h2l (Or.inl hm); omega
  · have := h2l (Or.inl hm); omega
  · have := h3l (Or.inl (by omega)); omega
  · have := h3l (Or.inl (by omega)); omega
  · have := h4l (Or.inl (by omega)); omega
  · have := h4l (Or.inl (by omega)); omega

private theorem fin3_act_ne_one {P : List (Domino Bool)} {σ : Scheduler.{0} (pcpMDP P)}
    {q : σ.Mode} {s : Fin (6 * P.length + 2)} {a b : Fin 3} (hab : a ≠ b) (ha : σ.act q s a = 1) :
    σ.act q s b ≠ 1 := by
  intro hb
  have hle : σ.act q s a + σ.act q s b ≤ ∑ c : Fin 3, σ.act q s c := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (s := ({a, b} : Finset (Fin 3)))
      (t := Finset.univ) (Finset.subset_univ _) (fun c _ _ => σ.act_nonneg q s c)
    simpa [Finset.sum_pair hab] using this
  linarith [σ.sum_act_eq_one q s]

private theorem pcpActiveTrace_reachable (P : List (Domino Bool)) (hk : 0 < P.length)
    (σ : Scheduler.{0} (pcpMDP P))
    (hlock : ∀ y : Fin 2 → σ.Mode × Fin (6 * P.length + 2),
      ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).Reachable
        (Fin.cons (σ.init ⟨0, by omega⟩, ⟨0, by omega⟩)
          (Fin.cons (σ.init ⟨3 * P.length, by omega⟩, ⟨3 * P.length, by omega⟩) Fin.elim0)) y →
      ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).satNQ y
        pcpLockstepNQ.toNQ) :
    ∀ t q₁ q₂ tag, pcpActiveTrace P hk σ t = some ((q₁, q₂), tag) →
      ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).Reachable
        (Fin.cons (σ.init ⟨0, by omega⟩, ⟨0, by omega⟩)
          (Fin.cons (σ.init ⟨3 * P.length, by omega⟩, ⟨3 * P.length, by omega⟩) Fin.elim0))
        (Fin.cons (q₁, tag.topState) (Fin.cons (q₂, tag.botState) Fin.elim0)) := by
  intro t
  induction t with
  | zero =>
    intro q₁ q₂ tag ht
    simp only [pcpActiveTrace, Option.some.injEq, Prod.mk.injEq] at ht
    rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩; exact DTMC.reachable_refl _ _
  | succ t ih =>
    intro q₁ q₂ tag ht
    simp only [pcpActiveTrace] at ht
    cases hprev : pcpActiveTrace P hk σ t with
    | none => simp [hprev] at ht
    | some val =>
      rcases val with ⟨⟨p₁, p₂⟩, ptag⟩
      simp only [hprev] at ht
      have hreach := ih p₁ p₂ ptag hprev
      cases ptag with
      | choose i =>
        obtain ⟨a, ha1, ha2⟩ := pcp_pair_det_at_choose P hk σ hlock p₁ p₂ i hreach
        dsimp only at ht
        refine DTMC.reachable_step hreach ?_
        rw [MDP.hyperInducedProductDTMC_prob, Fin.prod_univ_two]
        rcases a with ⟨a, ha'⟩
        interval_cases a
        · change σ.act _ _ 0 = 1 at ha1; change σ.act _ _ 0 = 1 at ha2
          simp only [ha1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
          refine mul_pos ?_ ?_
          · rw [Fin.cons_zero, Fin.cons_zero, pcp_induced_prob_eq_of_act_one P σ _ _ 0 ha1,
              ite_eq_left rfl, pcpTrans_chooseT P _ _ 0 (by simp [PCPTag.topState, i.2])]
            simp [PCPTag.topState]
          · simp only [Fin.cons_one, Fin.cons_zero]
            rw [pcp_induced_prob_eq_of_act_one P σ _ _ 0 ha2, ite_eq_left rfl,
              pcpTrans_chooseB P _ _ 0 (by simp [PCPTag.botState])
                (by simp [PCPTag.botState]; omega)]; simp [PCPTag.botState]
        · change σ.act _ _ 1 = 1 at ha1; change σ.act _ _ 1 = 1 at ha2
          have h0ne := fin3_act_ne_one (by decide : (1 : Fin 3) ≠ 0) ha1
          simp only [h0ne, ha1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
          refine mul_pos ?_ ?_
          · rw [Fin.cons_zero, Fin.cons_zero, pcp_induced_prob_eq_of_act_one P σ _ _ 1 ha1,
              ite_eq_left rfl, pcpTrans_chooseT P _ _ 1 (by simp [PCPTag.topState, i.2])]
            simp [PCPTag.topState]
          · simp only [Fin.cons_one, Fin.cons_zero]
            rw [pcp_induced_prob_eq_of_act_one P σ _ _ 1 ha2, ite_eq_left rfl,
              pcpTrans_chooseB P _ _ 1 (by simp [PCPTag.botState])
                (by simp [PCPTag.botState]; omega)]; simp [PCPTag.botState]
        · change σ.act _ _ 2 = 1 at ha1; change σ.act _ _ 2 = 1 at ha2
          have h0ne := fin3_act_ne_one (by decide : (2 : Fin 3) ≠ 0) ha1
          have h1ne := fin3_act_ne_one (by decide : (2 : Fin 3) ≠ 1) ha1
          simp only [h0ne, h1ne, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
          refine mul_pos ?_ ?_
          · rw [Fin.cons_zero, Fin.cons_zero, pcp_induced_prob_eq_of_act_one P σ _ _ 2 ha1,
              ite_eq_left rfl, pcpTrans_chooseT P _ _ 2 (by simp [PCPTag.topState, i.2])]
            simp [PCPTag.topState]
          · simp only [Fin.cons_one, Fin.cons_zero]
            rw [pcp_induced_prob_eq_of_act_one P σ _ _ 2 ha2, ite_eq_left rfl,
              pcpTrans_chooseB P _ _ 2 (by simp [PCPTag.botState])
                (by simp [PCPTag.botState]; omega)]; simp [PCPTag.botState]
      | cont i =>
        simp only [Option.some.injEq, Prod.mk.injEq] at ht
        rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
        refine DTMC.reachable_step hreach ?_
        rw [MDP.hyperInducedProductDTMC_prob, Fin.prod_univ_two]
        have hact1 := pcp_act_zero_eq_one P σ p₁ (PCPTag.cont i).topState
          ⟨by simp [PCPTag.topState], by simp [PCPTag.topState]; omega⟩
        have hact2 := pcp_act_zero_eq_one P σ p₂ (PCPTag.cont i).botState
          ⟨by simp [PCPTag.botState]; omega, by simp [PCPTag.botState]⟩
        refine mul_pos ?_ ?_
        · rw [Fin.cons_zero, Fin.cons_zero, pcp_induced_prob_eq_of_act_one P σ _ _ 0 hact1,
            ite_eq_left rfl,
            pcpTrans_contT P _ _ (by simp [PCPTag.topState]) (by simp [PCPTag.topState]; omega)]
          have hne : (0 : ℕ) ≠ 6 * P.length := by omega
          simp only [PCPTag.topState, hne, ↓reduceIte]
          exact_mod_cast wordScale_pos _
        · simp only [Fin.cons_one, Fin.cons_zero]
          rw [pcp_induced_prob_eq_of_act_one P σ _ _ 0 hact2, ite_eq_left rfl,
            pcpTrans_contB P _ _ (by simp [PCPTag.botState]) (by simp [PCPTag.botState]; omega)]
          have hne : 3 * P.length ≠ 6 * P.length := by omega
          simp only [PCPTag.botState, Nat.add_zero, hne, ↓reduceIte]
          exact_mod_cast wordScale_pos _
      | stop i => simp at ht

private theorem pcpActiveTrace_tracks_top_paths (P : List (Domino Bool)) (hk : 0 < P.length)
    (σ : Scheduler.{0} (pcpMDP P))
    (hlock : ∀ y : Fin 2 → σ.Mode × Fin (6 * P.length + 2),
      ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).Reachable
        (Fin.cons (σ.init ⟨0, by omega⟩, ⟨0, by omega⟩)
          (Fin.cons (σ.init ⟨3 * P.length, by omega⟩, ⟨3 * P.length, by omega⟩) Fin.elim0)) y →
      ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).satNQ y
        pcpLockstepNQ.toNQ)
    (w : DTMC.FinitePath ((pcpMDP P).inducedDTMC σ)
      (σ.init ⟨0, by omega⟩, ⟨0, by omega⟩)) :
    ∀ (t : ℕ) (ht : t ≤ w.len),
      6 * P.length ≤ (w.states ⟨t, by omega⟩).2.1 ∨
      pcpActiveTrace P hk σ t = none ∨
      ∃ q₁ q₂ tag, pcpActiveTrace P hk σ t = some ((q₁, q₂), tag) ∧
        w.states ⟨t, by omega⟩ = (q₁, tag.topState) := by
  intro t
  induction t with
  | zero =>
    intro _; right; right
    exact ⟨σ.init ⟨0, by omega⟩, σ.init ⟨3 * P.length, by omega⟩, .choose ⟨0, hk⟩, rfl, w.start_eq⟩
  | succ t ih =>
    intro ht
    have hstep := w.step_pos ⟨t, by omega⟩
    have hcast : (⟨t, by omega⟩ : Fin w.len).castSucc = ⟨t, by omega⟩ := rfl
    have hsucc : (⟨t, by omega⟩ : Fin w.len).succ = ⟨t + 1, by omega⟩ := rfl
    rw [hcast, hsucc] at hstep
    rcases ih (by omega) with hterm | hnone | ⟨q₁, q₂, tag, htr, hst⟩
    · left
      have hact0 := pcp_act_zero_eq_one P σ (w.states ⟨t, by omega⟩).1 (w.states ⟨t, by omega⟩).2
        ⟨by omega, by omega⟩
      rw [pcp_induced_prob_eq_of_act_one P σ _ _ 0 hact0] at hstep
      by_contra hlt; push Not at hlt
      have h0 : pcpTrans P (w.states ⟨t, by omega⟩).2 0 (w.states ⟨t + 1, by omega⟩).2 = 0 := by
        rw [pcpTrans_of_term P _ _ hterm]; simp [show (w.states ⟨t + 1, by omega⟩).2.1 ≠
          (w.states ⟨t, by omega⟩).2.1 by omega]
      split_ifs at hstep <;> simp_all
    · right; left; simp [pcpActiveTrace, hnone]
    · have hreach := pcpActiveTrace_reachable P hk σ hlock t q₁ q₂ tag htr
      cases tag with
      | stop i => right; left; simp [pcpActiveTrace, htr]
      | choose i =>
        obtain ⟨a, ha1, _⟩ := pcp_pair_det_at_choose P hk σ hlock q₁ q₂ i hreach
        rw [hst, pcp_induced_prob_eq_of_act_one P σ q₁ _ a ha1] at hstep
        have hq' : (w.states ⟨t + 1, by omega⟩).1 = σ.modef q₁ (PCPTag.choose i).topState := by
          by_contra h; rw [ite_eq_right h] at hstep; linarith
        rw [ite_eq_left hq'] at hstep
        have htp : 0 < pcpTrans P (PCPTag.choose i).topState a (w.states ⟨t + 1, by omega⟩).2 := by
          exact_mod_cast hstep
        right; right
        rw [pcpTrans_chooseT P _ _ a (by simp [PCPTag.topState, i.2])] at htp
        simp only [PCPTag.topState] at htp
        rcases a with ⟨a, ha'⟩
        interval_cases a
        · change σ.act _ _ 0 = 1 at ha1
          simp only [↓reduceIte] at htp
          have hs' : (w.states ⟨t + 1, by omega⟩).2.1 = (i.1 + 1) % P.length := by
            by_cases heq : (w.states ⟨t + 1, by omega⟩).2.1 = (i.1 + 1) % P.length
            · exact heq
            · simp [heq] at htp
          exact ⟨σ.modef q₁ (PCPTag.choose i).topState, σ.modef q₂ (PCPTag.choose i).botState,
            .choose ⟨(i.1 + 1) % P.length, Nat.mod_lt _ hk⟩,
            by simp [pcpActiveTrace, htr, ha1], Prod.ext hq' (Fin.ext hs')⟩
        · change σ.act _ _ 1 = 1 at ha1
          have h0ne := fin3_act_ne_one (by decide : (1 : Fin 3) ≠ 0) ha1
          simp only [one_ne_zero, ↓reduceIte] at htp
          have hs' : (w.states ⟨t + 1, by omega⟩).2.1 = P.length + i.1 := by
            by_cases heq : (w.states ⟨t + 1, by omega⟩).2.1 = P.length + i.1
            · exact heq
            · simp [heq] at htp
          exact ⟨σ.modef q₁ (PCPTag.choose i).topState, σ.modef q₂ (PCPTag.choose i).botState,
            .cont i, by simp [pcpActiveTrace, htr, h0ne, ha1], Prod.ext hq' (Fin.ext hs')⟩
        · change σ.act _ _ 2 = 1 at ha1
          have h0ne := fin3_act_ne_one (by decide : (2 : Fin 3) ≠ 0) ha1
          have h1ne := fin3_act_ne_one (by decide : (2 : Fin 3) ≠ 1) ha1
          simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at htp
          have hs' : (w.states ⟨t + 1, by omega⟩).2.1 = 2 * P.length + i.1 := by
            by_cases heq : (w.states ⟨t + 1, by omega⟩).2.1 = 2 * P.length + i.1
            · exact heq
            · simp [heq] at htp
          exact ⟨σ.modef q₁ (PCPTag.choose i).topState, σ.modef q₂ (PCPTag.choose i).botState,
            .stop i, by simp [pcpActiveTrace, htr, h0ne, h1ne], Prod.ext hq' (Fin.ext hs')⟩
      | cont i =>
        have hact0 := pcp_act_zero_eq_one P σ q₁ (PCPTag.cont i).topState
          ⟨by simp [PCPTag.topState], by simp [PCPTag.topState]; omega⟩
        rw [hst, pcp_induced_prob_eq_of_act_one P σ q₁ _ 0 hact0] at hstep
        have hq' : (w.states ⟨t + 1, by omega⟩).1 = σ.modef q₁ (PCPTag.cont i).topState := by
          by_contra h; rw [ite_eq_right h] at hstep; linarith
        rw [ite_eq_left hq'] at hstep
        have htp : 0 < pcpTrans P (PCPTag.cont i).topState 0 (w.states ⟨t + 1, by omega⟩).2 := by
          exact_mod_cast hstep
        by_cases hterm' : 6 * P.length ≤ (w.states ⟨t + 1, by omega⟩).2.1
        · exact Or.inl hterm'
        · right; right
          rw [pcpTrans_contT P _ _ (by simp [PCPTag.topState])
            (by simp [PCPTag.topState]; omega)] at htp
          dsimp only at htp
          have hs0 : (w.states ⟨t + 1, by omega⟩).2.1 = 0 := by
            have h6 : (w.states ⟨t + 1, by omega⟩).2.1 ≠ 6 * P.length := by omega
            have h61 : (w.states ⟨t + 1, by omega⟩).2.1 ≠ 6 * P.length + 1 := by omega
            by_cases hz : (w.states ⟨t + 1, by omega⟩).2.1 = 0
            · exact hz
            · simp [h6, hz, h61] at htp
          exact ⟨σ.modef q₁ (PCPTag.cont i).topState, σ.modef q₂ (PCPTag.cont i).botState,
            .choose ⟨0, hk⟩, by simp [pcpActiveTrace, htr], Prod.ext hq' (Fin.ext hs0)⟩

/-- Extract the nonempty domino index sequence from step `T - d` through stopping step `T`. -/
private noncomputable def pcpSuffixIndices (P : List (Domino Bool)) (hk : 0 < P.length)
    (σ : Scheduler.{0} (pcpMDP P)) (T : ℕ) : ℕ → List (Fin P.length)
  | 0 => match pcpActiveTrace P hk σ T with | some (_, .stop i) => [i] | _ => []
  | d + 1 =>
    match pcpActiveTrace P hk σ (T - (d + 1)) with
    | some (_, .cont i) => i :: pcpSuffixIndices P hk σ T d
    | _ => pcpSuffixIndices P hk σ T d

private theorem pcpSuffixIndices_ne_nil (P : List (Domino Bool)) (hk : 0 < P.length)
    (σ : Scheduler.{0} (pcpMDP P)) (T q₁ q₂ i)
    (hT : pcpActiveTrace P hk σ T = some ((q₁, q₂), .stop i)) (d : ℕ) :
    pcpSuffixIndices P hk σ T d ≠ [] := by
  induction d with
  | zero => simp [pcpSuffixIndices, hT]
  | succ d ih =>
    unfold pcpSuffixIndices
    cases pcpActiveTrace P hk σ (T - (d + 1)) with
    | none => exact ih
    | some val => rcases val with ⟨_, tag⟩; cases tag <;> simp [ih]

private theorem pcpActiveTrace_win_prob (P : List (Domino Bool)) (hk : 0 < P.length)
    (σ : Scheduler.{0} (pcpMDP P))
    (hlock : ∀ y : Fin 2 → σ.Mode × Fin (6 * P.length + 2),
      ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).Reachable
        (Fin.cons (σ.init ⟨0, by omega⟩, ⟨0, by omega⟩)
          (Fin.cons (σ.init ⟨3 * P.length, by omega⟩, ⟨3 * P.length, by omega⟩) Fin.elim0)) y →
      ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).satNQ y
        pcpLockstepNQ.toNQ)
    (T qT₁ qT₂ iT) (hT : pcpActiveTrace P hk σ T = some ((qT₁, qT₂), .stop iT)) :
    ∀ (d : ℕ), d ≤ T →
      ∃ q₁ q₂ tag,
        pcpActiveTrace P hk σ (T - d) = some ((q₁, q₂), tag) ∧
        ((pcpMDP P).inducedDTMC σ).pathProb (q₁, tag.topState)
          (DTMC.untilEvent (fun _ => True) (fun x => x.2.1 = 6 * P.length)) =
          (wordVal (tops ((pcpSuffixIndices P hk σ T d).map P.get)) : ℝ) ∧
        ((pcpMDP P).inducedDTMC σ).pathProb (q₂, tag.botState)
          (DTMC.untilEvent (fun _ => True) (fun x => x.2.1 = 6 * P.length)) =
          (wordVal (bottoms ((pcpSuffixIndices P hk σ T d).map P.get)) : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨qT₁, qT₂, .stop iT, by simpa using hT, ?_, ?_⟩
    · simpa [pcpSuffixIndices, hT, PCPTag.topState] using
        pcp_until_prob_pickedStop P σ qT₁ iT false
    · simpa [pcpSuffixIndices, hT, PCPTag.botState] using
        pcp_until_prob_pickedStop P σ qT₂ iT true
  | succ d ih =>
    intro hd
    obtain ⟨qn₁, qn₂, ntag, hnext, hwin1, hwin2⟩ := ih (by omega)
    have hsucc : T - (d + 1) + 1 = T - d := by omega
    rw [← hsucc] at hnext
    cases hcur : pcpActiveTrace P hk σ (T - (d + 1)) with
    | none => simp [pcpActiveTrace, hcur] at hnext
    | some val =>
      rcases val with ⟨⟨q₁, q₂⟩, tag⟩
      have hreach := pcpActiveTrace_reachable P hk σ hlock (T - (d + 1)) q₁ q₂ tag hcur
      refine ⟨q₁, q₂, tag, rfl, ?_⟩
      cases tag with
      | stop j => simp [pcpActiveTrace, hcur] at hnext
      | choose j =>
        obtain ⟨a, ha1, ha2⟩ := pcp_pair_det_at_choose P hk σ hlock q₁ q₂ j hreach
        simp only [pcpActiveTrace, hcur] at hnext
        have hnot1 : (PCPTag.choose j).topState.1 ≠ 6 * P.length := by simp [PCPTag.topState]; omega
        have hnot2 : (PCPTag.choose j).botState.1 ≠ 6 * P.length := by simp [PCPTag.botState]; omega
        have hsuf : pcpSuffixIndices P hk σ T (d + 1) = pcpSuffixIndices P hk σ T d := by
          simp [pcpSuffixIndices, hcur]
        rcases a with ⟨a, ha'⟩
        interval_cases a
        · change σ.act _ _ 0 = 1 at ha1; change σ.act _ _ 0 = 1 at ha2
          simp only [ha1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hnext
          rcases hnext with ⟨⟨rfl, rfl⟩, rfl⟩; rw [hsuf]
          exact ⟨hwin1 ▸ pcp_until_prob_step_det P σ q₁ _ _ 0 ha1
              (pcpTrans_choose_det P hk j 0 false) _ hnot1,
            hwin2 ▸ pcp_until_prob_step_det P σ q₂ _ _ 0 ha2
              (pcpTrans_choose_det P hk j 0 true) _ hnot2⟩
        · change σ.act _ _ 1 = 1 at ha1; change σ.act _ _ 1 = 1 at ha2
          have h0ne := fin3_act_ne_one (by decide : (1 : Fin 3) ≠ 0) ha1
          simp only [h0ne, ha1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hnext
          rcases hnext with ⟨⟨rfl, rfl⟩, rfl⟩; rw [hsuf]
          exact ⟨hwin1 ▸ pcp_until_prob_step_det P σ q₁ _ _ 1 ha1
              (pcpTrans_choose_det P hk j 1 false) _ hnot1,
            hwin2 ▸ pcp_until_prob_step_det P σ q₂ _ _ 1 ha2
              (pcpTrans_choose_det P hk j 1 true) _ hnot2⟩
        · change σ.act _ _ 2 = 1 at ha1; change σ.act _ _ 2 = 1 at ha2
          have h0ne := fin3_act_ne_one (by decide : (2 : Fin 3) ≠ 0) ha1
          have h1ne := fin3_act_ne_one (by decide : (2 : Fin 3) ≠ 1) ha1
          simp only [h0ne, h1ne, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hnext
          rcases hnext with ⟨⟨rfl, rfl⟩, rfl⟩; rw [hsuf]
          exact ⟨hwin1 ▸ pcp_until_prob_step_det P σ q₁ _ _ 2 ha1
              (pcpTrans_choose_det P hk j 2 false) _ hnot1,
            hwin2 ▸ pcp_until_prob_step_det P σ q₂ _ _ 2 ha2
              (pcpTrans_choose_det P hk j 2 true) _ hnot2⟩
      | cont j =>
        simp only [pcpActiveTrace, hcur, Option.some.injEq, Prod.mk.injEq] at hnext
        rcases hnext with ⟨⟨rfl, rfl⟩, rfl⟩
        have hsuf : pcpSuffixIndices P hk σ T (d + 1) = j :: pcpSuffixIndices P hk σ T d := by
          simp [pcpSuffixIndices, hcur]
        rw [hsuf]
        constructor
        · have h := pcp_until_prob_pickedCont P σ q₁ j false
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          change ((pcpMDP P).inducedDTMC σ).pathProb (q₁, ⟨P.length + j.1, by omega⟩) _ = _
          rw [h]
          change _ + _ * ((pcpMDP P).inducedDTMC σ).pathProb
            (σ.modef q₁ (PCPTag.cont j).topState, (PCPTag.choose ⟨0, hk⟩).topState) _ = _
          rw [hwin1]; simp [wordVal_append]
        · have h := pcp_until_prob_pickedCont P σ q₂ j true
          simp only [↓reduceIte] at h
          change ((pcpMDP P).inducedDTMC σ).pathProb (q₂, ⟨4 * P.length + j.1, by omega⟩) _ = _
          rw [h]
          change _ + _ * ((pcpMDP P).inducedDTMC σ).pathProb
            (σ.modef q₂ (PCPTag.cont j).botState, (PCPTag.choose ⟨0, hk⟩).botState) _ = _
          rw [hwin2]; simp [wordVal_append]

end Backward

/-! ### Reduction Equivalence and Theorem 1 -/

section MainTheorems

/-- **Reduction Faithfulness**: A binary PCP instance `P` is solvable if and only if
`pcpToRatMDP P` satisfies `pcpHyperPCTLFormula`. -/
theorem solvable_iff_pcpRatMDP_satisfies_hyperPCTL (P : List (Domino Bool)) :
    Solvable P ↔ HyperPCTLModelChecking (pcpToRatMDP P, pcpHyperPCTLFormula) := by
  rw [hyperPCTLModelChecking_pcp_iff, pcpMDP_satisfiesHyperPCTL_pcpFormula_iff]
  constructor
  · intro hsol
    rw [solvable_iff_exists_indices] at hsol
    rcases hsol with ⟨is, hne, hmatch⟩
    have hk : 0 < P.length := by
      cases is with
      | nil => exact (hne rfl).elim
      | cons j _ => exact Nat.pos_of_ne_zero (by intro h; have := j.2; omega)
    refine ⟨pcpScriptScheduler P (pcpScript is), ⟨0, by omega⟩, ⟨3 * P.length, by omega⟩, ?_⟩
    rw [DTMC.satNQ_pcpBodyNQ_iff]
    simp only [MDP.hyperInducedProductDTMC_label_iff, pcpMDP_label_iff, Fin.cons_zero,
      Fin.cons_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [pcpLabels_mem_zero_iff]; exact ⟨rfl, hk⟩
    · rw [pcpLabels_mem_one_iff]; exact ⟨rfl, hk⟩
    · exact pcp_script_lockstep P (pcpScript is) hk
    · rw [hyperProduct_until_proj (pcpMDP P) (pcpScriptScheduler P (pcpScript is)) _ 0
        (fun x => 4 ∈ pcpLabels P x.2), Fin.cons_zero, DTMC.pathProb_until_pos_iff]
      obtain ⟨w, h4⟩ := pcp_script_reaches_stop P is hne []
      exact ⟨w, h4, fun _ => trivial⟩
    · have hl := hyperProduct_until_proj (pcpMDP P) (pcpScriptScheduler P (pcpScript is))
        (Fin.cons (0, ⟨0, by omega⟩) (Fin.cons (0, ⟨3 * P.length, by omega⟩) Fin.elim0)) 0
        (fun x => 5 ∈ pcpLabels P x.2)
      have hr := hyperProduct_until_proj (pcpMDP P) (pcpScriptScheduler P (pcpScript is))
        (Fin.cons (0, ⟨0, by omega⟩) (Fin.cons (0, ⟨3 * P.length, by omega⟩) Fin.elim0)) 1
        (fun x => 5 ∈ pcpLabels P x.2)
      simp only [Fin.cons_zero, Fin.cons_one] at hl hr
      change ((pcpMDP P).hyperInducedProductDTMC
          (fun _ : Fin 2 => pcpScriptScheduler P (pcpScript is))).pathProb _
          (DTMC.untilEvent (fun _ => True) (fun y => 5 ∈ pcpLabels P (y 0).2)) =
        ((pcpMDP P).hyperInducedProductDTMC
          (fun _ : Fin 2 => pcpScriptScheduler P (pcpScript is))).pathProb _
          (DTMC.untilEvent (fun _ => True) (fun y => 5 ∈ pcpLabels P (y 1).2))
      rw [hl, hr]
      simp_rw [show ∀ x : ℕ × Fin (6 * P.length + 2),
          (5 ∈ pcpLabels P x.2) ↔ x.2.1 = 6 * P.length from
        fun x => pcpLabels_mem_five_iff P x.2]
      have hw1 := pcp_script_win_prob P is hne false []
      have hw2 := pcp_script_win_prob P is hne true []
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_nil] at hw1
      simp only [↓reduceIte, List.nil_append, List.length_nil] at hw2
      rw [hw1, hw2, hmatch]
  · rintro ⟨σ, s₁, s₂, hbody⟩
    rw [DTMC.satNQ_pcpBodyNQ_iff] at hbody
    simp only [MDP.hyperInducedProductDTMC_label_iff, pcpMDP_label_iff, Fin.cons_zero,
      Fin.cons_one] at hbody
    rcases hbody with ⟨hinitT, hinitB, hlock0, hstopPos, hwinEq⟩
    have ⟨hs1_0, hk⟩ := (pcpLabels_mem_zero_iff P s₁).1 hinitT
    have ⟨hs2_0, _⟩ := (pcpLabels_mem_one_iff P s₂).1 hinitB
    have hs1eq : s₁ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hs1_0
    have hs2eq : s₂ = ⟨3 * P.length, by omega⟩ := Fin.ext hs2_0
    rw [hs1eq, hs2eq] at hlock0 hstopPos hwinEq
    have hlock : ∀ y : Fin 2 → σ.Mode × Fin (6 * P.length + 2),
        ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).Reachable
          (Fin.cons (σ.init ⟨0, by omega⟩, ⟨0, by omega⟩)
            (Fin.cons (σ.init ⟨3 * P.length, by omega⟩, ⟨3 * P.length, by omega⟩) Fin.elim0)) y →
        ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).satNQ y
          pcpLockstepNQ.toNQ := by
      intro y hy; by_contra hnot
      have hpos : 0 < ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).pathProb
          (Fin.cons (σ.init ⟨0, by omega⟩, ⟨0, by omega⟩)
            (Fin.cons (σ.init ⟨3 * P.length, by omega⟩, ⟨3 * P.length, by omega⟩) Fin.elim0))
          (DTMC.untilEvent (fun _ => True)
            (fun z => ¬ ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).satNQ z
              pcpLockstepNQ.toNQ)) := by
        rw [DTMC.pathProb_until_pos_iff]
        rw [DTMC.reachable_iff] at hy
        rcases hy with ⟨w, hlast⟩
        exact ⟨w, by rw [hlast]; exact hnot, fun _ => trivial⟩
      linarith
    rw [hyperProduct_until_proj (pcpMDP P) σ _ 0 (fun x => 4 ∈ pcpLabels P x.2)] at hstopPos
    simp only [Fin.cons_zero] at hstopPos
    obtain ⟨w, hstop4, _⟩ := (DTMC.pathProb_until_pos_iff _ _ _ _).mp hstopPos
    have hstop4' := (pcpLabels_mem_four_iff P (w.states (Fin.last w.len)).2).1 hstop4
    have hlt6 : (w.states (Fin.last w.len)).2.1 < 6 * P.length := by omega
    have hexStop : ∃ T qT₁ qT₂ iT, pcpActiveTrace P hk σ T = some ((qT₁, qT₂), .stop iT) := by
      have htr := pcpActiveTrace_tracks_top_paths P hk σ hlock w w.len le_rfl
      rcases htr with hge | hnone | ⟨q₁, q₂, tag, heq, hst⟩
      · exact absurd hge (not_le_of_gt hlt6)
      · have hexN : ∃ t, pcpActiveTrace P hk σ t = none := ⟨w.len, hnone⟩
        let t₀ := Nat.find hexN
        have ht₀ : pcpActiveTrace P hk σ t₀ = none := Nat.find_spec hexN
        cases ht0 : t₀ with
        | zero => simp [ht0, pcpActiveTrace] at ht₀
        | succ T =>
          have hprev_ne : pcpActiveTrace P hk σ T ≠ none := Nat.find_min hexN (by omega)
          cases hT : pcpActiveTrace P hk σ T with
          | none => exact (hprev_ne hT).elim
          | some val =>
            rcases val with ⟨⟨qT₁, qT₂⟩, tag⟩
            cases tag with
            | stop iT => exact ⟨T, qT₁, qT₂, iT, hT⟩
            | choose i =>
              rw [ht0] at ht₀; simp only [pcpActiveTrace, hT] at ht₀
              split_ifs at ht₀
            | cont i => rw [ht0] at ht₀; simp [pcpActiveTrace, hT] at ht₀
      · cases tag with
        | stop i => exact ⟨w.len, q₁, q₂, i, heq⟩
        | choose i =>
          have hval : (w.states (Fin.last w.len)).2 = (PCPTag.choose i).topState :=
            congrArg Prod.snd hst
          rw [hval] at hstop4'; simp [PCPTag.topState] at hstop4'; omega
        | cont i =>
          have hval : (w.states (Fin.last w.len)).2 = (PCPTag.cont i).topState :=
            congrArg Prod.snd hst
          rw [hval] at hstop4'; simp [PCPTag.topState] at hstop4'; omega
    obtain ⟨T, qT₁, qT₂, iT, hT⟩ := hexStop
    obtain ⟨q₀₁, q₀₂, tag₀, htr0, hwp1, hwp2⟩ :=
      pcpActiveTrace_win_prob P hk σ hlock T qT₁ qT₂ iT hT T le_rfl
    rw [Nat.sub_self] at htr0
    simp only [pcpActiveTrace, Option.some.injEq, Prod.mk.injEq] at htr0
    rcases htr0 with ⟨⟨rfl, rfl⟩, rfl⟩
    have hl := hyperProduct_until_proj (pcpMDP P) σ
      (Fin.cons (σ.init ⟨0, by omega⟩, ⟨0, by omega⟩)
        (Fin.cons (σ.init ⟨3 * P.length, by omega⟩, ⟨3 * P.length, by omega⟩) Fin.elim0)) 0
      (fun x => 5 ∈ pcpLabels P x.2)
    have hr := hyperProduct_until_proj (pcpMDP P) σ
      (Fin.cons (σ.init ⟨0, by omega⟩, ⟨0, by omega⟩)
        (Fin.cons (σ.init ⟨3 * P.length, by omega⟩, ⟨3 * P.length, by omega⟩) Fin.elim0)) 1
      (fun x => 5 ∈ pcpLabels P x.2)
    simp only [Fin.cons_zero, Fin.cons_one] at hl hr
    change ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).pathProb _
        (DTMC.untilEvent (fun _ => True) (fun y => 5 ∈ pcpLabels P (y 0).2)) =
      ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).pathProb _
        (DTMC.untilEvent (fun _ => True) (fun y => 5 ∈ pcpLabels P (y 1).2)) at hwinEq
    rw [hl, hr] at hwinEq
    simp_rw [show ∀ x : σ.Mode × Fin (6 * P.length + 2),
        (5 ∈ pcpLabels P x.2) ↔ x.2.1 = 6 * P.length from
      fun x => pcpLabels_mem_five_iff P x.2] at hwinEq
    rw [show (PCPTag.choose ⟨0, hk⟩).topState = ⟨0, by omega⟩ from rfl] at hwp1
    rw [show (PCPTag.choose ⟨0, hk⟩).botState = ⟨3 * P.length, by omega⟩ from rfl] at hwp2
    rw [hwp1, hwp2] at hwinEq
    have hqeq : wordVal (tops ((pcpSuffixIndices P hk σ T T).map P.get)) =
        wordVal (bottoms ((pcpSuffixIndices P hk σ T T).map P.get)) :=
      Rat.cast_injective hwinEq
    rw [solvable_iff_exists_indices]
    exact ⟨pcpSuffixIndices P hk σ T T, pcpSuffixIndices_ne_nil P hk σ T qT₁ qT₂ iT hT T,
      wordVal_injective hqeq⟩

/-- **Undecidability of HyperPCTL model checking** (proved unconditionally from PCP via
`CslibFrontier.Computability.PostCorrespondence.Undecidable`). -/
theorem hyperPCTL_modelChecking_undecidable :
    ¬ ComputablePred HyperPCTLModelChecking := by
  intro hcomp
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀ HyperPCTLModelChecking :=
    ⟨fun P => (pcpToRatMDP P, pcpHyperPCTLFormula),
      (Primrec.pair primrec_pcpToRatMDP (Primrec.const pcpHyperPCTLFormula)).to_comp,
      solvable_iff_pcpRatMDP_satisfies_hyperPCTL⟩
  exact not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hcomp)

private theorem primrec_translatePCPFormula :
    Primrec (fun M : RatMDP => M.translateRatHyperPCTL pcpHyperPCTLFormula) := by
  rw [primrec_ratAHyperPCTL_iff]
  let eqTag : ℕ := 10 + relOpToNat RelOp.eq
  let mkNoStutNode (lbl i : ℕ) : SymTree :=
    let atNode := SymTree.node 1 (.leaf lbl) (.leaf i)
    let nextEq0 := SymTree.node eqTag
      (.node 4 (.node 9 atNode (.leaf 0)) (.leaf 0))
      (.node 5 (.leaf (Encodable.encode (ratToRaw (0 : ℚ)))) (.leaf 0))
    SymTree.node 3 (.node 2 atNode (.node 3 nextEq0 (.leaf 0))) (.leaf 0)
  let mkNoStutTree (nS i : ℕ) : SymTree :=
    (List.range (2 * nS)).foldr
      (fun j acc => SymTree.node 2 (mkNoStutNode (2 * j + 2) i) acc)
      (.leaf 0)
  let mkGlob1 (inner : SymTree) : SymTree :=
    SymTree.node eqTag
      (.node 7 (.node 5 (.leaf (Encodable.encode (ratToRaw (1 : ℚ)))) (.leaf 0))
        (.node 4 (.node 20 (.leaf 0) (.node 3 inner (.leaf 0))) (.leaf 0)))
      (.node 5 (.leaf (Encodable.encode (ratToRaw (1 : ℚ)))) (.leaf 0))
  let bodyTree : SymTree := ratNQToTree (pcpBodyNQ.mapAP fun a => 2 * a + 1)
  let mkFullTree (nS : ℕ) : SymTree :=
    let trivTree := SymTree.node 2 (mkGlob1 (mkNoStutTree nS 0))
      (.node 2 (mkGlob1 (mkNoStutTree nS 1)) (.leaf 0))
    let impTree := SymTree.node 3 (.node 2 trivTree (.node 3 bodyTree (.leaf 0))) (.leaf 0)
    let ev0 := SymTree.node 1 (.leaf 0) (.leaf 0)
    let ev1 := SymTree.node 1 (.leaf 0) (.leaf 1)
    let guarded := SymTree.node 2 ev0 (.node 2 ev1 impTree)
    SymTree.node 47
      (.node 48
        (.node 44 (.leaf 0)
          (.node 44 (.leaf 0)
            (.node 45
              (.node 40 (.leaf 0) (.node 40 (.leaf 1) (.node 42 guarded (.leaf 0))))
              (.leaf 0))))
        (.leaf 0))
      (.leaf 0)
  have hmap_noStut : ∀ (nS : ℕ) (i : Fin 2),
      ratNQToTree ((ratNoStutAt (AP := ℕ) (bipartiteStatesList nS) i).mapAP (encBipartiteAP nS)) =
        mkNoStutTree nS i.1 := by
    intro nS i
    have hflat : (bipartiteStatesList nS).map (fun u => encBipartiteAP nS (.inr (.inl u))) =
        (List.range (2 * nS)).map (fun j => 2 * j + 2) := by
      rw [bipartiteStatesList_eq, List.map_flatMap]
      have hsub : ∀ k : ℕ,
          ((List.range k).flatMap fun s => [2 * (2 * s) + 2, 2 * (2 * s + 1) + 2]) =
            (List.range (2 * k)).map (fun j => 2 * j + 2) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
            List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]
          rfl
      have hmap : ∀ l : List (Fin nS),
          (l.flatMap fun s =>
            [(s, false), (s, true)].map (fun u => encBipartiteAP nS (.inr (.inl u)))) =
          (l.map Fin.val).flatMap fun s => [2 * (2 * s) + 2, 2 * (2 * s + 1) + 2] := by
        intro l
        induction l with
        | nil => rfl
        | cons s l ih =>
          rw [List.flatMap_cons, List.map_cons (f := Fin.val), List.flatMap_cons, ih]
          simp only [List.map_cons, List.map_nil, encBipartiteAP_inr_inl, Bool.false_eq_true,
            ↓reduceIte, Nat.add_zero]
      have hfinRange : ∀ k : ℕ, (List.finRange k).map Fin.val = List.range k := fun k =>
        List.ext_getElem (by simp) fun j _ _ => by simp
      rw [hmap, hfinRange, hsub]
    have hfold_map : ∀ (ls : List (Fin nS × Bool)),
        ratNQToTree ((RatNQFormula.listAnd (ls.map fun u =>
            RatNQFormula.imp (.atom (.inr (.inl u)) i)
              (.rel .eq (.prob (.next (.atom (.inr (.inl u)) i))) (.const 0)))).mapAP
          (encBipartiteAP nS)) =
        (ls.map fun u => encBipartiteAP nS (.inr (.inl u))).foldr
          (fun lbl acc => SymTree.node 2 (mkNoStutNode lbl i.1) acc) (SymTree.leaf 0) := by
      intro ls
      induction ls with
      | nil =>
        rw [List.map_nil, RatNQFormula.listAnd_nil]
        change ratNQToTree .tt = _
        rw [ratNQToTree_tt]; rfl
      | cons u ls ih =>
        rw [List.map_cons, RatNQFormula.listAnd_cons]
        change ratNQToTree (.and ((RatNQFormula.imp _ _).mapAP _) _) = _
        rw [ratNQToTree_and, ih, List.map_cons, List.foldr_cons]
        change SymTree.node 2 (ratNQToTree (.not (.and (.atom (encBipartiteAP nS (.inr (.inl u))) i)
          (.not (.rel .eq (.prob (.next (.atom (encBipartiteAP nS (.inr (.inl u))) i)))
            (.const 0)))))) _ = _
        simp only [ratNQToTree_not, ratNQToTree_and, ratNQToTree_atom, ratNQToTree_rel,
          ratProbToTree_prob, ratProbToTree_const, ratPathToTree_next]
        rfl
    change ratNQToTree ((RatNQFormula.listAnd _).mapAP _) = _
    rw [hfold_map, hflat, List.foldr_map]
  have heq : ∀ M : RatMDP,
      ratSchedToTree (M.translateRatHyperPCTL pcpHyperPCTLFormula) = mkFullTree M.nStates := by
    intro M
    have htrans : M.translateRatHyperPCTL pcpHyperPCTLFormula =
        .existsSched (.ofState (.existsState 0 (.existsState 0 (.ofStut
          (.forallStut 0 (.forallStut 1 (.ofNQ
            ((RatNQFormula.and (.atom (.inr (.inr ())) 0)
              (.and (.atom (.inr (.inr ())) 1)
                (RatNQFormula.imp
                  (RatNQFormula.listAnd
                    [RatNQFormula.rel .eq
                      (RatNQFormula.probGlobally (ratNoStutAt (bipartiteStatesList M.nStates) 0))
                      (.const 1),
                     RatNQFormula.rel .eq
                      (RatNQFormula.probGlobally (ratNoStutAt (bipartiteStatesList M.nStates) 1))
                      (.const 1)])
                  (pcpBodyNQ.mapAP Sum.inl)))).mapAP (encBipartiteAP M.nStates))))))))) := by
      rw [RatMDP.translateRatHyperPCTL_eq]
      rfl
    rw [htrans]
    simp only [ratSchedToTree_existsSched, ratSchedToTree_ofState, ratStateToTree_existsState,
      ratStateToTree_ofStut, ratStutToTree_forallStut, ratStutToTree_ofNQ]
    have hbody_eq : (pcpBodyNQ.mapAP Sum.inl).mapAP (encBipartiteAP M.nStates) =
        pcpBodyNQ.mapAP (fun a => 2 * a + 1) := by
      have hcomp : ∀ {n} (φ : RatNQFormula ℕ n),
          (φ.mapAP Sum.inl).mapAP (encBipartiteAP M.nStates) = φ.mapAP (fun a => 2 * a + 1) := by
        intro n φ
        exact @RatNQFormula.recOn ℕ n
          (fun f => (f.mapAP Sum.inl).mapAP (encBipartiteAP M.nStates) =
            f.mapAP (fun a => 2 * a + 1))
          (fun e => (e.mapAP Sum.inl).mapAP (encBipartiteAP M.nStates) =
            e.mapAP (fun a => 2 * a + 1))
          (fun ψ => (ψ.mapAP Sum.inl).mapAP (encBipartiteAP M.nStates) =
            ψ.mapAP (fun a => 2 * a + 1)) φ
          rfl (fun _ _ => by simp [RatNQFormula.mapAP, encBipartiteAP_inl])
          (fun _ _ h1 h2 => by simp [RatNQFormula.mapAP, h1, h2])
          (fun _ h1 => by simp [RatNQFormula.mapAP, h1])
          (fun _ _ _ h1 h2 => by simp [RatNQFormula.mapAP, h1, h2])
          (fun _ h1 => by simp [RatProbExpr.mapAP, h1]) (fun _ => rfl)
          (fun _ _ h1 h2 => by simp [RatProbExpr.mapAP, h1, h2])
          (fun _ _ h1 h2 => by simp [RatProbExpr.mapAP, h1, h2])
          (fun _ _ h1 h2 => by simp [RatProbExpr.mapAP, h1, h2])
          (fun _ h1 => by simp [RatPathFormula.mapAP, h1])
          (fun _ _ h1 h2 => by simp [RatPathFormula.mapAP, h1, h2])
      exact hcomp pcpBodyNQ
    have hns0 := hmap_noStut M.nStates 0
    have hns1 := hmap_noStut M.nStates 1
    rw [RatNQFormula.listAnd_cons, RatNQFormula.listAnd_cons, RatNQFormula.listAnd_nil]
    have hnq_eq : ratNQToTree
        (((RatNQFormula.atom (.inr (.inr ())) 0).and
          ((RatNQFormula.atom (.inr (.inr ())) 1).and
            (RatNQFormula.imp
              (.and
                (.rel .eq
                  (RatNQFormula.probGlobally (ratNoStutAt (bipartiteStatesList M.nStates) 0))
                  (.const 1))
                (.and
                  (.rel .eq
                    (RatNQFormula.probGlobally (ratNoStutAt (bipartiteStatesList M.nStates) 1))
                    (.const 1))
                  .tt))
              (pcpBodyNQ.mapAP Sum.inl)))).mapAP (encBipartiteAP M.nStates)) =
        ratNQToTree (.and (.atom (encBipartiteAP M.nStates (.inr (.inr ()))) 0)
          (.and (.atom (encBipartiteAP M.nStates (.inr (.inr ()))) 1)
            (.not (.and
              (.and
                (.rel .eq
                  (.sub (.const 1) (.prob (.until .tt
                    (.not ((ratNoStutAt (bipartiteStatesList M.nStates) 0).mapAP
                      (encBipartiteAP M.nStates))))))
                  (.const 1))
                (.and
                  (.rel .eq
                    (.sub (.const 1) (.prob (.until .tt
                      (.not ((ratNoStutAt (bipartiteStatesList M.nStates) 1).mapAP
                        (encBipartiteAP M.nStates))))))
                    (.const 1))
                  .tt))
              (.not (pcpBodyNQ.mapAP (fun a => 2 * a + 1))))))) := by
      congr 1
      change RatNQFormula.and (.atom (encBipartiteAP M.nStates (.inr (.inr ()))) 0)
        (.and (.atom (encBipartiteAP M.nStates (.inr (.inr ()))) 1)
          ((RatNQFormula.imp _ _).mapAP (encBipartiteAP M.nStates))) = _
      rw [RatNQFormula.mapAP_imp]
      change RatNQFormula.and _ (.and _ (.not (.and
        (.and (.rel .eq ((RatNQFormula.probGlobally _).mapAP _) (.const 1))
          (.and (.rel .eq ((RatNQFormula.probGlobally _).mapAP _) (.const 1)) .tt))
        (.not ((pcpBodyNQ.mapAP Sum.inl).mapAP (encBipartiteAP M.nStates)))))) = _
      rw [RatNQFormula.mapAP_probGlobally, RatNQFormula.mapAP_probGlobally, hbody_eq]
    rw [hnq_eq]
    simp only [ratNQToTree_and, ratNQToTree_not, ratNQToTree_rel, ratNQToTree_atom,
      ratNQToTree_tt, ratProbToTree_sub, ratProbToTree_const, ratProbToTree_prob,
      ratPathToTree_until, encBipartiteAP_inr_inr, hns0, hns1]
    rfl
  have hmk : Primrec mkFullTree := by
    have nd {α : Type} [Primcodable α] (t : ℕ) {f g : α → SymTree} (hf : Primrec f)
        (hg : Primrec g) : Primrec (fun x => SymTree.node t (f x) (g x)) :=
      SymTree.primrec_node (Primrec.const t) hf hg
    have hns_tree (i : ℕ) : Primrec (fun nS : ℕ => mkNoStutTree nS i) := by
      have hlbl : Primrec (fun z : ℕ × ℕ × SymTree => 2 * z.2.1 + 2) :=
        Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.fst.comp Primrec.snd)) (Primrec.const 2)
      have hat := nd 1 (SymTree.primrec_leaf.comp hlbl) (Primrec.const (SymTree.leaf i))
      have hnext := nd eqTag
        (nd 4 (nd 9 hat (Primrec.const (SymTree.leaf 0))) (Primrec.const (SymTree.leaf 0)))
        (Primrec.const (SymTree.node 5 (SymTree.leaf (Encodable.encode (ratToRaw (0 : ℚ))))
          (SymTree.leaf 0)))
      have himp := nd 3 (nd 2 hat (nd 3 hnext (Primrec.const (SymTree.leaf 0))))
        (Primrec.const (SymTree.leaf 0))
      have hstep := (nd 2 himp (Primrec.snd.comp Primrec.snd)).to₂
      exact (Primrec.list_foldr
        (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
        (Primrec.const (SymTree.leaf 0)) hstep).of_eq fun _ => rfl
    have hglob (f : ℕ → SymTree) (hf : Primrec f) : Primrec (fun nS => mkGlob1 (f nS)) :=
      let c1 : Primrec (fun _ : ℕ => SymTree.node 5
          (SymTree.leaf (Encodable.encode (ratToRaw (1 : ℚ)))) (SymTree.leaf 0)) :=
        Primrec.const _
      nd eqTag (nd 7 c1 (nd 4 (nd 20 (Primrec.const (SymTree.leaf 0))
        (nd 3 hf (Primrec.const (SymTree.leaf 0)))) (Primrec.const (SymTree.leaf 0)))) c1
    have htriv := nd 2 (hglob _ (hns_tree 0))
      (nd 2 (hglob _ (hns_tree 1)) (Primrec.const (SymTree.leaf 0)))
    have himp := nd 3 (nd 2 htriv (Primrec.const (SymTree.node 3 bodyTree (SymTree.leaf 0))))
      (Primrec.const (SymTree.leaf 0))
    have hguard := nd 2 (Primrec.const (SymTree.node 1 (SymTree.leaf 0) (SymTree.leaf 0)))
      (nd 2 (Primrec.const (SymTree.node 1 (SymTree.leaf 0) (SymTree.leaf 1))) himp)
    exact nd 47 (nd 48 (nd 44 (Primrec.const (SymTree.leaf 0))
      (nd 44 (Primrec.const (SymTree.leaf 0))
        (nd 45 (nd 40 (Primrec.const (SymTree.leaf 0)) (nd 40 (Primrec.const (SymTree.leaf 1))
          (nd 42 hguard (Primrec.const (SymTree.leaf 0))))) (Primrec.const (SymTree.leaf 0)))))
      (Primrec.const (SymTree.leaf 0))) (Primrec.const (SymTree.leaf 0))
  have hnS : Primrec (fun M : RatMDP => M.nStates) :=
    (Primrec.fst.comp (primrec_ratMDP_iff.1 Primrec.id)).of_eq fun M => by
      rw [ratMDPToRaw_eq]; rfl
  exact (hmk.comp hnS).of_eq fun M => (heq M).symm

/-- **Theorem 1 (`main.tex:1009-1014`)**: The AHyperPCTL model checking problem is undecidable. -/
theorem aHyperPCTL_modelChecking_undecidable :
    ¬ ComputablePred AHyperPCTLModelChecking := by
  intro hcomp
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀ AHyperPCTLModelChecking :=
    ⟨fun P => ((pcpToRatMDP P).bipartiteCover,
        (pcpToRatMDP P).translateRatHyperPCTL pcpHyperPCTLFormula),
      (Primrec.pair (primrec_ratMDP_bipartiteCover.comp primrec_pcpToRatMDP)
        (primrec_translatePCPFormula.comp primrec_pcpToRatMDP)).to_comp,
      fun P => (solvable_iff_pcpRatMDP_satisfies_hyperPCTL P).trans
        ((pcpToRatMDP P).bipartiteCover_satisfies_iff pcpHyperPCTLFormula)⟩
  exact not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hcomp)

end MainTheorems

end Papers.arxiv_2307_05282

end
