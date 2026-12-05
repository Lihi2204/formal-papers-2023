module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.TwoSAT

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Fintype.Pi

/-!
# Section 2.3 (Part 1): Negation-Elimination Compiler and Modular Counting Specification

Formalizes the ZH-calculus negation-elimination identities (`zh_hbox_two_decompose`,
`zh_monotone_neg_gadget`), the monotone compiler `toMonotoneDeclaredCNF`, its polynomial-time
certificate, positivity, `k-SAT` preservation, size bounds, and modular model-counting identity
`#_{2^r}(toMonotoneDeclaredCNF r φ) = #_{2^r}(φ)` for Section 2.3 (`qpl_paper.tex:363–400`) of
Laakkonen, Meichanetzidis, and van de Wetering (`arXiv:2304.02524`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. ZH-Calculus Negation-Elimination Identities -/

/-- Decomposition `\tikzfig{reductions/sat-to-monosat-2box}` (`qpl_paper.tex:373`): a `2`-labeled
`2`-legged H-box equals the contraction of two negated `0`-labeled `2`-legged H-boxes over a Boolean
wire `w`. -/
theorem zh_hbox_two_decompose (x u : Bool) :
    hBoxTensor 2 2 ![x, u] =
      ∑ w : Bool, hBoxTensor 2 0 ![!x, !w] * hBoxTensor 2 0 ![!u, !w] := by
  rw [Fintype.sum_bool]
  rcases x with _ | _ <;> rcases u with _ | _ <;> simp [hBoxTensor_two]
  norm_num

/-- Monotone NOT-gate gadget `\tikzfig{reductions/sat-to-monosat}` (`qpl_paper.tex:375`): one
clause `(x ∨ u)` together with `r` copies of `(x ∨ w_t) ∧ (u ∨ w_t)` evaluates to `1` when
`u = !x`, `2^r` when `x = true ∧ u = true`, and `0` when `x = false ∧ u = false`. -/
theorem zh_monotone_neg_gadget (r : ℕ) (x u : Bool) :
    hBoxTensor 2 0 ![!x, !u] *
      (∏ _t : Fin r, ∑ w : Bool, hBoxTensor 2 0 ![!x, !w] * hBoxTensor 2 0 ![!u, !w]) =
    if x = false ∧ u = false then 0
    else if x = true ∧ u = true then (2 ^ r : ℂ)
    else 1 := by
  simp_rw [← zh_hbox_two_decompose]
  cases x <;> cases u <;> simp [hBoxTensor_two]

/-! ### 2. Compiler `toMonotoneDeclaredCNF` (`Lemma 5`, ) -/

/-- List of negative literal occurrences `(clauseIdx, varIdx)` in a normalized CNF `Cs`. -/
def negOccs (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range Cs.length).flatMap fun j ↦
    ((Cs.getD j []).filter fun l ↦ !l.2).map fun l ↦ (j, l.1)

theorem mem_negOccs_iff (Cs : CNF ℕ) (p : ℕ × ℕ) :
    p ∈ negOccs Cs ↔ ∃ hj : p.1 < Cs.length, (p.2, false) ∈ Cs[p.1] := by
  rcases p with ⟨j, v⟩
  simp only [negOccs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.not_eq_true', Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', ⟨v', b'⟩, ⟨hmem, hb'⟩, rfl, rfl⟩
    subst hb'; rw [List.getD_eq_getElem _ _ hj'] at hmem; exact ⟨hj', hmem⟩
  · rintro ⟨hj, hmem⟩
    exact ⟨j, hj, (v, false), ⟨by rwa [List.getD_eq_getElem _ _ hj], rfl⟩, rfl, rfl⟩

theorem nodup_negOccs (n : ℕ) (f : CNF ℕ) : (negOccs (normCNF n f)).Nodup := by
  let Cs := normCNF n f
  have hgen : ∀ k ≤ Cs.length,
      ((List.range k).flatMap fun j ↦
        ((Cs.getD j []).filter fun l ↦ !l.2).map fun l ↦ (j, l.1)).Nodup := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
      refine ⟨ih (Nat.le_of_succ_le hk), ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ hk]
        have hc_mem : Cs[k] ∈ Cs := List.getElem_mem hk
        obtain ⟨c₀, _, _, hck⟩ := mem_normCNF_iff.mp hc_mem
        have hcv_nd : (clauseVars Cs[k]).Nodup := hck ▸ nodup_clauseVars_normClause n c₀
        have hfilt_nd : ((Cs[k].filter fun l ↦ !l.2).map Prod.fst).Nodup :=
          ((List.filter_sublist (l := Cs[k])).map Prod.fst).nodup hcv_nd
        have hmap_eq : ((Cs[k].filter fun l ↦ !l.2).map fun l ↦ (k, l.1)) =
            ((Cs[k].filter fun l ↦ !l.2).map Prod.fst).map (fun v ↦ (k, v)) := by
          rw [List.map_map]; rfl
        rw [hmap_eq]; exact hfilt_nd.map fun _ _ h ↦ (Prod.mk.inj h).2
      · rintro p hp1 q hp2 rfl
        obtain ⟨j₁, hj₁R, hp1'⟩ := List.mem_flatMap.mp hp1
        have hj₁ : j₁ < k := List.mem_range.mp hj₁R
        obtain ⟨_, _, hp1_eq⟩ := List.mem_map.mp hp1'
        obtain ⟨_, _, hp2_eq⟩ := List.mem_map.mp hp2
        have := congrArg Prod.fst (hp1_eq.trans hp2_eq.symm); omega
  exact hgen Cs.length le_rfl

theorem length_negOccs_le (n : ℕ) (f : CNF ℕ) :
    (negOccs (normCNF n f)).length ≤ f.length * n := by
  let Cs := normCNF n f; dsimp only [negOccs]; rw [List.length_flatMap]
  have hle1 : ((List.range Cs.length).map fun j ↦
      (((Cs.getD j []).filter fun l ↦ !l.2).map fun l ↦ (j, l.1)).length).sum ≤
      ((List.range Cs.length).map fun _ ↦ n).sum := by
    refine List.sum_le_sum fun j hjR ↦ ?_
    have hj : j < Cs.length := List.mem_range.mp hjR
    rw [List.length_map, List.getD_eq_getElem _ _ hj]
    obtain ⟨c₀, _, _, heq⟩ := mem_normCNF_iff.mp (List.getElem_mem hj : Cs[j] ∈ Cs)
    exact (List.length_filter_le _ _).trans (heq ▸ length_normClause_le_n n c₀)
  rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at hle1
  exact hle1.trans (Nat.mul_le_mul_right n (length_normCNF_le n f))

/-- Total polynomial-time negation-elimination compiler (`Lemma 5`, `toMonotoneDeclaredCNF`). -/
def toMonotoneDeclaredCNF (r : ℕ) (φ : DeclaredCNF) : DeclaredCNF :=
  if φ.wellFormed then
    let Cs := normCNF φ.numVars φ.formula; let n := φ.numVars; let m := Cs.length
    let negs := negOccs Cs; let L := negs.length
    let mainClauses : CNF ℕ :=
      (List.range m).map fun j ↦ (Cs.getD j []).map fun l ↦
        if l.2 then (l.1, true) else (n + negs.idxOf (j, l.1) * (r + 1), true)
    let xuClauses : CNF ℕ :=
      (List.range L).map fun e ↦ [((negs.getD e (0, 0)).2, true), (n + e * (r + 1), true)]
    let xwClauses : CNF ℕ :=
      (List.range L).flatMap fun e ↦ (List.range r).map fun t ↦
        [((negs.getD e (0, 0)).2, true), (n + e * (r + 1) + 1 + t, true)]
    let uwClauses : CNF ℕ :=
      (List.range L).flatMap fun e ↦ (List.range r).map fun t ↦
        [(n + e * (r + 1), true), (n + e * (r + 1) + 1 + t, true)]
    ⟨n + L * (r + 1), mainClauses ++ xuClauses ++ xwClauses ++ uwClauses⟩
  else ⟨0, [[]]⟩

theorem toMonotoneDeclaredCNF_numVars_of_wellFormed (r : ℕ) {φ : DeclaredCNF}
    (hwf : φ.WellFormed) :
    (toMonotoneDeclaredCNF r φ).numVars =
      φ.numVars + (negOccs (normCNF φ.numVars φ.formula)).length * (r + 1) := by
  simp [toMonotoneDeclaredCNF, φ.wellFormed_eq_true_iff.mpr hwf]

theorem toMonotoneDeclaredCNF_formula_of_wellFormed (r : ℕ) {φ : DeclaredCNF}
    (hwf : φ.WellFormed) :
    let Cs := normCNF φ.numVars φ.formula
    let n := φ.numVars
    let m := Cs.length
    let negs := negOccs Cs
    let L := negs.length
    (toMonotoneDeclaredCNF r φ).formula =
      ((List.range m).map fun j ↦ (Cs.getD j []).map fun l ↦
          if l.2 then (l.1, true) else (n + negs.idxOf (j, l.1) * (r + 1), true)) ++
        (((List.range L).map fun e ↦ [((negs.getD e (0, 0)).2, true), (n + e * (r + 1), true)]) ++
          (((List.range L).flatMap fun e ↦ (List.range r).map fun t ↦
              [((negs.getD e (0, 0)).2, true), (n + e * (r + 1) + 1 + t, true)]) ++
            ((List.range L).flatMap fun e ↦ (List.range r).map fun t ↦
              [(n + e * (r + 1), true), (n + e * (r + 1) + 1 + t, true)]))) := by
  simp [toMonotoneDeclaredCNF, φ.wellFormed_eq_true_iff.mpr hwf, List.append_assoc]

theorem toMonotoneDeclaredCNF_bounds (r : ℕ) (φ : DeclaredCNF) :
    (toMonotoneDeclaredCNF r φ).numVars ≤
      φ.numVars + φ.formula.length * φ.numVars * (r + 1) ∧
    (toMonotoneDeclaredCNF r φ).formula.length ≤
      φ.formula.length + φ.formula.length * φ.numVars * (2 * r + 1) + 1 := by
  refine ⟨?_, ?_⟩
  · by_cases hwf : φ.WellFormed
    · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
      simp only [toMonotoneDeclaredCNF, hwft, ↓reduceIte]
      have hL := length_negOccs_le φ.numVars φ.formula
      have hmul := Nat.mul_le_mul_right (r + 1) hL
      omega
    · have hwff : φ.wellFormed = false :=
        Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
      simp [toMonotoneDeclaredCNF, hwff]
  · by_cases hwf : φ.WellFormed
    · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
      simp only [toMonotoneDeclaredCNF, hwft, ↓reduceIte, List.length_append, List.length_map,
        List.length_range, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
      have hm := length_normCNF_le φ.numVars φ.formula
      have hL := length_negOccs_le φ.numVars φ.formula
      have hmul := Nat.mul_le_mul_right (2 * r + 1) hL
      nlinarith
    · have hwff : φ.wellFormed = false :=
        Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
      simp [toMonotoneDeclaredCNF, hwff]

theorem computableInPolyTime_toMonotoneDeclaredCNF :
    ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ toMonotoneDeclaredCNF p.2 p.1)
      (encPair encUnaryDeclaredCNF encUnary) encUnaryDeclaredCNF := by
  let CsOf (p : DeclaredCNF × ℕ) : CNF ℕ := normCNF p.1.numVars p.1.formula
  let nOf (p : DeclaredCNF × ℕ) : ℕ := p.1.numVars
  let mOf (p : DeclaredCNF × ℕ) : ℕ := (CsOf p).length
  let negsOf (p : DeclaredCNF × ℕ) : List (ℕ × ℕ) := negOccs (CsOf p)
  let LOf (p : DeclaredCNF × ℕ) : ℕ := (negsOf p).length
  have hphi := ComputableInPolyTime.fst encUnaryDeclaredCNF encUnary
  have hr := ComputableInPolyTime.snd encUnaryDeclaredCNF encUnary
  have hCs : ComputableInPolyTime CsOf (encPair encUnaryDeclaredCNF encUnary) encCNF :=
    computableInPolyTime_normCNF.comp hphi
  have hn : ComputableInPolyTime nOf (encPair encUnaryDeclaredCNF encUnary) encUnary :=
    computableInPolyTime_declaredNumVars.comp hphi
  have hm : ComputableInPolyTime mOf (encPair encUnaryDeclaredCNF encUnary) encUnary :=
    CNF.computableInPolyTime_length hCs
  have hr1 : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ p.2 + 1)
      (encPair encUnaryDeclaredCNF encUnary) encUnary := by fun_prop
  have hnegs : ComputableInPolyTime negsOf (encPair encUnaryDeclaredCNF encUnary)
      (encList (encPair encNat encNat)) := by
    have hrngM : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ List.range (mOf p))
        (encPair encUnaryDeclaredCNF encUnary) (encList encUnary) := by fun_prop
    refine ComputableInPolyTime.flatMapWithInput hrngM ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnaryDeclaredCNF encUnary) encUnary
    have hj := ComputableInPolyTime.snd (encPair encUnaryDeclaredCNF encUnary) encUnary
    have hc_get := ComputableInPolyTime.listGetDWithInput (hCs.comp hq1) hj []
    have hfilt : ComputableInPolyTime
        (fun q : (DeclaredCNF × ℕ) × ℕ ↦ ((CsOf q.1).getD q.2 []).filter fun l ↦ !l.2)
        (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encClause encNat) := by
      refine ComputableInPolyTime.filterWithInput hc_get ?_
      have hl := ComputableInPolyTime.snd
        (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool)
      fun_prop
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hjB := ComputableInPolyTime.unary_to_binary.comp (hj.comp (ComputableInPolyTime.fst
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool)))
    have hl := ComputableInPolyTime.snd
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool)
    fun_prop
  have hL : ComputableInPolyTime LOf (encPair encUnaryDeclaredCNF encUnary) encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hnegs
  have hLr1 := computableInPolyTime_unary_mul hL hr1
  have hN' : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ nOf p + LOf p * (p.2 + 1))
      (encPair encUnaryDeclaredCNF encUnary) encUnary := by fun_prop
  have hmain : ComputableInPolyTime
      (fun p : DeclaredCNF × ℕ ↦
        (List.range (mOf p)).map fun j ↦
          ((CsOf p).getD j []).map fun l ↦
            if l.2 then (l.1, true)
            else (nOf p + (negsOf p).idxOf (j, l.1) * (p.2 + 1), true))
      (encPair encUnaryDeclaredCNF encUnary) encCNF := by
    have hrngM : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ List.range (mOf p))
        (encPair encUnaryDeclaredCNF encUnary) (encList encUnary) := by fun_prop
    refine ComputableInPolyTime.mapWithInput hrngM ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnaryDeclaredCNF encUnary) encUnary
    have hj := ComputableInPolyTime.snd (encPair encUnaryDeclaredCNF encUnary) encUnary
    have hc_get := ComputableInPolyTime.listGetDWithInput (hCs.comp hq1) hj []
    refine ComputableInPolyTime.mapWithInput hc_get ?_
    have hs1 := ComputableInPolyTime.fst
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool)
    have hl := ComputableInPolyTime.snd
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool)
    have hp := hq1.comp hs1
    have hj' := hj.comp hs1
    have hjB := ComputableInPolyTime.unary_to_binary.comp hj'
    have hl1 : ComputableInPolyTime
        (fun s : ((DeclaredCNF × ℕ) × ℕ) × Literal ℕ ↦ s.2.1)
        (encPair (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool))
        encNat := by fun_prop
    have hidx : ComputableInPolyTime
        (fun s : ((DeclaredCNF × ℕ) × ℕ) × Literal ℕ ↦ (negsOf s.1.1).idxOf (s.1.2, s.2.1))
        (encPair (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool))
        encUnary :=
      ComputableInPolyTime.idxOfWithInput (hnegs.comp hp) (hjB.prod hl1)
    have hmul := computableInPolyTime_unary_mul hidx (hr1.comp hp)
    have hnp := hn.comp hp
    have huU : ComputableInPolyTime
        (fun s : ((DeclaredCNF × ℕ) × ℕ) × Literal ℕ ↦
          nOf s.1.1 + (negsOf s.1.1).idxOf (s.1.2, s.2.1) * (s.1.1.2 + 1))
        (encPair (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool))
        encUnary := by fun_prop
    have huB := ComputableInPolyTime.unary_to_binary.comp huU
    have hl2 : ComputableInPolyTime
        (fun s : ((DeclaredCNF × ℕ) × ℕ) × Literal ℕ ↦ s.2.2)
        (encPair (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool))
        encBool := by fun_prop
    exact hl2.ite (hl1.prod (ComputableInPolyTime.const true))
      (huB.prod (ComputableInPolyTime.const true))
  have hrngL : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ List.range (LOf p))
      (encPair encUnaryDeclaredCNF encUnary) (encList encUnary) := by fun_prop
  have hq1 := ComputableInPolyTime.fst (encPair encUnaryDeclaredCNF encUnary) encUnary
  have he := ComputableInPolyTime.snd (encPair encUnaryDeclaredCNF encUnary) encUnary
  have hneg_get : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦ (negsOf q.1).getD q.2 (0, 0))
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encNat) :=
    ComputableInPolyTime.listGetDWithInput (hnegs.comp hq1) he (0, 0)
  have hxB : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦ ((negsOf q.1).getD q.2 (0, 0)).2)
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encNat := by fun_prop
  have her1 := computableInPolyTime_unary_mul he (hr1.comp hq1)
  have hnq1 := hn.comp hq1
  have huU : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦ nOf q.1 + q.2 * (q.1.2 + 1))
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encUnary := by fun_prop
  have huB := ComputableInPolyTime.unary_to_binary.comp huU
  have hxu : ComputableInPolyTime
      (fun p : DeclaredCNF × ℕ ↦
        (List.range (LOf p)).map fun e ↦
          ([(((negsOf p).getD e (0, 0)).2, true), (nOf p + e * (p.2 + 1), true)] : Clause ℕ))
      (encPair encUnaryDeclaredCNF encUnary) encCNF := by
    refine ComputableInPolyTime.mapWithInput hrngL ?_
    fun_prop
  have hrngR : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦ List.range q.1.2)
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encList encUnary) := by
    have hrq := hr.comp hq1
    fun_prop
  have hs1 := ComputableInPolyTime.fst
    (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encUnary
  have ht := ComputableInPolyTime.snd
    (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encUnary
  have hwU : ComputableInPolyTime
      (fun s : ((DeclaredCNF × ℕ) × ℕ) × ℕ ↦ nOf s.1.1 + s.1.2 * (s.1.1.2 + 1) + 1 + s.2)
      (encPair (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encUnary) encUnary := by
    have huU' := huU.comp hs1
    fun_prop
  have hwB := ComputableInPolyTime.unary_to_binary.comp hwU
  have hxw : ComputableInPolyTime
      (fun p : DeclaredCNF × ℕ ↦
        (List.range (LOf p)).flatMap fun e ↦
          (List.range p.2).map fun t ↦
            ([(((negsOf p).getD e (0, 0)).2, true),
              (nOf p + e * (p.2 + 1) + 1 + t, true)] : Clause ℕ))
      (encPair encUnaryDeclaredCNF encUnary) encCNF := by
    refine ComputableInPolyTime.flatMapWithInput hrngL ?_
    refine ComputableInPolyTime.mapWithInput hrngR ?_
    have hxB' := hxB.comp hs1
    fun_prop
  have huw : ComputableInPolyTime
      (fun p : DeclaredCNF × ℕ ↦
        (List.range (LOf p)).flatMap fun e ↦
          (List.range p.2).map fun t ↦
            ([(nOf p + e * (p.2 + 1), true),
              (nOf p + e * (p.2 + 1) + 1 + t, true)] : Clause ℕ))
      (encPair encUnaryDeclaredCNF encUnary) encCNF := by
    refine ComputableInPolyTime.flatMapWithInput hrngL ?_
    refine ComputableInPolyTime.mapWithInput hrngR ?_
    have huB' := huB.comp hs1
    fun_prop
  have hc12 := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hmain.prod hxu)
  have hc123 := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hc12.prod hxw)
  have hall := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hc123.prod huw)
  have hbranch := computableInPolyTime_declaredCNFMk hN' hall
  have hwf := computableInPolyTime_declaredWellFormed.comp hphi
  exact hwf.ite hbranch (ComputableInPolyTime.const (⟨0, [[]]⟩ : DeclaredCNF))

theorem toMonotoneDeclaredCNF_isPositive (r : ℕ) (φ : DeclaredCNF) :
    IsPositiveCNF (toMonotoneDeclaredCNF r φ) := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    let Cs := normCNF φ.numVars φ.formula
    let n := φ.numVars
    let negs := negOccs Cs
    let L := negs.length
    have hneg_var : ∀ e (he : e < L), (negs[e]'he).2 < n := by
      intro e he
      obtain ⟨hj, hmem⟩ := (mem_negOccs_iff Cs (negs[e]'he)).mp (List.getElem_mem he)
      exact Finset.mem_range.mp (vars_normCNF_subset n φ.formula
        (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, false, hmem⟩)))
    have hwf' : (toMonotoneDeclaredCNF r φ).WellFormed := by
      intro v hv
      obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
      simp only [toMonotoneDeclaredCNF, hwft, ↓reduceIte, List.append_assoc, List.mem_append,
        List.mem_map, List.mem_flatMap, List.mem_range] at hc ⊢
      rcases hc with ⟨j, hj, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, t, ht, rfl⟩ | ⟨e, he, t, ht, rfl⟩
      · rw [List.getD_eq_getElem _ _ hj] at hb
        obtain ⟨l, hl, heq⟩ := List.mem_map.mp hb
        by_cases hl2 : l.2 = true
        · simp only [hl2, ↓reduceIte, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          have hlv : l.1 < n :=
            Finset.mem_range.mp (vars_normCNF_subset n φ.formula
              (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hl⟩)))
          omega
        · have hlf : l.2 = false := Bool.eq_false_iff.mpr hl2
          simp only [hlf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          have hmem_neg : (j, l.1) ∈ negs := (mem_negOccs_iff Cs (j, l.1)).mpr ⟨hj, hlf ▸ hl⟩
          have hidx_lt : negs.idxOf (j, l.1) < L := List.idxOf_lt_length_of_mem hmem_neg
          have hmul : (negs.idxOf (j, l.1) + 1) * (r + 1) ≤ L * (r + 1) :=
            Nat.mul_le_mul_right _ hidx_lt
          nlinarith
      · rw [List.getD_eq_getElem _ _ he] at hb
        have hxv := hneg_var e he
        have hmul := Nat.mul_le_mul_right (r + 1) he
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> nlinarith
      · rw [List.getD_eq_getElem _ _ he] at hb
        have hxv := hneg_var e he
        have hmul := Nat.mul_le_mul_right (r + 1) he
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> nlinarith
      · have hmul := Nat.mul_le_mul_right (r + 1) he
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> nlinarith
    refine ⟨hwf', fun c hc l hl ↦ ?_⟩
    simp only [toMonotoneDeclaredCNF, hwft, ↓reduceIte, List.append_assoc, List.mem_append,
      List.mem_map, List.mem_flatMap, List.mem_range] at hc
    rcases hc with ⟨j, _, rfl⟩ | ⟨e, _, rfl⟩ | ⟨e, _, t, _, rfl⟩ | ⟨e, _, t, _, rfl⟩
    · obtain ⟨l₀, _, heq⟩ := List.mem_map.mp hl
      split_ifs at heq <;> exact (Prod.mk.inj heq).2.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> rfl
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simp only [toMonotoneDeclaredCNF, hwff, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ hv ↦ by simp [CNF.vars] at hv, fun c hc l hl ↦ by
      rw [List.mem_singleton.mp hc] at hl; cases hl⟩

theorem toMonotoneDeclaredCNF_isMonotone (r : ℕ) (φ : DeclaredCNF) :
    IsMonotoneCNF (toMonotoneDeclaredCNF r φ) :=
  (toMonotoneDeclaredCNF_isPositive r φ).isMonotoneCNF

theorem toMonotoneDeclaredCNF_isKSAT {k : ℕ} (hk : 2 ≤ k) (r : ℕ) {φ : DeclaredCNF}
    (hφ : IsKSAT k φ) :
    IsKSAT k (toMonotoneDeclaredCNF r φ) := by
  have hwf := hφ.1
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
  refine ⟨(toMonotoneDeclaredCNF_isPositive r φ).1, fun c hc ↦ ?_⟩
  simp only [toMonotoneDeclaredCNF, hwft, ↓reduceIte, List.append_assoc, List.mem_append,
    List.mem_map, List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨j, hj, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · rw [List.length_map, List.getD_eq_getElem _ _ hj]
    have hc_mem : (normCNF φ.numVars φ.formula)[j] ∈ (cleanDeclaredCNF φ).formula := by
      simp [cleanDeclaredCNF_of_wellFormed hwft, List.getElem_mem hj]
    exact (cleanDeclaredCNF_isKSAT hφ).2 _ hc_mem
  · simp; omega
  · simp; omega
  · simp; omega

private lemma card_local_monotone_w (r : ℕ) (bx bu : Bool) :
    Fintype.card {w : Fin r → Bool //
      (bx || bu) = true ∧ ∀ t : Fin r, (bx || w t) = true ∧ (bu || w t) = true} =
    if bx = false ∧ bu = false then 0
    else if bx = true ∧ bu = true then 2 ^ r
    else 1 := by
  cases bx <;> cases bu
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.true_or, and_true, true_and]
    have huniq : ∀ w : Fin r → Bool, (∀ t : Fin r, w t = true) ↔ w = fun _ ↦ true :=
      fun w ↦ ⟨fun h ↦ funext h, fun h t ↦ congrFun h t⟩
    simp_rw [huniq]; exact Fintype.card_unique
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte, Bool.true_or, Bool.false_or, true_and]
    have huniq : ∀ w : Fin r → Bool, (∀ t : Fin r, w t = true) ↔ w = fun _ ↦ true :=
      fun w ↦ ⟨fun h ↦ funext h, fun h t ↦ congrFun h t⟩
    simp_rw [huniq]; exact Fintype.card_unique
  · simp only [Bool.true_eq_false, ↓reduceIte, and_self, Bool.true_or, true_and]
    exact (Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ _ ↦ trivial)).trans (by simp)

theorem SharpModDeclaredSAT_toMonotoneDeclaredCNF (r : ℕ) (φ : DeclaredCNF) :
    SharpModDeclaredSAT (2 ^ r) (toMonotoneDeclaredCNF r φ) =
      SharpModDeclaredSAT (2 ^ r) φ := by
  simp only [SharpModDeclaredSAT_eq_mod]
  rw [SharpDeclaredSAT_of_wellFormed (toMonotoneDeclaredCNF_isPositive r φ).1]
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    rw [SharpDeclaredSAT_of_wellFormed hwf]
    let Cs := normCNF φ.numVars φ.formula
    let n := φ.numVars
    let m := Cs.length
    let negs := negOccs Cs
    let L := negs.length
    have hnegs_nd : negs.Nodup := nodup_negOccs φ.numVars φ.formula
    have hneg_var : ∀ e : Fin L, (negs[e.1]).2 < n := fun e ↦ by
      obtain ⟨hj, hmem⟩ := (mem_negOccs_iff Cs negs[e.1]).mp (List.getElem_mem e.2)
      exact Finset.mem_range.mp (vars_normCNF_subset n φ.formula
        (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, false, hmem⟩)))
    let mainClauses : CNF ℕ :=
      (List.range m).map fun j ↦
        (Cs.getD j []).map fun l ↦
          if l.2 then (l.1, true)
          else (n + negs.idxOf (j, l.1) * (r + 1), true)
    let xuClauses : CNF ℕ :=
      (List.range L).map fun e ↦
        [((negs.getD e (0, 0)).2, true), (n + e * (r + 1), true)]
    let xwClauses : CNF ℕ :=
      (List.range L).flatMap fun e ↦
        (List.range r).map fun t ↦
          [((negs.getD e (0, 0)).2, true), (n + e * (r + 1) + 1 + t, true)]
    let uwClauses : CNF ℕ :=
      (List.range L).flatMap fun e ↦
        (List.range r).map fun t ↦
          [(n + e * (r + 1), true), (n + e * (r + 1) + 1 + t, true)]
    have hφ'_def : toMonotoneDeclaredCNF r φ =
        ⟨n + L * (r + 1), mainClauses ++ xuClauses ++ xwClauses ++ uwClauses⟩ := by
      simp [toMonotoneDeclaredCNF, hwft, Cs, n, m, negs, L, mainClauses, xuClauses,
        xwClauses, uwClauses]
    rw [hφ'_def, modelCount_eq_card_satisfying]
    let splitAssign : (Fin (n + L * (r + 1)) → Bool) ≃
        ((Fin n → Bool) × (Fin L → Bool)) × (Fin L → Fin r → Bool) :=
      { toFun := fun τ ↦
          ((fun i ↦ τ ⟨i.1, by omega⟩,
            fun e ↦ τ ⟨n + e.1 * (r + 1), by
              have := Nat.mul_le_mul_right (r + 1) e.2; nlinarith⟩),
           fun e t ↦ τ ⟨n + e.1 * (r + 1) + 1 + t.1, by
             have := Nat.mul_le_mul_right (r + 1) e.2; nlinarith [t.2]⟩)
        invFun := fun ⟨⟨σ, u⟩, w⟩ z ↦
          if hz : z.1 < n then σ ⟨z.1, hz⟩
          else
            let e := (z.1 - n) / (r + 1)
            let s := (z.1 - n) % (r + 1)
            have he : e < L := Nat.div_lt_of_lt_mul (by
              have hz2 : (z : ℕ) < n + L * (r + 1) := z.2
              have hmc := mul_comm (r + 1) L
              omega)
            if hs0 : s = 0 then u ⟨e, he⟩
            else w ⟨e, he⟩ ⟨s - 1, by
              have hlt : s < r + 1 := Nat.mod_lt (z.1 - n) (Nat.succ_pos r)
              omega⟩
        left_inv := fun τ ↦ by
          ext ⟨z, hz⟩
          by_cases hzn : z < n
          · simp [hzn]
          · simp only [hzn, ↓reduceDIte]
            have hdiv := Nat.div_add_mod (z - n) (r + 1)
            have hmc := mul_comm (r + 1) ((z - n) / (r + 1))
            by_cases hs0 : (z - n) % (r + 1) = 0
            · simp only [hs0, ↓reduceDIte]; congr 1; ext; dsimp only; omega
            · simp only [hs0, ↓reduceDIte]; congr 1; ext; dsimp only; omega
        right_inv := fun ⟨⟨σ, u⟩, w⟩ ↦ by
          refine Prod.ext (Prod.ext (by ext i; simp [i.2]) ?_) ?_
          · ext e
            have hnot : ¬ (n + e.1 * (r + 1) < n) := by omega
            have hsub : n + e.1 * (r + 1) - n = e.1 * (r + 1) := by omega
            have hdiv : e.1 * (r + 1) / (r + 1) = e.1 := Nat.mul_div_cancel _ (Nat.succ_pos r)
            have hmod : e.1 * (r + 1) % (r + 1) = 0 := Nat.mul_mod_left _ _
            simp only [hnot, ↓reduceDIte, hsub, hmod]
            congr 1; ext; exact hdiv
          · ext e t
            have hnot : ¬ (n + e.1 * (r + 1) + 1 + t.1 < n) := by omega
            have hsub : n + e.1 * (r + 1) + 1 + t.1 - n = (1 + t.1) + e.1 * (r + 1) := by omega
            have hlt_s : 1 + t.1 < r + 1 := by omega
            have hdiv : ((1 + t.1) + e.1 * (r + 1)) / (r + 1) = e.1 := by
              rw [Nat.add_mul_div_right _ _ (Nat.succ_pos r), Nat.div_eq_of_lt hlt_s, zero_add]
            have hmod : ((1 + t.1) + e.1 * (r + 1)) % (r + 1) = 1 + t.1 := by
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_s]
            have hne0 : 1 + t.1 ≠ 0 := by omega
            simp only [hnot, ↓reduceDIte, hsub, hmod, hne0]
            congr 1 <;> ext <;> simp [hdiv] }
    let τBase (σ : Fin n → Bool) (u : Fin L → Bool) (v : ℕ) : Bool :=
      if hv : v < n then σ ⟨v, hv⟩
      else if he : (v - n) % (r + 1) = 0 ∧ (v - n) / (r + 1) < L then
        u ⟨(v - n) / (r + 1), he.2⟩
      else false
    have hmain_vars : ∀ v ∈ mainClauses.vars,
        v < n ∨ ((v - n) % (r + 1) = 0 ∧ (v - n) / (r + 1) < L) := by
      intro v hv
      obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
      obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hc
      have hj : j < m := List.mem_range.mp hjR
      rw [List.getD_eq_getElem _ _ hj] at hb
      obtain ⟨l, hl, heq⟩ := List.mem_map.mp hb
      by_cases hl2 : l.2 = true
      · simp only [hl2, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        exact Or.inl (Finset.mem_range.mp (vars_normCNF_subset n φ.formula
          (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hl⟩))))
      · have hlf : l.2 = false := Bool.eq_false_iff.mpr hl2
        simp only [hlf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        have hmem_neg : (j, l.1) ∈ negs := (mem_negOccs_iff Cs (j, l.1)).mpr ⟨hj, hlf ▸ hl⟩
        have hidx : negs.idxOf (j, l.1) < L := List.idxOf_lt_length_of_mem hmem_neg
        right
        have hsub : n + negs.idxOf (j, l.1) * (r + 1) - n = negs.idxOf (j, l.1) * (r + 1) := by
          omega
        rw [hsub, Nat.mul_mod_left, Nat.mul_div_cancel _ (Nat.succ_pos r)]
        exact ⟨rfl, hidx⟩
    have heval_iff : ∀ p : ((Fin n → Bool) × (Fin L → Bool)) × (Fin L → Fin r → Bool),
        evalDeclaredCNF ⟨n + L * (r + 1), mainClauses ++ xuClauses ++ xwClauses ++ uwClauses⟩
          (splitAssign.symm p) = true ↔
        (CNF.eval (τBase p.1.1 p.1.2) mainClauses = true ∧
          ∀ e : Fin L,
            (p.1.1 ⟨(negs[e.1]).2, hneg_var e⟩ || p.1.2 e) = true ∧
              ∀ t : Fin r,
                (p.1.1 ⟨(negs[e.1]).2, hneg_var e⟩ || p.2 e t) = true ∧
                  (p.1.2 e || p.2 e t) = true) := by
      rintro ⟨⟨σ, u⟩, w⟩
      let τNat (v : ℕ) : Bool :=
        if h : v < n + L * (r + 1) then splitAssign.symm ((σ, u), w) ⟨v, h⟩ else false
      have hτ_var : ∀ i : Fin n, τNat i.1 = σ i := fun i ↦ by
        have hi : i.1 < n + L * (r + 1) := by omega
        simp [τNat, splitAssign, i.2, hi]
      have hτ_u : ∀ e : Fin L, τNat (n + e.1 * (r + 1)) = u e := fun e ↦ by
        have hw : n + e.1 * (r + 1) < n + L * (r + 1) := by
          have := Nat.mul_le_mul_right (r + 1) e.2; nlinarith
        have heq := congrFun
          (congrArg Prod.snd (congrArg Prod.fst (splitAssign.right_inv ((σ, u), w)))) e
        dsimp only [τNat]; rw [dite_eq_left hw]; exact heq
      have hτ_w : ∀ (e : Fin L) (t : Fin r),
          τNat (n + e.1 * (r + 1) + 1 + t.1) = w e t := fun e t ↦ by
        have hw : n + e.1 * (r + 1) + 1 + t.1 < n + L * (r + 1) := by
          have := Nat.mul_le_mul_right (r + 1) e.2; nlinarith [t.2]
        have heq := congrFun (congrFun
          (congrArg Prod.snd (splitAssign.right_inv ((σ, u), w))) e) t
        dsimp only [τNat]; rw [dite_eq_left hw]; exact heq
      have hmain_eq : CNF.eval τNat mainClauses = CNF.eval (τBase σ u) mainClauses := by
        refine CNF.eval_congr fun v hv ↦ ?_
        rcases hmain_vars v hv with hvn | ⟨hmod0, hdiv_lt⟩
        · simp [τBase, hvn, hτ_var ⟨v, hvn⟩]
        · by_cases hvn : v < n
          · simp [τBase, hvn, hτ_var ⟨v, hvn⟩]
          · have hv_eq : v = n + ((v - n) / (r + 1)) * (r + 1) := by
              have hd := Nat.div_add_mod (v - n) (r + 1)
              rw [hmod0, add_zero, mul_comm] at hd; omega
            rw [hv_eq, hτ_u ⟨(v - n) / (r + 1), hdiv_lt⟩]
            dsimp only [τBase]
            have hnot' : ¬ (n + (v - n) / (r + 1) * (r + 1) < n) := by omega
            have hsub' : n + (v - n) / (r + 1) * (r + 1) - n = (v - n) / (r + 1) * (r + 1) := by
              omega
            rw [dite_eq_right hnot']
            have hcond : ((n + (v - n) / (r + 1) * (r + 1) - n) % (r + 1) = 0 ∧
                (n + (v - n) / (r + 1) * (r + 1) - n) / (r + 1) < L) := by
              rw [hsub', Nat.mul_mod_left, Nat.mul_div_cancel _ (Nat.succ_pos r)]
              exact ⟨rfl, hdiv_lt⟩
            rw [dite_eq_left hcond]
            congr 1; ext; dsimp only
            rw [hsub', Nat.mul_div_cancel _ (Nat.succ_pos r)]
      rw [evalDeclaredCNF_eq_eval]
      change (CNF.eval τNat (mainClauses ++ xuClauses ++ xwClauses ++ uwClauses) = true) ↔ _
      simp only [List.append_assoc, CNF.eval_append, Bool.and_eq_true, hmain_eq]
      refine and_congr_right fun _ ↦ ?_
      rw [CNF.eval_eq_true_iff, CNF.eval_flatMap_eq_true_iff, CNF.eval_flatMap_eq_true_iff]
      constructor
      · rintro ⟨hxu, hxw, huw⟩ e
        refine ⟨?_, fun t ↦ ⟨?_, ?_⟩⟩
        · have hc := hxu _ (List.mem_map.mpr ⟨e.1, List.mem_range.mpr e.2, rfl⟩)
          rw [List.getD_eq_getElem _ _ e.2] at hc
          simpa [Clause.eval_cons, Clause.eval_nil, Literal.eval,
            hτ_var ⟨(negs[e.1]).2, hneg_var e⟩, hτ_u e] using hc
        · have hc := ((CNF.eval_eq_true_iff _ _).mp (hxw e.1 (List.mem_range.mpr e.2))) _
            (List.mem_map.mpr ⟨t.1, List.mem_range.mpr t.2, rfl⟩)
          rw [List.getD_eq_getElem _ _ e.2] at hc
          simpa [Clause.eval_cons, Clause.eval_nil, Literal.eval,
            hτ_var ⟨(negs[e.1]).2, hneg_var e⟩, hτ_w e t] using hc
        · have hc := ((CNF.eval_eq_true_iff _ _).mp (huw e.1 (List.mem_range.mpr e.2))) _
            (List.mem_map.mpr ⟨t.1, List.mem_range.mpr t.2, rfl⟩)
          simpa [Clause.eval_cons, Clause.eval_nil, Literal.eval, hτ_u e, hτ_w e t] using hc
      · intro hall
        refine ⟨fun c hc ↦ ?_, fun eNat heR ↦ ?_, fun eNat heR ↦ ?_⟩
        · obtain ⟨eNat, heR, rfl⟩ := List.mem_map.mp hc
          have he : eNat < L := List.mem_range.mp heR
          rw [List.getD_eq_getElem _ _ he]
          simpa [Clause.eval_cons, Clause.eval_nil, Literal.eval,
            hτ_var ⟨(negs[eNat]).2, hneg_var ⟨eNat, he⟩⟩, hτ_u ⟨eNat, he⟩] using
            (hall ⟨eNat, he⟩).1
        · have he : eNat < L := List.mem_range.mp heR
          refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
          obtain ⟨tNat, htR, rfl⟩ := List.mem_map.mp hc
          have ht : tNat < r := List.mem_range.mp htR
          rw [List.getD_eq_getElem _ _ he]
          simpa [Clause.eval_cons, Clause.eval_nil, Literal.eval,
            hτ_var ⟨(negs[eNat]).2, hneg_var ⟨eNat, he⟩⟩, hτ_w ⟨eNat, he⟩ ⟨tNat, ht⟩] using
            ((hall ⟨eNat, he⟩).2 ⟨tNat, ht⟩).1
        · have he : eNat < L := List.mem_range.mp heR
          refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
          obtain ⟨tNat, htR, rfl⟩ := List.mem_map.mp hc
          have ht : tNat < r := List.mem_range.mp htR
          simpa [Clause.eval_cons, Clause.eval_nil, Literal.eval,
            hτ_u ⟨eNat, he⟩, hτ_w ⟨eNat, he⟩ ⟨tNat, ht⟩] using
            ((hall ⟨eNat, he⟩).2 ⟨tNat, ht⟩).2
    rw [← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeEquiv splitAssign.symm
        (p := fun p : ((Fin n → Bool) × (Fin L → Bool)) × (Fin L → Fin r → Bool) ↦
          CNF.eval (τBase p.1.1 p.1.2) mainClauses = true ∧
            ∀ e : Fin L,
              (p.1.1 ⟨(negs[e.1]).2, hneg_var e⟩ || p.1.2 e) = true ∧
                ∀ t : Fin r,
                  (p.1.1 ⟨(negs[e.1]).2, hneg_var e⟩ || p.2 e t) = true ∧
                    (p.1.2 e || p.2 e t) = true)
        (q := fun τ : Fin (n + L * (r + 1)) → Bool ↦
          evalDeclaredCNF ⟨n + L * (r + 1),
            mainClauses ++ xuClauses ++ xwClauses ++ uwClauses⟩ τ = true)
        (fun p ↦ (heval_iff p).symm)).symm]
    let sigmaEquiv : {p : ((Fin n → Bool) × (Fin L → Bool)) × (Fin L → Fin r → Bool) //
        CNF.eval (τBase p.1.1 p.1.2) mainClauses = true ∧
          ∀ e : Fin L,
            (p.1.1 ⟨(negs[e.1]).2, hneg_var e⟩ || p.1.2 e) = true ∧
              ∀ t : Fin r,
                (p.1.1 ⟨(negs[e.1]).2, hneg_var e⟩ || p.2 e t) = true ∧
                  (p.1.2 e || p.2 e t) = true} ≃
        Σ su : {su : (Fin n → Bool) × (Fin L → Bool) //
          CNF.eval (τBase su.1 su.2) mainClauses = true},
          ∀ e : Fin L,
            {we : Fin r → Bool //
              (su.1.1 ⟨(negs[e.1]).2, hneg_var e⟩ || su.1.2 e) = true ∧
                ∀ t : Fin r,
                  (su.1.1 ⟨(negs[e.1]).2, hneg_var e⟩ || we t) = true ∧
                    (su.1.2 e || we t) = true} :=
      { toFun := fun ⟨⟨su, w⟩, hm, hw⟩ ↦ ⟨⟨su, hm⟩, fun e ↦ ⟨w e, hw e⟩⟩
        invFun := fun ⟨⟨su, hm⟩, W⟩ ↦ ⟨(su, fun e ↦ (W e).1), hm, fun e ↦ (W e).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr sigmaEquiv, Fintype.card_sigma]
    simp_rw [Fintype.card_pi, card_local_monotone_w]
    let gWeight (σ : Fin n → Bool) (u : Fin L → Bool) : ℕ :=
      if CNF.eval (τBase σ u) mainClauses = true then
        ∏ e : Fin L,
          if σ ⟨(negs[e.1]).2, hneg_var e⟩ = false ∧ u e = false then 0
          else if σ ⟨(negs[e.1]).2, hneg_var e⟩ = true ∧ u e = true then 2 ^ r
          else 1
      else 0
    have hsum_subtype :
        (∑ su : {su : (Fin n → Bool) × (Fin L → Bool) //
          CNF.eval (τBase su.1 su.2) mainClauses = true},
          ∏ e : Fin L,
            if su.1.1 ⟨(negs[e.1]).2, hneg_var e⟩ = false ∧ su.1.2 e = false then 0
            else if su.1.1 ⟨(negs[e.1]).2, hneg_var e⟩ = true ∧ su.1.2 e = true then 2 ^ r
            else 1) =
        ∑ σ : Fin n → Bool, ∑ u : Fin L → Bool, gWeight σ u := by
      rw [← Fintype.sum_prod_type (f := fun su : (Fin n → Bool) × (Fin L → Bool) ↦
        gWeight su.1 su.2)]
      symm; simp only [gWeight, ← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter fun su : (Fin n → Bool) × (Fin L → Bool) ↦
        CNF.eval (τBase su.1 su.2) mainClauses = true) (fun _ ↦ by simp) _
    rw [hsum_subtype, Finset.sum_nat_mod]
    have hinner_mod : ∀ σ : Fin n → Bool,
        (∑ u : Fin L → Bool, gWeight σ u) % (2 ^ r) =
          (if evalDeclaredCNF φ σ = true then 1 else 0) % (2 ^ r) := by
      intro σ
      let u₀ : Fin L → Bool := fun e ↦ !(σ ⟨(negs[e.1]).2, hneg_var e⟩)
      rw [Finset.sum_nat_mod, Finset.sum_eq_single u₀]
      · simp only [Nat.mod_mod]
        have hprod1 : (∏ e : Fin L,
            if σ ⟨(negs[e.1]).2, hneg_var e⟩ = false ∧ u₀ e = false then 0
            else if σ ⟨(negs[e.1]).2, hneg_var e⟩ = true ∧ u₀ e = true then 2 ^ r
            else 1) = 1 := by
          have hb : ∀ (b : Bool) (M : ℕ),
              (if b = false ∧ (!b) = false then 0
               else if b = true ∧ (!b) = true then M else 1) = 1 := by
            intro b M; cases b <;> simp
          dsimp only [u₀]
          exact Finset.prod_eq_one fun e _ ↦ hb _ _
        have hmain_u0 : CNF.eval (τBase σ u₀) mainClauses = evalDeclaredCNF φ σ := by
          let σNat (v : ℕ) : Bool := if h : v < n then σ ⟨v, h⟩ else false
          have hev_Cs : Cs.eval σNat = evalDeclaredCNF φ σ := eval_normCNF_eq hwf _
          rw [← hev_Cs]
          apply Bool.eq_iff_iff.mpr
          rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
          constructor
          · intro hm c hc
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
            have hmj := hm _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
            rw [List.getD_eq_getElem _ _ hj] at hmj
            change ((Cs[j].map _).any fun l' : Literal ℕ ↦ τBase σ u₀ l'.1 == l'.2) = true at hmj
            obtain ⟨l', hl'_m, hev'⟩ := List.any_eq_true.mp hmj
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'_m
            change (Cs[j].any fun l ↦ σNat l.1 == l.2) = true
            refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
            have hlv : l.1 < n :=
              Finset.mem_range.mp (vars_normCNF_subset n φ.formula
                (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hl⟩)))
            by_cases hl2 : l.2 = true
            · simp only [hl2, ↓reduceIte, τBase, hlv, ↓reduceDIte, σNat] at hev' ⊢
              exact hev'
            · have hlf : l.2 = false := Bool.eq_false_iff.mpr hl2
              simp only [hlf, Bool.false_eq_true, ↓reduceIte] at hev'
              have hmem_neg : (j, l.1) ∈ negs := (mem_negOccs_iff Cs (j, l.1)).mpr ⟨hj, hlf ▸ hl⟩
              set eIdx := negs.idxOf (j, l.1)
              have heIdx : eIdx < L := List.idxOf_lt_length_of_mem hmem_neg
              have hnegs_e : negs[eIdx] = (j, l.1) := List.getElem_idxOf heIdx
              have hτ_e : τBase σ u₀ (n + eIdx * (r + 1)) = !(σ ⟨l.1, hlv⟩) := by
                dsimp only [τBase, u₀]
                have hnot : ¬ (n + eIdx * (r + 1) < n) := by omega
                have hsub : n + eIdx * (r + 1) - n = eIdx * (r + 1) := by omega
                rw [dite_eq_right hnot]
                have hcond : (n + eIdx * (r + 1) - n) % (r + 1) = 0 ∧
                    (n + eIdx * (r + 1) - n) / (r + 1) < L := by
                  simp [hsub, Nat.mul_div_cancel _ (Nat.succ_pos r), heIdx]
                rw [dite_eq_left hcond]
                congr 2; ext; dsimp only
                simp [hsub, Nat.mul_div_cancel _ (Nat.succ_pos r), hnegs_e]
              rw [hτ_e] at hev'
              dsimp only [σNat]
              rw [dite_eq_left hlv, hlf]
              cases h : σ ⟨l.1, hlv⟩ <;> simp [h] at hev' ⊢
          · intro hCs c' hc'
            obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hc'
            have hj : j < m := List.mem_range.mp hjR
            rw [List.getD_eq_getElem _ _ hj]
            obtain ⟨l, hl, hev⟩ := List.any_eq_true.mp (hCs Cs[j] (List.getElem_mem hj))
            have hlv : l.1 < n := Finset.mem_range.mp (vars_normCNF_subset n φ.formula
              (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hl⟩)))
            change ((Cs[j].map _).any fun l' : Literal ℕ ↦ τBase σ u₀ l'.1 == l'.2) = true
            refine List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
            by_cases hl2 : l.2 = true
            · simp only [hl2, ↓reduceIte, τBase, hlv, ↓reduceDIte]; simpa [σNat, hlv, hl2] using hev
            · have hlf : l.2 = false := Bool.eq_false_iff.mpr hl2
              simp only [hlf, Bool.false_eq_true, ↓reduceIte]
              have hmem_neg : (j, l.1) ∈ negs := (mem_negOccs_iff Cs (j, l.1)).mpr ⟨hj, hlf ▸ hl⟩
              set eIdx := negs.idxOf (j, l.1)
              have heIdx : eIdx < L := List.idxOf_lt_length_of_mem hmem_neg
              have hnegs_e : negs[eIdx] = (j, l.1) := List.getElem_idxOf heIdx
              have hτ_e : τBase σ u₀ (n + eIdx * (r + 1)) = !(σ ⟨l.1, hlv⟩) := by
                dsimp only [τBase, u₀]
                have hnot : ¬ (n + eIdx * (r + 1) < n) := by omega
                have hsub : n + eIdx * (r + 1) - n = eIdx * (r + 1) := by omega
                rw [dite_eq_right hnot]
                have hcond : (n + eIdx * (r + 1) - n) % (r + 1) = 0 ∧
                    (n + eIdx * (r + 1) - n) / (r + 1) < L := by
                  simp [hsub, Nat.mul_div_cancel _ (Nat.succ_pos r), heIdx]
                rw [dite_eq_left hcond]
                congr 2; ext; dsimp only
                simp [hsub, Nat.mul_div_cancel _ (Nat.succ_pos r), hnegs_e]
              rw [hτ_e]
              dsimp only [Literal.eval, σNat] at hev
              rw [dite_eq_left hlv, hlf] at hev
              cases h : σ ⟨l.1, hlv⟩ <;> simp [h] at hev ⊢
        simp only [gWeight, hmain_u0, hprod1]
      · intro u _ hne
        have hex : ∃ e : Fin L, u e ≠ u₀ e := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨e₀, he₀⟩ := hex
        dsimp only [gWeight]
        split_ifs with hm
        · have hdvd : 2 ^ r ∣ ∏ e : Fin L,
              if σ ⟨(negs[e.1]).2, hneg_var e⟩ = false ∧ u e = false then 0
              else if σ ⟨(negs[e.1]).2, hneg_var e⟩ = true ∧ u e = true then 2 ^ r
              else 1 := by
            refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ e₀))
            dsimp only [u₀] at he₀
            cases hsx : σ ⟨(negs[e₀.1]).2, hneg_var e₀⟩ <;> cases hue : u e₀ <;>
              simp [hsx, hue] at he₀ ⊢
          exact Nat.mod_eq_zero_of_dvd hdvd
        · exact Nat.zero_mod _
      · intro hmem; exact (hmem (Finset.mem_univ u₀)).elim
    simp_rw [hinner_mod]
    rw [← Finset.sum_nat_mod, modelCount_eq_card_satisfying φ, Finset.card_filter]
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    rw [SharpDeclaredSAT_of_wellFormed_false hwff]
    simp only [toMonotoneDeclaredCNF, hwff, Bool.false_eq_true, ↓reduceIte,
      DeclaredCNF.modelCount]
    rw [CNF.modelCountOn_eq_zero_of_nil_mem (List.mem_singleton_self _) _]

end Papers.arxiv_2304_02524

end
