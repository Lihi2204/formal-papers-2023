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

public import Papers.arxiv_2304_02524.CombinedStageBi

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
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Appendix B.2 (Theorem 7, Stage 5): Equality Realization and Combined `#MON-BI-PL-3DEG-2SAT`

Formalizes **Stage 5** (`realizeEqCNF`, replacing every explicit equality wire `(u, v)` of an
`EqCNF` with a `(4 * m₄)`-clause positive Fibonacci `2-SAT` wire) and **Theorem 7**
(, `qpl_paper.tex:690–710`):
1. `#MON-BI-PL-3DEG-2SAT` is `#P`-complete (`combined2sat_part1`).
2. `⊕MON-BI-PL-3DEG-2SAT` (`#_2 MON-BI-PL-3DEG-2SAT`) is `⊕P`-complete (`combined2sat_part2`).

Also proves a non-degenerate intended-domain witness (`monBiPlThreeDegTwoSATWitness_spec`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Stage 5 (`realizeEqCNF`): Definition and Polynomial-Time Computability -/

/-- **Stage 5 (`realizeEqCNF m₄ E`)**: replaces each equality wire `(u_l, v_l)` of `E` by a
`(2 * (2 * m₄))`-clause positive `2-SAT` chain with `2 * (2 * m₄) - 1` internal degree-`2`
variables, preserving monotonicity, bipartiteness, degree `≤ 3`, straight-line planarity, and model
count modulo any `M ∣ Nat.fib (2 * m₄)`. -/
@[expose]
def realizeEqCNF (m₄ : ℕ) (E : EqCNF) : DeclaredCNF :=
  let n := E.numVars
  let L := E.eqs.length
  let k := 2 * m₄
  let W := 2 * k - 1
  let chainClauses : CNF ℕ :=
    (List.range L).flatMap fun l ↦
      let p := E.eqs.getD l (0, 0)
      (List.range (2 * k)).map fun t ↦
        [(if decide (t = 0) then p.1 else n + l * W + (t - 1), true),
         (if decide (t + 1 = 2 * k) then p.2 else n + l * W + t, true)]
  ⟨n + L * W, E.clauses ++ chainClauses⟩

theorem computableInPolyTime_realizeEqCNF_pair :
    ComputableInPolyTime (fun p : ℕ × EqCNF ↦ realizeEqCNF p.1 p.2)
      (encPair encUnary encEqCNF) encUnaryDeclaredCNF := by
  let m4Of (p : ℕ × EqCNF) : ℕ := p.1
  let kOf (p : ℕ × EqCNF) : ℕ := 2 * m4Of p
  let twoKOf (p : ℕ × EqCNF) : ℕ := 2 * kOf p
  let WOf (p : ℕ × EqCNF) : ℕ := twoKOf p - 1
  let nOf (p : ℕ × EqCNF) : ℕ := p.2.numVars
  let csOf (p : ℕ × EqCNF) : CNF ℕ := p.2.clauses
  let eqsOf (p : ℕ × EqCNF) : List (ℕ × ℕ) := p.2.eqs
  let LOf (p : ℕ × EqCNF) : ℕ := (eqsOf p).length
  have hm4 := ComputableInPolyTime.fst encUnary encEqCNF
  have hE := ComputableInPolyTime.snd encUnary encEqCNF
  have hk : ComputableInPolyTime kOf (encPair encUnary encEqCNF) encUnary :=
    (ComputableInPolyTime.unary_add' hm4 hm4).of_enc_eq fun p ↦
      congrArg encUnary (Nat.two_mul (m4Of p))
  have h2k : ComputableInPolyTime twoKOf (encPair encUnary encEqCNF) encUnary :=
    (ComputableInPolyTime.unary_add' hk hk).of_enc_eq fun p ↦
      congrArg encUnary (Nat.two_mul (kOf p))
  have hW : ComputableInPolyTime WOf (encPair encUnary encEqCNF) encUnary :=
    ComputableInPolyTime.unary_sub' h2k (ComputableInPolyTime.const 1)
  have hn := computableInPolyTime_eqCNF_numVars.comp hE
  have hcs := computableInPolyTime_eqCNF_clauses.comp hE
  have heqs := computableInPolyTime_eqCNF_eqs.comp hE
  have hL := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp heqs
  have hN' := ComputableInPolyTime.unary_add' hn (computableInPolyTime_unary_mul hL hW)
  have hposCl : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ ([(q.1, true), (q.2, true)] : Clause ℕ))
      (encPair encNat encNat) (encClause encNat) := by fun_prop
  have hchain : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (LOf p)).flatMap fun l ↦
          let q := (eqsOf p).getD l (0, 0)
          (List.range (twoKOf p)).map fun t ↦
            ([(if decide (t = 0) then q.1 else nOf p + l * WOf p + (t - 1), true),
              (if decide (t + 1 = twoKOf p) then q.2 else nOf p + l * WOf p + t, true)] :
              Clause ℕ))
      (encPair encUnary encEqCNF) encCNF := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have hl := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    have hp_get := ComputableInPolyTime.listGetDWithInput (heqs.comp hq1) hl ((0, 0) : ℕ × ℕ)
    have hu_eq := (ComputableInPolyTime.fst encNat encNat).comp hp_get
    have hv_eq := (ComputableInPolyTime.snd encNat encNat).comp hp_get
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (h2k.comp hq1)) ?_
    have hs1 := ComputableInPolyTime.fst (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have ht := ComputableInPolyTime.snd (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have ht0 : ComputableInPolyTime
        (fun s : ((ℕ × EqCNF) × ℕ) × ℕ ↦ decide (s.2 = 0))
        (encPair (encPair (encPair encUnary encEqCNF) encUnary) encUnary) encBool :=
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp ht)
        (ComputableInPolyTime.const 1)).of_enc_eq fun ⟨_, t'⟩ ↦ by rcases t' with _ | _ <;> rfl
    have htLast : ComputableInPolyTime
        (fun s : ((ℕ × EqCNF) × ℕ) × ℕ ↦ decide (s.2 + 1 = twoKOf s.1.1))
        (encPair (encPair (encPair encUnary encEqCNF) encUnary) encUnary) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)))
        (ComputableInPolyTime.unary_to_binary.comp ((h2k.comp hq1).comp hs1))
    have hbaseU := ComputableInPolyTime.unary_add' ((hn.comp hq1).comp hs1)
      (computableInPolyTime_unary_mul (hl.comp hs1) ((hW.comp hq1).comp hs1))
    have hprevB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hbaseU
        (ComputableInPolyTime.unary_sub' ht (ComputableInPolyTime.const 1)))
    have hcurB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hbaseU ht)
    have hlit1 := ht0.ite (hu_eq.comp hs1) hprevB
    have hlit2 := htLast.ite (hv_eq.comp hs1) hcurB
    exact (hposCl.comp (hlit1.prod hlit2)).of_enc_eq fun _ ↦ rfl
  have hallCl := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hcs.prod hchain)
  exact (computableInPolyTime_declaredCNFMk hN' hallCl).of_enc_eq fun _ ↦ rfl

/-! ### 2. Structural Invariants of `realizeEqCNF` -/

theorem realizeEqCNF_wellFormed {m₄ : ℕ} (hm4 : 1 ≤ m₄) {E : EqCNF} (hwf : E.WellFormed) :
    (realizeEqCNF m₄ E).WellFormed := by
  let n := E.numVars
  let L := E.eqs.length
  let k := 2 * m₄
  let W := 2 * k - 1
  intro v hv
  dsimp only [realizeEqCNF] at hv ⊢
  rw [cnf_vars_append_eq, List.mem_append] at hv
  rcases hv with hv0 | hvc
  · have := hwf.1 v hv0; omega
  · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hvc
    obtain ⟨l, hlR, hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hc'
    have hl : l < L := List.mem_range.mp hlR
    have ht : t < 2 * k := List.mem_range.mp htR
    have hp := hwf.2 E.eqs[l] (List.getElem_mem hl)
    rw [List.getD_eq_getElem _ _ hl] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · by_cases ht0 : t = 0
      · simp only [ht0, decide_true, ↓reduceIte]; omega
      · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have : l * W + (t - 1) < L * W := by
          have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hl)
          have htm : t - 1 < W := by dsimp only [W, k] at *; omega
          nlinarith
        dsimp only [L, W, k] at this; omega
    · by_cases htl : t + 1 = 2 * (2 * m₄)
      · simp only [htl, decide_true, ↓reduceIte]; omega
      · simp only [htl, decide_false, Bool.false_eq_true, ↓reduceIte]
        have : l * W + t < L * W := by
          have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hl)
          have htm : t < W := by dsimp only [W, k] at *; omega
          nlinarith
        dsimp only [L, W, k] at this; omega

theorem realizeEqCNF_isPositive {m₄ : ℕ} (hm4 : 1 ≤ m₄) {E : EqCNF} (hwf : E.WellFormed)
    (hpos : ∀ c ∈ E.clauses, ∀ l ∈ c, l.2 = true) :
    IsPositiveCNF (realizeEqCNF m₄ E) := by
  refine ⟨realizeEqCNF_wellFormed hm4 hwf, fun c hc l hl ↦ ?_⟩
  dsimp only [realizeEqCNF] at hc
  rw [List.mem_append] at hc
  rcases hc with hc0 | hcc
  · exact hpos c hc0 l hl
  · obtain ⟨_, _, hc'⟩ := List.mem_flatMap.mp hcc
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> rfl

theorem realizeEqCNF_isKSAT {m₄ : ℕ} (hm4 : 1 ≤ m₄) {E : EqCNF} (hwf : E.WellFormed)
    (hlen : ∀ c ∈ E.clauses, c.length ≤ 2) :
    IsKSAT 2 (realizeEqCNF m₄ E) := by
  refine ⟨realizeEqCNF_wellFormed hm4 hwf, fun c hc ↦ ?_⟩
  dsimp only [realizeEqCNF] at hc
  rw [List.mem_append] at hc
  rcases hc with hc0 | hcc
  · exact hlen c hc0
  · obtain ⟨_, _, hc'⟩ := List.mem_flatMap.mp hcc
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc'
    exact le_rfl

theorem realizeEqCNF_isBipartite {m₄ : ℕ} (hm4 : 1 ≤ m₄) {E : EqCNF} (hwf : E.WellFormed)
    (part : ℕ → Bool)
    (hcl : ∀ c ∈ E.clauses,
      ∃ h : c.length = 2,
        (c[0]'(by omega)).1 ≠ (c[1]'(by omega)).1 ∧
        (c[0]'(by omega)).2 = true ∧ (c[1]'(by omega)).2 = true ∧
        part (c[0]'(by omega)).1 ≠ part (c[1]'(by omega)).1)
    (heq_part : ∀ p ∈ E.eqs, part p.1 = part p.2) :
    IsBipartiteCNF (realizeEqCNF m₄ E) := by
  let n := E.numVars
  let L := E.eqs.length
  let k := 2 * m₄
  let W := 2 * k - 1
  have hW_pos : 0 < W := by dsimp only [W, k]; omega
  have hwf_out := realizeEqCNF_wellFormed hm4 hwf
  let part' (w : Fin (realizeEqCNF m₄ E).numVars) : Bool :=
    if w.1 < n then part w.1
    else
      let rem := w.1 - n
      let l := rem / W
      let s := rem % W
      if s % 2 = 0 then !(part (E.eqs.getD l (0, 0)).1) else part (E.eqs.getD l (0, 0)).1
  have hpart_old : ∀ (v : ℕ) (hv : v < (realizeEqCNF m₄ E).numVars),
      v < n → part' ⟨v, hv⟩ = part v := fun v hv hlt ↦ by
    dsimp only [part']; rw [ite_eq_left hlt]
  have hpart_ch : ∀ (l s : ℕ) (hl : l < L) (hs : s < W)
      (hv : n + l * W + s < (realizeEqCNF m₄ E).numVars),
      part' ⟨n + l * W + s, hv⟩ =
        if s % 2 = 0 then !(part E.eqs[l].1) else part E.eqs[l].1 := fun l s hl hs hv ↦ by
    dsimp only [part']
    rw [ite_eq_right (by omega)]
    have hsub : n + l * W + s - n = s + W * l := by have := mul_comm l W; omega
    have hdiv : (s + W * l) / W = l := by
      rw [Nat.add_mul_div_left _ _ hW_pos, Nat.div_eq_of_lt hs, zero_add]
    have hmod : (s + W * l) % W = s := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    simp only [hsub, hdiv, hmod, List.getD_eq_getElem _ _ hl]
  refine isBipartiteCNF_of_twoClause_part hwf_out part' fun c hc ↦ ?_
  dsimp only [realizeEqCNF] at hc
  rw [List.mem_append] at hc
  rcases hc with hc0 | hcc
  · obtain ⟨hl2, _, hp0, hp1, hpne⟩ := hcl c hc0
    rcases hc_eq : c with _ | ⟨l0, _ | ⟨l1, _ | _⟩⟩ <;> simp [hc_eq] at hl2
    simp only [hc_eq, List.getElem_cons_zero, List.getElem_cons_succ] at hp0 hp1 hpne
    have hl0_n : l0.1 < n := hwf.1 _ (CNF.mem_vars.mpr ⟨c, hc0, l0.2, by simp [hc_eq]⟩)
    have hl1_n : l1.1 < n := hwf.1 _ (CNF.mem_vars.mpr ⟨c, hc0, l1.2, by simp [hc_eq]⟩)
    have hl0_N : l0.1 < (realizeEqCNF m₄ E).numVars := by
      dsimp only [realizeEqCNF]; omega
    have hl1_N : l1.1 < (realizeEqCNF m₄ E).numVars := by
      dsimp only [realizeEqCNF]; omega
    refine ⟨⟨l0.1, hl0_N⟩, ⟨l1.1, hl1_N⟩, true, true, ?_, ?_⟩
    · exact congrArg₂ List.cons (Prod.ext rfl hp0) (congrArg₂ List.cons (Prod.ext rfl hp1) rfl)
    · rw [hpart_old _ hl0_N hl0_n, hpart_old _ hl1_N hl1_n]; exact hpne
  · obtain ⟨l, hlR, hc'⟩ := List.mem_flatMap.mp hcc
    obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hc'
    have hl : l < L := List.mem_range.mp hlR
    have ht : t < 2 * k := List.mem_range.mp htR
    have hp_wf := hwf.2 E.eqs[l] (List.getElem_mem hl)
    have hp_col : part E.eqs[l].1 = part E.eqs[l].2 := heq_part E.eqs[l] (List.getElem_mem hl)
    rw [List.getD_eq_getElem _ _ hl]
    have hch_lt : ∀ s < W, n + l * W + s < (realizeEqCNF m₄ E).numVars := fun s hs ↦ by
      have : l * W + s < L * W := by
        have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hl); nlinarith
      change n + l * W + s < n + L * W; omega
    by_cases ht0 : t = 0
    · subst ht0
      have hnot_last : ¬ (0 + 1 = 2 * (2 * m₄)) := by omega
      simp only [decide_true, ↓reduceIte, hnot_last, decide_false, Bool.false_eq_true]
      have hu_N : E.eqs[l].1 < (realizeEqCNF m₄ E).numVars := by
        change E.eqs[l].1 < n + L * W; omega
      have hv_N := hch_lt 0 hW_pos
      refine ⟨⟨E.eqs[l].1, hu_N⟩, ⟨n + l * W + 0, hv_N⟩, true, true, rfl, ?_⟩
      rw [hpart_old _ hu_N hp_wf.1, hpart_ch l 0 hl hW_pos hv_N]
      simp
    · by_cases htl : t + 1 = 2 * (2 * m₄)
      · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte, htl, decide_true]
        have hs_lt : t - 1 < W := by dsimp only [W, k] at *; omega
        have hu_N := hch_lt (t - 1) hs_lt
        have hv_N : E.eqs[l].2 < (realizeEqCNF m₄ E).numVars := by
          change E.eqs[l].2 < n + L * W; omega
        refine ⟨⟨n + l * W + (t - 1), hu_N⟩, ⟨E.eqs[l].2, hv_N⟩, true, true, rfl, ?_⟩
        rw [hpart_ch l (t - 1) hl hs_lt hu_N, hpart_old _ hv_N hp_wf.2.1]
        have hev : (t - 1) % 2 = 0 := by omega
        rw [ite_eq_left hev, ← hp_col]
        cases part E.eqs[l].1 <;> decide
      · simp only [ht0, htl, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hs1 : t - 1 < W := by dsimp only [W, k] at *; omega
        have hs2 : t < W := by dsimp only [W, k] at *; omega
        have hu_N := hch_lt (t - 1) hs1
        have hv_N := hch_lt t hs2
        refine ⟨⟨n + l * W + (t - 1), hu_N⟩, ⟨n + l * W + t, hv_N⟩, true, true, rfl, ?_⟩
        rw [hpart_ch l (t - 1) hl hs1 hu_N, hpart_ch l t hl hs2 hv_N]
        by_cases hp : t % 2 = 0
        · have hp' : ¬ ((t - 1) % 2 = 0) := by omega
          rw [ite_eq_right hp', ite_eq_left hp]
          cases part E.eqs[l].1 <;> decide
        · have hp' : (t - 1) % 2 = 0 := by omega
          rw [ite_eq_left hp', ite_eq_right hp]
          cases part E.eqs[l].1 <;> decide

theorem realizeEqCNF_isThreeDeg {m₄ : ℕ} (hm4 : 1 ≤ m₄) {E : EqCNF} (hwf : E.WellFormed)
    (hdeg : E.IsThreeDeg) :
    IsThreeDegCNF (realizeEqCNF m₄ E) := by
  let n := E.numVars
  let L := E.eqs.length
  let k := 2 * m₄
  let W := 2 * k - 1
  have h2k_ge4 : 4 ≤ 2 * k := by dsimp only [k]; omega
  refine isThreeDegCNF_of_vars_count_le_three (realizeEqCNF_wellFormed hm4 hwf) (fun v _ ↦ ?_)
  let chainClauses : CNF ℕ :=
    (List.range L).flatMap fun l ↦
      let p := E.eqs.getD l (0, 0)
      (List.range (2 * k)).map fun t ↦
        [(if decide (t = 0) then p.1 else n + l * W + (t - 1), true),
         (if decide (t + 1 = 2 * k) then p.2 else n + l * W + t, true)]
  change (E.clauses ++ chainClauses).vars.count v ≤ 3
  rw [cnf_vars_append_eq, List.count_append]
  -- Permute `chainClauses.vars` into `fstList ++ sndList`
  let fstList : List ℕ :=
    (List.range L).flatMap fun l ↦
      let p := E.eqs.getD l (0, 0)
      (List.range (2 * k)).map fun t ↦
        if decide (t = 0) then p.1 else n + l * W + (t - 1)
  let sndList : List ℕ :=
    (List.range L).flatMap fun l ↦
      let p := E.eqs.getD l (0, 0)
      (List.range (2 * k)).map fun t ↦
        if decide (t + 1 = 2 * k) then p.2 else n + l * W + t
  have hperm_pair : ∀ (l : List ℕ) (f g : ℕ → ℕ),
      List.Perm (CNF.vars (l.map fun t ↦ ([(f t, true), (g t, true)] : Clause ℕ)))
        (l.map f ++ l.map g) := by
    intro l f g; induction l with
    | nil => simp [CNF.vars]
    | cons t tl ih =>
      change List.Perm (f t :: g t :: CNF.vars _) (f t :: (tl.map f ++ (g t :: tl.map g)))
      exact ((ih.cons (g t)).trans List.perm_middle.symm).cons (f t)
  have hperm_all : List.Perm chainClauses.vars (fstList ++ sndList) := by
    have hgen : ∀ K : ℕ,
        List.Perm
          (CNF.vars ((List.range K).flatMap fun l ↦
            let p := E.eqs.getD l (0, 0)
            (List.range (2 * k)).map fun t ↦
              ([(if decide (t = 0) then p.1 else n + l * W + (t - 1), true),
                (if decide (t + 1 = 2 * k) then p.2 else n + l * W + t, true)] : Clause ℕ)))
          (((List.range K).flatMap fun l ↦
              let p := E.eqs.getD l (0, 0)
              (List.range (2 * k)).map fun t ↦
                if decide (t = 0) then p.1 else n + l * W + (t - 1)) ++
            ((List.range K).flatMap fun l ↦
              let p := E.eqs.getD l (0, 0)
              (List.range (2 * k)).map fun t ↦
                if decide (t + 1 = 2 * k) then p.2 else n + l * W + t)) := by
      intro K; induction K with
      | zero => simp [CNF.vars]
      | succ K ih =>
        rw [List.range_succ, List.flatMap_append, cnf_vars_append_eq, List.flatMap_append,
          List.flatMap_append]
        simp only [List.flatMap_singleton]
        refine (ih.append (hperm_pair (List.range (2 * k)) _ _)).trans ?_
        simp only [List.append_assoc]
        refine List.Perm.append_left _ ?_
        rw [← List.append_assoc _ _ _]
        exact (List.perm_append_comm.append_right _).trans (by simp [List.append_assoc])
    exact hgen L
  rw [hperm_all.count_eq, List.count_append]
  by_cases hvn : v < n
  · have hfst_eq : fstList.filter (· < n) = E.eqs.map Prod.fst := by
      dsimp only [fstList]
      have hgen : ∀ K ≤ L,
          (((List.range K).flatMap fun l ↦
            let p := E.eqs.getD l (0, 0)
            (List.range (2 * k)).map fun t ↦
              if decide (t = 0) then p.1 else n + l * W + (t - 1)).filter (· < n)) =
          (E.eqs.take K).map Prod.fst := by
        intro K; induction K with
        | zero => simp
        | succ K ih =>
          intro hK
          have hK_lt : K < L := hK
          have hp_lt : E.eqs[K].1 < n := (hwf.2 E.eqs[K] (List.getElem_mem hK_lt)).1
          rw [List.range_succ, List.flatMap_append, List.filter_append, ih (Nat.le_of_succ_le hK),
            List.take_add_one, List.getElem?_eq_getElem hK_lt, Option.toList_some, List.map_append,
            List.map_singleton]
          congr 1
          rw [List.flatMap_singleton, List.getD_eq_getElem _ _ hK_lt]
          have hrng : List.range (2 * k) = 0 :: (List.range (2 * k - 1)).map Nat.succ := by
            rw [← List.range_succ_eq_map]; congr 1; omega
          rw [hrng, List.map_cons, List.filter_cons, List.map_map]
          simp only [decide_true, ↓reduceIte]
          rw [ite_eq_left (decide_eq_true hp_lt)]
          have hnil' : (((List.range (2 * k - 1)).map
              ((fun t ↦ if decide (t = 0) then E.eqs[K].1 else n + K * W + (t - 1)) ∘
                Nat.succ)).filter (· < n)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
            simp only [Function.comp_apply, decide_eq_true_eq]
            rw [ite_eq_right (by simp)]
            omega
          rw [hnil']
      have hres := hgen L le_rfl
      rw [List.take_of_length_le (le_refl E.eqs.length)] at hres
      exact hres
    have hsnd_eq : sndList.filter (· < n) = E.eqs.map Prod.snd := by
      dsimp only [sndList]
      have hgen : ∀ K ≤ L,
          (((List.range K).flatMap fun l ↦
            let p := E.eqs.getD l (0, 0)
            (List.range (2 * k)).map fun t ↦
              if decide (t + 1 = 2 * k) then p.2 else n + l * W + t).filter (· < n)) =
          (E.eqs.take K).map Prod.snd := by
        intro K; induction K with
        | zero => simp
        | succ K ih =>
          intro hK
          have hK_lt : K < L := hK
          have hp_lt : E.eqs[K].2 < n := (hwf.2 E.eqs[K] (List.getElem_mem hK_lt)).2.1
          rw [List.range_succ, List.flatMap_append, List.filter_append, ih (Nat.le_of_succ_le hK),
            List.take_add_one, List.getElem?_eq_getElem hK_lt, Option.toList_some, List.map_append,
            List.map_singleton]
          congr 1
          rw [List.flatMap_singleton, List.getD_eq_getElem _ _ hK_lt]
          have hrng : List.range (2 * k) = List.range (2 * k - 1) ++ [2 * k - 1] := by
            have : 2 * k = (2 * k - 1) + 1 := by omega
            conv_lhs => rw [this, List.range_succ]
          rw [hrng, List.map_append, List.filter_append]
          have hnil : (((List.range (2 * k - 1)).map fun t ↦
              if decide (t + 1 = 2 * k) then E.eqs[K].2 else n + K * W + t).filter (· < n)) =
                [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hx
            have ht : t < 2 * k - 1 := List.mem_range.mp htR
            have hne : ¬ (t + 1 = 2 * k) := by omega
            simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            omega
          rw [hnil, List.nil_append, List.map_singleton, List.filter_cons, List.filter_nil]
          have heq_last : (2 * k - 1) + 1 = 2 * k := by omega
          simp only [heq_last, decide_true, ↓reduceIte]
          rw [ite_eq_left (decide_eq_true hp_lt)]
      have hres := hgen L le_rfl
      rw [List.take_of_length_le (le_refl E.eqs.length)] at hres
      exact hres
    have hcf : fstList.count v = (E.eqs.map Prod.fst).count v := by
      simp only [← hfst_eq, List.count_filter, hvn, decide_true]
    have hcs : sndList.count v = (E.eqs.map Prod.snd).count v := by
      simp only [← hsnd_eq, List.count_filter, hvn, decide_true]
    have hdeg_v := hdeg v
    rw [EqCNF.varDeg_eq_counts] at hdeg_v
    omega
  · have hcl0 : E.clauses.vars.count v = 0 :=
      List.count_eq_zero.mpr fun hv_m ↦ hvn (hwf.1 v hv_m)
    have hfst_nd : (fstList.filter (n ≤ ·)).Nodup := by
      dsimp only [fstList]
      have hgen : ∀ K ≤ L,
          (((List.range K).flatMap fun l ↦
            let p := E.eqs.getD l (0, 0)
            (List.range (2 * k)).map fun t ↦
              if decide (t = 0) then p.1 else n + l * W + (t - 1)).filter (n ≤ ·)) =
          (List.range K).flatMap fun l ↦ (List.range W).map fun s ↦ n + l * W + s := by
        intro K; induction K with
        | zero => simp
        | succ K ih =>
          intro hK
          have hK_lt : K < L := hK
          have hp_lt := (hwf.2 E.eqs[K] (List.getElem_mem hK_lt)).1
          rw [List.range_succ, List.flatMap_append, List.filter_append, ih (Nat.le_of_succ_le hK),
            List.flatMap_append]
          congr 1
          rw [List.flatMap_singleton, List.flatMap_singleton, List.getD_eq_getElem _ _ hK_lt]
          have hrng : List.range (2 * k) = 0 :: (List.range W).map Nat.succ := by
            rw [← List.range_succ_eq_map]; congr 1; dsimp only [W]; omega
          rw [hrng, List.map_cons, List.filter_cons, List.map_map]
          have hnot_ge : decide (n ≤ E.eqs[K].1) = false := decide_eq_false (by omega)
          simp only [decide_true, ↓reduceIte, hnot_ge]
          have hmap_eq : (List.range W).map
              ((fun t ↦ if decide (t = 0) then E.eqs[K].1 else n + K * W + (t - 1)) ∘ Nat.succ) =
              (List.range W).map fun s ↦ n + K * W + s :=
            List.map_congr_left fun _ _ ↦ by simp
          rw [hmap_eq]
          exact List.filter_eq_self.mpr fun x hx ↦ by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact decide_eq_true (by omega)
      rw [hgen L le_rfl, List.nodup_flatMap]
      refine ⟨fun _ _ ↦ List.nodup_range.map fun _ _ h ↦ by omega, ?_⟩
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro l₁ l₂ _ _ hlt x hx₁ hx₂
      obtain ⟨s₁, hs₁R, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨s₂, _, heq⟩ := List.mem_map.mp hx₂
      have hs₁ : s₁ < W := List.mem_range.mp hs₁R
      have := Nat.mul_le_mul_right W hlt; nlinarith
    have hsnd_nd : (sndList.filter (n ≤ ·)).Nodup := by
      dsimp only [sndList]
      have hgen : ∀ K ≤ L,
          (((List.range K).flatMap fun l ↦
            let p := E.eqs.getD l (0, 0)
            (List.range (2 * k)).map fun t ↦
              if decide (t + 1 = 2 * k) then p.2 else n + l * W + t).filter (n ≤ ·)) =
          (List.range K).flatMap fun l ↦ (List.range W).map fun s ↦ n + l * W + s := by
        intro K; induction K with
        | zero => simp
        | succ K ih =>
          intro hK
          have hK_lt : K < L := hK
          have hp_lt := (hwf.2 E.eqs[K] (List.getElem_mem hK_lt)).2.1
          rw [List.range_succ, List.flatMap_append, List.filter_append, ih (Nat.le_of_succ_le hK),
            List.flatMap_append]
          congr 1
          rw [List.flatMap_singleton, List.flatMap_singleton, List.getD_eq_getElem _ _ hK_lt]
          have hrng : List.range (2 * k) = List.range W ++ [W] := by
            have : 2 * k = W + 1 := by dsimp only [W]; omega
            conv_lhs => rw [this, List.range_succ]
          rw [hrng, List.map_append, List.filter_append, List.map_singleton, List.filter_cons,
            List.filter_nil]
          have hlast : W + 1 = 2 * k := by dsimp only [W]; omega
          have hnot_ge : decide (n ≤ E.eqs[K].2) = false := decide_eq_false (by omega)
          simp only [hlast, decide_true, ↓reduceIte]
          rw [ite_eq_right (by rw [hnot_ge]; decide), List.append_nil]
          have hmap_eq : ((List.range W).map fun t ↦
              if decide (t + 1 = 2 * k) then E.eqs[K].2 else n + K * W + t) =
              (List.range W).map fun s ↦ n + K * W + s :=
            List.map_congr_left fun t htR ↦ by
              have ht : t < W := List.mem_range.mp htR
              have hne : ¬ (t + 1 = 2 * k) := by dsimp only [W] at ht; omega
              simp [hne]
          rw [hmap_eq]
          exact List.filter_eq_self.mpr fun x hx ↦ by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact decide_eq_true (by omega)
      rw [hgen L le_rfl, List.nodup_flatMap]
      refine ⟨fun _ _ ↦ List.nodup_range.map fun _ _ h ↦ by omega, ?_⟩
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro l₁ l₂ _ _ hlt x hx₁ hx₂
      obtain ⟨s₁, hs₁R, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨s₂, _, heq⟩ := List.mem_map.mp hx₂
      have hs₁ : s₁ < W := List.mem_range.mp hs₁R
      have := Nat.mul_le_mul_right W hlt; nlinarith
    have hf1 : fstList.count v ≤ 1 := by
      have hc : fstList.count v = (fstList.filter (n ≤ ·)).count v := by
        simp only [List.count_filter, Nat.le_of_not_lt hvn, decide_true]
      rw [hc]; exact nodup_count_le_one_nat hfst_nd v
    have hs1 : sndList.count v ≤ 1 := by
      have hc : sndList.count v = (sndList.filter (n ≤ ·)).count v := by
        simp only [List.count_filter, Nat.le_of_not_lt hvn, decide_true]
      rw [hc]; exact nodup_count_le_one_nat hsnd_nd v
    omega

/-! ### 3. Straight-Line Planarity of `realizeEqCNF` -/

theorem realizeEqCNF_isStraightLinePlanar {m₄ : ℕ} (hm4 : 1 ≤ m₄) {E : EqCNF}
    (hsl : E.IsStraightLinePlanar) :
    IsStraightLinePlanarCNF (realizeEqCNF m₄ E) := by
  have hwf := hsl.1
  refine ⟨realizeEqCNF_wellFormed hm4 hwf, ?_⟩
  let n := E.numVars
  let m := E.clauses.length
  let L := E.eqs.length
  let k := 2 * m₄
  let W := 2 * k - 1
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hW_pos : 0 < W := by dsimp only [W]; omega
  let V₀ := Fin n ⊕ (Fin m ⊕ Fin L)
  let uFin (l : Fin L) : Fin n := ⟨E.eqs[l.1].1, (hwf.2 E.eqs[l.1] (List.getElem_mem l.2)).1⟩
  let vFin (l : Fin L) : Fin n := ⟨E.eqs[l.1].2, (hwf.2 E.eqs[l.1] (List.getElem_mem l.2)).2.1⟩
  let eqHalfEdges : List (V₀ × V₀) :=
    (List.finRange (2 * L)).map fun q ↦
      let l : Fin L := ⟨q.1 / 2, by omega⟩
      if q.1 % 2 = 0 then (Sum.inl (uFin l), Sum.inr (Sum.inr l))
      else (Sum.inr (Sum.inr l), Sum.inl (vFin l))
  have hhe_len : eqHalfEdges.length = 2 * L := by simp [eqHalfEdges]
  have hhe_adj : ∀ p ∈ eqHalfEdges, E.bipartiteGraph.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    let l : Fin L := ⟨q.1 / 2, by omega⟩
    by_cases hm : q.1 % 2 = 0 <;> simp only [hm, ↓reduceIte]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hhe_nd : (eqHalfEdges.map fun p ↦ s(p.1, p.2)).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on (List.nodup_finRange (2 * L))]
    intro q₁ _ q₂ _ heq
    dsimp only [Function.comp_apply] at heq
    let l₁ : Fin L := ⟨q₁.1 / 2, by omega⟩
    let l₂ : Fin L := ⟨q₂.1 / 2, by omega⟩
    by_cases hm1 : q₁.1 % 2 = 0 <;> by_cases hm2 : q₂.1 % 2 = 0 <;>
      simp only [hm1, hm2, ↓reduceIte] at heq
    · rcases Sym2.eq_iff.mp heq with ⟨_, hl_eq⟩ | ⟨himp, _⟩
      · have hl12 : l₁.1 = l₂.1 := Fin.mk.inj (Sum.inr.inj (Sum.inr.inj hl_eq))
        exact Fin.ext (by dsimp only [l₁, l₂] at hl12; omega)
      · cases himp
    · rcases Sym2.eq_iff.mp heq with ⟨himp, _⟩ | ⟨hv_eq, hl_eq⟩
      · cases himp
      · have hl12 : l₁ = l₂ := Sum.inr.inj (Sum.inr.inj hl_eq)
        have hv' : uFin l₁ = vFin l₂ := Sum.inl.inj hv_eq
        rw [← hl12] at hv'
        exact absurd (congrArg Fin.val hv') (hwf.2 E.eqs[l₁.1] (List.getElem_mem l₁.2)).2.2
    · rcases Sym2.eq_iff.mp heq with ⟨himp, _⟩ | ⟨hl_eq, hv_eq⟩
      · cases himp
      · have hl12 : l₁ = l₂ := Sum.inr.inj (Sum.inr.inj hl_eq)
        have hv' : vFin l₁ = uFin l₂ := Sum.inl.inj hv_eq
        rw [← hl12] at hv'
        exact absurd (congrArg Fin.val hv').symm (hwf.2 E.eqs[l₁.1] (List.getElem_mem l₁.2)).2.2
    · rcases Sym2.eq_iff.mp heq with ⟨hl_eq, _⟩ | ⟨himp, _⟩
      · have hl12 : l₁.1 = l₂.1 := Fin.mk.inj (Sum.inr.inj (Sum.inr.inj hl_eq))
        exact Fin.ext (by dsimp only [l₁, l₂] at hl12; omega)
      · cases himp
  let d := 2 * k - 2
  have hd_succ : d + 1 = W := by dsimp only [d, W]; omega
  let G₁ := subdivideEdgesFixedGraph E.bipartiteGraph eqHalfEdges d
  have hG₁ : PaperLib.SimpleGraph.HasStraightLineDrawing G₁ :=
    isStraightLinePlanar_subdivideEdgesFixed hsl.2 d eqHalfEdges hhe_adj hhe_nd
  set ψ := realizeEqCNF m₄ E
  have hF_len : ψ.formula.length = m + L * (2 * k) := by
    dsimp only [ψ, realizeEqCNF]
    simp [List.length_append, List.length_flatMap, List.map_const', m, L, k]
  let emb : Fin ψ.numVars ⊕ Fin ψ.formula.length → V₀ ⊕ (Fin eqHalfEdges.length × Fin (d + 1))
    | Sum.inl w =>
      if h0 : w.1 < n then Sum.inl (Sum.inl ⟨w.1, h0⟩)
      else
        let rem := w.1 - n
        have hrem : rem < L * W := by have := w.2; change w.1 < n + L * W at this; omega
        let l := rem / W
        let s := rem % W
        have hl : l < L := (Nat.div_lt_iff_lt_mul hW_pos).mpr hrem
        have hs : s < W := Nat.mod_lt rem hW_pos
        if hs1 : s < k - 1 then
          Sum.inr (⟨2 * l, by rw [hhe_len]; omega⟩, ⟨2 * s + 1, by dsimp only [d]; omega⟩)
        else if hs2 : s = k - 1 then
          Sum.inl (Sum.inr (Sum.inr ⟨l, hl⟩))
        else
          Sum.inr (⟨2 * l + 1, by rw [hhe_len]; omega⟩,
            ⟨2 * (s - k) + 1, by dsimp only [d, W] at hs ⊢; omega⟩)
    | Sum.inr c =>
      if hc0 : c.1 < m then Sum.inl (Sum.inr (Sum.inl ⟨c.1, hc0⟩))
      else
        let rem := c.1 - m
        have hrem : rem < L * (2 * k) := by have := Nat.lt_of_lt_of_eq c.2 hF_len; omega
        let l := rem / (2 * k)
        let t := rem % (2 * k)
        have hl : l < L := (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem
        have ht : t < 2 * k := Nat.mod_lt rem (by omega)
        if htk : t < k then
          Sum.inr (⟨2 * l, by rw [hhe_len]; omega⟩, ⟨2 * t, by dsimp only [d]; omega⟩)
        else
          Sum.inr (⟨2 * l + 1, by rw [hhe_len]; omega⟩,
            ⟨2 * (t - k), by dsimp only [d]; omega⟩)
  have hemb_inj : Function.Injective emb := by
    let code : V₀ ⊕ (Fin eqHalfEdges.length × Fin (d + 1)) → ℕ × ℕ
      | Sum.inl (Sum.inl w) => (0, w.1)
      | Sum.inl (Sum.inr (Sum.inl c)) => (1, c.1)
      | Sum.inl (Sum.inr (Sum.inr l)) => (0, n + l.1 * W + (k - 1))
      | Sum.inr (q, u) =>
        let l := q.1 / 2
        if q.1 % 2 = 0 then
          if u.1 % 2 = 1 then (0, n + l * W + u.1 / 2)
          else (1, m + l * (2 * k) + u.1 / 2)
        else
          if u.1 % 2 = 1 then (0, n + l * W + (k + u.1 / 2))
          else (1, m + l * (2 * k) + (k + u.1 / 2))
    have hcode : ∀ z, code (emb z) =
        match z with
        | Sum.inl w => (0, w.1)
        | Sum.inr c => (1, c.1) := by
      rintro (w | c) <;> dsimp only [emb] <;> split_ifs
      · rfl
      · dsimp only [code]
        set rem := w.1 - n
        have hev : (2 * (rem / W)) % 2 = 0 := by omega
        have hl : (2 * (rem / W)) / 2 = rem / W := by omega
        have hu : (2 * (rem % W) + 1) % 2 = 1 := by omega
        have hd : (2 * (rem % W) + 1) / 2 = rem % W := by omega
        rw [ite_eq_left hev, ite_eq_left hu, hl, hd]
        have hdm := Nat.div_add_mod rem W; have hmc := mul_comm W (rem / W)
        congr 1; omega
      · dsimp only [code]
        set rem := w.1 - n
        have hdm := Nat.div_add_mod rem W; have hmc := mul_comm W (rem / W)
        congr 1; omega
      · dsimp only [code]
        set rem := w.1 - n
        have hodd : ¬ ((2 * (rem / W) + 1) % 2 = 0) := by omega
        have hl : (2 * (rem / W) + 1) / 2 = rem / W := by omega
        have hu : (2 * (rem % W - k) + 1) % 2 = 1 := by omega
        have hd : (2 * (rem % W - k) + 1) / 2 = rem % W - k := by omega
        rw [ite_eq_right hodd, ite_eq_left hu, hl, hd]
        have hdm := Nat.div_add_mod rem W; have hmc := mul_comm W (rem / W)
        congr 1; omega
      · rfl
      · dsimp only [code]
        set rem := c.1 - m
        have hev : (2 * (rem / (2 * k))) % 2 = 0 := by omega
        have hl : (2 * (rem / (2 * k))) / 2 = rem / (2 * k) := by omega
        have hu : ¬ ((2 * (rem % (2 * k))) % 2 = 1) := by omega
        have hd : (2 * (rem % (2 * k))) / 2 = rem % (2 * k) := by omega
        rw [ite_eq_left hev, ite_eq_right hu, hl, hd]
        have hdm := Nat.div_add_mod rem (2 * k); have hmc := mul_comm (2 * k) (rem / (2 * k))
        congr 1; omega
      · dsimp only [code]
        set rem := c.1 - m
        have hodd : ¬ ((2 * (rem / (2 * k)) + 1) % 2 = 0) := by omega
        have hl : (2 * (rem / (2 * k)) + 1) / 2 = rem / (2 * k) := by omega
        have hu : ¬ ((2 * (rem % (2 * k) - k)) % 2 = 1) := by omega
        have hd : (2 * (rem % (2 * k) - k)) / 2 = rem % (2 * k) - k := by omega
        rw [ite_eq_right hodd, ite_eq_right hu, hl, hd]
        have hdm := Nat.div_add_mod rem (2 * k); have hmc := mul_comm (2 * k) (rem / (2 * k))
        congr 1; omega
    intro z₁ z₂ heq
    have hc := (hcode z₁).symm.trans ((congrArg code heq).trans (hcode z₂))
    rcases z₁ with w₁ | c₁ <;> rcases z₂ with w₂ | c₂ <;> simp only [Prod.mk.injEq] at hc
    · exact congrArg Sum.inl (Fin.ext hc.2)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext hc.2)
  refine (isStraightLinePlanar_comap_injective hG₁ hemb_inj).mono ?_
  have hcheck : ∀ (w : Fin ψ.numVars) (c : Fin ψ.formula.length),
      (incidenceSimpleGraph ψ).Adj (Sum.inl w) (Sum.inr c) →
        G₁.Adj (emb (Sum.inl w)) (emb (Sum.inr c)) := by
    intro w c hadj
    change w.1 ∈ clauseVars (ψ.formula[c.1]) at hadj
    have hemb_ch : ∀ (l s : ℕ) (hl : l < L) (hs : s < W) (hw : w.1 = n + l * W + s),
        emb (Sum.inl w) =
          if hs1 : s < k - 1 then
            Sum.inr (⟨2 * l, by rw [hhe_len]; omega⟩, ⟨2 * s + 1, by dsimp only [d]; omega⟩)
          else if hs2 : s = k - 1 then
            Sum.inl (Sum.inr (Sum.inr ⟨l, hl⟩))
          else
            Sum.inr (⟨2 * l + 1, by rw [hhe_len]; omega⟩,
              ⟨2 * (s - k) + 1, by dsimp only [d, W] at hs ⊢; omega⟩) := fun l s hl hs hw ↦ by
      dsimp only [emb]
      rw [dite_eq_right (by omega)]
      have hsub : w.1 - n = s + W * l := by have := mul_comm l W; omega
      have hdiv : (w.1 - n) / W = l := by
        rw [hsub, Nat.add_mul_div_left _ _ hW_pos, Nat.div_eq_of_lt hs, zero_add]
      have hmod : (w.1 - n) % W = s := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
      by_cases hs1 : s < k - 1
      · have h1 : (w.1 - n) % W < k - 1 := by omega
        rw [dite_eq_left hs1, dite_eq_left h1]
        congr 1; exact Prod.ext (Fin.ext (by simp [hdiv])) (Fin.ext (by simp [hmod]))
      · have h1 : ¬ ((w.1 - n) % W < k - 1) := by omega
        rw [dite_eq_right hs1, dite_eq_right h1]
        by_cases hs2 : s = k - 1
        · have h2 : (w.1 - n) % W = k - 1 := by omega
          rw [dite_eq_left hs2, dite_eq_left h2]
          congr 3; exact Fin.ext hdiv
        · have h2 : ¬ ((w.1 - n) % W = k - 1) := by omega
          rw [dite_eq_right hs2, dite_eq_right h2]
          congr 1; exact Prod.ext (Fin.ext (by simp [hdiv])) (Fin.ext (by simp [hmod]))
    by_cases hc0 : c.1 < m
    · have hcl_eq : ψ.formula[c.1] = E.clauses[c.1] := by
        dsimp only [ψ, realizeEqCNF]; exact List.getElem_append_left hc0
      rw [hcl_eq] at hadj
      obtain ⟨lit, hlit, hw_eq⟩ := List.mem_map.mp hadj
      have hwn : w.1 < n := hw_eq ▸ hwf.1 _ (CNF.mem_vars.mpr ⟨_, List.getElem_mem hc0, _, hlit⟩)
      dsimp only [emb]
      rw [dite_eq_left hwn, dite_eq_left hc0]
      refine ⟨List.mem_map.mpr ⟨lit, hlit, hw_eq⟩, fun p hp hs ↦ ?_⟩
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      by_cases hm_q : q.1 % 2 = 0 <;> simp only [hm_q, ↓reduceIte] at hs
      · rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · cases Sum.inr.inj h2
        · cases h1
      · rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases Sum.inr.inj h2
    · let rem := c.1 - m
      have hrem : rem < L * (2 * k) := by have := Nat.lt_of_lt_of_eq c.2 hF_len; omega
      let l := rem / (2 * k)
      let t := rem % (2 * k)
      have hl : l < L := (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem
      have ht : t < 2 * k := Nat.mod_lt rem (by omega)
      have hcl_eq : ψ.formula[c.1] =
          [(if decide (t = 0) then E.eqs[l].1 else n + l * W + (t - 1), true),
           (if decide (t + 1 = 2 * k) then E.eqs[l].2 else n + l * W + t, true)] := by
        dsimp only [ψ, realizeEqCNF]
        refine (List.getElem_append_right (i := c.1) (Nat.not_lt.mp hc0)).trans ?_
        rw [getElem_flatMap_range_range_bi L (2 * k) _ rem hrem, List.getD_eq_getElem _ _ hl]
      rw [hcl_eq] at hadj
      simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hadj
      by_cases htk : t < k
      · have hemb_c : emb (Sum.inr c) =
            Sum.inr (⟨2 * l, by rw [hhe_len]; omega⟩, ⟨2 * t, by dsimp only [d]; omega⟩) := by
          dsimp only [emb]; rw [dite_eq_right hc0, dite_eq_left htk]
        rw [hemb_c]
        rcases hadj with hw1 | hw2
        · by_cases ht0 : t = 0
          · simp only [ht0, decide_true, ↓reduceIte] at hw1
            have hwn : w.1 < n := hw1 ▸ (uFin ⟨l, hl⟩).2
            dsimp only [emb]; rw [dite_eq_left hwn]
            refine Or.inl ⟨?_, by simp [ht0]⟩
            dsimp only [eqHalfEdges]; rw [List.getElem_map, List.getElem_finRange]
            have hev : (2 * l) % 2 = 0 := by omega
            have hdv : (2 * l) / 2 = l := by omega
            simp only [Fin.val_cast, hev, ↓reduceIte]
            refine congrArg Sum.inl (Fin.ext ?_)
            dsimp only
            rw [show (⟨(2 * l) / 2, by omega⟩ : Fin L) = ⟨l, hl⟩ from Fin.ext hdv]
            exact hw1
          · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte] at hw1
            rw [hemb_ch l (t - 1) hl (by dsimp only [W]; omega) hw1,
              dite_eq_left (by omega : t - 1 < k - 1)]
            exact ⟨rfl, Or.inl (by dsimp only; omega)⟩
        · have hnot_last : ¬ (t + 1 = 2 * k) := by omega
          simp only [hnot_last, decide_false, Bool.false_eq_true, ↓reduceIte] at hw2
          rw [hemb_ch l t hl (by dsimp only [W]; omega) hw2]
          by_cases htm : t < k - 1
          · rw [dite_eq_left htm]
            exact ⟨rfl, Or.inr rfl⟩
          · have hteq : t = k - 1 := by omega
            rw [dite_eq_right htm, dite_eq_left hteq]
            refine Or.inr ⟨?_, by dsimp only [d]; omega⟩
            dsimp only [eqHalfEdges]; rw [List.getElem_map, List.getElem_finRange]
            have hev : (2 * l) % 2 = 0 := by omega
            have hdv : (2 * l) / 2 = l := by omega
            simp [hev, hdv]
      · have hemb_c : emb (Sum.inr c) =
            Sum.inr (⟨2 * l + 1, by rw [hhe_len]; omega⟩,
              ⟨2 * (t - k), by dsimp only [d]; omega⟩) := by
          dsimp only [emb]; rw [dite_eq_right hc0, dite_eq_right htk]
        rw [hemb_c]
        rcases hadj with hw1 | hw2
        · have hne0 : ¬ (t = 0) := by omega
          simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte] at hw1
          rw [hemb_ch l (t - 1) hl (by dsimp only [W]; omega) hw1]
          by_cases hteqk : t = k
          · have hnot1 : ¬ (t - 1 < k - 1) := by omega
            have heq2 : t - 1 = k - 1 := by omega
            rw [dite_eq_right hnot1, dite_eq_left heq2]
            refine Or.inl ⟨?_, by dsimp only; omega⟩
            dsimp only [eqHalfEdges]; rw [List.getElem_map, List.getElem_finRange]
            have hdv : (2 * l + 1) / 2 = l := by omega
            simp [hdv]
          · have hnot1 : ¬ (t - 1 < k - 1) := by omega
            have hnot2 : ¬ (t - 1 = k - 1) := by omega
            rw [dite_eq_right hnot1, dite_eq_right hnot2]
            exact ⟨rfl, Or.inl (by dsimp only; omega)⟩
        · by_cases htl : t + 1 = 2 * k
          · simp only [htl, decide_true, ↓reduceIte] at hw2
            have hwn : w.1 < n := hw2 ▸ (vFin ⟨l, hl⟩).2
            dsimp only [emb]; rw [dite_eq_left hwn]
            refine Or.inr ⟨?_, by dsimp only [d]; omega⟩
            dsimp only [eqHalfEdges]; rw [List.getElem_map, List.getElem_finRange]
            have hodd : ¬ ((2 * l + 1) % 2 = 0) := by omega
            have hdv : (2 * l + 1) / 2 = l := by omega
            simp only [Fin.val_cast, hodd, ↓reduceIte]
            refine congrArg Sum.inl (Fin.ext ?_)
            dsimp only
            rw [show (⟨(2 * l + 1) / 2, by omega⟩ : Fin L) = ⟨l, hl⟩ from Fin.ext hdv]
            exact hw2
          · simp only [htl, decide_false, Bool.false_eq_true, ↓reduceIte] at hw2
            rw [hemb_ch l t hl (by dsimp only [W]; omega) hw2,
              dite_eq_right (by omega : ¬ (t < k - 1)),
              dite_eq_right (by omega : ¬ (t = k - 1))]
            exact ⟨rfl, Or.inr rfl⟩
  rintro (w₁ | c₁) (w₂ | c₂) hadj
  · exact hadj.elim
  · exact hcheck w₁ c₂ hadj
  · exact (hcheck w₂ c₁ hadj).symm
  · exact hadj.elim

/-! ### 4. Modular Model-Count Identity of `realizeEqCNF` -/

theorem SharpDeclaredSAT_realizeEqCNF_mod {m₄ M : ℕ} (hm4 : 1 ≤ m₄)
    (hdvd : M ∣ Nat.fib (2 * m₄)) {E : EqCNF} (hwf : E.WellFormed) :
    SharpDeclaredSAT (realizeEqCNF m₄ E) ≡ E.modelCount [MOD M] := by
  rw [SharpDeclaredSAT_of_wellFormed (realizeEqCNF_wellFormed hm4 hwf)]
  let n := E.numVars
  let L := E.eqs.length
  let k := 2 * m₄
  let W := 2 * k - 1
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hW_pos : 0 < W := by dsimp only [W]; omega
  let uFin (l : Fin L) : Fin n := ⟨E.eqs[l.1].1, (hwf.2 E.eqs[l.1] (List.getElem_mem l.2)).1⟩
  let vFin (l : Fin L) : Fin n := ⟨E.eqs[l.1].2, (hwf.2 E.eqs[l.1] (List.getElem_mem l.2)).2.1⟩
  let splitAssign : (Fin (realizeEqCNF m₄ E).numVars → Bool) ≃
      (Fin n → Bool) × (Fin L → Fin W → Bool) :=
    { toFun := fun τ ↦
        (fun i ↦ τ ⟨i.1, by change i.1 < n + L * W; omega⟩,
         fun l s ↦ τ ⟨n + l.1 * W + s.1, by
           have : l.1 * W + s.1 < L * W := by
             have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l.2); nlinarith [s.2]
           change n + l.1 * W + s.1 < n + L * W; omega⟩)
      invFun := fun ⟨σ, w⟩ v ↦
        if hv0 : v.1 < n then σ ⟨v.1, hv0⟩
        else
          let rem := v.1 - n
          have hrem : rem < L * W := by have := v.2; change v.1 < n + L * W at this; omega
          w ⟨rem / W, (Nat.div_lt_iff_lt_mul hW_pos).mpr hrem⟩ ⟨rem % W, Nat.mod_lt _ hW_pos⟩
      left_inv := fun τ ↦ by
        ext v; dsimp only
        split_ifs with hv0
        · rfl
        · congr 1; ext; dsimp only
          have hd := Nat.div_add_mod (v.1 - n) W; have hm := mul_comm W ((v.1 - n) / W); omega
      right_inv := fun ⟨σ, w⟩ ↦ by
        refine Prod.ext (by ext i; dsimp only; rw [dite_eq_left i.2]) ?_
        ext l s; dsimp only
        rw [dite_eq_right (by omega)]
        have hsub : n + l.1 * W + s.1 - n = s.1 + W * l.1 := by have := mul_comm l.1 W; omega
        have hdiv : (s.1 + W * l.1) / W = l.1 := by
          rw [Nat.add_mul_div_left _ _ hW_pos, Nat.div_eq_of_lt s.2, zero_add]
        have hmod : (s.1 + W * l.1) % W = s.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        congr 1 <;> ext <;> simp [hsub, hdiv, hmod] }
  let σNat (σ : Fin n → Bool) (v : ℕ) : Bool := if h : v < n then σ ⟨v, h⟩ else false
  have heval_iff : ∀ p : (Fin n → Bool) × (Fin L → Fin W → Bool),
      evalDeclaredCNF (realizeEqCNF m₄ E) (splitAssign.symm p) = true ↔
        E.clauses.eval (σNat p.1) = true ∧
          ∀ l : Fin L, doubleChainOK k hk1 (p.1 (uFin l)) (p.1 (vFin l)) (p.2 l) := by
    rintro ⟨σ, w⟩
    let τ := splitAssign.symm (σ, w)
    let τNat (v : ℕ) : Bool := if h : v < (realizeEqCNF m₄ E).numVars then τ ⟨v, h⟩ else false
    have hτ_var : ∀ v (hv : v < n), τNat v = σNat σ v := fun v hv ↦ by
      have hlt : v < (realizeEqCNF m₄ E).numVars := by change v < n + L * W; omega
      have h1 := congrFun (congrArg Prod.fst (splitAssign.apply_symm_apply (σ, w))) ⟨v, hv⟩
      dsimp only [τNat, σNat]
      rw [dite_eq_left hlt, dite_eq_left hv]
      exact h1
    have hτ_w : ∀ (l : Fin L) (s : Fin W), τNat (n + l.1 * W + s.1) = w l s := fun l s ↦ by
      have hlt : n + l.1 * W + s.1 < (realizeEqCNF m₄ E).numVars := by
        have : l.1 * W + s.1 < L * W := by
          have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l.2); nlinarith [s.2]
        change n + l.1 * W + s.1 < n + L * W; omega
      have h1 := congrFun (congrFun (congrArg Prod.snd (splitAssign.apply_symm_apply (σ, w))) l) s
      dsimp only [τNat]
      rw [dite_eq_left hlt]
      exact h1
    change CNF.eval τNat (E.clauses ++ _) = true ↔ _
    rw [CNF.eval_append, Bool.and_eq_true]
    have hcl_congr : E.clauses.eval τNat = E.clauses.eval (σNat σ) :=
      CNF.eval_congr fun v hv ↦ hτ_var v (hwf.1 v hv)
    rw [hcl_congr]
    refine and_congr_right fun _ ↦ ?_
    rw [CNF.eval_flatMap_eq_true_iff]
    have hstep : ∀ (l : Fin L) (t : Fin (2 * k)),
        Clause.eval τNat
          [(if decide (t.1 = 0) then E.eqs[l.1].1 else n + l.1 * W + (t.1 - 1), true),
           (if decide (t.1 + 1 = 2 * k) then E.eqs[l.1].2 else n + l.1 * W + t.1, true)] =
        ((if h0 : t.1 = 0 then σ (uFin l) else w l ⟨t.1 - 1, by dsimp only [W]; omega⟩) ||
         (if h1 : t.1 + 1 = 2 * k then σ (vFin l) else w l ⟨t.1, by dsimp only [W]; omega⟩)) := by
      intro l t
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval, beq_true]
      congr 1
      · by_cases ht0 : t.1 = 0
        · simp only [ht0, decide_true, ↓reduceIte, ↓reduceDIte]
          exact (hτ_var _ (uFin l).2).trans (dite_eq_left (uFin l).2)
        · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
          exact hτ_w l ⟨t.1 - 1, by dsimp only [W]; omega⟩
      · by_cases htl : t.1 + 1 = 2 * k
        · simp only [htl, decide_true, ↓reduceIte, ↓reduceDIte]
          exact (hτ_var _ (vFin l).2).trans (dite_eq_left (vFin l).2)
        · simp only [htl, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
          exact hτ_w l ⟨t.1, by dsimp only [W]; omega⟩
    constructor
    · intro hall l t
      have hl1 := hall l.1 (List.mem_range.mpr l.2)
      rw [List.getD_eq_getElem _ _ l.2] at hl1
      have hc := (CNF.eval_eq_true_iff _ _).mp hl1 _
        (List.mem_map.mpr ⟨t.1, List.mem_range.mpr t.2, rfl⟩)
      exact (hstep l t).symm.trans hc
    · intro hall lNat hlR
      let l : Fin L := ⟨lNat, List.mem_range.mp hlR⟩
      rw [List.getD_eq_getElem _ _ l.2]
      refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
      obtain ⟨tNat, htR, rfl⟩ := List.mem_map.mp hc
      exact (hstep l ⟨tNat, List.mem_range.mp htR⟩).trans (hall l ⟨tNat, List.mem_range.mp htR⟩)
  rw [modelCount_eq_card_satisfying, ← Fintype.card_subtype]
  let eSub :
      {τ : Fin (realizeEqCNF m₄ E).numVars → Bool // evalDeclaredCNF (realizeEqCNF m₄ E) τ = true} ≃
      Σ σ : {σ : Fin n → Bool // E.clauses.eval (σNat σ) = true},
        ∀ l : Fin L, {wl : Fin W → Bool //
          doubleChainOK k hk1 (σ.1 (uFin l)) (σ.1 (vFin l)) wl} :=
    { toFun := fun ⟨τ, hτ⟩ ↦
        let p := splitAssign τ
        have h := (heval_iff p).mp ((congrArg (evalDeclaredCNF (realizeEqCNF m₄ E))
          (splitAssign.symm_apply_apply τ)).trans hτ)
        ⟨⟨p.1, h.1⟩, fun l ↦ ⟨p.2 l, h.2 l⟩⟩
      invFun := fun ⟨⟨σ, hcl⟩, F⟩ ↦
        ⟨splitAssign.symm (σ, fun l ↦ (F l).1),
         (heval_iff (σ, fun l ↦ (F l).1)).mpr ⟨hcl, fun l ↦ (F l).2⟩⟩
      left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (splitAssign.symm_apply_apply τ)
      right_inv := fun ⟨⟨σ, _⟩, F⟩ ↦ by
        dsimp only
        have hinv : splitAssign (splitAssign.symm (σ, fun l ↦ (F l).1)) = (σ, fun l ↦ (F l).1) :=
          splitAssign.apply_symm_apply (σ, fun l ↦ (F l).1)
        have h1 : (splitAssign (splitAssign.symm (σ, fun l ↦ (F l).1))).1 = σ :=
          congrArg Prod.fst hinv
        refine Sigma.ext (Subtype.ext h1) ?_
        refine Function.hfunext rfl fun l₁ l₂ hl ↦ ?_
        subst hl
        refine (Subtype.heq_iff_coe_eq fun wl ↦ ?_).mpr ?_
        · dsimp only; rw [h1]
        · exact congrFun (congrArg Prod.snd hinv) l₁ }
  classical
  rw [Fintype.card_congr eSub, Fintype.card_sigma]
  simp_rw [Fintype.card_pi]
  have hfib_sq : Nat.fib (k - 1) ^ 2 ≡ 1 [MOD M] := fib_two_mul_pred_sq_modEq_one hm4 hdvd
  have hprod_mod : ∀ σ : {σ : Fin n → Bool // E.clauses.eval (σNat σ) = true},
      (∏ l : Fin L,
        Fintype.card {wl : Fin W → Bool //
          doubleChainOK k hk1 (σ.1 (uFin l)) (σ.1 (vFin l)) wl}) ≡
      (if E.eval σ.1 then 1 else 0) [MOD M] := by
    intro ⟨σ, hcl⟩
    have hp1 :
        (∏ l : Fin L, Fintype.card {wl : Fin W → Bool //
          doubleChainOK k hk1 (σ (uFin l)) (σ (vFin l)) wl}) ≡
        (∏ l : Fin L, if σ (uFin l) = σ (vFin l) then 1 else 0) [MOD M] :=
      prod_modEq M Finset.univ _ _ fun l _ ↦ by
        have h1 := doubleChainOK_card_mod k M hk1 hdvd (σ (uFin l)) (σ (vFin l))
        by_cases heq : σ (uFin l) = σ (vFin l)
        · rw [ite_eq_left heq] at h1 ⊢; exact h1.trans hfib_sq
        · rw [ite_eq_right heq] at h1 ⊢; exact h1
    refine hp1.trans ?_
    have heq_iff :
        (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true ↔
          ∀ l : Fin L, σ (uFin l) = σ (vFin l) := by
      simp only [List.all_eq_true, beq_iff_eq]
      constructor
      · intro hall l
        have h := hall E.eqs[l.1] (List.getElem_mem l.2)
        simpa [σNat, (uFin l).2, (vFin l).2, uFin, vFin] using h
      · intro hall p hp
        obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hp
        simpa [σNat, (uFin ⟨l, hl⟩).2, (vFin ⟨l, hl⟩).2, uFin, vFin] using hall ⟨l, hl⟩
    have hev_eq : E.eval σ = (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) := by
      rw [EqCNF.eval_eq_and, hcl, Bool.true_and]
    rw [hev_eq]
    by_cases heq_all : (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true
    · rw [ite_eq_left heq_all]
      simp [heq_iff.mp heq_all, Nat.ModEq]
    · rw [ite_eq_right heq_all]
      obtain ⟨l₀, hl₀⟩ := not_forall.mp (mt heq_iff.mpr heq_all)
      have h0 : (∏ l : Fin L, if σ (uFin l) = σ (vFin l) then 1 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl₀])
      rw [h0]
  have hsum_mod := sum_modEq M Finset.univ _ _ fun σ _ ↦ hprod_mod σ
  refine hsum_mod.trans ?_
  have hrhs :
      (∑ σ : {σ : Fin n → Bool // E.clauses.eval (σNat σ) = true},
        if E.eval σ.1 then 1 else 0) = E.modelCount := by
    rw [EqCNF.modelCount_eq_card, Finset.card_filter]
    let p : (Fin n → Bool) → Prop := fun σ ↦ E.clauses.eval (σNat σ) = true
    have h1 : (∑ σ : {σ // p σ}, if E.eval σ.1 = true then 1 else 0) =
        ∑ σ ∈ Finset.univ.filter p, if E.eval σ = true then 1 else 0 :=
      (Finset.sum_subtype (p := p) (Finset.univ.filter p)
        (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun σ ↦ if E.eval σ = true then 1 else 0)).symm
    exact h1.trans (Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      by_cases hev : E.eval σ = true
      · exact (hnot ((Bool.and_eq_true _ _).mp hev).1).elim
      · simp [hev])
  rw [hrhs]

/-! ### 5. Theorem 7 (`combined2sat`): `#P`- and `⊕P`-Completeness of `MON-BI-PL-3DEG-2SAT` -/

/-- Restricted CNF domain `MON-BI-PL-3DEG-2SAT` (`qpl_paper.tex:690–697`): monotone, bipartite,
planar, degree-`≤ 3`, `2-SAT` formulas. -/
@[expose]
def monBiPlThreeDegTwoSATSet : Set DeclaredCNF :=
  {φ | IsMonotoneCNF φ ∧ IsBipartiteCNF φ ∧ IsPlanarCNF φ ∧ IsThreeDegCNF φ ∧ IsKSAT 2 φ}

/-- Five-stage pipeline helper for any `(r₁, r₂, r₃, m₄)` (`m₄ ≥ 1`):
`#SAT → EqCNF (Stage 1) → 2-SAT (Stage 2) → MON (Stage 3) → BI (Stage 4) → 3DEG (Stage 5)`. -/
def combinedPipeline (r₁ r₂ r₃ m₄ : ℕ) (φ : DeclaredCNF) : DeclaredCNF :=
  realizeEqCNF m₄ (eqToBi r₃ (eqToMonotone r₂ (eqToTwoSAT r₁ (eqFromPlanar φ))))

private lemma combinedPipeline_mem {r₁ r₂ r₃ m₄ : ℕ} (hm4 : 1 ≤ m₄) (φ : DeclaredCNF) :
    combinedPipeline r₁ r₂ r₃ m₄ φ ∈ monBiPlThreeDegTwoSATSet := by
  set E₁ := eqFromPlanar φ
  have h1_wf := eqFromPlanar_wellFormed φ
  have h1_len := eqFromPlanar_clauses_len φ
  have h1_nd := eqFromPlanar_clauses_vars_nodup φ
  have h1_deg := eqFromPlanar_isThreeDeg φ
  have h1_sl := eqFromPlanar_isStraightLinePlanar φ
  set E₂ := eqToTwoSAT r₁ E₁
  have h2_wf := eqToTwoSAT_wellFormed r₁ h1_wf h1_len
  have h2_two := eqToTwoSAT_clauses_two (r := r₁) h1_wf
  have h2_nd := eqToTwoSAT_clauses_vars_nodup r₁ h1_wf h1_nd
  have h2_deg := eqToTwoSAT_isThreeDeg r₁ h1_wf h1_len h1_nd h1_deg
  have h2_sl := eqToTwoSAT_isStraightLinePlanar r₁ h1_len h1_nd h1_sl
  set E₃ := eqToMonotone r₂ E₂
  have h3_wf := eqToMonotone_wellFormed r₂ h2_wf
  have h3_pos := eqToMonotone_clauses_posTwo r₂ h2_wf h2_two
  have h3_nd := eqToMonotone_clauses_vars_nodup r₂ h2_wf h2_nd
  have h3_deg := eqToMonotone_isThreeDeg r₂ h2_wf h2_nd h2_deg
  have h3_sl := eqToMonotone_isStraightLinePlanar r₂ h2_nd h2_sl
  set E₄ := eqToBi r₃ E₃
  have h4_wf := eqToBi_wellFormed r₃ h3_wf h3_pos
  have h4_bi := eqToBi_bipartition_spec r₃ h3_wf h3_pos
  have h4_deg := eqToBi_isThreeDeg r₃ h3_wf h3_pos h3_nd h3_deg
  have h4_sl := eqToBi_isStraightLinePlanar r₃ h3_pos h3_sl
  have h4_pos : ∀ c ∈ E₄.clauses, ∀ l ∈ c, l.2 = true := fun c hc l hl ↦ by
    obtain ⟨hl2, _, hp0, hp1, _⟩ := h4_bi.1 c hc
    rcases hc_eq : c with _ | ⟨l0, _ | ⟨l1, _ | _⟩⟩ <;> simp [hc_eq] at hl2
    simp only [hc_eq, List.getElem_cons_zero, List.getElem_cons_succ] at hp0 hp1
    simp only [hc_eq, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> assumption
  have h4_len2 : ∀ c ∈ E₄.clauses, c.length ≤ 2 := fun c hc ↦ (h4_bi.1 c hc).choose.le
  have hsl_out := realizeEqCNF_isStraightLinePlanar hm4 h4_sl
  exact ⟨(realizeEqCNF_isPositive hm4 h4_wf h4_pos).isMonotoneCNF,
    realizeEqCNF_isBipartite hm4 h4_wf (eqBiPart r₃ E₃) h4_bi.1 h4_bi.2,
    ⟨hsl_out.1, hsl_out.2.isTopologicallyPlanar⟩,
    realizeEqCNF_isThreeDeg hm4 h4_wf h4_deg,
    realizeEqCNF_isKSAT hm4 h4_wf h4_len2⟩

/-- Intermediate Stage-1 output `eqFromPlanar φ` for Theorem 7, Part 1. -/
def combinedExactE1 (φ : DeclaredCNF) : EqCNF := eqFromPlanar φ

/-- Intermediate Stage-2 output `eqToTwoSAT φ.numVars (combinedExactE1 φ)` for Theorem 7, Part 1. -/
def combinedExactE2 (φ : DeclaredCNF) : EqCNF := eqToTwoSAT φ.numVars (combinedExactE1 φ)

/-- Intermediate Stage-3 output for Theorem 7, Part 1. -/
def combinedExactE3 (φ : DeclaredCNF) : EqCNF :=
  eqToMonotone ((combinedExactE2 φ).numVars + 1) (combinedExactE2 φ)

/-- Intermediate Stage-4 output for Theorem 7, Part 1. -/
def combinedExactE4 (φ : DeclaredCNF) : EqCNF :=
  eqToBi (combinedExactE3 φ).numVars (combinedExactE3 φ)

/-- Exact `#P` reduction compiler `φ ↦ combinedPipeline φ.numVars ... φ` landing in
`monBiPlThreeDegTwoSATSet`. -/
def combinedExactCompiler (φ : DeclaredCNF) : DeclaredCNF :=
  realizeEqCNF ((combinedExactE4 φ).numVars + 3) (combinedExactE4 φ)

/-- Modular recovery post-processor inverting the four stages of `combinedExactCompiler`. -/
def combinedExactPost (p : DeclaredCNF × ℕ) : ℕ :=
  (((p.2 % Nat.fib (2 * ((combinedExactE4 p.1).numVars + 3))) %
      (2 ^ (combinedExactE3 p.1).numVars + 1)) %
    (2 ^ ((combinedExactE2 p.1).numVars + 1))) %
  (2 ^ p.1.numVars + 1)

private lemma combinedExactPost_spec (φ : DeclaredCNF) :
    combinedExactPost (φ, SharpDeclaredSAT (combinedExactCompiler φ)) = SharpDeclaredSAT φ := by
  have h1_wf := eqFromPlanar_wellFormed φ
  have h1_len := eqFromPlanar_clauses_len φ
  have h2_wf := eqToTwoSAT_wellFormed φ.numVars h1_wf h1_len
  have h2_two := eqToTwoSAT_clauses_two (r := φ.numVars) h1_wf
  have h3_wf := eqToMonotone_wellFormed ((combinedExactE2 φ).numVars + 1) h2_wf
  have h3_pos := eqToMonotone_clauses_posTwo ((combinedExactE2 φ).numVars + 1) h2_wf h2_two
  have h4_wf := eqToBi_wellFormed (combinedExactE3 φ).numVars h3_wf h3_pos
  have hm4 : 1 ≤ (combinedExactE4 φ).numVars + 3 := Nat.le_add_left 1 _
  have hstep5 : SharpDeclaredSAT (combinedExactCompiler φ) %
      Nat.fib (2 * ((combinedExactE4 φ).numVars + 3)) = (combinedExactE4 φ).modelCount := by
    have hmod := SharpDeclaredSAT_realizeEqCNF_mod hm4
      (dvd_refl (Nat.fib (2 * ((combinedExactE4 φ).numVars + 3)))) h4_wf
    have hlt : (combinedExactE4 φ).modelCount <
        Nat.fib (2 * ((combinedExactE4 φ).numVars + 3)) :=
      (combinedExactE4 φ).modelCount_le_two_pow.trans_lt
        (two_pow_lt_fib_even (combinedExactE4 φ).numVars)
    exact Eq.trans hmod (Nat.mod_eq_of_lt hlt)
  have hstep4 : (combinedExactE4 φ).modelCount % (2 ^ (combinedExactE3 φ).numVars + 1) =
      (combinedExactE3 φ).modelCount := by
    have hmod := eqToBi_modelCount_mod (combinedExactE3 φ).numVars h3_wf h3_pos
    have hlt : (combinedExactE3 φ).modelCount < 2 ^ (combinedExactE3 φ).numVars + 1 :=
      Nat.lt_succ_of_le (combinedExactE3 φ).modelCount_le_two_pow
    exact Eq.trans hmod (Nat.mod_eq_of_lt hlt)
  have hstep3 : (combinedExactE3 φ).modelCount % 2 ^ ((combinedExactE2 φ).numVars + 1) =
      (combinedExactE2 φ).modelCount := by
    have hmod := eqToMonotone_modelCount_mod ((combinedExactE2 φ).numVars + 1) h2_wf
    have hlt : (combinedExactE2 φ).modelCount < 2 ^ ((combinedExactE2 φ).numVars + 1) :=
      (combinedExactE2 φ).modelCount_le_two_pow.trans_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    exact Eq.trans hmod (Nat.mod_eq_of_lt hlt)
  have hstep2 : (combinedExactE2 φ).modelCount % (2 ^ φ.numVars + 1) = SharpDeclaredSAT φ := by
    have hmod := eqToTwoSAT_modelCount_mod φ.numVars h1_wf h1_len
    have he1 : (combinedExactE1 φ).modelCount = SharpDeclaredSAT φ := eqFromPlanar_modelCount φ
    have hlt : SharpDeclaredSAT φ < 2 ^ φ.numVars + 1 :=
      Nat.lt_succ_of_le (SharpDeclaredSAT_le_two_pow φ)
    exact Eq.trans hmod (by
      change (combinedExactE1 φ).modelCount % _ = _; rw [he1, Nat.mod_eq_of_lt hlt])
  dsimp only [combinedExactPost]
  rw [hstep5, hstep4, hstep3, hstep2]

/-- **Theorem 7, Part 1 (, `qpl_paper.tex:690–707`)**:
`#MON-BI-PL-3DEG-2SAT` is `#P`-complete. -/
theorem combined2sat_part1 :
    CountingTuringComplete (encRestricted monBiPlThreeDegTwoSATSet)
      (sharpRestricted monBiPlThreeDegTwoSATSet) := by
  have hE1 : ComputableInPolyTime combinedExactE1 encUnaryDeclaredCNF encEqCNF :=
    computableInPolyTime_eqFromPlanar
  have hE2 : ComputableInPolyTime combinedExactE2 encUnaryDeclaredCNF encEqCNF :=
    (computableInPolyTime_eqToTwoSAT_pair.comp
      (computableInPolyTime_declaredNumVars.prod hE1)).of_enc_eq fun _ ↦ rfl
  have hr2 : ComputableInPolyTime (fun φ ↦ (combinedExactE2 φ).numVars + 1)
      encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_eqCNF_numVars.comp hE2)
      (ComputableInPolyTime.const 1)
  have hE3 : ComputableInPolyTime combinedExactE3 encUnaryDeclaredCNF encEqCNF :=
    (computableInPolyTime_eqToMonotone_pair.comp (hr2.prod hE2)).of_enc_eq fun _ ↦ rfl
  have hr3 : ComputableInPolyTime (fun φ ↦ (combinedExactE3 φ).numVars)
      encUnaryDeclaredCNF encUnary :=
    computableInPolyTime_eqCNF_numVars.comp hE3
  have hE4 : ComputableInPolyTime combinedExactE4 encUnaryDeclaredCNF encEqCNF :=
    (computableInPolyTime_eqToBi_pair.comp (hr3.prod hE3)).of_enc_eq fun _ ↦ rfl
  have hm4 : ComputableInPolyTime (fun φ ↦ (combinedExactE4 φ).numVars + 3)
      encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_eqCNF_numVars.comp hE4)
      (ComputableInPolyTime.const 3)
  have hcomp : ComputableInPolyTime combinedExactCompiler
      encUnaryDeclaredCNF encUnaryDeclaredCNF :=
    (computableInPolyTime_realizeEqCNF_pair.comp (hm4.prod hE4)).of_enc_eq fun _ ↦ rfl
  have hbound : ComputableInPolyTime (fun φ ↦ (combinedExactCompiler φ).numVars + 1)
      encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_declaredNumVars.comp hcomp)
      (ComputableInPolyTime.const 1)
  have hpost : ComputableInPolyTime combinedExactPost
      (encPair encUnaryDeclaredCNF encNat) encNat := by
    have hp1 := ComputableInPolyTime.fst encUnaryDeclaredCNF encNat
    have hp2 := ComputableInPolyTime.snd encUnaryDeclaredCNF encNat
    have h2m4 : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦
        2 * ((combinedExactE4 p.1).numVars + 3))
        (encPair encUnaryDeclaredCNF encNat) encUnary :=
      (ComputableInPolyTime.unary_add' (hm4.comp hp1) (hm4.comp hp1)).of_enc_eq fun p ↦
        congrArg encUnary (Nat.two_mul ((combinedExactE4 p.1).numVars + 3))
    have hM4 := computableInPolyTime_fib_unary.comp h2m4
    have hM3 := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_two_pow.comp (hr3.comp hp1)) (ComputableInPolyTime.const 1)
    have hM2 := ComputableInPolyTime.binary_two_pow.comp (hr2.comp hp1)
    have hM1 := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_two_pow.comp (computableInPolyTime_declaredNumVars.comp hp1))
      (ComputableInPolyTime.const 1)
    have m1 := ComputableInPolyTime.binary_mod' hp2 hM4
    have m2 := ComputableInPolyTime.binary_mod' m1 hM3
    have m3 := ComputableInPolyTime.binary_mod' m2 hM2
    exact (ComputableInPolyTime.binary_mod' m3 hM1).of_enc_eq fun _ ↦ rfl
  have hmem : ∀ φ, combinedExactCompiler φ ∈ monBiPlThreeDegTwoSATSet := fun φ ↦
    combinedPipeline_mem (Nat.le_add_left 1 _) φ
  have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted monBiPlThreeDegTwoSATSet)
      SharpDeclaredSAT (sharpRestricted monBiPlThreeDegTwoSATSet) :=
    countingTuringReducible_to_restricted combinedExactCompiler
      (fun φ ↦ (combinedExactCompiler φ).numVars + 1) combinedExactPost
      hmem hcomp hbound hpost (fun _ ↦ SharpDeclaredSAT_size_le _) combinedExactPost_spec
  rw [← SharpModPComplete_zero_iff]
  exact ⟨by rw [SharpModP_zero]; exact sharpRestricted_mem_SharpP _,
    SharpModPHard.trans unaryDeclaredCNFDecoder
      ((SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2) hred⟩

/-- Parity-preserving compiler `φ ↦ combinedPipeline 0 1 0 3 φ` for Theorem 7, Part 2. -/
def combinedParityCompiler (φ : DeclaredCNF) : DeclaredCNF :=
  combinedPipeline 0 1 0 3 φ

/-- **Theorem 7, Part 2 (, `qpl_paper.tex:690–710`)**:
`⊕MON-BI-PL-3DEG-2SAT` (`#_2 MON-BI-PL-3DEG-2SAT`) is `⊕P`-complete (`SharpModPComplete 2`). -/
theorem combined2sat_part2 :
    SharpModPComplete 2 (encRestricted monBiPlThreeDegTwoSATSet)
      (sharpModRestricted 2 monBiPlThreeDegTwoSATSet) := by
  have hE1 := computableInPolyTime_eqFromPlanar
  have hE2 := computableInPolyTime_eqToTwoSAT_pair.comp ((ComputableInPolyTime.const 0).prod hE1)
  have hE3 := computableInPolyTime_eqToMonotone_pair.comp ((ComputableInPolyTime.const 1).prod hE2)
  have hE4 := computableInPolyTime_eqToBi_pair.comp ((ComputableInPolyTime.const 0).prod hE3)
  have hcomp : ComputableInPolyTime combinedParityCompiler
      encUnaryDeclaredCNF encUnaryDeclaredCNF :=
    (computableInPolyTime_realizeEqCNF_pair.comp
      ((ComputableInPolyTime.const 3).prod hE4)).of_enc_eq fun _ ↦ rfl
  have hbound : ComputableInPolyTime (fun φ ↦ (combinedParityCompiler φ).numVars + 1)
      encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_declaredNumVars.comp hcomp)
      (ComputableInPolyTime.const 1)
  have hspec : ∀ φ, SharpModDeclaredSAT 2 (combinedParityCompiler φ) =
      SharpModDeclaredSAT 2 φ := by
    intro φ
    have h1_wf := eqFromPlanar_wellFormed φ
    have h1_len := eqFromPlanar_clauses_len φ
    have h2_wf := eqToTwoSAT_wellFormed 0 h1_wf h1_len
    have h2_two := eqToTwoSAT_clauses_two (r := 0) h1_wf
    have h3_wf := eqToMonotone_wellFormed 1 h2_wf
    have h3_pos := eqToMonotone_clauses_posTwo 1 h2_wf h2_two
    have h4_wf := eqToBi_wellFormed 0 h3_wf h3_pos
    have h5 := SharpDeclaredSAT_realizeEqCNF_mod (m₄ := 3) (M := 2) (by decide) (by decide) h4_wf
    have h4 := eqToBi_modelCount_mod 0 h3_wf h3_pos
    have h3 := eqToMonotone_modelCount_mod 1 h2_wf
    have h2 := eqToTwoSAT_modelCount_mod 0 h1_wf h1_len
    have h1 := eqFromPlanar_modelCount φ
    exact (h5.trans (h4.trans (h3.trans h2))).trans (by rw [h1])
  have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted monBiPlThreeDegTwoSATSet)
      (SharpModDeclaredSAT 2) (sharpModRestricted 2 monBiPlThreeDegTwoSATSet) :=
    countingTuringReducible_to_modRestricted combinedParityCompiler
      (fun φ ↦ (combinedParityCompiler φ).numVars + 1) (fun p ↦ p.2)
      (fun φ ↦ combinedPipeline_mem (by decide) φ) hcomp hbound (ComputableInPolyTime.snd _ _)
      (fun _ ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (SharpDeclaredSAT_size_le _)) hspec
  exact ⟨sharpModRestricted_mem_SharpModP 2 _,
    SharpModPHard.trans unaryDeclaredCNFDecoder (SharpModDeclaredSAT_sharpModPComplete 2).2 hred⟩

/-- Non-degenerate intended-domain witness in `MON-BI-PL-3DEG-2SAT`: applying
`combinedExactCompiler` to `planarThreeSATWitness` yields a monotone, bipartite, planar,
degree-`≤ 3`, `2-SAT` instance recovering exact model count `5`. -/
def monBiPlThreeDegTwoSATWitness : DeclaredCNF :=
  combinedExactCompiler planarThreeSATWitness

theorem monBiPlThreeDegTwoSATWitness_spec :
    monBiPlThreeDegTwoSATWitness ∈ monBiPlThreeDegTwoSATSet ∧
      combinedExactPost (planarThreeSATWitness,
        SharpDeclaredSAT monBiPlThreeDegTwoSATWitness) = 5 := by
  refine ⟨combinedPipeline_mem (Nat.le_add_left 1 _) planarThreeSATWitness, ?_⟩
  rw [monBiPlThreeDegTwoSATWitness, combinedExactPost_spec, planarThreeSATWitness_spec.2.2]

end Papers.arxiv_2304_02524

end
