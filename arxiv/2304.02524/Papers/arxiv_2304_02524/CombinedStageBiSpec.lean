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

public import Papers.arxiv_2304_02524.CombinedStageMon

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq
import PaperLib.Topology.JordanCurve.PlanarGraph.ParallelPaths

/-!
# Appendix B.2 (Theorem 7, Stage 4): Degree-`≤ 3` Bipartization on `EqCNF`

Formalizes **Stage 4** (`eqToBi`) of **Theorem 7** (, `qpl_paper.tex:690`),
replacing every positive `2`-clause `(x_j ∨ y_j)` of a degree-`≤ 3` straight-line planar `EqCNF` by
the degree-`≤ 3` unfolded bipartite `2-SAT` gadget modulo `2 ^ r + 1`:
- All old variables `< E.numVars` receive color `false` (so every existing equality wire `(u, v)` in
  `E.eqs` connects two `false`-colored variables);
- Every output clause has `2` positive literals of opposite colors under `eqBiPart`;
- Every output equality wire connects two variables of the **same** color under `eqBiPart`;
- `clauses.vars.Nodup`, `IsThreeDeg`, `IsStraightLinePlanar`, and model count modulo `2 ^ r + 1`
  are preserved.
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Stage 4 (`eqToBi`): Definition, Bipartition, and Polynomial-Time Computability -/

theorem flatMap_quad_len {α β : Type*} (l : List α) (f₀ f₁ f₂ f₃ : α → β) :
    (l.flatMap fun a ↦ [f₀ a, f₁ a, f₂ a, f₃ a]).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
    omega

theorem flatMap_quad_getElem {α β : Type*} (l : List α) (f₀ f₁ f₂ f₃ : α → β)
    (k : ℕ) (hk : k < 4 * l.length) :
    (l.flatMap fun a ↦ [f₀ a, f₁ a, f₂ a, f₃ a])[k]'(by rw [flatMap_quad_len]; exact hk) =
      if k % 4 = 0 then f₀ (l[k / 4]'(by omega))
      else if k % 4 = 1 then f₁ (l[k / 4]'(by omega))
      else if k % 4 = 2 then f₂ (l[k / 4]'(by omega))
      else f₃ (l[k / 4]'(by omega)) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    rcases k with _ | _ | _ | _ | k'
    · simp
    · simp
    · simp
    · simp
    · have hk' : k' < 4 * tl.length := by simp at hk; omega
      have hd : (k' + 4) / 4 = k' / 4 + 1 := by omega
      have hm : (k' + 4) % 4 = k' % 4 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        ih k' hk', hd, hm]

theorem getElem_flatMap_range_range_bi {β : Type*} (A B : ℕ) (f : ℕ → ℕ → β)
    (idx : ℕ) (hidx : idx < A * B) :
    ((List.range A).flatMap fun a ↦ (List.range B).map fun b ↦ f a b)[idx]'(by
      simpa [List.length_flatMap, List.map_const'] using hidx) =
      f (idx / B) (idx % B) := by
  have hB : 0 < B := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hidx
  induction A generalizing idx with
  | zero => simp at hidx
  | succ A ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hlt : idx < A * B
    · rw [List.getElem_append_left (by simpa [List.length_flatMap, List.map_const'] using hlt)]
      exact ih idx hlt
    · have hge : A * B ≤ idx := Nat.le_of_not_lt hlt
      have hlenL : ((List.range A).flatMap fun a ↦ (List.range B).map fun b ↦ f a b).length =
          A * B := by simp [List.length_flatMap, List.map_const']
      rw [List.getElem_append_right (by rw [hlenL]; exact hge)]
      simp only [hlenL, List.getElem_map, List.getElem_range]
      have hrem_lt : idx - A * B < B := by
        have : (A + 1) * B = A * B + B := by ring
        omega
      have heq_idx : idx = (idx - A * B) + B * A := by
        have := mul_comm A B; omega
      have hdiv : idx / B = A := by
        rw [heq_idx, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hrem_lt, zero_add]
      have hmod : idx % B = idx - A * B := by
        conv_lhs => rw [heq_idx]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
      rw [hdiv, hmod]

/-- **Stage 4 (`eqToBi r E`)**: replaces each binary positive clause `c_j = (x_j ∨ y_j)` of `E` by
a degree-`≤ 3` bipartite `2-SAT` gadget modulo `2 ^ r + 1`. -/
@[expose]
def eqToBi (r : ℕ) (E : EqCNF) : EqCNF :=
  let n := E.numVars
  let m := E.clauses.length
  let M3 := 3 * m
  let mainClauses : CNF ℕ :=
    (List.range m).flatMap fun j ↦
      let c := E.clauses.getD j []
      let x := (c.getD 0 (0, true)).1
      let y := (c.getD 1 (0, true)).1
      [[(x, true), (n + 6 * j, true)],
       [(n + 6 * j + 1, true), (n + 6 * j + 2, true)],
       [(n + 6 * j + 3, true), (n + 6 * j + 4, true)],
       [(n + 6 * j + 5, true), (y, true)]]
  let leafClauses : CNF ℕ :=
    (List.range M3).flatMap fun jh ↦
      (List.range r).map fun t ↦
        [(n + 6 * m + (jh * r + t), true), (n + 6 * m + M3 * r + (jh * r + t), true)]
  let hubEqs : List (ℕ × ℕ) :=
    (List.range M3).map fun jh ↦ (n + 2 * jh, n + 2 * jh + 1)
  let spineEqs : List (ℕ × ℕ) :=
    (List.range M3).flatMap fun jh ↦
      (List.range r).map fun t ↦
        (if decide (t = 0) then n + 2 * jh else n + 6 * m + (jh * r + (t - 1)),
         n + 6 * m + (jh * r + t))
  ⟨n + 6 * m + M3 * r + M3 * r, mainClauses ++ leafClauses, E.eqs ++ hubEqs ++ spineEqs⟩

theorem eqToBi_numVars (r : ℕ) (E : EqCNF) :
    (eqToBi r E).numVars =
      E.numVars + 6 * E.clauses.length + 3 * E.clauses.length * r + 3 * E.clauses.length * r := rfl

theorem eqToBi_clauses (r : ℕ) (E : EqCNF) :
    (eqToBi r E).clauses =
      let n := E.numVars; let m := E.clauses.length; let M3 := 3 * m
      ((List.range m).flatMap fun j ↦
        let c := E.clauses.getD j []
        [[((c.getD 0 (0, true)).1, true), (n + 6 * j, true)],
         [(n + 6 * j + 1, true), (n + 6 * j + 2, true)],
         [(n + 6 * j + 3, true), (n + 6 * j + 4, true)],
         [(n + 6 * j + 5, true), ((c.getD 1 (0, true)).1, true)]]) ++
      ((List.range M3).flatMap fun jh ↦ (List.range r).map fun t ↦
        [(n + 6 * m + (jh * r + t), true), (n + 6 * m + M3 * r + (jh * r + t), true)]) := rfl

theorem eqToBi_eqs (r : ℕ) (E : EqCNF) :
    (eqToBi r E).eqs =
      let n := E.numVars; let m := E.clauses.length; let M3 := 3 * m
      E.eqs ++
      ((List.range M3).map fun jh ↦ (n + 2 * jh, n + 2 * jh + 1)) ++
      ((List.range M3).flatMap fun jh ↦ (List.range r).map fun t ↦
        (if decide (t = 0) then n + 2 * jh else n + 6 * m + (jh * r + (t - 1)),
         n + 6 * m + (jh * r + t))) := rfl

/-- Vertex bipartition color of variable `v < (eqToBi r E).numVars`:
- Old variables `v < n` have color `false`;
- Hub pairs `jh = (v - n) / 2 < 3 * m` have color `decide (jh % 3 ≠ 1)` (`true` on `a, d`, `false`
  on `b`);
- Spine variables `s_{jh, t}` have color `decide (jh % 3 ≠ 1)` (matching their hub);
- Leaf variables `w_{jh, t}` have color `decide (jh % 3 = 1)` (opposite to their spine variable). -/
@[expose]
def eqBiPart (r : ℕ) (E : EqCNF) (v : ℕ) : Bool :=
  let n := E.numVars
  let m := E.clauses.length
  let M3 := 3 * m
  if v < n then false
  else if v < n + 6 * m then decide (((v - n) / 2) % 3 ≠ 1)
  else if v < n + 6 * m + M3 * r then decide (((v - (n + 6 * m)) / r) % 3 ≠ 1)
  else decide (((v - (n + 6 * m + M3 * r)) / r) % 3 = 1)

theorem computableInPolyTime_eqToBi_pair :
    ComputableInPolyTime (fun p : ℕ × EqCNF ↦ eqToBi p.1 p.2)
      (encPair encUnary encEqCNF) encEqCNF := by
  let rOf (p : ℕ × EqCNF) : ℕ := p.1
  let nOf (p : ℕ × EqCNF) : ℕ := p.2.numVars
  let csOf (p : ℕ × EqCNF) : CNF ℕ := p.2.clauses
  let mOf (p : ℕ × EqCNF) : ℕ := (csOf p).length
  let M3Of (p : ℕ × EqCNF) : ℕ := 3 * mOf p
  have hr := ComputableInPolyTime.fst encUnary encEqCNF
  have hE := ComputableInPolyTime.snd encUnary encEqCNF
  have hn := computableInPolyTime_eqCNF_numVars.comp hE
  have hcs := computableInPolyTime_eqCNF_clauses.comp hE
  have heqs0 := computableInPolyTime_eqCNF_eqs.comp hE
  have hm := CNF.computableInPolyTime_length hcs
  have hM3 : ComputableInPolyTime M3Of (encPair encUnary encEqCNF) encUnary :=
    computableInPolyTime_unary_mul (ComputableInPolyTime.const 3) hm
  have h6m := computableInPolyTime_unary_mul (ComputableInPolyTime.const 6) hm
  have hn6m := ComputableInPolyTime.unary_add' hn h6m
  have hM3r := computableInPolyTime_unary_mul hM3 hr
  have hn6mM3r := ComputableInPolyTime.unary_add' hn6m hM3r
  have hN' := ComputableInPolyTime.unary_add' hn6mM3r hM3r
  have hposCl : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ ([(q.1, true), (q.2, true)] : Clause ℕ))
      (encPair encNat encNat) (encClause encNat) := by fun_prop
  have hquadCl : ComputableInPolyTime
      (fun q : (Clause ℕ × Clause ℕ) × (Clause ℕ × Clause ℕ) ↦
        ([q.1.1, q.1.2, q.2.1, q.2.2] : CNF ℕ))
      (encPair (encPair (encClause encNat) (encClause encNat))
        (encPair (encClause encNat) (encClause encNat))) encCNF := by fun_prop
  have hmainCl : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (mOf p)).flatMap fun j ↦
          let c := (csOf p).getD j []
          let x := (c.getD 0 (0, true)).1
          let y := (c.getD 1 (0, true)).1
          ([[(x, true), (nOf p + 6 * j, true)],
            [(nOf p + 6 * j + 1, true), (nOf p + 6 * j + 2, true)],
            [(nOf p + 6 * j + 3, true), (nOf p + 6 * j + 4, true)],
            [(nOf p + 6 * j + 5, true), (y, true)]] : CNF ℕ))
      (encPair encUnary encEqCNF) encCNF := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have hj := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    have hc := ComputableInPolyTime.listGetDWithInput (hcs.comp hp1) hj []
    have hx := (ComputableInPolyTime.fst encNat encBool).comp
      (ComputableInPolyTime.listGetDWithInput hc (ComputableInPolyTime.const 0)
        ((0, true) : Literal ℕ))
    have hy := (ComputableInPolyTime.fst encNat encBool).comp
      (ComputableInPolyTime.listGetDWithInput hc (ComputableInPolyTime.const 1)
        ((0, true) : Literal ℕ))
    have hbaseB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (hn.comp hp1)
        (computableInPolyTime_unary_mul (ComputableInPolyTime.const 6) hj))
    have hb1 := ComputableInPolyTime.binary_add' hbaseB (ComputableInPolyTime.const 1)
    have hb2 := ComputableInPolyTime.binary_add' hbaseB (ComputableInPolyTime.const 2)
    have hb3 := ComputableInPolyTime.binary_add' hbaseB (ComputableInPolyTime.const 3)
    have hb4 := ComputableInPolyTime.binary_add' hbaseB (ComputableInPolyTime.const 4)
    have hb5 := ComputableInPolyTime.binary_add' hbaseB (ComputableInPolyTime.const 5)
    have hc0 := hposCl.comp (hx.prod hbaseB)
    have hc1 := hposCl.comp (hb1.prod hb2)
    have hc2 := hposCl.comp (hb3.prod hb4)
    have hc3 := hposCl.comp (hb5.prod hy)
    exact (hquadCl.comp ((hc0.prod hc1).prod (hc2.prod hc3))).of_enc_eq fun _ ↦ rfl
  have hleafCl : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (M3Of p)).flatMap fun jh ↦
          (List.range (rOf p)).map fun t ↦
            ([(nOf p + 6 * mOf p + (jh * rOf p + t), true),
              (nOf p + 6 * mOf p + M3Of p * rOf p + (jh * rOf p + t), true)] : Clause ℕ))
      (encPair encUnary encEqCNF) encCNF := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hM3) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have hjh := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hr.comp hq1)) ?_
    have hs1 := ComputableInPolyTime.fst (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have ht := ComputableInPolyTime.snd (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have hjhrt := ComputableInPolyTime.unary_add'
      (computableInPolyTime_unary_mul (hjh.comp hs1) ((hr.comp hq1).comp hs1)) ht
    have hsB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hn6m.comp hq1).comp hs1) hjhrt)
    have hwB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hn6mM3r.comp hq1).comp hs1) hjhrt)
    exact (hposCl.comp (hsB.prod hwB)).of_enc_eq fun _ ↦ rfl
  have hhubEqs : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦ (List.range (M3Of p)).map fun jh ↦ (nOf p + 2 * jh, nOf p + 2 * jh + 1))
      (encPair encUnary encEqCNF) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hM3) ?_
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have hjh := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    have h0B := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (hn.comp hp1)
        (computableInPolyTime_unary_mul (ComputableInPolyTime.const 2) hjh))
    have h1B := ComputableInPolyTime.binary_add' h0B (ComputableInPolyTime.const 1)
    exact h0B.prod h1B
  have hspineEqs : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (M3Of p)).flatMap fun jh ↦
          (List.range (rOf p)).map fun t ↦
            (if decide (t = 0) then nOf p + 2 * jh
             else nOf p + 6 * mOf p + (jh * rOf p + (t - 1)),
             nOf p + 6 * mOf p + (jh * rOf p + t)))
      (encPair encUnary encEqCNF) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hM3) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have hjh := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    have hhubB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (hn.comp hq1)
        (computableInPolyTime_unary_mul (ComputableInPolyTime.const 2) hjh))
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hr.comp hq1)) ?_
    have hs1 := ComputableInPolyTime.fst (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have ht := ComputableInPolyTime.snd (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have ht0 : ComputableInPolyTime
        (fun s : ((ℕ × EqCNF) × ℕ) × ℕ ↦ decide (s.2 = 0))
        (encPair (encPair (encPair encUnary encEqCNF) encUnary) encUnary) encBool :=
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp ht)
        (ComputableInPolyTime.const 1)).of_enc_eq fun ⟨_, t'⟩ ↦ by rcases t' with _ | _ <;> rfl
    have hjhr := computableInPolyTime_unary_mul (hjh.comp hs1) ((hr.comp hq1).comp hs1)
    have hsPrevB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hn6m.comp hq1).comp hs1)
        (ComputableInPolyTime.unary_add' hjhr
          (ComputableInPolyTime.unary_sub' ht (ComputableInPolyTime.const 1))))
    have hsCurB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hn6m.comp hq1).comp hs1)
        (ComputableInPolyTime.unary_add' hjhr ht))
    exact (ht0.ite (hhubB.comp hs1) hsPrevB).prod hsCurB
  have hallCl := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hmainCl.prod hleafCl)
  have hallEqs := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      (heqs0.prod hhubEqs)).prod hspineEqs)
  exact (computableInPolyTime_eqCNF_mk hN' hallCl hallEqs).of_enc_eq fun _ ↦ rfl

/-! ### 2. Structural and Bipartition Invariants of `eqToBi` -/

theorem eqToBi_wellFormed (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (htwo : ∀ c ∈ E.clauses,
      ∃ h : c.length = 2,
        (c[0]'(by omega)).1 ≠ (c[1]'(by omega)).1 ∧
        (c[0]'(by omega)).2 = true ∧ (c[1]'(by omega)).2 = true) :
    (eqToBi r E).WellFormed := by
  let n := E.numVars
  let m := E.clauses.length
  let M3 := 3 * m
  let N' := n + 6 * m + M3 * r + M3 * r
  refine ⟨fun v hv ↦ ?_, fun p hp ↦ ?_⟩
  · dsimp only [eqToBi] at hv
    rw [cnf_vars_append_eq, List.mem_append] at hv
    rcases hv with hmain | hleaf
    · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hmain
      obtain ⟨j, hjR, hc'⟩ := List.mem_flatMap.mp hc
      have hj : j < m := List.mem_range.mp hjR
      obtain ⟨hcl2, _⟩ := htwo E.clauses[j] (List.getElem_mem hj)
      rw [List.getD_eq_getElem _ _ hj,
        List.getD_eq_getElem _ _ (by omega : 0 < E.clauses[j].length),
        List.getD_eq_getElem _ _ (by omega : 1 < E.clauses[j].length)] at hc'
      have hx_lt := hwf.1 (E.clauses[j][0]'(by omega)).1
        (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _,
          List.getElem_mem (by omega : 0 < E.clauses[j].length)⟩)
      have hy_lt := hwf.1 (E.clauses[j][1]'(by omega)).1
        (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _,
          List.getElem_mem (by omega : 1 < E.clauses[j].length)⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb;
         rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
           (change _ < N'; dsimp only [N', M3, n, m] at *; omega))
    · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hleaf
      obtain ⟨jh, hjhR, hc'⟩ := List.mem_flatMap.mp hc
      obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hc'
      have hjh : jh < M3 := List.mem_range.mp hjhR
      have ht : t < r := List.mem_range.mp htR
      have hjhrt : jh * r + t < M3 * r := by
        have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hjh); nlinarith
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        (change _ < N'; dsimp only [N', M3, n, m] at *; omega)
  · dsimp only [eqToBi] at hp
    simp only [List.append_assoc, List.mem_append] at hp
    rcases hp with hp0 | hhub | hspine
    · obtain ⟨h1, h2, hne⟩ := hwf.2 p hp0
      exact ⟨by change _ < N'; dsimp only [N', M3, n, m] at *; omega,
             by change _ < N'; dsimp only [N', M3, n, m] at *; omega, hne⟩
    · obtain ⟨jh, hjhR, rfl⟩ := List.mem_map.mp hhub
      have hjh : jh < M3 := List.mem_range.mp hjhR
      exact ⟨by change _ < N'; dsimp only [N', M3, n, m] at *; omega,
             by change _ < N'; dsimp only [N', M3, n, m] at *; omega, by omega⟩
    · obtain ⟨jh, hjhR, hs'⟩ := List.mem_flatMap.mp hspine
      obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hs'
      have hjh : jh < M3 := List.mem_range.mp hjhR
      have ht : t < r := List.mem_range.mp htR
      have hjhrt : jh * r + t < M3 * r := by
        have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hjh); nlinarith
      have hjh6 : 2 * jh < 6 * E.clauses.length := by dsimp only [M3, m] at hjh; omega
      by_cases ht0 : t = 0 <;> simp only [ht0, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte] <;>
        exact ⟨by change _ < N'; dsimp only [N', n, m] at *; omega,
               by change _ < N'; dsimp only [N', n, m] at *; omega,
               by dsimp only [M3, n, m] at *; omega⟩

theorem eqToBi_bipartition_spec (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (htwo : ∀ c ∈ E.clauses,
      ∃ h : c.length = 2,
        (c[0]'(by omega)).1 ≠ (c[1]'(by omega)).1 ∧
        (c[0]'(by omega)).2 = true ∧ (c[1]'(by omega)).2 = true) :
    (∀ c ∈ (eqToBi r E).clauses,
      ∃ h : c.length = 2,
        (c[0]'(by omega)).1 ≠ (c[1]'(by omega)).1 ∧
        (c[0]'(by omega)).2 = true ∧ (c[1]'(by omega)).2 = true ∧
        eqBiPart r E (c[0]'(by omega)).1 ≠ eqBiPart r E (c[1]'(by omega)).1) ∧
    (∀ p ∈ (eqToBi r E).eqs, eqBiPart r E p.1 = eqBiPart r E p.2) := by
  let n := E.numVars
  let m := E.clauses.length
  let M3 := 3 * m
  have hpart_old : ∀ v < n, eqBiPart r E v = false := fun v hv ↦ by
    dsimp only [eqBiPart]; rw [ite_eq_left hv]
  have hpart_hub0 : ∀ jh < M3, eqBiPart r E (n + 2 * jh) = decide (jh % 3 ≠ 1) :=
    fun jh hjh ↦ by
      dsimp only [eqBiPart]; dsimp only [n, m, M3] at hjh ⊢
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hdiv : (E.numVars + 2 * jh - E.numVars) / 2 = jh := by omega
      rw [hdiv]
  have hpart_hub1 : ∀ jh < M3, eqBiPart r E (n + 2 * jh + 1) = decide (jh % 3 ≠ 1) :=
    fun jh hjh ↦ by
      dsimp only [eqBiPart]; dsimp only [n, m, M3] at hjh ⊢
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hdiv : (E.numVars + 2 * jh + 1 - E.numVars) / 2 = jh := by omega
      rw [hdiv]
  have hpart_s : ∀ jh < M3, ∀ t < r,
      eqBiPart r E (n + 6 * m + (jh * r + t)) = decide (jh % 3 ≠ 1) := fun jh hjh t ht ↦ by
    have hr0 : 0 < r := by omega
    have hjhrt : jh * r + t < M3 * r := by
      have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hjh); nlinarith
    dsimp only [eqBiPart]; dsimp only [n, m, M3] at hjh hjhrt ⊢
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have hsub : E.numVars + 6 * E.clauses.length + (jh * r + t) -
        (E.numVars + 6 * E.clauses.length) = t + r * jh := by
      have := mul_comm jh r; omega
    rw [hsub, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt ht, zero_add]
  have hpart_w : ∀ jh < M3, ∀ t < r,
      eqBiPart r E (n + 6 * m + M3 * r + (jh * r + t)) = decide (jh % 3 = 1) :=
    fun jh hjh t ht ↦ by
      have hr0 : 0 < r := by omega
      have hjhrt : jh * r + t < M3 * r := by
        have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hjh); nlinarith
      dsimp only [eqBiPart]; dsimp only [n, m, M3] at hjh hjhrt ⊢
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hsub : E.numVars + 6 * E.clauses.length + 3 * E.clauses.length * r + (jh * r + t) -
          (E.numVars + 6 * E.clauses.length + 3 * E.clauses.length * r) = t + r * jh := by
        have := mul_comm jh r; omega
      rw [hsub, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt ht, zero_add]
  refine ⟨fun c hc ↦ ?_, fun p hp ↦ ?_⟩
  · dsimp only [eqToBi] at hc
    rw [List.mem_append] at hc
    rcases hc with hmain | hleaf
    · obtain ⟨j, hjR, hc'⟩ := List.mem_flatMap.mp hmain
      have hj : j < m := List.mem_range.mp hjR
      obtain ⟨hcl2, _⟩ := htwo E.clauses[j] (List.getElem_mem hj)
      rw [List.getD_eq_getElem _ _ hj,
        List.getD_eq_getElem _ _ (by omega : 0 < E.clauses[j].length),
        List.getD_eq_getElem _ _ (by omega : 1 < E.clauses[j].length)] at hc'
      have hx_lt := hwf.1 (E.clauses[j][0]'(by omega)).1
        (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _,
          List.getElem_mem (by omega : 0 < E.clauses[j].length)⟩)
      have hy_lt := hwf.1 (E.clauses[j][1]'(by omega)).1
        (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _,
          List.getElem_mem (by omega : 1 < E.clauses[j].length)⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl
      · refine ⟨rfl, by
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          dsimp only [n] at *; omega, rfl, rfl, ?_⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [hpart_old _ hx_lt, show n + 6 * j = n + 2 * (3 * j) by omega,
          hpart_hub0 (3 * j) (by dsimp only [M3]; omega)]
        simp
      · refine ⟨rfl, by simp only [List.getElem_cons_zero, List.getElem_cons_succ]; omega,
          rfl, rfl, ?_⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [show n + 6 * j + 1 = n + 2 * (3 * j) + 1 by omega,
          show n + 6 * j + 2 = n + 2 * (3 * j + 1) by omega,
          hpart_hub1 (3 * j) (by dsimp only [M3]; omega),
          hpart_hub0 (3 * j + 1) (by dsimp only [M3]; omega)]
        have hm0 : (3 * j) % 3 = 0 := by omega
        have hm1 : (3 * j + 1) % 3 = 1 := by omega
        simp [hm0, hm1]
      · refine ⟨rfl, by simp only [List.getElem_cons_zero, List.getElem_cons_succ]; omega,
          rfl, rfl, ?_⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [show n + 6 * j + 3 = n + 2 * (3 * j + 1) + 1 by omega,
          show n + 6 * j + 4 = n + 2 * (3 * j + 2) by omega,
          hpart_hub1 (3 * j + 1) (by dsimp only [M3]; omega),
          hpart_hub0 (3 * j + 2) (by dsimp only [M3]; omega)]
        have hm1 : (3 * j + 1) % 3 = 1 := by omega
        have hm2 : (3 * j + 2) % 3 = 2 := by omega
        simp [hm1, hm2]
      · refine ⟨rfl, by
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          dsimp only [n] at *; omega, rfl, rfl, ?_⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [show n + 6 * j + 5 = n + 2 * (3 * j + 2) + 1 by omega,
          hpart_hub1 (3 * j + 2) (by dsimp only [M3]; omega), hpart_old _ hy_lt]
        have hm2 : (3 * j + 2) % 3 = 2 := by omega
        simp [hm2]
    · obtain ⟨jh, hjhR, hc'⟩ := List.mem_flatMap.mp hleaf
      obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hc'
      have hjh : jh < M3 := List.mem_range.mp hjhR
      have ht : t < r := List.mem_range.mp htR
      have hpos : 0 < M3 * r := Nat.mul_pos (by omega) (by omega)
      refine ⟨rfl, by
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        dsimp only [n, m, M3] at *; omega, rfl, rfl, ?_⟩
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [hpart_s jh hjh t ht, hpart_w jh hjh t ht]
      by_cases h1 : jh % 3 = 1 <;> simp [h1]
  · dsimp only [eqToBi] at hp
    simp only [List.append_assoc, List.mem_append] at hp
    rcases hp with hp0 | hhub | hspine
    · obtain ⟨h1, h2, _⟩ := hwf.2 p hp0
      rw [hpart_old p.1 h1, hpart_old p.2 h2]
    · obtain ⟨jh, hjhR, rfl⟩ := List.mem_map.mp hhub
      have hjh : jh < M3 := List.mem_range.mp hjhR
      rw [hpart_hub0 jh hjh, hpart_hub1 jh hjh]
    · obtain ⟨jh, hjhR, hs'⟩ := List.mem_flatMap.mp hspine
      obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hs'
      have hjh : jh < M3 := List.mem_range.mp hjhR
      have ht : t < r := List.mem_range.mp htR
      by_cases ht0 : t = 0
      · simp only [ht0, decide_true, ↓reduceIte]
        rw [hpart_hub0 jh hjh, hpart_s jh hjh 0 (by omega)]
      · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hpart_s jh hjh (t - 1) (by omega), hpart_s jh hjh t ht]

theorem eqToBi_clauses_vars_nodup (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (htwo : ∀ c ∈ E.clauses,
      ∃ h : c.length = 2,
        (c[0]'(by omega)).1 ≠ (c[1]'(by omega)).1 ∧
        (c[0]'(by omega)).2 = true ∧ (c[1]'(by omega)).2 = true)
    (hnd : E.clauses.vars.Nodup) :
    (eqToBi r E).clauses.vars.Nodup := by
  let n := E.numVars
  let m := E.clauses.length
  let M3 := 3 * m
  dsimp only [eqToBi]
  rw [cnf_vars_append_eq, List.nodup_append]
  -- Permute `mainClauses.vars` into `E.clauses.vars ++ (List.range (6 * m)).map (n + ·)`
  have hmain_perm : ∀ k ≤ m,
      List.Perm
        (CNF.vars ((List.range k).flatMap fun j ↦
          let c := E.clauses.getD j []
          let x := (c.getD 0 (0, true)).1
          let y := (c.getD 1 (0, true)).1
          ([[(x, true), (n + 6 * j, true)],
            [(n + 6 * j + 1, true), (n + 6 * j + 2, true)],
            [(n + 6 * j + 3, true), (n + 6 * j + 4, true)],
            [(n + 6 * j + 5, true), (y, true)]] : CNF ℕ)))
        (CNF.vars (E.clauses.take k) ++ (List.range (6 * k)).map (n + ·)) := by
    intro k; induction k with
    | zero => simp [CNF.vars]
    | succ k ih =>
      intro hk
      have hk_lt : k < m := hk
      obtain ⟨hcl2, _⟩ := htwo E.clauses[k] (List.getElem_mem hk_lt)
      have hcl_vars : ∀ (c : Clause ℕ) (h : c.length = 2),
          CNF.vars [c] = [(c[0]'(by omega)).1, (c[1]'(by omega)).1] := by
        rintro (_ | ⟨l0, _ | ⟨l1, _ | _⟩⟩) h <;> simp at h
        simp [CNF.vars]
      have hck_vars : CNF.vars [E.clauses[k]] = [(E.clauses[k][0]).1, (E.clauses[k][1]).1] :=
        hcl_vars E.clauses[k] hcl2
      rw [List.range_succ, List.flatMap_append, cnf_vars_append_eq, List.take_add_one,
        List.getElem?_eq_getElem hk_lt, Option.toList_some, cnf_vars_append_eq, hck_vars]
      have h6 : 6 * (k + 1) = 6 * k + 1 + 1 + 1 + 1 + 1 + 1 := by omega
      rw [h6, List.range_succ, List.range_succ, List.range_succ, List.range_succ, List.range_succ,
        List.range_succ]
      simp only [List.flatMap_singleton, List.getD_eq_getElem _ _ hk_lt,
        List.getD_eq_getElem _ _ (by omega : 0 < E.clauses[k].length),
        List.getD_eq_getElem _ _ (by omega : 1 < E.clauses[k].length),
        List.map_append, List.map_singleton, List.append_assoc]
      have hblock : CNF.vars ([[((E.clauses[k][0]).1, true), (n + 6 * k, true)],
            [(n + 6 * k + 1, true), (n + 6 * k + 2, true)],
            [(n + 6 * k + 3, true), (n + 6 * k + 4, true)],
            [(n + 6 * k + 5, true), ((E.clauses[k][1]).1, true)]] : CNF ℕ) =
          [(E.clauses[k][0]).1] ++
            [n + 6 * k, n + (6 * k + 1), n + (6 * k + 1 + 1), n + (6 * k + 1 + 1 + 1),
             n + (6 * k + 1 + 1 + 1 + 1), n + (6 * k + 1 + 1 + 1 + 1 + 1)] ++
            [(E.clauses[k][1]).1] := by
        simp only [CNF.vars, List.flatten_cons, List.flatten_nil, List.cons_append,
          List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true, true_and]
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      rw [hblock]
      set A := CNF.vars (E.clauses.take k)
      set B := List.map (n + ·) (List.range (6 * k))
      set sixL : List ℕ :=
        [n + 6 * k, n + (6 * k + 1), n + (6 * k + 1 + 1), n + (6 * k + 1 + 1 + 1),
         n + (6 * k + 1 + 1 + 1 + 1), n + (6 * k + 1 + 1 + 1 + 1 + 1)]
      have h1 := (ih (Nat.le_of_succ_le hk)).append_right
        ([(E.clauses[k][0]).1] ++ sixL ++ [(E.clauses[k][1]).1])
      refine h1.trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left A ?_
      have hswap1 : List.Perm (B ++ ([(E.clauses[k][0]).1] ++ (sixL ++ [(E.clauses[k][1]).1])))
          ([(E.clauses[k][0]).1] ++ (B ++ (sixL ++ [(E.clauses[k][1]).1]))) := by
        rw [← List.append_assoc B [(E.clauses[k][0]).1]]
        exact (List.perm_append_comm.append_right _).trans (by simp)
      refine hswap1.trans (List.Perm.append_left [(E.clauses[k][0]).1] ?_)
      rw [← List.append_assoc B sixL]
      exact List.perm_append_comm.trans (by simp [sixL])
  have hm_perm := hmain_perm m le_rfl
  rw [List.take_of_length_le le_rfl] at hm_perm
  have hleaf_flat : ((List.range M3).flatMap fun jh ↦
      (List.range r).map fun t ↦
        ([(n + 6 * m + (jh * r + t), true),
          (n + 6 * m + M3 * r + (jh * r + t), true)] : Clause ℕ)) =
      (List.range (M3 * r)).map fun idx ↦
        [(n + 6 * m + idx, true), (n + 6 * m + M3 * r + idx, true)] := by
    by_cases hr0 : r = 0
    · subst hr0; simp
    · refine List.ext_getElem (by simp [List.length_flatMap, List.map_const']) fun idx h1 h2 ↦ ?_
      simp only [List.length_map, List.length_range] at h2
      rw [List.getElem_map, List.getElem_range, getElem_flatMap_range_range_bi M3 r _ idx h2]
      have hd := Nat.div_add_mod idx r; have hm_c := mul_comm r (idx / r)
      congr 2 <;> congr 1 <;> omega
  have hleaf_perm : ∀ K : ℕ, List.Perm
      (CNF.vars ((List.range K).map fun idx ↦
        ([(n + 6 * m + idx, true), (n + 6 * m + M3 * r + idx, true)] : Clause ℕ)))
      (((List.range K).map fun idx ↦ n + 6 * m + idx) ++
        ((List.range K).map fun idx ↦ n + 6 * m + M3 * r + idx)) := by
    intro K; induction K with
    | zero => simp [CNF.vars]
    | succ K ih =>
      rw [List.range_succ, List.map_append, cnf_vars_append_eq, List.map_append, List.map_append]
      change List.Perm (CNF.vars _ ++ [n + 6 * m + K, n + 6 * m + M3 * r + K])
        ((_ ++ [n + 6 * m + K]) ++ (_ ++ [n + 6 * m + M3 * r + K]))
      refine (ih.append_right _).trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      simp
  refine ⟨hm_perm.nodup_iff.mpr ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_range.map fun _ _ h ↦ by omega, fun x hx y hy heq ↦ ?_⟩
    subst heq
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    have := hwf.1 _ hx; omega
  · rw [hleaf_flat, (hleaf_perm (M3 * r)).nodup_iff, List.nodup_append]
    refine ⟨List.nodup_range.map fun _ _ h ↦ by omega,
      List.nodup_range.map fun _ _ h ↦ by omega, fun x hx y hy heq ↦ ?_⟩
    subst heq
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i₂, _, h2⟩ := List.mem_map.mp hy
    have := List.mem_range.mp hi₁; omega
  · intro x hx y hy heq
    subst heq
    have hx' := hm_perm.subset hx
    rw [List.mem_append] at hx'
    have hx_lt : x < n + 6 * m := by
      rcases hx' with hx0 | hx1
      · have := hwf.1 x hx0; omega
      · obtain ⟨k, hkR, rfl⟩ := List.mem_map.mp hx1
        have := List.mem_range.mp hkR; omega
    rw [hleaf_flat] at hy
    have hy' := (hleaf_perm (M3 * r)).subset hy
    rw [List.mem_append] at hy'
    rcases hy' with hy1 | hy2 <;>
      (obtain ⟨idx, _, hge⟩ := List.mem_map.mp ‹_›; omega)

theorem eqToBi_isThreeDeg (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (htwo : ∀ c ∈ E.clauses,
      ∃ h : c.length = 2,
        (c[0]'(by omega)).1 ≠ (c[1]'(by omega)).1 ∧
        (c[0]'(by omega)).2 = true ∧ (c[1]'(by omega)).2 = true)
    (hnd : E.clauses.vars.Nodup) (hdeg : E.IsThreeDeg) :
    (eqToBi r E).IsThreeDeg := by
  let n := E.numVars
  let m := E.clauses.length
  let M3 := 3 * m
  have hnd_out := eqToBi_clauses_vars_nodup r hwf htwo hnd
  let hubEqs : List (ℕ × ℕ) := (List.range M3).map fun jh ↦ (n + 2 * jh, n + 2 * jh + 1)
  let spineEqs : List (ℕ × ℕ) :=
    (List.range M3).flatMap fun jh ↦
      (List.range r).map fun t ↦
        (if decide (t = 0) then n + 2 * jh else n + 6 * m + (jh * r + (t - 1)),
         n + 6 * m + (jh * r + t))
  intro v
  have hcl_le1 : (eqToBi r E).clauses.vars.count v ≤ 1 := nodup_count_le_one_nat hnd_out v
  rw [EqCNF.varDeg_eq_counts]
  change (eqToBi r E).clauses.vars.count v +
    (((E.eqs ++ hubEqs ++ spineEqs).map Prod.fst).count v) +
    (((E.eqs ++ hubEqs ++ spineEqs).map Prod.snd).count v) ≤ 3
  simp only [List.append_assoc, List.map_append, List.count_append]
  by_cases hvn : v < n
  · have hh1 : (hubEqs.map Prod.fst).count v = 0 :=
      List.count_eq_zero.mpr fun hm_v ↦ by
        obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
        obtain ⟨jh, _, rfl⟩ := List.mem_map.mp hp; dsimp only at hvn; omega
    have hh2 : (hubEqs.map Prod.snd).count v = 0 :=
      List.count_eq_zero.mpr fun hm_v ↦ by
        obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
        obtain ⟨jh, _, rfl⟩ := List.mem_map.mp hp; dsimp only at hvn; omega
    have hs1 : (spineEqs.map Prod.fst).count v = 0 :=
      List.count_eq_zero.mpr fun hm_v ↦ by
        obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
        obtain ⟨jh, _, h2⟩ := List.mem_flatMap.mp hp
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp h2
        by_cases ht0 : t = 0
        · simp [ht0] at hvn
        · simp [ht0] at hvn; omega
    have hs2 : (spineEqs.map Prod.snd).count v = 0 :=
      List.count_eq_zero.mpr fun hm_v ↦ by
        obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
        obtain ⟨jh, _, h2⟩ := List.mem_flatMap.mp hp
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp h2; dsimp only at hvn; omega
    have hcl_le_old : (eqToBi r E).clauses.vars.count v ≤ E.clauses.vars.count v := by
      by_cases hv_in : v ∈ E.clauses.vars
      · have := List.count_pos_iff.mpr hv_in; omega
      · have h0 : (eqToBi r E).clauses.vars.count v = 0 :=
          List.count_eq_zero.mpr fun hv_out ↦ by
            dsimp only [eqToBi] at hv_out
            rw [cnf_vars_append_eq, List.mem_append] at hv_out
            rcases hv_out with hmain | hleaf
            · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hmain
              obtain ⟨j, hjR, hc'⟩ := List.mem_flatMap.mp hc
              have hj : j < m := List.mem_range.mp hjR
              have hcl2 := (htwo E.clauses[j] (List.getElem_mem hj)).1
              rw [List.getD_eq_getElem _ _ hj,
                List.getD_eq_getElem _ _ (by omega : 0 < E.clauses[j].length),
                List.getD_eq_getElem _ _ (by omega : 1 < E.clauses[j].length)] at hc'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
              rcases hc' with rfl | rfl | rfl | rfl <;>
                (simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb;
                 rcases hb with ⟨hv_eq, _⟩ | ⟨hv_eq, _⟩)
              · exact hv_in (hv_eq ▸ CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _,
                  List.getElem_mem (by omega : 0 < E.clauses[j].length)⟩)
              · dsimp only [n] at hvn; omega
              · dsimp only [n] at hvn; omega
              · dsimp only [n] at hvn; omega
              · dsimp only [n] at hvn; omega
              · dsimp only [n] at hvn; omega
              · dsimp only [n] at hvn; omega
              · exact hv_in (hv_eq ▸ CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _,
                  List.getElem_mem (by omega : 1 < E.clauses[j].length)⟩)
            · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hleaf
              obtain ⟨jh, _, hc'⟩ := List.mem_flatMap.mp hc
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc'
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
              rcases hb with ⟨hv_eq, _⟩ | ⟨hv_eq, _⟩ <;> (dsimp only [n] at hvn; omega)
        omega
    have hdeg_v := hdeg v
    rw [EqCNF.varDeg_eq_counts] at hdeg_v
    omega
  · have he0_1 : (E.eqs.map Prod.fst).count v = 0 :=
      List.count_eq_zero.mpr fun hm_v ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_v; have := (hwf.2 p hp).1; omega
    have he0_2 : (E.eqs.map Prod.snd).count v = 0 :=
      List.count_eq_zero.mpr fun hm_v ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_v; have := (hwf.2 p hp).2.1; omega
    have hh_fst_nd : (hubEqs.map Prod.fst).Nodup := by
      dsimp only [hubEqs]; rw [List.map_map]
      exact List.nodup_range.map fun _ _ h ↦ by dsimp only [Function.comp_apply] at h; omega
    have hh_snd_nd : (hubEqs.map Prod.snd).Nodup := by
      dsimp only [hubEqs]; rw [List.map_map]
      exact List.nodup_range.map fun _ _ h ↦ by dsimp only [Function.comp_apply] at h; omega
    have hs_fst_nd : (spineEqs.map Prod.fst).Nodup := by
      dsimp only [spineEqs]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun jh hjhR ↦ ?_, ?_⟩
      · have hjh : jh < M3 := List.mem_range.mp hjhR
        rw [List.map_map, List.nodup_iff_injective_getElem]
        intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
        simp only [List.length_map, List.length_range] at ht₁ ht₂
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply] at heq
        by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0 <;>
          simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
        · exact Fin.ext (by dsimp only; omega)
        · dsimp only [M3] at hjh; omega
        · dsimp only [M3] at hjh; omega
        · exact Fin.ext (by dsimp only at heq ⊢; omega)
      · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
        intro jh₁ jh₂ hjh₁R hjh₂R hlt x hx₁ hx₂
        have hjh₁ : jh₁ < M3 := List.mem_range.mp hjh₁R
        have hjh₂ : jh₂ < M3 := List.mem_range.mp hjh₂R
        obtain ⟨_, hx₁', rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨t₁, ht₁R, rfl⟩ := List.mem_map.mp hx₁'
        obtain ⟨_, hx₂', heq⟩ := List.mem_map.mp hx₂
        obtain ⟨t₂, ht₂R, rfl⟩ := List.mem_map.mp hx₂'
        have ht₁ : t₁ < r := List.mem_range.mp ht₁R
        by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0 <;>
          simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
        · omega
        · dsimp only [M3] at hjh₁; omega
        · dsimp only [M3] at hjh₂; omega
        · have hsep : jh₁ * r + (t₁ - 1) < jh₂ * r := by
            have := Nat.mul_le_mul_right r hlt
            rw [Nat.succ_mul] at this; omega
          omega
    have hs_snd_nd : (spineEqs.map Prod.snd).Nodup := by
      dsimp only [spineEqs]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun jh _ ↦ ?_, ?_⟩
      · rw [List.map_map]
        exact List.nodup_range.map fun _ _ h ↦ by dsimp only [Function.comp_apply] at h; omega
      · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
        intro jh₁ jh₂ _ _ hlt x hx₁ hx₂
        obtain ⟨_, hx₁', rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨t₁, ht₁R, rfl⟩ := List.mem_map.mp hx₁'
        obtain ⟨_, hx₂', heq⟩ := List.mem_map.mp hx₂
        obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hx₂'
        have ht₁ : t₁ < r := List.mem_range.mp ht₁R
        have := Nat.mul_le_mul_right r hlt
        rw [Nat.succ_mul] at this
        dsimp only at heq; omega
    have hh1 := nodup_count_le_one_nat hh_fst_nd v
    have hh2 := nodup_count_le_one_nat hh_snd_nd v
    have hs1 := nodup_count_le_one_nat hs_fst_nd v
    have hs2 := nodup_count_le_one_nat hs_snd_nd v
    by_cases hv6 : v < n + 6 * m
    · have hs2_0 : (spineEqs.map Prod.snd).count v = 0 :=
        List.count_eq_zero.mpr fun hm_v ↦ by
          obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
          obtain ⟨jh, _, h2⟩ := List.mem_flatMap.mp hp
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp h2; dsimp only at hv6; omega
      -- Furthermore `hubEqs.fst` only contains `n + 2*jh` (even offset) while `hubEqs.snd` only
      -- contains `n + 2*jh + 1` (odd offset), so `(hubEqs.fst).count v + (hubEqs.snd).count v ≤ 1`!
      have hhub_sum : (hubEqs.map Prod.fst).count v + (hubEqs.map Prod.snd).count v ≤ 1 := by
        by_cases heven : (v - n) % 2 = 0
        · have h0 : (hubEqs.map Prod.snd).count v = 0 :=
            List.count_eq_zero.mpr fun hm_v ↦ by
              obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
              obtain ⟨jh, _, rfl⟩ := List.mem_map.mp hp; dsimp only at heven; omega
          omega
        · have h0 : (hubEqs.map Prod.fst).count v = 0 :=
            List.count_eq_zero.mpr fun hm_v ↦ by
              obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
              obtain ⟨jh, _, rfl⟩ := List.mem_map.mp hp; dsimp only at heven; omega
          omega
      omega
    · have hh1_0 : (hubEqs.map Prod.fst).count v = 0 :=
        List.count_eq_zero.mpr fun hm_v ↦ by
          obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
          obtain ⟨jh, hjhR, rfl⟩ := List.mem_map.mp hp
          have hjh := List.mem_range.mp hjhR; dsimp only [M3] at hjh hv6; omega
      have hh2_0 : (hubEqs.map Prod.snd).count v = 0 :=
        List.count_eq_zero.mpr fun hm_v ↦ by
          obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
          obtain ⟨jh, hjhR, rfl⟩ := List.mem_map.mp hp
          have hjh := List.mem_range.mp hjhR; dsimp only [M3] at hjh hv6; omega
      omega


end Papers.arxiv_2304_02524

end
