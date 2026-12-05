module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Kilian Risse, "Sum-of-Squares
   Lower Bounds for the Minimum Circuit Size Problem", arXiv:2311.12994,
   https://arxiv.org/abs/2311.12994. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12994.ExpanderSetup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-of-Squares Lower Bounds for Monotone Circuits on Slice Functions

This module formalizes Section 5 of Per Austrin and Kilian Risse, *"Sum-of-Squares Lower Bounds for
the Minimum Circuit Size Problem"* (arXiv:2311.12994): slice monotonization of general circuits
(Claim 5.1, `clm:to-slice`), the Figure 2 dual-rail monotone restriction lemma (Lemma 5.2,
`lem:restriction-monotone`), the `Ω(s^{1-ε})` Sum-of-Squares degree lower bound for monotone
circuits on every `ℓ`-slice function `f ∈ M_n(ℓ)` (Theorem 1.4, `thm:main-monotone-degree`), the
`exp(Ω(s^{2-ε} / t))` Sum-of-Squares size lower bound for `f ∈ M_n(ℓ, s / 10, t)` (Theorem 1.5,
`thm:main-monotone-size`), and an unconditional non-degenerate hard middle-slice witness in
`M_n(⌊n / 2⌋, s / 10, t)` with genuinely unsatisfiable `Circuit_s^mon(f)`.

## Main results

* `Papers.«arxiv-2311.12994».toSlice_monotone_circuit`: Claim 5.1 (`clm:to-slice`).
* `Papers.«arxiv-2311.12994».exists_monotone_restriction_of_selectors`,
  `Papers.«arxiv-2311.12994».exists_monotone_restriction`: Lemma 5.2 (`lem:restriction-monotone`,
  Figure 2).
* `Papers.«arxiv-2311.12994».main_monotone_degree_lower_bound`: Theorem 1.4
  (`thm:main-monotone-degree`).
* `Papers.«arxiv-2311.12994».main_monotone_size_lower_bound`: Theorem 1.5
  (`thm:main-monotone-size`).
* `Papers.«arxiv-2311.12994».exists_hard_slice_in_monotoneSliceHeuristicClass`: unconditional
  non-degenerate hard slice witness in `M_n(n / 2, s / 10, t)`.

## References

* P. Austrin and K. Risse, *Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem*,
  arXiv:2311.12994, 2023, Sections 1.1 and 5.
-/

public section

namespace Papers.arxiv_2311_12994

open Cslib Cslib.BitString Cslib.Circuits MvPolynomial PaperLib
open PaperLib.BooleanSlice PaperLib.ParvareshVardy PaperLib.ProofComplexity

/-! ### Claim 5.1 (`clm:to-slice`) and Multi-Output Negation Extensions -/

/-- **Claim 5.1** (`clm:to-slice`, `monotone-lb.tex:49-77`): for every Boolean circuit `c` on `n`
input bits of size `s` and every slice index `ℓ ∈ ℕ` (in particular every `ℓ ≤ n`), there exists a
monotone Boolean circuit `cMon` of size at most `2 * c.size + 6 * n ^ 2 + 6 * n + 8` computing the
unique `ℓ`-slice function `toSlice ℓ (c.eval · 0)` agreeing with `c` on Hamming weight `ℓ`. -/
theorem toSlice_monotone_circuit {n : ℕ} (c : Circuit Boolean.signature n 1) (ℓ : ℕ) :
    ∃ cMon : Circuit Monotone.signature n 1,
      cMon.size ≤ 2 * c.size + 6 * n ^ 2 + 6 * n + 8 ∧
      IsSliceAt ℓ (fun α ↦ cMon.eval Monotone.interpretation α 0) ∧
      (∀ α : BitString n, cMon.eval Monotone.interpretation α 0 =
        toSlice ℓ (fun β ↦ c.eval Boolean.interpretation β 0) α) ∧
      (∀ α : BitString n, weight α = ℓ →
        cMon.eval Monotone.interpretation α 0 = c.eval Boolean.interpretation α 0) := by
  obtain ⟨cMon, hev, hsz⟩ := exists_monotone_toSlice_of_circuit c ℓ
  have hfn : (fun α ↦ cMon.eval Monotone.interpretation α 0) =
      toSlice ℓ (fun β ↦ c.eval Boolean.interpretation β 0) := funext fun α ↦ hev α 0
  exact ⟨cMon, by simpa using hsz, hfn ▸ isSliceAt_toSlice ℓ _, fun α ↦ hev α 0,
    fun α hα ↦ (hev α 0).trans (toSlice_of_weight_eq _ hα)⟩

/-- Convert a monotone circuit `c : Circuit Monotone.signature n q` to a negation-free De Morgan
circuit of identical size and semantics. -/
private def monotoneToDeMorgan {n q : ℕ} (c : Circuit Monotone.signature n q) :
    Circuit Boolean.signature n q :=
  ⟨c.program.mapOp Monotone.toDeMorgan, c.outputs⟩

private theorem monotoneToDeMorgan_spec {n q : ℕ} (c : Circuit Monotone.signature n q) :
    (monotoneToDeMorgan c).size = c.size ∧
    (encodedCircuitOfProgram (monotoneToDeMorgan c).program).IsMonotone ∧
    ∀ (α : BitString n) (o : Fin q),
      (monotoneToDeMorgan c).eval Boolean.interpretation α o =
        c.eval Monotone.interpretation α o := by
  refine ⟨rfl, encodedCircuitOfProgram_mapOp_monotone c.program, fun α o ↦ ?_⟩
  change (c.program.mapOp Monotone.toDeMorgan).trace Boolean.interpretation α (c.outputs o) =
    c.program.trace Monotone.interpretation α (c.outputs o)
  cases hw : c.outputs o with
  | input _ => rfl
  | gate u =>
    exact congrFun (Program.eval_mapOp (φ := Monotone.toDeMorgan)
      (I := Monotone.interpretation) (J := Boolean.interpretation) c.program α) u

/-- Append a single `.not` gate negating output `0` of `c : Circuit Boolean.signature n q` to get a
`(q + 1)`-output circuit of size `c.size + 1`. -/
private def addNegOut0 {n q : ℕ} (c : Circuit Boolean.signature n q) (hq : 0 < q) :
    Circuit Boolean.signature n (q + 1) :=
  let prog' := c.program.gate ⟨.not, fun _ ↦ c.outputs ⟨0, hq⟩⟩
  ⟨prog', fun o ↦ if ho : o.val < q then (c.outputs ⟨o.val, ho⟩).castSucc else .gate (Fin.last _)⟩

private theorem addNegOut0_spec {n q : ℕ} (c : Circuit Boolean.signature n q) (hq : 0 < q) :
    (addNegOut0 c hq).size = c.size + 1 ∧
    (∀ (α : BitString n) (o : Fin q),
      (addNegOut0 c hq).eval Boolean.interpretation α o.castSucc =
        c.eval Boolean.interpretation α o) ∧
    (∀ α : BitString n,
      (addNegOut0 c hq).eval Boolean.interpretation α (Fin.last q) =
        !(c.eval Boolean.interpretation α ⟨0, hq⟩)) := by
  refine ⟨rfl, fun α o ↦ ?_, fun α ↦ ?_⟩
  · change (c.program.gate _).trace Boolean.interpretation α ((addNegOut0 c hq).outputs o.castSucc)
      = c.program.trace Boolean.interpretation α (c.outputs o)
    dsimp only [addNegOut0]; simp only [Fin.val_castSucc, o.isLt, ↓reduceDIte]
    cases c.outputs o with
    | input _ => rfl
    | gate u => exact Program.eval_gate_castSucc c.program _ Boolean.interpretation α u
  · change (c.program.gate _).trace Boolean.interpretation α
        ((addNegOut0 c hq).outputs (Fin.last q)) = _
    dsimp only [addNegOut0]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Program.trace, Wire.elim]
    rw [Program.eval_gate_last]
    simp [Line.eval, Boolean.interpretation, Circuit.eval, Program.trace]

/-! ### Figure 2 Dual-Rail Monotone XOR Chain and Lemma 5.2 (`lem:restriction-monotone`) -/

private theorem addMonotoneXorChain {n m g k ℓ : ℕ} (hk : 1 ≤ k)
    (adjRel : BitString n → Fin m → Prop)
    (hdeg : ∀ α : BitString n, (bipartiteNeighbors adjRel α).card ≤ k)
    (c1 : BitString n → Bool) (P : SymProg n m g)
    (hsnd : P.Sound) (hdep : P.DependsOn k) (hmon : P.IsMonotone)
    (posG negG : Fin m → Fin g)
    (hpos : ∀ β α j, (P.inst β).evalGate α (posG j) = β j)
    (hneg : ∀ β α j, (P.inst β).evalGate α (negG j) = !(β j))
    (geG gtG : Fin g)
    (hge : ∀ β α, (P.inst β).evalGate α geG = decide (ℓ ≤ weight α))
    (hgt : ∀ β α, (P.inst β).evalGate α gtG = decide (ℓ + 1 ≤ weight α))
    (hc1W hnc1W : SymWire n m g)
    (hhc1 : ∀ β α, P.evalSymWire β α hc1W = toSlice ℓ c1 α)
    (hhnc1 : ∀ β α, P.evalSymWire β α hnc1W = toSlice ℓ (fun x ↦ !(c1 x)) α)
    (spW snW : Fin m → SymWire n m g)
    (hsp : ∀ β α j, P.evalSymWire β α (spW j) =
      toSlice ℓ (fun x ↦ @decide (adjRel x j) (Classical.propDecidable _)) α)
    (hsn : ∀ β α j, P.evalSymWire β α (snW j) =
      toSlice ℓ (fun x ↦ !(@decide (adjRel x j) (Classical.propDecidable _))) α) :
    ∀ (r : ℕ), r ≤ m →
      ∃ (Q : SymProg n m (g + 12 * r)) (curP curN : Fin (g + 12 * r)),
        Q.Sound ∧ Q.DependsOn k ∧ Q.IsMonotone ∧
        (∀ (t : ℕ) (ht : t < g), Q.wire ⟨t, by omega⟩ = P.wire ⟨t, ht⟩) ∧
        (∀ β α (t : ℕ) (ht : t < g),
          (Q.inst β).evalGate α ⟨t, by omega⟩ = (P.inst β).evalGate α ⟨t, ht⟩) ∧
        (∀ β α, (Q.inst β).evalGate α curP =
          toSlice ℓ (fun x ↦ if c1 x then false
            else subsetParity (prefixNeighbors adjRel x r) β) α) ∧
        (∀ β α, (Q.inst β).evalGate α curN =
          toSlice ℓ (fun x ↦ if c1 x then true
            else !(subsetParity (prefixNeighbors adjRel x r) β)) α) ∧
        Q.freeCount = P.freeCount +
          6 * ∑ α ∈ Finset.univ.filter (fun α : BitString n ↦ weight α = ℓ ∧ c1 α = false),
            (prefixNeighbors adjRel α r).card := by
  classical
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨P, gtG, geG, hsnd, hdep, hmon, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      fun β α ↦ ?_, fun β α ↦ ?_, by simp⟩
    · rw [hgt β α]; rcases lt_trichotomy (weight α) ℓ with h | h | h
      · simp [fun g ↦ toSlice_of_weight_lt g h, show ¬ (ℓ + 1 ≤ weight α) by omega]
      · simp [h]
      · simp [fun g ↦ toSlice_of_weight_gt g h, show ℓ + 1 ≤ weight α by omega]
    · rw [hge β α]; rcases lt_trichotomy (weight α) ℓ with h | h | h
      · simp [fun g ↦ toSlice_of_weight_lt g h, show ¬ (ℓ ≤ weight α) by omega]
      · simp [h]
      · simp [fun g ↦ toSlice_of_weight_gt g h, show ℓ ≤ weight α by omega]
  | succ r ih =>
    intro hr
    obtain ⟨Q₀, curP, curN, hs₀, hd₀, hm₀, hw₀, he₀, hP₀, hN₀, hf₀⟩ := ih (by omega)
    let jr : Fin m := ⟨r, hr⟩
    let act (α : BitString n) : Bool := decide (weight α = ℓ) && !(c1 α) && decide (adjRel α jr)
    have hliftW : ∀ {g' : ℕ} (R : SymProg n m g') (hgg : g ≤ g'),
        (∀ β α (t : ℕ) (ht : t < g),
          (R.inst β).evalGate α ⟨t, lt_of_lt_of_le ht hgg⟩ = (P.inst β).evalGate α ⟨t, ht⟩) →
        ∀ β α (w : SymWire n m g), R.evalSymWire β α (w.castLE hgg) = P.evalSymWire β α w :=
      fun R hgg hR β α w ↦ by
        cases w with
        | const _ => rfl | param _ _ => rfl | input _ => rfl | gate u => exact hR β α u.val u.isLt
    -- Helper: lift a single monotone gate with invariant packaging
    -- Gates 1–6: `spos`, `sneg`, `qpos`, `ppos`, `qneg`, `pneg` (all 0 `.free` vars)
    let sposVal (α : BitString n) : Bool := toSlice ℓ (fun x ↦ decide (adjRel x jr) && !(c1 x)) α
    let snegVal (α : BitString n) : Bool := toSlice ℓ (fun x ↦ !(decide (adjRel x jr) && !(c1 x))) α
    have hspos_eq : ∀ α, (toSlice ℓ (fun x ↦ decide (adjRel x jr)) α &&
        toSlice ℓ (fun x ↦ !(c1 x)) α) = sposVal α := fun α ↦ by
      rcases lt_trichotomy (weight α) ℓ with h | h | h
      · simp [sposVal, fun g ↦ toSlice_of_weight_lt g h]
      · simp [sposVal, fun g ↦ toSlice_of_weight_eq g h]
      · simp [sposVal, fun g ↦ toSlice_of_weight_gt g h]
    have hsneg_eq : ∀ α, (toSlice ℓ (fun x ↦ !(decide (adjRel x jr))) α ||
        toSlice ℓ c1 α) = snegVal α := fun α ↦ by
      rcases lt_trichotomy (weight α) ℓ with h | h | h
      · simp [snegVal, fun g ↦ toSlice_of_weight_lt g h]
      · simp [snegVal, fun g ↦ toSlice_of_weight_eq g h, Bool.not_and]
      · simp [snegVal, fun g ↦ toSlice_of_weight_gt g h]
    -- Gate 1: `spos = AND(spW jr, hnc1W)`
    let Q₁ := Q₀.snoc .and ((spW jr).castLE (by omega)) (hnc1W.castLE (by omega))
      fun α ↦ .const (sposVal α)
    have hv₁ : ∀ β α, EncGateOp.and.eval (Q₀.evalSymWire β α ((spW jr).castLE (by omega)))
        (Q₀.evalSymWire β α (hnc1W.castLE (by omega))) = sposVal α := fun β α ↦ by
      simp [EncGateOp.eval_eq_match, hliftW Q₀ (by omega) he₀, hsp, hhnc1, hspos_eq]
    have hi₁ := Q₀.snoc_invariants .and ((spW jr).castLE (by omega)) (hnc1W.castLE (by omega))
      (fun α ↦ .const (sposVal α)) hs₀ hd₀ hv₁
      (fun α ↦ ⟨∅, Nat.zero_le k, fun β₁ β₂ _ ↦ (hv₁ β₁ α).trans (hv₁ β₂ α).symm⟩)
    have he₁ : ∀ β α (t : ℕ) (ht : t < g),
        (Q₁.inst β).evalGate α ⟨t, by omega⟩ = (P.inst β).evalGate α ⟨t, ht⟩ := fun β α t ht ↦
      (Q₀.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (he₀ β α t ht)
    -- Gate 2: `sneg = OR(snW jr, hc1W)`
    let Q₂ := Q₁.snoc .or ((snW jr).castLE (by omega)) (hc1W.castLE (by omega))
      fun α ↦ .const (snegVal α)
    have hv₂ : ∀ β α, EncGateOp.or.eval (Q₁.evalSymWire β α ((snW jr).castLE (by omega)))
        (Q₁.evalSymWire β α (hc1W.castLE (by omega))) = snegVal α := fun β α ↦ by
      simp [EncGateOp.eval_eq_match, hliftW Q₁ (by omega) he₁, hsn, hhc1, hsneg_eq]
    have hi₂ := Q₁.snoc_invariants .or ((snW jr).castLE (by omega)) (hc1W.castLE (by omega))
      (fun α ↦ .const (snegVal α)) hi₁.1 hi₁.2.1 hv₂
      (fun α ↦ ⟨∅, Nat.zero_le k, fun β₁ β₂ _ ↦ (hv₂ β₁ α).trans (hv₂ β₂ α).symm⟩)
    have he₂ : ∀ β α (t : ℕ) (ht : t < g),
        (Q₂.inst β).evalGate α ⟨t, by omega⟩ = (P.inst β).evalGate α ⟨t, ht⟩ := fun β α t ht ↦
      (Q₁.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (he₁ β α t ht)
    -- Gate 3: `qpos = AND(spos, posG jr)` (`sposVal α && β jr`)
    let Q₃ := Q₂.snoc .and (.gate ⟨g + 12 * r, by omega⟩) (.gate ⟨(posG jr).val, by omega⟩)
      fun α ↦ if sposVal α then .param jr false else .const false
    have hv₃ : ∀ β α, EncGateOp.and.eval (Q₂.evalSymWire β α (.gate ⟨g + 12 * r, by omega⟩))
        (Q₂.evalSymWire β α (.gate ⟨(posG jr).val, by omega⟩)) = (sposVal α && β jr) :=
      fun β α ↦ by
        rw [EncGateOp.eval_eq_match]; dsimp only [SymProg.evalSymWire_eq_match]
        rw [he₂ β α (posG jr).val (posG jr).isLt, hpos]
        congr 1
        dsimp only [Q₂, Q₁]
        exact (Q₁.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
          ((Q₀.snoc_evalGate_last _ _ _ _ β α).trans (hv₁ β α))
    have hi₃ := Q₂.snoc_invariants .and (.gate ⟨g + 12 * r, by omega⟩)
      (.gate ⟨(posG jr).val, by omega⟩)
      (fun α ↦ if sposVal α then .param jr false else .const false) hi₂.1 hi₂.2.1
      (fun β α ↦ by cases hs : sposVal α <;> simp [hv₃, hs])
      (fun α ↦ ⟨{jr}, by simpa using hk, fun β₁ β₂ hβ ↦ by
        simp [hv₃, hβ jr (Finset.mem_singleton_self jr)]⟩)
    have he₃ : ∀ β α (t : ℕ) (ht : t < g),
        (Q₃.inst β).evalGate α ⟨t, by omega⟩ = (P.inst β).evalGate α ⟨t, ht⟩ := fun β α t ht ↦
      (Q₂.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (he₂ β α t ht)
    -- Gate 4: `ppos = OR(qpos, gtG)` (`toSlice ℓ (fun x ↦ act x && β jr) α`)
    let pposVal (β : Fin m → Bool) (α : BitString n) : Bool :=
      toSlice ℓ (fun x ↦ act x && β jr) α
    let Q₄ := Q₃.snoc .or (.gate (Fin.last _)) (.gate ⟨gtG.val, by omega⟩)
      fun α ↦ if ℓ < weight α then .const true else if act α then .param jr false else .const false
    have hv₄ : ∀ β α, EncGateOp.or.eval (Q₃.evalSymWire β α (.gate (Fin.last _)))
        (Q₃.evalSymWire β α (.gate ⟨gtG.val, by omega⟩)) = pposVal β α := fun β α ↦ by
      rw [EncGateOp.eval_eq_match]; dsimp only [SymProg.evalSymWire_eq_match, Q₃, pposVal]
      rw [Q₂.snoc_evalGate_last, hv₃, he₃ β α gtG.val gtG.isLt, hgt]
      rcases lt_trichotomy (weight α) ℓ with h | h | h
      · simp [sposVal, toSlice_of_weight_lt _ h, show ¬ (ℓ + 1 ≤ weight α) by omega]
      · simp [sposVal, act, h, Bool.and_comm]
      · simp [sposVal, toSlice_of_weight_gt _ h, show ℓ + 1 ≤ weight α by omega]
    have hi₄ := Q₃.snoc_invariants .or (.gate (Fin.last _)) (.gate ⟨gtG.val, by omega⟩)
      (fun α ↦ if ℓ < weight α then .const true
        else if act α then .param jr false else .const false) hi₃.1 hi₃.2.1
      (fun β α ↦ by
        rw [hv₄]
        rcases lt_trichotomy (weight α) ℓ with h | h | h
        · have ha : act α = false := by simp [act, h.ne]
          simp [show ¬ (ℓ < weight α) by omega, ha, pposVal, toSlice_of_weight_lt _ h]
        · simp only [h, lt_self_iff_false, ↓reduceIte, pposVal, toSlice_of_weight_eq _ h]
          cases act α <;> simp
        · simp [h, pposVal, toSlice_of_weight_gt _ h])
      (fun α ↦ ⟨{jr}, by simpa using hk, fun β₁ β₂ hβ ↦ by
        simp [hv₄, pposVal, hβ jr (Finset.mem_singleton_self jr)]⟩)
    have he₄ : ∀ β α (t : ℕ) (ht : t < g),
        (Q₄.inst β).evalGate α ⟨t, by omega⟩ = (P.inst β).evalGate α ⟨t, ht⟩ := fun β α t ht ↦
      (Q₃.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (he₃ β α t ht)
    -- Gate 5: `qneg = OR(sneg, negG jr)` (`snegVal α || !β jr`)
    let Q₅ := Q₄.snoc .or (.gate ⟨g + 12 * r + 1, by omega⟩) (.gate ⟨(negG jr).val, by omega⟩)
      fun α ↦ if snegVal α then .const true else .param jr true
    have hv₅ : ∀ β α, EncGateOp.or.eval (Q₄.evalSymWire β α (.gate ⟨g + 12 * r + 1, by omega⟩))
        (Q₄.evalSymWire β α (.gate ⟨(negG jr).val, by omega⟩)) = (snegVal α || !(β jr)) :=
      fun β α ↦ by
        rw [EncGateOp.eval_eq_match]; dsimp only [SymProg.evalSymWire_eq_match]
        rw [he₄ β α (negG jr).val (negG jr).isLt, hneg]
        congr 1
        dsimp only [Q₄, Q₃, Q₂]
        exact (Q₃.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
          ((Q₂.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
          ((Q₁.snoc_evalGate_last _ _ _ _ β α).trans (hv₂ β α)))
    have hi₅ := Q₄.snoc_invariants .or (.gate ⟨g + 12 * r + 1, by omega⟩)
      (.gate ⟨(negG jr).val, by omega⟩)
      (fun α ↦ if snegVal α then .const true else .param jr true) hi₄.1 hi₄.2.1
      (fun β α ↦ by cases hs : snegVal α <;> simp [hv₅, hs])
      (fun α ↦ ⟨{jr}, by simpa using hk, fun β₁ β₂ hβ ↦ by
        simp [hv₅, hβ jr (Finset.mem_singleton_self jr)]⟩)
    have he₅ : ∀ β α (t : ℕ) (ht : t < g),
        (Q₅.inst β).evalGate α ⟨t, by omega⟩ = (P.inst β).evalGate α ⟨t, ht⟩ := fun β α t ht ↦
      (Q₄.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (he₄ β α t ht)
    -- Gate 6: `pneg = AND(qneg, geG)` (`toSlice ℓ (fun x ↦ !(act x && β jr)) α`)
    let pnegVal (β : Fin m → Bool) (α : BitString n) : Bool :=
      toSlice ℓ (fun x ↦ !(act x && β jr)) α
    let Q₆ := Q₅.snoc .and (.gate (Fin.last _)) (.gate ⟨geG.val, by omega⟩)
      fun α ↦ if weight α < ℓ then .const false else if act α then .param jr true else .const true
    have hv₆ : ∀ β α, EncGateOp.and.eval (Q₅.evalSymWire β α (.gate (Fin.last _)))
        (Q₅.evalSymWire β α (.gate ⟨geG.val, by omega⟩)) = pnegVal β α := fun β α ↦ by
      rw [EncGateOp.eval_eq_match]; dsimp only [SymProg.evalSymWire_eq_match, Q₅, pnegVal]
      rw [Q₄.snoc_evalGate_last, hv₅, he₅ β α geG.val geG.isLt, hge]
      rcases lt_trichotomy (weight α) ℓ with h | h | h
      · simp [snegVal, toSlice_of_weight_lt _ h, show ¬ (ℓ ≤ weight α) by omega]
      · simp only [snegVal, toSlice_of_weight_eq _ h, act, h, decide_true, Bool.true_and,
          le_refl, Bool.and_true]
        cases c1 α <;> cases decide (adjRel α jr) <;> cases β jr <;> rfl
      · simp [snegVal, toSlice_of_weight_gt _ h, show ℓ ≤ weight α by omega]
    have hi₆ := Q₅.snoc_invariants .and (.gate (Fin.last _)) (.gate ⟨geG.val, by omega⟩)
      (fun α ↦ if weight α < ℓ then .const false else if act α then .param jr true else .const true)
      hi₅.1 hi₅.2.1
      (fun β α ↦ by
        rw [hv₆]
        rcases lt_trichotomy (weight α) ℓ with h | h | h
        · simp [h, pnegVal, toSlice_of_weight_lt _ h]
        · simp only [h, lt_self_iff_false, ↓reduceIte, pnegVal, toSlice_of_weight_eq _ h]
          cases act α <;> simp
        · have ha : act α = false := by simp [act, h.ne']
          simp [show ¬ (weight α < ℓ) by omega, ha, pnegVal, toSlice_of_weight_gt _ h])
      (fun α ↦ ⟨{jr}, by simpa using hk, fun β₁ β₂ hβ ↦ by
        simp [hv₆, pnegVal, hβ jr (Finset.mem_singleton_self jr)]⟩)
    -- Common 4-tuple dependency on `bipartiteNeighbors adjRel α` for gates 7–12
    have h4dep : ∀ α (β₁ β₂ : Fin m → Bool),
        (∀ i ∈ bipartiteNeighbors adjRel α, β₁ i = β₂ i) →
        (Q₀.inst β₁).evalGate α curP = (Q₀.inst β₂).evalGate α curP ∧
        (Q₀.inst β₁).evalGate α curN = (Q₀.inst β₂).evalGate α curN ∧
        pposVal β₁ α = pposVal β₂ α ∧ pnegVal β₁ α = pnegVal β₂ α := fun α β₁ β₂ hβ ↦ by
      have hpar : subsetParity (prefixNeighbors adjRel α r) β₁ =
          subsetParity (prefixNeighbors adjRel α r) β₂ :=
        subsetParity_congr _ fun i hi ↦ hβ i (prefixNeighbors_subset adjRel α r hi)
      have hact_β : (act α && β₁ jr) = (act α && β₂ jr) := by
        by_cases ha : adjRel α jr
        · rw [hβ jr (by simp [mem_bipartiteNeighbors, ha])]
        · simp [act, ha]
      rcases lt_trichotomy (weight α) ℓ with h | h | h
      · simp [hP₀, hN₀, pposVal, pnegVal, fun g ↦ toSlice_of_weight_lt g h]
      · refine ⟨by simp [hP₀, toSlice_of_weight_eq _ h, hpar],
          by simp [hN₀, toSlice_of_weight_eq _ h, hpar],
          by simp [pposVal, toSlice_of_weight_eq _ h, hact_β],
          by simp only [pnegVal, toSlice_of_weight_eq _ h, hact_β]⟩
      · simp [hP₀, hN₀, pposVal, pnegVal, fun g ↦ toSlice_of_weight_gt g h]
    have hcurP₆ : ∀ β α, (Q₆.inst β).evalGate α ⟨curP.val, by omega⟩ =
        (Q₀.inst β).evalGate α curP := fun β α ↦
      (Q₅.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₄.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₃.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₂.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₁.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        (Q₀.snoc_evalGate_lt _ _ _ _ β α curP.isLt)))))
    have hcurN₆ : ∀ β α, (Q₆.inst β).evalGate α ⟨curN.val, by omega⟩ =
        (Q₀.inst β).evalGate α curN := fun β α ↦
      (Q₅.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₄.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₃.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₂.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₁.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        (Q₀.snoc_evalGate_lt _ _ _ _ β α curN.isLt)))))
    have hppos₆ : ∀ β α, (Q₆.inst β).evalGate α ⟨g + 12 * r + 3, by omega⟩ = pposVal β α :=
      fun β α ↦ (Q₅.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₄.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₃.snoc_evalGate_last _ _ _ _ β α).trans (hv₄ β α)))
    have hpneg₆ : ∀ β α, (Q₆.inst β).evalGate α ⟨g + 12 * r + 5, by omega⟩ = pnegVal β α :=
      fun β α ↦ (Q₅.snoc_evalGate_last _ _ _ _ β α).trans (hv₆ β α)
    have hno_act_vals : ∀ β α, act α = false →
        ((Q₀.inst β).evalGate α curP && pnegVal β α) = (Q₀.inst β).evalGate α curP ∧
        ((Q₀.inst β).evalGate α curN && pposVal β α) = decide (ℓ < weight α) ∧
        ((Q₀.inst β).evalGate α curP && pposVal β α) = decide (ℓ < weight α) ∧
        ((Q₀.inst β).evalGate α curN && pnegVal β α) = (Q₀.inst β).evalGate α curN :=
      fun β α ha ↦ by
        rcases lt_trichotomy (weight α) ℓ with h | h | h
        · simp [hP₀, hN₀, pposVal, pnegVal, fun g ↦ toSlice_of_weight_lt g h,
            show ¬ (ℓ < weight α) by omega]
        · simp [hP₀, hN₀, pposVal, pnegVal, ha, h]
        · simp [hP₀, hN₀, pposVal, pnegVal, fun g ↦ toSlice_of_weight_gt g h, h]
    -- Gate 7: `gA = AND(curP, pneg)`
    let Q₇ := Q₆.snoc .and (.gate ⟨curP.val, by omega⟩) (.gate ⟨g + 12 * r + 5, by omega⟩)
      fun α ↦ if act α then .free else .copy ⟨curP.val, by omega⟩
    have hi₇ := Q₆.snoc_invariants .and (.gate ⟨curP.val, by omega⟩)
      (.gate ⟨g + 12 * r + 5, by omega⟩)
      (fun α ↦ if act α then .free else .copy ⟨curP.val, by omega⟩) hi₆.1 hi₆.2.1
      (fun β α ↦ by
        cases ha : act α
        · simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurP₆, hpneg₆,
          (hno_act_vals β α ha).1]
        · trivial)
      (fun α ↦ ⟨bipartiteNeighbors adjRel α, hdeg α, fun β₁ β₂ hβ ↦ by
        obtain ⟨h1, -, -, h4⟩ := h4dep α β₁ β₂ hβ
        simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurP₆, hpneg₆, h1, h4]⟩)
    -- Gate 8: `gB = AND(curN, ppos)`
    let Q₈ := Q₇.snoc .and (.gate ⟨curN.val, by omega⟩) (.gate ⟨g + 12 * r + 3, by omega⟩)
      fun α ↦ if act α then .free else .const (decide (ℓ < weight α))
    have hcurN₇ : ∀ β α, (Q₇.inst β).evalGate α ⟨curN.val, by omega⟩ =
        (Q₀.inst β).evalGate α curN := fun β α ↦
      (Q₆.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (hcurN₆ β α)
    have hppos₇ : ∀ β α, (Q₇.inst β).evalGate α ⟨g + 12 * r + 3, by omega⟩ = pposVal β α :=
      fun β α ↦ (Q₆.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (hppos₆ β α)
    have hi₈ := Q₇.snoc_invariants .and (.gate ⟨curN.val, by omega⟩)
      (.gate ⟨g + 12 * r + 3, by omega⟩)
      (fun α ↦ if act α then .free else .const (decide (ℓ < weight α))) hi₇.1 hi₇.2.1
      (fun β α ↦ by
        cases ha : act α
        · simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurN₇, hppos₇,
          (hno_act_vals β α ha).2.1]
        · trivial)
      (fun α ↦ ⟨bipartiteNeighbors adjRel α, hdeg α, fun β₁ β₂ hβ ↦ by
        obtain ⟨-, h2, h3, -⟩ := h4dep α β₁ β₂ hβ
        simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurN₇, hppos₇, h2, h3]⟩)
    -- Gate 9: `nextP = OR(gA, gB)`
    let Q₉ := Q₈.snoc .or (.gate ⟨g + 12 * r + 6, by omega⟩) (.gate (Fin.last _))
      fun α ↦ if act α then .free else .copy ⟨curP.val, by omega⟩
    have hgA₈ : ∀ β α, (Q₈.inst β).evalGate α ⟨g + 12 * r + 6, by omega⟩ =
        ((Q₀.inst β).evalGate α curP && pnegVal β α) := fun β α ↦
      (Q₇.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₆.snoc_evalGate_last _ _ _ _ β α).trans
          (by simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurP₆, hpneg₆]))
    have hgB₈ : ∀ β α, (Q₈.inst β).evalGate α (Fin.last _) =
        ((Q₀.inst β).evalGate α curN && pposVal β α) := fun β α ↦
      (Q₇.snoc_evalGate_last _ _ _ _ β α).trans
        (by simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurN₇, hppos₇])
    have hcurP₈ : ∀ β α, (Q₈.inst β).evalGate α ⟨curP.val, by omega⟩ =
        (Q₀.inst β).evalGate α curP := fun β α ↦
      (Q₇.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₆.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (hcurP₆ β α))
    have hi₉ := Q₈.snoc_invariants .or (.gate ⟨g + 12 * r + 6, by omega⟩) (.gate (Fin.last _))
      (fun α ↦ if act α then .free else .copy ⟨curP.val, by omega⟩) hi₈.1 hi₈.2.1
      (fun β α ↦ by
        cases ha : act α
        · obtain ⟨e1, e2, -, -⟩ := hno_act_vals β α ha
          simp only [Bool.false_eq_true, ↓reduceIte, EncGateOp.eval_eq_match,
            SymProg.evalSymWire_eq_match,
            hgA₈, hgB₈, hcurP₈, e1, e2]
          rcases lt_trichotomy (weight α) ℓ with h | h | h
          · simp [show ¬ (ℓ < weight α) by omega]
          · simp [h]
          · simp [h, hP₀, toSlice_of_weight_gt _ h]
        · trivial)
      (fun α ↦ ⟨bipartiteNeighbors adjRel α, hdeg α, fun β₁ β₂ hβ ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := h4dep α β₁ β₂ hβ
        simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hgA₈, hgB₈, h1, h2, h3, h4]⟩)
    -- Gate 10: `gC = AND(curP, ppos)`
    let Q₁₀ := Q₉.snoc .and (.gate ⟨curP.val, by omega⟩) (.gate ⟨g + 12 * r + 3, by omega⟩)
      fun α ↦ if act α then .free else .const (decide (ℓ < weight α))
    have hcurP₉ : ∀ β α, (Q₉.inst β).evalGate α ⟨curP.val, by omega⟩ =
        (Q₀.inst β).evalGate α curP := fun β α ↦
      (Q₈.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (hcurP₈ β α)
    have hppos₉ : ∀ β α, (Q₉.inst β).evalGate α ⟨g + 12 * r + 3, by omega⟩ = pposVal β α :=
      fun β α ↦ (Q₈.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₇.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (hppos₇ β α))
    have hi₁₀ := Q₉.snoc_invariants .and (.gate ⟨curP.val, by omega⟩)
      (.gate ⟨g + 12 * r + 3, by omega⟩)
      (fun α ↦ if act α then .free else .const (decide (ℓ < weight α))) hi₉.1 hi₉.2.1
      (fun β α ↦ by
        cases ha : act α
        · simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurP₉, hppos₉,
          (hno_act_vals β α ha).2.2.1]
        · trivial)
      (fun α ↦ ⟨bipartiteNeighbors adjRel α, hdeg α, fun β₁ β₂ hβ ↦ by
        obtain ⟨h1, -, h3, -⟩ := h4dep α β₁ β₂ hβ
        simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurP₉, hppos₉, h1, h3]⟩)
    -- Gate 11: `gD = AND(curN, pneg)`
    let Q₁₁ := Q₁₀.snoc .and (.gate ⟨curN.val, by omega⟩) (.gate ⟨g + 12 * r + 5, by omega⟩)
      fun α ↦ if act α then .free else .copy ⟨curN.val, by omega⟩
    have hcurN₁₀ : ∀ β α, (Q₁₀.inst β).evalGate α ⟨curN.val, by omega⟩ =
        (Q₀.inst β).evalGate α curN := fun β α ↦
      (Q₉.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₈.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₇.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (hcurN₇ β α)))
    have hpneg₁₀ : ∀ β α, (Q₁₀.inst β).evalGate α ⟨g + 12 * r + 5, by omega⟩ = pnegVal β α :=
      fun β α ↦ (Q₉.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₈.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₇.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₆.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (hpneg₆ β α))))
    have hi₁₁ := Q₁₀.snoc_invariants .and (.gate ⟨curN.val, by omega⟩)
      (.gate ⟨g + 12 * r + 5, by omega⟩)
      (fun α ↦ if act α then .free else .copy ⟨curN.val, by omega⟩) hi₁₀.1 hi₁₀.2.1
      (fun β α ↦ by
        cases ha : act α
        · simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurN₁₀, hpneg₁₀,
          (hno_act_vals β α ha).2.2.2]
        · trivial)
      (fun α ↦ ⟨bipartiteNeighbors adjRel α, hdeg α, fun β₁ β₂ hβ ↦ by
        obtain ⟨-, h2, -, h4⟩ := h4dep α β₁ β₂ hβ
        simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurN₁₀, hpneg₁₀, h2, h4]⟩)
    -- Gate 12: `nextN = OR(gC, gD)`
    let Q₁₂ := Q₁₁.snoc .or (.gate ⟨g + 12 * r + 9, by omega⟩) (.gate (Fin.last _))
      fun α ↦ if act α then .free else .copy ⟨curN.val, by omega⟩
    have hgC₁₁ : ∀ β α, (Q₁₁.inst β).evalGate α ⟨g + 12 * r + 9, by omega⟩ =
        ((Q₀.inst β).evalGate α curP && pposVal β α) := fun β α ↦
      (Q₁₀.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₉.snoc_evalGate_last _ _ _ _ β α).trans
          (by simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurP₉, hppos₉]))
    have hgD₁₁ : ∀ β α, (Q₁₁.inst β).evalGate α (Fin.last _) =
        ((Q₀.inst β).evalGate α curN && pnegVal β α) := fun β α ↦
      (Q₁₀.snoc_evalGate_last _ _ _ _ β α).trans
        (by simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcurN₁₀, hpneg₁₀])
    have hcurN₁₁ : ∀ β α, (Q₁₁.inst β).evalGate α ⟨curN.val, by omega⟩ =
        (Q₀.inst β).evalGate α curN := fun β α ↦
      (Q₁₀.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (hcurN₁₀ β α)
    have hi₁₂ := Q₁₁.snoc_invariants .or (.gate ⟨g + 12 * r + 9, by omega⟩) (.gate (Fin.last _))
      (fun α ↦ if act α then .free else .copy ⟨curN.val, by omega⟩) hi₁₁.1 hi₁₁.2.1
      (fun β α ↦ by
        cases ha : act α
        · obtain ⟨-, -, e3, e4⟩ := hno_act_vals β α ha
          simp only [Bool.false_eq_true, ↓reduceIte, EncGateOp.eval_eq_match,
            SymProg.evalSymWire_eq_match,
            hgC₁₁, hgD₁₁, hcurN₁₁, e3, e4]
          rcases lt_trichotomy (weight α) ℓ with h | h | h
          · simp [show ¬ (ℓ < weight α) by omega]
          · simp [h]
          · simp [h, hN₀, toSlice_of_weight_gt _ h]
        · trivial)
      (fun α ↦ ⟨bipartiteNeighbors adjRel α, hdeg α, fun β₁ β₂ hβ ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := h4dep α β₁ β₂ hβ
        simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hgC₁₁, hgD₁₁, h1, h2, h3, h4]⟩)
    have hm₁₂ : Q₁₂.IsMonotone :=
      hi₁₂.2.2.1 (hi₁₁.2.2.1 (hi₁₀.2.2.1 (hi₉.2.2.1 (hi₈.2.2.1 (hi₇.2.2.1
        (hi₆.2.2.1 (hi₅.2.2.1 (hi₄.2.2.1 (hi₃.2.2.1 (hi₂.2.2.1 (hi₁.2.2.1 hm₀
          (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
        (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
    have hxorP : ∀ a b : Bool, ((a && !b) || (!a && b)) = xor a b := by decide
    have hxorN : ∀ a b : Bool, ((a && b) || (!a && !b)) = !(xor a b) := by decide
    have hlen : g + 12 * r + 12 = g + 12 * (r + 1) := by ring
    refine ⟨hlen ▸ Q₁₂, ⟨g + 12 * r + 8, by omega⟩, ⟨g + 12 * r + 11, by omega⟩, ?_⟩
    cases hlen
    refine ⟨hi₁₂.1, hi₁₂.2.1, hm₁₂, fun t ht ↦ ?_, fun β α t ht ↦ ?_,
      fun β α ↦ ?_, fun β α ↦ ?_, ?_⟩
    · have hws : ∀ {g' : ℕ} (R : SymProg n m g') (op : EncGateOp) (w1 w2 : SymWire n m g')
          (sp : BitString n → SymOutSpec m g') (t : ℕ) (ht : t < g'),
          (R.snoc op w1 w2 sp).wire ⟨t, Nat.lt_succ_of_lt ht⟩ = R.wire ⟨t, ht⟩ :=
        fun _ _ _ _ _ _ ht ↦ by simp [SymProg.snoc_wire_eq_dite, ht]
      exact (hws Q₁₁ _ _ _ _ t (by omega)).trans ((hws Q₁₀ _ _ _ _ t (by omega)).trans
        ((hws Q₉ _ _ _ _ t (by omega)).trans ((hws Q₈ _ _ _ _ t (by omega)).trans
        ((hws Q₇ _ _ _ _ t (by omega)).trans ((hws Q₆ _ _ _ _ t (by omega)).trans
        ((hws Q₅ _ _ _ _ t (by omega)).trans ((hws Q₄ _ _ _ _ t (by omega)).trans
        ((hws Q₃ _ _ _ _ t (by omega)).trans ((hws Q₂ _ _ _ _ t (by omega)).trans
        ((hws Q₁ _ _ _ _ t (by omega)).trans
        ((hws Q₀ _ _ _ _ t (by omega)).trans (hw₀ t ht))))))))))))
    · exact (Q₁₁.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₁₀.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₉.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₈.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₇.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₆.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₅.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (he₅ β α t ht)))))))
    · have h9 : (Q₁₂.inst β).evalGate α ⟨g + 12 * r + 8, by omega⟩ =
          (((Q₀.inst β).evalGate α curP && pnegVal β α) ||
           ((Q₀.inst β).evalGate α curN && pposVal β α)) :=
        (Q₁₁.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
          ((Q₁₀.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
          ((Q₉.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
          ((Q₈.snoc_evalGate_last _ _ _ _ β α).trans
            (by simp only [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hgA₈, hgB₈]))))
      rw [h9]
      rcases lt_trichotomy (weight α) ℓ with h | h | h
      · simp [hP₀, hN₀, pposVal, pnegVal, fun g ↦ toSlice_of_weight_lt g h]
      · simp only [hP₀, hN₀, pposVal, pnegVal, fun g ↦ toSlice_of_weight_eq g h, act, h,
          decide_true, Bool.true_and, prefixNeighbors_succ adjRel α hr]
        cases hc : c1 α <;> cases hd : decide (adjRel α jr) <;>
          simp [jr, hxorP, subsetParity_insert (not_mem_prefixNeighbors_self adjRel α hr)]
      · simp [hP₀, hN₀, pposVal, pnegVal, fun g ↦ toSlice_of_weight_gt g h]
    · have h12 : (Q₁₂.inst β).evalGate α ⟨g + 12 * r + 11, by omega⟩ =
          (((Q₀.inst β).evalGate α curP && pposVal β α) ||
           ((Q₀.inst β).evalGate α curN && pnegVal β α)) :=
        (Q₁₁.snoc_evalGate_last _ _ _ _ β α).trans
          (by simp only [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hgC₁₁, hgD₁₁])
      rw [h12]
      rcases lt_trichotomy (weight α) ℓ with h | h | h
      · simp [hP₀, hN₀, pposVal, pnegVal, fun g ↦ toSlice_of_weight_lt g h]
      · simp only [hP₀, hN₀, pposVal, pnegVal, fun g ↦ toSlice_of_weight_eq g h, act, h,
          decide_true, Bool.true_and, prefixNeighbors_succ adjRel α hr]
        cases hc : c1 α <;> cases hd : decide (adjRel α jr) <;>
          simp [jr, hxorN, subsetParity_insert (not_mem_prefixNeighbors_self adjRel α hr)]
      · simp [hP₀, hN₀, pposVal, pnegVal, fun g ↦ toSlice_of_weight_gt g h]
    · have h0fr : ∀ {g' : ℕ} (sp : BitString n → SymOutSpec m g'),
          (∀ α, (sp α).isFree = false) →
          (Finset.univ.filter fun α : BitString n ↦
            (sp α).isFree = true).card = 0 := fun sp h ↦ by
        rw [Finset.card_eq_zero]; ext α; simp [h α]
      have h1fr : ∀ {g' : ℕ} (sp : BitString n → SymOutSpec m g'),
          (∀ α, (sp α).isFree = false) →
          (Finset.univ.filter fun α : BitString n ↦
            (if act α then SymOutSpec.free else sp α).isFree = true).card =
          (Finset.univ.filter fun α : BitString n ↦ act α = true).card := fun sp h ↦ by
        congr 1; ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases ha : act α
        · simp [h α]
        · rfl
      have hf6 : Q₆.freeCount = Q₀.freeCount := by
        rw [hi₆.2.2.2, h0fr _ (fun α ↦ by repeat' split_ifs <;> rfl),
            hi₅.2.2.2, h0fr _ (fun α ↦ by split_ifs <;> rfl),
            hi₄.2.2.2, h0fr _ (fun α ↦ by repeat' split_ifs <;> rfl),
            hi₃.2.2.2, h0fr _ (fun α ↦ by split_ifs <;> rfl),
            hi₂.2.2.2, h0fr _ (fun _ ↦ rfl),
            hi₁.2.2.2, h0fr _ (fun _ ↦ rfl)]
        simp
      have hact_sum : (Finset.univ.filter fun α : BitString n ↦ act α = true).card =
          ∑ α ∈ Finset.univ.filter (fun α : BitString n ↦ weight α = ℓ ∧ c1 α = false),
            if decide (adjRel α jr) then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext α
        simp [act, Bool.and_eq_true]
      have hcard_step : ∀ α : BitString n, (prefixNeighbors adjRel α (r + 1)).card =
          (prefixNeighbors adjRel α r).card + (if decide (adjRel α jr) then 1 else 0) := fun α ↦ by
        rw [prefixNeighbors_succ adjRel α hr]
        split_ifs
        · rw [Finset.card_insert_of_notMem (not_mem_prefixNeighbors_self adjRel α hr)]
        · simp
      simp_rw [hcard_step, Finset.sum_add_distrib]
      rw [hi₁₂.2.2.2, h1fr _ (fun _ ↦ rfl), hi₁₁.2.2.2, h1fr _ (fun _ ↦ rfl), hi₁₀.2.2.2,
          h1fr _ (fun _ ↦ rfl), hi₉.2.2.2, h1fr _ (fun _ ↦ rfl), hi₈.2.2.2, h1fr _ (fun _ ↦ rfl),
          hi₇.2.2.2, h1fr _ (fun _ ↦ rfl), hf6, hf₀, hact_sum]; ring

private theorem exists_monotone_prefix_prog {n m k ℓ t s : ℕ} (hk : 1 ≤ k)
    {f : BitString n → Bool} (H : MonotoneSliceHeuristicCircuit ℓ (s / 10) t f) :
    ∃ (g₇ : ℕ) (P₇ : SymProg n m g₇)
      (posG negG : Fin m → Fin g₇) (geG gtG : Fin g₇) (hmW : Fin 3 → SymWire n m g₇),
      g₇ ≤ 2 * (s / 10) + 2 * m + 10 * n ^ 2 + 6 * n + 20 ∧
      P₇.Sound ∧ P₇.DependsOn k ∧ P₇.IsMonotone ∧ P₇.freeCount = 0 ∧
      (∀ j : Fin m, (posG j).val = j.val ∧ P₇.wire (posG j) true = .param j false) ∧
      (∀ β α j, (P₇.inst β).evalGate α (posG j) = β j) ∧
      (∀ β α j, (P₇.inst β).evalGate α (negG j) = !(β j)) ∧
      (∀ β α, (P₇.inst β).evalGate α geG = decide (ℓ ≤ weight α)) ∧
      (∀ β α, (P₇.inst β).evalGate α gtG = decide (ℓ + 1 ≤ weight α)) ∧
      (∀ β α, P₇.evalSymWire β α (hmW 0) =
        toSlice ℓ (fun x ↦ H.circuit.eval Boolean.interpretation x 0) α) ∧
      (∀ β α, P₇.evalSymWire β α (hmW 1) =
        toSlice ℓ (fun x ↦ H.circuit.eval Boolean.interpretation x 1) α) ∧
      (∀ β α, P₇.evalSymWire β α (hmW 2) =
        toSlice ℓ (fun x ↦ !(H.circuit.eval Boolean.interpretation x 0)) α) := by
  let cH3 := addNegOut0 H.circuit (by decide)
  obtain ⟨cH3_sz, cH3_old, cH3_neg⟩ := addNegOut0_spec H.circuit (by decide)
  obtain ⟨cHMon₀, hcHMon_ev, hcHMon_sz⟩ := exists_monotone_toSlice_of_circuit cH3 ℓ
  let cHMon := monotoneToDeMorgan cHMon₀
  obtain ⟨hHM_sz, hHM_mon, hHM_ev⟩ := monotoneToDeMorgan_spec cHMon₀
  obtain ⟨cGe₀, hcGe_ev, hcGe_sz⟩ := exists_monotone_threshold_circuit n ℓ
  obtain ⟨cGt₀, hcGt_ev, hcGt_sz⟩ := exists_monotone_threshold_circuit n (ℓ + 1)
  let cGe := monotoneToDeMorgan cGe₀; let cGt := monotoneToDeMorgan cGt₀
  obtain ⟨hGe_sz, hGe_mon, hGe_ev⟩ := monotoneToDeMorgan_spec cGe₀
  obtain ⟨hGt_sz, hGt_mon, hGt_ev⟩ := monotoneToDeMorgan_spec cGt₀
  let P₀ : SymProg n m 0 := SymProg.empty n m
  obtain ⟨hs₁, hd₁, hf₁, hm₁, -, -, hj₁⟩ :=
    addParamGates_spec hk false m le_rfl P₀ (fun _ _ v ↦ v.elim0) (fun _ v ↦ v.elim0)
  set P₁ := addParamGates false m le_rfl P₀
  obtain ⟨hs₂, hd₂, hf₂, hm₂, hw₂, he₂, hj₂⟩ := addParamGates_spec hk true m le_rfl P₁ hs₁ hd₁
  set P₂ := addParamGates true m le_rfl P₁
  obtain ⟨hs₃, hd₃, hf₃, hw₃, he₃, htr₃, hm₃⟩ := P₂.appendProgram_spec (k := k) cGe.program hs₂ hd₂
  set P₃ := P₂.appendProgram cGe.program
  obtain ⟨hs₄, hd₄, hf₄, hw₄, he₄, htr₄, hm₄⟩ := P₃.appendProgram_spec (k := k) cGt.program hs₃ hd₃
  set P₄ := P₃.appendProgram cGt.program
  obtain ⟨hs₅, hd₅, hf₅, hw₅, he₅, htr₅, hm₅⟩ :=
    P₄.appendProgram_spec (k := k) cHMon.program hs₄ hd₄
  set P₅ := P₄.appendProgram cHMon.program
  let g₅ := 0 + m + m + cGe.size + cGt.size + cHMon.size
  let wGe₅ : SymWire n m g₅ :=
    (SymProg.ofProgramWire m (0 + m + m) (cGe.outputs 0)).castLE (by dsimp [g₅]; omega)
  let wGt₅ : SymWire n m g₅ :=
    (SymProg.ofProgramWire m (0 + m + m + cGe.size) (cGt.outputs 0)).castLE (by dsimp [g₅]; omega)
  have hwGe₅ : ∀ β α, P₅.evalSymWire β α wGe₅ = decide (ℓ ≤ weight α) := fun β α ↦ by
    rw [← show cGe₀.eval Monotone.interpretation α 0 = decide (ℓ ≤ weight α) from
      congrFun (hcGe_ev α) 0, ← hGe_ev α 0]
    change _ = cGe.program.trace Boolean.interpretation α (cGe.outputs 0)
    rw [← htr₃ β α (cGe.outputs 0)]; dsimp only [wGe₅]
    cases cGe.outputs 0 with
    | input _ => rfl | gate _ => exact (he₅ β α _ (by omega)).trans (he₄ β α _ (by omega))
  have hwGt₅ : ∀ β α, P₅.evalSymWire β α wGt₅ = decide (ℓ + 1 ≤ weight α) := fun β α ↦ by
    rw [← show cGt₀.eval Monotone.interpretation α 0 = decide (ℓ + 1 ≤ weight α) from
      congrFun (hcGt_ev α) 0, ← hGt_ev α 0]
    change _ = cGt.program.trace Boolean.interpretation α (cGt.outputs 0)
    rw [← htr₄ β α (cGt.outputs 0)]; dsimp only [wGt₅]
    cases cGt.outputs 0 with | input _ => rfl | gate _ => exact he₅ β α _ (by omega)
  let P₆ := P₅.snoc .or wGe₅ (.const false) fun α ↦ .const (decide (ℓ ≤ weight α))
  have hi₆ := P₅.snoc_invariants .or wGe₅ (.const false)
    (fun α ↦ .const (decide (ℓ ≤ weight α))) hs₅ hd₅
    (fun β α ↦ by rw [EncGateOp.eval_eq_match, hwGe₅]; exact Bool.or_false _)
    (fun α ↦ ⟨∅, Nat.zero_le k, fun _ _ _ ↦ by
      rw [EncGateOp.eval_eq_match, EncGateOp.eval_eq_match, hwGe₅, hwGe₅]; rfl⟩)
  let P₇ := P₆.snoc .or (wGt₅.castLE (by dsimp [g₅]; omega)) (.const false)
    fun α ↦ .const (decide (ℓ + 1 ≤ weight α))
  have hwGt₆ : ∀ β α,
      P₆.evalSymWire β α (wGt₅.castLE (by dsimp [g₅]; omega)) = decide (ℓ + 1 ≤ weight α) :=
    fun β α ↦ (P₅.snoc_evalSymWire_castLE _ _ _ _ β α wGt₅).trans (hwGt₅ β α)
  have hi₇ := P₆.snoc_invariants .or (wGt₅.castLE (by dsimp [g₅]; omega)) (.const false)
    (fun α ↦ .const (decide (ℓ + 1 ≤ weight α))) hi₆.1 hi₆.2.1
    (fun β α ↦ by rw [EncGateOp.eval_eq_match, hwGt₆]; exact Bool.or_false _)
    (fun α ↦ ⟨∅, Nat.zero_le k, fun _ _ _ ↦ by
      rw [EncGateOp.eval_eq_match, EncGateOp.eval_eq_match, hwGt₆, hwGt₆]; rfl⟩)
  have hf₇ : P₇.freeCount = 0 := by
    have h6 : P₆.freeCount = P₅.freeCount := by rw [hi₆.2.2.2]; simp [SymOutSpec.isFree_eq_match]
    have h7 : P₇.freeCount = P₆.freeCount := by rw [hi₇.2.2.2]; simp [SymOutSpec.isFree_eq_match]
    rw [h7, h6, hf₅, hf₄, hf₃, hf₂, hf₁]; exact SymProg.freeCount_empty n m
  have hold : ∀ β α (t : ℕ) (ht : t < g₅),
      (P₇.inst β).evalGate α ⟨t, by dsimp [g₅] at ht ⊢; omega⟩ = (P₅.inst β).evalGate α ⟨t, ht⟩ :=
    fun β α t ht ↦ (P₆.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
      (P₅.snoc_evalGate_lt _ _ _ _ β α ht)
  let hmW (o : Fin 3) : SymWire n m (g₅ + 1 + 1) :=
    (SymProg.ofProgramWire m (0 + m + m + cGe.size + cGt.size) (cHMon.outputs o)).castLE
      (by dsimp [g₅]; omega)
  have hhmW : ∀ β α (o : Fin 3),
      P₇.evalSymWire β α (hmW o) = cHMon₀.eval Monotone.interpretation α o := fun β α o ↦ by
    rw [← hHM_ev α o]
    change _ = cHMon.program.trace Boolean.interpretation α (cHMon.outputs o)
    rw [← htr₅ β α (cHMon.outputs o)]; dsimp only [hmW]
    cases cHMon.outputs o with | input _ => rfl | gate _ => exact hold β α _ (by dsimp [g₅]; omega)
  refine ⟨g₅ + 1 + 1, P₇, fun j ↦ ⟨j.val, by dsimp [g₅]; omega⟩,
    fun j ↦ ⟨(0 + m) + j.val, by dsimp [g₅]; omega⟩, ⟨g₅, by omega⟩, ⟨g₅ + 1, by omega⟩,
    hmW, ?_, hi₇.1, hi₇.2.1,
    hi₇.2.2.1 (hi₆.2.2.1 (hm₅ (hm₄ (hm₃ (hm₂ (hm₁ fun v ↦ v.elim0)) hGe_mon) hGt_mon) hHM_mon)
      (by decide)) (by decide), hf₇, fun j ↦ ⟨rfl, ?_⟩,
    fun β α j ↦ ?_, fun β α j ↦ ?_, fun β α ↦ ?_, fun β α ↦ ?_,
    fun β α ↦ by rw [hhmW, hcHMon_ev α 0]; congr 1; funext x; exact cH3_old x 0,
    fun β α ↦ by rw [hhmW, hcHMon_ev α 1]; congr 1; funext x; exact cH3_old x 1,
    fun β α ↦ by rw [hhmW, hcHMon_ev α 2]; congr 1; funext x; exact cH3_neg x⟩
  · have := H.size_le; have : cGe.size = cGe₀.size := hGe_sz; have : cGt.size = cGt₀.size := hGt_sz
    have : cHMon.size = cHMon₀.size := hHM_sz; have : cH3.size = H.circuit.size + 1 := cH3_sz
    dsimp only [g₅]; omega
  · have hws : ∀ {g' : ℕ} (R : SymProg n m g') (op : EncGateOp) (w1 w2 : SymWire n m g')
        (sp : BitString n → SymOutSpec m g') (t : ℕ) (ht : t < g'),
        (R.snoc op w1 w2 sp).wire ⟨t, Nat.lt_succ_of_lt ht⟩ = R.wire ⟨t, ht⟩ :=
      fun _ _ _ _ _ _ ht ↦ by simp [SymProg.snoc_wire_eq_dite, ht]
    rw [hws P₆ _ _ _ _ j.val (by dsimp [g₅]; omega), hws P₅ _ _ _ _ j.val (by dsimp [g₅]; omega),
      hw₅ j.val (by omega), hw₄ j.val (by omega), hw₃ j.val (by omega), hw₂ j.val (by omega)]
    have hweq : ∀ {a b : ℕ} (hab : a = b) (ha : a < 0 + m) (hb : b < 0 + m),
        P₁.wire ⟨a, ha⟩ true = .param j false → P₁.wire ⟨b, hb⟩ true = .param j false := by
      rintro _ _ rfl _ _ h; exact h
    exact hweq (zero_add j.val) _ (by omega) (hj₁ j.val j.isLt).1
  · exact (hold β α j.val (by dsimp [g₅]; omega)).trans ((he₅ β α j.val (by omega)).trans
      ((he₄ β α j.val (by omega)).trans ((he₃ β α j.val (by omega)).trans
      ((he₂ β α j.val (by omega)).trans (by simpa using (hj₁ j.val j.isLt).2 β α)))))
  · exact (hold β α _ (by dsimp [g₅]; omega)).trans ((he₅ β α _ (by omega)).trans
      ((he₄ β α _ (by omega)).trans ((he₃ β α _ (by omega)).trans
      (by simpa using (hj₂ j.val j.isLt).2 β α))))
  · exact (P₆.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
      ((P₅.snoc_evalGate_last _ _ _ _ β α).trans
        (by rw [EncGateOp.eval_eq_match, hwGe₅]; exact Bool.or_false _))
  · exact (P₆.snoc_evalGate_last _ _ _ _ β α).trans
      (by rw [EncGateOp.eval_eq_match, hwGt₆]; exact Bool.or_false _)

private theorem append_monotone_output_gates {n m k ℓ g₉ : ℕ} {adjRel : BitString n → Fin m → Prop}
    (hdeg : ∀ α : BitString n, (bipartiteNeighbors adjRel α).card ≤ k)
    {c1 c2 f : BitString n → Bool} (hsound : ∀ α, weight α = ℓ → c1 α = true → c2 α = f α)
    (P₉ : SymProg n m g₉) (hs₉ : P₉.Sound) (hd₉ : P₉.DependsOn k) (hm₉ : P₉.IsMonotone)
    (chiP : Fin g₉) (wC1 wC2 : SymWire n m g₉)
    (hchiP : ∀ β α, (P₉.inst β).evalGate α chiP =
      toSlice ℓ (fun x ↦ !(c1 x) && subsetParity (bipartiteNeighbors adjRel x) β) α)
    (hw1 : ∀ β α, P₉.evalSymWire β α wC1 = toSlice ℓ c1 α)
    (hw2 : ∀ β α, P₉.evalSymWire β α wC2 = toSlice ℓ c2 α) :
    ∃ P₁₁ : SymProg n m (g₉ + 1 + 1),
      P₁₁.Sound ∧ P₁₁.DependsOn k ∧ P₁₁.IsMonotone ∧ P₁₁.freeCount = P₉.freeCount ∧
      (∀ (t : ℕ) (ht : t < g₉), P₁₁.wire ⟨t, by omega⟩ = P₉.wire ⟨t, ht⟩) ∧
      (∀ β α, (P₁₁.inst β).evalGate α (Fin.last (g₉ + 1)) =
        if ℓ < weight α then true else if weight α < ℓ then false
        else if c1 α then f α else subsetParity (bipartiteNeighbors adjRel α) β) := by
  let P₁₀ := P₉.snoc .and wC1 wC2 fun α ↦ .const (toSlice ℓ (fun x ↦ c1 x && c2 x) α)
  have hv₁₀ : ∀ β α, EncGateOp.and.eval (P₉.evalSymWire β α wC1) (P₉.evalSymWire β α wC2) =
      toSlice ℓ (fun x ↦ c1 x && c2 x) α := fun β α ↦ by
    rw [EncGateOp.eval_eq_match, hw1, hw2]
    rcases lt_trichotomy (weight α) ℓ with h | h | h
    · simp [fun g ↦ toSlice_of_weight_lt g h]
    · simp [fun g ↦ toSlice_of_weight_eq g h]
    · simp [fun g ↦ toSlice_of_weight_gt g h]
  have hi₁₀ := P₉.snoc_invariants .and wC1 wC2
    (fun α ↦ .const (toSlice ℓ (fun x ↦ c1 x && c2 x) α)) hs₉ hd₉ hv₁₀
    (fun α ↦ ⟨∅, Nat.zero_le k, fun β₁ β₂ _ ↦ (hv₁₀ β₁ α).trans (hv₁₀ β₂ α).symm⟩)
  let chiP₁₀ : Fin (g₉ + 1) := ⟨chiP.val, by omega⟩
  let sp₁₁ (α : BitString n) : SymOutSpec m (g₉ + 1) :=
    if ℓ < weight α then .const true else if weight α < ℓ then .const false
    else if c1 α then .const (f α) else .copy chiP₁₀
  have hv₁₁ : ∀ β α, EncGateOp.or.eval (P₁₀.evalSymWire β α (.gate chiP₁₀))
      (P₁₀.evalSymWire β α (.gate (Fin.last g₉))) =
      if ℓ < weight α then true else if weight α < ℓ then false
      else if c1 α then f α else subsetParity (bipartiteNeighbors adjRel α) β := fun β α ↦ by
    rw [EncGateOp.eval_eq_match]; dsimp only [SymProg.evalSymWire_eq_match, P₁₀, chiP₁₀]
    rw [P₉.snoc_evalGate_lt _ _ _ _ β α chiP.isLt, hchiP, P₉.snoc_evalGate_last, hv₁₀]
    rcases lt_trichotomy (weight α) ℓ with h | h | h
    · simp [toSlice_of_weight_lt _ h, h, show ¬ (ℓ < weight α) by omega]
    · simp only [toSlice_of_weight_eq _ h, h, lt_self_iff_false, ↓reduceIte]
      cases hc : c1 α
      · simp
      · simp [hsound α h hc]
    · simp [toSlice_of_weight_gt _ h, h]
  have hi₁₁ := P₁₀.snoc_invariants .or (.gate chiP₁₀) (.gate (Fin.last g₉)) sp₁₁ hi₁₀.1 hi₁₀.2.1
    (fun β α ↦ by
      have hv := hv₁₁ β α; dsimp only [sp₁₁]
      rcases lt_trichotomy (weight α) ℓ with h | h | h
      · simpa [h, show ¬ (ℓ < weight α) by omega] using hv
      · simp only [h, lt_self_iff_false, ↓reduceIte] at hv ⊢
        cases hc : c1 α
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          exact hv.trans (by
            dsimp only [P₁₀, chiP₁₀]
            rw [P₉.snoc_evalGate_lt _ _ _ _ β α chiP.isLt, hchiP]
            simp [toSlice_of_weight_eq _ h, hc])
        · simpa [hc] using hv
      · simpa [h] using hv)
    (fun α ↦ ⟨bipartiteNeighbors adjRel α, hdeg α, fun β₁ β₂ hβ ↦ by
      rw [hv₁₁, hv₁₁]; split_ifs <;> first | rfl | exact subsetParity_congr _ hβ⟩)
  have hws : ∀ {g' : ℕ} (R : SymProg n m g') (op : EncGateOp) (w1 w2 : SymWire n m g')
      (sp : BitString n → SymOutSpec m g') (t : ℕ) (ht : t < g'),
      (R.snoc op w1 w2 sp).wire ⟨t, Nat.lt_succ_of_lt ht⟩ = R.wire ⟨t, ht⟩ :=
    fun _ _ _ _ _ _ ht ↦ by simp [SymProg.snoc_wire_eq_dite, ht]
  have hsp : ∀ α, (sp₁₁ α).isFree = false := fun α ↦ by dsimp only [sp₁₁]; repeat' split_ifs <;> rfl
  refine ⟨P₁₀.snoc .or (.gate chiP₁₀) (.gate (Fin.last g₉)) sp₁₁, hi₁₁.1, hi₁₁.2.1,
    hi₁₁.2.2.1 (hi₁₀.2.2.1 hm₉ (by decide)) (by decide), ?_,
    fun t ht ↦ (hws P₁₀ _ _ _ _ t (Nat.lt_succ_of_lt ht)).trans (hws P₉ _ _ _ _ t ht),
    fun β α ↦ (P₁₀.snoc_evalGate_last _ _ _ _ β α).trans (hv₁₁ β α)⟩
  have h1 : (Finset.univ.filter fun α ↦ (sp₁₁ α).isFree = true) = ∅ := by ext α; simp [hsp α]
  have h2 : (Finset.univ.filter fun α : BitString n ↦
      (SymOutSpec.const (toSlice ℓ (fun x ↦ c1 x && c2 x) α) : SymOutSpec m g₉).isFree = true) =
      ∅ := by ext α; simp [SymOutSpec.isFree_eq_match]
  rw [hi₁₁.2.2.2, h1, hi₁₀.2.2.2, h2, Finset.card_empty, add_zero, add_zero]

private theorem mono_gadget_size_le {n m s S_sel g₇ g₈ : ℕ} (hm : 1 ≤ m)
    (hs : 3 * m * (S_sel + 14 * n ^ 2 + 30) ≤ s)
    (hg₇ : g₇ ≤ 2 * (s / 10) + 2 * m + 10 * n ^ 2 + 6 * n + 20)
    (hg₈ : g₈ ≤ g₇ + m * (2 * S_sel + 6 * n ^ 2 + 6 * n + 12)) :
    g₈ + 12 * m + 1 + 1 ≤ s := by
  have hn_sq : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
  have h1 : m * (2 * S_sel + 6 * n ^ 2 + 6 * n + 26) =
      2 * m + m * (2 * S_sel + 6 * n ^ 2 + 6 * n + 12) + 12 * m := by ring
  have h2 : 10 * n ^ 2 + 6 * n + 22 ≤ m * (16 * n ^ 2 + 22) :=
    (show 10 * n ^ 2 + 6 * n + 22 ≤ 1 * (16 * n ^ 2 + 22) by omega).trans
      (Nat.mul_le_mul_right _ hm)
  have h3 : m * (2 * S_sel + 6 * n ^ 2 + 6 * n + 26) + m * (16 * n ^ 2 + 22) ≤
      2 * (m * (S_sel + 14 * n ^ 2 + 30)) :=
    calc
      _ = m * (2 * S_sel + 22 * n ^ 2 + 6 * n + 48) := by ring
      _ ≤ m * (2 * (S_sel + 14 * n ^ 2 + 30)) := Nat.mul_le_mul_left m (by omega)
      _ = 2 * (m * (S_sel + 14 * n ^ 2 + 30)) := by ring
  have h4 : 3 * (m * (S_sel + 14 * n ^ 2 + 30)) ≤ s := by simpa [mul_assoc] using hs
  omega

private theorem exists_monotone_sel_family {n m ℓ S_sel : ℕ} (adjRel : BitString n → Fin m → Prop)
    (sel : Fin m → Circuit Boolean.signature n 1)
    (hsel : ∀ j : Fin m, (sel j).size ≤ S_sel ∧
      ∀ α : BitString n, (sel j).eval Boolean.interpretation α 0 =
        @decide (adjRel α j) (Classical.propDecidable _)) :
    ∃ cS : Fin m → Circuit Boolean.signature n 2,
      (∀ j, (cS j).size ≤ 2 * S_sel + 6 * n ^ 2 + 6 * n + 12) ∧
      (∀ j, (encodedCircuitOfProgram (cS j).program).IsMonotone) ∧
      (∀ j α, (cS j).eval Boolean.interpretation α 0 =
        toSlice ℓ (fun x ↦ @decide (adjRel x j) (Classical.propDecidable _)) α) ∧
      (∀ j α, (cS j).eval Boolean.interpretation α 1 =
        toSlice ℓ (fun x ↦ !(@decide (adjRel x j) (Classical.propDecidable _))) α) := by
  classical
  have h : ∀ j : Fin m, ∃ c : Circuit Boolean.signature n 2,
      c.size ≤ 2 * S_sel + 6 * n ^ 2 + 6 * n + 12 ∧
      (encodedCircuitOfProgram c.program).IsMonotone ∧
      (∀ α, c.eval Boolean.interpretation α 0 = toSlice ℓ (fun x ↦ decide (adjRel x j)) α) ∧
      (∀ α, c.eval Boolean.interpretation α 1 = toSlice ℓ (fun x ↦ !(decide (adjRel x j))) α) :=
    fun j ↦ by
      obtain ⟨hs2_sz, hs2_0, hs2_1⟩ := addNegOut0_spec (sel j) (by decide)
      obtain ⟨sM, hsM_ev, hsM_sz⟩ :=
        exists_monotone_toSlice_of_circuit (addNegOut0 (sel j) (by decide)) ℓ
      obtain ⟨hsz', hmon', hev'⟩ := monotoneToDeMorgan_spec sM
      refine ⟨monotoneToDeMorgan sM, by have := (hsel j).1; rw [hsz']; omega, hmon',
        fun α ↦ by rw [hev' α 0, hsM_ev α 0]; congr 1; funext x
                   exact (hs2_0 x 0).trans (by simpa using (hsel j).2 x),
        fun α ↦ by rw [hev' α 1, hsM_ev α 1]; congr 1; funext x
                   exact (hs2_1 x).trans (by simpa using congrArg Bool.not ((hsel j).2 x))⟩
  exact ⟨fun j ↦ (h j).choose, fun j ↦ (h j).choose_spec.1, fun j ↦ (h j).choose_spec.2.1,
    fun j ↦ (h j).choose_spec.2.2.1, fun j ↦ (h j).choose_spec.2.2.2⟩

private theorem finish_monotone_restriction {n m k ℓ t s g : ℕ} (hk : 1 ≤ k) (hg0 : 0 < g)
    (hgs : g ≤ s) (hs1 : 1 ≤ s) {adjRel : BitString n → Fin m → Prop} {c1 f : BitString n → Bool}
    (P : SymProg n m g) (pGate : Fin m ↪ Fin g)
    (hpGate : ∀ j, P.wire (pGate j) true = .param j false)
    (hsP : P.Sound) (hdP : P.DependsOn k) (hmP : P.IsMonotone) (hfrP : P.freeCount ≤ 6 * t * k)
    (hlast : ∀ β α, (P.inst β).evalGate α ⟨g - 1, Nat.sub_lt hg0 Nat.one_pos⟩ =
      if ℓ < weight α then true else if weight α < ℓ then false
      else if c1 α then f α else subsetParity (bipartiteNeighbors adjRel α) β) :
    ∃ (ρ : VarSubst (CircuitVar n s)) (Y : Fin m ↪ CircuitVar n s)
      (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
      (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ)
      (U : Finset (CircuitVar n s)),
      IsNaturalSubst ρ ∧ IsMonotoneMIndependent ρ Y ∧ IsMonotoneKDetermined ρ k Y gout gin ∧
      (∀ α : BitString n, gout ⟨s - 1, Nat.sub_lt hs1 Nat.one_pos⟩ α =
        if ℓ < weight α then 1 else if weight α < ℓ then 0
        else if c1 α then boolConst (f α) else xorBoolPoly (bipartiteNeighbors adjRel α)) ∧
      U.card ≤ m + 6 * t * k ∧
      (∀ p ∈ ρ.restrict (monotoneCircuitFormula s f), ∀ l ∈ p.vars, l.1 ∈ U) ∧
      (∀ u ∈ U, ∀ b : Bool, boolAxiom ℝ (u, b) ∈ ρ.restrict (monotoneCircuitFormula s f)) ∧
      (∀ p ∈ ρ.restrict (monotoneCircuitFormula s f), p.totalDegree ≤ 3) := by
  have hpad := P.toSymCircuit_spec hg0 pGate hpGate hgs hsP hdP
  generalize P.toSymCircuit hg0 pGate hpGate s hgs = S at hpad
  obtain ⟨hsS, ⟨deps, hdc, hdeq⟩, houtS, hmonS, hfrS⟩ := hpad
  obtain ⟨hnat, -, -, hmon_cert, hcardU, hfU⟩ := S.restriction_spec hs1 hk hsS deps hdc hdeq
  obtain ⟨hcomp_mon, hindM, hkdM⟩ := hmon_cert (hmonS hmP)
  have hre : S.toSubst.restrict (monotoneCircuitFormula s f) =
      S.toSubst.restrict (circuitFormula s f) := by
    rw [monotoneCircuitFormula_eq_restrict, TwinVarSubst.restrict_restrict, hcomp_mon]
  refine ⟨S.toSubst, S.paramVar, _, _, S.activeSet, hnat, hindM, hkdM, fun α ↦ ?_,
    hcardU.trans (by omega), fun p hp ↦ (hfU f).1 p (by rwa [← hre]),
    fun u hu b ↦ by rw [hre]; exact (hfU f).2.1 u hu b, fun p hp ↦ (hfU f).2.2 p (by rwa [← hre])⟩
  have hev (β) := (houtS β α).trans (hlast β α)
  rcases lt_trichotomy (weight α) ℓ with h | h | h
  · simp only [show ¬ (ℓ < weight α) by omega, ↓reduceIte, h]
    exact boolFuncOnPoly_eq_const _ false fun β ↦ by
      simpa [h, show ¬ (ℓ < weight α) by omega] using hev β
  · simp only [h, lt_self_iff_false, ↓reduceIte]; cases hc : c1 α
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact boolFuncOnPoly_eq_xorBoolPoly _ _ (hdeq α _) fun β ↦ by simpa [h, hc] using hev β
    · simp only [↓reduceIte]
      exact boolFuncOnPoly_eq_const _ (f α) fun β ↦ by simpa [h, hc] using hev β
  · simp only [h, ↓reduceIte]; exact boolFuncOnPoly_eq_const _ true fun β ↦ by simpa [h] using hev β

/-- **Figure 2 Monotone Restriction Lemma with Explicit Selector Circuits** (quantitative form of
Lemma 5.2, `lem:restriction-monotone`, `monotone-lb.tex:92-246`): for any bipartite graph
`adjRel : BitString n → Fin m → Prop` (`1 ≤ m`, `1 ≤ k`, left degrees `≤ k`),
  selector circuits `sel j`
of size `≤ S_sel`, slice index `ℓ`, target size `s` with `3 * m * (S_sel + 14 * n ^ 2 + 30) ≤ s`,
and `H : MonotoneSliceHeuristicCircuit ℓ (s / 10) t f`, there exists a natural, monotone
`m`-independent, monotone `k`-determined substitution `ρ` for `Circuit_s^mon(f)` satisfying the
4-branch output specification of Lemma 5.2 over at most `m + 6 * t * k` active twin variables. -/
theorem exists_monotone_restriction_of_selectors {n m k ℓ t s S_sel : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (adjRel : BitString n → Fin m → Prop)
    (hdeg : ∀ α : BitString n, (bipartiteNeighbors adjRel α).card ≤ k)
    (sel : Fin m → Circuit Boolean.signature n 1)
    (hsel : ∀ j : Fin m, (sel j).size ≤ S_sel ∧
      ∀ α : BitString n, (sel j).eval Boolean.interpretation α 0 =
        @decide (adjRel α j) (Classical.propDecidable _))
    (hs : 3 * m * (S_sel + 14 * n ^ 2 + 30) ≤ s)
    {f : BitString n → Bool} (H : MonotoneSliceHeuristicCircuit ℓ (s / 10) t f) :
    ∃ (ρ : VarSubst (CircuitVar n s)) (Y : Fin m ↪ CircuitVar n s)
      (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
      (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ)
      (U : Finset (CircuitVar n s)),
      IsNaturalSubst ρ ∧ IsMonotoneMIndependent ρ Y ∧ IsMonotoneKDetermined ρ k Y gout gin ∧
      (∀ α : BitString n, gout ⟨s - 1, by
          have : 1 ≤ 3 * m * (S_sel + 14 * n ^ 2 + 30) :=
            Nat.mul_pos (Nat.mul_pos (by decide) hm) (by omega)
          omega⟩ α =
        if ℓ < weight α then 1 else if weight α < ℓ then 0
        else if H.circuit.eval Boolean.interpretation α 0 then boolConst (f α)
        else xorBoolPoly (bipartiteNeighbors adjRel α)) ∧
      U.card ≤ m + 6 * t * k ∧
      (∀ p ∈ ρ.restrict (monotoneCircuitFormula s f), ∀ l ∈ p.vars, l.1 ∈ U) ∧
      (∀ u ∈ U, ∀ b : Bool, boolAxiom ℝ (u, b) ∈ ρ.restrict (monotoneCircuitFormula s f)) ∧
      (∀ p ∈ ρ.restrict (monotoneCircuitFormula s f), p.totalDegree ≤ 3) := by
  classical
  let c1 (α : BitString n) : Bool := H.circuit.eval Boolean.interpretation α 0
  let c2 (α : BitString n) : Bool := H.circuit.eval Boolean.interpretation α 1
  obtain ⟨cS, hcS_sz, hcS_mon, hcS_0, hcS_1⟩ := exists_monotone_sel_family (ℓ := ℓ) adjRel sel hsel
  obtain ⟨g₇, P₇, posG₇, negG₇, geG₇, gtG₇, hmW₇, hg₇_ub, hs₇, hd₇, hm₇, hf₇, hposW₇,
    hpos₇, hneg₇, hge₇, hgt₇, hhc1₇, hhc2₇, hhnc1₇⟩ := exists_monotone_prefix_prog (m := m) hk H
  obtain ⟨g₈, P₈, selW, hgg₈, hsz₈, hs₈, hd₈, hf₈, hm₈_imp, hw₈, he₈, hout₈⟩ :=
    appendCircuitFamily_spec P₇ hs₇ hd₇ m cS hcS_sz
  have hlift₈ : ∀ β α (w : SymWire n m g₇),
      P₈.evalSymWire β α (w.castLE hgg₈) = P₇.evalSymWire β α w := fun β α w ↦ by
    cases w with
    | const _ => rfl | param _ _ => rfl | input _ => rfl | gate u => exact he₈ β α u.val u.isLt
  have hhc1 : ∀ β α, P₈.evalSymWire β α ((hmW₇ 0).castLE hgg₈) = toSlice ℓ c1 α :=
    fun β α ↦ (hlift₈ β α _).trans (hhc1₇ β α)
  have hhc2 : ∀ β α, P₈.evalSymWire β α ((hmW₇ 1).castLE hgg₈) = toSlice ℓ c2 α :=
    fun β α ↦ (hlift₈ β α _).trans (hhc2₇ β α)
  obtain ⟨P₉, chiP, -, hs₉, hd₉, hm₉, hw₉, he₉, hchiP, -, hf₉⟩ :=
    addMonotoneXorChain hk adjRel hdeg c1 P₈ hs₈ hd₈ (hm₈_imp ⟨hm₇, hcS_mon⟩)
      (fun j ↦ ⟨(posG₇ j).val, lt_of_lt_of_le (posG₇ j).isLt hgg₈⟩)
      (fun j ↦ ⟨(negG₇ j).val, lt_of_lt_of_le (negG₇ j).isLt hgg₈⟩)
      (fun β α j ↦ (he₈ β α _ (posG₇ j).isLt).trans (hpos₇ β α j))
      (fun β α j ↦ (he₈ β α _ (negG₇ j).isLt).trans (hneg₇ β α j))
      ⟨geG₇.val, lt_of_lt_of_le geG₇.isLt hgg₈⟩ ⟨gtG₇.val, lt_of_lt_of_le gtG₇.isLt hgg₈⟩
      (fun β α ↦ (he₈ β α _ geG₇.isLt).trans (hge₇ β α))
      (fun β α ↦ (he₈ β α _ gtG₇.isLt).trans (hgt₇ β α))
      ((hmW₇ 0).castLE hgg₈) ((hmW₇ 2).castLE hgg₈) hhc1
      (fun β α ↦ (hlift₈ β α _).trans (hhnc1₇ β α))
      (fun j ↦ selW j 0) (fun j ↦ selW j 1)
      (fun β α j ↦ (hout₈ β α j 0).trans (by convert hcS_0 j α))
      (fun β α j ↦ (hout₈ β α j 1).trans (by convert hcS_1 j α)) m le_rfl
  have hlift₉ : ∀ β α (w : SymWire n m g₈),
      P₉.evalSymWire β α (w.castLE (by omega)) = P₈.evalSymWire β α w := fun β α w ↦ by
    cases w with
    | const _ => rfl | param _ _ => rfl | input _ => rfl | gate u => exact he₉ β α u.val u.isLt
  obtain ⟨P₁₁, hs₁₁, hd₁₁, hm₁₁, hf₁₁, hw₁₁, hlast₁₁⟩ :=
    append_monotone_output_gates hdeg H.sound P₉ hs₉ hd₉ hm₉ chiP
      (((hmW₇ 0).castLE hgg₈).castLE (by omega)) (((hmW₇ 1).castLE hgg₈).castLE (by omega))
      (fun β α ↦ (hchiP β α).trans (by
        have hite : ∀ b p : Bool, (if b then false else p) = (!b && p) := by decide
        congr 1; funext x; rw [prefixNeighbors_full]; exact hite _ _))
      (fun β α ↦ (hlift₉ β α _).trans (hhc1 β α)) (fun β α ↦ (hlift₉ β α _).trans (hhc2 β α))
  let pGate : Fin m ↪ Fin (g₈ + 12 * m + 1 + 1) :=
    ⟨fun j ↦ ⟨(posG₇ j).val, lt_of_lt_of_le (posG₇ j).isLt (by omega)⟩, fun a b h ↦ Fin.ext (by
      have hv : (posG₇ a).val = (posG₇ b).val := by simpa using congrArg Fin.val h
      rwa [(hposW₇ a).1, (hposW₇ b).1] at hv)⟩
  have hpGate : ∀ j : Fin m, P₁₁.wire (pGate j) true = .param j false := fun j ↦
    (congrFun (hw₁₁ _ (lt_of_lt_of_le (posG₇ j).isLt (by omega))) true).trans
      ((congrFun (hw₉ _ (lt_of_lt_of_le (posG₇ j).isLt hgg₈)) true).trans
        ((congrFun (hw₈ _ (posG₇ j).isLt) true).trans (hposW₇ j).2))
  have hfr₁₁ : P₁₁.freeCount ≤ 6 * t * k := by
    rw [hf₁₁, hf₉, hf₈, hf₇, zero_add]
    have hsum : ∑ α ∈ Finset.univ.filter (fun α : BitString n ↦ weight α = ℓ ∧ c1 α = false),
        (prefixNeighbors adjRel α m).card ≤ t * k := calc
      _ ≤ ∑ _α ∈ Finset.univ.filter (fun α : BitString n ↦ weight α = ℓ ∧ c1 α = false), k :=
          Finset.sum_le_sum fun α _ ↦ by rw [prefixNeighbors_full]; exact hdeg α
      _ = (Finset.univ.filter (fun α : BitString n ↦ weight α = ℓ ∧ c1 α = false)).card * k := by
          simp
      _ ≤ t * k := Nat.mul_le_mul_right k H.bot_card_le
    linarith
  exact finish_monotone_restriction hk (by omega) (mono_gadget_size_le hm hs hg₇_ub hsz₈)
    (le_trans (Nat.mul_pos (Nat.mul_pos (by decide) hm) (by omega)) hs) P₁₁ pGate hpGate
    hs₁₁ hd₁₁ hm₁₁ hfr₁₁ fun β α ↦ hlast₁₁ β α

/-- **Lemma 5.2** (`lem:restriction-monotone`, `monotone-lb.tex:92-116`): for every explicit
bipartite graph family `G`, there exists `C > 0` depending only on the explicitness of `G` such
that for all `k, ℓ, m, n, t` with `1 ≤ n`, `1 ≤ m ≤ 2 ^ n`, `1 ≤ k`, `G.leftSize (2 ^ n) = 2 ^ n`,
`G.rightSize (2 ^ n) = m`, `G.leftDeg (2 ^ n) ≤ k`, every `s ≥ C * m * n ^ C * k ^ C`, and every
`f ∈ M_n(ℓ, s / 10, t)` witnessed by `H`, there exists a natural, monotone `m`-independent,
monotone `k`-determined substitution `ρ` for `Circuit_s^mon(f)` with the 4-branch output polynomial
of Lemma 5.2 over at most `m + 6 * t * k = O(t * k + m)` active twin variables. -/
theorem exists_monotone_restriction (G : ExplicitBipartiteFamily) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (k ℓ m n t : ℕ), 1 ≤ n → 1 ≤ m → m ≤ 2 ^ n → 1 ≤ k →
        ∀ (hL : G.leftSize (2 ^ n) = 2 ^ n) (hR : G.rightSize (2 ^ n) = m),
        G.leftDeg (2 ^ n) ≤ k →
        ∀ (s : ℕ), C * m * n ^ C * k ^ C ≤ s →
        ∀ {f : BitString n → Bool} (H : MonotoneSliceHeuristicCircuit ℓ (s / 10) t f),
          let adjRel : BitString n → Fin m → Prop := fun α j ↦
            G.adj (2 ^ n) ⟨lsbValue (List.ofFn α),
              by simpa [hL] using lsbValue_lt_two_pow (List.ofFn α)⟩
              ⟨j.val, by omega⟩
          ∃ (ρ : VarSubst (CircuitVar n s)) (Y : Fin m ↪ CircuitVar n s)
            (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
            (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ)
            (U : Finset (CircuitVar n s)) (hs1 : 1 ≤ s),
            IsNaturalSubst ρ ∧
            IsMonotoneMIndependent ρ Y ∧
            IsMonotoneKDetermined ρ k Y gout gin ∧
            (∀ α : BitString n, gout ⟨s - 1, by omega⟩ α =
              if ℓ < weight α then 1
              else if weight α < ℓ then 0
              else if H.circuit.eval Boolean.interpretation α 0 then boolConst (f α)
              else xorBoolPoly (bipartiteNeighbors adjRel α)) ∧
            U.card ≤ m + 6 * t * k ∧
            (∀ p ∈ ρ.restrict (monotoneCircuitFormula s f), ∀ l ∈ p.vars, l.1 ∈ U) ∧
            (∀ u ∈ U, ∀ b : Bool, boolAxiom ℝ (u, b) ∈ ρ.restrict (monotoneCircuitFormula s f)) ∧
            (∀ p ∈ ρ.restrict (monotoneCircuitFormula s f), p.totalDegree ≤ 3) := by
  classical
  obtain ⟨C₀, K₀, hselG⟩ := explicit_selector_circuit G
  let C : ℕ := 3 * (C₀ * 8 ^ K₀ + 49) + K₀ + 2
  refine ⟨C, by positivity, fun k ℓ m n t hn hm hm_le hk hL hR hD s hs {f} H ↦ ?_⟩
  intro adjRel
  have hwU : Nat.clog 2 (G.leftSize (2 ^ n)) = n := by rw [hL]; exact Nat.clog_pow 2 n (by decide)
  have hwV : Nat.clog 2 (G.rightSize (2 ^ n)) ≤ n := by
    rw [hR]; exact (Nat.clog_mono_right 2 hm_le).trans_eq (Nat.clog_pow 2 n (by decide))
  have hclogIdx : Nat.clog 2 (2 ^ n + 1) ≤ n + 1 :=
    (Nat.clog_mono_right 2 (by
      have := Nat.one_le_two_pow (n := n); rw [Nat.pow_succ]; omega)).trans_eq
      (Nat.clog_pow 2 (n + 1) (by decide))
  have hclogD : Nat.clog 2 (G.leftDeg (2 ^ n) + 1) ≤ k :=
    (Nat.clog_mono_right 2 (by have := Nat.lt_two_pow_self (n := k); omega)).trans_eq
      (Nat.clog_pow 2 k (by decide))
  let E : ℕ := K₀ + 2
  let S_sel : ℕ := (C₀ * 8 ^ K₀ + 5) * n ^ E * k ^ E
  have hsel_all : ∀ j : Fin m, ∃ c : Circuit Boolean.signature n 1,
      c.size ≤ S_sel ∧
      ∀ α : BitString n, c.eval Boolean.interpretation α 0 = decide (adjRel α j) := fun j ↦ by
    obtain ⟨c₀, hc₀_sz, hc₀_ev⟩ := hselG (2 ^ n) (by rw [hwU, hL]) ⟨j.val, by omega⟩
    refine ⟨c₀.mapInputs (Fin.cast hwU), ?_, fun α ↦ ?_⟩
    · rw [Circuit.mapInputs_size]
      have hbase : Nat.clog 2 (G.leftSize (2 ^ n)) + Nat.clog 2 (2 ^ n + 1) +
          Nat.clog 2 (G.leftDeg (2 ^ n) + 1) + Nat.clog 2 (G.rightSize (2 ^ n)) + 2 ≤
          8 * n * k := by
        have : n ≤ n * k := Nat.le_mul_of_pos_right n hk
        have : k ≤ n * k := Nat.le_mul_of_pos_left k hn
        have : 1 ≤ n * k := Nat.mul_pos hn hk
        linarith
      have hpow : (Nat.clog 2 (G.leftSize (2 ^ n)) + Nat.clog 2 (2 ^ n + 1) +
          Nat.clog 2 (G.leftDeg (2 ^ n) + 1) + Nat.clog 2 (G.rightSize (2 ^ n)) + 2) ^ K₀ ≤
          8 ^ K₀ * n ^ K₀ * k ^ K₀ := (Nat.pow_le_pow_left hbase K₀).trans_eq (by ring)
      have hn1 : n ^ (K₀ + 1) ≤ n ^ E := Nat.pow_le_pow_right hn (by dsimp [E]; omega)
      have hk1' : k ^ (K₀ + 1) ≤ k ^ E := Nat.pow_le_pow_right hk (by dsimp [E]; omega)
      have ht1 : C₀ * G.leftDeg (2 ^ n) * Nat.clog 2 (G.rightSize (2 ^ n)) *
          (Nat.clog 2 (G.leftSize (2 ^ n)) + Nat.clog 2 (2 ^ n + 1) +
            Nat.clog 2 (G.leftDeg (2 ^ n) + 1) + Nat.clog 2 (G.rightSize (2 ^ n)) + 2) ^ K₀ ≤
          C₀ * 8 ^ K₀ * (n ^ E * k ^ E) := by
        calc
          _ ≤ C₀ * k * n * (8 ^ K₀ * n ^ K₀ * k ^ K₀) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C₀ hD) hwV) hpow
          _ = C₀ * 8 ^ K₀ * (n ^ (K₀ + 1) * k ^ (K₀ + 1)) := by ring
          _ ≤ C₀ * 8 ^ K₀ * (n ^ E * k ^ E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn1 hk1')
      have ht2 : G.leftDeg (2 ^ n) * (2 * Nat.clog 2 (G.rightSize (2 ^ n)) + 2) ≤
          4 * (n ^ E * k ^ E) := by
        have hnE : n ≤ n ^ E := Nat.le_self_pow (by dsimp [E]; omega) n
        have hkE : k ≤ k ^ E := Nat.le_self_pow (by dsimp [E]; omega) k
        calc
          _ ≤ k * (4 * n) := Nat.mul_le_mul hD (by omega)
          _ = 4 * (n * k) := by ring
          _ ≤ 4 * (n ^ E * k ^ E) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hnE hkE)
      have h1E : 1 ≤ n ^ E * k ^ E := Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos hk)
      calc
        c₀.size ≤ (C₀ * 8 ^ K₀ + 4 + 1) * (n ^ E * k ^ E) := by linarith
        _ = S_sel := by dsimp [S_sel]; ring
    · simp only [Circuit.eval_mapInputs]
      have hfn : List.ofFn (α ∘ Fin.cast hwU) = List.ofFn α :=
        List.ext_getElem (by simp [hwU]) fun i _ _ ↦ by simp
      exact (hc₀_ev _).trans (@decide_eq_decide _ _ (Classical.propDecidable _)
        (Classical.propDecidable _) |>.mpr (by simp [adjRel, hfn]))
  have hdeg : ∀ α : BitString n, (bipartiteNeighbors adjRel α).card ≤ k := fun α ↦ by
    let u : Fin (G.leftSize (2 ^ n)) :=
      ⟨lsbValue (List.ofFn α), by simpa [hL] using lsbValue_lt_two_pow (List.ofFn α)⟩
    have hsub : bipartiteNeighbors adjRel α ⊆
        Finset.univ.image fun i : Fin (G.leftDeg (2 ^ n)) ↦
          (⟨(G.neighborFin (2 ^ n) u i).val, by rw [← hR]; exact (G.neighborFin (2 ^ n) u i).isLt⟩ :
            Fin m) := fun j hj ↦ by
      simp only [mem_bipartiteNeighbors, adjRel, ExplicitBipartiteFamily.adj_iff] at hj
      obtain ⟨i, hi⟩ := hj
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
        Fin.ext (by simpa [ExplicitBipartiteFamily.val_neighborFin] using hi)⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simpa using hD))
  have hs_bud : 3 * m * (S_sel + 14 * n ^ 2 + 30) ≤ s := by
    have hn2 : n ^ 2 ≤ n ^ E * k ^ E :=
      (Nat.pow_le_pow_right hn (by dsimp [E]; omega)).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hk))
    have h1E : 1 ≤ n ^ E * k ^ E := Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos hk)
    have hnC : n ^ E ≤ n ^ C := Nat.pow_le_pow_right hn (by dsimp [C, E]; omega)
    have hkC : k ^ E ≤ k ^ C := Nat.pow_le_pow_right hk (by dsimp [C, E]; omega)
    calc
      3 * m * (S_sel + 14 * n ^ 2 + 30)
          ≤ 3 * (C₀ * 8 ^ K₀ + 49) * m * (n ^ E * k ^ E) := by dsimp [S_sel]; nlinarith
      _ ≤ C * m * (n ^ C * k ^ C) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right m (by dsimp [C]; omega)) (Nat.mul_le_mul hnC hkC)
      _ = C * m * n ^ C * k ^ C := by ring
      _ ≤ s := hs
  have hs1 : 1 ≤ s := by
    have : 1 ≤ 3 * m * (S_sel + 14 * n ^ 2 + 30) :=
      Nat.mul_pos (Nat.mul_pos (by decide) hm) (by omega)
    omega
  obtain ⟨ρ, Y, gout, gin, U, hnat, hind, hkd, hout, hU, hv, hb, hd⟩ :=
    exists_monotone_restriction_of_selectors hm hk adjRel hdeg
      (fun j ↦ Classical.choose (hsel_all j))
      (fun j ↦ ⟨(Classical.choose_spec (hsel_all j)).1, fun α ↦
        ((Classical.choose_spec (hsel_all j)).2 α).trans
          (@decide_eq_decide _ _ _ (Classical.propDecidable _) |>.mpr Iff.rfl)⟩) hs_bud H
  exact ⟨ρ, Y, gout, gin, U, hs1, hnat, hind, hkd, hout, hU, hv, hb, hd⟩

/-! ### Headline Theorems 1.4 (`thm:main-monotone-degree`) and 1.5 (`thm:main-monotone-size`) -/

/-- **Theorem 1.4** (`thm:main-monotone-degree`, `results.tex:93-99`, `monotone-lb.tex:251-305`):
for every `ε > 0`, there exist `d ∈ ℕ` and `c > 0` such that for all `n, ℓ, s ∈ ℕ` (`n ≥ 1`) with
`s ≥ n ^ d` and every monotone `ℓ`-slice function `f ∈ M_n(ℓ)`, any Sum-of-Squares refutation of
`Circuit_s^mon(f)` requires degree at least `c * s ^ (1 - ε)`. -/
theorem main_monotone_degree_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (c : ℝ), 0 < c ∧
      ∀ (n ℓ s : ℕ), 1 ≤ n → n ^ d ≤ s →
        ∀ {f : BitString n → Bool}, IsSliceAt ℓ f →
        ∀ (π : SosRefutation (monotoneCircuitFormula s f)),
          c * (s : ℝ) ^ (1 - ε) ≤ (π.degree : ℝ) := by
  classical
  obtain ⟨d, hd12, hGUV⟩ := exists_guv_expander_for_size hε
  refine ⟨d, 1 / 8, by norm_num, fun n ℓ s hn1 hns {f} hf π ↦ ?_⟩
  have hs1 : 1 ≤ s := (Nat.one_le_pow d n hn1).trans hns
  by_cases htriv : (n ≤ 1 ∧ 1 ≤ s) ∨ 5 * 2 ^ n ≤ s
  · exact (not_sosRefutableInDegree_of_isTwinSatisfiable
      (isTwinSatisfiable_monotoneCircuitFormula_of_trivial hf.monotone htriv)
      π.degree ⟨π, le_rfl⟩).elim
  · have hn2 : 2 ≤ n := by omega
    have hsub : s < 5 * 2 ^ n := by omega
    obtain ⟨m, r, k, S_sel, adjRel, sel, hm1, -, -, -, -, hk1, -, hexp, hsel, hbud, hr_lb⟩ :=
      hGUV n s hn2 hns hsub
    have hs10 : 1 ≤ s / 10 := by
      have : 2 ^ 12 ≤ s := (Nat.pow_le_pow_right (by decide) hd12).trans
        ((Nat.pow_le_pow_left hn2 d).trans hns)
      omega
    let H := allBotMonotoneSliceHeuristic hs10 hf
    obtain ⟨ρ, Y, gout, gin, -, hnat, hindM, hkdM, hout, -⟩ :=
      exists_monotone_restriction_of_selectors hm1 hk1 adjRel (fun α ↦ (hexp.1 α).le) sel hsel
        hbud H
    have href_ρ : SosRefutableInDegree (ρ.restrict (monotoneCircuitFormula s f)) π.degree := by
      have hle : sosRefuteDeg (ρ.restrict (monotoneCircuitFormula s f)) ≤ ((π.degree : ℕ) : ℕ∞) :=
        (subformula_refute_le (isVarSubstOf_restrict ρ _)).1.trans
          (sosRefuteDeg_le_of_refutable ⟨π, le_rfl⟩)
      by_contra hno
      have hgt : ((π.degree + 1 : ℕ) : ℕ∞) ≤
          sosRefuteDeg (ρ.restrict (monotoneCircuitFormula s f)) :=
        le_sosRefuteDeg_iff.mpr fun d' hd' ↦
          WithTop.coe_le_coe.mpr (by by_contra h; exact hno (hd'.mono (by omega)))
      exact absurd (WithTop.coe_le_coe.mp (hgt.trans hle)) (by omega)
    have htf := monotone_circuit_to_poly_degree_lower_bound hk1 hnat hindM hkdM href_ρ
    let active : Finset (BitString n) := Finset.univ.filter fun α ↦ weight α = ℓ
    have hr4 : (r : ℝ) / 4 ≤ (π.degree : ℝ) :=
      expander_degree_of_transferFormula hs1 hk1 hexp active
        (fun α ↦ by
          rw [hout α]
          have hc0 : H.circuit.eval Boolean.interpretation α 0 = false :=
            allBotMonotoneSliceHeuristic_eval_zero hs10 hf α
          rcases lt_trichotomy (weight α) ℓ with h | h | h
          · have hfv : f α = false := by rw [← hf.toSlice_eq, toSlice_of_weight_lt _ h]
            simp [active, h, h.ne, show ¬ (ℓ < weight α) by omega, hfv, boolConst_eq_ite]
          · simp [active, h, hc0]
          · have hfv : f α = true := by rw [← hf.toSlice_eq, toSlice_of_weight_gt _ h]
            simp [active, h, h.ne', hfv, boolConst_eq_ite]) htf
    set γ : ℝ := min (ε / 6) (1 / 12)
    have hε_le : 1 - ε ≤ 1 - 2 * γ := by have : γ ≤ ε / 6 := min_le_left _ _; linarith
    calc
      (1 / 8 : ℝ) * (s : ℝ) ^ (1 - ε)
          ≤ (1 / 8 : ℝ) * (s : ℝ) ^ (1 - 2 * γ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs1) hε_le) (by norm_num)
      _ ≤ (r : ℝ) / 4 := by linarith
      _ ≤ (π.degree : ℝ) := hr4

/-- **Theorem 1.5** (`thm:main-monotone-size`, `results.tex:116-123`, `monotone-lb.tex:310-314`):
for every `ε > 0`, there exist `d ∈ ℕ` and `c > 0` such that for all `n, ℓ, s, t ∈ ℕ` (`n ≥ 1`)
with `t ≥ s ≥ n ^ d` and every `f ∈ M_n(ℓ, s / 10, t)`, any Sum-of-Squares refutation of
`Circuit_s^mon(f)` has size at least `exp(c * s ^ (2 - ε) / t)`. -/
theorem main_monotone_size_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (c : ℝ), 0 < c ∧
      ∀ (n ℓ s t : ℕ), 1 ≤ n → n ^ d ≤ s → s ≤ t →
        ∀ {f : BitString n → Bool}, f ∈ monotoneSliceHeuristicClass n ℓ (s / 10) t →
        ∀ (π : SosRefutation (monotoneCircuitFormula s f)),
          Real.exp (c * (s : ℝ) ^ (2 - ε) / (t : ℝ)) ≤ (π.size : ℝ) := by
  classical
  obtain ⟨d, -, hGUV⟩ := exists_guv_expander_for_size hε
  refine ⟨d, 1 / 2150400, by norm_num, fun n ℓ s t hn1 hns hst {f} hf π ↦ ?_⟩
  have hs1 : 1 ≤ s := (Nat.one_le_pow d n hn1).trans hns
  obtain ⟨H⟩ := mem_monotoneSliceHeuristicClass_iff.mp hf
  by_cases htriv : (n ≤ 1 ∧ 1 ≤ s) ∨ 5 * 2 ^ n ≤ s
  · exact (not_sosRefutableInDegree_of_isTwinSatisfiable
      (isTwinSatisfiable_monotoneCircuitFormula_of_trivial H.isSlice.monotone htriv)
      π.degree ⟨π, le_rfl⟩).elim
  · have hn2 : 2 ≤ n := by omega
    have hsub : s < 5 * 2 ^ n := by omega
    obtain ⟨m, r, k, S_sel, adjRel, sel, hm1, -, hms, hr32, -, hk1, hkγ, hexp, hsel, hbud, hr_lb⟩ :=
      hGUV n s hn2 hns hsub
    obtain ⟨ρ, Y, gout, gin, U, hnat, hindM, hkdM, hout, hcardU, hvars, hbool, hdeg3⟩ :=
      exists_monotone_restriction_of_selectors hm1 hk1 adjRel (fun α ↦ (hexp.1 α).le) sel hsel
        hbud H
    let active : Finset (BitString n) :=
      Finset.univ.filter fun α ↦ weight α = ℓ ∧ H.circuit.eval Boolean.interpretation α 0 = false
    have hdeg_lb : ∀ d' : ℕ,
        SosRefutableInDegree (ρ.restrict (monotoneCircuitFormula s f)) d' → (r : ℝ) / 4 ≤ (d' : ℝ)
        := fun d' href ↦ expander_degree_of_transferFormula hs1 hk1 hexp active
          (fun α ↦ by
            rw [hout α]
            rcases lt_trichotomy (weight α) ℓ with h | h | h
            · have hfv : f α = false := by rw [← H.isSlice.toSlice_eq, toSlice_of_weight_lt _ h]
              simp [active, h, h.ne, show ¬ (ℓ < weight α) by omega, hfv, boolConst_eq_ite]
            · cases hc : H.circuit.eval Boolean.interpretation α 0 <;> simp [active, h, hc]
            · have hfv : f α = true := by rw [← H.isSlice.toSlice_eq, toSlice_of_weight_gt _ h]
              simp [active, h, h.ne', hfv, boolConst_eq_ite])
          (monotone_circuit_to_poly_degree_lower_bound hk1 hnat hindM hkdM href)
    exact size_lower_bound_of_restricted_expander ρ hε hs1 hst hm1 hms hr32 hkγ hr_lb hcardU
      hvars hbool hdeg3 hdeg_lb π

/-! ### Unconditional Non-Degenerate Hard Slice Witness in `M_n(n / 2, s / 10, t)` -/

private theorem two_pow_le_succ_mul_card_middle_slice (n : ℕ) :
    2 ^ n ≤ (n + 1) * (Finset.univ.filter fun α : BitString n ↦ weight α = n / 2).card := by
  classical
  let toSet : BitString n ≃ Finset (Fin n) :=
    ⟨fun α ↦ Finset.univ.filter fun i ↦ α i = true,
     fun S i ↦ decide (i ∈ S),
     fun α ↦ funext fun i ↦ by simp,
     fun S ↦ by ext i; simp⟩
  have hwt_card : ∀ α : BitString n, weight α = (toSet α).card := fun α ↦ by
    rw [weight_eq_sum_toNat]
    simp only [toSet, Equiv.coe_fn_mk, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ by cases α i <;> rfl
  have hslice_choose : ∀ k : ℕ,
      (Finset.univ.filter fun α : BitString n ↦ weight α = k).card = n.choose k := fun k ↦ by
    conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ,
      ← Finset.card_powersetCard k (Finset.univ : Finset (Fin n))]
    refine Finset.card_bij (fun α _ ↦ toSet α)
      (fun α hα ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (hwt_card α).symm.trans (Finset.mem_filter.mp hα).2⟩)
      (fun _ _ _ _ h ↦ toSet.injective h)
      (fun S hS ↦ ⟨toSet.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hwt_card, toSet.apply_symm_apply]; exact (Finset.mem_powersetCard.mp hS).2⟩,
        toSet.apply_symm_apply S⟩)
  rw [hslice_choose (n / 2), ← Nat.sum_range_choose n]
  calc
    ∑ k ∈ Finset.range (n + 1), n.choose k
        ≤ ∑ _k ∈ Finset.range (n + 1), n.choose (n / 2) :=
          Finset.sum_le_sum fun k _ ↦ Nat.choose_le_middle k n
    _ = (n + 1) * n.choose (n / 2) := by simp

private theorem exists_threshold_prefix_card {n : ℕ} (S : Finset (BitString n)) {t : ℕ}
    (ht : t ≤ S.card) :
    ∃ B : ℕ, (S.filter fun α ↦ (bitStringEquivFin n α).val < B).card = t := by
  classical
  let cnt (B : ℕ) : ℕ := (S.filter fun α ↦ (bitStringEquivFin n α).val < B).card
  have hstep : ∀ B : ℕ, cnt B ≤ cnt (B + 1) ∧ cnt (B + 1) ≤ cnt B + 1 := fun B ↦ by
    refine ⟨Finset.card_le_card fun α hα ↦ ?_, ?_⟩
    · simp only [Finset.mem_filter] at hα ⊢; exact ⟨hα.1, by omega⟩
    · by_cases hB : B < 2 ^ n
      · let αB := (bitStringEquivFin n).symm ⟨B, hB⟩
        have hsub : S.filter (fun α ↦ (bitStringEquivFin n α).val < B + 1) ⊆
            insert αB (S.filter fun α ↦ (bitStringEquivFin n α).val < B) := fun α hα ↦ by
          obtain ⟨hS, hlt⟩ := Finset.mem_filter.mp hα
          by_cases heq : (bitStringEquivFin n α).val = B
          · refine Finset.mem_insert.mpr (.inl ?_)
            apply (bitStringEquivFin n).injective
            rw [Equiv.apply_symm_apply]; exact Fin.ext heq
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hS, by omega⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · have heq : S.filter (fun α ↦ (bitStringEquivFin n α).val < B + 1) =
            S.filter (fun α ↦ (bitStringEquivFin n α).val < B) := by
          ext α
          have : lsbValue (List.ofFn α) < 2 ^ n := by simpa using lsbValue_lt_two_pow (List.ofFn α)
          simp; omega
        dsimp [cnt]; rw [heq]; omega
  have hreach : ∀ k B : ℕ, k ≤ cnt B → ∃ B' ≤ B, cnt B' = k := fun k B ↦ by
    induction B with
    | zero =>
      intro hk
      have h0 : cnt 0 = 0 := by simp [cnt]
      exact ⟨0, le_rfl, by omega⟩
    | succ B ih =>
      intro hk
      by_cases hle : k ≤ cnt B
      · obtain ⟨B', hB', hcnt⟩ := ih hle; exact ⟨B', by omega, hcnt⟩
      · have := (hstep B).2; exact ⟨B + 1, le_rfl, by omega⟩
  have hfull : cnt (2 ^ n) = S.card := by
    dsimp [cnt]; congr 1; ext α
    have hlt : lsbValue (List.ofFn α) < 2 ^ n := by simpa using lsbValue_lt_two_pow (List.ofFn α)
    simp [hlt]
  obtain ⟨B', -, hB'⟩ := hreach t (2 ^ n) (hfull ▸ ht)
  exact ⟨B', hB'⟩

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness for Theorems 1.4 and 1.5**: for every
target bound `B : ℕ`, letting `(d, c)` be the parameters of `main_monotone_size_lower_bound` at
`ε = 1 / 2`, there exist `n ≥ 2`, `s ≥ n ^ d`, `t` with `s ≤ t` strictly smaller than the middle
slice size `|{α | |α| = ⌊n / 2⌋}|`, and a monotone slice function `f ∈ M_n(n / 2, s / 10, t)`
such that `Circuit_s^mon(f)` is genuinely unsatisfiable (no monotone circuit of size `s` computes
`f`) and every Sum-of-Squares refutation `π` of `Circuit_s^mon(f)` satisfies `B ≤ π.size`. -/
theorem exists_hard_slice_in_monotoneSliceHeuristicClass (B : ℕ) :
    ∃ (d : ℕ) (c : ℝ), 0 < c ∧
      ∃ (n s t : ℕ) (f : BitString n → Bool),
        2 ≤ n ∧ n ^ d ≤ s ∧ s ≤ t ∧
        t < (Finset.univ.filter fun α : BitString n ↦ weight α = n / 2).card ∧
        f ∈ monotoneSliceHeuristicClass n (n / 2) (s / 10) t ∧
        ¬ IsTwinSatisfiable (monotoneCircuitFormula s f) ∧
        (¬ ∃ C : Circuit Monotone.signature n 1, C.size < s ∧
          ∀ α, C.eval Monotone.interpretation α 0 = f α) ∧
        ∀ π : SosRefutation (monotoneCircuitFormula s f),
          Real.exp (c * (s : ℝ) ^ (2 - (1 / 2 : ℝ)) / (t : ℝ)) ≤ (π.size : ℝ) ∧
          B ≤ π.size := by
  classical
  obtain ⟨d, c, hc_pos, hsize⟩ := main_monotone_size_lower_bound (ε := 1 / 2) (by norm_num)
  let d' : ℕ := max d 3
  obtain ⟨N₁, hN₁⟩ := exists_nat_pow_lt_two_pow (6 * (d' + 4)) (d' + 2)
  let K : ℕ := ⌈(3 * (d' + 4) * ((B : ℝ) + 1)) / c⌉₊ + 1
  let n : ℕ := max (max 12 N₁) (K ^ 2)
  have hn12 : 12 ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hnK : K ^ 2 ≤ n := le_max_right _ _
  let s : ℕ := n ^ d'
  have hns : n ^ d ≤ s := Nat.pow_le_pow_right (by omega) (le_max_left d 3)
  have hs_n3 : n ^ 3 ≤ s := Nat.pow_le_pow_right (by omega) (le_max_right d 3)
  let w : ℕ := Nat.clog 2 (2 + n + s)
  let t : ℕ := 3 * s * (w + 2)
  have hst : s ≤ t := by dsimp [t]; nlinarith
  have hw_le : w + 2 ≤ (d' + 4) * n := by
    have h2ns : 2 + n + s ≤ 2 ^ (d' * n + 2) := by
      have hsn : s ≤ 2 ^ (d' * n) := by
        rw [Nat.mul_comm d' n, pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le d'
      have h1d' : 1 ≤ d' := le_trans (by decide) (le_max_right d 3)
      have h1d : n ≤ 2 ^ (d' * n) := (Nat.lt_two_pow_self (n := n)).le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left n h1d'))
      rw [show 2 ^ (d' * n + 2) = 4 * 2 ^ (d' * n) by rw [pow_add]; ring]; omega
    have : w ≤ d' * n + 2 :=
      (Nat.clog_mono_right 2 h2ns).trans_eq (Nat.clog_pow 2 _ (by decide))
    nlinarith
  have ht_ub : t ≤ 3 * (d' + 4) * n ^ (d' + 1) := by
    calc
      t = 3 * n ^ d' * (w + 2) := rfl
      _ ≤ 3 * n ^ d' * ((d' + 4) * n) := Nat.mul_le_mul_left _ hw_le
      _ = 3 * (d' + 4) * n ^ (d' + 1) := by ring
  let midSlice : Finset (BitString n) := Finset.univ.filter fun α ↦ weight α = n / 2
  have ht_lt_mid : t < midSlice.card := by
    have h1 := two_pow_le_succ_mul_card_middle_slice n
    have h2 : (n + 1) * (t + 1) ≤ 6 * (d' + 4) * n ^ (d' + 2) := by
      have hn2 : n ^ 2 ≤ n ^ (d' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      calc
        (n + 1) * (t + 1) = (n + 1) * t + (n + 1) := by ring
        _ ≤ (n + 1) * (3 * (d' + 4) * n ^ (d' + 1)) + (d' + 4) * n ^ (d' + 2) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ht_ub) (by nlinarith)
        _ = (d' + 4) * n ^ (d' + 1) * (4 * n + 3) := by ring
        _ ≤ (d' + 4) * n ^ (d' + 1) * (6 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (d' + 4) * n ^ (d' + 2) := by ring
    have hmul : (n + 1) * (t + 1) < (n + 1) * midSlice.card :=
      (h2.trans_lt (hN₁ n hnN₁)).trans_le h1
    have := Nat.lt_of_mul_lt_mul_left hmul
    omega
  obtain ⟨thresh, hthresh⟩ := exists_threshold_prefix_card midSlice ht_lt_mid.le
  set A : Finset (BitString n) := midSlice.filter fun α ↦ (bitStringEquivFin n α).val < thresh
  -- Pigeonhole over `(n / 2)`-slice functions vanishing on `midSlice \ A` (cardinality `2 ^ |A| = 2
  -- ^ t`)
  let sliceFn (g : A → Bool) (α : BitString n) : Bool :=
    toSlice (n / 2) (fun x ↦ if hx : x ∈ A then g ⟨x, hx⟩ else false) α
  have hsliceFn_inj : Function.Injective sliceFn := fun g₁ g₂ heq ↦ funext fun ⟨α, hα⟩ ↦ by
    have hwt : weight α = n / 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
    have h := congrFun heq α
    simpa [sliceFn, toSlice_of_weight_eq _ hwt, hα] using h
  have hs1 : 1 ≤ s := Nat.one_le_pow d' n (by omega)
  have hex_g : ∃ g : A → Bool, ¬ ∃ C : EncodedCircuit n s, C.IsMonotone ∧ C.eval = sliceFn g := by
    by_contra hall; push Not at hall
    let pick (g : A → Bool) : EncodedCircuit n s := Classical.choose (hall g)
    have hpick_inj : Function.Injective pick := fun g₁ g₂ h ↦ hsliceFn_inj <| by
      have h1 : (pick g₁).eval = sliceFn g₁ := (Classical.choose_spec (hall g₁)).2
      have h2 : (pick g₂).eval = sliceFn g₂ := (Classical.choose_spec (hall g₂)).2
      rw [← h1, ← h2, h]
    have hle := Fintype.card_le_of_injective pick hpick_inj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, A, hthresh] at hle
    exact not_lt_of_ge hle (card_encodedCircuit_lt n s hs1)
  obtain ⟨g₀, hg₀⟩ := hex_g
  set f := sliceFn g₀
  have hf_slice : IsSliceAt (n / 2) f := isSliceAt_toSlice (n / 2) _
  have hf_heur : f ∈ monotoneSliceHeuristicClass n (n / 2) (s / 10) t := by
    rw [mem_monotoneSliceHeuristicClass_iff]
    let cGe := geLsbCircuit n thresh
    let cZero : Circuit Boolean.signature n 1 :=
      (gateCircuit Boolean.signature (.const false)).mapInputs Fin.elim0
    let cH : Circuit Boolean.signature n 2 := Circuit.pi ![cGe, cZero]
    refine ⟨⟨hf_slice, cH, ?_, fun α hwt h0 ↦ ?_, ?_⟩⟩
    · have hsz : cH.size ≤ n + 2 := by
        simp only [cH, Circuit.size_pi, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, cZero, Circuit.mapInputs_size, gateCircuit_size]
        have := geLsbCircuit_size_le n thresh; dsimp [cGe]; omega
      have hnn : 12 * 12 ≤ n * n := Nat.mul_le_mul hn12 hn12
      have : 10 * (n + 2) ≤ n ^ 3 := by rw [show n ^ 3 = n * (n * n) by ring]; nlinarith
      omega
    · simp only [cH, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one, cGe,
        geLsbCircuit_eval, decide_eq_true_eq, cZero, Circuit.eval_mapInputs, gateCircuit_eval,
        Boolean.interpretation] at h0 ⊢
      have hnA : α ∉ A := fun hA ↦ by
        have := (Finset.mem_filter.mp hA).2; rw [bitStringEquivFin_val] at this; omega
      simp [f, sliceFn, toSlice_of_weight_eq _ hwt, hnA]
    · have heq : (Finset.univ.filter fun α : BitString n ↦
          weight α = n / 2 ∧ cH.eval Boolean.interpretation α 0 = false) = A := by
        ext α; simp [A, midSlice, cH, cGe, geLsbCircuit_eval]
      rw [heq]; exact hthresh.le
  have hunsat : ¬ IsTwinSatisfiable (monotoneCircuitFormula s f) := by
    rw [isTwinSatisfiable_monotoneCircuitFormula_iff f]; rintro ⟨-, h⟩; exact hg₀ h
  have hnocirc : ¬ ∃ C : Circuit Monotone.signature n 1, C.size < s ∧
      ∀ α, C.eval Monotone.interpretation α 0 = f α := by
    rintro ⟨C, hCs, hCf⟩; obtain ⟨E, hEm, hEf⟩ := encodedCircuit_of_monotoneCircuit C hCs
    exact hg₀ ⟨E, hEm, funext fun α ↦ (hEf α).trans (hCf α)⟩
  refine ⟨d, c, hc_pos, n, s, t, f, by omega, hns, hst, ht_lt_mid, hf_heur, hunsat, hnocirc,
    fun π ↦ ⟨hsize n (n / 2) s t (by omega) hns hst hf_heur π, ?_⟩⟩
  have hexp_lb := hsize n (n / 2) s t (by omega) hns hst hf_heur π
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqrt_s : (n : ℝ) * (K : ℝ) ≤ (s : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((n : ℝ) * (K : ℝ)) ^ 2 ≤ (s : ℝ) := by
      have : n ^ 2 * K ^ 2 ≤ s :=
        (Nat.mul_le_mul_left (n ^ 2) hnK).trans (by simpa [pow_succ] using hs_n3)
      simpa [mul_pow] using (Nat.cast_le (α := ℝ)).mpr this
    calc
      (n : ℝ) * (K : ℝ) = (((n : ℝ) * (K : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (s : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity)
          (by simpa using hsq) (by norm_num)
  have ht_le' : (t : ℝ) ≤ 3 * ((d' : ℝ) + 4) * (s : ℝ) * (n : ℝ) := by
    have : t ≤ 3 * (d' + 4) * s * n := by simpa [s, pow_succ, mul_assoc, mul_left_comm] using ht_ub
    exact_mod_cast this
  have hK_lb : 3 * ((d' : ℝ) + 4) * ((B : ℝ) + 1) ≤ c * (K : ℝ) := by
    have h1 : (3 * ((d' : ℝ) + 4) * ((B : ℝ) + 1)) / c ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [K]; push_cast; linarith)
    have := (div_le_iff₀ hc_pos).mp h1; linarith
  have harg : (B : ℝ) ≤ c * (s : ℝ) ^ (2 - (1 / 2 : ℝ)) / (t : ℝ) := by
    rw [le_div_iff₀ ht_pos]
    have hsplit : (s : ℝ) ^ (2 - (1 / 2 : ℝ)) = (s : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one]
    rw [hsplit]
    calc
      (B : ℝ) * (t : ℝ) ≤ ((B : ℝ) + 1) * (3 * ((d' : ℝ) + 4) * (s : ℝ) * (n : ℝ)) :=
          mul_le_mul (by linarith) ht_le' ht_pos.le (by positivity)
      _ = (3 * ((d' : ℝ) + 4) * ((B : ℝ) + 1)) * ((s : ℝ) * (n : ℝ)) := by ring
      _ ≤ (c * (K : ℝ)) * ((s : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_lb (by positivity)
      _ = (c * (s : ℝ)) * ((n : ℝ) * (K : ℝ)) := by ring
      _ ≤ (c * (s : ℝ)) * (s : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_s (by positivity)
      _ = c * ((s : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ)) := by ring
  have hB_le : (B : ℝ) ≤ (π.size : ℝ) :=
    (by linarith [Real.add_one_le_exp (c * (s : ℝ) ^ (2 - (1 / 2 : ℝ)) / (t : ℝ))] :
      (B : ℝ) ≤ Real.exp (c * (s : ℝ) ^ (2 - (1 / 2 : ℝ)) / (t : ℝ))).trans hexp_lb
  exact_mod_cast hB_le

end Papers.arxiv_2311_12994
