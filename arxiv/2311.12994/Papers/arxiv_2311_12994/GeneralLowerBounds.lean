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
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-of-Squares Lower Bounds for General Boolean Circuits

This module formalizes Section 4 of Per Austrin and Kilian Risse, *"Sum-of-Squares Lower Bounds for
the Minimum Circuit Size Problem"* (arXiv:2311.12994): the Figure 1 selector-and-iterative-XOR
restriction lemma (Lemma 4.1, `lem:restriction`), the `Ω(s^{1-ε})` Sum-of-Squares degree lower
bound (Theorem 1.1, `thm:main-degree`), the `exp(Ω(s^{2-ε} / t))` Sum-of-Squares size lower bound
for errorless heuristic functions `f ∈ F_n(s / 2, t)` (Theorem 1.3, `thm:main-size`), and an
unconditional non-degenerate hard-function witness in `F_n(s / 2, t)`.

## Main results

* `Papers.«arxiv-2311.12994».exists_general_restriction_of_selectors`,
  `Papers.«arxiv-2311.12994».exists_general_restriction`: Lemma 4.1 (`lem:restriction`, Figure 1).
* `Papers.«arxiv-2311.12994».main_degree_lower_bound`: Theorem 1.1 (`thm:main-degree`).
* `Papers.«arxiv-2311.12994».main_size_lower_bound`: Theorem 1.3 (`thm:main-size`).
* `Papers.«arxiv-2311.12994».exists_hard_function_in_heuristicClass`: unconditional non-degenerate
  hard function witness in `F_n(s / 2, t)` with unsatisfiable `Circuit_s(f)`.

## References

* P. Austrin and K. Risse, *Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem*,
  arXiv:2311.12994, 2023, Sections 1.1 and 4.
-/

public section

namespace Papers.arxiv_2311_12994

open Cslib Cslib.Circuits MvPolynomial PaperLib PaperLib.ParvareshVardy PaperLib.ProofComplexity

/-! ### Section 4: Figure 1 Iterative XOR Chain and Lemma 4.1 (`lem:restriction`) -/

private theorem addDeMorganXorChain {n m g k : ℕ} (hk : 1 ≤ k)
    (adjRel : BitString n → Fin m → Prop)
    (hdeg : ∀ α : BitString n, (bipartiteNeighbors adjRel α).card ≤ k)
    (c1 : BitString n → Bool) (P : SymProg n m g) (hsnd : P.Sound) (hdep : P.DependsOn k)
    (varG : Fin m → Fin g) (hvar : ∀ β α j, (P.inst β).evalGate α (varG j) = β j)
    (selW : Fin m → SymWire n m g)
    (hsel : ∀ β α j, P.evalSymWire β α (selW j) =
      @decide (adjRel α j) (Classical.propDecidable _))
    (nc1G zeroG : Fin g) (hnc1 : ∀ β α, (P.inst β).evalGate α nc1G = !(c1 α))
    (hzero : ∀ β α, (P.inst β).evalGate α zeroG = false) :
    ∀ (r : ℕ), r ≤ m →
      ∃ (Q : SymProg n m (g + 6 * r)) (cur : Fin (g + 6 * r)),
        Q.Sound ∧ Q.DependsOn k ∧
        (∀ (t : ℕ) (ht : t < g), Q.wire ⟨t, by omega⟩ = P.wire ⟨t, ht⟩) ∧
        (∀ β α (t : ℕ) (ht : t < g),
          (Q.inst β).evalGate α ⟨t, by omega⟩ = (P.inst β).evalGate α ⟨t, ht⟩) ∧
        (∀ β α, (Q.inst β).evalGate α cur =
          if c1 α then false else subsetParity (prefixNeighbors adjRel α r) β) ∧
        Q.freeCount = P.freeCount +
          4 * ∑ α ∈ Finset.univ.filter (fun α : BitString n ↦ c1 α = false),
            (prefixNeighbors adjRel α r).card := by
  classical
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨P, zeroG, hsnd, hdep, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      fun β α ↦ by simp [hzero β α], by simp⟩
  | succ r ih =>
    intro hr
    obtain ⟨Q₀, cur, hs₀, hd₀, hw₀, he₀, hcur₀, hf₀⟩ := ih (by omega)
    let jr : Fin m := ⟨r, hr⟩
    let act (α : BitString n) : Bool := !(c1 α) && decide (adjRel α jr)
    let wSel0 : SymWire n m (g + 6 * r) := (selW jr).castLE (by omega)
    let gNc1 : Fin (g + 6 * r) := ⟨nc1G.val, by omega⟩
    let gVar : Fin (g + 6 * r) := ⟨(varG jr).val, by omega⟩
    have hwSel0 : ∀ β α, Q₀.evalSymWire β α wSel0 = decide (adjRel α jr) := fun β α ↦ by
      rw [← hsel β α jr]
      dsimp only [wSel0]
      cases selW jr with
      | const _ => rfl
      | param _ _ => rfl
      | input _ => rfl
      | gate u => exact he₀ β α u.val u.isLt
    have hact_card :
        (Finset.univ.filter fun α : BitString n ↦ act α = true).card =
        ∑ α ∈ Finset.univ.filter (fun α : BitString n ↦ c1 α = false),
          if decide (adjRel α jr) then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1; ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, act, Bool.and_eq_true,
        Bool.not_eq_true']
    have hdepN : ∀ (f₁ f₂ : (Fin m → Bool) → BitString n → Bool) (gop : EncGateOp),
        (∀ α β₁ β₂, (∀ i ∈ bipartiteNeighbors adjRel α, β₁ i = β₂ i) →
          f₁ β₁ α = f₁ β₂ α ∧ f₂ β₁ α = f₂ β₂ α) →
        ∀ α, ∃ S : Finset (Fin m), S.card ≤ k ∧
          ∀ β₁ β₂ : Fin m → Bool, (∀ i ∈ S, β₁ i = β₂ i) →
            gop.eval (f₁ β₁ α) (f₂ β₁ α) = gop.eval (f₁ β₂ α) (f₂ β₂ α) :=
      fun f₁ f₂ gop hf α ↦ ⟨bipartiteNeighbors adjRel α, hdeg α, fun β₁ β₂ hβ ↦ by
        obtain ⟨h1, h2⟩ := hf α β₁ β₂ hβ; rw [h1, h2]⟩
    -- Gate 1: `sel'_r = AND(wSel0, .gate gNc1)` (`act α`)
    let Q₁ := Q₀.snoc .and wSel0 (.gate gNc1) fun α ↦ .const (act α)
    have he₁_val : ∀ β α, EncGateOp.and.eval (Q₀.evalSymWire β α wSel0)
        (Q₀.evalSymWire β α (.gate gNc1)) = act α := fun β α ↦ by
      rw [EncGateOp.eval_eq_match, hwSel0]
      simp only [SymProg.evalSymWire_eq_match, gNc1, he₀ β α nc1G.val nc1G.isLt, hnc1, act]
      exact Bool.and_comm _ _
    have hi₁ := Q₀.snoc_invariants .and wSel0 (.gate gNc1) (fun α ↦ .const (act α)) hs₀ hd₀ he₁_val
      (fun α ↦ ⟨∅, Nat.zero_le k, fun β₁ β₂ _ ↦ (he₁_val β₁ α).trans (he₁_val β₂ α).symm⟩)
    -- Gate 2: `p_r = AND(last, varG jr)` (`act α && β jr`)
    let Q₂ := Q₁.snoc .and (.gate (Fin.last _)) (.gate ⟨gVar.val, by omega⟩)
      fun α ↦ if act α then .param jr false else .const false
    have hp_val : ∀ β α, EncGateOp.and.eval (Q₁.evalSymWire β α (.gate (Fin.last _)))
        (Q₁.evalSymWire β α (.gate ⟨gVar.val, by omega⟩)) = (act α && β jr) := fun β α ↦ by
      rw [EncGateOp.eval_eq_match]
      dsimp only [SymProg.evalSymWire_eq_match, Q₁, gVar]
      rw [Q₀.snoc_evalGate_last, he₁_val, Q₀.snoc_evalGate_lt _ _ _ _ β α (by omega),
        he₀ β α (varG jr).val (varG jr).isLt, hvar]
    have hi₂ := Q₁.snoc_invariants .and (.gate (Fin.last _)) (.gate ⟨gVar.val, by omega⟩)
      (fun α ↦ if act α then .param jr false else .const false) hi₁.1 hi₁.2.1
      (fun β α ↦ by cases ha : act α <;> simp [hp_val, ha])
      (fun α ↦ ⟨{jr}, by simpa using hk, fun β₁ β₂ hβ ↦ by
        simp [hp_val, hβ jr (Finset.mem_singleton_self jr)]⟩)
    have hcur_dep : ∀ α (β₁ β₂ : Fin m → Bool),
        (∀ i ∈ bipartiteNeighbors adjRel α, β₁ i = β₂ i) →
        ((Q₀.inst β₁).evalGate α cur = (Q₀.inst β₂).evalGate α cur) ∧
        ((act α && β₁ jr) = (act α && β₂ jr)) := fun α β₁ β₂ hβ ↦ by
      refine ⟨?_, ?_⟩
      · rw [hcur₀, hcur₀]
        split_ifs
        · rfl
        · exact subsetParity_congr _ fun i hi ↦ hβ i (prefixNeighbors_subset adjRel α r hi)
      · by_cases ha : adjRel α jr
        · rw [hβ jr (by simp [mem_bipartiteNeighbors, ha])]
        · simp [act, ha]
    -- Gate 3: `u_r = OR(cur, p_r)`
    let cur₂ : Fin (g + 6 * r + 2) := ⟨cur.val, by omega⟩
    let p₂ : Fin (g + 6 * r + 2) := Fin.last (g + 6 * r + 1)
    let Q₃ := Q₂.snoc .or (.gate cur₂) (.gate p₂) fun α ↦ if act α then .free else .copy cur₂
    have hcur₂ : ∀ β α, (Q₂.inst β).evalGate α cur₂ = (Q₀.inst β).evalGate α cur := fun β α ↦
      (Q₁.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (Q₀.snoc_evalGate_lt _ _ _ _ β α cur.isLt)
    have hp₂ : ∀ β α, (Q₂.inst β).evalGate α p₂ = (act α && β jr) := fun β α ↦
      (Q₁.snoc_evalGate_last _ _ _ _ β α).trans (hp_val β α)
    have hi₃ := Q₂.snoc_invariants .or (.gate cur₂) (.gate p₂)
      (fun α ↦ if act α then .free else .copy cur₂) hi₂.1 hi₂.2.1
      (fun β α ↦ by cases ha : act α <;> simp [EncGateOp.eval_eq_match,
        SymProg.evalSymWire_eq_match, hp₂, ha])
      (hdepN (fun β α ↦ Q₂.evalSymWire β α (.gate cur₂))
        (fun β α ↦ Q₂.evalSymWire β α (.gate p₂)) .or fun α β₁ β₂ hβ ↦ by
          simp only [SymProg.evalSymWire_eq_match, hcur₂, hp₂]; exact hcur_dep α β₁ β₂ hβ)
    -- Gate 4: `v_r = AND(cur, p_r)`
    let cur₃ : Fin (g + 6 * r + 3) := ⟨cur.val, by omega⟩
    let p₃ : Fin (g + 6 * r + 3) := ⟨g + 6 * r + 1, by omega⟩
    let Q₄ := Q₃.snoc .and (.gate cur₃) (.gate p₃) fun α ↦ if act α then .free else .const false
    have hcur₃ : ∀ β α, (Q₃.inst β).evalGate α cur₃ = (Q₀.inst β).evalGate α cur := fun β α ↦
      (Q₂.snoc_evalGate_lt _ _ _ _ β α cur₂.isLt).trans (hcur₂ β α)
    have hp₃ : ∀ β α, (Q₃.inst β).evalGate α p₃ = (act α && β jr) := fun β α ↦
      (Q₂.snoc_evalGate_lt _ _ _ _ β α p₂.isLt).trans (hp₂ β α)
    have hi₄ := Q₃.snoc_invariants .and (.gate cur₃) (.gate p₃)
      (fun α ↦ if act α then .free else .const false) hi₃.1 hi₃.2.1
      (fun β α ↦ by cases ha : act α <;> simp [EncGateOp.eval_eq_match,
        SymProg.evalSymWire_eq_match, hp₃, ha])
      (hdepN (fun β α ↦ Q₃.evalSymWire β α (.gate cur₃))
        (fun β α ↦ Q₃.evalSymWire β α (.gate p₃)) .and fun α β₁ β₂ hβ ↦ by
          simp only [SymProg.evalSymWire_eq_match, hcur₃, hp₃]; exact hcur_dep α β₁ β₂ hβ)
    -- Gate 5: `q_r = NEG(v_r, false)`
    let v₄ : Fin (g + 6 * r + 4) := Fin.last (g + 6 * r + 3)
    let Q₅ := Q₄.snoc .neg (.gate v₄) (.const false) fun α ↦ if act α then .free else .const true
    have hv₄ : ∀ β α, (Q₄.inst β).evalGate α v₄ =
        ((Q₀.inst β).evalGate α cur && (act α && β jr)) := fun β α ↦ by
      dsimp only [Q₄, v₄]; rw [Q₃.snoc_evalGate_last]
      simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcur₃, hp₃]
    have hi₅ := Q₄.snoc_invariants .neg (.gate v₄) (.const false)
      (fun α ↦ if act α then .free else .const true) hi₄.1 hi₄.2.1
      (fun β α ↦ by cases ha : act α <;> simp [EncGateOp.eval_eq_match,
        SymProg.evalSymWire_eq_match, hv₄, ha])
      (hdepN (fun β α ↦ Q₄.evalSymWire β α (.gate v₄))
        (fun β α ↦ Q₄.evalSymWire β α (.const false)) .neg fun α β₁ β₂ hβ ↦ by
          obtain ⟨h1, h2⟩ := hcur_dep α β₁ β₂ hβ
          exact ⟨by simp [SymProg.evalSymWire_eq_match, hv₄, h1, h2], rfl⟩)
    -- Gate 6: `χ_{r+1} = AND(u_r, q_r)`
    let u₅ : Fin (g + 6 * r + 5) := ⟨g + 6 * r + 2, by omega⟩
    let q₅ : Fin (g + 6 * r + 5) := Fin.last (g + 6 * r + 4)
    let cur₅ : Fin (g + 6 * r + 5) := ⟨cur.val, by omega⟩
    let Q₆ := Q₅.snoc .and (.gate u₅) (.gate q₅) fun α ↦ if act α then .free else .copy cur₅
    have hu₅ : ∀ β α, (Q₅.inst β).evalGate α u₅ =
        ((Q₀.inst β).evalGate α cur || (act α && β jr)) := fun β α ↦ by
      dsimp only [Q₅, Q₄, Q₃, u₅]
      refine (Q₄.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₃.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans ?_)
      exact (Q₂.snoc_evalGate_last _ _ _ _ β α).trans
        (by simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hcur₂, hp₂])
    have hq₅ : ∀ β α, (Q₅.inst β).evalGate α q₅ =
        !((Q₀.inst β).evalGate α cur && (act α && β jr)) := fun β α ↦ by
      dsimp only [Q₅, q₅]; rw [Q₄.snoc_evalGate_last]
      simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hv₄]
    have hcur₅ : ∀ β α, (Q₅.inst β).evalGate α cur₅ = (Q₀.inst β).evalGate α cur := fun β α ↦
      (Q₄.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₃.snoc_evalGate_lt _ _ _ _ β α cur₃.isLt).trans (hcur₃ β α))
    have hxor_eq : ∀ a b : Bool, ((a || b) && !(a && b)) = xor a b := by decide
    have hi₆ := Q₅.snoc_invariants .and (.gate u₅) (.gate q₅)
      (fun α ↦ if act α then .free else .copy cur₅) hi₅.1 hi₅.2.1
      (fun β α ↦ by
        cases ha : act α <;> simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hu₅, hq₅,
          hcur₅, ha])
      (hdepN (fun β α ↦ Q₅.evalSymWire β α (.gate u₅))
        (fun β α ↦ Q₅.evalSymWire β α (.gate q₅)) .and fun α β₁ β₂ hβ ↦ by
          obtain ⟨h1, h2⟩ := hcur_dep α β₁ β₂ hβ
          exact ⟨by simp [SymProg.evalSymWire_eq_match, hu₅, h1, h2],
            by simp [SymProg.evalSymWire_eq_match, hq₅, h1, h2]⟩)
    have hlen : g + 6 * r + 6 = g + 6 * (r + 1) := by ring
    refine ⟨hlen ▸ Q₆, ⟨g + 6 * r + 5, by omega⟩, ?_⟩
    cases hlen
    refine ⟨hi₆.1, hi₆.2.1, fun t ht ↦ ?_, fun β α t ht ↦ ?_, fun β α ↦ ?_, ?_⟩
    · have h0 : t < g + 6 * r := by omega
      simp only [Q₆, Q₅, Q₄, Q₃, Q₂, Q₁, SymProg.snoc_wire_eq_dite, show t < g + 6 * r + 5 by omega,
        show t < g + 6 * r + 4 by omega, show t < g + 6 * r + 3 by omega,
        show t < g + 6 * r + 2 by omega, show t < g + 6 * r + 1 by omega, h0, ↓reduceDIte]
      exact hw₀ t ht
    · exact (Q₅.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₄.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₃.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₂.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₁.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        ((Q₀.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans (he₀ β α t ht))))))
    · change ((Q₅.snoc _ _ _ _).inst β).evalGate α (Fin.last (g + 6 * r + 5)) = _
      rw [Q₅.snoc_evalGate_last]
      simp only [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match, hu₅, hq₅, hxor_eq, hcur₀,
        prefixNeighbors_succ adjRel α hr]
      cases hc : c1 α <;> cases hd : decide (adjRel α jr)
      · simp [act, hc, hd]
      · simp [act, jr, hc, hd, subsetParity_insert (not_mem_prefixNeighbors_self adjRel α hr)]
      · simp [act, hc, hd]
      · simp [act, hc, hd]
    · have hfr_ite : ∀ {g' : ℕ} (s0 : BitString n → SymOutSpec m g'),
          (∀ α, (s0 α).isFree = false) →
          (Finset.univ.filter fun α : BitString n ↦
            (if act α then SymOutSpec.free else s0 α).isFree = true).card =
          (Finset.univ.filter fun α : BitString n ↦ act α = true).card := fun s0 hs0 ↦ by
        congr 1; ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases ha : act α
        · simp [hs0 α]
        · rfl
      have hf1 : Q₁.freeCount = Q₀.freeCount := by
        simpa [SymOutSpec.isFree_eq_match] using hi₁.2.2.2
      have hf2 : Q₂.freeCount = Q₁.freeCount := by
        rw [hi₂.2.2.2]
        have : (Finset.univ.filter fun α : BitString n ↦
            (if act α then SymOutSpec.param jr false
              else .const false : SymOutSpec m (g + 6 * r + 1)).isFree = true) = ∅ := by
          ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; cases act α <;> intro h <;> nomatch h
        simp [this]
      have hcard_step : ∀ α : BitString n,
          (prefixNeighbors adjRel α (r + 1)).card =
            (prefixNeighbors adjRel α r).card +
              (if decide (adjRel α jr) then 1 else 0) := fun α ↦ by
        rw [prefixNeighbors_succ adjRel α hr]
        split_ifs
        · rw [Finset.card_insert_of_notMem (not_mem_prefixNeighbors_self adjRel α hr)]
        · simp
      simp_rw [hcard_step, Finset.sum_add_distrib]
      rw [hi₆.2.2.2, hfr_ite _ (fun _ ↦ rfl), hi₅.2.2.2, hfr_ite _ (fun _ ↦ rfl),
          hi₄.2.2.2, hfr_ite _ (fun _ ↦ rfl), hi₃.2.2.2, hfr_ite _ (fun _ ↦ rfl),
          hf2, hf1, hf₀, hact_card]
      ring

/-- **Figure 1 Restriction Lemma with Explicit Selector Circuits** (quantitative form of Lemma 4.1,
`lem:restriction`,
  `de-morgan-lb.tex:20-173`): given a bipartite graph `adjRel : BitString n → Fin m →
Prop` with left degrees `≤ k` (`k ≥ 1`), selector circuits `sel j` of size `≤ S_sel` computing
`adjRel(·, j)`, any `s` with `s / 2 + m * (S_sel + 7) + 4 ≤ s`, and any heuristic circuit
`H : HeuristicCircuit (s / 2) t f`, there exists a natural, `m`-independent, `k`-determined
variable substitution `ρ` for `Circuit_s(f)` with output polynomial `f(α)` when `C_f(α) ≠ ⊥` and
`⊕_{i ∈ N(α)} y_i` when `C_f(α) = ⊥`, leaving at most `m + 4 * t * k` active twin variables. -/
theorem exists_general_restriction_of_selectors {n m k t s S_sel : ℕ} (hk : 1 ≤ k)
    (adjRel : BitString n → Fin m → Prop)
    (hdeg : ∀ α : BitString n, (bipartiteNeighbors adjRel α).card ≤ k)
    (sel : Fin m → Circuit Boolean.signature n 1)
    (hsel : ∀ j : Fin m, (sel j).size ≤ S_sel ∧
      ∀ α : BitString n, (sel j).eval Boolean.interpretation α 0 =
        @decide (adjRel α j) (Classical.propDecidable _))
    (hs : s / 2 + m * (S_sel + 7) + 4 ≤ s)
    {f : BitString n → Bool} (H : HeuristicCircuit (s / 2) t f) :
    ∃ (ρ : VarSubst (CircuitVar n s)) (Y : Fin m ↪ CircuitVar n s)
      (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
      (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ)
      (U : Finset (CircuitVar n s)),
      IsNaturalSubst ρ ∧
      IsMIndependent ρ Y ∧
      IsKDetermined ρ k Y gout gin ∧
      (∀ α : BitString n, gout ⟨s - 1, by omega⟩ α =
        if H.circuit.eval Boolean.interpretation α 0 then boolConst (f α)
        else xorBoolPoly (bipartiteNeighbors adjRel α)) ∧
      U.card ≤ m + 4 * t * k ∧
      (∀ p ∈ ρ.restrict (circuitFormula s f), ∀ l ∈ p.vars, l.1 ∈ U) ∧
      (∀ u ∈ U, ∀ b : Bool, boolAxiom ℝ (u, b) ∈ ρ.restrict (circuitFormula s f)) ∧
      (∀ p ∈ ρ.restrict (circuitFormula s f), p.totalDegree ≤ 3) := by
  classical
  let c1 (α : BitString n) : Bool := H.circuit.eval Boolean.interpretation α 0
  let c2 (α : BitString n) : Bool := H.circuit.eval Boolean.interpretation α 1
  -- Step 1: `m` variable gates `g_var j`
  let P₀ : SymProg n m 0 := SymProg.empty n m
  have hsP₀ : P₀.Sound := fun _ _ v ↦ v.elim0
  have hdP₀ : P₀.DependsOn k := fun _ v ↦ v.elim0
  have h1 := addParamGates_spec hk false m le_rfl P₀ hsP₀ hdP₀
  set P₁ : SymProg n m (0 + m) := addParamGates false m le_rfl P₀
  obtain ⟨hs₁, hd₁, hf₁, -, -, -, hj₁⟩ := h1
  -- Step 2: append heuristic circuit `H.circuit`
  have h2 := P₁.appendProgram_spec (k := k) H.circuit.program hs₁ hd₁
  set P₂ := P₁.appendProgram H.circuit.program
  obtain ⟨hs₂, hd₂, hf₂, hw₂, he₂, htr₂, -⟩ := h2
  let wC1 : SymWire n m ((0 + m) + H.circuit.size) :=
    SymProg.ofProgramWire m (0 + m) (H.circuit.outputs 0)
  let wC2 : SymWire n m ((0 + m) + H.circuit.size) :=
    SymProg.ofProgramWire m (0 + m) (H.circuit.outputs 1)
  -- Step 3: append `nc1 = ¬wC1` and `zero = OR(false, false)`
  let P₃ := P₂.snoc .neg wC1 (.const false) fun α ↦ .const (!(c1 α))
  have hi₃ := P₂.snoc_invariants .neg wC1 (.const false) (fun α ↦ .const (!(c1 α))) hs₂ hd₂
    (fun β α ↦ by rw [EncGateOp.eval_eq_match]; dsimp only [wC1, c1, Circuit.eval]; rw [htr₂]; rfl)
    (fun α ↦ ⟨∅, Nat.zero_le k, fun _ _ _ ↦ by simp [EncGateOp.eval_eq_match, htr₂, wC1]⟩)
  let P₄ := P₃.snoc .or (.const false) (.const false) fun _ ↦ .const false
  have hi₄ := P₃.snoc_invariants .or (.const false) (.const false) (fun _ ↦ .const false)
    hi₃.1 hi₃.2.1 (fun _ _ ↦ rfl) (fun _ ↦ ⟨∅, Nat.zero_le k, fun _ _ _ ↦ rfl⟩)
  let g₄ := (0 + m) + H.circuit.size + 1 + 1
  have hf₄ : P₄.freeCount = 0 := by
    have h0 : P₀.freeCount = 0 := by simp [P₀, SymProg.freeCount_empty]
    have h3 : P₃.freeCount = P₂.freeCount := by rw [hi₃.2.2.2]; simp [SymOutSpec.isFree_eq_match]
    have h4 : P₄.freeCount = P₃.freeCount := by rw [hi₄.2.2.2]; simp [SymOutSpec.isFree_eq_match]
    omega
  -- Step 4: append all `m` selector circuits `sel j`
  obtain ⟨g₅, P₅, selOut, hgg₅, hsz₅, hs₅, hd₅, hf₅, -, hw₅, he₅, hout₅⟩ :=
    appendCircuitFamily_spec P₄ hi₄.1 hi₄.2.1 m sel (fun j ↦ (hsel j).1)
  have hvar₅ : ∀ β α (j : Fin m), (P₅.inst β).evalGate α ⟨j.val, by omega⟩ = β j := fun β α j ↦ by
    rw [he₅ β α j.val (by omega)]
    have hlt3 : j.val < (0 + m) + H.circuit.size + 1 := by omega
    have hlt2 : j.val < (0 + m) + H.circuit.size := by omega
    have hlt1 : j.val < 0 + m := by omega
    exact (P₃.snoc_evalGate_lt _ _ _ _ β α hlt3).trans
      ((P₂.snoc_evalGate_lt _ _ _ _ β α hlt2).trans
      ((he₂ β α j.val hlt1).trans (by simpa using (hj₁ j.val j.isLt).2 β α)))
  have hnc1₅ : ∀ β α,
      (P₅.inst β).evalGate α ⟨(0 + m) + H.circuit.size, by omega⟩ = !(c1 α) := fun β α ↦ by
    rw [he₅ β α _ (by omega)]
    exact (P₃.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
      ((P₂.snoc_evalGate_last _ _ _ _ β α).trans
        (by rw [EncGateOp.eval_eq_match]; dsimp only [wC1, c1, Circuit.eval]; rw [htr₂]; rfl))
  have hzero₅ : ∀ β α,
      (P₅.inst β).evalGate α ⟨(0 + m) + H.circuit.size + 1, by omega⟩ = false := fun β α ↦ by
    rw [he₅ β α _ (by omega)]
    exact P₃.snoc_evalGate_last _ _ _ _ β α
  have hsel₅ : ∀ β α (j : Fin m),
      P₅.evalSymWire β α (selOut j 0) = decide (adjRel α j) := fun β α j ↦
    (hout₅ β α j 0).trans (by simpa using (hsel j).2 α)
  -- Step 5: append iterative XOR chain of length `m`
  obtain ⟨P₆, chiM, hs₆, hd₆, hw₆, he₆, hchi₆, hf₆⟩ :=
    addDeMorganXorChain hk adjRel hdeg c1 P₅ hs₅ hd₅
      (fun j ↦ ⟨j.val, by omega⟩) hvar₅ (fun j ↦ selOut j 0) hsel₅
      ⟨(0 + m) + H.circuit.size, by omega⟩ ⟨(0 + m) + H.circuit.size + 1, by omega⟩
      hnc1₅ hzero₅ m le_rfl
  -- Step 6: append final 2 combine gates `hval = AND(wC1, wC2)` and `out = OR(chiM, hval)`
  let wC1_6 : SymWire n m (g₅ + 6 * m) := wC1.castLE (by omega)
  let wC2_6 : SymWire n m (g₅ + 6 * m) := wC2.castLE (by omega)
  have hwC_ev : ∀ β α (o : Fin 2),
      P₆.evalSymWire β α ((SymProg.ofProgramWire m (0 + m) (H.circuit.outputs o)).castLE
        (by omega)) = H.circuit.eval Boolean.interpretation α o := fun β α o ↦ by
    change _ = H.circuit.program.trace Boolean.interpretation α (H.circuit.outputs o)
    rw [← htr₂ β α (H.circuit.outputs o)]
    cases H.circuit.outputs o with
    | input _ => rfl
    | gate u =>
      exact (he₆ β α _ (by omega)).trans
        ((he₅ β α _ (by omega)).trans
        ((P₃.snoc_evalGate_lt _ _ _ _ β α (by omega)).trans
        (P₂.snoc_evalGate_lt _ _ _ _ β α (by omega))))
  let P₇ := P₆.snoc .and wC1_6 wC2_6 fun α ↦ .const (c1 α && c2 α)
  have hv₇ : ∀ β α, EncGateOp.and.eval (P₆.evalSymWire β α wC1_6)
      (P₆.evalSymWire β α wC2_6) = (c1 α && c2 α) := fun β α ↦ by
    rw [EncGateOp.eval_eq_match]
    dsimp only [wC1_6, wC2_6, wC1, wC2, c1, c2]
    rw [hwC_ev β α 0, hwC_ev β α 1]
  have hi₇ := P₆.snoc_invariants .and wC1_6 wC2_6 (fun α ↦ .const (c1 α && c2 α)) hs₆ hd₆ hv₇
    (fun α ↦ ⟨∅, Nat.zero_le k, fun β₁ β₂ _ ↦ (hv₇ β₁ α).trans (hv₇ β₂ α).symm⟩)
  let chiM₇ : Fin (g₅ + 6 * m + 1) := ⟨chiM.val, by omega⟩
  let hval₇ : Fin (g₅ + 6 * m + 1) := Fin.last (g₅ + 6 * m)
  let P₈ := P₇.snoc .or (.gate chiM₇) (.gate hval₇)
    fun α ↦ if c1 α then .const (f α) else .copy chiM₇
  have hout_val : ∀ β α,
      EncGateOp.or.eval (P₇.evalSymWire β α (.gate chiM₇))
        (P₇.evalSymWire β α (.gate hval₇)) =
      if c1 α then f α else subsetParity (bipartiteNeighbors adjRel α) β := fun β α ↦ by
    rw [EncGateOp.eval_eq_match]
    dsimp only [SymProg.evalSymWire_eq_match, P₇, chiM₇, hval₇]
    rw [P₆.snoc_evalGate_lt _ _ _ _ β α chiM.isLt, hchi₆, prefixNeighbors_full,
      P₆.snoc_evalGate_last, hv₇]
    cases hc : c1 α
    · simp
    · simp [c2, H.sound α hc]
  have hi₈ := P₇.snoc_invariants .or (.gate chiM₇) (.gate hval₇)
    (fun α ↦ if c1 α then .const (f α) else .copy chiM₇) hi₇.1 hi₇.2.1
    (fun β α ↦ by
      have hv := hout_val β α
      cases hc : c1 α
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        refine hv.trans ?_
        dsimp only [P₇, chiM₇]
        rw [P₆.snoc_evalGate_lt _ _ _ _ β α chiM.isLt, hchi₆, prefixNeighbors_full]
        simp [hc]
      · simpa [hc] using hv)
    (fun α ↦ ⟨bipartiteNeighbors adjRel α, hdeg α, fun β₁ β₂ hβ ↦ by
      rw [hout_val, hout_val]
      split_ifs
      · rfl
      · exact subsetParity_congr _ hβ⟩)
  -- Step 7: pad `P₈` to target size `s` and apply `SymCircuit.restriction_spec`
  let g₈ := g₅ + 6 * m + 1 + 1
  have hg₈_le : g₈ ≤ s := by
    have := H.size_le
    calc
      g₈ ≤ (g₄ + m * S_sel) + 6 * m + 2 := by omega
      _ = H.circuit.size + m * (S_sel + 7) + 4 := by dsimp [g₄]; ring
      _ ≤ s / 2 + m * (S_sel + 7) + 4 := by omega
      _ ≤ s := hs
  let pGate : Fin m ↪ Fin g₈ :=
    ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hpGate : ∀ j : Fin m, P₈.wire (pGate j) true = .param j false := fun j ↦ by
    have h7 : j.val < g₅ + 6 * m + 1 := by omega
    have h6 : j.val < g₅ + 6 * m := by omega
    have h5 : j.val < g₅ := by omega
    have h4 : j.val < g₄ := by omega
    have h3 : j.val < (0 + m) + H.circuit.size + 1 := by omega
    have h2' : j.val < (0 + m) + H.circuit.size := by omega
    have h1' : j.val < 0 + m := by omega
    change P₈.wire ⟨j.val, by omega⟩ true = .param j false
    dsimp only [P₈, P₇]
    simp only [SymProg.snoc_wire_eq_dite, h7, h6, ↓reduceDIte]
    rw [hw₆ j.val h5, hw₅ j.val h4]
    dsimp only [P₄, P₃]
    simp only [SymProg.snoc_wire_eq_dite, h3, h2', ↓reduceDIte]
    rw [hw₂ j.val h1']
    have hweq : ∀ {a b : ℕ} (hab : a = b) (ha : a < 0 + m) (hb : b < 0 + m),
        P₁.wire ⟨a, ha⟩ true = .param j false → P₁.wire ⟨b, hb⟩ true = .param j false := by
      rintro _ _ rfl _ _ h; exact h
    exact hweq (zero_add j.val) _ h1' (hj₁ j.val j.isLt).1
  have hpad := P₈.toSymCircuit_spec (by omega) pGate hpGate hg₈_le hi₈.1 hi₈.2.1
  set S := P₈.toSymCircuit (by omega) pGate hpGate s hg₈_le
  obtain ⟨hsS, ⟨deps, hdc, hdeq⟩, houtS, -, hfrS⟩ := hpad
  have hcert := S.restriction_spec (by omega) hk hsS deps hdc hdeq
  obtain ⟨hnat, hind, hkd, -, hcardU, hfU⟩ := hcert
  have hfr₈ : P₈.freeCount ≤ 4 * t * k := by
    have hf7 : P₇.freeCount = P₆.freeCount := by simpa [SymOutSpec.isFree_eq_match] using hi₇.2.2.2
    have hf8 : P₈.freeCount = P₇.freeCount := by
      rw [hi₈.2.2.2]
      have : (Finset.univ.filter fun α : BitString n ↦
          (if c1 α then SymOutSpec.const (f α)
            else .copy chiM₇ : SymOutSpec m (g₅ + 6 * m + 1)).isFree = true) = ∅ := by
        ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; cases c1 α <;> intro h <;> nomatch h
      simp [this]
    rw [hf8, hf7, hf₆, hf₅, hf₄, zero_add]
    have hsum : ∑ α ∈ Finset.univ.filter (fun α : BitString n ↦ c1 α = false),
        (prefixNeighbors adjRel α m).card ≤ t * k := by
      calc
        ∑ α ∈ Finset.univ.filter (fun α : BitString n ↦ c1 α = false),
            (prefixNeighbors adjRel α m).card
            ≤ ∑ _α ∈ Finset.univ.filter (fun α : BitString n ↦ c1 α = false), k :=
              Finset.sum_le_sum fun α _ ↦ by rw [prefixNeighbors_full]; exact hdeg α
        _ = (Finset.univ.filter fun α : BitString n ↦ c1 α = false).card * k := by simp
        _ ≤ t * k := Nat.mul_le_mul_right k H.bot_card_le
    linarith
  refine ⟨S.toSubst, S.paramVar, _, _, S.activeSet, hnat, hind, hkd, fun α ↦ ?_,
    hcardU.trans (by omega), (hfU f).1, (hfU f).2.1, (hfU f).2.2⟩
  have hlast_ev : ∀ β : Fin m → Bool,
      (S.inst β).evalGate α ⟨s - 1, by omega⟩ =
        if c1 α then f α else subsetParity (bipartiteNeighbors adjRel α) β := fun β ↦ by
    rw [houtS β α]
    have hfin : (⟨g₈ - 1, by omega⟩ : Fin g₈) = Fin.last (g₅ + 6 * m + 1) :=
      Fin.ext (by simp [g₈, Fin.last])
    rw [hfin]
    exact (P₇.snoc_evalGate_last _ _ _ _ β α).trans (hout_val β α)
  cases hc : c1 α
  · simp only [c1] at hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact boolFuncOnPoly_eq_xorBoolPoly _ _ (hdeq α _) fun β ↦ by simpa [c1, hc] using hlast_ev β
  · simp only [c1] at hc; simp only [hc, ↓reduceIte]
    exact boolFuncOnPoly_eq_const _ (f α) fun β ↦ by simpa [c1, hc] using hlast_ev β

/-- **Lemma 4.1** (`lem:restriction`, `de-morgan-lb.tex:20-40`): for every explicit bipartite graph
family `G` (`G.leftSize (2 ^ n) = 2 ^ n`), there is a constant `C > 0` depending only on the
explicitness of `G` such that for all `k, m, n, t ≥ 0` with `1 ≤ n`, `1 ≤ m ≤ 2 ^ n`, `1 ≤ k`,
`G.rightSize (2 ^ n) = m`, `G.leftDeg (2 ^ n) ≤ k`, every `s ≥ C * m * n ^ C * k ^ C`, and every
`f ∈ F_n(s / 2, t)` witnessed by `H`, there is a natural, `m`-independent, `k`-determined
substitution `ρ` for `Circuit_s(f)` with the exact output polynomial of Lemma 4.1 over at most
`m + 4 * t * k = O(t * k + m)` active variables. -/
theorem exists_general_restriction (G : ExplicitBipartiteFamily) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (k m n t : ℕ), 1 ≤ n → 1 ≤ m → m ≤ 2 ^ n → 1 ≤ k →
        ∀ (hL : G.leftSize (2 ^ n) = 2 ^ n) (hR : G.rightSize (2 ^ n) = m),
        G.leftDeg (2 ^ n) ≤ k →
        ∀ (s : ℕ), C * m * n ^ C * k ^ C ≤ s →
        ∀ {f : BitString n → Bool} (H : HeuristicCircuit (s / 2) t f),
          let adjRel : BitString n → Fin m → Prop := fun α j ↦
            G.adj (2 ^ n) ⟨lsbValue (List.ofFn α),
              by simpa [hL] using lsbValue_lt_two_pow (List.ofFn α)⟩
              ⟨j.val, by omega⟩
          ∃ (ρ : VarSubst (CircuitVar n s)) (Y : Fin m ↪ CircuitVar n s)
            (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
            (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ)
            (U : Finset (CircuitVar n s)) (hs1 : 1 ≤ s),
            IsNaturalSubst ρ ∧
            IsMIndependent ρ Y ∧
            IsKDetermined ρ k Y gout gin ∧
            (∀ α : BitString n, gout ⟨s - 1, by omega⟩ α =
              if H.circuit.eval Boolean.interpretation α 0 then boolConst (f α)
              else xorBoolPoly (bipartiteNeighbors adjRel α)) ∧
            U.card ≤ m + 4 * t * k ∧
            (∀ p ∈ ρ.restrict (circuitFormula s f), ∀ l ∈ p.vars, l.1 ∈ U) ∧
            (∀ u ∈ U, ∀ b : Bool, boolAxiom ℝ (u, b) ∈ ρ.restrict (circuitFormula s f)) ∧
            (∀ p ∈ ρ.restrict (circuitFormula s f), p.totalDegree ≤ 3) := by
  classical
  obtain ⟨C₀, K₀, hselG⟩ := explicit_selector_circuit G
  let C : ℕ := 2 * (C₀ * 8 ^ K₀ + 16) + K₀ + 2
  refine ⟨C, by positivity, fun k m n t hn hm hm_le hk hL hR hD s hs {f} H ↦ ?_⟩
  intro adjRel
  have hwU : Nat.clog 2 (G.leftSize (2 ^ n)) = n := by rw [hL]; exact Nat.clog_pow 2 n (by decide)
  have hwV : Nat.clog 2 (G.rightSize (2 ^ n)) ≤ n := by
    rw [hR]; exact (Nat.clog_mono_right 2 hm_le).trans_eq (Nat.clog_pow 2 n (by decide))
  have hclogIdx : Nat.clog 2 (2 ^ n + 1) ≤ n + 1 := by
    refine (Nat.clog_mono_right 2 (show 2 ^ n + 1 ≤ 2 ^ (n + 1) by
      have := Nat.one_le_two_pow (n := n); rw [Nat.pow_succ]; omega)).trans_eq ?_
    exact Nat.clog_pow 2 (n + 1) (by decide)
  have hclogD : Nat.clog 2 (G.leftDeg (2 ^ n) + 1) ≤ k := by
    refine (Nat.clog_mono_right 2 (show G.leftDeg (2 ^ n) + 1 ≤ 2 ^ k by
      have := Nat.lt_two_pow_self (n := k); omega)).trans_eq ?_
    exact Nat.clog_pow 2 k (by decide)
  let S_sel : ℕ := (C₀ * 8 ^ K₀ + 5) * n ^ (K₀ + 1) * k ^ (K₀ + 1)
  have hsel_all : ∀ j : Fin m, ∃ c : Circuit Boolean.signature n 1,
      c.size ≤ S_sel ∧
      ∀ α : BitString n, c.eval Boolean.interpretation α 0 = decide (adjRel α j) := fun j ↦ by
    obtain ⟨c₀, hc₀_sz, hc₀_ev⟩ := hselG (2 ^ n) (by rw [hwU, hL]) ⟨j.val, by omega⟩
    let c : Circuit Boolean.signature n 1 := c₀.mapInputs (Fin.cast hwU)
    refine ⟨c, ?_, fun α ↦ ?_⟩
    · rw [Circuit.mapInputs_size]
      have hbase : Nat.clog 2 (G.leftSize (2 ^ n)) + Nat.clog 2 (2 ^ n + 1) +
          Nat.clog 2 (G.leftDeg (2 ^ n) + 1) + Nat.clog 2 (G.rightSize (2 ^ n)) + 2 ≤
          8 * n * k := by
        have hnk : n ≤ n * k := Nat.le_mul_of_pos_right n hk
        have hkn : k ≤ n * k := Nat.le_mul_of_pos_left k hn
        have h1nk : 1 ≤ n * k := Nat.mul_pos hn hk
        linarith
      have hpow : (Nat.clog 2 (G.leftSize (2 ^ n)) + Nat.clog 2 (2 ^ n + 1) +
          Nat.clog 2 (G.leftDeg (2 ^ n) + 1) + Nat.clog 2 (G.rightSize (2 ^ n)) + 2) ^ K₀ ≤
          8 ^ K₀ * n ^ K₀ * k ^ K₀ :=
        (Nat.pow_le_pow_left hbase K₀).trans_eq (by ring)
      have ht1 : C₀ * G.leftDeg (2 ^ n) * Nat.clog 2 (G.rightSize (2 ^ n)) *
          (Nat.clog 2 (G.leftSize (2 ^ n)) + Nat.clog 2 (2 ^ n + 1) +
            Nat.clog 2 (G.leftDeg (2 ^ n) + 1) + Nat.clog 2 (G.rightSize (2 ^ n)) + 2) ^ K₀ ≤
          C₀ * 8 ^ K₀ * n ^ (K₀ + 1) * k ^ (K₀ + 1) := by
        calc
          _ ≤ C₀ * k * n * (8 ^ K₀ * n ^ K₀ * k ^ K₀) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C₀ hD) hwV) hpow
          _ = C₀ * 8 ^ K₀ * n ^ (K₀ + 1) * k ^ (K₀ + 1) := by ring
      have hnK : n ≤ n ^ (K₀ + 1) := Nat.le_self_pow (by omega) n
      have hkK : k ≤ k ^ (K₀ + 1) := Nat.le_self_pow (by omega) k
      have h1nk : 1 ≤ n ^ (K₀ + 1) * k ^ (K₀ + 1) :=
        Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos hk)
      have ht2 : G.leftDeg (2 ^ n) * (2 * Nat.clog 2 (G.rightSize (2 ^ n)) + 2) ≤
          4 * (n ^ (K₀ + 1) * k ^ (K₀ + 1)) := by
        calc
          _ ≤ k * (2 * n + 2) := Nat.mul_le_mul hD (by omega)
          _ ≤ k * (4 * n) := Nat.mul_le_mul_left k (by omega)
          _ = 4 * (n * k) := by ring
          _ ≤ 4 * (n ^ (K₀ + 1) * k ^ (K₀ + 1)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hnK hkK)
      calc
        c₀.size ≤ C₀ * 8 ^ K₀ * n ^ (K₀ + 1) * k ^ (K₀ + 1) +
            4 * (n ^ (K₀ + 1) * k ^ (K₀ + 1)) + 1 * (n ^ (K₀ + 1) * k ^ (K₀ + 1)) := by omega
        _ = S_sel := by dsimp [S_sel]; ring
    · simp only [c, Circuit.eval_mapInputs]
      have hfn : List.ofFn (α ∘ Fin.cast hwU) = List.ofFn α :=
        List.ext_getElem (by simp [hwU]) fun i _ _ ↦ by simp
      have hev := hc₀_ev (α ∘ Fin.cast hwU)
      refine hev.trans (@decide_eq_decide _ _ (Classical.propDecidable _)
        (Classical.propDecidable _) |>.mpr ?_)
      simp only [adjRel, hfn]
  let sel (j : Fin m) := Classical.choose (hsel_all j)
  have hdeg : ∀ α : BitString n, (bipartiteNeighbors adjRel α).card ≤ k := fun α ↦ by
    let u : Fin (G.leftSize (2 ^ n)) :=
      ⟨lsbValue (List.ofFn α), by simpa [hL] using lsbValue_lt_two_pow (List.ofFn α)⟩
    have hsub : bipartiteNeighbors adjRel α ⊆
        Finset.univ.image fun i : Fin (G.leftDeg (2 ^ n)) ↦
          (⟨(G.neighborFin (2 ^ n) u i).val, by rw [← hR]; exact (G.neighborFin (2 ^ n) u i).isLt⟩ :
            Fin m) := by
      intro j hj
      simp only [mem_bipartiteNeighbors, adjRel, ExplicitBipartiteFamily.adj_iff] at hj
      obtain ⟨i, hi⟩ := hj
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
        Fin.ext (by simpa [ExplicitBipartiteFamily.val_neighborFin] using hi)⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simpa using hD))
  have hs_budget : s / 2 + m * (S_sel + 7) + 4 ≤ s := by
    have hnk1 : 1 ≤ n ^ (K₀ + 1) * k ^ (K₀ + 1) := Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos hk)
    have hnC : n ^ (K₀ + 1) ≤ n ^ C := Nat.pow_le_pow_right hn (by dsimp [C]; omega)
    have hkC : k ^ (K₀ + 1) ≤ k ^ C := Nat.pow_le_pow_right hk (by dsimp [C]; omega)
    have h2m : 2 * m * (S_sel + 11) ≤ s := by
      calc
        2 * m * (S_sel + 11)
            ≤ 2 * m * ((C₀ * 8 ^ K₀ + 5) * (n ^ (K₀ + 1) * k ^ (K₀ + 1)) +
              11 * (n ^ (K₀ + 1) * k ^ (K₀ + 1))) :=
              Nat.mul_le_mul_left _ (by dsimp [S_sel]; nlinarith)
        _ = 2 * (C₀ * 8 ^ K₀ + 16) * m * (n ^ (K₀ + 1) * k ^ (K₀ + 1)) := by ring
        _ ≤ C * m * (n ^ C * k ^ C) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right m (by dsimp [C]; omega)) (Nat.mul_le_mul hnC hkC)
        _ = C * m * n ^ C * k ^ C := by ring
        _ ≤ s := hs
    have : 2 * (m * (S_sel + 7) + 4) ≤ 2 * m * (S_sel + 11) := by nlinarith
    have : 1 ≤ 2 * m * (S_sel + 11) := by nlinarith
    omega
  obtain ⟨ρ, Y, gout, gin, U, hnat, hind, hkd, hout, hU, hv, hb, hd⟩ :=
    exists_general_restriction_of_selectors hk adjRel hdeg sel
      (fun j ↦ ⟨(Classical.choose_spec (hsel_all j)).1, fun α ↦
        ((Classical.choose_spec (hsel_all j)).2 α).trans
          (@decide_eq_decide _ _ _ (Classical.propDecidable _) |>.mpr Iff.rfl)⟩) hs_budget H
  exact ⟨ρ, Y, gout, gin, U, by omega, hnat, hind, hkd, hout, hU, hv, hb, hd⟩

/-! ### Headline Theorems 1.1 (`thm:main-degree`) and 1.3 (`thm:main-size`) -/

/-- **Theorem 1.1** (`thm:main-degree`, `results.tex:12-17`, `de-morgan-lb.tex:178-250`): for every
`ε > 0`, there exist `d ∈ ℕ` and `c > 0` such that for all `n, s ∈ ℕ` with `s ≥ n ^ d` and every
Boolean function `f : {0, 1}^n → {0, 1}`, any Sum-of-Squares refutation of `Circuit_s(f)` requires
degree at least `c * s ^ (1 - ε)`. -/
theorem main_degree_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (c : ℝ), 0 < c ∧
      ∀ (n s : ℕ), 1 ≤ n → n ^ d ≤ s → ∀ (f : BitString n → Bool)
        (π : SosRefutation (circuitFormula s f)),
        c * (s : ℝ) ^ (1 - ε) ≤ (π.degree : ℝ) := by
  classical
  obtain ⟨d, hd12, hGUV⟩ := exists_guv_expander_for_size hε
  refine ⟨d, 1 / 8, by norm_num, fun n s hn1 hns f π ↦ ?_⟩
  have hs1_nat : 1 ≤ s := (Nat.one_le_pow d n hn1).trans hns
  by_cases htriv : (n ≤ 1 ∧ 1 ≤ s) ∨ 5 * 2 ^ n ≤ s
  · exact (not_sosRefutableInDegree_of_isTwinSatisfiable
      (isTwinSatisfiable_circuitFormula_of_trivial f htriv) π.degree ⟨π, le_rfl⟩).elim
  · have hn2 : 2 ≤ n := by omega
    have hsub : s < 5 * 2 ^ n := by omega
    obtain ⟨m, r, k, S_sel, adjRel, sel, hm1, -, -, -, -, hk1, -, hexp, hsel, hbud, hr_lb⟩ :=
      hGUV n s hn2 hns hsub
    have hs2 : 1 ≤ s / 2 := by
      have : 2 ^ 12 ≤ s := (Nat.pow_le_pow_right (by decide) hd12).trans
        ((Nat.pow_le_pow_left hn2 d).trans hns)
      omega
    let H := allBotHeuristicCircuit hs2 f
    have hs_gen : s / 2 + m * (S_sel + 7) + 4 ≤ s := by
      have : 2 * (m * (S_sel + 7) + 4) ≤ 3 * m * (S_sel + 14 * n ^ 2 + 30) := by nlinarith
      omega
    obtain ⟨ρ, Y, gout, gin, -, hnat, hind, hkd, hout, -⟩ :=
      exists_general_restriction_of_selectors hk1 adjRel (fun α ↦ (hexp.1 α).le) sel hsel hs_gen H
    have href_ρ : SosRefutableInDegree (ρ.restrict (circuitFormula s f)) π.degree := by
      have hle : sosRefuteDeg (ρ.restrict (circuitFormula s f)) ≤ ((π.degree : ℕ) : ℕ∞) :=
        (subformula_refute_le (isVarSubstOf_restrict ρ _)).1.trans
          (sosRefuteDeg_le_of_refutable ⟨π, le_rfl⟩)
      by_contra hno
      have hgt : ((π.degree + 1 : ℕ) : ℕ∞) ≤ sosRefuteDeg (ρ.restrict (circuitFormula s f)) :=
        le_sosRefuteDeg_iff.mpr fun d' hd' ↦
          WithTop.coe_le_coe.mpr (by by_contra h; exact hno (hd'.mono (by omega)))
      exact absurd (WithTop.coe_le_coe.mp (hgt.trans hle)) (by omega)
    have htf := circuit_to_poly_degree_lower_bound hk1 hnat hind hkd href_ρ
    let active : Finset (BitString n) := Finset.univ
    have hr4 : (r : ℝ) / 4 ≤ (π.degree : ℝ) :=
      expander_degree_of_transferFormula hs1_nat hk1 hexp active
        (fun α ↦ by
          have hc0 : H.circuit.eval Boolean.interpretation α 0 = false :=
            allBotHeuristicCircuit_eval_zero hs2 f α
          simp [hout α, hc0, active]) htf
    set γ : ℝ := min (ε / 6) (1 / 12)
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1_nat
    have hε_le : 1 - ε ≤ 1 - 2 * γ := by
      have : γ ≤ ε / 6 := min_le_left _ _
      linarith
    calc
      (1 / 8 : ℝ) * (s : ℝ) ^ (1 - ε)
          ≤ (1 / 8 : ℝ) * (s : ℝ) ^ (1 - 2 * γ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1 hε_le) (by norm_num)
      _ ≤ (r : ℝ) / 4 := by linarith
      _ ≤ (π.degree : ℝ) := hr4

/-- **Theorem 1.3** (`thm:main-size`, `results.tex:59-64`, `de-morgan-lb.tex:254-276`): for every
`ε > 0`, there exist `d ∈ ℕ` and `c > 0` such that for all `n, s, t ∈ ℕ` with `t ≥ s ≥ n ^ d`
(`s ≥ 1`) and every Boolean function `f ∈ F_n(s / 2, t)`, any Sum-of-Squares refutation of
`Circuit_s(f)` has size at least `exp(c * s ^ (2 - ε) / t)`. (Also holds for `s = 0` whenever
`ε ≠ 2`; for `s = 0, t = 0`, `0 / 0 = 0` so `exp 0 = 1 ≤ π.size` holds for all `ε > 0`.) -/
theorem main_size_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (c : ℝ), 0 < c ∧
      ∀ (n s t : ℕ), 1 ≤ n → n ^ d ≤ s → s ≤ t →
        ∀ {f : BitString n → Bool}, f ∈ heuristicClass n (s / 2) t →
        ∀ (π : SosRefutation (circuitFormula s f)),
          Real.exp (c * (s : ℝ) ^ (2 - ε) / (t : ℝ)) ≤ (π.size : ℝ) := by
  classical
  obtain ⟨d, hd12, hGUV⟩ := exists_guv_expander_for_size hε
  refine ⟨d, 1 / 2150400, by norm_num, fun n s t hn1 hns hst {f} hf π ↦ ?_⟩
  have hs1 : 1 ≤ s := (Nat.one_le_pow d n hn1).trans hns
  by_cases htriv : (n ≤ 1 ∧ 1 ≤ s) ∨ 5 * 2 ^ n ≤ s
  · exact (not_sosRefutableInDegree_of_isTwinSatisfiable
      (isTwinSatisfiable_circuitFormula_of_trivial f htriv) π.degree ⟨π, le_rfl⟩).elim
  · have hn2 : 2 ≤ n := by omega
    have hsub : s < 5 * 2 ^ n := by omega
    obtain ⟨H⟩ := mem_heuristicClass_iff.mp hf
    obtain ⟨m, r, k, S_sel, adjRel, sel, hm1, -, hms, hr32, -, hk1, hkγ, hexp, hsel, hbud, hr_lb⟩ :=
      hGUV n s hn2 hns hsub
    have hs_gen : s / 2 + m * (S_sel + 7) + 4 ≤ s := by
      have : 2 * (m * (S_sel + 7) + 4) ≤ 3 * m * (S_sel + 14 * n ^ 2 + 30) := by nlinarith
      omega
    obtain ⟨ρ, Y, gout, gin, U, hnat, hind, hkd, hout, hcardU, hvars, hbool, hdeg3⟩ :=
      exists_general_restriction_of_selectors hk1 adjRel (fun α ↦ (hexp.1 α).le) sel hsel hs_gen H
    let active : Finset (BitString n) :=
      Finset.univ.filter fun α ↦ H.circuit.eval Boolean.interpretation α 0 = false
    have hdeg_lb : ∀ d' : ℕ,
        SosRefutableInDegree (ρ.restrict (circuitFormula s f)) d' → (r : ℝ) / 4 ≤ (d' : ℝ) :=
      fun d' href ↦ expander_degree_of_transferFormula hs1 hk1 hexp active
        (fun α ↦ by
          rw [hout α]
          cases hc : H.circuit.eval Boolean.interpretation α 0 <;> simp [active, hc])
        (circuit_to_poly_degree_lower_bound hk1 hnat hind hkd href)
    exact size_lower_bound_of_restricted_expander ρ hε hs1 hst hm1 hms hr32 hkγ hr_lb
      (hcardU.trans (by nlinarith)) hvars hbool hdeg3 hdeg_lb π

/-! ### Unconditional Non-Degenerate Hard-Function Witness in `F_n(s / 2, t)` -/

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness for Theorems 1.1 and 1.3**: for every
target bound `B : ℕ`, letting `(d, c)` be the parameters of `main_size_lower_bound` at `ε = 1 / 2`,
there exist `n ≥ 2`, `s ≥ n ^ d`, `t` with `s ≤ t < 2 ^ n`, and a Boolean function
`f : BitString n → Bool` such that `f ∈ F_n(s / 2, t)` (with a genuinely sub-`2 ^ n` error set),
`Circuit_s(f)` is genuinely unsatisfiable (no Boolean circuit of size `s` computes `f`), and every
Sum-of-Squares refutation `π` of `Circuit_s(f)` satisfies `B ≤ π.size`. -/
theorem exists_hard_function_in_heuristicClass (B : ℕ) :
    ∃ (d : ℕ) (c : ℝ), 0 < c ∧
      ∃ (n s t : ℕ) (f : BitString n → Bool),
        2 ≤ n ∧ n ^ d ≤ s ∧ s ≤ t ∧ t < 2 ^ n ∧
        f ∈ heuristicClass n (s / 2) t ∧
        ¬ IsTwinSatisfiable (circuitFormula s f) ∧
        (¬ ∃ C : Circuit Boolean.signature n 1, C.size < s ∧
          ∀ α, C.eval Boolean.interpretation α 0 = f α) ∧
        ∀ π : SosRefutation (circuitFormula s f),
          Real.exp (c * (s : ℝ) ^ (2 - (1 / 2 : ℝ)) / (t : ℝ)) ≤ (π.size : ℝ) ∧
          B ≤ π.size := by
  classical
  obtain ⟨d, c, hc_pos, hsize⟩ := main_size_lower_bound (ε := 1 / 2) (by norm_num)
  set d' : ℕ := max d 3
  have hd_or : 2 ≤ d' := le_trans (by decide) (le_max_right d 3)
  obtain ⟨N₁, hN₁⟩ := exists_nat_pow_lt_two_pow (3 * (d' + 4)) (d' + 1)
  let K : ℕ := ⌈(3 * ((d' : ℝ) + 4) * ((B : ℝ) + 1)) / c⌉₊ + 1
  let n : ℕ := max (max 4 N₁) (K ^ 2)
  have hn4 : 4 ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hnK : K ^ 2 ≤ n := le_max_right _ _
  let s : ℕ := n ^ d'
  have hns : n ^ d ≤ s := Nat.pow_le_pow_right (by omega) (le_max_left d 3)
  have hs_ge : n ^ 2 ≤ s := Nat.pow_le_pow_right (by omega) hd_or
  have hs_n3 : n ^ 3 ≤ s := Nat.pow_le_pow_right (by omega) (le_max_right d 3)
  let w : ℕ := Nat.clog 2 (2 + n + s)
  let t : ℕ := 3 * s * (w + 2)
  have hst : s ≤ t := by dsimp [t]; nlinarith
  have hw_le : w + 2 ≤ (d' + 4) * n := by
    have h2ns : 2 + n + s ≤ 2 ^ (d' * n + 2) := by
      have hsn : s ≤ 2 ^ (d' * n) := by
        rw [Nat.mul_comm d' n, pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le d'
      have hn2 : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
      have h1d : 2 ^ n ≤ 2 ^ (d' * n) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      have : 2 ≤ 2 ^ (d' * n) := le_trans (by omega) (hn2.trans h1d)
      rw [show 2 ^ (d' * n + 2) = 4 * 2 ^ (d' * n) by rw [pow_add]; ring]
      omega
    have hc1 : w ≤ d' * n + 2 :=
      (Nat.clog_mono_right 2 h2ns).trans_eq (Nat.clog_pow 2 _ (by decide))
    nlinarith
  have ht_ub : t ≤ 3 * (d' + 4) * n ^ (d' + 1) := by
    calc
      t = 3 * n ^ d' * (w + 2) := rfl
      _ ≤ 3 * n ^ d' * ((d' + 4) * n) := Nat.mul_le_mul_left _ hw_le
      _ = 3 * (d' + 4) * n ^ (d' + 1) := by ring
  have ht_lt : t < 2 ^ n := ht_ub.trans_lt (hN₁ n hnN₁)
  -- Pigeonhole over functions supported on `{α | lsbValue α < t}` (cardinality `2 ^ t`).
  let extFn (g : Fin t → Bool) (α : BitString n) : Bool :=
    if h : (bitStringEquivFin n α).val < t then g ⟨(bitStringEquivFin n α).val, h⟩ else false
  have hext_inj : Function.Injective extFn := fun g₁ g₂ heq ↦ funext fun i ↦ by
    let α := (bitStringEquivFin n).symm ⟨i.val, i.isLt.trans ht_lt⟩
    have hval : lsbValue (List.ofFn α) = i.val := by
      rw [← bitStringEquivFin_val]; simp [α]
    have h := congrFun heq α
    simpa [extFn, hval, i.isLt] using h
  have hs1 : 1 ≤ s := Nat.one_le_pow d' n (by omega)
  have hex_g : ∃ g : Fin t → Bool, ¬ ∃ C : EncodedCircuit n s, C.eval = extFn g := by
    by_contra hall; push Not at hall
    let pick (g : Fin t → Bool) : EncodedCircuit n s := Classical.choose (hall g)
    have hpick_inj : Function.Injective pick := fun g₁ g₂ h ↦ hext_inj <| by
      have h1 : (pick g₁).eval = extFn g₁ := Classical.choose_spec (hall g₁)
      have h2 : (pick g₂).eval = extFn g₂ := Classical.choose_spec (hall g₂)
      rw [← h1, ← h2, h]
    have hle := Fintype.card_le_of_injective pick hpick_inj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    exact not_lt_of_ge hle (card_encodedCircuit_lt n s hs1)
  obtain ⟨g₀, hg₀⟩ := hex_g
  set f := extFn g₀
  -- Build genuine errorless heuristic circuit `H : HeuristicCircuit (s / 2) t f` of size `≤ n + 2`.
  have hf_heur : f ∈ heuristicClass n (s / 2) t := by
    rw [mem_heuristicClass_iff]
    let cGe := geLsbCircuit n t
    let cZero : Circuit Boolean.signature n 1 :=
      (gateCircuit Boolean.signature (.const false)).mapInputs Fin.elim0
    let cH : Circuit Boolean.signature n 2 := Circuit.pi ![cGe, cZero]
    refine ⟨⟨cH, ?_, fun α h0 ↦ ?_, ?_⟩⟩
    · have hsz : cH.size ≤ n + 2 := by
        simp only [cH, Circuit.size_pi, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, cZero, Circuit.mapInputs_size, gateCircuit_size]
        have := geLsbCircuit_size_le n t; dsimp [cGe]; omega
      have : 2 * (n + 2) ≤ s := by nlinarith
      omega
    · simp only [cH, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one, cGe,
        geLsbCircuit_eval, decide_eq_true_eq, cZero, Circuit.eval_mapInputs, gateCircuit_eval,
        Boolean.interpretation] at h0 ⊢
      have hnlt : ¬ (lsbValue (List.ofFn α) < t) := by omega
      simp [f, extFn, hnlt]
    · have hsub : (Finset.univ.filter fun α : BitString n ↦
          cH.eval Boolean.interpretation α 0 = false) ⊆
          Finset.univ.image fun i : Fin t ↦
            (bitStringEquivFin n).symm ⟨i.val, i.isLt.trans ht_lt⟩ := by
        intro α hα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cH, Circuit.eval_pi,
          Matrix.cons_val_zero, cGe, geLsbCircuit_eval, decide_eq_false_iff_not, not_le] at hα
        refine Finset.mem_image.mpr ⟨⟨lsbValue (List.ofFn α), hα⟩, Finset.mem_univ _, ?_⟩
        have heq : (⟨lsbValue (List.ofFn α), hα.trans ht_lt⟩ : Fin (2 ^ n)) =
            bitStringEquivFin n α := Fin.ext (bitStringEquivFin_val n α).symm
        simp [heq]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hunsat : ¬ IsTwinSatisfiable (circuitFormula s f) := by
    rw [isTwinSatisfiable_circuitFormula_iff f]
    rintro ⟨-, h⟩; exact hg₀ h
  have hnocirc : ¬ ∃ C : Circuit Boolean.signature n 1, C.size < s ∧
      ∀ α, C.eval Boolean.interpretation α 0 = f α := by
    rintro ⟨C, hCs, hCf⟩
    obtain ⟨E, hEf, -⟩ := encodedCircuit_of_booleanCircuit C hCs
    exact hg₀ ⟨E, funext fun α ↦ (hEf α).trans (hCf α)⟩
  refine ⟨d, c, hc_pos, n, s, t, f, by omega, hns, hst, ht_lt, hf_heur, hunsat, hnocirc,
    fun π ↦ ?_⟩
  have hexp_lb := hsize n s t (by omega) hns hst hf_heur π
  refine ⟨hexp_lb, ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hsqrt_s : (n : ℝ) * (K : ℝ) ≤ (s : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((n : ℝ) * (K : ℝ)) ^ 2 ≤ (s : ℝ) := by
      have : n ^ 2 * K ^ 2 ≤ s :=
        (Nat.mul_le_mul_left (n ^ 2) hnK).trans (by simpa [pow_succ] using hs_n3)
      simpa [mul_pow] using (Nat.cast_le (α := ℝ)).mpr this
    calc
      (n : ℝ) * (K : ℝ) = (((n : ℝ) * (K : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (s : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by simpa using hsq) (by norm_num)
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
