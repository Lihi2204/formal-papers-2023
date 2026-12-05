module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.EncodedGames
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Prod

/-!
# Reduction from 2-Player Finite-State LTL Synthesis to 4-Player Cost-Free Nash Equilibrium

Defines concrete 2-player concurrent finite-state LTL synthesis games (`TwoPlayerGame`) and
constructs a polynomial-time many-one reduction `TwoPlayerGame.toFourPlayerFinGame` into
`NEExistenceProblem` (`NE(𝒢⁰) ≠ ∅`) using a four-player matching-pennies gadget (`γ₀ = φ`,
`γ₁ = ¬φ`, `γ₂ = φ ∨ X(match)`, `γ₃ = φ ∨ X(¬match)`).

## Main definitions

* `Papers.arxiv_2307_05076.TwoPlayerGame`: concrete 2-player finite-state LTL synthesis instance.
* `Papers.arxiv_2307_05076.TwoPlayerGame.SystemWins`: existence of a finite-state System strategy
  winning against all finite-state Environment strategies.
* `Papers.arxiv_2307_05076.encTwoPlayerGame`: canonical binary encoding of `TwoPlayerGame`.
* `Papers.arxiv_2307_05076.TwoPlayerSynthProblem`: the 2-player finite-state LTL synthesis
  decision problem.
* `Papers.arxiv_2307_05076.TwoPlayerGame.toFourPlayerFinGame`: 4-player matching-pennies
  concurrent game reduction.

## Main results

* `Papers.arxiv_2307_05076.toFourPlayerFinGame_nashEqCostFree_iff`: exact equivalence
  `NE((G.toFourPlayerFinGame)⁰) ≠ ∅ ↔ G.SystemWins`.
* `Papers.arxiv_2307_05076.polyTimeReducible_twoPlayerSynth_neExistence`: polynomial-time
  many-one reduction from `TwoPlayerSynthProblem` to `NEExistenceProblem`.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Concrete 2-Player LTL Synthesis Games -/

/-- A concrete 2-player concurrent LTL synthesis instance `(𝒜, φ)` with System (agent `0`) and
Environment (agent `1`). -/
@[ext]
structure TwoPlayerGame where
  /-- One less than the number of states (`|𝒮| = statesMinusOne + 1 ≥ 1`). -/
  statesMinusOne : ℕ
  /-- One less than the number of atomic propositions (`|Φ| = propsMinusOne + 1 ≥ 1`). -/
  propsMinusOne : ℕ
  /-- One less than the number of System actions (`|Ac₀| = ac1MinusOne + 1 ≥ 1`). -/
  ac1MinusOne : ℕ
  /-- One less than the number of Environment actions (`|Ac₁| = ac2MinusOne + 1 ≥ 1`). -/
  ac2MinusOne : ℕ
  /-- Transition table indexed by `(s, a1 + (ac1 + 1) * a2)`, reduced mod `|𝒮|`. -/
  transTable : List (List ℕ)
  /-- State labelling: proposition `p` holds at `s` iff `(labelTable.getD s []).getD p false`. -/
  labelTable : List (List Bool)
  /-- LTL synthesis goal `φ` for System. -/
  goal : LTL ℕ

namespace TwoPlayerGame

/-- Transition lookup on raw indices. -/
def transRaw (G : TwoPlayerGame) (s idx : ℕ) : ℕ :=
  ((G.transTable.getD s []).getD idx 0) % (G.statesMinusOne + 1)

theorem transRaw_eq (G : TwoPlayerGame) (s idx : ℕ) :
    G.transRaw s idx = ((G.transTable.getD s []).getD idx 0) % (G.statesMinusOne + 1) := by
  unfold transRaw; rfl

theorem transRaw_lt (G : TwoPlayerGame) (s idx : ℕ) : G.transRaw s idx < G.statesMinusOne + 1 := by
  unfold transRaw
  exact Nat.mod_lt _ (Nat.succ_pos _)

/-- Labelling lookup on raw indices. -/
def labelRaw (G : TwoPlayerGame) (s p : ℕ) : Bool :=
  (G.labelTable.getD s []).getD p false

theorem labelRaw_eq (G : TwoPlayerGame) (s p : ℕ) :
    G.labelRaw s p = (G.labelTable.getD s []).getD p false := by
  unfold labelRaw; rfl

/-- Interpret an `LTL ℕ` formula in `G`'s finite vocabulary. -/
def interpretLTL (G : TwoPlayerGame) (φ : LTL ℕ) : LTL (Fin (G.propsMinusOne + 1)) :=
  φ.map fun p => ⟨p % (G.propsMinusOne + 1), Nat.mod_lt p (Nat.succ_pos _)⟩

theorem sat_interpretLTL (G : TwoPlayerGame)
    (tr : ℕ → Set (Fin (G.propsMinusOne + 1))) (t : ℕ) (φ : LTL ℕ) :
    LTL.Sat tr t (G.interpretLTL φ) ↔
      LTL.Sat (fun k => (fun p : ℕ =>
        (⟨p % (G.propsMinusOne + 1), Nat.mod_lt p (Nat.succ_pos _)⟩ :
          Fin (G.propsMinusOne + 1))) ⁻¹' tr k) t φ := by
  unfold interpretLTL
  exact LTL.sat_map _ tr t φ

/-- Underlying 2-player `ArenaStructure` with agent `0` = System and agent `1` = Environment. -/
abbrev toArenaStructure (G : TwoPlayerGame) :
    ArenaStructure.{0, 0, 0, 0} (Fin (G.propsMinusOne + 1)) where
  S := Fin (G.statesMinusOne + 1)
  fintypeS := inferInstance
  nonemptyS := ⟨0⟩
  Agent := Fin 2
  fintypeAgent := inferInstance
  Ac := fun i => if i = 0 then Fin (G.ac1MinusOne + 1) else Fin (G.ac2MinusOne + 1)
  fintypeAc := fun i => by split_ifs <;> infer_instance
  nonemptyAc := fun i => by split_ifs <;> exact ⟨0⟩
  trans := fun s α =>
    let a1 : ℕ := (cast (by simp) (α 0) : Fin (G.ac1MinusOne + 1)).val
    let a2 : ℕ := (cast (by simp) (α 1) : Fin (G.ac2MinusOne + 1)).val
    ⟨G.transRaw s.val (a1 + (G.ac1MinusOne + 1) * a2), G.transRaw_lt _ _⟩
  label := fun s => { p | G.labelRaw s.val p.val = true }
  s₀ := 0

/-- Construct a 2-agent strategy profile from System strategy `σ₀` and Environment strategy `σ₁`. -/
def mkProfile (G : TwoPlayerGame)
    (σ₀ : Strategy G.toArenaStructure 0) (σ₁ : Strategy G.toArenaStructure 1) :
    StrategyProfile G.toArenaStructure :=
  fun i => if h : i = 0 then h ▸ σ₀
    else (show i = 1 by rcases i with ⟨_ | _ | _, _⟩ <;> [exact absurd rfl h; rfl; omega]) ▸ σ₁

theorem mkProfile_zero (G : TwoPlayerGame)
    (σ₀ : Strategy G.toArenaStructure 0) (σ₁ : Strategy G.toArenaStructure 1) :
    G.mkProfile σ₀ σ₁ 0 = σ₀ := by
  unfold mkProfile; rfl

theorem mkProfile_one (G : TwoPlayerGame)
    (σ₀ : Strategy G.toArenaStructure 0) (σ₁ : Strategy G.toArenaStructure 1) :
    G.mkProfile σ₀ σ₁ 1 = σ₁ := by
  unfold mkProfile; rfl

/-- System wins `G` iff there exists a finite-state strategy `σ₀` for agent `0` such that for
every finite-state strategy `σ₁` for agent `1`, the induced run satisfies `G.goal`. -/
def SystemWins (G : TwoPlayerGame) : Prop :=
  ∃ σ₀ : Strategy G.toArenaStructure 0, ∀ σ₁ : Strategy G.toArenaStructure 1,
    (runOf G.toArenaStructure (G.mkProfile σ₀ σ₁)).Satisfies (G.interpretLTL G.goal)

theorem systemWins_iff (G : TwoPlayerGame) :
    G.SystemWins ↔ ∃ σ₀ : Strategy G.toArenaStructure 0, ∀ σ₁ : Strategy G.toArenaStructure 1,
      (runOf G.toArenaStructure (G.mkProfile σ₀ σ₁)).Satisfies (G.interpretLTL G.goal) := by
  unfold SystemWins; rfl

/-- Tuple representation of `TwoPlayerGame` for canonical binary encoding. -/
abbrev Rep : Type :=
  ℕ × ℕ × ℕ × ℕ × List (List ℕ) × List (List Bool) × LTL ℕ

/-- Convert a `TwoPlayerGame` to its tuple representation `Rep`. -/
def toRep (G : TwoPlayerGame) : Rep :=
  (G.statesMinusOne, G.propsMinusOne, G.ac1MinusOne, G.ac2MinusOne, G.transTable, G.labelTable,
    G.goal)

/-- Reconstruct a `TwoPlayerGame` from its tuple representation `Rep`. -/
def ofRep (r : Rep) : TwoPlayerGame :=
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2⟩

theorem ofRep_toRep (G : TwoPlayerGame) : ofRep G.toRep = G := by rfl
theorem toRep_ofRep (r : Rep) : (ofRep r).toRep = r := by rfl

theorem toRep_injective : Function.Injective toRep := by
  intro G₁ G₂ h
  have := congrArg ofRep h
  simpa only [ofRep_toRep] using this

/-- Binary encoding of the flat tuple representation `TwoPlayerGame.Rep`. -/
def encRep : Rep ↪ List Bool :=
  encPair encUnary
    (encPair encUnary
      (encPair encUnary
        (encPair encUnary
          (encPair (encList (encList encUnary))
            (encPair (encList encBits) encLTLNat)))))

end TwoPlayerGame

/-- Canonical binary encoding `TwoPlayerGame ↪ List Bool`. -/
def encTwoPlayerGame : TwoPlayerGame ↪ List Bool :=
  Function.Embedding.trans ⟨TwoPlayerGame.toRep, TwoPlayerGame.toRep_injective⟩ TwoPlayerGame.encRep

theorem encTwoPlayerGame_apply (G : TwoPlayerGame) :
    encTwoPlayerGame G = TwoPlayerGame.encRep G.toRep := by
  unfold encTwoPlayerGame; rfl

theorem computableInPolyTime_twoPlayerToRep :
    ComputableInPolyTime TwoPlayerGame.toRep encTwoPlayerGame TwoPlayerGame.encRep :=
  ComputableInPolyTime.of_eq fun G => (encTwoPlayerGame_apply G).symm

theorem computableInPolyTime_twoPlayerOfRep {α : Type} {encIn : α ↪ List Bool}
    {f : α → TwoPlayerGame}
    (hf : ComputableInPolyTime (fun a => (f a).toRep) encIn TwoPlayerGame.encRep) :
    ComputableInPolyTime f encIn encTwoPlayerGame := by
  have hback : ComputableInPolyTime TwoPlayerGame.ofRep TwoPlayerGame.encRep encTwoPlayerGame :=
    ComputableInPolyTime.of_eq fun r => by
      rw [encTwoPlayerGame_apply, TwoPlayerGame.toRep_ofRep]
  have h := hback.comp hf
  simpa only [Function.comp_def, TwoPlayerGame.ofRep_toRep] using h

theorem computableInPolyTime_mkTwoPlayerGame {α : Type} {encIn : α ↪ List Bool}
    {fS fP fA1 fA2 : α → ℕ} {fTr : α → List (List ℕ)} {fLab : α → List (List Bool)}
    {fGoal : α → LTL ℕ}
    (hS : ComputableInPolyTime fS encIn encUnary)
    (hP : ComputableInPolyTime fP encIn encUnary)
    (hA1 : ComputableInPolyTime fA1 encIn encUnary)
    (hA2 : ComputableInPolyTime fA2 encIn encUnary)
    (hTr : ComputableInPolyTime fTr encIn (encList (encList encUnary)))
    (hLab : ComputableInPolyTime fLab encIn (encList encBits))
    (hGoal : ComputableInPolyTime fGoal encIn encLTLNat) :
    ComputableInPolyTime
      (fun a => TwoPlayerGame.mk (fS a) (fP a) (fA1 a) (fA2 a) (fTr a) (fLab a) (fGoal a))
      encIn encTwoPlayerGame := by
  apply computableInPolyTime_twoPlayerOfRep
  unfold TwoPlayerGame.encRep TwoPlayerGame.toRep
  exact hS.prod (hP.prod (hA1.prod (hA2.prod (hTr.prod (hLab.prod hGoal)))))

/-- The 2-player finite-state LTL synthesis decision problem. -/
def TwoPlayerSynthProblem : Set TwoPlayerGame :=
  { G | G.SystemWins }

theorem mem_twoPlayerSynthProblem_iff (G : TwoPlayerGame) :
    G ∈ TwoPlayerSynthProblem ↔ G.SystemWins := by
  unfold TwoPlayerSynthProblem; rfl

/-! ### Clamping LTL Variables and 4-Player Matching-Pennies Reduction -/

/-- Clamp every atomic proposition index in `φ` modulo `m`. -/
def LTL.clamp (m : ℕ) (φ : LTL ℕ) : LTL ℕ :=
  φ.map (· % m)

theorem ltlToTokens_clamp (m : ℕ) (φ : LTL ℕ) :
    ltlToTokens (φ.clamp m) =
      (ltlToTokens φ).map fun tok => if tok.1 == 1 then (1, tok.2 % m) else tok := by
  unfold LTL.clamp
  induction φ with
  | top => simp
  | var p => simp
  | neg φ ih => simp [ih]
  | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | next φ ih => simp [ih]
  | unt φ ψ ih₁ ih₂ => simp [ih₁, ih₂]

theorem computableInPolyTime_ltlClamp :
    ComputableInPolyTime (fun p : ℕ × LTL ℕ => p.2.clamp p.1)
      (encPair encUnary encLTLNat) encLTLNat := by
  apply computableInPolyTime_ltlOfTokens
  have hfun : (fun p : ℕ × LTL ℕ => ltlToTokens (p.2.clamp p.1)) =
      fun p => (ltlToTokens p.2).map fun tok =>
        if tok.1 == 1 then (1, tok.2 % p.1) else tok := by
    funext p; exact ltlToTokens_clamp p.1 p.2
  rw [hfun]
  have htoks : ComputableInPolyTime (fun p : ℕ × LTL ℕ => ltlToTokens p.2)
      (encPair encUnary encLTLNat) (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_ltlToTokens.comp (ComputableInPolyTime.snd encUnary encLTLNat)
  have hm : ComputableInPolyTime (fun p : ℕ × LTL ℕ => p.1)
      (encPair encUnary encLTLNat) encUnary :=
    ComputableInPolyTime.fst encUnary encLTLNat
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × ℕ) => if q.2.1 == 1 then (1, q.2.2 % q.1) else q.2)
      (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary) := by
    polytime
  exact ComputableInPolyTime.mapWith hstep hm htoks

/-- Transition table of the 4-player matching-pennies game built from `G`. -/
def fourPlayerTransTable (G : TwoPlayerGame) : List (List ℕ) :=
  let numS := G.statesMinusOne + 1
  let p2 := (G.ac1MinusOne + 1) * (G.ac2MinusOne + 1)
  (List.range (2 * numS)).map fun s4 =>
    let s := s4 / 2
    (List.range (4 * p2)).map fun idx4 =>
      let idx2 := idx4 % p2
      let q := idx4 / p2
      let nextS := ((G.transTable.getD s []).getD idx2 0) % numS
      let m : ℕ := if q == 0 || q == 3 then 1 else 0
      2 * nextS + m

/-- Labelling table of the 4-player matching-pennies game built from `G`. -/
def fourPlayerLabelTable (G : TwoPlayerGame) : List (List Bool) :=
  let numS := G.statesMinusOne + 1
  let numP := G.propsMinusOne + 1
  (List.range (2 * numS)).map fun s4 =>
    let s := s4 / 2
    let m : Bool := s4 % 2 == 1
    ((List.range numP).map fun p => (G.labelTable.getD s []).getD p false) ++ [m]

/-- Goals `[φ, ¬φ, φ ∨ X(match), φ ∨ X(¬match)]` of the 4-player matching-pennies game. -/
def fourPlayerGoals (G : TwoPlayerGame) : List (LTL ℕ) :=
  let numP := G.propsMinusOne + 1
  let φ := G.goal.clamp numP
  let pMatch : LTL ℕ := .var numP
  [φ, LTL.neg φ, LTL.or φ (LTL.next pMatch), LTL.or φ (LTL.next (LTL.neg pMatch))]

/-- Construct the 4-player matching-pennies concurrent game from a 2-player LTL synthesis game
`G`: states are `s4 = 2 * s + matched.toNat`, propositions are `0 .. G.propsMinusOne` plus
`p_match = G.propsMinusOne + 1`, agents are `0` (System, goal `φ`), `1` (Env, goal `¬φ`),
`2` (Matcher, goal `φ ∨ X(p_match)`), `3` (Mismatcher, goal `φ ∨ X(¬p_match)`). -/
abbrev TwoPlayerGame.toFourPlayerFinGame (G : TwoPlayerGame) : FinGame where
  statesMinusOne := 2 * (G.statesMinusOne + 1) - 1
  propsMinusOne := G.propsMinusOne + 1
  actionCounts := [G.ac1MinusOne, G.ac2MinusOne, 1, 1]
  transTable := fourPlayerTransTable G
  labelTable := fourPlayerLabelTable G
  costTable := []
  goals := fourPlayerGoals G

/-! ### Behavioral Semantics and Exact Equivalence -/

private theorem encodeProfile_four (a1 a2 : ℕ)
    (α : ∀ i : Fin ([a1, a2, 1, 1] : List ℕ).length, Fin (([a1, a2, 1, 1] : List ℕ)[i] + 1)) :
    encodeProfile [a1, a2, 1, 1] α =
      (α ⟨0, by simp⟩).val + (a1 + 1) * (α ⟨1, by simp⟩).val +
        ((a1 + 1) * (a2 + 1)) * ((α ⟨2, by simp⟩).val + 2 * (α ⟨3, by simp⟩).val) := by
  simp only [encodeProfile_cons, encodeProfile_nil, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change (α ⟨0, by simp⟩).val + (a1 + 1) * ((α ⟨1, by simp⟩).val +
    (a2 + 1) * ((α ⟨2, by simp⟩).val + 2 * ((α ⟨3, by simp⟩).val + 2 * 0))) = _
  ring

private theorem fourPlayer_trans_div_mod (G : TwoPlayerGame)
    (s4 : Fin (G.toFourPlayerFinGame.statesMinusOne + 1))
    (α : G.toFourPlayerFinGame.toConcurrentGame.ActionProfile) :
    let s' := G.toFourPlayerFinGame.toConcurrentGame.trans s4 α
    s'.val / 2 = G.transRaw (s4.val / 2)
        ((α ⟨0, by simp⟩).val + (G.ac1MinusOne + 1) * (α ⟨1, by simp⟩).val) ∧
    (s'.val % 2 = 1 ↔ (α ⟨2, by simp⟩).val = (α ⟨3, by simp⟩).val) := by
  set numS := G.statesMinusOne + 1
  set p2 := (G.ac1MinusOne + 1) * (G.ac2MinusOne + 1)
  have hnumS : 0 < numS := Nat.succ_pos _
  have hp2 : 0 < p2 := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h2S : G.toFourPlayerFinGame.statesMinusOne + 1 = 2 * (G.statesMinusOne + 1) := by
    dsimp only [TwoPlayerGame.toFourPlayerFinGame]; omega
  have hs4lt : s4.val < 2 * (G.statesMinusOne + 1) := h2S ▸ s4.isLt
  let a0 := (α ⟨0, by simp⟩).val
  let a1 := (α ⟨1, by simp⟩).val
  let b2 := (α ⟨2, by simp⟩).val
  let b3 := (α ⟨3, by simp⟩).val
  have ha0 : a0 < G.ac1MinusOne + 1 := (α ⟨0, by simp⟩).isLt
  have ha1 : a1 < G.ac2MinusOne + 1 := (α ⟨1, by simp⟩).isLt
  have hb2 : b2 < 2 := (α ⟨2, by simp⟩).isLt
  have hb3 : b3 < 2 := (α ⟨3, by simp⟩).isLt
  have hidx2_lt : a0 + (G.ac1MinusOne + 1) * a1 < p2 := by
    have hle : a1 + 1 ≤ G.ac2MinusOne + 1 := ha1
    calc a0 + (G.ac1MinusOne + 1) * a1
        < (G.ac1MinusOne + 1) + (G.ac1MinusOne + 1) * a1 := by omega
      _ = (G.ac1MinusOne + 1) * (a1 + 1) := by ring
      _ ≤ p2 := Nat.mul_le_mul_left _ hle
  have henc : encodeProfile G.toFourPlayerFinGame.actionCounts α =
      (a0 + (G.ac1MinusOne + 1) * a1) + p2 * (b2 + 2 * b3) :=
    encodeProfile_four G.ac1MinusOne G.ac2MinusOne α
  have hidx4_lt : encodeProfile G.toFourPlayerFinGame.actionCounts α < 4 * p2 := by
    rw [henc]; nlinarith
  have hmod : encodeProfile G.toFourPlayerFinGame.actionCounts α % p2 =
      a0 + (G.ac1MinusOne + 1) * a1 := by
    rw [henc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hidx2_lt]
  have hdiv : encodeProfile G.toFourPlayerFinGame.actionCounts α / p2 = b2 + 2 * b3 := by
    rw [henc, Nat.add_mul_div_left _ _ hp2, Nat.div_eq_of_lt hidx2_lt, Nat.zero_add]
  have hraw : G.toFourPlayerFinGame.transRaw s4.val
      (encodeProfile G.toFourPlayerFinGame.actionCounts α) =
      2 * G.transRaw (s4.val / 2) (a0 + (G.ac1MinusOne + 1) * a1) +
        if (b2 + 2 * b3 == 0 || b2 + 2 * b3 == 3) then 1 else 0 := by
    rw [FinGame.transRaw_eq]
    have hrow : (fourPlayerTransTable G).getD s4.val [] =
        (List.range (4 * p2)).map fun idx4 =>
          let idx2 := idx4 % p2
          let q := idx4 / p2
          let nextS := ((G.transTable.getD (s4.val / 2) []).getD idx2 0) % numS
          let m : ℕ := if q == 0 || q == 3 then 1 else 0
          2 * nextS + m := by
      unfold fourPlayerTransTable
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs4lt,
        Option.map_some, Option.getD_some]
      rfl
    change (((fourPlayerTransTable G).getD s4.val []).getD _ 0) %
      (G.toFourPlayerFinGame.statesMinusOne + 1) = _
    rw [hrow]
    have hcol :
        ((List.range (4 * p2)).map fun idx4 =>
          let idx2 := idx4 % p2
          let q := idx4 / p2
          let nextS := ((G.transTable.getD (s4.val / 2) []).getD idx2 0) % numS
          let m : ℕ := if q == 0 || q == 3 then 1 else 0
          2 * nextS + m).getD (encodeProfile G.toFourPlayerFinGame.actionCounts α) 0 =
        2 * G.transRaw (s4.val / 2) (a0 + (G.ac1MinusOne + 1) * a1) +
          if (b2 + 2 * b3 == 0 || b2 + 2 * b3 == 3) then 1 else 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx4_lt,
        Option.map_some, Option.getD_some, hmod, hdiv]
      rfl
    rw [hcol]
    have htr_lt : G.transRaw (s4.val / 2) (a0 + (G.ac1MinusOne + 1) * a1) <
        G.statesMinusOne + 1 := G.transRaw_lt _ _
    have hm_le : (if (b2 + 2 * b3 == 0 || b2 + 2 * b3 == 3) then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    exact Nat.mod_eq_of_lt (lt_of_lt_of_eq (by omega) h2S.symm)
  change G.toFourPlayerFinGame.transRaw s4.val
      (encodeProfile G.toFourPlayerFinGame.actionCounts α) / 2 =
      G.transRaw (s4.val / 2) (a0 + (G.ac1MinusOne + 1) * a1) ∧
    (G.toFourPlayerFinGame.transRaw s4.val
      (encodeProfile G.toFourPlayerFinGame.actionCounts α) % 2 = 1 ↔ b2 = b3)
  rw [hraw]
  constructor
  · split_ifs <;> omega
  · rcases (show b2 = 0 ∨ b2 = 1 by omega) with hb2' | hb2' <;>
      rcases (show b3 = 0 ∨ b3 = 1 by omega) with hb3' | hb3' <;>
      simp [hb2', hb3']

private theorem fourPlayer_label_orig (G : TwoPlayerGame)
    (s4 : Fin (G.toFourPlayerFinGame.statesMinusOne + 1))
    (p : ℕ) (hp : p < G.propsMinusOne + 1) :
    G.toFourPlayerFinGame.labelRaw s4.val p = G.labelRaw (s4.val / 2) p := by
  set numP := G.propsMinusOne + 1
  have h2S : G.toFourPlayerFinGame.statesMinusOne + 1 = 2 * (G.statesMinusOne + 1) := by
    dsimp only [TwoPlayerGame.toFourPlayerFinGame]; omega
  have hs4lt : s4.val < 2 * (G.statesMinusOne + 1) := h2S ▸ s4.isLt
  rw [FinGame.labelRaw_eq]
  unfold TwoPlayerGame.labelRaw
  change ((fourPlayerLabelTable G).getD s4.val []).getD p false = _
  unfold fourPlayerLabelTable
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs4lt,
    Option.map_some, Option.getD_some]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
    List.getElem?_range hp]
  simp

private theorem fourPlayer_label_match (G : TwoPlayerGame)
    (s4 : Fin (G.toFourPlayerFinGame.statesMinusOne + 1)) :
    G.toFourPlayerFinGame.labelRaw s4.val (G.propsMinusOne + 1) = (s4.val % 2 == 1) := by
  set numP := G.propsMinusOne + 1
  have h2S : G.toFourPlayerFinGame.statesMinusOne + 1 = 2 * (G.statesMinusOne + 1) := by
    dsimp only [TwoPlayerGame.toFourPlayerFinGame]; omega
  have hs4lt : s4.val < 2 * (G.statesMinusOne + 1) := h2S ▸ s4.isLt
  rw [FinGame.labelRaw_eq]
  change ((fourPlayerLabelTable G).getD s4.val []).getD numP false = _
  unfold fourPlayerLabelTable
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs4lt,
    Option.map_some, Option.getD_some]
  rw [List.getElem?_append_right (by simp [numP])]
  simp [numP]

private theorem fourPlayer_goal_eq (G : TwoPlayerGame) :
    let G4 := G.toFourPlayerFinGame.toConcurrentGame
    let φ := G.goal.clamp (G.propsMinusOne + 1)
    let pM : LTL ℕ := .var (G.propsMinusOne + 1)
    G4.goal ⟨0, by simp⟩ = G.toFourPlayerFinGame.interpretLTL φ ∧
    G4.goal ⟨1, by simp⟩ = G.toFourPlayerFinGame.interpretLTL (LTL.neg φ) ∧
    G4.goal ⟨2, by simp⟩ = G.toFourPlayerFinGame.interpretLTL (LTL.or φ (LTL.next pM)) ∧
    G4.goal ⟨3, by simp⟩ =
      G.toFourPlayerFinGame.interpretLTL (LTL.or φ (LTL.next (LTL.neg pM))) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fourPlayer_sat_goal_iff (G : TwoPlayerGame)
    (ρ4 : Run G.toFourPlayerFinGame.toConcurrentGame.toArenaStructure)
    (ρ2 : Run G.toArenaStructure)
    (hstates : ∀ t, (ρ4.states t).val / 2 = (ρ2.states t).val) :
    ρ4.Satisfies (G.toFourPlayerFinGame.toConcurrentGame.goal ⟨0, by simp⟩) ↔
      ρ2.Satisfies (G.interpretLTL G.goal) := by
  rw [Run.satisfies_iff, Run.satisfies_iff, (fourPlayer_goal_eq G).1, FinGame.sat_interpretLTL]
  unfold TwoPlayerGame.interpretLTL LTL.clamp
  rw [LTL.sat_map, LTL.sat_map]
  have htrace : (fun k => (· % (G.propsMinusOne + 1)) ⁻¹'
      ((fun p : ℕ => (⟨p % (G.toFourPlayerFinGame.propsMinusOne + 1),
        Nat.mod_lt p (Nat.succ_pos _)⟩ : Fin (G.toFourPlayerFinGame.propsMinusOne + 1))) ⁻¹'
        ρ4.trace k)) =
      (fun k => (fun p : ℕ => (⟨p % (G.propsMinusOne + 1),
        Nat.mod_lt p (Nat.succ_pos _)⟩ : Fin (G.propsMinusOne + 1))) ⁻¹' ρ2.trace k) := by
    funext k
    ext p
    simp only [Set.mem_preimage, Run.trace_apply]
    change G.toFourPlayerFinGame.labelRaw (ρ4.states k).val
        ((p % (G.propsMinusOne + 1)) % (G.toFourPlayerFinGame.propsMinusOne + 1)) = true ↔
      G.labelRaw (ρ2.states k).val (p % (G.propsMinusOne + 1)) = true
    have hlt1 : p % (G.propsMinusOne + 1) < G.propsMinusOne + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    have hlt2 : p % (G.propsMinusOne + 1) < G.toFourPlayerFinGame.propsMinusOne + 1 := by
      change _ < G.propsMinusOne + 1 + 1; omega
    rw [Nat.mod_eq_of_lt hlt2, fourPlayer_label_orig G (ρ4.states k) _ hlt1, hstates k]
  rw [htrace]

private theorem fourPlayer_match_prop_iff (G : TwoPlayerGame)
    (ρ4 : Run G.toFourPlayerFinGame.toConcurrentGame.toArenaStructure) :
    LTL.Sat ρ4.trace 0
        (G.toFourPlayerFinGame.interpretLTL (LTL.next (.var (G.propsMinusOne + 1)))) ↔
      (ρ4.actions 0 ⟨2, by simp⟩).val = (ρ4.actions 0 ⟨3, by simp⟩).val := by
  rw [FinGame.interpretLTL_next, FinGame.interpretLTL_var, LTL.sat_next, LTL.sat_var,
    Run.trace_apply]
  change G.toFourPlayerFinGame.labelRaw (ρ4.states 1).val
      ((G.propsMinusOne + 1) % (G.toFourPlayerFinGame.propsMinusOne + 1)) = true ↔ _
  have hlt : G.propsMinusOne + 1 < G.toFourPlayerFinGame.propsMinusOne + 1 := by
    change G.propsMinusOne + 1 < G.propsMinusOne + 1 + 1; omega
  rw [Nat.mod_eq_of_lt hlt, fourPlayer_label_match, beq_iff_eq, ρ4.state_succ 0]
  exact (fourPlayer_trans_div_mod G (ρ4.states 0) (ρ4.actions 0)).2

/-- Map a 4-player action profile to its 2-player `(System, Env)` projection. -/
private def projAction2 (G : TwoPlayerGame)
    (α : G.toFourPlayerFinGame.toConcurrentGame.ActionProfile) : G.toArenaStructure.ActionProfile :=
  fun i =>
    if h : i = 0 then h ▸ (α ⟨0, by simp⟩)
    else (show i = 1 by rcases i with ⟨_ | _ | _, _⟩ <;> [exact absurd rfl h; rfl; omega]) ▸
      (α ⟨1, by simp⟩)

/-- Extend a 2-player action profile to a 4-player profile with fixed actions `(b2, b3)` for
agents `2` and `3`. -/
private def liftAction4 (G : TwoPlayerGame)
    (α : G.toArenaStructure.ActionProfile) (b2 b3 : Fin 2) :
    G.toFourPlayerFinGame.toConcurrentGame.ActionProfile :=
  fun i =>
    match i with
    | ⟨0, _⟩ => α 0
    | ⟨1, _⟩ => α 1
    | ⟨2, _⟩ => b2
    | ⟨3, _⟩ => b3

private theorem projAction2_liftAction4 (G : TwoPlayerGame)
    (α : G.toArenaStructure.ActionProfile) (b2 b3 : Fin 2) :
    projAction2 G (liftAction4 G α b2 b3) = α := by
  funext i
  rcases (show i = 0 ∨ i = 1 by
    rcases i with ⟨_ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]) with rfl | rfl
  · rfl
  · rfl

private theorem projAction2_run_states (G : TwoPlayerGame)
    (ρ4 : Run G.toFourPlayerFinGame.toConcurrentGame.toArenaStructure)
    (ρ2 : Run G.toArenaStructure)
    (hact : ∀ t, projAction2 G (ρ4.actions t) = ρ2.actions t) :
    ∀ t, (ρ4.states t).val / 2 = (ρ2.states t).val := by
  intro t
  induction t with
  | zero =>
    rw [ρ4.state_zero, ρ2.state_zero]
    change (0 : ℕ) / 2 = 0
    rfl
  | succ t ih =>
    rw [ρ4.state_succ, ρ2.state_succ, (fourPlayer_trans_div_mod G (ρ4.states t) (ρ4.actions t)).1,
      ih]
    have ha := hact t
    have h0 : (ρ4.actions t ⟨0, by simp⟩).val = (ρ2.actions t 0).val := by
      have := congrFun ha 0
      simpa [projAction2] using congrArg Fin.val this
    have h1 : (ρ4.actions t ⟨1, by simp⟩).val = (ρ2.actions t 1).val := by
      have := congrFun ha 1
      simpa [projAction2] using congrArg Fin.val this
    rw [h0, h1]
    rfl

/-- Lift a 2-player System strategy to agent `0` in `G.toFourPlayerFinGame`. -/
private abbrev liftSys4 (G : TwoPlayerGame) (σ₀ : Strategy G.toArenaStructure 0) :
    Strategy G.toFourPlayerFinGame.toConcurrentGame.toArenaStructure ⟨0, by simp⟩ where
  stateCount := σ₀.stateCount
  next := fun q α => σ₀.next q (projAction2 G α)
  act := fun q => σ₀.act q
  init := σ₀.init

/-- Lift a 2-player Environment strategy to agent `1` in `G.toFourPlayerFinGame`. -/
private abbrev liftEnv4 (G : TwoPlayerGame) (σ₁ : Strategy G.toArenaStructure 1) :
    Strategy G.toFourPlayerFinGame.toConcurrentGame.toArenaStructure ⟨1, by simp⟩ where
  stateCount := σ₁.stateCount
  next := fun q α => σ₁.next q (projAction2 G α)
  act := fun q => σ₁.act q
  init := σ₁.init

/-- Project a 4-player Environment deviation (against constant `0` for agents `2, 3`) to a 2-player
Environment strategy. -/
private abbrev projEnv2 (G : TwoPlayerGame)
    (σ₁' : Strategy G.toFourPlayerFinGame.toConcurrentGame.toArenaStructure ⟨1, by simp⟩) :
    Strategy G.toArenaStructure 1 where
  stateCount := σ₁'.stateCount
  next := fun q α => σ₁'.next q (liftAction4 G α 0 0)
  act := fun q => σ₁'.act q
  init := σ₁'.init

/-- **Exact equivalence**: the 4-player matching-pennies game `G.toFourPlayerFinGame` has a
cost-free Nash equilibrium iff System has a finite-state winning strategy in `G`. -/
theorem toFourPlayerFinGame_nashEqCostFree_iff (G : TwoPlayerGame) :
    G.toFourPlayerFinGame.toConcurrentGame.NashEqCostFree.Nonempty ↔ G.SystemWins := by
  let G4 := G.toFourPlayerFinGame.toConcurrentGame
  let A4 := G4.toArenaStructure
  have hg := fourPlayer_goal_eq G
  have hne01 : (⟨0, by simp⟩ : Fin G.toFourPlayerFinGame.actionCounts.length) ≠ ⟨1, by simp⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have hne21 : (⟨2, by simp⟩ : Fin G.toFourPlayerFinGame.actionCounts.length) ≠ ⟨1, by simp⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have hne31 : (⟨3, by simp⟩ : Fin G.toFourPlayerFinGame.actionCounts.length) ≠ ⟨1, by simp⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have hne23 : (⟨2, by simp⟩ : Fin G.toFourPlayerFinGame.actionCounts.length) ≠ ⟨3, by simp⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have hne32 : (⟨3, by simp⟩ : Fin G.toFourPlayerFinGame.actionCounts.length) ≠ ⟨2, by simp⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  constructor
  · rintro ⟨σ, hσNE⟩
    have hsat0 : (runOf A4 σ).Satisfies (G4.goal ⟨0, by simp⟩) := by
      by_contra hnot0
      let b2 : Fin 2 := (σ ⟨2, by simp⟩).act (σ ⟨2, by simp⟩).init
      let b3 : Fin 2 := (σ ⟨3, by simp⟩).act (σ ⟨3, by simp⟩).init
      have hact0_2 : (runOf A4 σ).actions 0 ⟨2, by simp⟩ = b2 := by
        rw [runOf_actions, profileAction_apply, profileMachineState_zero]
      have hact0_3 : (runOf A4 σ).actions 0 ⟨3, by simp⟩ = b3 := by
        rw [runOf_actions, profileAction_apply, profileMachineState_zero]
      by_cases hbm : b2.val = b3.val
      · let b3' : Fin 2 := ⟨1 - b2.val, by omega⟩
        let σ' := updateProfile σ ⟨3, by simp⟩ (Strategy.const (A := A4) (i := ⟨3, by simp⟩) b3')
        have hdev3 : (runOf A4 σ').Satisfies (G4.goal ⟨3, by simp⟩) := by
          rw [Run.satisfies_iff, hg.2.2.2, FinGame.interpretLTL_or, LTL.sat_or]
          right
          rw [FinGame.interpretLTL_next, FinGame.interpretLTL_neg, LTL.sat_next, LTL.sat_neg]
          intro hmatch
          have hmatch' : LTL.Sat (runOf A4 σ').trace 0
              (G.toFourPlayerFinGame.interpretLTL (LTL.next (.var (G.propsMinusOne + 1)))) := by
            rw [FinGame.interpretLTL_next, LTL.sat_next]
            exact hmatch
          have heq := (fourPlayer_match_prop_iff G (runOf A4 σ')).mp hmatch'
          have h2' : (runOf A4 σ').actions 0 ⟨2, by simp⟩ = b2 := by
            rw [runOf_actions, updateProfile_action_ne σ hne23]
            simp [b2]
          have h3' : (runOf A4 σ').actions 0 ⟨3, by simp⟩ = b3' := by
            rw [runOf_actions, updateProfile_action_self]
            exact Strategy.const_act (A := A4) (i := ⟨3, by simp⟩) b3' _
          rw [h2', h3'] at heq
          dsimp only [b3'] at heq
          omega
        have hwin3 := (G4.mem_nashEqCostFree_iff σ).mp hσNE ⟨3, by simp⟩
          (Strategy.const (A := A4) (i := ⟨3, by simp⟩) b3') hdev3
        rw [Run.satisfies_iff, hg.2.2.2, FinGame.interpretLTL_or, LTL.sat_or] at hwin3
        rcases hwin3 with hφ | hnm
        · exact hnot0 (by rw [Run.satisfies_iff, hg.1]; exact hφ)
        · rw [FinGame.interpretLTL_next, FinGame.interpretLTL_neg, LTL.sat_next, LTL.sat_neg] at hnm
          have hmatch' : LTL.Sat (runOf A4 σ).trace 0
              (G.toFourPlayerFinGame.interpretLTL (LTL.next (.var (G.propsMinusOne + 1)))) :=
            (fourPlayer_match_prop_iff G (runOf A4 σ)).mpr (by rw [hact0_2, hact0_3]; exact hbm)
          rw [FinGame.interpretLTL_next, LTL.sat_next] at hmatch'
          exact hnm hmatch'
      · let σ' := updateProfile σ ⟨2, by simp⟩ (Strategy.const (A := A4) (i := ⟨2, by simp⟩) b3)
        have hdev2 : (runOf A4 σ').Satisfies (G4.goal ⟨2, by simp⟩) := by
          rw [Run.satisfies_iff, hg.2.2.1, FinGame.interpretLTL_or, LTL.sat_or]
          right
          rw [fourPlayer_match_prop_iff]
          have h2' : (runOf A4 σ').actions 0 ⟨2, by simp⟩ = b3 := by
            rw [runOf_actions, updateProfile_action_self]
            exact Strategy.const_act (A := A4) (i := ⟨2, by simp⟩) b3 _
          have h3' : (runOf A4 σ').actions 0 ⟨3, by simp⟩ = b3 := by
            rw [runOf_actions, updateProfile_action_ne σ hne32]
            simp [b3]
          rw [h2', h3']
        have hwin2 := (G4.mem_nashEqCostFree_iff σ).mp hσNE ⟨2, by simp⟩
          (Strategy.const (A := A4) (i := ⟨2, by simp⟩) b3) hdev2
        rw [Run.satisfies_iff, hg.2.2.1, FinGame.interpretLTL_or, LTL.sat_or] at hwin2
        rcases hwin2 with hφ | hm
        · exact hnot0 (by rw [Run.satisfies_iff, hg.1]; exact hφ)
        · have heq := (fourPlayer_match_prop_iff G (runOf A4 σ)).mp hm
          rw [hact0_2, hact0_3] at heq
          exact hbm heq
    -- Combine agents 0, 2, 3 into a single finite-state System strategy in `G`.
    let Q := Fin ((σ ⟨0, by simp⟩).stateCount + 1) ×
      Fin ((σ ⟨2, by simp⟩).stateCount + 1) × Fin ((σ ⟨3, by simp⟩).stateCount + 1)
    let _ : Nonempty Q :=
      ⟨((σ ⟨0, by simp⟩).init, (σ ⟨2, by simp⟩).init, (σ ⟨3, by simp⟩).init)⟩
    let qInit : Q := ((σ ⟨0, by simp⟩).init, (σ ⟨2, by simp⟩).init, (σ ⟨3, by simp⟩).init)
    let nextQ : Q → G.toArenaStructure.ActionProfile → Q := fun q α =>
      let α4 := liftAction4 G α ((σ ⟨2, by simp⟩).act q.2.1) ((σ ⟨3, by simp⟩).act q.2.2)
      ((σ ⟨0, by simp⟩).next q.1 α4, (σ ⟨2, by simp⟩).next q.2.1 α4,
        (σ ⟨3, by simp⟩).next q.2.2 α4)
    let actQ : Q → G.toArenaStructure.Ac 0 := fun q => (σ ⟨0, by simp⟩).act q.1
    let τ₀ : Strategy G.toArenaStructure 0 := Strategy.ofFintype (Q := Q) nextQ actQ qInit
    refine ⟨τ₀, fun τ₁ => ?_⟩
    let σ' := updateProfile σ ⟨1, by simp⟩ (liftEnv4 G τ₁)
    let prof2 := G.mkProfile τ₀ τ₁
    have hsync : ∀ t,
        projAction2 G (profileAction σ' t) = profileAction prof2 t ∧
        Nat.rec (motive := fun _ => Q) qInit (fun k q => nextQ q (profileAction prof2 k)) t =
          ((σ ⟨0, by simp⟩).runStateAt (profileAction σ') t,
           (σ ⟨2, by simp⟩).runStateAt (profileAction σ') t,
           (σ ⟨3, by simp⟩).runStateAt (profileAction σ') t) ∧
        (liftEnv4 G τ₁).runStateAt (profileAction σ') t =
          τ₁.runStateAt (profileAction prof2) t := by
      intro t
      induction t with
      | zero =>
        have hact : projAction2 G (profileAction σ' 0) = profileAction prof2 0 := by
          funext i
          rcases (show i = 0 ∨ i = 1 by
            rcases i with ⟨_ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]) with
            rfl | rfl
          · simp only [projAction2, ↓reduceDIte]
            rw [updateProfile_action_ne σ hne01, Strategy.runStateAt_zero,
              profileAction_eq_runStateAt]
            have hp0 : prof2 0 = τ₀ := G.mkProfile_zero τ₀ τ₁
            change (σ ⟨0, by simp⟩).act (σ ⟨0, by simp⟩).init =
              (prof2 0).act ((prof2 0).runStateAt (profileAction prof2) 0)
            rw [hp0, Strategy.ofFintype_act_runStateAt]
            rfl
          · simp only [projAction2, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceDIte]
            rw [updateProfile_action_self, Strategy.runStateAt_zero, profileAction_eq_runStateAt]
            have hp1 : prof2 1 = τ₁ := G.mkProfile_one τ₀ τ₁
            change (liftEnv4 G τ₁).act (liftEnv4 G τ₁).init =
              (prof2 1).act ((prof2 1).runStateAt (profileAction prof2) 0)
            rw [hp1, Strategy.runStateAt_zero]
        exact ⟨hact, by simp [qInit], by simp [liftEnv4]⟩
      | succ t ih =>
        obtain ⟨hact_t, hq_t, h1_t⟩ := ih
        have hα4 : liftAction4 G (profileAction prof2 t)
            ((σ ⟨2, by simp⟩).act ((σ ⟨2, by simp⟩).runStateAt (profileAction σ') t))
            ((σ ⟨3, by simp⟩).act ((σ ⟨3, by simp⟩).runStateAt (profileAction σ') t)) =
            profileAction σ' t := by
          funext i
          rcases i with ⟨i, hi⟩
          have h4 : i < 4 := by simpa using hi
          match i with
          | 0 =>
            have h := congrFun hact_t 0
            simpa [liftAction4, projAction2] using h.symm
          | 1 =>
            have h := congrFun hact_t 1
            simpa [liftAction4, projAction2] using h.symm
          | 2 =>
            dsimp only [liftAction4]
            exact (updateProfile_action_ne σ hne21 (liftEnv4 G τ₁) t).symm
          | 3 =>
            dsimp only [liftAction4]
            exact (updateProfile_action_ne σ hne31 (liftEnv4 G τ₁) t).symm
          | k + 4 => omega
        have hq_succ : Nat.rec (motive := fun _ => Q) qInit
            (fun k q => nextQ q (profileAction prof2 k)) (t + 1) =
            ((σ ⟨0, by simp⟩).runStateAt (profileAction σ') (t + 1),
             (σ ⟨2, by simp⟩).runStateAt (profileAction σ') (t + 1),
             (σ ⟨3, by simp⟩).runStateAt (profileAction σ') (t + 1)) := by
          change nextQ (Nat.rec (motive := fun _ => Q) qInit _ t) (profileAction prof2 t) = _
          rw [hq_t]
          dsimp only [nextQ]
          rw [hα4]
          simp only [Strategy.runStateAt_succ]
        have h1_succ : (liftEnv4 G τ₁).runStateAt (profileAction σ') (t + 1) =
            τ₁.runStateAt (profileAction prof2) (t + 1) := by
          rw [Strategy.runStateAt_succ, Strategy.runStateAt_succ, h1_t]
          change τ₁.next _ (projAction2 G (profileAction σ' t)) = _
          rw [hact_t]
        have hact_succ :
            projAction2 G (profileAction σ' (t + 1)) = profileAction prof2 (t + 1) := by
          funext i
          rcases (show i = 0 ∨ i = 1 by
            rcases i with ⟨_ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]) with
            rfl | rfl
          · simp only [projAction2, ↓reduceDIte]
            rw [profileAction_eq_runStateAt prof2 (t + 1) 0]
            have hp0 : prof2 0 = τ₀ := G.mkProfile_zero τ₀ τ₁
            change profileAction σ' (t + 1) ⟨0, by simp⟩ =
              (prof2 0).act ((prof2 0).runStateAt (profileAction prof2) (t + 1))
            rw [hp0, Strategy.ofFintype_act_runStateAt, hq_succ]
            dsimp only [actQ]
            exact updateProfile_action_ne σ hne01 (liftEnv4 G τ₁) (t + 1)
          · simp only [projAction2, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceDIte]
            rw [updateProfile_action_self, h1_succ, profileAction_eq_runStateAt prof2 (t + 1) 1]
            have hp1 : prof2 1 = τ₁ := G.mkProfile_one τ₀ τ₁
            change (liftEnv4 G τ₁).act _ =
              (prof2 1).act ((prof2 1).runStateAt (profileAction prof2) (t + 1))
            rw [hp1]
        exact ⟨hact_succ, hq_succ, h1_succ⟩
    have hstates : ∀ t,
        ((runOf A4 σ').states t).val / 2 = ((runOf G.toArenaStructure prof2).states t).val :=
      projAction2_run_states G (runOf A4 σ') (runOf G.toArenaStructure prof2)
        (fun t => by rw [runOf_actions, runOf_actions]; exact (hsync t).1)
    rw [← fourPlayer_sat_goal_iff G (runOf A4 σ') (runOf G.toArenaStructure prof2) hstates]
    by_contra hnot'
    have hdev1 : (runOf A4 σ').Satisfies (G4.goal ⟨1, by simp⟩) := by
      rw [Run.satisfies_iff] at hnot' ⊢
      rw [hg.2.1, FinGame.interpretLTL_neg, LTL.sat_neg]
      rw [hg.1] at hnot'
      exact hnot'
    have hwin1 := (G4.mem_nashEqCostFree_iff σ).mp hσNE ⟨1, by simp⟩ (liftEnv4 G τ₁) hdev1
    rw [Run.satisfies_iff, hg.2.1, FinGame.interpretLTL_neg, LTL.sat_neg] at hwin1
    rw [Run.satisfies_iff, hg.1] at hsat0
    exact hwin1 hsat0
  · rintro ⟨τ₀, hτ₀⟩
    let σ : StrategyProfile A4 := fun i =>
      match i with
      | ⟨0, _⟩ => liftSys4 G τ₀
      | ⟨1, _⟩ =>
        liftEnv4 G (Strategy.const (A := G.toArenaStructure) (i := 1)
          (cast (by simp) (0 : Fin (G.ac2MinusOne + 1))))
      | ⟨2, _⟩ => Strategy.const (A := A4) (i := ⟨2, by simp⟩) (0 : Fin 2)
      | ⟨3, _⟩ => Strategy.const (A := A4) (i := ⟨3, by simp⟩) (0 : Fin 2)
    have hrun_any : ∀ (σ₁' : Strategy A4 ⟨1, by simp⟩),
        (runOf A4 (updateProfile σ ⟨1, by simp⟩ σ₁')).Satisfies (G4.goal ⟨0, by simp⟩) := by
      intro σ₁'
      let σ' := updateProfile σ ⟨1, by simp⟩ σ₁'
      let τ₁ := projEnv2 G σ₁'
      let prof2 := G.mkProfile τ₀ τ₁
      have hsync : ∀ t,
          profileAction σ' t = liftAction4 G (profileAction prof2 t) 0 0 ∧
          (liftSys4 G τ₀).runStateAt (profileAction σ') t =
            τ₀.runStateAt (profileAction prof2) t ∧
          σ₁'.runStateAt (profileAction σ') t = τ₁.runStateAt (profileAction prof2) t := by
        intro t
        induction t with
        | zero =>
          have hact0 : profileAction σ' 0 = liftAction4 G (profileAction prof2 0) 0 0 := by
            funext i
            rcases i with ⟨i, hi⟩
            have h4 : i < 4 := by simpa using hi
            match i with
            | 0 =>
              rw [updateProfile_action_ne σ hne01, Strategy.runStateAt_zero]
              dsimp only [liftAction4, σ]
              rw [profileAction_eq_runStateAt prof2 0 0]
              have hp0 : prof2 0 = τ₀ := G.mkProfile_zero τ₀ τ₁
              change τ₀.act τ₀.init = (prof2 0).act ((prof2 0).runStateAt _ 0)
              rw [hp0, Strategy.runStateAt_zero]
            | 1 =>
              rw [updateProfile_action_self, Strategy.runStateAt_zero]
              dsimp only [liftAction4]
              rw [profileAction_eq_runStateAt prof2 0 1]
              have hp1 : prof2 1 = τ₁ := G.mkProfile_one τ₀ τ₁
              change σ₁'.act σ₁'.init = (prof2 1).act ((prof2 1).runStateAt _ 0)
              rw [hp1, Strategy.runStateAt_zero]
            | 2 =>
              rw [updateProfile_action_ne σ hne21]
              exact Strategy.const_act (A := A4) (i := ⟨2, by simp⟩) (0 : Fin 2) _
            | 3 =>
              rw [updateProfile_action_ne σ hne31]
              exact Strategy.const_act (A := A4) (i := ⟨3, by simp⟩) (0 : Fin 2) _
            | k + 4 => omega
          exact ⟨hact0, by simp only [Strategy.runStateAt_zero],
            by simp only [Strategy.runStateAt_zero]; rfl⟩
        | succ t ih =>
          obtain ⟨hact_t, h0_t, h1_t⟩ := ih
          have h0_s : (liftSys4 G τ₀).runStateAt (profileAction σ') (t + 1) =
              τ₀.runStateAt (profileAction prof2) (t + 1) := by
            rw [Strategy.runStateAt_succ, Strategy.runStateAt_succ, h0_t]
            change τ₀.next _ (projAction2 G (profileAction σ' t)) = _
            rw [hact_t, projAction2_liftAction4]
          have h1_s : σ₁'.runStateAt (profileAction σ') (t + 1) =
              τ₁.runStateAt (profileAction prof2) (t + 1) := by
            rw [Strategy.runStateAt_succ, Strategy.runStateAt_succ, h1_t, hact_t]
          have hact_s :
              profileAction σ' (t + 1) = liftAction4 G (profileAction prof2 (t + 1)) 0 0 := by
            funext i
            rcases i with ⟨i, hi⟩
            have h4 : i < 4 := by simpa using hi
            match i with
            | 0 =>
              rw [updateProfile_action_ne σ hne01]
              dsimp only [σ, liftAction4]
              rw [h0_s, profileAction_eq_runStateAt prof2 (t + 1) 0]
              have hp0 : prof2 0 = τ₀ := G.mkProfile_zero τ₀ τ₁
              change τ₀.act _ = (prof2 0).act ((prof2 0).runStateAt _ (t + 1))
              rw [hp0]
            | 1 =>
              rw [updateProfile_action_self, h1_s]
              dsimp only [liftAction4]
              rw [profileAction_eq_runStateAt prof2 (t + 1) 1]
              have hp1 : prof2 1 = τ₁ := G.mkProfile_one τ₀ τ₁
              change σ₁'.act _ = (prof2 1).act ((prof2 1).runStateAt _ (t + 1))
              rw [hp1]
            | 2 =>
              rw [updateProfile_action_ne σ hne21]
              exact Strategy.const_act (A := A4) (i := ⟨2, by simp⟩) (0 : Fin 2) _
            | 3 =>
              rw [updateProfile_action_ne σ hne31]
              exact Strategy.const_act (A := A4) (i := ⟨3, by simp⟩) (0 : Fin 2) _
            | k + 4 => omega
          exact ⟨hact_s, h0_s, h1_s⟩
      have hstates : ∀ t,
          ((runOf A4 σ').states t).val / 2 = ((runOf G.toArenaStructure prof2).states t).val :=
        projAction2_run_states G (runOf A4 σ') (runOf G.toArenaStructure prof2)
          (fun t => by rw [runOf_actions, runOf_actions, (hsync t).1, projAction2_liftAction4])
      rw [fourPlayer_sat_goal_iff G (runOf A4 σ') (runOf G.toArenaStructure prof2) hstates]
      exact hτ₀ τ₁
    have hsat_self : (runOf A4 σ).Satisfies (G4.goal ⟨0, by simp⟩) := by
      have hupd : updateProfile σ ⟨1, by simp⟩ (σ ⟨1, by simp⟩) = σ := by
        funext i
        by_cases hi : i = ⟨1, by simp⟩
        · subst hi; rw [updateProfile_self]
        · rw [updateProfile_ne σ hi]
      have h := hrun_any (σ ⟨1, by simp⟩)
      rwa [hupd] at h
    refine ⟨σ, (G4.mem_nashEqCostFree_iff σ).mpr ?_⟩
    intro i σi' hdev
    rcases i with ⟨i, hi⟩
    have h4 : i < 4 := by simpa using hi
    match i with
    | 0 => exact hsat_self
    | 1 =>
      exfalso
      have hsat' := hrun_any σi'
      rw [Run.satisfies_iff, hg.2.1, FinGame.interpretLTL_neg, LTL.sat_neg] at hdev
      rw [Run.satisfies_iff, hg.1] at hsat'
      exact hdev hsat'
    | 2 =>
      rw [Run.satisfies_iff, hg.2.2.1, FinGame.interpretLTL_or, LTL.sat_or]
      left
      rw [Run.satisfies_iff, hg.1] at hsat_self
      exact hsat_self
    | 3 =>
      rw [Run.satisfies_iff, hg.2.2.2, FinGame.interpretLTL_or, LTL.sat_or]
      left
      rw [Run.satisfies_iff, hg.1] at hsat_self
      exact hsat_self
    | k + 4 => omega

/-! ### Polynomial-Time Computability of `toFourPlayerFinGame` -/

private def fourPlayerTransCell (par : ℕ × ℕ × List ℕ) (idx4 : ℕ) : ℕ :=
  let idx2 := idx4 % par.2.1
  let qv := idx4 / par.2.1
  let nextS := (par.2.2.getD idx2 0) % par.1
  let m : ℕ := if qv == 0 || qv == 3 then 1 else 0
  2 * nextS + m

private theorem computableInPolyTime_fourPlayerTransCell :
    ComputableInPolyTime (fun r : (ℕ × ℕ × List ℕ) × ℕ => fourPlayerTransCell r.1 r.2)
      (encPair (encPair encUnary (encPair encUnary (encList encUnary))) encUnary) encUnary := by
  let eCellPar := encPair encUnary (encPair encUnary (encList encUnary))
  let eCellIn := encPair eCellPar encUnary
  have hc_numS : ComputableInPolyTime (fun r : (ℕ × ℕ × List ℕ) × ℕ => r.1.1)
      eCellIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst eCellPar encUnary)
  have hc_p2 : ComputableInPolyTime (fun r : (ℕ × ℕ × List ℕ) × ℕ => r.1.2.1)
      eCellIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst eCellPar encUnary))
  have hc_row : ComputableInPolyTime (fun r : (ℕ × ℕ × List ℕ) × ℕ => r.1.2.2)
      eCellIn (encList encUnary) :=
    (ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst eCellPar encUnary))
  have hc_idx4 : ComputableInPolyTime (fun r : (ℕ × ℕ × List ℕ) × ℕ => r.2)
      eCellIn encUnary := ComputableInPolyTime.snd eCellPar encUnary
  have hc_idx2 : ComputableInPolyTime (fun r : (ℕ × ℕ × List ℕ) × ℕ => r.2 % r.1.2.1)
      eCellIn encUnary :=
    ComputableInPolyTime.unary_mod.comp (hc_idx4.prod hc_p2)
  have hc_qv : ComputableInPolyTime (fun r : (ℕ × ℕ × List ℕ) × ℕ => r.2 / r.1.2.1)
      eCellIn encUnary :=
    ComputableInPolyTime.unary_div.comp (hc_idx4.prod hc_p2)
  have hc_raw : ComputableInPolyTime
      (fun r : (ℕ × ℕ × List ℕ) × ℕ => r.1.2.2.getD (r.2 % r.1.2.1) 0)
      eCellIn encUnary :=
    ComputableInPolyTime.listGetDWithInput hc_row hc_idx2 0
  have hc_nextS : ComputableInPolyTime
      (fun r : (ℕ × ℕ × List ℕ) × ℕ => (r.1.2.2.getD (r.2 % r.1.2.1) 0) % r.1.1)
      eCellIn encUnary :=
    ComputableInPolyTime.unary_mod.comp (hc_raw.prod hc_numS)
  have hc_cond : ComputableInPolyTime
      (fun r : (ℕ × ℕ × List ℕ) × ℕ => (r.2 / r.1.2.1 == 0) || (r.2 / r.1.2.1 == 3))
      eCellIn encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_beq hc_qv (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.unary_beq hc_qv (ComputableInPolyTime.const 3))
  have hc_m : ComputableInPolyTime
      (fun r : (ℕ × ℕ × List ℕ) × ℕ =>
        if (r.2 / r.1.2.1 == 0 || r.2 / r.1.2.1 == 3) then (1 : ℕ) else 0)
      eCellIn encUnary :=
    ComputableInPolyTime.ite (encMid := encUnary) hc_cond
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  unfold fourPlayerTransCell
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hc_nextS) hc_m

private def fourPlayerTransRow (par : ℕ × ℕ × List (List ℕ)) (s4 : ℕ) : List ℕ :=
  (List.range (4 * par.2.1)).map (fourPlayerTransCell (par.1, par.2.1, par.2.2.getD (s4 / 2) []))

private theorem computableInPolyTime_fourPlayerTransRow :
    ComputableInPolyTime (fun q : (ℕ × ℕ × List (List ℕ)) × ℕ => fourPlayerTransRow q.1 q.2)
      (encPair (encPair encUnary (encPair encUnary (encList (encList encUnary)))) encUnary)
      (encList encUnary) := by
  let ePar := encPair encUnary (encPair encUnary (encList (encList encUnary)))
  let eCellPar := encPair encUnary (encPair encUnary (encList encUnary))
  have hq_numS : ComputableInPolyTime (fun q : (ℕ × ℕ × List (List ℕ)) × ℕ => q.1.1)
      (encPair ePar encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst ePar encUnary)
  have hq_p2 : ComputableInPolyTime (fun q : (ℕ × ℕ × List (List ℕ)) × ℕ => q.1.2.1)
      (encPair ePar encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst ePar encUnary))
  have hq_tbl : ComputableInPolyTime (fun q : (ℕ × ℕ × List (List ℕ)) × ℕ => q.1.2.2)
      (encPair ePar encUnary) (encList (encList encUnary)) :=
    (ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst ePar encUnary))
  have hq_s4div2 : ComputableInPolyTime (fun q : (ℕ × ℕ × List (List ℕ)) × ℕ => q.2 / 2)
      (encPair ePar encUnary) encUnary :=
    ComputableInPolyTime.unary_div.comp
      ((ComputableInPolyTime.snd ePar encUnary).prod (ComputableInPolyTime.const 2))
  have hrowPar : ComputableInPolyTime
      (fun q : (ℕ × ℕ × List (List ℕ)) × ℕ =>
        (q.1.1, q.1.2.1, q.1.2.2.getD (q.2 / 2) []))
      (encPair ePar encUnary) eCellPar :=
    hq_numS.prod (hq_p2.prod (ComputableInPolyTime.listGetDWithInput hq_tbl hq_s4div2 []))
  have hrng : ComputableInPolyTime
      (fun q : (ℕ × ℕ × List (List ℕ)) × ℕ => List.range (4 * q.1.2.1))
      (encPair ePar encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hq_p2)
  unfold fourPlayerTransRow
  exact ComputableInPolyTime.mapWith computableInPolyTime_fourPlayerTransCell hrowPar hrng

private lemma computableInPolyTime_twoPlayer_fields :
    ComputableInPolyTime (fun G : TwoPlayerGame => G.statesMinusOne) encTwoPlayerGame encUnary ∧
    ComputableInPolyTime (fun G : TwoPlayerGame => G.propsMinusOne) encTwoPlayerGame encUnary ∧
    ComputableInPolyTime (fun G : TwoPlayerGame => G.ac1MinusOne) encTwoPlayerGame encUnary ∧
    ComputableInPolyTime (fun G : TwoPlayerGame => G.ac2MinusOne) encTwoPlayerGame encUnary ∧
    ComputableInPolyTime (fun G : TwoPlayerGame => G.transTable)
      encTwoPlayerGame (encList (encList encUnary)) ∧
    ComputableInPolyTime (fun G : TwoPlayerGame => G.labelTable)
      encTwoPlayerGame (encList encBits) := by
  have hrep := computableInPolyTime_twoPlayerToRep
  unfold TwoPlayerGame.encRep at hrep
  have hS := (ComputableInPolyTime.fst encUnary _).comp hrep
  have hr1 := (ComputableInPolyTime.snd encUnary _).comp hrep
  have hP := (ComputableInPolyTime.fst encUnary _).comp hr1
  have hr2 := (ComputableInPolyTime.snd encUnary _).comp hr1
  have hA1 := (ComputableInPolyTime.fst encUnary _).comp hr2
  have hr3 := (ComputableInPolyTime.snd encUnary _).comp hr2
  have hA2 := (ComputableInPolyTime.fst encUnary _).comp hr3
  have hr4 := (ComputableInPolyTime.snd encUnary _).comp hr3
  have hTr := (ComputableInPolyTime.fst (encList (encList encUnary)) _).comp hr4
  have hr5 := (ComputableInPolyTime.snd (encList (encList encUnary)) _).comp hr4
  have hLab := (ComputableInPolyTime.fst (encList encBits) _).comp hr5
  exact ⟨hS, hP, hA1, hA2, hTr, hLab⟩

private theorem computableInPolyTime_fourPlayerTransTable :
    ComputableInPolyTime fourPlayerTransTable encTwoPlayerGame (encList (encList encUnary)) := by
  obtain ⟨hS, -, hA1, hA2, hTr, -⟩ := computableInPolyTime_twoPlayer_fields
  have hnumS : ComputableInPolyTime (fun G : TwoPlayerGame => G.statesMinusOne + 1)
      encTwoPlayerGame encUnary :=
    ComputableInPolyTime.unary_add' hS (ComputableInPolyTime.const 1)
  have h2S : ComputableInPolyTime (fun G : TwoPlayerGame => 2 * (G.statesMinusOne + 1))
      encTwoPlayerGame encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hnumS
  have hp2 : ComputableInPolyTime
      (fun G : TwoPlayerGame => (G.ac1MinusOne + 1) * (G.ac2MinusOne + 1))
      encTwoPlayerGame encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hA1 (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_add' hA2 (ComputableInPolyTime.const 1))
  let ePar := encPair encUnary (encPair encUnary (encList (encList encUnary)))
  have hpar : ComputableInPolyTime
      (fun G : TwoPlayerGame =>
        (G.statesMinusOne + 1, (G.ac1MinusOne + 1) * (G.ac2MinusOne + 1), G.transTable))
      encTwoPlayerGame ePar := hnumS.prod (hp2.prod hTr)
  have hres := ComputableInPolyTime.mapWith computableInPolyTime_fourPlayerTransRow hpar
    (ComputableInPolyTime.range.comp h2S)
  have heq : (fun x : TwoPlayerGame =>
      (List.range (2 * (x.statesMinusOne + 1))).map
        (fun a => fourPlayerTransRow
          ((x.statesMinusOne + 1, (x.ac1MinusOne + 1) * (x.ac2MinusOne + 1), x.transTable), a).1
          ((x.statesMinusOne + 1, (x.ac1MinusOne + 1) * (x.ac2MinusOne + 1), x.transTable), a).2)) =
      fourPlayerTransTable := by
    funext G; rfl
  simpa only [Function.comp_def, heq] using hres

private theorem computableInPolyTime_fourPlayerLabelTable :
    ComputableInPolyTime fourPlayerLabelTable encTwoPlayerGame (encList encBits) := by
  obtain ⟨hS, hP, -, -, -, hLab⟩ := computableInPolyTime_twoPlayer_fields
  have h2S : ComputableInPolyTime (fun G : TwoPlayerGame => 2 * (G.statesMinusOne + 1))
      encTwoPlayerGame encUnary := by polytime
  have hnumP : ComputableInPolyTime (fun G : TwoPlayerGame => G.propsMinusOne + 1)
      encTwoPlayerGame encUnary := by polytime
  let ePar := encPair encUnary (encList encBits)
  have hpar : ComputableInPolyTime
      (fun G : TwoPlayerGame => (G.propsMinusOne + 1, G.labelTable))
      encTwoPlayerGame ePar := hnumP.prod hLab
  let eQ := encPair ePar encUnary
  have hq_numP : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × ℕ => q.1.1)
      eQ encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst ePar encUnary)
  have hq_lab : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × ℕ => q.1.2)
      eQ (encList encBits) :=
    (ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst ePar encUnary)
  have hq_s4 : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × ℕ => q.2)
      eQ encUnary := ComputableInPolyTime.snd ePar encUnary
  have hq_s4div2 : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × ℕ => q.2 / 2)
      eQ encUnary :=
    ComputableInPolyTime.unary_div.comp (hq_s4.prod (ComputableInPolyTime.const 2))
  have hq_row : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × ℕ => q.1.2.getD (q.2 / 2) [])
      eQ encBits :=
    ComputableInPolyTime.listGetDWithInput hq_lab hq_s4div2 []
  have hbit : ComputableInPolyTime
      (fun qp : ((ℕ × List (List Bool)) × ℕ) × ℕ =>
        (qp.1.1.2.getD (qp.1.2 / 2) []).getD qp.2 false)
      (encPair eQ encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput
      (hq_row.comp (ComputableInPolyTime.fst eQ encUnary))
      (ComputableInPolyTime.snd eQ encUnary) false
  have hrowBits : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × ℕ =>
        (List.range q.1.1).map fun p => (q.1.2.getD (q.2 / 2) []).getD p false)
      eQ encBits :=
    ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hq_numP) hbit
  have hmBool : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × ℕ => q.2 % 2 == 1)
      eQ encBool :=
    ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_mod.comp (hq_s4.prod (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 1)
  have hmBit : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × ℕ => [q.2 % 2 == 1])
      eQ encBits := by
    have h := ComputableInPolyTime.ite (encMid := encBits) hmBool
      (ComputableInPolyTime.const [true]) (ComputableInPolyTime.const [false])
    have heq : (fun q : (ℕ × List (List Bool)) × ℕ =>
        if (q.2 % 2 == 1) then [true] else [false]) =
        fun q => [q.2 % 2 == 1] := by
      funext q; cases (q.2 % 2 == 1) <;> rfl
    rwa [heq] at h
  have hrow : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × ℕ =>
        ((List.range q.1.1).map fun p => (q.1.2.getD (q.2 / 2) []).getD p false) ++
          [q.2 % 2 == 1])
      eQ encBits :=
    ComputableInPolyTime.bitsAppend hrowBits hmBit
  unfold fourPlayerLabelTable
  exact ComputableInPolyTime.mapWith hrow hpar (ComputableInPolyTime.range.comp h2S)

private theorem computableInPolyTime_fourPlayerGoals :
    ComputableInPolyTime fourPlayerGoals encTwoPlayerGame (encList encLTLNat) := by
  have hrep := computableInPolyTime_twoPlayerToRep
  unfold TwoPlayerGame.encRep at hrep
  have hr1 := (ComputableInPolyTime.snd encUnary _).comp hrep
  have hP : ComputableInPolyTime (fun G : TwoPlayerGame => G.propsMinusOne)
      encTwoPlayerGame encUnary := (ComputableInPolyTime.fst encUnary _).comp hr1
  have hr2 := (ComputableInPolyTime.snd encUnary _).comp hr1
  have hr3 := (ComputableInPolyTime.snd encUnary _).comp hr2
  have hr4 := (ComputableInPolyTime.snd encUnary _).comp hr3
  have hr5 := (ComputableInPolyTime.snd (encList (encList encUnary)) _).comp hr4
  have hGoal : ComputableInPolyTime (fun G : TwoPlayerGame => G.goal)
      encTwoPlayerGame encLTLNat :=
    (ComputableInPolyTime.snd (encList encBits) encLTLNat).comp hr5
  have hnumP : ComputableInPolyTime (fun G : TwoPlayerGame => G.propsMinusOne + 1)
      encTwoPlayerGame encUnary := by polytime
  have hφ : ComputableInPolyTime
      (fun G : TwoPlayerGame => G.goal.clamp (G.propsMinusOne + 1))
      encTwoPlayerGame encLTLNat :=
    computableInPolyTime_ltlClamp.comp (hnumP.prod hGoal)
  have htokφ : ComputableInPolyTime
      (fun G : TwoPlayerGame => ltlToTokens (G.goal.clamp (G.propsMinusOne + 1)))
      encTwoPlayerGame (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_ltlToTokens.comp hφ
  have hnegφ : ComputableInPolyTime
      (fun G : TwoPlayerGame => LTL.neg (G.goal.clamp (G.propsMinusOne + 1)))
      encTwoPlayerGame encLTLNat := by
    apply computableInPolyTime_ltlOfTokens
    have hfun : (fun G : TwoPlayerGame =>
        ltlToTokens (LTL.neg (G.goal.clamp (G.propsMinusOne + 1)))) =
        fun G => (2, 0) :: ltlToTokens (G.goal.clamp (G.propsMinusOne + 1)) := by
      funext G; simp
    rw [hfun]
    polytime
  have hg2 : ComputableInPolyTime
      (fun G : TwoPlayerGame =>
        LTL.or (G.goal.clamp (G.propsMinusOne + 1)) (LTL.next (.var (G.propsMinusOne + 1))))
      encTwoPlayerGame encLTLNat := by
    apply computableInPolyTime_ltlOfTokens
    have hfun : (fun G : TwoPlayerGame =>
        ltlToTokens (LTL.or (G.goal.clamp (G.propsMinusOne + 1))
          (LTL.next (.var (G.propsMinusOne + 1))))) =
        fun G => (3, 0) :: (ltlToTokens (G.goal.clamp (G.propsMinusOne + 1)) ++
          [(4, 0), (1, G.propsMinusOne + 1)]) := by
      funext G; simp
    rw [hfun]
    polytime
  have hg3 : ComputableInPolyTime
      (fun G : TwoPlayerGame =>
        LTL.or (G.goal.clamp (G.propsMinusOne + 1))
          (LTL.next (LTL.neg (.var (G.propsMinusOne + 1)))))
      encTwoPlayerGame encLTLNat := by
    apply computableInPolyTime_ltlOfTokens
    have hfun : (fun G : TwoPlayerGame =>
        ltlToTokens (LTL.or (G.goal.clamp (G.propsMinusOne + 1))
          (LTL.next (LTL.neg (.var (G.propsMinusOne + 1)))))) =
        fun G => (3, 0) :: (ltlToTokens (G.goal.clamp (G.propsMinusOne + 1)) ++
          [(4, 0), (2, 0), (1, G.propsMinusOne + 1)]) := by
      funext G; simp
    rw [hfun]
    polytime
  unfold fourPlayerGoals
  exact ComputableInPolyTime.cons' hφ
    (ComputableInPolyTime.cons' hnegφ
      (ComputableInPolyTime.cons' hg2
        (ComputableInPolyTime.cons' hg3 (ComputableInPolyTime.const []))))

theorem computableInPolyTime_toFourPlayerFinGame :
    ComputableInPolyTime TwoPlayerGame.toFourPlayerFinGame encTwoPlayerGame encFinGame := by
  obtain ⟨hS, hP, hA1, hA2, -, -⟩ := computableInPolyTime_twoPlayer_fields
  have h2S_sub : ComputableInPolyTime (fun G : TwoPlayerGame => 2 * (G.statesMinusOne + 1) - 1)
      encTwoPlayerGame encUnary := by polytime
  have hnumP : ComputableInPolyTime (fun G : TwoPlayerGame => G.propsMinusOne + 1)
      encTwoPlayerGame encUnary := by polytime
  have hac : ComputableInPolyTime
      (fun G : TwoPlayerGame => [G.ac1MinusOne, G.ac2MinusOne, 1, 1])
      encTwoPlayerGame (encList encUnary) := by polytime
  exact computableInPolyTime_mkFinGame h2S_sub hnumP hac
    computableInPolyTime_fourPlayerTransTable computableInPolyTime_fourPlayerLabelTable
    (ComputableInPolyTime.const []) computableInPolyTime_fourPlayerGoals

/-- Polynomial-time many-one reduction from 2-player finite-state LTL synthesis to
`NEExistenceProblem` (`NE(𝒢⁰) ≠ ∅`). -/
theorem polyTimeReducible_twoPlayerSynth_neExistence :
    PolyTimeReducible encTwoPlayerGame encFinGame TwoPlayerSynthProblem NEExistenceProblem :=
  ⟨TwoPlayerGame.toFourPlayerFinGame, computableInPolyTime_toFourPlayerFinGame, fun G => by
    rw [mem_twoPlayerSynthProblem_iff, mem_NEExistenceProblem_iff]
    exact (toFourPlayerFinGame_nashEqCostFree_iff G).symm⟩

end

end Papers.arxiv_2307_05076
