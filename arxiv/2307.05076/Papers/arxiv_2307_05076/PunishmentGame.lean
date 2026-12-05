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
public import Papers.arxiv_2307_05076.Automata.PitermanProof
public import Papers.arxiv_2307_05076.Automata.ParityGames
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Find

/-!
# Punishment Parity Games for Concurrent Games with LTL Goals

Compiles LTL objectives of a finite concurrent game `G` to deterministic min-parity automata
(`gameDPW`) and constructs the two-half-step punishment parity game (`punGame`) for each agent
`i`, proving both the escape-strategy lemma (`exists_escape_of_not_punished`) and the coalition
punishing-selector lemma (`exists_punishing_selector`) from Zielonka's memoryless determinacy.

## Main definitions

* `Papers.arxiv_2307_05076.gameDPW`: deterministic parity automaton for a `FinGame` formula.
* `Papers.arxiv_2307_05076.punGame`: two-half-step punishment parity game for agent `i`.
* `Papers.arxiv_2307_05076.isPunished`: whether coalition `N \ {i}` can punish agent `i` from
  `(s, q)`.

## Main results

* `Papers.arxiv_2307_05076.exists_escape_of_not_punished`: finite-state escaping deviation
  strategy for agent `i` from any non-punished post-deviation configuration.
* `Papers.arxiv_2307_05076.exists_punishing_selector`: memoryless coalition punishing selector
  preventing agent `i` from satisfying `γ_i` from any punished configuration.
-/

namespace Papers.arxiv_2307_05076

public section

/-! ### Game Valuation and Formula DPWs -/

/-- State valuation of `G` matching `FinGame.toConcurrentGame.label` modulo `propsMinusOne + 1`. -/
def gameVal (G : FinGame) (s : Fin (G.statesMinusOne + 1)) (p : ℕ) : Bool :=
  G.labelRaw s.val (p % (G.propsMinusOne + 1))

theorem gameVal_eq (G : FinGame) (s : Fin (G.statesMinusOne + 1)) (p : ℕ) :
    gameVal G s p = (G.labelTable.getD s.val []).getD (p % (G.propsMinusOne + 1)) false := by
  unfold gameVal; exact G.labelRaw_eq s.val (p % (G.propsMinusOne + 1))

/-- Vardi–Wolper NBW for formula `φ` over the arena states of `G`. -/
abbrev gameNBW (G : FinGame) (φ : LTL ℕ) : NBW (G.statesMinusOne + 1) :=
  ltlToNBW (G.statesMinusOne + 1) (gameVal G) φ

theorem gameNBW_eq (G : FinGame) (φ : LTL ℕ) :
    gameNBW G φ = ltlToNBW (G.statesMinusOne + 1) (gameVal G) φ := rfl

/-- Safra–Piterman DPW for formula `φ` over the arena states of `G`. -/
abbrev gameDPW (G : FinGame) (φ : LTL ℕ) : DPW (G.statesMinusOne + 1) :=
  nbwToDPW (gameNBW G φ)

/-- Goal formula of agent `i` in `G`. -/
abbrev gameAgentGoal (G : FinGame) (i : Fin G.actionCounts.length) : LTL ℕ :=
  G.goals.getD i.val .top

theorem gameAgentGoal_eq (G : FinGame) (i : Fin G.actionCounts.length) :
    gameAgentGoal G i = G.goals.getD i.val .top := rfl

/-- Run satisfaction of `G.interpretLTL φ` coincides with acceptance by `gameDPW G φ`. -/
theorem gameDPW_accepts_iff_satisfies (G : FinGame) (φ : LTL ℕ)
    (ρ : Run G.toConcurrentGame.toArenaStructure) :
    (gameDPW G φ).Accepts ρ.states ↔ ρ.Satisfies (G.interpretLTL φ) := by
  rw [nbwToDPW_accepts_iff, ltlToNBW_accepts_iff, Run.satisfies_iff, FinGame.sat_interpretLTL]
  have htr : (fun t => { p : ℕ | gameVal G (ρ.states t) p = true }) =
      (fun t => (fun p : ℕ => (⟨p % (G.propsMinusOne + 1), Nat.mod_lt p (Nat.succ_pos _)⟩ :
        Fin (G.propsMinusOne + 1))) ⁻¹' ρ.trace t) := by
    funext t; rw [Run.trace_apply]; ext p; rfl
  rw [htr]

/-- Priority upper bound on `gameDPW G φ`. -/
theorem gameDPW_prio_lt (G : FinGame) (φ : LTL ℕ) (q : Fin (gameDPW G φ).numStates) :
    (gameDPW G φ).prio q < 2 * (gameNBW G φ).numStates + 2 := by
  change q.val % (2 * (gameNBW G φ).numStates + 2) < 2 * (gameNBW G φ).numStates + 2
  exact Nat.mod_lt _ (by omega)

/-- DPW state evolution starting from an arbitrary state `q₀`. -/
def DPW.runFrom {A : ℕ} (D : DPW A) (q₀ : Fin D.numStates) (w : ℕ → Fin A) :
    ℕ → Fin D.numStates
  | 0 => q₀
  | t + 1 => D.step (D.runFrom q₀ w t) (w t)

theorem DPW.run_add {A : ℕ} (D : DPW A) (w : ℕ → Fin A) (t₀ k : ℕ) :
    D.run w (t₀ + k) = D.runFrom (D.run w t₀) (fun m => w (t₀ + m)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega]
    change D.step (D.run w (t₀ + k)) (w (t₀ + k)) =
      D.step (D.runFrom (D.run w t₀) (fun m => w (t₀ + m)) k) (w (t₀ + k))
    rw [ih]

/-! ### Two-Half-Step Punishment Parity Game -/

/-- Number of vertices in the punishment parity game for `(G, D)`:
`S * Q` full vertices plus `S * Q * P` half vertices. -/
abbrev punNumVerts (G : FinGame) (D : DPW (G.statesMinusOne + 1)) : ℕ :=
  (G.statesMinusOne + 1) * D.numStates * (1 + profileCount G.actionCounts)

theorem punNumVerts_eq (G : FinGame) (D : DPW (G.statesMinusOne + 1)) :
    punNumVerts G D =
      (G.statesMinusOne + 1) * D.numStates * (1 + profileCount G.actionCounts) := rfl

/-- Full vertex index `(0, s, q)` in `punGame G D i`. -/
def fullVert (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates) : Fin (punNumVerts G D) :=
  ⟨s.val * D.numStates + q.val, by
    have h1 : s.val * D.numStates + q.val < (G.statesMinusOne + 1) * D.numStates := by
      have hs : s.val + 1 ≤ G.statesMinusOne + 1 := s.isLt
      have hq : q.val < D.numStates := q.isLt
      calc s.val * D.numStates + q.val
          < s.val * D.numStates + D.numStates := Nat.add_lt_add_left hq _
        _ = (s.val + 1) * D.numStates := by ring
        _ ≤ (G.statesMinusOne + 1) * D.numStates := Nat.mul_le_mul_right _ hs
    have h2 : (G.statesMinusOne + 1) * D.numStates ≤ punNumVerts G D :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact lt_of_lt_of_le h1 h2⟩

theorem fullVert_val (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates) :
    (fullVert G D s q).val = s.val * D.numStates + q.val := by
  rfl

/-- Half vertex index `(1, s, q, α)` in `punGame G D i`. -/
def halfVert (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates)
    (α : Fin (profileCount G.actionCounts)) : Fin (punNumVerts G D) :=
  ⟨(G.statesMinusOne + 1) * D.numStates +
      (s.val * D.numStates + q.val) * profileCount G.actionCounts + α.val, by
    have hP : 0 < profileCount G.actionCounts := profileCount_pos _
    have hsq : s.val * D.numStates + q.val < (G.statesMinusOne + 1) * D.numStates := by
      have hs : s.val + 1 ≤ G.statesMinusOne + 1 := s.isLt
      have hq : q.val < D.numStates := q.isLt
      calc s.val * D.numStates + q.val
          < s.val * D.numStates + D.numStates := Nat.add_lt_add_left hq _
        _ = (s.val + 1) * D.numStates := by ring
        _ ≤ (G.statesMinusOne + 1) * D.numStates := Nat.mul_le_mul_right _ hs
    have hsq1 : s.val * D.numStates + q.val + 1 ≤ (G.statesMinusOne + 1) * D.numStates := hsq
    have hmul : (s.val * D.numStates + q.val) * profileCount G.actionCounts + α.val <
        (G.statesMinusOne + 1) * D.numStates * profileCount G.actionCounts := by
      calc (s.val * D.numStates + q.val) * profileCount G.actionCounts + α.val
          < (s.val * D.numStates + q.val) * profileCount G.actionCounts +
              profileCount G.actionCounts := Nat.add_lt_add_left α.isLt _
        _ = (s.val * D.numStates + q.val + 1) * profileCount G.actionCounts := by ring
        _ ≤ (G.statesMinusOne + 1) * D.numStates * profileCount G.actionCounts :=
            Nat.mul_le_mul_right _ hsq1
    unfold punNumVerts
    have hdist : (G.statesMinusOne + 1) * D.numStates * (1 + profileCount G.actionCounts) =
        (G.statesMinusOne + 1) * D.numStates +
          (G.statesMinusOne + 1) * D.numStates * profileCount G.actionCounts := by ring
    omega⟩

/-- Two-half-step punishment parity game for agent `i` and DPW `D`.
* Full vertices `(0, s, q)` are owned by Player 1 (`true`, coalition `N \ {i}`), who picks any
  action profile index `α < P` and moves to half vertex `(1, s, q, α)`.
* Half vertices `(1, s, q, α)` are owned by Player 0 (`false`, agent `i`), who picks any action
  `a < |Ac_i|` and moves to full vertex `(0, transRaw s (setActionIdx α i a), D.step q s)`.
* Both `(0, s, q)` and `(1, s, q, α)` carry priority `D.prio q`. -/
abbrev punGame (G : FinGame) (D : DPW (G.statesMinusOne + 1)) (i : Fin G.actionCounts.length)
    (hQ : 0 < D.numStates) : ParityGame where
  numVerts := punNumVerts G D
  owner u := decide (u.val < (G.statesMinusOne + 1) * D.numStates)
  prio u :=
    let SQ := (G.statesMinusOne + 1) * D.numStates
    let P := profileCount G.actionCounts
    let sq := if u.val < SQ then u.val else (u.val - SQ) / P
    D.prio ⟨sq % D.numStates, Nat.mod_lt _ hQ⟩
  edge u v :=
    let SQ := (G.statesMinusOne + 1) * D.numStates
    let P := profileCount G.actionCounts
    if u.val < SQ then
      decide (SQ ≤ v.val ∧ (v.val - SQ) / P = u.val)
    else
      let rem := u.val - SQ
      let sq := rem / P
      let α := rem % P
      let s := sq / D.numStates
      let q := sq % D.numStates
      let q' := (D.step ⟨q, Nat.mod_lt _ hQ⟩ ⟨s % (G.statesMinusOne + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩).val
      (List.range (G.actionCounts[i] + 1)).any fun a =>
        let s' := G.transRaw s (setActionIdx G.actionCounts α i.val a)
        v.val == s' * D.numStates + q'

theorem punGame_owner_full (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates)
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates) :
    (punGame G D i hQ).owner (fullVert G D s q) = true := by
  unfold punGame fullVert
  simp only [decide_eq_true_eq]
  have hs : s.val + 1 ≤ G.statesMinusOne + 1 := s.isLt
  have hq : q.val < D.numStates := q.isLt
  calc s.val * D.numStates + q.val
      < s.val * D.numStates + D.numStates := Nat.add_lt_add_left hq _
    _ = (s.val + 1) * D.numStates := by ring
    _ ≤ (G.statesMinusOne + 1) * D.numStates := Nat.mul_le_mul_right _ hs

theorem punGame_owner_half (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates)
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates)
    (α : Fin (profileCount G.actionCounts)) :
    (punGame G D i hQ).owner (halfVert G D s q α) = false := by
  unfold punGame halfVert
  simp only [decide_eq_false_iff_not, not_lt]
  omega

theorem punGame_prio_full (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates)
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates) :
    (punGame G D i hQ).prio (fullVert G D s q) = D.prio q := by
  have hlt : (fullVert G D s q).val < (G.statesMinusOne + 1) * D.numStates := by
    have := punGame_owner_full G D i hQ s q
    simpa [punGame] using this
  dsimp only [punGame]
  simp only [hlt, ↓reduceIte]
  congr 1
  apply Fin.ext
  dsimp only [fullVert]
  rw [Nat.mul_comm s.val D.numStates, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]

theorem punGame_prio_half (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates)
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates)
    (α : Fin (profileCount G.actionCounts)) :
    (punGame G D i hQ).prio (halfVert G D s q α) = D.prio q := by
  have hge : ¬ (halfVert G D s q α).val < (G.statesMinusOne + 1) * D.numStates := by
    dsimp only [halfVert]; omega
  dsimp only [punGame]
  simp only [hge, ↓reduceIte]
  congr 1
  apply Fin.ext
  dsimp only [halfVert]
  have hsub : (G.statesMinusOne + 1) * D.numStates +
      (s.val * D.numStates + q.val) * profileCount G.actionCounts + α.val -
      (G.statesMinusOne + 1) * D.numStates =
      (s.val * D.numStates + q.val) * profileCount G.actionCounts + α.val := by omega
  rw [hsub, Nat.mul_comm (s.val * D.numStates + q.val) _,
    Nat.mul_add_div (profileCount_pos _), Nat.div_eq_of_lt α.isLt, Nat.add_zero]
  rw [Nat.mul_comm s.val D.numStates, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]

theorem punGame_edge_full_half (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates)
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates)
    (α : Fin (profileCount G.actionCounts)) :
    (punGame G D i hQ).edge (fullVert G D s q) (halfVert G D s q α) = true := by
  have hlt : (fullVert G D s q).val < (G.statesMinusOne + 1) * D.numStates := by
    have := punGame_owner_full G D i hQ s q
    simpa [punGame] using this
  dsimp only [punGame]
  simp only [hlt, ↓reduceIte, decide_eq_true_eq]
  dsimp only [fullVert, halfVert]
  refine ⟨by omega, ?_⟩
  have hsub : (G.statesMinusOne + 1) * D.numStates +
      (s.val * D.numStates + q.val) * profileCount G.actionCounts + α.val -
      (G.statesMinusOne + 1) * D.numStates =
      (s.val * D.numStates + q.val) * profileCount G.actionCounts + α.val := by omega
  rw [hsub, Nat.mul_comm (s.val * D.numStates + q.val) _,
    Nat.mul_add_div (profileCount_pos _), Nat.div_eq_of_lt α.isLt, Nat.add_zero]

theorem punGame_edge_full_iff (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates)
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates)
    (v : Fin (punNumVerts G D)) :
    (punGame G D i hQ).edge (fullVert G D s q) v = true ↔
      ∃ α : Fin (profileCount G.actionCounts), v = halfVert G D s q α := by
  constructor
  · intro he
    have hlt : (fullVert G D s q).val < (G.statesMinusOne + 1) * D.numStates := by
      have := punGame_owner_full G D i hQ s q
      simpa [punGame] using this
    dsimp only [punGame] at he
    simp only [hlt, ↓reduceIte, decide_eq_true_eq] at he
    dsimp only [fullVert] at he
    obtain ⟨hge, hdiv⟩ := he
    let rem := v.val - (G.statesMinusOne + 1) * D.numStates
    let α : Fin (profileCount G.actionCounts) :=
      ⟨rem % profileCount G.actionCounts, Nat.mod_lt _ (profileCount_pos _)⟩
    refine ⟨α, Fin.ext ?_⟩
    dsimp only [halfVert, α]
    have hdm := Nat.div_add_mod rem (profileCount G.actionCounts)
    rw [show rem / profileCount G.actionCounts = s.val * D.numStates + q.val from hdiv] at hdm
    rw [Nat.mul_comm] at hdm
    omega
  · rintro ⟨α, rfl⟩
    exact punGame_edge_full_half G D i hQ s q α

theorem punGame_edge_half_iff (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates)
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates)
    (α : Fin (profileCount G.actionCounts)) (v : Fin (punNumVerts G D)) :
    (punGame G D i hQ).edge (halfVert G D s q α) v = true ↔
      ∃ a : Fin (G.actionCounts[i] + 1),
        v = fullVert G D
          ⟨G.transRaw s.val (setActionIdx G.actionCounts α.val i.val a.val), G.transRaw_lt _ _⟩
          (D.step q s) := by
  have hge : ¬ (halfVert G D s q α).val < (G.statesMinusOne + 1) * D.numStates := by
    dsimp only [halfVert]; omega
  have hsub : (halfVert G D s q α).val - (G.statesMinusOne + 1) * D.numStates =
      (s.val * D.numStates + q.val) * profileCount G.actionCounts + α.val := by
    dsimp only [halfVert]; omega
  have hdivP : ((s.val * D.numStates + q.val) * profileCount G.actionCounts + α.val) /
      profileCount G.actionCounts = s.val * D.numStates + q.val := by
    rw [Nat.mul_comm (s.val * D.numStates + q.val) _,
      Nat.mul_add_div (profileCount_pos _), Nat.div_eq_of_lt α.isLt, Nat.add_zero]
  have hmodP : ((s.val * D.numStates + q.val) * profileCount G.actionCounts + α.val) %
      profileCount G.actionCounts = α.val := by
    rw [Nat.mul_comm (s.val * D.numStates + q.val) _,
      Nat.mul_add_mod, Nat.mod_eq_of_lt α.isLt]
  have hdivQ : (s.val * D.numStates + q.val) / D.numStates = s.val := by
    rw [Nat.mul_comm s.val D.numStates, Nat.mul_add_div hQ, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
  have hmodQ : (s.val * D.numStates + q.val) % D.numStates = q.val := by
    rw [Nat.mul_comm s.val D.numStates, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
  have hqFin : (⟨(s.val * D.numStates + q.val) % D.numStates, Nat.mod_lt _ hQ⟩ :
      Fin D.numStates) = q := Fin.ext hmodQ
  have hsFin : (⟨s.val % (G.statesMinusOne + 1),
      Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (G.statesMinusOne + 1)) = s :=
    Fin.ext (Nat.mod_eq_of_lt s.isLt)
  dsimp only [punGame]
  simp only [hge, ↓reduceIte, hsub, hdivP, hmodP, hqFin, hdivQ, hsFin,
    List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨a, ha, hv⟩
    exact ⟨⟨a, ha⟩, Fin.ext hv⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, a.isLt, rfl⟩

/-- Every vertex of `punGame` decomposes uniquely as either `fullVert` or `halfVert`. -/
theorem punVert_cases (G : FinGame) (D : DPW (G.statesMinusOne + 1)) (hQ : 0 < D.numStates)
    (u : Fin (punNumVerts G D)) :
    (∃ s q, u = fullVert G D s q) ∨ (∃ s q α, u = halfVert G D s q α) := by
  let SQ := (G.statesMinusOne + 1) * D.numStates
  let P := profileCount G.actionCounts
  by_cases hlt : u.val < SQ
  · left
    let s : Fin (G.statesMinusOne + 1) := ⟨u.val / D.numStates, Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact hlt)⟩
    let q : Fin D.numStates := ⟨u.val % D.numStates, Nat.mod_lt _ hQ⟩
    refine ⟨s, q, Fin.ext ?_⟩
    dsimp only [fullVert, s, q]
    have hdm := Nat.div_add_mod u.val D.numStates
    rw [Nat.mul_comm] at hdm
    omega
  · right
    have hge : SQ ≤ u.val := Nat.le_of_not_lt hlt
    let rem := u.val - SQ
    have hremLt : rem < SQ * P := by
      have hu : u.val < SQ * (1 + P) := u.isLt
      have hdist : SQ * (1 + P) = SQ + SQ * P := by ring
      dsimp only [rem]
      omega
    let sq := rem / P
    have hsqLt : sq < SQ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hremLt)
    let α : Fin P := ⟨rem % P, Nat.mod_lt _ (profileCount_pos _)⟩
    let s : Fin (G.statesMinusOne + 1) :=
      ⟨sq / D.numStates, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsqLt)⟩
    let q : Fin D.numStates := ⟨sq % D.numStates, Nat.mod_lt _ hQ⟩
    refine ⟨s, q, α, Fin.ext ?_⟩
    dsimp only [halfVert, s, q, α]
    have hdm1 : sq / D.numStates * D.numStates + sq % D.numStates = sq := by
      have := Nat.div_add_mod sq D.numStates; rw [Nat.mul_comm] at this; exact this
    have hdm2 : sq * P + rem % P = rem := by
      have := Nat.div_add_mod rem P; rw [Nat.mul_comm] at this; exact this
    change u.val = SQ + (sq / D.numStates * D.numStates + sq % D.numStates) * P + rem % P
    rw [hdm1]
    dsimp only [rem] at hdm2 ⊢
    omega

/-- `punGame` is a deadlock-free parity game arena on `Finset.univ`. -/
theorem punGame_isArena (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates) :
    (punGame G D i hQ).IsArena Finset.univ := by
  intro u _
  rcases punVert_cases G D hQ u with ⟨s, q, rfl⟩ | ⟨s, q, α, rfl⟩
  · exact ⟨halfVert G D s q ⟨0, profileCount_pos _⟩, Finset.mem_univ _,
      punGame_edge_full_half G D i hQ s q _⟩
  · refine ⟨fullVert G D
      ⟨G.transRaw s.val (setActionIdx G.actionCounts α.val i.val 0), G.transRaw_lt _ _⟩
      (D.step q s), Finset.mem_univ _, ?_⟩
    exact (punGame_edge_half_iff G D i hQ s q α _).mpr ⟨⟨0, Nat.succ_pos _⟩, rfl⟩

/-- Whether coalition `N \ {i}` can punish agent `i` from arena state `s` and DPW state `q`
(i.e. `fullVert s q` lies in Player 1's winning region of `punGame`). -/
def isPunished (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates)
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates) : Bool :=
  !decide (fullVert G D s q ∈ (punGame G D i hQ).zielonkaWin0 Finset.univ)

theorem isPunished_eq_true_iff (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates)
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates) :
    isPunished G D i hQ s q = true ↔
      fullVert G D s q ∈ Finset.univ \ (punGame G D i hQ).zielonkaWin0 Finset.univ := by
  simp [isPunished]

theorem isPunished_eq_false_iff (G : FinGame) (D : DPW (G.statesMinusOne + 1))
    (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates)
    (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates) :
    isPunished G D i hQ s q = false ↔
      fullVert G D s q ∈ (punGame G D i hQ).zielonkaWin0 Finset.univ := by
  simp [isPunished]

/-- Parity winning on an alternating play of `punGame` equals DPW acceptance on the underlying
state stream (after shifting past prefix `t₀`). -/
private theorem punGame_playerWins_false_iff_dpw_accepts (G : FinGame)
    (D : DPW (G.statesMinusOne + 1)) (i : Fin G.actionCounts.length) (hQ : 0 < D.numStates)
    (states : ℕ → Fin (G.statesMinusOne + 1)) (t₀ : ℕ)
    (ρp : ℕ → Fin (punNumVerts G D))
    (hprio : ∀ k, (punGame G D i hQ).prio (ρp (2 * k)) = D.prio (D.run states (t₀ + k)) ∧
      (punGame G D i hQ).prio (ρp (2 * k + 1)) = D.prio (D.run states (t₀ + k))) :
    (punGame G D i hQ).PlayerWins false ρp ↔ D.Accepts states := by
  rw [ParityGame.playerWins_false_iff, DPW.accepts_iff]
  have hprioAll : ∀ t, (punGame G D i hQ).prio (ρp t) = D.prio (D.run states (t₀ + t / 2)) := by
    intro t
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, Nat.mul_div_right k (by omega)]
      exact (hprio k).1
    · rw [show (2 * k + 1) / 2 = k by omega]
      exact (hprio k).2
  constructor
  · rintro ⟨m, hev, hinf, T, hT⟩
    refine ⟨m, hev, fun t => ?_, t₀ + T / 2 + 1, fun t ht => ?_⟩
    · obtain ⟨t', ht', hm⟩ := hinf (2 * t)
      rw [hprioAll] at hm
      exact ⟨t₀ + t' / 2, by omega, hm⟩
    · have := hT (2 * (t - t₀)) (by omega)
      rw [hprioAll, Nat.mul_div_right _ (by omega), Nat.add_sub_cancel' (by omega)] at this
      exact this
  · rintro ⟨m, hev, hinf, T, hT⟩
    refine ⟨m, hev, fun t => ?_, 2 * T, fun t ht => ?_⟩
    · obtain ⟨t', ht', hm⟩ := hinf (t₀ + t)
      refine ⟨2 * (t' - t₀), by omega, ?_⟩
      rw [hprioAll, Nat.mul_div_right _ (by omega), Nat.add_sub_cancel' (by omega)]
      exact hm
    · rw [hprioAll]
      exact hT (t₀ + t / 2) (by omega)

/-- **Lemma A (Escape strategy)**: if after agent `i` deviates to `a_dev` at step `t` of
`runOf _ σ`, the resulting post-deviation `(s_next, q_next)` is NOT punished, then agent `i` has a
finite-state strategy `σ_i'` satisfying `G.toConcurrentGame.goal i` against `σ_{-i}`. -/
theorem exists_escape_of_not_punished (G : FinGame) (i : Fin G.actionCounts.length)
    (σ : StrategyProfile G.toConcurrentGame.toArenaStructure) (t : ℕ)
    (a_dev : Fin (G.actionCounts[i] + 1))
    (hNotPun :
      let D := gameDPW G (gameAgentGoal G i)
      let ρ := runOf G.toConcurrentGame.toArenaStructure σ
      let α_dev := Function.update (ρ.actions t) i a_dev
      let s_next := G.toConcurrentGame.trans (ρ.states t) α_dev
      let q_next := D.step (D.run ρ.states t) (ρ.states t)
      isPunished G D i (pitermanNumStates_pos _) s_next q_next = false) :
    ∃ σi' : Strategy G.toConcurrentGame.toArenaStructure i,
      (runOf G.toConcurrentGame.toArenaStructure (updateProfile σ i σi')).Satisfies
        (G.toConcurrentGame.goal i) := by
  classical
  let D := gameDPW G (gameAgentGoal G i)
  have hQ : 0 < D.numStates := pitermanNumStates_pos _
  let PG := punGame G D i hQ
  obtain ⟨τ₀, hτ₀⟩ := (PG.zielonka_determinacy Finset.univ (punGame_isArena G D i hQ)).1
  let W₀ := PG.zielonkaWin0 Finset.univ
  have hNotPunMem :
      let ρ := runOf G.toConcurrentGame.toArenaStructure σ
      let α_dev := Function.update (ρ.actions t) i a_dev
      let s_next := G.toConcurrentGame.trans (ρ.states t) α_dev
      let q_next := D.step (D.run ρ.states t) (ρ.states t)
      fullVert G D s_next q_next ∈ W₀ :=
    (isPunished_eq_false_iff G D i hQ _ _).mp hNotPun
  -- Extract agent `i`'s winning action at any half vertex in `W₀`.
  have hPickEx : ∀ (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates)
      (α : Fin (profileCount G.actionCounts)),
      ∃ a : Fin (G.actionCounts[i] + 1),
        halfVert G D s q α ∈ W₀ →
          τ₀ (halfVert G D s q α) = fullVert G D
            ⟨G.transRaw s.val (setActionIdx G.actionCounts α.val i.val a.val), G.transRaw_lt _ _⟩
            (D.step q s) := by
    intro s q α
    by_cases hw : halfVert G D s q α ∈ W₀
    · have hown : PG.owner (halfVert G D s q α) = false := punGame_owner_half G D i hQ s q α
      have he : PG.edge (halfVert G D s q α) (τ₀ (halfVert G D s q α)) = true :=
        (hτ₀.2.1 _ hw hown).2
      obtain ⟨a, ha⟩ := (punGame_edge_half_iff G D i hQ s q α _).mp he
      exact ⟨a, fun _ => ha⟩
    · exact ⟨⟨0, Nat.succ_pos _⟩, fun h => (hw h).elim⟩
  choose pickAct hpickAct using hPickEx
  -- Finite state type for `σi'`: tracks step `min k (t + 1)`, all machines of `σ`,
  -- arena state `s`, and DPW state `q`.
  let MType := ∀ j : Fin G.actionCounts.length, Fin ((σ j).stateCount + 1)
  let QStrat := Fin (t + 2) × MType × Fin (G.statesMinusOne + 1) × Fin D.numStates
  let initSt : QStrat := (⟨0, by omega⟩, fun j => (σ j).init, 0, D.init)
  have : Nonempty QStrat := ⟨initSt⟩
  let nextSt : QStrat → G.toConcurrentGame.toArenaStructure.ActionProfile → QStrat :=
    fun x α =>
      (⟨min (x.1.val + 1) (t + 1), by omega⟩,
       fun j => (σ j).next (x.2.1 j) α,
       G.toConcurrentGame.trans x.2.2.1 α,
       D.step x.2.2.2 x.2.2.1)
  let actSt : QStrat → Fin (G.actionCounts[i] + 1) := fun x =>
    if x.1.val < t then
      (σ i).act (x.2.1 i)
    else if x.1.val = t then
      a_dev
    else
      let α_pred : G.toConcurrentGame.toArenaStructure.ActionProfile :=
        fun j => (σ j).act (x.2.1 j)
      pickAct x.2.2.1 x.2.2.2 ⟨encodeProfile G.actionCounts α_pred, encodeProfile_lt _ _⟩
  let σi' : Strategy G.toConcurrentGame.toArenaStructure i :=
    Strategy.ofFintype nextSt actSt initSt
  refine ⟨σi', ?_⟩
  let σ' := updateProfile σ i σi'
  let ρ := runOf G.toConcurrentGame.toArenaStructure σ
  let ρ' := runOf G.toConcurrentGame.toArenaStructure σ'
  let st : ℕ → QStrat := fun k => Nat.rec initSt (fun r x => nextSt x (profileAction σ' r)) k
  have hst0 : st 0 = initSt := rfl
  have hstSucc : ∀ k, st (k + 1) = nextSt (st k) (profileAction σ' k) := fun _ => rfl
  have hActEq : ∀ k, profileAction σ' k i = actSt (st k) := by
    intro k
    rw [updateProfile_action_self]
    exact Strategy.ofFintype_act_runStateAt nextSt actSt initSt (profileAction σ') k
  -- Track the invariant of `st k`: `step = min k (t + 1)`,
  -- `m j = (σ j).runStateAt (profileAction σ') k`, `s = ρ'.states k`, `q = D.run ρ'.states k`.
  have hInv : ∀ k,
      (st k).1.val = min k (t + 1) ∧
      (∀ j, (st k).2.1 j = (σ j).runStateAt (profileAction σ') k) ∧
      (st k).2.2.1 = ρ'.states k ∧
      (st k).2.2.2 = D.run ρ'.states k := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [st, initSt], fun j => by simp [st, initSt], ?_, rfl⟩
      rw [hst0, runOf_states_zero]
    | succ k ih =>
      obtain ⟨hstep, hm, hs, hq⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [hstSucc, nextSt, hstep]; omega
      · intro j
        simp only [hstSucc, nextSt, Strategy.runStateAt_succ, hm j]
      · simp only [hstSucc, nextSt, hs, ρ', runOf_states_succ]
      · simp only [hstSucc, nextSt, hs, hq]; rfl
  -- Prefix agreement with `σ` for `k ≤ t`:
  have hPref : ∀ k ≤ t,
      (∀ j, (st k).2.1 j = profileMachineState σ k j) ∧
      ρ'.states k = ρ.states k ∧
      D.run ρ'.states k = D.run ρ.states k ∧
      (k < t → profileAction σ' k = profileAction σ k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun j => by simp [st, initSt], by simp [ρ', ρ, runOf_states_zero], rfl, fun h0t => ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji
        rw [hActEq 0]
        simp [st, initSt, actSt, h0t]
      · rw [updateProfile_action_ne σ hji σi' 0]
        simp [profileAction_apply]
    | succ k ih =>
      obtain ⟨hm, hs, hq, hact⟩ := ih (by omega)
      have hactk : profileAction σ' k = profileAction σ k := hact (by omega)
      have hm' : ∀ j, (st (k + 1)).2.1 j = profileMachineState σ (k + 1) j := by
        intro j
        simp only [hstSucc, nextSt, hm j, hactk, profileMachineState_succ]
      have hs' : ρ'.states (k + 1) = ρ.states (k + 1) := by
        simp only [ρ', ρ, runOf_states_succ, hs, hactk]
      have hq' : D.run ρ'.states (k + 1) = D.run ρ.states (k + 1) := by
        change D.step (D.run ρ'.states k) (ρ'.states k) = D.step (D.run ρ.states k) (ρ.states k)
        rw [hq, hs]
      refine ⟨hm', hs', hq', fun hlt => ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji
        rw [hActEq (k + 1)]
        have hstepk : (st (k + 1)).1.val = k + 1 := by
          have := (hInv (k + 1)).1; omega
        simp only [actSt, hstepk, hlt, ↓reduceIte, hm' j, profileAction_apply]
      · rw [updateProfile_action_ne σ hji σi' (k + 1), ← (hInv (k + 1)).2.1 j, hm' j,
          profileAction_apply]
  -- At step `t`, `profileAction σ' t = Function.update (ρ.actions t) i a_dev`:
  have hActT : profileAction σ' t = Function.update (ρ.actions t) i a_dev := by
    obtain ⟨hm, -, -, -⟩ := hPref t le_rfl
    funext j
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, hActEq t]
      have hstept : (st t).1.val = t := by have := (hInv t).1; omega
      simp [actSt, hstept]
    · rw [Function.update_of_ne hji, updateProfile_action_ne σ hji σi' t,
        ← (hInv t).2.1 j, hm j]
      simp only [ρ, runOf_actions, profileAction_apply]
  -- Therefore `(ρ'.states (t + 1), D.run ρ'.states (t + 1))` lands in `W₀`:
  have hLandW0 : fullVert G D (ρ'.states (t + 1)) (D.run ρ'.states (t + 1)) ∈ W₀ := by
    obtain ⟨-, hs, hq, -⟩ := hPref t le_rfl
    have hs1 : ρ'.states (t + 1) =
        G.toConcurrentGame.trans (ρ.states t) (Function.update (ρ.actions t) i a_dev) := by
      simp only [ρ', runOf_states_succ, hs, hActT]
    have hq1 : D.run ρ'.states (t + 1) = D.step (D.run ρ.states t) (ρ.states t) := by
      change D.step (D.run ρ'.states t) (ρ'.states t) = _
      rw [hq, hs]
    rw [hs1, hq1]
    exact hNotPunMem
  -- Build the alternating play `ρp` of `PG` from step `t + 1` onward conforming to `τ₀`:
  let αPred : ℕ → Fin (profileCount G.actionCounts) := fun k =>
    let m := (st (t + 1 + k)).2.1
    ⟨encodeProfile G.actionCounts (fun j => (σ j).act (m j)), encodeProfile_lt _ _⟩
  let ρp : ℕ → Fin (punNumVerts G D) := fun u =>
    let k := u / 2
    if u % 2 = 0 then
      fullVert G D (ρ'.states (t + 1 + k)) (D.run ρ'.states (t + 1 + k))
    else
      halfVert G D (ρ'.states (t + 1 + k)) (D.run ρ'.states (t + 1 + k)) (αPred k)
  -- Show by induction on `k` that `ρp (2 * k) ∈ W₀`, `ρp (2 * k + 1) ∈ W₀`, and transitions match:
  have hStepInv : ∀ k,
      ρp (2 * k) ∈ W₀ ∧
      PG.edge (ρp (2 * k)) (ρp (2 * k + 1)) = true ∧
      ρp (2 * k + 1) ∈ W₀ ∧
      ρp (2 * k + 2) = τ₀ (ρp (2 * k + 1)) ∧
      PG.edge (ρp (2 * k + 1)) (ρp (2 * k + 2)) = true := by
    intro k
    induction k with
    | zero =>
      have h0W : ρp 0 ∈ W₀ := by
        change fullVert G D (ρ'.states (t + 1)) (D.run ρ'.states (t + 1)) ∈ W₀
        exact hLandW0
      have he01 : PG.edge (ρp 0) (ρp 1) = true := by
        change PG.edge (fullVert G D (ρ'.states (t + 1)) (D.run ρ'.states (t + 1)))
          (halfVert G D (ρ'.states (t + 1)) (D.run ρ'.states (t + 1)) (αPred 0)) = true
        exact punGame_edge_full_half G D i hQ _ _ _
      have h1W : ρp 1 ∈ W₀ := by
        have hown0 : PG.owner (ρp 0) ≠ false := by
          have htr : PG.owner (ρp 0) = true := by
            change PG.owner (fullVert G D (ρ'.states (t + 1)) (D.run ρ'.states (t + 1))) = true
            exact punGame_owner_full G D i hQ _ _
          rw [htr]; decide
        exact hτ₀.2.2.1 (ρp 0) h0W hown0 (ρp 1) (Finset.mem_univ _) he01
      have hstepk : (st (t + 1)).1.val = t + 1 := by have := (hInv (t + 1)).1; omega
      have hActI : profileAction σ' (t + 1) i =
          pickAct (ρ'.states (t + 1)) (D.run ρ'.states (t + 1)) (αPred 0) := by
        rw [hActEq (t + 1)]
        have ⟨_, _, hs, hq⟩ := hInv (t + 1)
        simp only [actSt, hstepk, show ¬ (t + 1 < t) by omega, show ¬ (t + 1 = t) by omega,
          ↓reduceIte]
        rw [hs, hq]
      have hActAll : profileAction σ' (t + 1) =
          decodeProfile G.actionCounts
            (setActionIdx G.actionCounts (αPred 0).val i.val (profileAction σ' (t + 1) i).val) := by
        rw [decodeProfile_setActionIdx, decodeProfile_encodeProfile]
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji, updateProfile_action_ne σ hji σi' (t + 1),
            ← (hInv (t + 1)).2.1 j]
      have hNextEq : ρp 2 = τ₀ (ρp 1) := by
        have hp1 := hpickAct (ρ'.states (t + 1)) (D.run ρ'.states (t + 1)) (αPred 0) h1W
        change fullVert G D (ρ'.states (t + 1 + 1)) (D.run ρ'.states (t + 1 + 1)) =
          τ₀ (halfVert G D (ρ'.states (t + 1)) (D.run ρ'.states (t + 1)) (αPred 0))
        rw [hp1, ← hActI]
        congr 1
        apply Fin.ext
        rw [ρ'.state_succ (t + 1), runOf_actions]
        have hEnc : encodeProfile G.actionCounts (profileAction σ' (t + 1)) =
            setActionIdx G.actionCounts (αPred 0).val i.val (profileAction σ' (t + 1) i).val := by
          conv_lhs => rw [hActAll]
          exact encodeProfile_decodeProfile G.actionCounts
            (setActionIdx_lt G.actionCounts (αPred 0).isLt _ _)
        change G.transRaw (ρ'.states (t + 1)).val
            (encodeProfile G.actionCounts (profileAction σ' (t + 1))) = _
        rw [hEnc]
      have he12 : PG.edge (ρp 1) (ρp 2) = true := by
        rw [hNextEq]
        have hown1 : PG.owner (ρp 1) = false := by
          change PG.owner (halfVert G D (ρ'.states (t + 1))
            (D.run ρ'.states (t + 1)) (αPred 0)) = false
          exact punGame_owner_half G D i hQ _ _ _
        exact (hτ₀.2.1 (ρp 1) h1W hown1).2
      exact ⟨h0W, he01, h1W, hNextEq, he12⟩
    | succ k ih =>
      obtain ⟨_, _, h1Wprev, hNextPrev, _⟩ := ih
      have h0W : ρp (2 * (k + 1)) ∈ W₀ := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, hNextPrev]
        exact (hτ₀.2.1 (ρp (2 * k + 1)) h1Wprev
          (by
            have h1 : (2 * k + 1) % 2 = 1 := by omega
            have h2 : (2 * k + 1) / 2 = k := by omega
            simp only [ρp, h1, h2, Nat.one_ne_zero, ↓reduceIte]
            exact punGame_owner_half G D i hQ _ _ _)).1
      have hEven : (2 * (k + 1)) % 2 = 0 ∧ (2 * (k + 1)) / 2 = k + 1 := ⟨by omega, by omega⟩
      have hOdd : (2 * (k + 1) + 1) % 2 = 1 ∧ (2 * (k + 1) + 1) / 2 = k + 1 :=
        ⟨by omega, by omega⟩
      have hEven2 : (2 * (k + 1) + 2) % 2 = 0 ∧ (2 * (k + 1) + 2) / 2 = k + 2 :=
        ⟨by omega, by omega⟩
      have he01 : PG.edge (ρp (2 * (k + 1))) (ρp (2 * (k + 1) + 1)) = true := by
        simp only [ρp, hEven.1, hEven.2, hOdd.1, hOdd.2, Nat.one_ne_zero, ↓reduceIte]
        exact punGame_edge_full_half G D i hQ _ _ _
      have h1W : ρp (2 * (k + 1) + 1) ∈ W₀ := by
        have hown : PG.owner (ρp (2 * (k + 1))) ≠ false := by
          have htr : PG.owner (ρp (2 * (k + 1))) = true := by
            simp only [ρp, hEven.1, hEven.2, ↓reduceIte]
            exact punGame_owner_full G D i hQ _ _
          rw [htr]; decide
        exact hτ₀.2.2.1 _ h0W hown _ (Finset.mem_univ _) he01
      have hstepk : (st (t + 1 + (k + 1))).1.val = t + 1 := by
        have := (hInv (t + 1 + (k + 1))).1; omega
      have hActI : profileAction σ' (t + 1 + (k + 1)) i =
          pickAct (ρ'.states (t + 1 + (k + 1))) (D.run ρ'.states (t + 1 + (k + 1)))
            (αPred (k + 1)) := by
        rw [hActEq (t + 1 + (k + 1))]
        have ⟨_, _, hs, hq⟩ := hInv (t + 1 + (k + 1))
        simp only [actSt, hstepk, show ¬ (t + 1 < t) by omega, show ¬ (t + 1 = t) by omega,
          ↓reduceIte]
        rw [hs, hq]
      have hActAll : profileAction σ' (t + 1 + (k + 1)) =
          decodeProfile G.actionCounts
            (setActionIdx G.actionCounts (αPred (k + 1)).val i.val
              (profileAction σ' (t + 1 + (k + 1)) i).val) := by
        rw [decodeProfile_setActionIdx, decodeProfile_encodeProfile]
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji, updateProfile_action_ne σ hji σi' (t + 1 + (k + 1)),
            ← (hInv (t + 1 + (k + 1))).2.1 j]
      have hNextEq : ρp (2 * (k + 1) + 2) = τ₀ (ρp (2 * (k + 1) + 1)) := by
        have hp1 := hpickAct (ρ'.states (t + 1 + (k + 1))) (D.run ρ'.states (t + 1 + (k + 1)))
          (αPred (k + 1)) (by
            simpa only [ρp, hOdd.1, hOdd.2, Nat.one_ne_zero, ↓reduceIte] using h1W)
        simp only [ρp, hEven2.1, hEven2.2, hOdd.1, hOdd.2, Nat.one_ne_zero, ↓reduceIte]
        rw [hp1, ← hActI]
        rw [show t + 1 + (k + 2) = (t + 1 + (k + 1)) + 1 by omega]
        congr 1
        apply Fin.ext
        rw [ρ'.state_succ (t + 1 + (k + 1)), runOf_actions]
        have hEnc : encodeProfile G.actionCounts (profileAction σ' (t + 1 + (k + 1))) =
            setActionIdx G.actionCounts (αPred (k + 1)).val i.val
              (profileAction σ' (t + 1 + (k + 1)) i).val := by
          conv_lhs => rw [hActAll]
          exact encodeProfile_decodeProfile G.actionCounts
            (setActionIdx_lt G.actionCounts (αPred (k + 1)).isLt _ _)
        change G.transRaw (ρ'.states (t + 1 + (k + 1))).val
            (encodeProfile G.actionCounts (profileAction σ' (t + 1 + (k + 1)))) = _
        rw [hEnc]
      have he12 : PG.edge (ρp (2 * (k + 1) + 1)) (ρp (2 * (k + 1) + 2)) = true := by
        rw [hNextEq]
        exact (hτ₀.2.1 _ h1W (by
          simp only [ρp, hOdd.1, hOdd.2, Nat.one_ne_zero, ↓reduceIte]
          exact punGame_owner_half G D i hQ _ _ _)).2
      exact ⟨h0W, he01, h1W, hNextEq, he12⟩
  have hPlay : PG.IsPlay Finset.univ ρp := by
    refine ⟨fun _ => Finset.mem_univ _, fun u => ?_⟩
    rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega]; exact (hStepInv k).2.1
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]; exact (hStepInv k).2.2.2.2
  have hConf : PG.Conforms false τ₀ ρp := by
    intro u hown
    rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega] at hown
      have htr : PG.owner (ρp (2 * k)) = true := by
        have h1 : (2 * k) % 2 = 0 := by omega
        have h2 : (2 * k) / 2 = k := by omega
        simp only [ρp, h1, h2, ↓reduceIte]
        exact punGame_owner_full G D i hQ _ _
      rw [htr] at hown; cases hown
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      exact (hStepInv k).2.2.2.1
  have hWin0 : PG.PlayerWins false ρp :=
    hτ₀.2.2.2 ρp hPlay (hStepInv 0).1 hConf
  have hPrioMatch : ∀ k, PG.prio (ρp (2 * k)) = D.prio (D.run ρ'.states (t + 1 + k)) ∧
      PG.prio (ρp (2 * k + 1)) = D.prio (D.run ρ'.states (t + 1 + k)) := by
    intro k
    have hev : (2 * k) % 2 = 0 ∧ (2 * k) / 2 = k := ⟨by omega, by omega⟩
    have hodd : (2 * k + 1) % 2 = 1 ∧ (2 * k + 1) / 2 = k := ⟨by omega, by omega⟩
    refine ⟨?_, ?_⟩
    · simp only [ρp, hev.1, hev.2, ↓reduceIte]
      exact punGame_prio_full G D i hQ _ _
    · simp only [ρp, hodd.1, hodd.2, Nat.one_ne_zero, ↓reduceIte]
      exact punGame_prio_half G D i hQ _ _ _
  have hAcc : D.Accepts ρ'.states :=
    (punGame_playerWins_false_iff_dpw_accepts G D i hQ ρ'.states (t + 1) ρp hPrioMatch).mp hWin0
  exact (gameDPW_accepts_iff_satisfies G (gameAgentGoal G i) ρ').mp hAcc

/-- Extract a coalition punishing action-profile selector for agent `i` from Zielonka's positional
winning strategy for Player 1 on `Finset.univ \ zielonkaWin0`. -/
theorem exists_punishing_selector (G : FinGame) (i : Fin G.actionCounts.length) :
    let D := gameDPW G (gameAgentGoal G i)
    let hQ := pitermanNumStates_pos (gameNBW G (gameAgentGoal G i)).numStates
    ∃ punAct : Fin (G.statesMinusOne + 1) → Fin D.numStates → Fin (profileCount G.actionCounts),
      ∀ (ρ : Run G.toConcurrentGame.toArenaStructure) (t₁ : ℕ),
        isPunished G D i hQ (ρ.states t₁) (D.run ρ.states t₁) = true →
        (∀ m (j : Fin G.actionCounts.length), j ≠ i →
          ρ.actions (t₁ + m) j =
            decodeProfile G.actionCounts
              (punAct (ρ.states (t₁ + m)) (D.run ρ.states (t₁ + m))).val j) →
        ¬ ρ.Satisfies (G.toConcurrentGame.goal i) := by
  classical
  let D := gameDPW G (gameAgentGoal G i)
  have hQ : 0 < D.numStates := pitermanNumStates_pos _
  let PG := punGame G D i hQ
  obtain ⟨τ₁, hτ₁⟩ := (PG.zielonka_determinacy Finset.univ (punGame_isArena G D i hQ)).2
  let W₁ := Finset.univ \ PG.zielonkaWin0 Finset.univ
  have hSelEx : ∀ (s : Fin (G.statesMinusOne + 1)) (q : Fin D.numStates),
      ∃ α : Fin (profileCount G.actionCounts),
        fullVert G D s q ∈ W₁ → τ₁ (fullVert G D s q) = halfVert G D s q α := by
    intro s q
    by_cases hw : fullVert G D s q ∈ W₁
    · have hown : PG.owner (fullVert G D s q) = true := punGame_owner_full G D i hQ s q
      have he : PG.edge (fullVert G D s q) (τ₁ (fullVert G D s q)) = true :=
        (hτ₁.2.1 _ hw hown).2
      obtain ⟨α, hα⟩ := (punGame_edge_full_iff G D i hQ s q _).mp he
      exact ⟨α, fun _ => hα⟩
    · exact ⟨⟨0, profileCount_pos _⟩, fun h => (hw h).elim⟩
  choose punAct hpunAct using hSelEx
  refine ⟨punAct, fun ρ t₁ hPun hFollow => ?_⟩
  let ρp : ℕ → Fin (punNumVerts G D) := fun u =>
    let k := u / 2
    if u % 2 = 0 then
      fullVert G D (ρ.states (t₁ + k)) (D.run ρ.states (t₁ + k))
    else
      halfVert G D (ρ.states (t₁ + k)) (D.run ρ.states (t₁ + k))
        (punAct (ρ.states (t₁ + k)) (D.run ρ.states (t₁ + k)))
  have hStepInv : ∀ k,
      ρp (2 * k) ∈ W₁ ∧
      ρp (2 * k + 1) = τ₁ (ρp (2 * k)) ∧
      PG.edge (ρp (2 * k)) (ρp (2 * k + 1)) = true ∧
      ρp (2 * k + 1) ∈ W₁ ∧
      PG.edge (ρp (2 * k + 1)) (ρp (2 * k + 2)) = true := by
    intro k
    induction k with
    | zero =>
      have h0W : ρp 0 ∈ W₁ := by
        change fullVert G D (ρ.states t₁) (D.run ρ.states t₁) ∈ W₁
        exact (isPunished_eq_true_iff G D i hQ _ _).mp hPun
      have hNext01 : ρp 1 = τ₁ (ρp 0) := by
        change halfVert G D (ρ.states t₁) (D.run ρ.states t₁)
            (punAct (ρ.states t₁) (D.run ρ.states t₁)) =
          τ₁ (fullVert G D (ρ.states t₁) (D.run ρ.states t₁))
        exact (hpunAct (ρ.states t₁) (D.run ρ.states t₁) h0W).symm
      have hown0 : PG.owner (ρp 0) = true := by
        change PG.owner (fullVert G D (ρ.states t₁) (D.run ρ.states t₁)) = true
        exact punGame_owner_full G D i hQ _ _
      have he01 : PG.edge (ρp 0) (ρp 1) = true := by
        rw [hNext01]
        exact (hτ₁.2.1 _ h0W hown0).2
      have h1W : ρp 1 ∈ W₁ := by
        rw [hNext01]
        exact (hτ₁.2.1 _ h0W hown0).1
      have hActEq : ρ.actions t₁ =
          decodeProfile G.actionCounts
            (setActionIdx G.actionCounts
              (punAct (ρ.states t₁) (D.run ρ.states t₁)).val i.val (ρ.actions t₁ i).val) := by
        rw [decodeProfile_setActionIdx]
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          simpa using hFollow 0 j hji
      have he12 : PG.edge (ρp 1) (ρp 2) = true := by
        change PG.edge (halfVert G D (ρ.states t₁) (D.run ρ.states t₁)
            (punAct (ρ.states t₁) (D.run ρ.states t₁)))
          (fullVert G D (ρ.states (t₁ + 1)) (D.run ρ.states (t₁ + 1))) = true
        rw [punGame_edge_half_iff]
        refine ⟨ρ.actions t₁ i, ?_⟩
        congr 1
        apply Fin.ext
        rw [ρ.state_succ t₁]
        have hEnc : encodeProfile G.actionCounts (ρ.actions t₁) =
            setActionIdx G.actionCounts
              (punAct (ρ.states t₁) (D.run ρ.states t₁)).val i.val (ρ.actions t₁ i).val := by
          conv_lhs => rw [hActEq]
          exact encodeProfile_decodeProfile G.actionCounts
            (setActionIdx_lt G.actionCounts (punAct _ _).isLt _ _)
        change G.transRaw (ρ.states t₁).val (encodeProfile G.actionCounts (ρ.actions t₁)) = _
        rw [hEnc]
      exact ⟨h0W, hNext01, he01, h1W, he12⟩
    | succ k ih =>
      obtain ⟨_, _, _, h1Wprev, he12prev⟩ := ih
      have hEven : (2 * (k + 1)) % 2 = 0 ∧ (2 * (k + 1)) / 2 = k + 1 := ⟨by omega, by omega⟩
      have hOdd : (2 * (k + 1) + 1) % 2 = 1 ∧ (2 * (k + 1) + 1) / 2 = k + 1 :=
        ⟨by omega, by omega⟩
      have hEven2 : (2 * (k + 1) + 2) % 2 = 0 ∧ (2 * (k + 1) + 2) / 2 = k + 2 :=
        ⟨by omega, by omega⟩
      have h0W : ρp (2 * (k + 1)) ∈ W₁ := by
        have hown : PG.owner (ρp (2 * k + 1)) ≠ true := by
          have h1 : (2 * k + 1) % 2 = 1 := by omega
          have h2 : (2 * k + 1) / 2 = k := by omega
          have hfl : PG.owner (ρp (2 * k + 1)) = false := by
            simp only [ρp, h1, h2, Nat.one_ne_zero, ↓reduceIte]
            exact punGame_owner_half G D i hQ _ _ _
          rw [hfl]; decide
        rw [show 2 * (k + 1) = 2 * k + 2 by omega]
        exact hτ₁.2.2.1 _ h1Wprev hown _ (Finset.mem_univ _) he12prev
      have hNext01 : ρp (2 * (k + 1) + 1) = τ₁ (ρp (2 * (k + 1))) := by
        simp only [ρp, hEven.1, hEven.2, hOdd.1, hOdd.2, Nat.one_ne_zero, ↓reduceIte]
        exact (hpunAct _ _ (by simpa only [ρp, hEven.1, hEven.2, ↓reduceIte] using h0W)).symm
      have he01 : PG.edge (ρp (2 * (k + 1))) (ρp (2 * (k + 1) + 1)) = true := by
        rw [hNext01]
        exact (hτ₁.2.1 _ h0W (by
          simp only [ρp, hEven.1, hEven.2, ↓reduceIte]
          exact punGame_owner_full G D i hQ _ _)).2
      have h1W : ρp (2 * (k + 1) + 1) ∈ W₁ := by
        rw [hNext01]
        exact (hτ₁.2.1 _ h0W (by
          simp only [ρp, hEven.1, hEven.2, ↓reduceIte]
          exact punGame_owner_full G D i hQ _ _)).1
      have hActEq : ρ.actions (t₁ + (k + 1)) =
          decodeProfile G.actionCounts
            (setActionIdx G.actionCounts
              (punAct (ρ.states (t₁ + (k + 1))) (D.run ρ.states (t₁ + (k + 1)))).val i.val
              (ρ.actions (t₁ + (k + 1)) i).val) := by
        rw [decodeProfile_setActionIdx]
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          exact hFollow (k + 1) j hji
      have he12 : PG.edge (ρp (2 * (k + 1) + 1)) (ρp (2 * (k + 1) + 2)) = true := by
        simp only [ρp, hOdd.1, hOdd.2, hEven2.1, hEven2.2, Nat.one_ne_zero, ↓reduceIte]
        rw [punGame_edge_half_iff]
        refine ⟨ρ.actions (t₁ + (k + 1)) i, ?_⟩
        rw [show t₁ + (k + 2) = (t₁ + (k + 1)) + 1 by omega]
        congr 1
        apply Fin.ext
        rw [ρ.state_succ (t₁ + (k + 1))]
        have hEnc : encodeProfile G.actionCounts (ρ.actions (t₁ + (k + 1))) =
            setActionIdx G.actionCounts
              (punAct (ρ.states (t₁ + (k + 1))) (D.run ρ.states (t₁ + (k + 1)))).val i.val
              (ρ.actions (t₁ + (k + 1)) i).val := by
          conv_lhs => rw [hActEq]
          exact encodeProfile_decodeProfile G.actionCounts
            (setActionIdx_lt G.actionCounts (punAct _ _).isLt _ _)
        change G.transRaw (ρ.states (t₁ + (k + 1))).val
          (encodeProfile G.actionCounts (ρ.actions (t₁ + (k + 1)))) = _
        rw [hEnc]
      exact ⟨h0W, hNext01, he01, h1W, he12⟩
  have hPlay : PG.IsPlay Finset.univ ρp := by
    refine ⟨fun _ => Finset.mem_univ _, fun u => ?_⟩
    rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega]; exact (hStepInv k).2.2.1
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]; exact (hStepInv k).2.2.2.2
  have hConf : PG.Conforms true τ₁ ρp := by
    intro u hown
    rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega]; exact (hStepInv k).2.1
    · have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      have hfl : PG.owner (ρp (2 * k + 1)) = false := by
        simp only [ρp, h1, h2, Nat.one_ne_zero, ↓reduceIte]
        exact punGame_owner_half G D i hQ _ _ _
      rw [hfl] at hown; cases hown
  have hWin1 : PG.PlayerWins true ρp := hτ₁.2.2.2 ρp hPlay (hStepInv 0).1 hConf
  have hNotWin0 : ¬ PG.PlayerWins false ρp := by
    have := (PG.playerWins_not_iff false ρp).mp hWin1
    exact this
  have hPrioMatch : ∀ k, PG.prio (ρp (2 * k)) = D.prio (D.run ρ.states (t₁ + k)) ∧
      PG.prio (ρp (2 * k + 1)) = D.prio (D.run ρ.states (t₁ + k)) := by
    intro k
    have hev : (2 * k) % 2 = 0 ∧ (2 * k) / 2 = k := ⟨by omega, by omega⟩
    have hodd : (2 * k + 1) % 2 = 1 ∧ (2 * k + 1) / 2 = k := ⟨by omega, by omega⟩
    refine ⟨?_, ?_⟩
    · simp only [ρp, hev.1, hev.2, ↓reduceIte]
      exact punGame_prio_full G D i hQ _ _
    · simp only [ρp, hodd.1, hodd.2, Nat.one_ne_zero, ↓reduceIte]
      exact punGame_prio_half G D i hQ _ _ _
  intro hsat
  exact hNotWin0
    ((punGame_playerWins_false_iff_dpw_accepts G D i hQ ρ.states t₁ ρp hPrioMatch).mpr
      ((gameDPW_accepts_iff_satisfies G (gameAgentGoal G i) ρ).mpr hsat))


end

end Papers.arxiv_2307_05076
