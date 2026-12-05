module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.CookLevin.Completeness
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Papers.arxiv_2310_13498.TwoDimParityNP
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Papers.arxiv_2310_13498.TwoDimParityDeterminacy
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of Good, Conjunctive, and Disjunctive 2-D Parity Games

Formalizes Section 4.1 (`lem:special-parity-is-np-hard`) and Section 2.5 (`[CHP07]` Theorem &
Remark) of Keya Prakash, *"Checking History-Determinism is NP-hard for Parity Automata"*
(`arXiv:2310.13498`), reducing `SAT` (via `Cslib.Complexity.CookLevin.SAT_npHard`) in polynomial
time to `GoodTwoDimParityGameWin`.

## Main definitions

* `Papers.arxiv_2310_13498.cnfToGoodTwoDimGameRaw`: raw polynomial-time reduction mapping a
  CNF formula `φ : CNF ℕ` to a good 2-D parity game `G_φ`.
* `Papers.arxiv_2310_13498.cnfToGoodTwoDimParityGame`: subtype-packaged reduction into
  `GoodTwoDimParityGame`.

## Main results

* `Papers.arxiv_2310_13498.goodTwoDimParityGameWin_npHard`: Lemma `lem:special-parity-is-np-hard`
  (Good 2-D parity games are NP-hard).
* `Papers.arxiv_2310_13498.goodTwoDimParityGameWin_npComplete`: Good 2-D parity games are
  NP-complete.
* `Papers.arxiv_2310_13498.twoDimParityGameWin_npComplete`: Theorem §2.5 (`[CHP07]`, 2-D parity
  games are NP-complete).
* `Papers.arxiv_2310_13498.disjTwoDimParityGameWin_npComplete`: Remark §2.5 (disjunctive 2-D
  parity games are NP-complete).
-/

public section

open Filter Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL

namespace Papers.arxiv_2310_13498

/-! ### Trivial Base Good 2-D Parity Games for Degenerate CNF Inputs -/

/-- A 2-vertex well-formed good 2-D parity game won by Eve (used for empty CNF formulas `[]`). -/
@[expose] def trivialWinGoodGame : TwoDimParityGame where
  owner := [false, true]
  init := 0
  edges :=
    [ { src := 0, dst := 1, prio1 := 0, prio2 := 0 }
    , { src := 1, dst := 0, prio1 := 2, prio2 := 2 } ]
  maxPrio1 := 2
  maxPrio2 := 2

/-- A 2-vertex well-formed good 2-D parity game lost by Eve (used for CNF formulas containing an
empty clause `[]`). -/
@[expose] def trivialLoseGoodGame : TwoDimParityGame where
  owner := [false, true]
  init := 0
  edges :=
    [ { src := 0, dst := 1, prio1 := 0, prio2 := 0 }
    , { src := 1, dst := 0, prio1 := 2, prio2 := 1 } ]
  maxPrio1 := 2
  maxPrio2 := 1

private theorem getElem_fin_congr {α : Type*} {l : List α} {i j : Fin l.length} (h : i = j) :
    l[i] = l[j] := congrArg (fun k : Fin l.length ↦ l[k]) h

private theorem trivialWinGoodGame_spec :
    trivialWinGoodGame.WellFormed ∧ trivialWinGoodGame.IsGood ∧ trivialWinGoodGame.EveWins := by
  have hwf : trivialWinGoodGame.WellFormed := by
    refine ⟨by decide, rfl, ?_, ?_⟩
    · intro e he
      simp only [trivialWinGoodGame, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    · intro v hv
      simp only [trivialWinGoodGame, List.length_cons, List.length_nil] at hv
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact ⟨{ src := 0, dst := 1, prio1 := 0, prio2 := 0 }, by simp [trivialWinGoodGame], rfl⟩
      · exact ⟨{ src := 1, dst := 0, prio1 := 2, prio2 := 2 }, by simp [trivialWinGoodGame], rfl⟩
  have halt : ∀ ρ, trivialWinGoodGame.IsPlay ρ →
      ∀ k, ρ (2 * k) = ⟨0, by decide⟩ ∧ ρ (2 * k + 1) = ⟨1, by decide⟩ := by
    intro ρ hplay k
    induction k with
    | zero =>
      have h0 : ρ 0 = ⟨0, by decide⟩ := by
        have hs := hplay.1
        match h : ρ 0 with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ =>
          exfalso; rw [getElem_fin_congr h] at hs; simp [trivialWinGoodGame] at hs
      have h1 : ρ 1 = ⟨1, by decide⟩ := by
        have hs := hplay.2 0
        rw [getElem_fin_congr h0] at hs
        match h : ρ 1 with
        | ⟨0, _⟩ =>
          exfalso; rw [getElem_fin_congr h] at hs; simp [trivialWinGoodGame] at hs
        | ⟨1, _⟩ => rfl
      exact ⟨h0, h1⟩
    | succ k ih =>
      have h2k : ρ (2 * (k + 1)) = ⟨0, by decide⟩ := by
        have hs := hplay.2 (2 * k + 1)
        rw [getElem_fin_congr (congrArg ρ (show 2 * k + 1 + 1 = 2 * (k + 1) by omega)),
          getElem_fin_congr ih.2] at hs
        match h : ρ (2 * (k + 1)) with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ =>
          exfalso; rw [getElem_fin_congr h] at hs; simp [trivialWinGoodGame] at hs
      have h2k1 : ρ (2 * (k + 1) + 1) = ⟨1, by decide⟩ := by
        have hs := hplay.2 (2 * (k + 1))
        rw [getElem_fin_congr h2k] at hs
        match h : ρ (2 * (k + 1) + 1) with
        | ⟨0, _⟩ =>
          exfalso; rw [getElem_fin_congr h] at hs; simp [trivialWinGoodGame] at hs
        | ⟨1, _⟩ => rfl
      exact ⟨h2k, h2k1⟩
  have hsat : ∀ ρ, trivialWinGoodGame.IsPlay ρ →
      SatisfiesParity (fun n ↦ (trivialWinGoodGame.edges[ρ n]).prio1) ∧
      SatisfiesParity (fun n ↦ (trivialWinGoodGame.edges[ρ n]).prio2) := by
    intro ρ hplay
    have hp : ∀ n, (trivialWinGoodGame.edges[ρ n]).prio1 ≤ 2 ∧
        (trivialWinGoodGame.edges[ρ n]).prio2 ≤ 2 := fun n ↦ by
      have h := hwf.2.2.1 _ (List.getElem_mem (ρ n).2); exact ⟨h.2.2.2.1, h.2.2.2.2⟩
    have hodd : ∀ k, (trivialWinGoodGame.edges[ρ (2 * k + 1)]).prio1 = 2 ∧
        (trivialWinGoodGame.edges[ρ (2 * k + 1)]).prio2 = 2 := fun k ↦ by
      rw [getElem_fin_congr (halt ρ hplay k).2]; exact ⟨rfl, rfl⟩
    constructor
    · refine ⟨2, by decide, frequently_atTop.mpr fun K ↦ ⟨2 * K + 1, by omega, (hodd K).1⟩,
        Eventually.of_forall fun n ↦ (hp n).1⟩
    · refine ⟨2, by decide, frequently_atTop.mpr fun K ↦ ⟨2 * K + 1, by omega, (hodd K).2⟩,
        Eventually.of_forall fun n ↦ (hp n).2⟩
  refine ⟨hwf, fun ρ hplay _ ↦ (hsat ρ hplay).1, ?_⟩
  refine ⟨fun _ ↦ ⟨1, by decide⟩, fun h _ ho ↦ ?_, fun ρ hplay _ _ ↦ (hsat ρ hplay).2⟩
  have hv_lt : trivialWinGoodGame.lastVertex h < 2 := by
    cases h using List.reverseRecOn with
    | nil => rw [TwoDimParityGame.lastVertex_nil]; decide
    | append_singleton xs x =>
      rw [TwoDimParityGame.lastVertex_append_singleton]
      exact (hwf.2.2.1 _ (List.getElem_mem x.2)).2.1
  have : trivialWinGoodGame.lastVertex h = 0 ∨ trivialWinGoodGame.lastVertex h = 1 := by omega
  rcases this with h0 | h1
  · exfalso; rw [h0] at ho; simp [trivialWinGoodGame] at ho
  · rw [h1]; rfl

/-- Ownership vector of `trivialLoseGoodGame`. -/
theorem trivialLoseGoodGame_owner :
    trivialLoseGoodGame.owner = [false, true] := rfl

/-- Initial vertex of `trivialLoseGoodGame`. -/
theorem trivialLoseGoodGame_init :
    trivialLoseGoodGame.init = 0 := rfl

/-- Edge list of `trivialLoseGoodGame`. -/
theorem trivialLoseGoodGame_edges :
    trivialLoseGoodGame.edges =
      [{ src := 0, dst := 1, prio1 := 0, prio2 := 0 },
       { src := 1, dst := 0, prio1 := 2, prio2 := 1 }] := rfl

/-- First maximum priority of `trivialLoseGoodGame`. -/
theorem trivialLoseGoodGame_maxPrio1 :
    trivialLoseGoodGame.maxPrio1 = 2 := rfl

/-- Second maximum priority of `trivialLoseGoodGame`. -/
theorem trivialLoseGoodGame_maxPrio2 :
    trivialLoseGoodGame.maxPrio2 = 1 := rfl

/-- `trivialLoseGoodGame` is a well-formed good 2-D parity game in which Eve loses. -/
theorem trivialLoseGoodGame_spec :
    trivialLoseGoodGame.WellFormed ∧ trivialLoseGoodGame.IsGood ∧
      ¬ trivialLoseGoodGame.EveWins := by
  have hwf : trivialLoseGoodGame.WellFormed := by
    refine ⟨by decide, rfl, ?_, ?_⟩
    · intro e he
      simp only [trivialLoseGoodGame, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    · intro v hv
      simp only [trivialLoseGoodGame, List.length_cons, List.length_nil] at hv
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact ⟨{ src := 0, dst := 1, prio1 := 0, prio2 := 0 }, by simp [trivialLoseGoodGame], rfl⟩
      · exact ⟨{ src := 1, dst := 0, prio1 := 2, prio2 := 1 }, by simp [trivialLoseGoodGame], rfl⟩
  have halt : ∀ ρ, trivialLoseGoodGame.IsPlay ρ →
      ∀ k, ρ (2 * k) = ⟨0, by decide⟩ ∧ ρ (2 * k + 1) = ⟨1, by decide⟩ := by
    intro ρ hplay k
    induction k with
    | zero =>
      have h0 : ρ 0 = ⟨0, by decide⟩ := by
        have hs := hplay.1
        match h : ρ 0 with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ =>
          exfalso; rw [getElem_fin_congr h] at hs; simp [trivialLoseGoodGame] at hs
      have h1 : ρ 1 = ⟨1, by decide⟩ := by
        have hs := hplay.2 0
        rw [getElem_fin_congr h0] at hs
        match h : ρ 1 with
        | ⟨0, _⟩ =>
          exfalso; rw [getElem_fin_congr h] at hs; simp [trivialLoseGoodGame] at hs
        | ⟨1, _⟩ => rfl
      exact ⟨h0, h1⟩
    | succ k ih =>
      have h2k : ρ (2 * (k + 1)) = ⟨0, by decide⟩ := by
        have hs := hplay.2 (2 * k + 1)
        rw [getElem_fin_congr (congrArg ρ (show 2 * k + 1 + 1 = 2 * (k + 1) by omega)),
          getElem_fin_congr ih.2] at hs
        match h : ρ (2 * (k + 1)) with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ =>
          exfalso; rw [getElem_fin_congr h] at hs; simp [trivialLoseGoodGame] at hs
      have h2k1 : ρ (2 * (k + 1) + 1) = ⟨1, by decide⟩ := by
        have hs := hplay.2 (2 * (k + 1))
        rw [getElem_fin_congr h2k] at hs
        match h : ρ (2 * (k + 1) + 1) with
        | ⟨0, _⟩ =>
          exfalso; rw [getElem_fin_congr h] at hs; simp [trivialLoseGoodGame] at hs
        | ⟨1, _⟩ => rfl
      exact ⟨h2k, h2k1⟩
  have hnot2 : ∀ ρ, trivialLoseGoodGame.IsPlay ρ →
      ¬ SatisfiesParity (fun n ↦ (trivialLoseGoodGame.edges[ρ n]).prio2) := by
    intro ρ hplay ⟨m, hm_ev, hmf, hmb⟩
    have hfreq1 : ∃ᶠ n in atTop, (trivialLoseGoodGame.edges[ρ n]).prio2 = 1 :=
      frequently_atTop.mpr fun K ↦
        ⟨2 * K + 1, by omega, by rw [getElem_fin_congr (halt ρ hplay K).2]; rfl⟩
    have hbdd1 : ∀ᶠ n in atTop, (trivialLoseGoodGame.edges[ρ n]).prio2 ≤ 1 :=
      Eventually.of_forall fun n ↦ (hwf.2.2.1 _ (List.getElem_mem (ρ n).2)).2.2.2.2
    have hm1 : m = 1 := eq_of_max_infOcc hmf hmb hfreq1 hbdd1
    rw [hm1] at hm_ev
    exact Nat.not_even_one hm_ev
  refine ⟨hwf, fun ρ hplay h2 ↦ False.elim (hnot2 ρ hplay h2), ?_⟩
  rintro ⟨σ, hσv, hσw⟩
  let ρ : ℕ → Fin trivialLoseGoodGame.edges.length := fun n ↦
    if n % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have hplay : trivialLoseGoodGame.IsPlay ρ := by
    refine ⟨by simp [ρ, trivialLoseGoodGame], fun n ↦ ?_⟩
    by_cases hev : n % 2 = 0
    · have h1 : ¬ (n + 1) % 2 = 0 := by omega
      simp [ρ, hev, h1, trivialLoseGoodGame]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [ρ, hev, h1, trivialLoseGoodGame]
  have hfol : trivialLoseGoodGame.FollowsEveStrategy σ ρ := by
    intro n ho
    have hodd : ¬ n % 2 = 0 := by
      intro hev; simp [ρ, hev, trivialLoseGoodGame] at ho
    have hhist : trivialLoseGoodGame.IsHistory (List.ofFn fun i : Fin n ↦ ρ i.1) := by
      intro j hj
      simp only [List.length_ofFn] at hj
      simp only [List.getElem_ofFn]
      cases j with
      | zero => exact hplay.1
      | succ j => exact hplay.2 j
    have hlast : trivialLoseGoodGame.lastVertex (List.ofFn fun i : Fin n ↦ ρ i.1) = 1 := by
      cases n with
      | zero => simp at hodd
      | succ j =>
        have hne : (List.ofFn fun i : Fin (j + 1) ↦ ρ i.1) ≠ [] := by simp
        rw [TwoDimParityGame.lastVertex_eq_getLast hne]
        have hget : (List.ofFn fun i : Fin (j + 1) ↦ ρ i.1).getLast hne = ρ j := by
          rw [List.getLast_eq_getElem]
          simp only [List.getElem_ofFn]; exact congrArg ρ (by simp)
        simp only [hget]
        have hj_ev : j % 2 = 0 := by omega
        simp [ρ, hj_ev, trivialLoseGoodGame]
    have hsrc := hσv _ hhist (by rw [hlast]; rfl)
    rw [hlast] at hsrc
    match h : σ (List.ofFn fun i : Fin n ↦ ρ i.1) with
    | ⟨0, _⟩ => exfalso; rw [getElem_fin_congr h] at hsrc; simp [trivialLoseGoodGame] at hsrc
    | ⟨1, _⟩ => simp [ρ, hodd]
  have hsat1 : SatisfiesParity (fun n ↦ (trivialLoseGoodGame.edges[ρ n]).prio1) := by
    refine ⟨2, by decide, frequently_atTop.mpr fun K ↦ ⟨2 * K + 1, by omega, by
      simp [ρ, trivialLoseGoodGame]⟩,
      Eventually.of_forall fun n ↦ (hwf.2.2.1 _ (List.getElem_mem (ρ n).2)).2.2.2.1⟩
  exact hnot2 ρ hplay (hσw ρ hplay hfol hsat1)

/-! ### SAT to Good 2-D Parity Game Reduction (§4.1, Lemma `lem:special-parity-is-np-hard`) -/

/-- Raw polynomial-time reduction mapping a CNF formula `φ` to a good 2-D parity game `G_φ`
(§4.1, Lemma `lem:special-parity-is-np-hard`).
For nondegenerate `φ` with `M = |φ.distinctVars|` variables and `N = |φ|` clauses:
* Adam vertices `0, ..., 2*M - 1` represent literals `2*j` (`x_{j+1}`) and `2*j + 1` (`¬x_{j+1}`);
* Eve vertices `2*M, ..., 2*M + N - 1` represent clauses `0, ..., N - 1`;
* Adam moves `(l, 2*M + i)` carry priorities `(0, 0)`;
* Eve moves `(2*M + i, 2*j)` carry `(2*j + 4, 2*j + 2)` and `(2*M + i, 2*j + 1)` carry
  `(2*j + 3, 2*j + 3)`. -/
@[expose] def cnfToGoodTwoDimGameRaw (φ : CNF ℕ) : TwoDimParityGame :=
  if φ.isEmpty then trivialWinGoodGame
  else if φ.any List.isEmpty then trivialLoseGoodGame
  else
    let vs := φ.distinctVars
    let M := vs.length
    let N := φ.length
    let adamEdges : List TwoDimEdge :=
      (List.range (2 * M)).flatMap fun l ↦
        (List.range N).map fun i ↦
          { src := l, dst := 2 * M + i, prio1 := 0, prio2 := 0 }
    let eveEdges : List TwoDimEdge :=
      φ.zipIdx.flatMap fun p ↦
        p.1.map fun lit ↦
          let j := vs.idxOf lit.1
          if lit.2 then
            { src := 2 * M + p.2, dst := 2 * j, prio1 := 2 * j + 4, prio2 := 2 * j + 2 }
          else
            { src := 2 * M + p.2, dst := 2 * j + 1, prio1 := 2 * j + 3, prio2 := 2 * j + 3 }
    { owner := List.replicate (2 * M) false ++ List.replicate N true
      init := 0
      edges := adamEdges ++ eveEdges
      maxPrio1 := 2 * M + 2
      maxPrio2 := 2 * M + 1 }

private theorem owner_getD_cnfGame (M N v : ℕ) (d : Bool) (hv : v < 2 * M + N) :
    (List.replicate (2 * M) false ++ List.replicate N true).getD v d = decide (2 * M ≤ v) := by
  have hlen : (List.replicate (2 * M) false ++ List.replicate N true).length = 2 * M + N := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  by_cases hlt : v < 2 * M
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
    simp [show ¬ (2 * M ≤ v) by omega]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    simp [show 2 * M ≤ v by omega]

private theorem cnf_sat_implies_eveWins (φ : CNF ℕ) (G : TwoDimParityGame) (hwf : G.WellFormed)
    (hown_len : G.owner.length = 2 * φ.distinctVars.length + φ.length)
    (hown : ∀ v < 2 * φ.distinctVars.length + φ.length, ∀ d,
      G.owner.getD v d = decide (2 * φ.distinctVars.length ≤ v))
    (hidx_lt : ∀ c ∈ φ, ∀ lit ∈ c, φ.distinctVars.idxOf lit.1 < φ.distinctVars.length)
    (hmem_eve : ∀ i (hi : i < φ.length), ∀ lit ∈ φ[i]'hi,
      (if lit.2 then
        { src := 2 * φ.distinctVars.length + i, dst := 2 * φ.distinctVars.idxOf lit.1,
          prio1 := 2 * φ.distinctVars.idxOf lit.1 + 4,
          prio2 := 2 * φ.distinctVars.idxOf lit.1 + 2 }
      else
        { src := 2 * φ.distinctVars.length + i, dst := 2 * φ.distinctVars.idxOf lit.1 + 1,
          prio1 := 2 * φ.distinctVars.idxOf lit.1 + 3,
          prio2 := 2 * φ.distinctVars.idxOf lit.1 + 3 } :
        TwoDimEdge) ∈ G.edges)
    (halt : ∀ ρ, G.IsPlay ρ →
      ∀ n, (n % 2 = 0 → (G.edges[ρ n]).src < 2 * φ.distinctVars.length ∧
          2 * φ.distinctVars.length ≤ (G.edges[ρ n]).dst ∧
          (G.edges[ρ n]).prio1 = 0 ∧ (G.edges[ρ n]).prio2 = 0) ∧
        (n % 2 = 1 → 2 * φ.distinctVars.length ≤ (G.edges[ρ n]).src ∧
          (G.edges[ρ n]).dst < 2 * φ.distinctVars.length ∧
          2 ≤ (G.edges[ρ n]).prio2 ∧ 3 ≤ (G.edges[ρ n]).prio1))
    (hM_pos : 0 < φ.distinctVars.length)
    (hsat : φ ∈ SAT) : G.EveWins := by
  obtain ⟨τ, hτ⟩ := hsat
  rw [G.eveWins_iff_exists_positional hwf]
  set vs := φ.distinctVars
  set M := vs.length
  set N := φ.length
  have hex_idx : ∀ v < G.owner.length, G.owner.getD v false = true →
      ∃ idx : Fin G.edges.length, (G.edges[idx]).src = v ∧
        ∃ j : Fin M,
          (τ (vs[j.1]'j.2) = true ∧ (G.edges[idx]).prio1 = 2 * j.1 + 4 ∧
            (G.edges[idx]).prio2 = 2 * j.1 + 2) ∨
          (τ (vs[j.1]'j.2) = false ∧ (G.edges[idx]).prio1 = 2 * j.1 + 3 ∧
            (G.edges[idx]).prio2 = 2 * j.1 + 3) := by
    intro v hv ho
    rw [hown_len] at hv
    rw [hown v hv false, decide_eq_true_eq] at ho
    have hi : v - 2 * M < N := by omega
    have hcl := (Clause.eval_eq_true_iff τ (φ[v - 2 * M]'hi)).mp
      ((CNF.eval_eq_true_iff τ φ).mp hτ _ (List.getElem_mem hi))
    obtain ⟨lit, hlit, hτlit⟩ := hcl
    have hj : vs.idxOf lit.1 < M := hidx_lt _ (List.getElem_mem hi) lit hlit
    have hgetv : vs[vs.idxOf lit.1]'hj = lit.1 := List.getElem_idxOf hj
    have he_mem := hmem_eve (v - 2 * M) hi lit hlit
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem he_mem
    have heq' : G.edges[(⟨idx, hidx⟩ : Fin G.edges.length)] =
        if lit.2 then
          { src := 2 * M + (v - 2 * M), dst := 2 * vs.idxOf lit.1,
            prio1 := 2 * vs.idxOf lit.1 + 4, prio2 := 2 * vs.idxOf lit.1 + 2 }
        else
          { src := 2 * M + (v - 2 * M), dst := 2 * vs.idxOf lit.1 + 1,
            prio1 := 2 * vs.idxOf lit.1 + 3, prio2 := 2 * vs.idxOf lit.1 + 3 } := heq
    refine ⟨⟨idx, hidx⟩, ?_, ⟨vs.idxOf lit.1, hj⟩, ?_⟩
    · rw [heq']; cases lit.2 <;> simp <;> omega
    · cases hb : lit.2
      · right
        rw [hb] at hτlit heq'
        simp only [Bool.false_eq_true, ↓reduceIte] at heq'
        exact ⟨by rwa [hgetv], by rw [heq'], by rw [heq']⟩
      · left
        rw [hb] at hτlit heq'
        simp only [↓reduceIte] at heq'
        exact ⟨by rwa [hgetv], by rw [heq'], by rw [heq']⟩
  classical
  have hdef_edge : 0 < G.edges.length := by
    obtain ⟨e, he, _⟩ := hwf.2.2.2 0 (by rw [hown_len]; omega)
    exact List.length_pos_of_mem he
  let σ : ℕ → Fin G.edges.length := fun v ↦
    if h : v < G.owner.length ∧ G.owner.getD v false = true then
      (hex_idx v h.1 h.2).choose
    else ⟨0, hdef_edge⟩
  refine ⟨σ, ?_, ?_⟩
  · intro v hv ho
    have hcond : v < G.owner.length ∧ G.owner.getD v false = true := ⟨hv, ho⟩
    simp only [σ, dite_eq_left hcond]
    exact (hex_idx v hv ho).choose_spec.1
  · intro ρ hplay hfol hsat1
    have hstep_sat : ∀ n, n % 2 = 1 →
        ∃ j : Fin M,
          (τ (vs[j.1]'j.2) = true ∧ (G.edges[ρ n]).prio1 = 2 * j.1 + 4 ∧
            (G.edges[ρ n]).prio2 = 2 * j.1 + 2) ∨
          (τ (vs[j.1]'j.2) = false ∧ (G.edges[ρ n]).prio1 = 2 * j.1 + 3 ∧
            (G.edges[ρ n]).prio2 = 2 * j.1 + 3) := by
      intro n hodd
      have hsrc_ge := (halt ρ hplay n).2 hodd |>.1
      have hsrc_lt : (G.edges[ρ n]).src < G.owner.length :=
        (hwf.2.2.1 _ (List.getElem_mem (ρ n).2)).1
      have hsrc_lt' : (G.edges[ρ n]).src < 2 * M + N := hown_len ▸ hsrc_lt
      have ho : G.owner.getD (G.edges[ρ n]).src false = true := by
        rw [hown _ hsrc_lt' false, decide_eq_true_eq]
        exact hsrc_ge
      have hρn := hfol n ho
      rw [getElem_fin_congr hρn]
      have hcond : (G.edges[ρ n]).src < G.owner.length ∧
          G.owner.getD (G.edges[ρ n]).src false = true := ⟨hsrc_lt, ho⟩
      simp only [σ, dite_eq_left hcond]
      exact (hex_idx _ hsrc_lt ho).choose_spec.2
    obtain ⟨m₁, hm₁_ev, hm₁_f, hm₁_b⟩ := hsat1
    have hm₁_ge : 3 ≤ m₁ := by
      have hfreq3 : ∃ᶠ n in atTop, 3 ≤ (G.edges[ρ n]).prio1 :=
        frequently_atTop.mpr fun K ↦ ⟨2 * K + 1, by omega,
          (halt ρ hplay (2 * K + 1)).2 (by omega) |>.2.2.2⟩
      obtain ⟨k, hge, hle⟩ := (hfreq3.and_eventually hm₁_b).exists
      dsimp only at hge hle
      omega
    obtain ⟨j, hj_eq⟩ : ∃ j, m₁ = 2 * j + 4 := by
      obtain ⟨t, ht⟩ := hm₁_ev
      exact ⟨t - 2, by omega⟩
    subst hj_eq
    refine ⟨2 * j + 2, ⟨j + 1, by ring⟩, ?_, ?_⟩
    · refine hm₁_f.mono fun n hn ↦ ?_
      dsimp only at hn ⊢
      by_cases hev : n % 2 = 0
      · exfalso; have := (halt ρ hplay n).1 hev |>.2.2.1; omega
      · obtain ⟨k, hdisj⟩ := hstep_sat n (by omega)
        rcases hdisj with ⟨_, hp1, hp2⟩ | ⟨_, hp1, _⟩ <;> omega
    · refine hm₁_b.mono fun n hn ↦ ?_
      dsimp only at hn ⊢
      by_cases hev : n % 2 = 0
      · have := (halt ρ hplay n).1 hev |>.2.2.2; omega
      · obtain ⟨k, hdisj⟩ := hstep_sat n (by omega)
        rcases hdisj with ⟨_, hp1, hp2⟩ | ⟨hτf, hp1, hp2⟩
        · omega
        · by_cases hkj : k.1 = j
          · exfalso
            obtain ⟨n₀, hn₀⟩ := hm₁_f.exists
            dsimp only at hn₀
            by_cases hev0 : n₀ % 2 = 0
            · have := (halt ρ hplay n₀).1 hev0 |>.2.2.1; omega
            · obtain ⟨k₀, hdisj₀⟩ := hstep_sat n₀ (by omega)
              rcases hdisj₀ with ⟨hτt, hp1₀, _⟩ | ⟨_, hp1₀, _⟩
              · have hk_eq : k₀ = k := Fin.ext (by omega)
                subst hk_eq; rw [hτf] at hτt; exact absurd hτt (by decide)
              · omega
          · omega

/-- Correctness of `cnfToGoodTwoDimGameRaw`: it always yields a well-formed good 2-D parity game
that Eve wins if and only if `φ ∈ SAT`. -/
theorem cnfToGoodTwoDimGameRaw_spec (φ : CNF ℕ) :
    (cnfToGoodTwoDimGameRaw φ).WellFormed ∧
    (cnfToGoodTwoDimGameRaw φ).IsGood ∧
    ((cnfToGoodTwoDimGameRaw φ).EveWins ↔ φ ∈ SAT) := by
  unfold cnfToGoodTwoDimGameRaw
  by_cases hemp : φ.isEmpty = true
  · rw [ite_eq_left hemp]
    have hnil : φ = [] := List.isEmpty_iff.mp hemp
    subst hnil
    refine ⟨trivialWinGoodGame_spec.1, trivialWinGoodGame_spec.2.1,
      ⟨fun _ ↦ ⟨fun _ ↦ false, rfl⟩, fun _ ↦ trivialWinGoodGame_spec.2.2⟩⟩
  · have hempf : φ.isEmpty = false := Bool.eq_false_iff.mpr hemp
    rw [ite_eq_right hemp]
    by_cases hbad : φ.any List.isEmpty = true
    · rw [ite_eq_left hbad]
      have hnil_mem : [] ∈ φ := by
        obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hbad
        rwa [List.isEmpty_iff.mp hce] at hc
      have hunsat : φ ∉ SAT := by
        rintro ⟨τ, hτ⟩
        have hce := (CNF.eval_eq_true_iff τ φ).mp hτ [] hnil_mem
        simp at hce
      exact ⟨trivialLoseGoodGame_spec.1, trivialLoseGoodGame_spec.2.1,
        ⟨fun h ↦ False.elim (trivialLoseGoodGame_spec.2.2 h), fun h ↦ False.elim (hunsat h)⟩⟩
    · rw [ite_eq_right hbad]
      have hne_φ : φ ≠ [] := List.isEmpty_eq_false_iff.mp hempf
      have hall_ne : ∀ c ∈ φ, c ≠ [] := fun c hc h0 ↦
        hbad (List.any_eq_true.mpr ⟨c, hc, by simp [h0]⟩)
      set vs := φ.distinctVars
      set M := vs.length
      set N := φ.length
      have hN_pos : 0 < N := List.length_pos_of_ne_nil hne_φ
      have hM_pos : 0 < M := by
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ hne_φ
        obtain ⟨lit, hlit⟩ := List.exists_mem_of_ne_nil c (hall_ne c hc)
        have hv_mem : lit.1 ∈ vs := CNF.mem_distinctVars.mpr
          (CNF.mem_vars.mpr ⟨c, hc, lit.2, by simpa using hlit⟩)
        exact List.length_pos_of_mem hv_mem
      set adamEdges : List TwoDimEdge :=
        (List.range (2 * M)).flatMap fun l ↦
          (List.range N).map fun i ↦
            { src := l, dst := 2 * M + i, prio1 := 0, prio2 := 0 }
      set eveEdges : List TwoDimEdge :=
        φ.zipIdx.flatMap fun p ↦
          p.1.map fun lit ↦
            let j := vs.idxOf lit.1
            if lit.2 then
              { src := 2 * M + p.2, dst := 2 * j, prio1 := 2 * j + 4, prio2 := 2 * j + 2 }
            else
              { src := 2 * M + p.2, dst := 2 * j + 1, prio1 := 2 * j + 3, prio2 := 2 * j + 3 }
      set G : TwoDimParityGame :=
        { owner := List.replicate (2 * M) false ++ List.replicate N true
          init := 0
          edges := adamEdges ++ eveEdges
          maxPrio1 := 2 * M + 2
          maxPrio2 := 2 * M + 1 }
      have hown_len : G.owner.length = 2 * M + N := by simp [G]
      have hown : ∀ v < 2 * M + N, ∀ d, G.owner.getD v d = decide (2 * M ≤ v) :=
        fun v hv d ↦ owner_getD_cnfGame M N v d hv
      have hidx_lt : ∀ c ∈ φ, ∀ lit ∈ c, vs.idxOf lit.1 < M := fun c hc lit hlit ↦
        List.idxOf_lt_length_iff.mpr
          (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c, hc, lit.2, by simpa using hlit⟩))
      have hmem_adam : ∀ e, e ∈ adamEdges ↔
          ∃ l < 2 * M, ∃ i < N, e = { src := l, dst := 2 * M + i, prio1 := 0, prio2 := 0 } := by
        intro e
        simp only [adamEdges, List.mem_flatMap, List.mem_range, List.mem_map]
        constructor
        · rintro ⟨l, hl, i, hi, rfl⟩; exact ⟨l, hl, i, hi, rfl⟩
        · rintro ⟨l, hl, i, hi, rfl⟩; exact ⟨l, hl, i, hi, rfl⟩
      have hmem_eve : ∀ e, e ∈ eveEdges ↔
          ∃ i : ℕ, ∃ hi : i < N, ∃ lit ∈ φ[i]'hi,
            let j := vs.idxOf lit.1
            e = if lit.2 then
              { src := 2 * M + i, dst := 2 * j, prio1 := 2 * j + 4, prio2 := 2 * j + 2 }
            else
              { src := 2 * M + i, dst := 2 * j + 1, prio1 := 2 * j + 3, prio2 := 2 * j + 3 } := by
        intro e
        simp only [eveEdges, List.mem_flatMap, List.mem_map]
        constructor
        · rintro ⟨⟨c, i⟩, hzi, lit, hlit, rfl⟩
          obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hzi
          have hk' : k < N := by simpa [N] using hk
          have hgetz := List.getElem_zipIdx (l := φ) (i := k) (j := 0) hk
          rw [hgetz] at heq
          injection heq with hc_eq hi_eq
          simp only [Nat.zero_add] at hi_eq
          subst hi_eq; subst hc_eq
          exact ⟨k, hk', lit, hlit, rfl⟩
        · rintro ⟨i, hi, lit, hlit, rfl⟩
          refine ⟨(φ[i]'hi, i), ?_, lit, hlit, rfl⟩
          have hzi := List.getElem_mem (l := φ.zipIdx) (n := i) (by simpa [N] using hi)
          rwa [List.getElem_zipIdx, Nat.zero_add] at hzi
      have hedge_class : ∀ e ∈ G.edges,
          (e.src < 2 * M ∧ 2 * M ≤ e.dst ∧ e.dst < 2 * M + N ∧ e.prio1 = 0 ∧ e.prio2 = 0) ∨
          (2 * M ≤ e.src ∧ e.src < 2 * M + N ∧ e.dst < 2 * M ∧
            ∃ j < M,
              (e.dst = 2 * j ∧ e.prio1 = 2 * j + 4 ∧ e.prio2 = 2 * j + 2) ∨
              (e.dst = 2 * j + 1 ∧ e.prio1 = 2 * j + 3 ∧ e.prio2 = 2 * j + 3)) := by
        intro e he
        rcases List.mem_append.mp he with ha | hev
        · obtain ⟨l, hl, i, hi, rfl⟩ := (hmem_adam e).mp ha
          exact Or.inl ⟨hl, by dsimp only; omega, by dsimp only; omega, rfl, rfl⟩
        · obtain ⟨i, hi, lit, hlit, rfl⟩ := (hmem_eve e).mp hev
          have hj : vs.idxOf lit.1 < M := hidx_lt (φ[i]'hi) (List.getElem_mem hi) lit hlit
          right
          cases hb : lit.2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨by omega, by omega, by omega, vs.idxOf lit.1, hj, Or.inr ⟨rfl, rfl, rfl⟩⟩
          · simp only [↓reduceIte]
            exact ⟨by omega, by omega, by omega, vs.idxOf lit.1, hj, Or.inl ⟨rfl, rfl, rfl⟩⟩
      have hwf : G.WellFormed := by
        refine ⟨by dsimp only [G]; rw [List.length_append, List.length_replicate,
          List.length_replicate]; omega,
          by have h0 := hown 0 (by omega) true
             simpa [show ¬ (2 * M ≤ 0) by omega] using h0,
          ?_, ?_⟩
        · intro e he
          rcases hedge_class e he with ⟨hs, hd1, hd2, hp1, hp2⟩ |
            ⟨hs1, hs2, hd, j, hj, ⟨_, hp1, hp2⟩ | ⟨_, hp1, hp2⟩⟩
          · refine ⟨by rw [hown_len]; omega, by rw [hown_len]; omega, ?_,
              by dsimp only [G]; omega, by dsimp only [G]; omega⟩
            rw [hown e.src (by omega) false, hown e.dst (by omega) false]
            simp [show ¬ (2 * M ≤ e.src) by omega, hd1]
          · refine ⟨by rw [hown_len]; omega, by rw [hown_len]; omega, ?_,
              by dsimp only [G]; omega, by dsimp only [G]; omega⟩
            rw [hown e.src (by omega) false, hown e.dst (by omega) false]
            simp [hs1, show ¬ (2 * M ≤ e.dst) by omega]
          · refine ⟨by rw [hown_len]; omega, by rw [hown_len]; omega, ?_,
              by dsimp only [G]; omega, by dsimp only [G]; omega⟩
            rw [hown e.src (by omega) false, hown e.dst (by omega) false]
            simp [hs1, show ¬ (2 * M ≤ e.dst) by omega]
        · intro v hv
          rw [hown_len] at hv
          by_cases hlt : v < 2 * M
          · exact ⟨{ src := v, dst := 2 * M + 0, prio1 := 0, prio2 := 0 },
              List.mem_append_left _ ((hmem_adam _).mpr ⟨v, hlt, 0, hN_pos, rfl⟩), rfl⟩
          · have hi : v - 2 * M < N := by omega
            obtain ⟨lit, hlit⟩ := List.exists_mem_of_ne_nil (φ[v - 2 * M]'hi)
              (hall_ne _ (List.getElem_mem hi))
            refine ⟨if lit.2 then
              { src := 2 * M + (v - 2 * M), dst := 2 * vs.idxOf lit.1,
                prio1 := 2 * vs.idxOf lit.1 + 4, prio2 := 2 * vs.idxOf lit.1 + 2 }
              else
              { src := 2 * M + (v - 2 * M), dst := 2 * vs.idxOf lit.1 + 1,
                prio1 := 2 * vs.idxOf lit.1 + 3, prio2 := 2 * vs.idxOf lit.1 + 3 },
              List.mem_append_right _ ((hmem_eve _).mpr ⟨v - 2 * M, hi, lit, hlit, rfl⟩), ?_⟩
            cases lit.2 <;> simp <;> omega
      -- Every play alternates between Adam edges (even steps) and Eve edges (odd steps).
      have halt : ∀ ρ, G.IsPlay ρ →
          ∀ n, (n % 2 = 0 → (G.edges[ρ n]).src < 2 * M ∧ 2 * M ≤ (G.edges[ρ n]).dst ∧
            (G.edges[ρ n]).prio1 = 0 ∧ (G.edges[ρ n]).prio2 = 0) ∧
            (n % 2 = 1 → 2 * M ≤ (G.edges[ρ n]).src ∧ (G.edges[ρ n]).dst < 2 * M ∧
              2 ≤ (G.edges[ρ n]).prio2 ∧ 3 ≤ (G.edges[ρ n]).prio1) := by
        intro ρ hplay n
        induction n with
        | zero =>
          refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
          have hcls := hedge_class (G.edges[ρ 0]) (List.getElem_mem (ρ 0).2)
          rcases hcls with hA | hE
          · exact ⟨hA.1, hA.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
          · exfalso; have h0 : (G.edges[ρ 0]).src = 0 := hplay.1; omega
        | succ n ih =>
          have hlink : (G.edges[ρ (n + 1)]).src = (G.edges[ρ n]).dst := hplay.2 n
          have hcls := hedge_class (G.edges[ρ (n + 1)]) (List.getElem_mem (ρ (n + 1)).2)
          rcases hcls with hA | hE
          · refine ⟨fun _ ↦ ⟨hA.1, hA.2.1, hA.2.2.2.1, hA.2.2.2.2⟩, fun hodd ↦ ?_⟩
            exfalso
            have hev : n % 2 = 0 := by omega
            have := (ih.1 hev).2.1
            omega
          · refine ⟨fun hev ↦ ?_, fun _ ↦ ?_⟩
            · exfalso
              have hodd : n % 2 = 1 := by omega
              have := (ih.2 hodd).2.1
              omega
            · obtain ⟨hs1, _, hd, j, _, ⟨_, hp1, hp2⟩ | ⟨_, hp1, hp2⟩⟩ := hE
              · exact ⟨hs1, hd, by omega, by omega⟩
              · exact ⟨hs1, hd, by omega, by omega⟩
      -- Priority-coupling lemma: for every edge, `prio1` vs `prio2` relations.
      have hprio_rel : ∀ e ∈ G.edges,
          (e.prio2 = 0 → e.prio1 = 0) ∧
          (∀ j, e.prio2 = 2 * j + 2 → e.prio1 = 2 * j + 4) ∧
          (∀ j, e.prio2 ≤ 2 * j + 2 → e.prio1 ≤ 2 * j + 4) := by
        intro e he
        rcases hedge_class e he with ⟨_, _, _, hp1, hp2⟩ |
          ⟨_, _, _, k, _, ⟨_, hp1, hp2⟩ | ⟨_, hp1, hp2⟩⟩
        · exact ⟨fun _ ↦ hp1, fun j h ↦ by omega, fun j _ ↦ by omega⟩
        · exact ⟨fun h ↦ by omega, fun j h ↦ by omega, fun j h ↦ by omega⟩
        · exact ⟨fun h ↦ by omega, fun j h ↦ by omega, fun j h ↦ by omega⟩
      have hgood : G.IsGood := by
        intro ρ hplay ⟨m₂, hm₂_ev, hm₂_f, hm₂_b⟩
        have hm₂_ge : 2 ≤ m₂ := by
          have hfreq_ge : ∃ᶠ n in atTop, 2 ≤ (G.edges[ρ n]).prio2 :=
            frequently_atTop.mpr fun K ↦
              ⟨2 * K + 1, by omega, (halt ρ hplay (2 * K + 1)).2 (by omega) |>.2.2.1⟩
          obtain ⟨k, hge, hle⟩ := (hfreq_ge.and_eventually hm₂_b).exists
          dsimp only at hge hle
          omega
        obtain ⟨j, hj_eq⟩ : ∃ j, m₂ = 2 * j + 2 := by
          obtain ⟨t, ht⟩ := hm₂_ev
          exact ⟨t - 1, by omega⟩
        subst hj_eq
        refine ⟨2 * j + 4, ⟨j + 2, by ring⟩, ?_, ?_⟩
        · exact hm₂_f.mono fun n hn ↦ (hprio_rel _ (List.getElem_mem (ρ n).2)).2.1 j hn
        · exact hm₂_b.mono fun n hn ↦ (hprio_rel _ (List.getElem_mem (ρ n).2)).2.2 j hn
      refine ⟨hwf, hgood, ?_⟩
      constructor
      · intro heve
        obtain ⟨σ, hσv, hσw⟩ := (G.eveWins_iff_exists_positional hwf).mp heve
        -- For each clause `i < N`, `σ (2*M + i)` picks an Eve edge for some literal in `φ[i]`.
        have hσ_eve : ∀ i (hi : i < N),
            ∃ lit ∈ φ[i]'hi,
              let j := vs.idxOf lit.1
              G.edges[σ (2 * M + i)] =
                if lit.2 then
                  { src := 2 * M + i, dst := 2 * j, prio1 := 2 * j + 4, prio2 := 2 * j + 2 }
                else
                  { src := 2 * M + i, dst := 2 * j + 1,
                    prio1 := 2 * j + 3, prio2 := 2 * j + 3 } := by
          intro i hi
          have hsrc : (G.edges[σ (2 * M + i)]).src = 2 * M + i :=
            hσv (2 * M + i) (by rw [hown_len]; omega)
              (by rw [hown (2 * M + i) (by omega) false]; simp)
          have hmem : G.edges[σ (2 * M + i)] ∈ G.edges := List.getElem_mem (σ (2 * M + i)).2
          rcases List.mem_append.mp hmem with ha | hev
          · obtain ⟨l, hl, _, _, heq⟩ := (hmem_adam _).mp ha
            exfalso; rw [heq] at hsrc; dsimp only at hsrc; omega
          · obtain ⟨i', hi', lit, hlit, heq⟩ := (hmem_eve _).mp hev
            have hii' : i' = i := by
              rw [heq] at hsrc; cases hb : lit.2 <;> simp [hb] at hsrc <;> omega
            subst hii'
            exact ⟨lit, hlit, heq⟩
        -- No variable `j` is picked both positively and negatively by `σ`.
        have hconsistent : ∀ (i₁ : ℕ) (hi₁ : i₁ < N) (i₂ : ℕ) (hi₂ : i₂ < N) (j : ℕ),
            ¬ ((G.edges[σ (2 * M + i₁)]).dst = 2 * j ∧
               (G.edges[σ (2 * M + i₁)]).prio1 = 2 * j + 4 ∧
               (G.edges[σ (2 * M + i₁)]).prio2 = 2 * j + 2 ∧
               (G.edges[σ (2 * M + i₂)]).dst = 2 * j + 1 ∧
               (G.edges[σ (2 * M + i₂)]).prio1 = 2 * j + 3 ∧
               (G.edges[σ (2 * M + i₂)]).prio2 = 2 * j + 3) := by
          intro i₁ hi₁ i₂ hi₂ j ⟨hd1, hp11, hp12, hd2, hp21, hp22⟩
          have hj_lt : j < M := by
            have hsrc1 : (G.edges[σ (2 * M + i₁)]).src = 2 * M + i₁ :=
              hσv (2 * M + i₁) (by rw [hown_len]; omega)
                (by rw [hown (2 * M + i₁) (by omega) false]; simp)
            have hcls := hedge_class (G.edges[σ (2 * M + i₁)]) (List.getElem_mem (σ (2 * M + i₁)).2)
            rcases hcls with hA | hE
            · omega
            · omega
          have heA0 : ∃ idx : Fin G.edges.length,
              G.edges[idx] = { src := 0, dst := 2 * M + i₁, prio1 := 0, prio2 := 0 } := by
            have hm : ({ src := 0, dst := 2 * M + i₁, prio1 := 0, prio2 := 0 } : TwoDimEdge) ∈
                G.edges :=
              List.mem_append_left _ ((hmem_adam _).mpr ⟨0, by omega, i₁, hi₁, rfl⟩)
            obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hm
            exact ⟨⟨idx, hidx⟩, heq⟩
          have heA1 : ∃ idx : Fin G.edges.length,
              G.edges[idx] = { src := 2 * j, dst := 2 * M + i₂, prio1 := 0, prio2 := 0 } := by
            have hm : ({ src := 2 * j, dst := 2 * M + i₂, prio1 := 0, prio2 := 0 } : TwoDimEdge) ∈
                G.edges :=
              List.mem_append_left _ ((hmem_adam _).mpr ⟨2 * j, by omega, i₂, hi₂, rfl⟩)
            obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hm
            exact ⟨⟨idx, hidx⟩, heq⟩
          have heA2 : ∃ idx : Fin G.edges.length,
              G.edges[idx] = { src := 2 * j + 1, dst := 2 * M + i₁, prio1 := 0, prio2 := 0 } := by
            have hm : ({ src := 2 * j + 1, dst := 2 * M + i₁, prio1 := 0, prio2 := 0 } :
                TwoDimEdge) ∈ G.edges :=
              List.mem_append_left _ ((hmem_adam _).mpr ⟨2 * j + 1, by omega, i₁, hi₁, rfl⟩)
            obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hm
            exact ⟨⟨idx, hidx⟩, heq⟩
          obtain ⟨eA0, heA0⟩ := heA0
          obtain ⟨eA1, heA1⟩ := heA1
          obtain ⟨eA2, heA2⟩ := heA2
          let eE1 := σ (2 * M + i₁)
          let eE2 := σ (2 * M + i₂)
          have hsrcE1 : (G.edges[eE1]).src = 2 * M + i₁ :=
            hσv (2 * M + i₁) (by rw [hown_len]; omega)
              (by rw [hown (2 * M + i₁) (by omega) false]; simp)
          have hsrcE2 : (G.edges[eE2]).src = 2 * M + i₂ :=
            hσv (2 * M + i₂) (by rw [hown_len]; omega)
              (by rw [hown (2 * M + i₂) (by omega) false]; simp)
          let ρ : ℕ → Fin G.edges.length := fun n ↦
            if n = 0 then eA0
            else if n % 4 = 1 then eE1
            else if n % 4 = 2 then eA1
            else if n % 4 = 3 then eE2
            else eA2
          have hρ0 : ρ 0 = eA0 := rfl
          have hρ1 : ∀ n, n % 4 = 1 → ρ n = eE1 := fun n h ↦ by
            simp [ρ, show n ≠ 0 by omega, h]
          have hρ2 : ∀ n, n % 4 = 2 → ρ n = eA1 := fun n h ↦ by
            simp [ρ, show n ≠ 0 by omega, h]
          have hρ3 : ∀ n, n % 4 = 3 → ρ n = eE2 := fun n h ↦ by
            simp [ρ, show n ≠ 0 by omega, h]
          have hρ4 : ∀ n, n ≠ 0 → n % 4 = 0 → ρ n = eA2 := fun n h0 h ↦ by
            simp [ρ, h0, h]
          have hplay : G.IsPlay ρ := by
            refine ⟨by rw [getElem_fin_congr hρ0, heA0], fun n ↦ ?_⟩
            by_cases h0 : n = 0
            · subst h0
              rw [getElem_fin_congr hρ0, getElem_fin_congr (hρ1 1 (by decide)), heA0, hsrcE1]
            · have hm4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
              rcases hm4 with h | h | h | h
              · rw [getElem_fin_congr (hρ4 n h0 h), getElem_fin_congr (hρ1 (n + 1) (by omega)),
                  heA2, hsrcE1]
              · rw [getElem_fin_congr (hρ1 n h), getElem_fin_congr (hρ2 (n + 1) (by omega)),
                  heA1, hd1]
              · rw [getElem_fin_congr (hρ2 n h), getElem_fin_congr (hρ3 (n + 1) (by omega)),
                  heA1, hsrcE2]
              · rw [getElem_fin_congr (hρ3 n h),
                  getElem_fin_congr (hρ4 (n + 1) (by omega) (by omega)), heA2, hd2]
          have hfol : ∀ n, G.owner.getD (G.edges[ρ n]).src false = true →
              ρ n = σ (G.edges[ρ n]).src := by
            intro n ho
            by_cases h0 : n = 0
            · exfalso; subst h0; rw [getElem_fin_congr hρ0, heA0] at ho
              rw [hown 0 (by omega) false] at ho; simp at ho; omega
            · have hm4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
              rcases hm4 with h | h | h | h
              · exfalso; rw [getElem_fin_congr (hρ4 n h0 h), heA2] at ho
                rw [hown (2 * j + 1) (by omega) false] at ho
                simp [show ¬ (2 * M ≤ 2 * j + 1) by omega] at ho
              · rw [getElem_fin_congr (hρ1 n h), hsrcE1, hρ1 n h]
              · exfalso; rw [getElem_fin_congr (hρ2 n h), heA1] at ho
                rw [hown (2 * j) (by omega) false] at ho
                simp [show ¬ (2 * M ≤ 2 * j) by omega] at ho
              · rw [getElem_fin_congr (hρ3 n h), hsrcE2, hρ3 n h]
          have hsat1 : SatisfiesParity fun n ↦ (G.edges[ρ n]).prio1 := by
            refine ⟨2 * j + 4, ⟨j + 2, by ring⟩, ?_, ?_⟩
            · exact frequently_atTop.mpr fun K ↦ ⟨4 * K + 1, by omega, by
                dsimp only; rw [getElem_fin_congr (hρ1 (4 * K + 1) (by omega))]; exact hp11⟩
            · refine Eventually.of_forall fun n ↦ ?_
              dsimp only
              by_cases h0 : n = 0
              · subst h0; rw [getElem_fin_congr hρ0, heA0]; simp
              · have hm4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
                rcases hm4 with h | h | h | h
                · rw [getElem_fin_congr (hρ4 n h0 h), heA2]; simp
                · rw [getElem_fin_congr (hρ1 n h)]; exact hp11.le
                · rw [getElem_fin_congr (hρ2 n h), heA1]; simp
                · rw [getElem_fin_congr (hρ3 n h)]; dsimp only [eE2]; omega
          have hsat2 := hσw ρ hplay hfol hsat1
          obtain ⟨m₂, hm₂_ev, hm₂_f, hm₂_b⟩ := hsat2
          have hfreq3 : ∃ᶠ n in atTop, (G.edges[ρ n]).prio2 = 2 * j + 3 :=
            frequently_atTop.mpr fun K ↦ ⟨4 * K + 3, by omega, by
              rw [getElem_fin_congr (hρ3 (4 * K + 3) (by omega))]; exact hp22⟩
          have hbdd3 : ∀ᶠ n in atTop, (G.edges[ρ n]).prio2 ≤ 2 * j + 3 := by
            refine Eventually.of_forall fun n ↦ ?_
            by_cases h0 : n = 0
            · subst h0; rw [getElem_fin_congr hρ0, heA0]; simp
            · have hm4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
              rcases hm4 with h | h | h | h
              · rw [getElem_fin_congr (hρ4 n h0 h), heA2]; simp
              · rw [getElem_fin_congr (hρ1 n h)]; dsimp only [eE1]; omega
              · rw [getElem_fin_congr (hρ2 n h), heA1]; simp
              · rw [getElem_fin_congr (hρ3 n h)]; exact hp22.le
          have hm2_eq : m₂ = 2 * j + 3 := eq_of_max_infOcc hm₂_f hm₂_b hfreq3 hbdd3
          rw [hm2_eq] at hm₂_ev
          obtain ⟨t, ht⟩ := hm₂_ev; omega
        -- Build satisfying assignment `τ` from `σ`.
        classical
        let τ : ℕ → Bool := fun v ↦
          decide (∃ i : ℕ, ∃ _ : i < N, (G.edges[σ (2 * M + i)]).dst = 2 * vs.idxOf v ∧
            v ∈ vs)
        refine ⟨τ, (CNF.eval_eq_true_iff τ φ).mpr fun c hc ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨lit, hlit, hσeq⟩ := hσ_eve i hi
        have hv_mem : lit.1 ∈ vs := CNF.mem_distinctVars.mpr
          (CNF.mem_vars.mpr ⟨φ[i]'hi, List.getElem_mem hi, lit.2, by simpa using hlit⟩)
        rw [Clause.eval_eq_true_iff]
        refine ⟨lit, hlit, ?_⟩
        cases hb : lit.2
        · rw [hb] at hσeq
          simp only [Bool.false_eq_true, ↓reduceIte] at hσeq
          simp only [τ, decide_eq_false_iff_not]
          rintro ⟨i₁, hi₁, hd1, _⟩
          obtain ⟨lit₁, hlit₁, hσeq₁⟩ := hσ_eve i₁ hi₁
          have hlit₁_t : lit₁.2 = true := by
            cases hb₁ : lit₁.2
            · rw [hb₁] at hσeq₁; simp only [Bool.false_eq_true, ↓reduceIte] at hσeq₁
              rw [hσeq₁] at hd1; dsimp only at hd1; omega
            · rfl
          rw [hlit₁_t] at hσeq₁; simp only [↓reduceIte] at hσeq₁
          have hj_eq : vs.idxOf lit₁.1 = vs.idxOf lit.1 := by
            rw [hσeq₁] at hd1; dsimp only at hd1; omega
          exact hconsistent i₁ hi₁ i hi (vs.idxOf lit.1)
            ⟨hd1, by rw [hσeq₁, hj_eq], by rw [hσeq₁, hj_eq],
             by rw [hσeq], by rw [hσeq], by rw [hσeq]⟩
        · rw [hb] at hσeq
          simp only [↓reduceIte] at hσeq
          simp only [τ, decide_eq_true_eq]
          exact ⟨i, hi, by rw [hσeq], hv_mem⟩
      · exact cnf_sat_implies_eveWins φ G hwf hown_len hown hidx_lt
          (fun i hi lit hlit ↦ List.mem_append_right _ ((hmem_eve _).mpr ⟨i, hi, lit, hlit, rfl⟩))
          halt hM_pos

/-- Subtype-packaged reduction from `SAT` to `GoodTwoDimParityGameWin`. -/
@[expose] def cnfToGoodTwoDimParityGame (φ : CNF ℕ) : GoodTwoDimParityGame :=
  ⟨cnfToGoodTwoDimGameRaw φ, (cnfToGoodTwoDimGameRaw_spec φ).1, (cnfToGoodTwoDimGameRaw_spec φ).2.1⟩

private theorem poly_replicateFalse_good :
    ComputableInPolyTime (fun n : ℕ ↦ List.replicate n false) encUnary encBits := by
  have hfold : ComputableInPolyTime
      (fun n : ℕ ↦ (List.replicate n true).foldl (fun acc _ ↦ false :: acc) [])
      encUnary encBits :=
    ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits) (encB := encBits)
      (ComputableInPolyTime.of_eq fun _ ↦ rfl) (ComputableInPolyTime.const [])
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
        (ComputableInPolyTime.fst encBits encBool))
      (B := fun n ↦ n)
      (PolyBounded.of_forall_le 1 1 fun n ↦ by simp [encUnary_apply])
      (fun n i _ ↦ by
        have hlen : ∀ (l : List Bool) (acc : List Bool),
            (l.foldl (fun a _ ↦ false :: a) acc).length = acc.length + l.length := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons _ ls ih => intro acc; rw [List.foldl_cons, ih]; simp; omega
        simp only [encBits_apply, hlen, List.length_nil, Nat.zero_add, List.length_take,
          List.length_replicate]
        exact min_le_right _ _)
  refine hfold.of_enc_eq fun n ↦ ?_
  have haux : ∀ k (acc : List Bool),
      (List.replicate k true).foldl (fun a _ ↦ false :: a) acc = List.replicate k false ++ acc := by
    intro k; induction k with
    | zero => intro acc; rfl
    | succ k ih =>
      intro acc
      simp only [List.replicate_succ, List.foldl_cons, ih]
      have : List.replicate k false ++ false :: acc =
          (List.replicate k false ++ [false]) ++ acc := by simp
      rw [this, ← List.replicate_succ', List.replicate_succ]
  have h0 := haux n []
  simp only [List.append_nil] at h0
  exact congrArg encBits h0.symm

/-- `cnfToGoodTwoDimGameRaw` is computable in polynomial time. -/
theorem computableInPolyTime_cnfToGoodTwoDimGameRaw :
    ComputableInPolyTime cnfToGoodTwoDimGameRaw encCNF encTwoDimParityGame := by
  have hvs := SAT.computableInPolyTime_distinctVars
  have hM : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvs
  have h2M := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hM
  have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have howner : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ List.replicate (2 * φ.distinctVars.length) false ++
        List.replicate φ.length true)
      encCNF encBits :=
    ComputableInPolyTime.bitsAppend (poly_replicateFalse_good.comp h2M)
      (hN.of_enc_eq fun _ ↦ rfl)
  have hadam : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        (List.range (2 * φ.distinctVars.length)).flatMap fun l ↦
          (List.range φ.length).map fun i ↦
            TwoDimEdge.mk l (2 * φ.distinctVars.length + i) 0 0)
      encCNF (encList encTwoDimEdge) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp h2M) ?_
    have hφ1 := ComputableInPolyTime.fst encCNF encUnary
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hN.comp hφ1)) ?_
    have hq := ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary
    have hi := ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary
    exact computableInPolyTime_twoDimEdge_mk hq.snd'
      (ComputableInPolyTime.unary_add' (h2M.comp hq.fst') hi)
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
  have heve : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        φ.zipIdx.flatMap fun p ↦
          p.1.map fun lit ↦
            let j := φ.distinctVars.idxOf lit.1
            if lit.2 then
              TwoDimEdge.mk (2 * φ.distinctVars.length + p.2) (2 * j) (2 * j + 4) (2 * j + 2)
            else
              TwoDimEdge.mk (2 * φ.distinctVars.length + p.2) (2 * j + 1) (2 * j + 3) (2 * j + 3))
      encCNF (encList encTwoDimEdge) := by
    let encClause := encList (encPair encNat encBool)
    refine ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.zipIdx encClause).comp ComputableInPolyTime.id') ?_
    have hφp := ComputableInPolyTime.fst encCNF (encPair encClause encUnary)
    have hp := ComputableInPolyTime.snd encCNF (encPair encClause encUnary)
    refine ComputableInPolyTime.mapWithInput hp.fst' ?_
    let encA := encPair encCNF (encPair encClause encUnary)
    have hA := ComputableInPolyTime.fst encA (encPair encNat encBool)
    have hlit := ComputableInPolyTime.snd encA (encPair encNat encBool)
    have hj : ComputableInPolyTime
        (fun x : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ ↦ x.1.1.distinctVars.idxOf x.2.1)
        (encPair encA (encPair encNat encBool)) encUnary :=
      ComputableInPolyTime.idxOfWithInput (hvs.comp hA.fst') hlit.fst'
    have h2j := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hj
    have hsrc := ComputableInPolyTime.unary_add' (h2M.comp hA.fst') hA.snd'.snd'
    have hpos := computableInPolyTime_twoDimEdge_mk hsrc h2j
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' h2j (ComputableInPolyTime.const 4)))
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' h2j (ComputableInPolyTime.const 2)))
    have hneg := computableInPolyTime_twoDimEdge_mk hsrc
      (ComputableInPolyTime.unary_add' h2j (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' h2j (ComputableInPolyTime.const 3)))
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' h2j (ComputableInPolyTime.const 3)))
    exact ComputableInPolyTime.ite' hlit.snd' hpos hneg
  have hmain := computableInPolyTime_twoDimParityGame_mk howner
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.listAppend' hadam heve)
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' h2M (ComputableInPolyTime.const 2)))
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' h2M (ComputableInPolyTime.const 1)))
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.isEmpty) encCNF encBool :=
    ComputableInPolyTime.listIsEmpty' (encList (encPair encNat encBool))
  have hany : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.any List.isEmpty) encCNF encBool :=
    ComputableInPolyTime.anyWithInput ComputableInPolyTime.id'
      ((ComputableInPolyTime.listIsEmpty' (encPair encNat encBool)).comp
        (ComputableInPolyTime.snd encCNF (encList (encPair encNat encBool))))
  exact (ComputableInPolyTime.ite' hemp (ComputableInPolyTime.const trivialWinGoodGame)
    (ComputableInPolyTime.ite' hany (ComputableInPolyTime.const trivialLoseGoodGame)
      hmain)).of_enc_eq fun _ ↦ rfl

/-- Polynomial-time reduction from `SAT` to `GoodTwoDimParityGameWin`. -/
theorem sat_polyTimeReducible_goodTwoDimParityGameWin :
    PolyTimeReducible encCNF encGoodTwoDimParityGame SAT GoodTwoDimParityGameWin :=
  ⟨cnfToGoodTwoDimParityGame,
    computableInPolyTime_cnfToGoodTwoDimGameRaw.of_enc_eq fun _ ↦ rfl,
    fun φ ↦ (cnfToGoodTwoDimGameRaw_spec φ).2.2.symm⟩

/-- **Lemma `lem:special-parity-is-np-hard` (§4.1):**
Deciding whether Eve wins a good 2-D parity game is `NP`-hard. -/
theorem goodTwoDimParityGameWin_npHard :
    NPHard encGoodTwoDimParityGame GoodTwoDimParityGameWin :=
  CookLevin.SAT_npHard.trans sat_polyTimeReducible_goodTwoDimParityGameWin

/-- Polynomial-time reduction from `GoodTwoDimParityGameWin` to `TwoDimParityGameWin`. -/
theorem goodTwoDimParityGameWin_polyTimeReducible_twoDim :
    PolyTimeReducible encGoodTwoDimParityGame encTwoDimParityGame
      GoodTwoDimParityGameWin TwoDimParityGameWin :=
  ⟨Subtype.val,
    ComputableInPolyTime.of_eq fun _ ↦ rfl,
    fun G ↦ by simp [mem_twoDimParityGameWin_iff, G.2.1]⟩

/-- Good 2-D parity games lie in `NP`. -/
theorem goodTwoDimParityGameWin_mem_NP :
    GoodTwoDimParityGameWin ∈ NP encGoodTwoDimParityGame :=
  goodTwoDimParityGameWin_polyTimeReducible_twoDim.mem_NP twoDimParityGameWin_mem_NP

/-- Good 2-D parity games are `NP`-complete. -/
theorem goodTwoDimParityGameWin_npComplete :
    NPComplete encGoodTwoDimParityGame GoodTwoDimParityGameWin :=
  ⟨goodTwoDimParityGameWin_mem_NP, goodTwoDimParityGameWin_npHard⟩

/-- **Theorem (§2.5, Chatterjee–Henzinger–Piterman 2007):**
Deciding whether Eve wins a 2-D parity game is `NP`-complete. -/
theorem twoDimParityGameWin_npComplete :
    NPComplete encTwoDimParityGame TwoDimParityGameWin :=
  ⟨twoDimParityGameWin_mem_NP,
    goodTwoDimParityGameWin_npHard.trans goodTwoDimParityGameWin_polyTimeReducible_twoDim⟩

/-- **Remark (§2.5):**
Deciding whether Eve wins a disjunctive 2-D parity game is `NP`-complete. -/
theorem disjTwoDimParityGameWin_npComplete :
    NPComplete encTwoDimParityGame DisjTwoDimParityGameWin :=
  ⟨disjTwoDimParityGameWin_polyTimeReducible.mem_NP twoDimParityGameWin_mem_NP,
    twoDimParityGameWin_npComplete.2.trans twoDimParityGameWin_polyTimeReducible_disj⟩

end Papers.arxiv_2310_13498
