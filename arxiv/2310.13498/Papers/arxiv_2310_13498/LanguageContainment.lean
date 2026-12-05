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

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2310_13498.BuchiParityZielonka
public import Papers.arxiv_2310_13498.Encodings
public import Papers.arxiv_2310_13498.MullerGame
public import Papers.arxiv_2310_13498.ParityGameSolver
public import Papers.arxiv_2310_13498.ParityToBuchi
public import Papers.arxiv_2310_13498.SimulationNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_13498.OutDegGadget

/-!
# Language Containment in History-Deterministic Parity Automata (§5)

Formalizes Section 5 of Keya Prakash, *"Checking History-Determinism is NP-hard for Parity
Automata"* (`arXiv:2310.13498`):

* Converts the Büchi-parity simulation game `Sim(B₁, A₁)` into a `MullerGame (BuchiParityColor d₂)`
  and takes its product with the explicit polynomial-time Zielonka automaton
  `buchiParityZielonkaStep` (`hdContainmentToParityGame`), yielding a polynomial-time reduction
  from `HDContainment` to `ParityGameWin` (Lemma `lem:lastlemma`).
* Proves fixed-parity-index containment belongs to `P` (Corollary
  `cor:fixed-parity-index-inc-in-polytime`), general containment belongs to `NP` (`[Sch20]`), and
  general containment is decidable in parametric quasi-polynomial time and polynomial space
  (Theorem `thm:inclusion-theorem`).
* Provides concrete non-degenerate joint-hypothesis non-vacuity witnesses for the main decision
  problems.

## Main definitions

* `Papers.arxiv_2310_13498.twoDimToBuchiParityMuller`: views a Büchi-parity 2-D parity game as a
  Muller game over `BuchiParityColor d₂`.
* `Papers.arxiv_2310_13498.buchiParityZielonkaStepBounded`: unary-bounded wrapper around
  `buchiParityZielonkaStep`.
* `Papers.arxiv_2310_13498.hdContainmentToParityGame`: explicit polynomial-time parity-game
  reduction for `HD-automaton containment` (`lem:lastlemma`).

## Main results

* `Papers.arxiv_2310_13498.hdContainmentToParityGame_spec`,
  `Papers.arxiv_2310_13498.computableInPolyTime_hdContainmentToParityGame`,
  `Papers.arxiv_2310_13498.hdContainment_polyTimeReducible_parityGameWin`: Lemma `lem:lastlemma`.
* `Papers.arxiv_2310_13498.fixedIndexHDContainment_mem_P`: Corollary
  `cor:fixed-parity-index-inc-in-polytime`.
* `Papers.arxiv_2310_13498.hdContainment_mem_NP`: `HDContainment ∈ NP` (`[Sch20]`).
* `Papers.arxiv_2310_13498.hdContainment_decidableIn_qpoly_time_and_poly_space`,
  `Papers.arxiv_2310_13498.hdContainment_mem_DTIME_qpoly`: Theorem `thm:inclusion-theorem`.
-/

public section

namespace Papers.arxiv_2310_13498

open Filter Turing.MultiTapeTM Cslib.Complexity Cslib

/-! ### Büchi-Parity 2-D Parity Games as Muller Games (§5) -/

/-- View a 2-D parity game with `prio1 ∈ {1, 2}` and `prio2 ≤ d₂` as a Muller game over
`BuchiParityColor d₂ = Fin 2 × Fin (d₂ + 1)` with Muller condition `buchiParityMuller d₂`. -/
@[expose] def twoDimToBuchiParityMuller (G2 : TwoDimParityGame) (d₂ : ℕ) :
    MullerGame (BuchiParityColor d₂) where
  owner := G2.owner
  init := G2.init
  edges := G2.edges.map fun e ↦
    (e.src, e.dst,
      (if e.prio1 = 1 then (0 : Fin 2) else 1,
       ⟨min e.prio2 d₂, Nat.lt_succ_of_le (min_le_right _ _)⟩))
  cond := buchiParityMuller d₂

/-- `SatisfiesMuller (buchiParityMuller d₂) w` holds iff the Büchi-parity implication holds on
the two coordinate projections of `w`. -/
theorem satisfiesMuller_buchiParity_iff (d₂ : ℕ) (w : ℕ → BuchiParityColor d₂) :
    SatisfiesMuller (buchiParityMuller d₂) w ↔
      (SatisfiesParity (fun n ↦ if (w n).1 = 0 then 1 else 2) →
        SatisfiesParity (fun n ↦ (w n).2.1)) := by
  classical
  rw [satisfiesMuller_iff_infOccFinset_mem, buchiParityMuller_accept, mem_buchiParityAccept_iff]
  have hspec := infOccFinset_spec w
  have hleft : (∃ p ∈ infOccFinset w, p.1 = 1) ↔
      SatisfiesParity (fun n ↦ if (w n).1 = 0 then 1 else 2) := by
    constructor
    · rintro ⟨p, hp, hp1⟩
      have hfreq : ∃ᶠ n in atTop, w n = p := (mem_infOccFinset_iff w p).mp hp
      refine ⟨2, ⟨1, rfl⟩, hfreq.mono fun n hn ↦ ?_,
        eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
      · dsimp only; rw [hn, hp1]; decide
      · dsimp only; split_ifs <;> decide
    · rintro ⟨m, hme, hmf, _⟩
      obtain ⟨n, hn_eq, hn_in⟩ := (hmf.and_eventually hspec.2).exists
      dsimp only at hn_eq
      have hm2 : m = 2 := by
        split_ifs at hn_eq
        · rw [← hn_eq] at hme; exact absurd hme Nat.not_even_one
        · exact hn_eq.symm
      have hw1 : (w n).1 = 1 := by
        have h0 : (w n).1 ≠ 0 := by
          intro h0; rw [h0] at hn_eq; simp [hm2] at hn_eq
        have hlt : (w n).1.1 < 2 := (w n).1.2
        have hne0 : (w n).1.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        exact Fin.ext (by omega)
      exact ⟨w n, hn_in, hw1⟩
  have hright : (∃ m : Fin (d₂ + 1), Even m.1 ∧ (∃ p ∈ infOccFinset w, p.2 = m) ∧
        ∀ p ∈ infOccFinset w, p.2.1 ≤ m.1) ↔
      SatisfiesParity (fun n ↦ (w n).2.1) := by
    constructor
    · rintro ⟨m, hme, ⟨p, hp, hpm⟩, hmax⟩
      have hfreq : ∃ᶠ n in atTop, w n = p := (mem_infOccFinset_iff w p).mp hp
      exact ⟨m.1, hme, hfreq.mono fun n hn ↦ by dsimp only; rw [hn, hpm],
        hspec.2.mono fun n hn ↦ hmax (w n) hn⟩
    · rintro ⟨M, hMe, hMf, hMb⟩
      obtain ⟨n₀, hn₀_eq, hn₀_in⟩ := (hMf.and_eventually hspec.2).exists
      dsimp only at hn₀_eq
      refine ⟨(w n₀).2, hn₀_eq.symm ▸ hMe, ⟨w n₀, hn₀_in, rfl⟩, fun p hp ↦ ?_⟩
      have hfreq : ∃ᶠ n in atTop, w n = p := (mem_infOccFinset_iff w p).mp hp
      obtain ⟨n, hnp, hle⟩ := (hfreq.and_eventually hMb).exists
      dsimp only at hle
      rw [hnp] at hle
      exact hle.trans (le_of_eq hn₀_eq.symm)
  rw [hleft, hright]

/-- `twoDimToBuchiParityMuller G2 d₂` is well-formed and equivalent to `G2` whenever `G2` is a
well-formed 2-D parity game with `prio1 ∈ {1, 2}` and `prio2 ≤ d₂`. -/
theorem twoDimToBuchiParityMuller_spec {G2 : TwoDimParityGame} {d₂ : ℕ}
    (hG2 : G2.WellFormed)
    (h1 : ∀ e ∈ G2.edges, e.prio1 = 1 ∨ e.prio1 = 2)
    (h2 : ∀ e ∈ G2.edges, e.prio2 ≤ d₂) :
    (twoDimToBuchiParityMuller G2 d₂).WellFormed ∧
      ((twoDimToBuchiParityMuller G2 d₂).EveWins ↔ G2.EveWins) := by
  set M := twoDimToBuchiParityMuller G2 d₂
  let eCast : Fin G2.edges.length ≃ Fin M.edges.length := finCongr (List.length_map _).symm
  have hM_get : ∀ i : Fin G2.edges.length,
      M.edges[eCast i] =
        ((G2.edges[i]).src, (G2.edges[i]).dst,
          (if (G2.edges[i]).prio1 = 1 then (0 : Fin 2) else 1,
           ⟨min (G2.edges[i]).prio2 d₂, Nat.lt_succ_of_le (min_le_right _ _)⟩)) := fun i ↦ by
    change (G2.edges.map _)[i.1]'(by rw [List.length_map]; exact i.2) = _
    rw [List.getElem_map]; rfl
  have hM_get_symm : ∀ j : Fin M.edges.length,
      M.edges[j] =
        ((G2.edges[eCast.symm j]).src, (G2.edges[eCast.symm j]).dst,
          (if (G2.edges[eCast.symm j]).prio1 = 1 then (0 : Fin 2) else 1,
           ⟨min (G2.edges[eCast.symm j]).prio2 d₂, Nat.lt_succ_of_le (min_le_right _ _)⟩)) :=
    fun j ↦ by simpa using hM_get (eCast.symm j)
  have hwf : M.WellFormed := by
    refine ⟨hG2.1, hG2.2.1, ?_, ?_⟩
    · intro e he
      simp only [M, twoDimToBuchiParityMuller, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      have hw := hG2.2.2.1 e₀ he₀
      exact ⟨hw.1, hw.2.1, hw.2.2.1⟩
    · intro v hv
      obtain ⟨e₀, he₀, hsrc⟩ := hG2.2.2.2 v hv
      exact ⟨_, List.mem_map.mpr ⟨e₀, he₀, rfl⟩, hsrc⟩
  have hcol_iff : ∀ ρ : ℕ → Fin G2.edges.length,
      SatisfiesMuller M.cond (fun n ↦ (M.edges[eCast (ρ n)]).2.2) ↔ G2.EveWinsPlay ρ := by
    intro ρ
    rw [show M.cond = buchiParityMuller d₂ from rfl, satisfiesMuller_buchiParity_iff]
    have hp1 : (fun n ↦ if (M.edges[eCast (ρ n)]).2.2.1 = 0 then 1 else 2) =
        fun n ↦ (G2.edges[ρ n]).prio1 := by
      ext n
      rw [hM_get (ρ n)]
      dsimp only
      have hmem : G2.edges[ρ n] ∈ G2.edges := by
        rw [Fin.getElem_fin]; exact List.getElem_mem (ρ n).2
      rcases h1 _ hmem with h | h <;> rw [h] <;> simp
    have hp2 : (fun n ↦ (M.edges[eCast (ρ n)]).2.2.2.1) = fun n ↦ (G2.edges[ρ n]).prio2 := by
      ext n
      rw [hM_get (ρ n)]
      dsimp only
      have hmem : G2.edges[ρ n] ∈ G2.edges := by
        rw [Fin.getElem_fin]; exact List.getElem_mem (ρ n).2
      exact min_eq_left (h2 _ hmem)
    rw [hp1, hp2]; rfl
  have hlast_map : ∀ h : List (Fin G2.edges.length), M.lastVertex (h.map eCast) = G2.lastVertex h :=
    fun h ↦ by
      cases hgl : h.getLast? with
      | none =>
        have hgl' : (h.map eCast).getLast? = none := by rw [List.getLast?_map, hgl]; rfl
        rw [MullerGame.lastVertex_of_getLast?_eq_none hgl',
          TwoDimParityGame.lastVertex_of_getLast?_eq_none hgl]; rfl
      | some i =>
        have hgl' : (h.map eCast).getLast? = some (eCast i) := by rw [List.getLast?_map, hgl]; rfl
        rw [MullerGame.lastVertex_of_getLast?_eq_some hgl',
          TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl, hM_get i]
  have hhist_map : ∀ h : List (Fin G2.edges.length), M.IsHistory (h.map eCast) ↔ G2.IsHistory h :=
    fun h ↦ by
      rw [MullerGame.isHistory_iff, TwoDimParityGame.isHistory_iff]
      simp only [List.length_map, List.getElem_map]
      constructor <;> intro hh k hk
      · have h0 := hh k hk
        rw [hM_get] at h0
        cases k with
        | zero => exact h0
        | succ j => dsimp only at h0 ⊢; rw [hM_get] at h0; exact h0
      · have h0 := hh k hk
        rw [hM_get]
        cases k with
        | zero => exact h0
        | succ j => dsimp only at h0 ⊢; rw [hM_get]; exact h0
  refine ⟨hwf, ?_, ?_⟩
  · rintro ⟨σM, hσMv, hσMw⟩
    let σ : G2.Strategy := fun h ↦ eCast.symm (σM (h.map eCast))
    refine ⟨σ, ?_, ?_⟩
    · intro h hh ho
      have hv := hσMv (h.map eCast) ((hhist_map h).mpr hh) (by rwa [hlast_map h])
      rw [hM_get_symm, hlast_map h] at hv
      exact hv
    · intro ρ hρ hfol
      let ρM : ℕ → Fin M.edges.length := fun n ↦ eCast (ρ n)
      have hρM : M.IsPlay ρM := ⟨by rw [hM_get]; exact hρ.1,
        fun n ↦ by rw [hM_get, hM_get]; exact hρ.2 n⟩
      have hfolM : ∀ n, M.owner.getD (M.edges[ρM n]).1 false = true →
          ρM n = σM (List.ofFn fun i : Fin n ↦ ρM i.1) := by
        intro n ho
        rw [hM_get] at ho
        have hf := hfol n ho
        dsimp only [σ] at hf
        have hlist : (List.ofFn fun i : Fin n ↦ ρM i.1) =
            (List.ofFn fun i : Fin n ↦ ρ i.1).map eCast := by
          rw [List.map_ofFn]; rfl
        rw [hlist, show ρM n = eCast (ρ n) from rfl, hf, Equiv.apply_symm_apply]
      exact (hcol_iff ρ).mp (hσMw ρM hρM hfolM)
  · rintro ⟨σ, hσv, hσw⟩
    let σM : List (Fin M.edges.length) → Fin M.edges.length :=
      fun h ↦ eCast (σ (h.map eCast.symm))
    refine ⟨σM, ?_, ?_⟩
    · intro h hh ho
      have hmap_eq : (h.map eCast.symm).map eCast = h := by
        rw [List.map_map]; simp [Function.comp_def]
      have hh2 : G2.IsHistory (h.map eCast.symm) := (hhist_map _).mp (by rwa [hmap_eq])
      have hl2 : M.lastVertex h = G2.lastVertex (h.map eCast.symm) := by
        rw [← hlast_map, hmap_eq]
      have hv := hσv (h.map eCast.symm) hh2 (by rwa [← hl2])
      rw [hM_get, hl2]; exact hv
    · intro ρM hρM hfolM
      let ρ : ℕ → Fin G2.edges.length := fun n ↦ eCast.symm (ρM n)
      have hρ : G2.IsPlay ρ := ⟨by have h0 := hρM.1; rw [hM_get_symm] at h0; exact h0,
        fun n ↦ by have hn := hρM.2 n; rw [hM_get_symm, hM_get_symm] at hn; exact hn⟩
      have hfol : G2.FollowsEveStrategy σ ρ := by
        intro n ho
        have hoM : M.owner.getD (M.edges[ρM n]).1 false = true := by rw [hM_get_symm]; exact ho
        have hf := hfolM n hoM
        dsimp only [σM] at hf
        have hlist : (List.ofFn fun i : Fin n ↦ ρM i.1).map eCast.symm =
            List.ofFn fun i : Fin n ↦ ρ i.1 := by rw [List.map_ofFn]; rfl
        rw [hlist] at hf
        dsimp only [ρ]
        rw [hf, Equiv.symm_apply_apply]
      have hwin := (hcol_iff ρ).mpr (hσw ρ hρ hfol)
      have hseq : (fun n ↦ (M.edges[eCast (ρ n)]).2.2) = fun n ↦ (M.edges[ρM n]).2.2 := by
        ext n <;> simp [ρ]
      rwa [hseq] at hwin

/-! ### Explicit Polynomial-Time Parity Game Reduction (`lem:lastlemma`, §5) -/

/-- Unary-bounded wrapper around `buchiParityZielonkaStep` that truncates binary priority `c`
against unary cap `d₂` via `((List.range d₂).filter (fun k ↦ decide (k < c))).length`, so that
the step function is computable in polynomial time directly on unary `d₂, q` and binary `a, c`. -/
@[expose] def buchiParityZielonkaStepBounded (d₂ q a c : ℕ) : ℕ × ℕ :=
  let a_u := if decide (a = 1) then 1 else 2
  let c_u := ((List.range d₂).filter fun k ↦ decide (k < c)).length
  buchiParityZielonkaStep q a_u c_u

private theorem range_filter_lt_length {d c : ℕ} (hc : c ≤ d) :
    ((List.range d).filter fun k ↦ decide (k < c)).length = c := by
  have hsub : (List.range d).filter (fun k ↦ decide (k < c)) = List.range c := by
    induction d with
    | zero =>
      have hc0 : c = 0 := by omega
      subst hc0; rfl
    | succ d ih =>
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      by_cases hcd : c = d + 1
      · subst hcd
        have hall : (List.range d).filter (fun k ↦ decide (k < d + 1)) = List.range d := by
          rw [List.filter_eq_self]
          intro k hk; simp only [List.mem_range] at hk
          simp only [decide_eq_true_eq]; omega
        rw [hall]; simp [List.range_succ]
      · have hlt : ¬ (d < c) := by omega
        simp [hlt, ih (by omega)]
  rw [hsub, List.length_range]

/-- `buchiParityZielonkaStepBounded` agrees with `buchiParityZielonkaStep` whenever `a ∈ {1, 2}`
and `c ≤ d₂`. -/
theorem buchiParityZielonkaStepBounded_eq {d₂ q a c : ℕ}
    (ha : a = 1 ∨ a = 2) (hc : c ≤ d₂) :
    buchiParityZielonkaStepBounded d₂ q a c = buchiParityZielonkaStep q a c := by
  unfold buchiParityZielonkaStepBounded
  rw [range_filter_lt_length hc]
  rcases ha with rfl | rfl <;> rfl

/-- Explicit polynomial-time reduction from `HD-automaton containment` (`L(A) ⊆ L(B)` with `B`
history-deterministic) to `ParityGameWin` (§5, Lemma `lem:lastlemma`):
compresses priorities of `A` and `B`, converts `A` to a Büchi automaton `A₁`, forms `Sim(B₁, A₁)`,
and takes its product with the `((d₂ + 1) / 2 + 1)`-state Zielonka automaton
`buchiParityZielonkaStep`. -/
@[expose] def hdContainmentToParityGame (A B : ParityAutomaton) : ParityGame :=
  let A₁ := parityToBuchi (compressAutomatonPriorities A)
  let B₁ := compressAutomatonPriorities B
  let G2 := simToTwoDimParityGame B₁ A₁
  let d₂ := if decide (B₁.maxPrio = 0) then 1 else B₁.maxPrio
  let L := (d₂ + 1) / 2 + 1
  let N_A := (A₁.numStates + 1) * (B₁.numStates + 1)
  let N_E := N_A * B₁.alphabetSize
  { owner := List.replicate (N_A * L) false ++ List.replicate (N_E * L) true
    init := G2.init * L
    edges := (List.range L).flatMap fun q ↦
      G2.edges.map fun e ↦
        let r := buchiParityZielonkaStepBounded d₂ q e.prio1 e.prio2
        { src := e.src * L + q, dst := e.dst * L + r.1, prio := r.2 }
    maxPrio := d₂ }

private theorem flatMap_replicate_owner (N_A N_E L : ℕ) :
    ((List.range (List.replicate N_A false ++ List.replicate N_E true).length).flatMap fun v ↦
      List.replicate L ((List.replicate N_A false ++ List.replicate N_E true).getD v false)) =
      List.replicate (N_A * L) false ++ List.replicate (N_E * L) true := by
  apply List.ext_getElem
  · simp only [List.length_flatMap, List.length_append, List.length_replicate,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
    ring
  · intro i h1 h2
    have hlen1 : ((List.range (List.replicate N_A false ++ List.replicate N_E true).length).flatMap
        fun v ↦ List.replicate L
          ((List.replicate N_A false ++ List.replicate N_E true).getD v false)).length =
        (N_A + N_E) * L := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]
    have hLpos : 0 < L := by
      by_contra h0; have hL0 : L = 0 := by omega
      subst hL0; simp at h1
    have hi_lt : i < (N_A + N_E) * L := hlen1 ▸ h1
    have hv_lt : i / L < N_A + N_E := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)
    have hq_lt : i % L < L := Nat.mod_lt i hLpos
    have hget_prod := productMullerParityGame_owner
      (G := { owner := List.replicate N_A false ++ List.replicate N_E true, init := 0,
              edges := [], cond := buchiParityMuller 0 })
      (q₀ := 0) (v := i / L) (q := i % L)
      (by simp [hv_lt]) hq_lt (fun _ _ ↦ (0, 0)) 0 false
    have hdiv : i / L * L + i % L = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i L
    have hlhs_eq :
        ((List.range (List.replicate N_A false ++ List.replicate N_E true).length).flatMap
          fun v ↦ List.replicate L
            ((List.replicate N_A false ++ List.replicate N_E true).getD v false))[i]'h1 =
        (List.replicate N_A false ++ List.replicate N_E true).getD (i / L) false := by
      have hg := hget_prod
      rw [productMullerParityGame_owner_eq] at hg
      dsimp only at hg
      rw [hdiv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hg
      exact hg
    rw [hlhs_eq]
    by_cases hlt : i < N_A * L
    · have hv_na : i / L < N_A := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_append_left (by simp [hv_na]), List.getElem_replicate]
    · have hv_ge : N_A ≤ i / L := by
        by_contra hlt'; push Not at hlt'
        have : (i / L + 1) * L ≤ N_A * L := Nat.mul_le_mul_right L hlt'
        have := Nat.div_add_mod i L
        nlinarith
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_append_right (by simp; omega), List.getElem_replicate]

private theorem hdContainmentToParityGame_eq_product {A B : ParityAutomaton}
    (hA : A.WellFormed) (hB : B.WellFormed) :
    let A₁ := parityToBuchi (compressAutomatonPriorities A)
    let B₁ := compressAutomatonPriorities B
    let G2 := simToTwoDimParityGame B₁ A₁
    let d₂ := max B₁.maxPrio 1
    let L := (d₂ + 1) / 2 + 1
    hdContainmentToParityGame A B =
      productMullerParityGame (twoDimToBuchiParityMuller G2 d₂) L 0
        (fun q c ↦ buchiParityZielonkaStep q (if c.1 = 0 then 1 else 2) c.2.1) d₂ := by
  intro A₁ B₁ G2 d₂ L
  have hB₁wf : B₁.WellFormed := (compressAutomatonPriorities_spec hB).1
  have hA₁wf : A₁.WellFormed := parityToBuchi_wellFormed (compressAutomatonPriorities_spec hA).1
  have hA₁buchi : A₁.IsBuchi := fun t ht ↦ parityToBuchi_prio_mem _ t ht
  have hG2wf : G2.WellFormed := simToTwoDimParityGame_wellFormed hB₁wf hA₁wf
  have hprio1 : ∀ e ∈ G2.edges, e.prio1 = 1 ∨ e.prio1 = 2 :=
    simToTwoDimParityGame_buchi_prio1 hB₁wf hA₁wf hA₁buchi (by change 1 ≤ 1; decide)
  have hprio2 : ∀ e ∈ G2.edges, e.prio2 ≤ d₂ := fun e he ↦ by
    have hle := (hG2wf.2.2.1 e he).2.2.2.2
    rwa [simToTwoDimParityGame_maxPrio2] at hle
  have hd₂_eq : (if decide (B₁.maxPrio = 0) then 1 else B₁.maxPrio) = d₂ := by
    dsimp only [d₂]
    by_cases h0 : B₁.maxPrio = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  unfold hdContainmentToParityGame twoDimToBuchiParityMuller
  dsimp only
  rw [hd₂_eq]
  apply ParityGame.ext
  · rw [productMullerParityGame_owner_eq]
    exact (flatMap_replicate_owner ((A₁.numStates + 1) * (B₁.numStates + 1))
      ((A₁.numStates + 1) * (B₁.numStates + 1) * B₁.alphabetSize) L).symm
  · rw [productMullerParityGame_init]
    simp [G2, L, A₁, B₁]
  · rw [productMullerParityGame_edges_eq]
    refine List.flatMap_congr fun q _ ↦ ?_
    rw [List.map_map]
    refine List.map_congr_left fun e he ↦ ?_
    dsimp only [Function.comp_def]
    have hp1 := hprio1 e he
    have hp2 := hprio2 e he
    have hstep_eq : buchiParityZielonkaStepBounded d₂ q e.prio1 e.prio2 =
        buchiParityZielonkaStep q (if (if e.prio1 = 1 then (0 : Fin 2) else 1) = 0 then 1 else 2)
          (min e.prio2 d₂) := by
      rw [buchiParityZielonkaStepBounded_eq hp1 hp2, min_eq_left hp2]
      rcases hp1 with h | h <;> simp [h]
    rw [hstep_eq]
  · rw [productMullerParityGame_maxPrio]

/-- **Lemma `lem:lastlemma` (correctness and exact size bounds, §5):**
For every well-formed nondeterministic parity automaton `A` and well-formed history-deterministic
parity automaton `B` over the same alphabet, `hdContainmentToParityGame A B` is a well-formed
parity game with vertex count
`(A.numStates * (d₁' / 2 + 2) + 1) * (B.numStates + 1) * (B.alphabetSize + 1) * ((d₂' + 1) / 2 + 1)`
(where `d₁' = (compressAutomatonPriorities A).maxPrio` and
`d₂' = max (compressAutomatonPriorities B).maxPrio 1`), priority bound `d₂'`, and Eve wins iff
`LanguageSubset A B`. -/
theorem hdContainmentToParityGame_spec {A B : ParityAutomaton}
    (hA : A.WellFormed) (hB : B.WellFormed) (hα : A.alphabetSize = B.alphabetSize)
    (hHD : IsHistoryDeterministic B) :
    let G := hdContainmentToParityGame A B
    let d₁' := (compressAutomatonPriorities A).maxPrio
    let d₂' := max (compressAutomatonPriorities B).maxPrio 1
    G.WellFormed ∧
      G.numVertices =
        (A.numStates * (d₁' / 2 + 2) + 1) * (B.numStates + 1) * (B.alphabetSize + 1) *
          ((d₂' + 1) / 2 + 1) ∧
      G.maxPrio = d₂' ∧
      (G.EveWins ↔ LanguageSubset A B) := by
  set A₀ := compressAutomatonPriorities A
  set A₁ := parityToBuchi A₀
  set B₁ := compressAutomatonPriorities B
  set G2 := simToTwoDimParityGame B₁ A₁
  set d₂' := max B₁.maxPrio 1
  set L := (d₂' + 1) / 2 + 1
  have hA₀ := compressAutomatonPriorities_spec hA
  have hB₁ := compressAutomatonPriorities_spec hB
  have hA₁wf : A₁.WellFormed := parityToBuchi_wellFormed hA₀.1
  have hA₁buchi : A₁.IsBuchi := fun t ht ↦ parityToBuchi_prio_mem _ t ht
  have hG2wf : G2.WellFormed := simToTwoDimParityGame_wellFormed hB₁.1 hA₁wf
  have hprio1 : ∀ e ∈ G2.edges, e.prio1 = 1 ∨ e.prio1 = 2 :=
    simToTwoDimParityGame_buchi_prio1 hB₁.1 hA₁wf hA₁buchi (by change 1 ≤ 1; decide)
  have hprio2 : ∀ e ∈ G2.edges, e.prio2 ≤ d₂' := fun e he ↦ by
    have hle := (hG2wf.2.2.1 e he).2.2.2.2
    rwa [simToTwoDimParityGame_maxPrio2] at hle
  have hM := twoDimToBuchiParityMuller_spec hG2wf hprio1 hprio2
  have hprod := productMullerParityGame_equiv hM.1
    (n := L) (q₀ := 0) (maxP := d₂')
    (step := fun q c ↦ buchiParityZielonkaStep q (if c.1 = 0 then 1 else 2) c.2.1)
    (by omega) (by omega)
    (fun q hq c ↦ buchiParityZielonkaStep_bounds hq (Nat.le_of_lt_succ c.2.2))
    (fun w ↦ by
      change SatisfiesParity _ ↔ SatisfiesMuller (buchiParityMuller d₂') w
      rw [satisfiesMuller_buchiParity_iff]
      exact buchiParityZielonkaStep_accepts_iff d₂'
        (fun n ↦ (if (w n).1 = 0 then 1 else 2, (w n).2.1))
        (fun n ↦ by split_ifs <;> simp)
        (fun n ↦ Nat.le_of_lt_succ (w n).2.2))
  have hGeq := hdContainmentToParityGame_eq_product hA hB
  have hα₁ : B₁.alphabetSize = A₁.alphabetSize := by
    rw [parityToBuchi_alphabetSize, compressAutomatonPriorities_alphabetSize,
      compressAutomatonPriorities_alphabetSize, hα]
  have hlang_iff : LanguageSubset A₁ B₁ ↔ LanguageSubset A B := by
    have hαA : A₁.alphabetSize = A.alphabetSize := by
      rw [parityToBuchi_alphabetSize, compressAutomatonPriorities_alphabetSize]
    have hαB : B₁.alphabetSize = B.alphabetSize := compressAutomatonPriorities_alphabetSize B
    constructor
    · rintro ⟨_, hsub⟩
      refine ⟨hα, fun w hw ↦ ?_⟩
      have hw0 : (⟨fun n ↦ (w n).cast (compressAutomatonPriorities_alphabetSize A).symm⟩ :
          ωSequence (Fin A₀.alphabetSize)) ∈ A₀.language := (hA₀.2.1 w).mpr hw
      have hw1 : (⟨fun n ↦ (w n).cast (compressAutomatonPriorities_alphabetSize A).symm⟩ :
          ωSequence (Fin A₁.alphabetSize)) ∈ A₁.language := by
        rwa [parityToBuchi_language_eq hA₀.1]
      have hwB1 := hsub _ hw1
      have hcast : (⟨fun n ↦ ((⟨fun n ↦ (w n).cast
          (compressAutomatonPriorities_alphabetSize A).symm⟩ :
            ωSequence (Fin A₁.alphabetSize)) n).cast hα₁.symm⟩ :
          ωSequence (Fin B₁.alphabetSize)) =
          ⟨fun n ↦ ((⟨fun n ↦ (w n).cast hα⟩ : ωSequence (Fin B.alphabetSize)) n).cast
            hαB.symm⟩ := by ext n; rfl
      rw [hcast] at hwB1
      exact (hB₁.2.1 _).mp hwB1
    · rintro ⟨_, hsub⟩
      refine ⟨hα₁.symm, fun w hw ↦ ?_⟩
      rw [parityToBuchi_language_eq hA₀.1] at hw
      let wA : ωSequence (Fin A.alphabetSize) := ⟨fun n ↦ (w n).cast hαA⟩
      have hwA_eq : (⟨fun n ↦ (wA n).cast (compressAutomatonPriorities_alphabetSize A).symm⟩ :
          ωSequence (Fin A₀.alphabetSize)) = w := by ext n; rfl
      have hwA : wA ∈ A.language := (hA₀.2.1 wA).mp (hwA_eq.symm ▸ hw)
      have hwB := hsub wA hwA
      have hwB1 := (hB₁.2.1 _).mpr hwB
      have hwB_eq : (⟨fun n ↦ ((⟨fun n ↦ (wA n).cast hα⟩ : ωSequence (Fin B.alphabetSize)) n).cast
          hαB.symm⟩ : ωSequence (Fin B₁.alphabetSize)) =
          ⟨fun n ↦ (w n).cast hα₁.symm⟩ := by ext n; rfl
      exact hwB_eq ▸ hwB1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hGeq]; exact hprod.2.1
  · change (hdContainmentToParityGame A B).owner.length = _
    rw [hGeq, hprod.1]
    change G2.numVertices * L = _
    rw [simToTwoDimParityGame_numVertices, parityToBuchi_numStates,
      compressAutomatonPriorities_numStates, compressAutomatonPriorities_numStates,
      compressAutomatonPriorities_alphabetSize]
  · rw [hGeq]; rfl
  · rw [hGeq, ← hprod.2.2, hM.2, simToTwoDimParityGame_eveWins_iff hB₁.1 hA₁wf hα₁,
      simulates_iff_languageSubset_of_hd hα₁ (hB₁.2.2.mpr hHD), hlang_iff]

private theorem poly_buchiParityZielonkaStep_fst :
    ComputableInPolyTime
      (fun t : ℕ × ℕ × ℕ ↦ (buchiParityZielonkaStep t.1 t.2.1 t.2.2).1)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  let encU3 := encPair encUnary (encPair encUnary encUnary)
  have hq3 := ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)
  have ha3 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).fst'
  have hc3 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).snd'
  have hcmod2 : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ ↦ decide (t.2.2 % 2 = 0)) encU3 encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_mod' hc3 (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 0)
  have hcdiv2p1 : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ ↦ t.2.2 / 2 + 1) encU3 encUnary :=
    ComputableInPolyTime.unary_add' ((ComputableInPolyTime.unary_div_const 2).comp hc3)
      (ComputableInPolyTime.const 1)
  have h2qm1p1 : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ ↦ 2 * (t.1 - 1) + 1) encU3 encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_sub' hq3 (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 1)
  have hbr := ComputableInPolyTime.ite' hcmod2 (ComputableInPolyTime.const 0) hcdiv2p1
  have hite := ComputableInPolyTime.ite'
    (ComputableInPolyTime.decide_eq' hq3 (ComputableInPolyTime.const 0)) hbr
    (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc3 h2qm1p1)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.decide_eq' ha3 (ComputableInPolyTime.const 1))
        hq3 (ComputableInPolyTime.const 0)) hbr)
  convert hite using 1
  funext ⟨q, a, c⟩
  dsimp only
  by_cases hq : q = 0
  · subst hq; by_cases hc : c % 2 = 0 <;> simp [hc]
  · by_cases hle : c ≤ 2 * (q - 1) + 1
    · rw [buchiParityZielonkaStep_pos_le (by omega) hle]
      by_cases ha : a = 1 <;> simp [hq, hle, ha]
    · rw [buchiParityZielonkaStep_pos_gt (by omega) (by omega)]
      by_cases hc : c % 2 = 0 <;> simp [hq, hle, hc]

private theorem poly_buchiParityZielonkaStep_snd :
    ComputableInPolyTime
      (fun t : ℕ × ℕ × ℕ ↦ (buchiParityZielonkaStep t.1 t.2.1 t.2.2).2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  let encU3 := encPair encUnary (encPair encUnary encUnary)
  have hq3 := ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)
  have ha3 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).fst'
  have hc3 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).snd'
  have h2qm1 : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ ↦ 2 * (t.1 - 1)) encU3 encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_sub' hq3 (ComputableInPolyTime.const 1))
  have h2qm1p1 : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ ↦ 2 * (t.1 - 1) + 1) encU3 encUnary :=
    ComputableInPolyTime.unary_add' h2qm1 (ComputableInPolyTime.const 1)
  have hite := ComputableInPolyTime.ite'
    (ComputableInPolyTime.decide_eq' hq3 (ComputableInPolyTime.const 0)) hc3
    (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc3 h2qm1p1)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.decide_eq' ha3 (ComputableInPolyTime.const 1))
        h2qm1 h2qm1p1) hc3)
  convert hite using 1
  funext ⟨q, a, c⟩
  dsimp only
  by_cases hq : q = 0
  · subst hq; by_cases hc : c % 2 = 0 <;> simp [hc]
  · by_cases hle : c ≤ 2 * (q - 1) + 1
    · rw [buchiParityZielonkaStep_pos_le (by omega) hle]
      by_cases ha : a = 1 <;> simp [hq, hle, ha]
    · rw [buchiParityZielonkaStep_pos_gt (by omega) (by omega)]
      by_cases hc : c % 2 = 0 <;> simp [hq, hle, hc]

private theorem poly_hdContainment_d2_unary :
    ComputableInPolyTime
      (fun x : SimInstance ↦
        if decide ((compressAutomatonPriorities x.sim).maxPrio = 0) then 1
        else (compressAutomatonPriorities x.sim).maxPrio)
      encSimInstance encUnary := by
  have hB1max_u := computableInPolyTime_compressAutomatonPriorities_maxPrio_unary.comp
    (computableInPolyTime_simInstance_sim ComputableInPolyTime.id')
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.decide_eq' hB1max_u (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 1) hB1max_u

private theorem poly_hdContainment_L :
    ComputableInPolyTime
      (fun x : SimInstance ↦
        ((if decide ((compressAutomatonPriorities x.sim).maxPrio = 0) then 1
          else (compressAutomatonPriorities x.sim).maxPrio) + 1) / 2 + 1)
      encSimInstance encUnary :=
  ComputableInPolyTime.unary_add'
    ((ComputableInPolyTime.unary_div_const 2).comp
      (ComputableInPolyTime.unary_add' poly_hdContainment_d2_unary (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.const 1)

private theorem poly_hdContainment_G2 :
    ComputableInPolyTime
      (fun x : SimInstance ↦
        simToTwoDimParityGame (compressAutomatonPriorities x.sim)
          (parityToBuchi (compressAutomatonPriorities x.target)))
      encSimInstance encTwoDimParityGame := by
  have hpair := computableInPolyTime_simInstance_mk
    (computableInPolyTime_compressAutomatonPriorities.comp
      (computableInPolyTime_simInstance_sim ComputableInPolyTime.id'))
    (computableInPolyTime_parityToBuchi_compressed.comp
      (computableInPolyTime_simInstance_target ComputableInPolyTime.id'))
  have h := computableInPolyTime_simToTwoDimParityGame.comp hpair
  convert h using 1
  funext x
  rfl

private theorem poly_hdContainment_edges :
    ComputableInPolyTime (fun x : SimInstance ↦
      (hdContainmentToParityGame x.target x.sim).edges)
      encSimInstance (encList encParityEdge) := by
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp poly_hdContainment_L) ?_
  let encXq := encPair encSimInstance encUnary
  have hX := ComputableInPolyTime.fst encSimInstance encUnary
  have hq := ComputableInPolyTime.snd encSimInstance encUnary
  refine ComputableInPolyTime.mapWithInput
    ((computableInPolyTime_twoDimParityGame_edges poly_hdContainment_G2).comp hX) ?_
  let encXqe := encPair encXq encTwoDimEdge
  have h1 := ComputableInPolyTime.fst encXq encTwoDimEdge
  have he := ComputableInPolyTime.snd encXq encTwoDimEdge
  have hX' := hX.comp h1
  have hq' := hq.comp h1
  have hL' := poly_hdContainment_L.comp hX'
  have hd2' := poly_hdContainment_d2_unary.comp hX'
  have hau : ComputableInPolyTime (fun p : (SimInstance × ℕ) × TwoDimEdge ↦
      if decide (p.2.prio1 = 1) then 1 else 2) encXqe encUnary :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' (computableInPolyTime_twoDimEdge_prio1 he)
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have hcu : ComputableInPolyTime (fun p : (SimInstance × ℕ) × TwoDimEdge ↦
      ((List.range (if decide ((compressAutomatonPriorities p.1.1.sim).maxPrio = 0) then 1
        else (compressAutomatonPriorities p.1.1.sim).maxPrio)).filter
          fun k ↦ decide (k < p.2.prio2)).length) encXqe encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.filterWithInput
        (test := fun (p : (SimInstance × ℕ) × TwoDimEdge) (k : ℕ) ↦ decide (k < p.2.prio2))
        (ComputableInPolyTime.range.comp hd2')
        (ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd encXqe encUnary))
          (computableInPolyTime_twoDimEdge_prio2
            (he.comp (ComputableInPolyTime.fst encXqe encUnary)))))
  have hargs := hq'.prod (hau.prod hcu)
  exact computableInPolyTime_parityEdge_mk
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (computableInPolyTime_twoDimEdge_src he) hL') hq')
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (computableInPolyTime_twoDimEdge_dst he) hL')
      (poly_buchiParityZielonkaStep_fst.comp hargs))
    (ComputableInPolyTime.unary_to_binary.comp (poly_buchiParityZielonkaStep_snd.comp hargs))

/-- The explicit reduction `hdContainmentToParityGame` is computable in polynomial time. -/
theorem computableInPolyTime_hdContainmentToParityGame :
    ComputableInPolyTime (fun x : SimInstance ↦ hdContainmentToParityGame x.target x.sim)
      encSimInstance encParityGame := by
  have hA₁ := computableInPolyTime_parityToBuchi_compressed.comp
    (computableInPolyTime_simInstance_target ComputableInPolyTime.id')
  have hB₁ := computableInPolyTime_compressAutomatonPriorities.comp
    (computableInPolyTime_simInstance_sim ComputableInPolyTime.id')
  have hNA := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_add' (computableInPolyTime_parityAutomaton_numStates hA₁)
      (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.unary_add' (computableInPolyTime_parityAutomaton_numStates hB₁)
      (ComputableInPolyTime.const 1))
  have hNE := ComputableInPolyTime.unary_mul' hNA
    (computableInPolyTime_parityAutomaton_alphabetSize hB₁)
  have hrepT : ComputableInPolyTime (fun n : ℕ ↦ List.replicate n true) encUnary encBits :=
    ComputableInPolyTime.of_eq fun n ↦ by simp [encUnary_apply, encBits_apply]
  have howner : ComputableInPolyTime (fun x : SimInstance ↦
      (hdContainmentToParityGame x.target x.sim).owner) encSimInstance encBits :=
    ComputableInPolyTime.bitsAppend
      (computableInPolyTime_replicateFalse.comp
        (ComputableInPolyTime.unary_mul' hNA poly_hdContainment_L))
      (hrepT.comp (ComputableInPolyTime.unary_mul' hNE poly_hdContainment_L))
  have hinit : ComputableInPolyTime (fun x : SimInstance ↦
      (hdContainmentToParityGame x.target x.sim).init) encSimInstance encUnary :=
    ComputableInPolyTime.unary_mul'
      (computableInPolyTime_twoDimParityGame_init poly_hdContainment_G2) poly_hdContainment_L
  exact computableInPolyTime_parityGame_mk howner hinit poly_hdContainment_edges
    (ComputableInPolyTime.unary_to_binary.comp poly_hdContainment_d2_unary)

/-! ### Complexity Upper Bounds (§5: `lem:lastlemma`, `cor:fixed-parity-index-inc-in-polytime`,
`[Sch20]`, `thm:inclusion-theorem`) -/

/-- **Lemma `lem:lastlemma` (§5):** `HD-automaton containment` reduces in polynomial time to
`ParityGameWin`. -/
theorem hdContainment_polyTimeReducible_parityGameWin :
    PolyTimeReducible encHDContainmentInstance encParityGame HDContainment ParityGameWin := by
  refine ⟨fun x ↦ hdContainmentToParityGame x.1.target x.1.sim, ?_, ?_⟩
  · exact computableInPolyTime_hdContainmentToParityGame.comp
      (ComputableInPolyTime.of_eq fun _ ↦ rfl)
  · intro x
    have hsp := hdContainmentToParityGame_spec x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
    simp only [mem_hdContainment_iff, mem_parityGameWin_iff]
    exact ⟨fun h ↦ ⟨hsp.1, hsp.2.2.2.mpr h⟩, fun h ↦ hsp.2.2.2.mp h.2⟩

/-- Fixed-parity-index `HD-automaton containment` reduces in polynomial time to fixed-priority
parity game solving (`FixedPriorityParityGameWin (max d 1)`). -/
theorem fixedIndexHDContainment_polyTimeReducible (d : ℕ) :
    PolyTimeReducible (encFixedIndexHDContainmentInstance d)
      (encFixedPriorityParityGame (max d 1))
      (FixedIndexHDContainment d) (FixedPriorityParityGameWin (max d 1)) := by
  let f : FixedIndexHDContainmentInstance d → FixedPriorityParityGame (max d 1) := fun x ↦
    ⟨hdContainmentToParityGame x.1.1.target x.1.1.sim, by
      have hsp := hdContainmentToParityGame_spec x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2
      rw [hsp.2.2.1]
      have hle := (compressAutomatonPriorities_maxPrio_le x.1.1.sim).trans
        ((min_le_left _ _).trans x.2.2)
      exact max_le_max_right 1 hle⟩
  refine ⟨f, ?_, ?_⟩
  · have hcomp : ComputableInPolyTime (fun x : FixedIndexHDContainmentInstance d ↦
        hdContainmentToParityGame x.1.1.target x.1.1.sim)
        (encFixedIndexHDContainmentInstance d) encParityGame :=
      computableInPolyTime_hdContainmentToParityGame.comp (ComputableInPolyTime.of_eq fun _ ↦ rfl)
    exact hcomp.of_enc_eq fun _ ↦ rfl
  · intro x
    have hsp := hdContainmentToParityGame_spec x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2
    simp only [mem_fixedIndexHDContainment_iff, mem_fixedPriorityParityGameWin_iff,
      mem_parityGameWin_iff, f]
    exact ⟨fun h ↦ ⟨hsp.1, hsp.2.2.2.mpr h⟩, fun h ↦ hsp.2.2.2.mp h.2⟩

/-- **Corollary `cor:fixed-parity-index-inc-in-polytime` (§5):**
For every fixed parity index bound `d`, checking language containment `L(A) ⊆ L(B)` of a
nondeterministic parity automaton `A` in a history-deterministic parity automaton `B` (both with
priorities in `[0, d]`) lies in `P`. -/
theorem fixedIndexHDContainment_mem_P (d : ℕ) :
    FixedIndexHDContainment d ∈ P (encFixedIndexHDContainmentInstance d) :=
  (fixedIndexHDContainment_polyTimeReducible d).mem_P (fixedPriorityParityGameWin_mem_P (max d 1))

/-- **`HD-automaton containment` lies in `NP` (§5, `[Sch20]`):**
Immediate from Lemma `lem:inclusion-to-sim` and `Simulation ∈ NP`. -/
theorem hdContainment_mem_NP : HDContainment ∈ NP encHDContainmentInstance := by
  have hred : PolyTimeReducible encHDContainmentInstance encSimInstance
      HDContainment Simulation :=
    ⟨fun x ↦ x.1, ComputableInPolyTime.of_eq fun _ ↦ rfl, fun x ↦ by
      simp only [mem_hdContainment_iff, mem_simulation_iff]
      have hiff := simulates_iff_languageSubset_of_hd x.2.2.2.1.symm x.2.2.2.2
      exact ⟨fun h ↦ ⟨x.2.2.1, x.2.1, x.2.2.2.1.symm, hiff.mpr h⟩,
        fun h ↦ hiff.mp h.2.2.2⟩⟩
  exact hred.mem_NP simulation_mem_NP

private theorem encHDContainmentInstance_length_pos (x : HDContainmentInstance) :
    1 ≤ (encHDContainmentInstance x).length := by
  have hpos : 0 < x.1.sim.numStates := x.2.2.1.1
  have h1 := numStates_le_length_encParityAutomaton x.1.sim
  have h2 := length_encParityAutomaton_sim_le_encHDContainmentInstance x
  omega

private theorem encHDContainmentInstance_sim_trans_le (x : HDContainmentInstance) :
    x.1.sim.trans.length ≤ (encHDContainmentInstance x).length :=
  (trans_length_le_length_encParityAutomaton x.1.sim).trans
    (length_encParityAutomaton_sim_le_encHDContainmentInstance x)

/-- **Theorem `thm:inclusion-theorem` (parametric quasi-polynomial time & polynomial space, §5):**
There exist absolute constants `C, K ≥ 1` and a multi-tape Turing machine deciding `HDContainment`
on every instance `x = (A, B)` (of encoding length `N = (encHDContainmentInstance x).length`) within
parametric quasi-polynomial time
`C * (N + 1) ^ (K * (Nat.log 2 (min x.1.sim.maxPrio (2 * x.1.sim.trans.length) + 2) + 1))`
and polynomial space `C * (N + 1) ^ K`. -/
theorem hdContainment_decidableIn_qpoly_time_and_poly_space :
    ∃ C K : ℕ, 1 ≤ C ∧ 1 ≤ K ∧
      DecidableInTimeAndSpace HDContainment encHDContainmentInstance
        (fun x ↦ C * ((encHDContainmentInstance x).length + 1) ^
          (K * (Nat.log 2 (min x.1.sim.maxPrio (2 * x.1.sim.trans.length) + 2) + 1)))
        (fun x ↦ C * ((encHDContainmentInstance x).length + 1) ^ K) := by
  let f : HDContainmentInstance → ParityGame := fun x ↦
    hdContainmentToParityGame x.1.target x.1.sim
  have hf_poly : ComputableInPolyTime f encHDContainmentInstance encParityGame :=
    computableInPolyTime_hdContainmentToParityGame.comp (ComputableInPolyTime.of_eq fun _ ↦ rfl)
  obtain ⟨tf, sf, htf_poly, hsf_poly, hf_ts⟩ := hf_poly
  obtain ⟨Ct, dt, htf_le⟩ := Cslib.polynomiallyBounded_iff_le.mp htf_poly
  obtain ⟨Cs, ds, hsf_le⟩ := Cslib.polynomiallyBounded_iff_le.mp hsf_poly
  set Cf := max (max Ct Cs) 1
  set df := max (max dt ds) 1
  have htf_b : ∀ x, tf (encHDContainmentInstance x).length ≤
      Cf * ((encHDContainmentInstance x).length + 1) ^ df := fun x ↦
    (htf_le _).trans (Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hsf_b : ∀ x, sf (encHDContainmentInstance x).length ≤
      Cf * ((encHDContainmentInstance x).length + 1) ^ df := fun x ↦
    (hsf_le _).trans (Nat.mul_le_mul (le_trans (le_max_right _ _) (le_max_left _ _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))))
  have hf : ComputableInTimeAndSpace f encHDContainmentInstance encParityGame
      (fun x ↦ Cf * ((encHDContainmentInstance x).length + 1) ^ df)
      (fun x ↦ Cf * ((encHDContainmentInstance x).length + 1) ^ df) :=
    hf_ts.mono htf_b hsf_b
  obtain ⟨Cg, Kg, hCg1, hKg1, hdecG⟩ := parityGameWin_decidableIn_qpoly_time_and_poly_space
  obtain ⟨g, hg, hg_iff⟩ := decidableInTimeAndSpace_iff.mp hdecG
  obtain ⟨c0, hcomp⟩ := hf.comp_space hg
  set c := max c0 1
  set E := Cf + 1 + df
  -- Bound the space factor `S(x)` polynomially in `N + 1`.
  set Ks := E * Kg + df + 1
  set Cs_tot := 2 * Cf + Cg + 3
  have hM_le : ∀ x, (encParityGame (f x)).length + 1 ≤
      ((encHDContainmentInstance x).length + 1) ^ E := by
    intro x
    set N := (encHDContainmentInstance x).length
    have hN1 : 1 ≤ N := encHDContainmentInstance_length_pos x
    have hM0 : (encParityGame (f x)).length ≤ Cf * (N + 1) ^ df := hf.length_le x
    have hCf_pow : Cf + 1 ≤ (N + 1) ^ (Cf + 1) :=
      (Nat.lt_two_pow_self (n := Cf + 1)).le.trans (Nat.pow_le_pow_left (by omega) _)
    calc (encParityGame (f x)).length + 1
        ≤ Cf * (N + 1) ^ df + 1 := Nat.add_le_add_right hM0 1
      _ ≤ (Cf + 1) * (N + 1) ^ df := by
          have : 1 ≤ (N + 1) ^ df := Nat.one_le_pow _ _ (Nat.succ_pos N)
          rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ (N + 1) ^ (Cf + 1) * (N + 1) ^ df := Nat.mul_le_mul_right _ hCf_pow
      _ = (N + 1) ^ E := (pow_add _ _ _).symm
  have hS_le : ∀ x,
      Cf * ((encHDContainmentInstance x).length + 1) ^ df +
        Cg * ((encParityGame (f x)).length + 1) ^ Kg +
        (encNat ((encHDContainmentInstance x).length + 1)).length +
        (encNat ((encParityGame (f x)).length + 1)).length + 1 ≤
      Cs_tot * ((encHDContainmentInstance x).length + 1) ^ Ks := by
    intro x
    set N := (encHDContainmentInstance x).length
    set M := (encParityGame (f x)).length
    have h1 : Cf * (N + 1) ^ df ≤ Cf * (N + 1) ^ Ks :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos N) (by dsimp only [Ks]; omega))
    have h2 : Cg * (M + 1) ^ Kg ≤ Cg * (N + 1) ^ Ks := by
      have hm1 : (M + 1) ^ Kg ≤ (N + 1) ^ (E * Kg) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (hM_le x) Kg
      exact Nat.mul_le_mul_left _ (hm1.trans
        (Nat.pow_le_pow_right (Nat.succ_pos N) (by dsimp only [Ks]; omega)))
    have h3 : (encNat (N + 1)).length ≤ (N + 1) ^ Ks :=
      (length_encNat_le_self _).trans
        (Nat.le_self_pow (by dsimp only [Ks]; omega) (N + 1))
    have h4 : (encNat (M + 1)).length ≤ (Cf + 1) * (N + 1) ^ Ks := by
      have hm0 : M ≤ Cf * (N + 1) ^ df := hf.length_le x
      have h1df : 1 ≤ (N + 1) ^ df := Nat.one_le_pow _ _ (Nat.succ_pos N)
      have hm1 : M + 1 ≤ (Cf + 1) * (N + 1) ^ df := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact (length_encNat_le_self _).trans (hm1.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos N) (by dsimp only [Ks]; omega))))
    have h5 : 1 ≤ (N + 1) ^ Ks := Nat.one_le_pow _ _ (Nat.succ_pos N)
    have htot : Cf * (N + 1) ^ Ks + Cg * (N + 1) ^ Ks + (N + 1) ^ Ks +
        (Cf + 1) * (N + 1) ^ Ks + (N + 1) ^ Ks = Cs_tot * (N + 1) ^ Ks := by
      dsimp only [Cs_tot]; ring
    linarith
  have hlog_le : ∀ x,
      Nat.log 2 (min (f x).maxPrio (2 * (f x).edges.length) + 2) + 1 ≤
        2 * (Nat.log 2 (min x.1.sim.maxPrio (2 * x.1.sim.trans.length) + 2) + 1) := by
    intro x
    set d_sim := min x.1.sim.maxPrio (2 * x.1.sim.trans.length)
    have hsp := hdContainmentToParityGame_spec x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
    have hmp : (f x).maxPrio ≤ d_sim + 1 := by
      change (hdContainmentToParityGame x.1.target x.1.sim).maxPrio ≤ d_sim + 1
      rw [hsp.2.2.1]
      have hc := compressAutomatonPriorities_maxPrio_le x.1.sim
      omega
    have hmin_le : min (f x).maxPrio (2 * (f x).edges.length) + 2 ≤ (d_sim + 2) * 2 := by
      have : min (f x).maxPrio (2 * (f x).edges.length) ≤ (f x).maxPrio := min_le_left _ _
      omega
    have hlg : Nat.log 2 (min (f x).maxPrio (2 * (f x).edges.length) + 2) ≤
        Nat.log 2 (d_sim + 2) + 1 := by
      have h1 := Nat.log_mono_right (b := 2) hmin_le
      have h2 : Nat.log 2 ((d_sim + 2) * 2) = Nat.log 2 (d_sim + 2) + 1 :=
        Nat.log_mul_base (by decide) (by omega)
      omega
    omega
  set C := c * (Cg + 1) * (Cf + 1) * Cs_tot ^ 3
  set K := 2 * E * Kg + df + 2 + 3 * Ks
  have hCs1 : 1 ≤ Cs_tot := by dsimp only [Cs_tot]; omega
  have hC1 : 1 ≤ C := by
    have : 1 ≤ Cs_tot ^ 3 := Nat.one_le_pow _ _ hCs1
    have hc1 : 1 ≤ c := le_max_right _ _
    have : 1 ≤ c * (Cg + 1) := Nat.mul_pos hc1 (by omega)
    have : 1 ≤ c * (Cg + 1) * (Cf + 1) := Nat.mul_pos this (by omega)
    exact Nat.mul_pos this (by omega)
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  refine ⟨C, K, hC1, hK1, decidableInTimeAndSpace_iff.mpr ⟨g ∘ f, ?_, ?_⟩⟩
  · refine hcomp.mono (fun x ↦ ?_) (fun x ↦ ?_)
    · set N := (encHDContainmentInstance x).length
      set M := (encParityGame (f x)).length
      set lgG := Nat.log 2 (min (f x).maxPrio (2 * (f x).edges.length) + 2)
      set lgB := Nat.log 2 (min x.1.sim.maxPrio (2 * x.1.sim.trans.length) + 2)
      have htg : Cg * (M + 1) ^ (Kg * (lgG + 1)) + 1 ≤
          (Cg + 1) * (N + 1) ^ (2 * E * Kg * (lgB + 1)) := by
        have h1 : (M + 1) ^ (Kg * (lgG + 1)) ≤ (N + 1) ^ (E * (Kg * (lgG + 1))) :=
          calc (M + 1) ^ (Kg * (lgG + 1))
              ≤ ((N + 1) ^ E) ^ (Kg * (lgG + 1)) := Nat.pow_le_pow_left (hM_le x) _
            _ = (N + 1) ^ (E * (Kg * (lgG + 1))) := (pow_mul _ _ _).symm
        have h2 : E * (Kg * (lgG + 1)) ≤ 2 * E * Kg * (lgB + 1) := by
          have hl := hlog_le x
          calc E * (Kg * (lgG + 1))
              ≤ E * (Kg * (2 * (lgB + 1))) :=
                Nat.mul_le_mul_left E (Nat.mul_le_mul_left Kg hl)
            _ = 2 * E * Kg * (lgB + 1) := by ring
        have h3 : (M + 1) ^ (Kg * (lgG + 1)) ≤ (N + 1) ^ (2 * E * Kg * (lgB + 1)) :=
          h1.trans (Nat.pow_le_pow_right (Nat.succ_pos N) h2)
        have h4 : 1 ≤ (N + 1) ^ (2 * E * Kg * (lgB + 1)) :=
          Nat.one_le_pow _ _ (Nat.succ_pos N)
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left Cg h3) h4
      have htf1 : Cf * (N + 1) ^ df + 1 ≤ (Cf + 1) * (N + 1) ^ df := by
        have : 1 ≤ (N + 1) ^ df := Nat.one_le_pow _ _ (Nat.succ_pos N)
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hS3 : (Cf * (N + 1) ^ df + Cg * (M + 1) ^ Kg +
            (encNat (N + 1)).length + (encNat (M + 1)).length + 1) ^ 3 ≤
          Cs_tot ^ 3 * (N + 1) ^ (3 * Ks) := by
        calc _ ≤ (Cs_tot * (N + 1) ^ Ks) ^ 3 := Nat.pow_le_pow_left (hS_le x) 3
          _ = Cs_tot ^ 3 * ((N + 1) ^ Ks) ^ 3 := mul_pow _ _ 3
          _ = Cs_tot ^ 3 * (N + 1) ^ (3 * Ks) := by rw [← pow_mul, Nat.mul_comm Ks 3]
      have hprod : c0 * ((Cg * (M + 1) ^ (Kg * (lgG + 1)) + 1) * (Cf * (N + 1) ^ df + 1) *
            (N + 1) ^ 2 * (Cf * (N + 1) ^ df + Cg * (M + 1) ^ Kg + (encNat (N + 1)).length +
              (encNat (M + 1)).length + 1) ^ 3) ≤
          C * (N + 1) ^ (2 * E * Kg * (lgB + 1) + df + 2 + 3 * Ks) := by
        have hc0 : c0 ≤ c := le_max_left _ _
        have hstep := Nat.mul_le_mul hc0 (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul htg htf1) (le_refl ((N + 1) ^ 2))) hS3)
        refine hstep.trans (le_of_eq ?_)
        dsimp only [C]
        rw [pow_add, pow_add, pow_add]
        ring
      have hexp : 2 * E * Kg * (lgB + 1) + df + 2 + 3 * Ks ≤ K * (lgB + 1) := by
        have hKeq : K * (lgB + 1) =
            2 * E * Kg * (lgB + 1) + (df + 2 + 3 * Ks) * (lgB + 1) := by dsimp only [K]; ring
        have hge : df + 2 + 3 * Ks ≤ (df + 2 + 3 * Ks) * (lgB + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos lgB)
        omega
      exact hprod.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos N) hexp))
    · set N := (encHDContainmentInstance x).length
      have hc0 : c0 ≤ c := le_max_left _ _
      have hcs : c * Cs_tot ≤ C := by
        have h1 : 1 ≤ (Cg + 1) * (Cf + 1) := by nlinarith
        have h2 : Cs_tot ≤ Cs_tot ^ 3 := Nat.le_self_pow (by decide) Cs_tot
        have h3 : Cs_tot ≤ (Cg + 1) * (Cf + 1) * Cs_tot ^ 3 :=
          h2.trans (Nat.le_mul_of_pos_left _ h1)
        calc c * Cs_tot ≤ c * ((Cg + 1) * (Cf + 1) * Cs_tot ^ 3) := Nat.mul_le_mul_left c h3
          _ = C := by dsimp only [C]; ring
      have hks : Ks ≤ K := by dsimp only [K]; omega
      calc c0 * (Cf * (N + 1) ^ df + Cg * ((encParityGame (f x)).length + 1) ^ Kg +
              (encNat (N + 1)).length + (encNat ((encParityGame (f x)).length + 1)).length + 1)
          ≤ c * (Cs_tot * (N + 1) ^ Ks) := Nat.mul_le_mul hc0 (hS_le x)
        _ = (c * Cs_tot) * (N + 1) ^ Ks := (Nat.mul_assoc _ _ _).symm
        _ ≤ C * (N + 1) ^ K := Nat.mul_le_mul hcs (Nat.pow_le_pow_right (Nat.succ_pos N) hks)
  · intro x
    have hsp := hdContainmentToParityGame_spec x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
    rw [Function.comp_apply, ← hg_iff (f x)]
    simp only [mem_hdContainment_iff, mem_parityGameWin_iff]
    exact ⟨fun h ↦ ⟨hsp.1, hsp.2.2.2.mpr h⟩, fun h ↦ hsp.2.2.2.mp h.2⟩

/-- **Theorem `thm:inclusion-theorem` (`DTIME` membership, §5):**
`HDContainment` belongs to quasi-polynomial deterministic time
`DTIME encHDContainmentInstance (fun n ↦ (n + 1) ^ (K * (Nat.log 2 (n + 2) + 1)))`. -/
theorem hdContainment_mem_DTIME_qpoly :
    ∃ K : ℕ, 1 ≤ K ∧
      HDContainment ∈ DTIME encHDContainmentInstance
        (fun n ↦ (n + 1) ^ (K * (Nat.log 2 (n + 2) + 1))) := by
  obtain ⟨C, K, _, hK1, hdec⟩ := hdContainment_decidableIn_qpoly_time_and_poly_space
  refine ⟨2 * K, by omega, C, 0, fun n ↦ C * (n + 1) ^ K, ?_⟩
  refine hdec.mono (fun x ↦ ?_) (fun _ ↦ le_rfl)
  set N := (encHDContainmentInstance x).length
  have hm_le : x.1.sim.trans.length ≤ N := encHDContainmentInstance_sim_trans_le x
  have hdeff : min x.1.sim.maxPrio (2 * x.1.sim.trans.length) + 2 ≤ (N + 2) * 2 := by
    have : min x.1.sim.maxPrio (2 * x.1.sim.trans.length) ≤ 2 * x.1.sim.trans.length :=
      min_le_right _ _
    omega
  have hlog : Nat.log 2 (min x.1.sim.maxPrio (2 * x.1.sim.trans.length) + 2) ≤
      Nat.log 2 (N + 2) + 1 := by
    have h1 := Nat.log_mono_right (b := 2) hdeff
    have h2 : Nat.log 2 ((N + 2) * 2) = Nat.log 2 (N + 2) + 1 :=
      Nat.log_mul_base (by decide) (by omega)
    omega
  have hexp : K * (Nat.log 2 (min x.1.sim.maxPrio (2 * x.1.sim.trans.length) + 2) + 1) ≤
      (2 * K) * (Nat.log 2 (N + 2) + 1) := by nlinarith
  rw [Nat.add_zero]
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos N) hexp)

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

private def witnessParityGameWin : ParityGame where
  owner := [false, true]
  init := 0
  edges := [⟨0, 1, 2⟩, ⟨1, 0, 2⟩]
  maxPrio := 2

private def witnessParityGameLose : ParityGame where
  owner := [false, true]
  init := 0
  edges := [⟨0, 1, 1⟩, ⟨1, 0, 1⟩]
  maxPrio := 1

/-- Non-degenerate positive and negative witnesses for `ParityGameWin` (2 vertices, 2 edges). -/
theorem nonvacuity_parityGameWin :
    (∃ G : ParityGame, G.owner.length = 2 ∧ G.edges.length = 2 ∧ G ∈ ParityGameWin) ∧
    (∃ G : ParityGame, G.owner.length = 2 ∧ G.edges.length = 2 ∧ G ∉ ParityGameWin) := by
  have hpW : ∀ i : Fin witnessParityGameWin.edges.length,
      (witnessParityGameWin.edges[i]).prio = 2 := by decide
  have hpL : ∀ i : Fin witnessParityGameLose.edges.length,
      (witnessParityGameLose.edges[i]).prio = 1 := by decide
  refine ⟨⟨witnessParityGameWin, rfl, rfl, ?_, ?_⟩, ⟨witnessParityGameLose, rfl, rfl, ?_⟩⟩
  · exact (ParityGame.isWellFormed_eq_true_iff witnessParityGameWin).mp (by decide)
  · refine ⟨fun _ ↦ ⟨1, by decide⟩, fun h _ ho ↦ ?_, fun ρ _ _ ↦
      ⟨2, ⟨1, rfl⟩,
        frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, hpW (ρ K)⟩,
        eventually_atTop.mpr ⟨0, fun n _ ↦ le_of_eq (hpW (ρ n))⟩⟩⟩
    cases h' : witnessParityGameWin.lastVertex h with
    | zero => rw [h'] at ho; simp [witnessParityGameWin] at ho
    | succ m =>
      cases m with
      | zero => rfl
      | succ k => rw [h'] at ho; simp [witnessParityGameWin] at ho
  · rintro ⟨_, σ, hσv, hσw⟩
    let ρ : ℕ → Fin witnessParityGameLose.edges.length := fun n ↦
      if n % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
    have hplay : witnessParityGameLose.IsPlay ρ := ⟨rfl, fun n ↦ by
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        simp [ρ, h, h1, witnessParityGameLose]
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp [ρ, h, h1, witnessParityGameLose]⟩
    have hfol : witnessParityGameLose.FollowsEveStrategy σ ρ := fun n ho ↦ by
      have hodd : n % 2 ≠ 0 := by
        intro h; simp [ρ, h, witnessParityGameLose] at ho
      have hh : witnessParityGameLose.IsHistory (List.ofFn fun i : Fin n ↦ ρ i.1) := fun k hk ↦ by
        simp only [List.length_ofFn] at hk
        simp only [List.getElem_ofFn]
        cases k with | zero => exact hplay.1 | succ j => exact hplay.2 j
      have hlv : witnessParityGameLose.lastVertex (List.ofFn fun i : Fin n ↦ ρ i.1) = 1 := by
        cases n with
        | zero => omega
        | succ m =>
          rw [List.ofFn_succ', List.concat_eq_append, ParityGame.lastVertex_append_singleton]
          have hm : m % 2 = 0 := by omega
          simp [ρ, hm, witnessParityGameLose]
      have hsrc := hσv _ hh (by rw [hlv]; rfl)
      rw [hlv] at hsrc
      have h1 : σ (List.ofFn fun i : Fin n ↦ ρ i.1) = ⟨1, by decide⟩ := by
        have hlt : (σ (List.ofFn fun i : Fin n ↦ ρ i.1)).1 < 2 :=
          (σ (List.ofFn fun i : Fin n ↦ ρ i.1)).2
        have hne0 : (σ (List.ofFn fun i : Fin n ↦ ρ i.1)).1 ≠ 0 := by
          intro h0
          have heq : σ (List.ofFn fun i : Fin n ↦ ρ i.1) = ⟨0, by decide⟩ := Fin.ext h0
          have hbad := congrArg (fun i : Fin witnessParityGameLose.edges.length ↦
            (witnessParityGameLose.edges[i]).src) heq
          rw [hsrc] at hbad; simp [witnessParityGameLose] at hbad
        exact Fin.ext (show (σ (List.ofFn fun i : Fin n ↦ ρ i.1)).1 = 1 by omega)
      simp [ρ, hodd, h1]
    obtain ⟨m, hme, hmf, hmb⟩ := hσw ρ hplay hfol
    have hm1 := eq_of_max_infOcc hmf hmb
      (frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, hpL (ρ K)⟩)
      (eventually_atTop.mpr ⟨0, fun n _ ↦ le_of_eq (hpL (ρ n))⟩)
    rw [hm1] at hme
    exact Nat.not_even_one hme

private def witnessGood2DWin : TwoDimParityGame where
  owner := [false, true]
  init := 0
  edges := [⟨0, 1, 2, 2⟩, ⟨1, 0, 2, 2⟩]
  maxPrio1 := 2
  maxPrio2 := 2

private def witnessGood2DLose : TwoDimParityGame where
  owner := [false, true]
  init := 0
  edges := [⟨0, 1, 2, 1⟩, ⟨1, 0, 2, 1⟩]
  maxPrio1 := 2
  maxPrio2 := 1

/-- Non-degenerate positive and negative witnesses for `GoodTwoDimParityGameWin`
(2 vertices, 2 edges). -/
theorem nonvacuity_goodTwoDimParityGameWin :
    (∃ G : GoodTwoDimParityGame,
      G.1.owner.length = 2 ∧ G.1.edges.length = 2 ∧ G ∈ GoodTwoDimParityGameWin) ∧
    (∃ G : GoodTwoDimParityGame,
      G.1.owner.length = 2 ∧ G.1.edges.length = 2 ∧ G ∉ GoodTwoDimParityGameWin) := by
  have hwfW : witnessGood2DWin.WellFormed :=
    (TwoDimParityGame.isWellFormed_eq_true_iff _).mp (by decide)
  have hwfL : witnessGood2DLose.WellFormed :=
    (TwoDimParityGame.isWellFormed_eq_true_iff _).mp (by decide)
  have hpW1 : ∀ i : Fin witnessGood2DWin.edges.length,
      (witnessGood2DWin.edges[i]).prio1 = 2 := by decide
  have hpW2 : ∀ i : Fin witnessGood2DWin.edges.length,
      (witnessGood2DWin.edges[i]).prio2 = 2 := by decide
  have hpL1 : ∀ i : Fin witnessGood2DLose.edges.length,
      (witnessGood2DLose.edges[i]).prio1 = 2 := by decide
  have hpL2 : ∀ i : Fin witnessGood2DLose.edges.length,
      (witnessGood2DLose.edges[i]).prio2 = 1 := by decide
  have hGoodW : witnessGood2DWin.IsGood := fun ρ _ _ ↦
    ⟨2, ⟨1, rfl⟩,
      frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, hpW1 (ρ K)⟩,
      eventually_atTop.mpr ⟨0, fun n _ ↦ le_of_eq (hpW1 (ρ n))⟩⟩
  have hGoodL : witnessGood2DLose.IsGood := fun ρ _ _ ↦
    ⟨2, ⟨1, rfl⟩,
      frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, hpL1 (ρ K)⟩,
      eventually_atTop.mpr ⟨0, fun n _ ↦ le_of_eq (hpL1 (ρ n))⟩⟩
  refine ⟨⟨⟨witnessGood2DWin, hwfW, hGoodW⟩, rfl, rfl, ?_⟩,
    ⟨⟨witnessGood2DLose, hwfL, hGoodL⟩, rfl, rfl, ?_⟩⟩
  · refine ⟨fun _ ↦ ⟨1, by change 1 < witnessGood2DWin.edges.length; decide⟩,
      fun h _ ho ↦ ?_, fun ρ _ _ _ ↦
      ⟨2, ⟨1, rfl⟩,
        frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, hpW2 (ρ K)⟩,
        eventually_atTop.mpr ⟨0, fun n _ ↦ le_of_eq (hpW2 (ρ n))⟩⟩⟩
    cases h' : witnessGood2DWin.lastVertex h with
    | zero => rw [h'] at ho; simp [witnessGood2DWin] at ho
    | succ m =>
      cases m with
      | zero => rfl
      | succ k => rw [h'] at ho; simp [witnessGood2DWin] at ho
  · rintro ⟨σ, hσv, hσw⟩
    let ρ : ℕ → Fin witnessGood2DLose.edges.length := fun n ↦
      if n % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
    have hplay : witnessGood2DLose.IsPlay ρ := ⟨rfl, fun n ↦ by
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        simp [ρ, h, h1, witnessGood2DLose]
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp [ρ, h, h1, witnessGood2DLose]⟩
    have hfol : witnessGood2DLose.FollowsEveStrategy σ ρ := fun n ho ↦ by
      have hodd : n % 2 ≠ 0 := by
        intro h; simp [ρ, h, witnessGood2DLose] at ho
      have hh : witnessGood2DLose.IsHistory (List.ofFn fun i : Fin n ↦ ρ i.1) := fun k hk ↦ by
        simp only [List.length_ofFn] at hk
        simp only [List.getElem_ofFn]
        cases k with | zero => exact hplay.1 | succ j => exact hplay.2 j
      have hlv : witnessGood2DLose.lastVertex (List.ofFn fun i : Fin n ↦ ρ i.1) = 1 := by
        cases n with
        | zero => omega
        | succ m =>
          rw [List.ofFn_succ', List.concat_eq_append, TwoDimParityGame.lastVertex_append_singleton]
          have hm : m % 2 = 0 := by omega
          simp [ρ, hm, witnessGood2DLose]
      have hsrc := hσv _ hh (by rw [hlv]; rfl)
      rw [hlv] at hsrc
      have h1 : σ (List.ofFn fun i : Fin n ↦ ρ i.1) =
          ⟨1, by change 1 < witnessGood2DLose.edges.length; decide⟩ := by
        have hlt : (σ (List.ofFn fun i : Fin n ↦ ρ i.1)).1 < 2 :=
          (σ (List.ofFn fun i : Fin n ↦ ρ i.1)).2
        have hne0 : (σ (List.ofFn fun i : Fin n ↦ ρ i.1)).1 ≠ 0 := by
          intro h0
          have heq : σ (List.ofFn fun i : Fin n ↦ ρ i.1) =
              ⟨0, by change 0 < witnessGood2DLose.edges.length; decide⟩ := Fin.ext h0
          have hbad := congrArg (fun i : Fin witnessGood2DLose.edges.length ↦
            (witnessGood2DLose.edges[i]).src) heq
          rw [hsrc] at hbad; simp [witnessGood2DLose] at hbad
        exact Fin.ext (show (σ (List.ofFn fun i : Fin n ↦ ρ i.1)).1 = 1 by omega)
      simp [ρ, hodd, h1]
    have hp1 : SatisfiesParity fun n ↦ (witnessGood2DLose.edges[ρ n]).prio1 :=
      ⟨2, ⟨1, rfl⟩,
        frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, hpL1 (ρ K)⟩,
        eventually_atTop.mpr ⟨0, fun n _ ↦ le_of_eq (hpL1 (ρ n))⟩⟩
    obtain ⟨m, hme, hmf, hmb⟩ := hσw ρ hplay hfol hp1
    have hm1 := eq_of_max_infOcc hmf hmb
      (frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, hpL2 (ρ K)⟩)
      (eventually_atTop.mpr ⟨0, fun n _ ↦ le_of_eq (hpL2 (ρ n))⟩)
    rw [hm1] at hme
    exact Nat.not_even_one hme

private def witnessAutoAll : ParityAutomaton where
  numStates := 2
  alphabetSize := 2
  init := 0
  trans :=
    [ ⟨0, 0, 1, 2⟩, ⟨0, 1, 1, 2⟩
    , ⟨1, 0, 0, 2⟩, ⟨1, 1, 0, 2⟩ ]
  minPrio := 0
  maxPrio := 2

private def witnessAutoEmpty : ParityAutomaton where
  numStates := 2
  alphabetSize := 2
  init := 0
  trans :=
    [ ⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 1⟩
    , ⟨1, 0, 0, 1⟩, ⟨1, 1, 0, 1⟩ ]
  minPrio := 0
  maxPrio := 1

private theorem witnessAutoAll_hd : IsHistoryDeterministic witnessAutoAll := by
  let σ : LetterStrategy witnessAutoAll := fun hist a ↦
    match witnessAutoAll.stepsState (hist.map Prod.snd) with
    | some 0 => if a.1 = 0 then .trans ⟨0, by decide⟩ else .trans ⟨1, by decide⟩
    | some 1 => if a.1 = 0 then .trans ⟨2, by decide⟩ else .trans ⟨3, by decide⟩
    | _ => .sink
  refine ⟨σ, fun hist a ↦ ?_, fun w ρ _ hfol _ ↦ ?_⟩
  · dsimp only [σ]
    cases hst : witnessAutoAll.stepsState (hist.map Prod.snd) with
    | none => simp
    | some q =>
      cases q with
      | zero =>
        by_cases ha : a.1 = 0
        · simp [ha, ParityAutomaton.Step.validFrom_trans_iff, witnessAutoAll]
        · have ha1 : a.1 = 1 := by have := a.2; simp [witnessAutoAll] at this; omega
          simp [ha1, ParityAutomaton.Step.validFrom_trans_iff, witnessAutoAll]
      | succ q' =>
        cases q' with
        | zero =>
          by_cases ha : a.1 = 0
          · simp [ha, ParityAutomaton.Step.validFrom_trans_iff, witnessAutoAll]
          · have ha1 : a.1 = 1 := by have := a.2; simp [witnessAutoAll] at this; omega
            simp [ha1, ParityAutomaton.Step.validFrom_trans_iff, witnessAutoAll]
        | succ k =>
          change ParityAutomaton.Step.ValidFrom (some (k + 1 + 1)) a.1 .sink
          rw [ParityAutomaton.Step.validFrom_some_sink_iff]
          intro t ht ⟨hsrc, _⟩
          simp only [witnessAutoAll, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp at hsrc
  · have hstep : ∀ n, (ρ n).dst = some (if n % 2 = 0 then 1 else 0) ∧ (ρ n).prio = 2 := by
      intro n
      induction n with
      | zero =>
        have hf := hfol 0
        have h0 : ρ 0 = if (w 0).1 = 0 then .trans ⟨0, by decide⟩ else .trans ⟨1, by decide⟩ := hf
        rw [h0]
        by_cases hw0 : (w 0).1 = 0 <;> simp only [hw0, ↓reduceIte] <;> exact ⟨rfl, rfl⟩
      | succ n ih =>
        have hf := hfol (n + 1)
        have hst : witnessAutoAll.stepsState
            ((List.ofFn fun i : Fin (n + 1) ↦ (w i.1, ρ i.1)).map Prod.snd) = (ρ n).dst := by
          rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
            ParityAutomaton.stepsState_append_singleton]; rfl
        dsimp only [σ] at hf
        rw [hst, ih.1] at hf
        rw [hf]
        by_cases h : n % 2 = 0
        · have h1 : (n + 1) % 2 ≠ 0 := by omega
          simp only [h, ↓reduceIte, h1]; split_ifs <;> exact ⟨rfl, rfl⟩
        · have h1 : (n + 1) % 2 = 0 := by omega
          simp only [h, ↓reduceIte, h1]; split_ifs <;> exact ⟨rfl, rfl⟩
    exact ⟨2, ⟨1, rfl⟩,
      frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, (hstep K).2⟩,
      eventually_atTop.mpr ⟨0, fun n _ ↦ le_of_eq (hstep n).2⟩⟩

private theorem witnessAutoEmpty_hd : IsHistoryDeterministic witnessAutoEmpty := by
  have hpE : ∀ i : Fin witnessAutoEmpty.trans.length,
      (witnessAutoEmpty.trans[i]).prio = 1 := by decide
  let σ : LetterStrategy witnessAutoEmpty := fun hist a ↦
    (ParityAutomaton.Step.exists_validFrom witnessAutoEmpty
      (witnessAutoEmpty.stepsState (hist.map Prod.snd)) a.1).choose
  refine ⟨σ, fun hist a ↦ (ParityAutomaton.Step.exists_validFrom _ _ _).choose_spec,
    fun w _ _ _ hw ↦ ?_⟩
  obtain ⟨r, _, m, hme, hmf, hmb⟩ := hw
  have hm1 := eq_of_max_infOcc hmf hmb
    (frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, hpE (r K)⟩)
    (eventually_atTop.mpr ⟨0, fun n _ ↦ le_of_eq (hpE (r n))⟩)
  rw [hm1] at hme
  exact absurd hme Nat.not_even_one

/-- Non-degenerate positive and negative witnesses (2 states, 2 symbols, 4 transitions) for
`HDContainment`, `FixedIndexHDContainment 2`, `Simulation`, `HistoryDeterministic`,
`OneTokenGameWin`, and `TwoTokenGameWin`. -/
theorem nonvacuity_hdContainment :
    (∃ x : FixedIndexHDContainmentInstance 2,
      x.1.1.target.numStates = 2 ∧ x.1.1.sim.numStates = 2 ∧ x.1.1.sim.alphabetSize = 2 ∧
      x.1 ∈ HDContainment ∧ x ∈ FixedIndexHDContainment 2 ∧
      x.1.1 ∈ Simulation ∧ x.1.1.sim ∈ HistoryDeterministic ∧
      x.1.1.sim ∈ OneTokenGameWin ∧ x.1.1.sim ∈ TwoTokenGameWin) ∧
    (∃ x : FixedIndexHDContainmentInstance 2,
      x.1.1.target.numStates = 2 ∧ x.1.1.sim.numStates = 2 ∧ x.1.1.sim.alphabetSize = 2 ∧
      x.1 ∉ HDContainment ∧ x ∉ FixedIndexHDContainment 2) := by
  have hwfAll : witnessAutoAll.WellFormed :=
    (ParityAutomaton.isWellFormed_eq_true_iff _).mp (by decide)
  have hwfEmp : witnessAutoEmpty.WellFormed :=
    (ParityAutomaton.isWellFormed_eq_true_iff _).mp (by decide)
  have hpAll : ∀ i : Fin witnessAutoAll.trans.length,
      (witnessAutoAll.trans[i]).prio = 2 := by decide
  have hpEmp : ∀ i : Fin witnessAutoEmpty.trans.length,
      (witnessAutoEmpty.trans[i]).prio = 1 := by decide
  have hall_in :
      ∀ w : ωSequence (Fin witnessAutoAll.alphabetSize), w ∈ witnessAutoAll.language := by
    intro w
    let r : ℕ → Fin witnessAutoAll.trans.length := fun n ↦
      if n % 2 = 0 then
        if (w n).1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
      else
        if (w n).1 = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
    refine ⟨r, ⟨?_, fun n ↦ ?_, fun n ↦ ?_⟩, 2, ⟨1, rfl⟩,
      frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, hpAll (r K)⟩,
      eventually_atTop.mpr ⟨0, fun n _ ↦ le_of_eq (hpAll (r n))⟩⟩
    · simp only [r, Nat.zero_mod, ↓reduceIte]; split_ifs <;> rfl
    · have hlt : (w n).1 < 2 := (w n).2
      dsimp only [r]
      by_cases he : n % 2 = 0 <;> by_cases hw0 : (w n).1 = 0
      · simp only [he, hw0, ↓reduceIte]; rfl
      · have hw1 : (w n).1 = 1 := by omega
        simp only [he, hw0, ↓reduceIte]; exact hw1.symm
      · simp only [he, hw0, ↓reduceIte]; rfl
      · have hw1 : (w n).1 = 1 := by omega
        simp only [he, hw0, ↓reduceIte]; exact hw1.symm
    · dsimp only [r]
      by_cases he : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        simp only [he, ↓reduceIte, h1]
        by_cases ha : (w (n + 1)).1 = 0 <;> by_cases hb : (w n).1 = 0 <;>
          simp only [ha, hb, ↓reduceIte] <;> rfl
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp only [he, ↓reduceIte, h1]
        by_cases ha : (w (n + 1)).1 = 0 <;> by_cases hb : (w n).1 = 0 <;>
          simp only [ha, hb, ↓reduceIte] <;> rfl
  let xPos : FixedIndexHDContainmentInstance 2 :=
    ⟨⟨⟨witnessAutoAll, witnessAutoEmpty⟩, hwfEmp, hwfAll, rfl, witnessAutoAll_hd⟩,
      by change witnessAutoEmpty.maxPrio ≤ 2; decide,
      by change witnessAutoAll.maxPrio ≤ 2; decide⟩
  let xNeg : FixedIndexHDContainmentInstance 2 :=
    ⟨⟨⟨witnessAutoEmpty, witnessAutoAll⟩, hwfAll, hwfEmp, rfl, witnessAutoEmpty_hd⟩,
      by change witnessAutoAll.maxPrio ≤ 2; decide,
      by change witnessAutoEmpty.maxPrio ≤ 2; decide⟩
  have hsubPos : LanguageSubset witnessAutoEmpty witnessAutoAll :=
    ⟨rfl, fun w _ ↦ hall_in w⟩
  have hnotNeg : ¬ LanguageSubset witnessAutoAll witnessAutoEmpty := by
    rintro ⟨_, hsub⟩
    let w0 : ωSequence (Fin witnessAutoAll.alphabetSize) := ⟨fun _ ↦ ⟨0, by decide⟩⟩
    obtain ⟨r, _, m, hme, hmf, hmb⟩ := hsub w0 (hall_in w0)
    have hm1 := eq_of_max_infOcc hmf hmb
      (frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, hpEmp (r K)⟩)
      (eventually_atTop.mpr ⟨0, fun n _ ↦ le_of_eq (hpEmp (r n))⟩)
    rw [hm1] at hme
    exact Nat.not_even_one hme
  refine ⟨⟨xPos, rfl, rfl, rfl, hsubPos, hsubPos,
    ⟨hwfAll, hwfEmp, rfl,
      (simulates_iff_languageSubset_of_hd (A := witnessAutoEmpty) (B := witnessAutoAll)
        rfl witnessAutoAll_hd).mpr hsubPos⟩,
    ⟨hwfAll, witnessAutoAll_hd⟩,
    ⟨hwfAll, eveWinsTokenGame_of_isHistoryDeterministic 1 witnessAutoAll_hd⟩,
    ⟨hwfAll, eveWinsTokenGame_of_isHistoryDeterministic 2 witnessAutoAll_hd⟩⟩,
    ⟨xNeg, rfl, rfl, rfl, hnotNeg, hnotNeg⟩⟩

end Papers.arxiv_2310_13498
