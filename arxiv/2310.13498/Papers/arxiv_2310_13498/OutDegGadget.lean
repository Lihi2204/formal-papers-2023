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

public import Papers.arxiv_2310_13498.Encodings
public import Papers.arxiv_2310_13498.GoodTwoDimHardness
public import Papers.arxiv_2310_13498.SimulationGadget
public import Papers.arxiv_2310_13498.SimulationHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Papers.arxiv_2310_13498.TwoDimParityDeterminacy

/-!
# Token-Game Hierarchy (§2.9) and Eve Out-Degree Gadget (§4.2)

Formalizes Section 2.9 (`[BK18]`: `2`-token equivalence with `k`-token games for all `k ≥ 2`) and
the Case-1 out-degree-2 gadget (`ensureOutDegTwo`) repairing the implicit out-degree assumption at
`main.tex:470, 575` of Keya Prakash, *"Checking History-Determinism is NP-hard for Parity Automata"*
(`arXiv:2310.13498`).

## Main definitions

* `Papers.arxiv_2310_13498.HasEveOutDegTwo`: every Eve vertex of `G` has at least two distinct
  outgoing edges.
* `Papers.arxiv_2310_13498.ensureOutDegTwo`: polynomial-time gadget adding a losing sink cycle so
  every Eve vertex has out-degree at least `2` while preserving `WellFormed`, `IsGood`, and
  `EveWins`.

## Main results

* `Papers.arxiv_2310_13498.stepRun_to_isRun_of_satisfiesParity`: accepting step runs avoid
  `.sink`.
* `Papers.arxiv_2310_13498.eveWins_twoToken_iff_forall_ge_two`:
  `EveWinsTokenGame 2 A ↔ ∀ k ≥ 2, EveWinsTokenGame k A` (§2.9, `[BK18]`).
* `Papers.arxiv_2310_13498.buildH_singleOutDeg_counterexample`: counterexample showing why
  `HasEveOutDegTwo` is needed for `L(H) = L(D)` and `IsHistoryDeterministic H → G.EveWins`.
* `Papers.arxiv_2310_13498.ensureOutDegTwo_spec`,
  `Papers.arxiv_2310_13498.computableInPolyTime_ensureOutDegTwo`: correctness and poly-time.
-/

public section

namespace Papers.arxiv_2310_13498

open Filter Turing.MultiTapeTM Cslib.Complexity Cslib

private theorem getElem_fin_congr_hd {α : Type*} {l : List α} {i j : Fin l.length} (h : i = j) :
    l[i] = l[j] := by subst h; rfl

/-! ### Accepting Step Runs Never Visit `.sink` -/

/-- An accepting step run of a parity automaton `A` on `w` never visits the rejecting sink, hence
yields a genuine transition run `r` witnessing `w ∈ A.language`. -/
theorem stepRun_to_isRun_of_satisfiesParity {A : ParityAutomaton}
    {w : ωSequence (Fin A.alphabetSize)} {ρ : ℕ → A.Step}
    (hrun : A.IsStepRun w ρ) (hpar : SatisfiesParity fun n ↦ (ρ n).prio) :
    (∀ n, ρ n ≠ .sink) ∧
      ∃ r : ℕ → Fin A.trans.length, A.IsRun w r ∧ (∀ n, ρ n = .trans (r n)) ∧
        SatisfiesParity (fun n ↦ (A.trans[r n]).prio) ∧ w ∈ A.language := by
  have hnosink : ∀ n, ρ n ≠ .sink := by
    intro k hk
    have hall : ∀ d, ρ (k + d) = .sink := by
      intro d
      induction d with
      | zero => simpa using hk
      | succ d ih =>
        have hv := hrun.2 (k + d)
        rw [ih, ParityAutomaton.Step.dst_sink] at hv
        cases h : ρ (k + d + 1) with
        | sink => rfl
        | trans i =>
          rw [h, ParityAutomaton.Step.validFrom_trans_iff] at hv
          exact nomatch hv.1
    have hev : ∀ᶠ n in atTop, (ρ n).prio = 1 :=
      eventually_atTop.mpr ⟨k, fun n hn ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [hall d, ParityAutomaton.Step.prio_sink]⟩
    obtain ⟨m, hm_ev, hmf, hmb⟩ := hpar
    have hm1 := eq_of_max_infOcc hmf hmb hev.frequently (hev.mono fun _ h ↦ le_of_eq h)
    rw [hm1] at hm_ev
    exact Nat.not_even_one hm_ev
  classical
  have hex : ∀ n, ∃ i : Fin A.trans.length, ρ n = .trans i := fun n ↦ by
    cases h : ρ n with
    | sink => exact absurd h (hnosink n)
    | trans i => exact ⟨i, rfl⟩
  obtain ⟨r, hr_eq⟩ := Classical.axiomOfChoice hex
  have his : A.IsRun w r := by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hrun.1; rw [hr_eq 0] at h0
      exact (Option.some.inj h0.1).symm
    · intro n
      have hn : (ρ n).ValidFrom (match n with | 0 => some A.init | j + 1 => (ρ j).dst) (w n).1 := by
        cases n with | zero => exact hrun.1 | succ j => exact hrun.2 j
      rw [hr_eq n] at hn; exact hn.2
    · intro n
      have hn := hrun.2 n
      rw [hr_eq n, hr_eq (n + 1)] at hn
      exact (Option.some.inj hn.1).symm
  have hpar' : SatisfiesParity (fun n ↦ (A.trans[r n]).prio) := by
    convert hpar using 1
    ext n; rw [hr_eq n]; rfl
  exact ⟨hnosink, r, his, hr_eq, hpar', r, his, hpar'⟩

/-! ### Token-Game Hierarchy (§2.9, `[BK18]`) -/

/-- History-determinism implies Eve wins the `k`-token game for every `k : ℕ`. -/
theorem eveWinsTokenGame_of_isHistoryDeterministic (k : ℕ) {A : ParityAutomaton}
    (hhd : IsHistoryDeterministic A) : EveWinsTokenGame k A := by
  obtain ⟨σ, hσv, hσw⟩ := hhd
  let σk : TokenEveStrategy k A := fun hist a ↦ σ (hist.map fun r ↦ (r.1, r.2.1)) a
  refine ⟨σk, ?_, ?_⟩
  · intro hist a
    have hmap : ((hist.map fun r ↦ (r.1, r.2.1)).map Prod.snd) = hist.map fun r ↦ r.2.1 := by
      rw [List.map_map]; rfl
    have hv := hσv (hist.map fun r ↦ (r.1, r.2.1)) a
    rwa [hmap] at hv
  · intro w ρE ρA hplay hfol ⟨j0, hparA⟩
    obtain ⟨_, _, _, _, _, hw⟩ := stepRun_to_isRun_of_satisfiesParity (hplay.2 j0) hparA
    have hfolL : FollowsLetterStrategy A σ w ρE := fun n ↦ by
      have hf := hfol n
      dsimp only [σk] at hf
      simpa only [List.map_ofFn, Function.comp_def] using hf
    exact hσw w ρE hplay.1 hfolL hw

/-- Monotonicity of token games: if `0 < k₁ ≤ k₂` and Eve wins the `k₂`-token game, then Eve wins
the `k₁`-token game. -/
theorem eveWinsTokenGame_mono {k₁ k₂ : ℕ} (hk1 : 0 < k₁) (hk : k₁ ≤ k₂) {A : ParityAutomaton}
    (h2 : EveWinsTokenGame k₂ A) : EveWinsTokenGame k₁ A := by
  obtain ⟨σ₂, hσ₂v, hσ₂w⟩ := h2
  let pad : (Fin k₁ → A.Step) → (Fin k₂ → A.Step) := fun f j ↦
    if h : j.1 < k₁ then f ⟨j.1, h⟩ else f ⟨0, hk1⟩
  let σ₁ : TokenEveStrategy k₁ A := fun hist a ↦
    σ₂ (hist.map fun r ↦ (r.1, r.2.1, pad r.2.2)) a
  refine ⟨σ₁, ?_, ?_⟩
  · intro hist a
    have hmap : ((hist.map fun r ↦ (r.1, r.2.1, pad r.2.2)).map fun r ↦ r.2.1) =
        hist.map fun r ↦ r.2.1 := by rw [List.map_map]; rfl
    have hv := hσ₂v (hist.map fun r ↦ (r.1, r.2.1, pad r.2.2)) a
    rwa [hmap] at hv
  · intro w ρE ρA hplay hfol ⟨j0, hparA⟩
    let ρA2 : Fin k₂ → ℕ → A.Step := fun j n ↦ pad (fun i ↦ ρA i n) j
    have hplay2 : IsTokenPlay k₂ A w ρE ρA2 := by
      refine ⟨hplay.1, fun j ↦ ?_⟩
      by_cases hj : j.1 < k₁
      · have heq : ρA2 j = ρA ⟨j.1, hj⟩ := by ext n; simp [ρA2, pad, hj]
        rw [heq]; exact hplay.2 ⟨j.1, hj⟩
      · have heq : ρA2 j = ρA ⟨0, hk1⟩ := by ext n; simp [ρA2, pad, hj]
        rw [heq]; exact hplay.2 ⟨0, hk1⟩
    have hfol2 : FollowsTokenEveStrategy k₂ A σ₂ w ρE ρA2 := fun n ↦ by
      have hf := hfol n
      dsimp only [σ₁] at hf
      simpa only [List.map_ofFn, Function.comp_def, ρA2] using hf
    have hacc2 : ∃ j : Fin k₂, SatisfiesParity fun n ↦ (ρA2 j n).prio := by
      refine ⟨⟨j0.1, Nat.lt_of_lt_of_le j0.2 hk⟩, ?_⟩
      convert hparA using 1
      ext n; simp [ρA2, pad, j0.2]
    exact hσ₂w w ρE ρA2 hplay2 hfol2 hacc2

private def bkVirtualFold {k : ℕ} {A : ParityAutomaton} (σₖ : TokenEveStrategy k A) :
    List (TokenRound (k + 1) A) → List (TokenRound k A) × List (TokenRound 2 A) :=
  List.foldl (fun (acc : List (TokenRound k A) × List (TokenRound 2 A)) r ↦
    let v := σₖ acc.1 r.1
    let tokK : Fin k → A.Step := fun j ↦ r.2.2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    let tok2 : Fin 2 → A.Step := fun j ↦ if j.1 = 0 then v else r.2.2 ⟨k, Nat.lt_succ_self k⟩
    (acc.1 ++ [(r.1, v, tokK)], acc.2 ++ [(r.1, r.2.1, tok2)])) ([], [])

private theorem bkVirtualFold_map_eve {k : ℕ} {A : ParityAutomaton} (σₖ : TokenEveStrategy k A)
    (hist : List (TokenRound (k + 1) A)) :
    ((bkVirtualFold σₖ hist).2.map fun r ↦ r.2.1) = hist.map fun r ↦ r.2.1 := by
  induction hist using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs r ih =>
    simp only [bkVirtualFold, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [ih]

/-- Bagnol–Kuperberg (2018) strategy composition (§2.9): winning the `2`-token and `k`-token
game implies winning the `(k + 1)`-token game. -/
theorem eveWinsTokenGame_succ_of_two {k : ℕ} {A : ParityAutomaton}
    (h2 : EveWinsTokenGame 2 A) (hk : EveWinsTokenGame k A) : EveWinsTokenGame (k + 1) A := by
  obtain ⟨σ₂, hσ₂v, hσ₂w⟩ := h2
  obtain ⟨σₖ, hσₖv, hσₖw⟩ := hk
  let σ : TokenEveStrategy (k + 1) A := fun hist a ↦ σ₂ (bkVirtualFold σₖ hist).2 a
  refine ⟨σ, ?_, ?_⟩
  · intro hist a
    have hv := hσ₂v (bkVirtualFold σₖ hist).2 a
    rwa [bkVirtualFold_map_eve σₖ hist] at hv
  · intro w ρE ρA hplay hfol ⟨j0, hparA⟩
    let pref : ℕ → List (TokenRound (k + 1) A) := fun n ↦
      List.ofFn fun i : Fin n ↦ (w i.1, ρE i.1, fun j ↦ ρA j i.1)
    let v : ℕ → A.Step := fun n ↦ σₖ (bkVirtualFold σₖ (pref n)).1 (w n)
    let ρAk : Fin k → ℕ → A.Step := fun j n ↦ ρA ⟨j.1, Nat.lt_succ_of_lt j.2⟩ n
    let ρA2 : Fin 2 → ℕ → A.Step := fun j n ↦
      if j.1 = 0 then v n else ρA ⟨k, Nat.lt_succ_self k⟩ n
    have hfold_eq : ∀ n,
        (bkVirtualFold σₖ (pref n)).1 =
          (List.ofFn fun i : Fin n ↦ (w i.1, v i.1, fun j ↦ ρAk j i.1)) ∧
        (bkVirtualFold σₖ (pref n)).2 =
          (List.ofFn fun i : Fin n ↦ (w i.1, ρE i.1, fun j ↦ ρA2 j i.1)) := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        have hps : pref (n + 1) = pref n ++ [(w n, ρE n, fun j ↦ ρA j n)] := by
          simp only [pref, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
        rw [hps]
        refine ⟨?_, ?_⟩
        · dsimp only [bkVirtualFold]
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (bkVirtualFold σₖ (pref n)).1 ++ [(w n, v n, fun j ↦ ρAk j n)] = _
          rw [ih.1, List.ofFn_succ', List.concat_eq_append]; rfl
        · dsimp only [bkVirtualFold]
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (bkVirtualFold σₖ (pref n)).2 ++ [(w n, ρE n, fun j ↦ ρA2 j n)] = _
          rw [ih.2, List.ofFn_succ', List.concat_eq_append]; rfl
    have hv_run : A.IsStepRun w v := by
      refine ⟨?_, ?_⟩
      · simpa [v, pref, bkVirtualFold] using hσₖv [] (w 0)
      · intro n
        have hst : A.stepsState ((bkVirtualFold σₖ (pref (n + 1))).1.map fun r ↦ r.2.1) =
            (v n).dst := by
          rw [(hfold_eq (n + 1)).1, List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
            ParityAutomaton.stepsState_append_singleton]
          rfl
        have hval := hσₖv (bkVirtualFold σₖ (pref (n + 1))).1 (w (n + 1))
        rwa [hst] at hval
    have hv_fol : FollowsTokenEveStrategy k A σₖ w v ρAk := fun n ↦ by
      dsimp only [v]; rw [(hfold_eq n).1]
    have hE_fol2 : FollowsTokenEveStrategy 2 A σ₂ w ρE ρA2 := fun n ↦ by
      have hf := hfol n
      dsimp only [σ] at hf
      change ρE n = σ₂ (bkVirtualFold σₖ (pref n)).2 (w n) at hf
      rwa [(hfold_eq n).2] at hf
    have hplay2 : IsTokenPlay 2 A w ρE ρA2 := by
      refine ⟨hplay.1, fun j ↦ ?_⟩
      by_cases hj : j.1 = 0
      · have heq : ρA2 j = v := by ext n; dsimp only [ρA2]; simp [hj]
        rw [heq]; exact hv_run
      · have heq : ρA2 j = ρA ⟨k, Nat.lt_succ_self k⟩ := by
          ext n; dsimp only [ρA2]; simp [hj]
        rw [heq]; exact hplay.2 ⟨k, Nat.lt_succ_self k⟩
    by_cases hj0 : j0.1 < k
    · have hv_par : SatisfiesParity fun n ↦ (v n).prio :=
        hσₖw w v ρAk ⟨hv_run, fun j ↦ hplay.2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩⟩ hv_fol
          ⟨⟨j0.1, hj0⟩, hparA⟩
      exact hσ₂w w ρE ρA2 hplay2 hE_fol2 ⟨⟨0, by decide⟩, by simpa [ρA2] using hv_par⟩
    · have hjk : j0 = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (by dsimp only; have hjlt : j0.1 < k + 1 := j0.2; omega)
      subst hjk
      exact hσ₂w w ρE ρA2 hplay2 hE_fol2 ⟨⟨1, by decide⟩, by simpa [ρA2] using hparA⟩

/-- **Theorem (`[BK18]`, §2.9, `main.tex:254–256`):** For every parity automaton `A`, Eve wins the
`2`-token game if and only if Eve wins the `k`-token game for every `k ≥ 2`. -/
theorem eveWins_twoToken_iff_forall_ge_two (A : ParityAutomaton) :
    EveWinsTokenGame 2 A ↔ ∀ k ≥ 2, EveWinsTokenGame k A := by
  constructor
  · intro h2 k hk
    induction k, hk using Nat.le_induction with
    | base => exact h2
    | succ k _ ih => exact eveWinsTokenGame_succ_of_two h2 ih
  · intro hall; exact hall 2 le_rfl

/-! ### Out-Degree Condition, Case-1 Witness, and `ensureOutDegTwo` Gadget -/

/-- Every Eve vertex of `G` has at least two distinct outgoing edges (tacitly assumed in the proof
of `lem:hd-is-np-hard` / `lemma:token-games-are-hard` at `main.tex:470, 575`). -/
@[expose] def HasEveOutDegTwo (G : TwoDimParityGame) : Prop :=
  ∀ v < G.owner.length, G.owner.getD v false = true →
    ∃ i j : Fin G.edges.length, i ≠ j ∧ (G.edges[i]).src = v ∧ (G.edges[j]).src = v

/-- **Compiling Case-1 witness (`main.tex:470, 575`):** On the 2-vertex well-formed good game
`G := trivialLoseGoodGame` (where Eve's sole vertex `1` has out-degree `1`), Eve loses `G` and
`buildH G` does not simulate `buildD G`, yet `buildH G` has no dashed edges, recognizes the empty
language `∅ ≠ L(buildD G)`, and is vacuously history-deterministic. -/
theorem buildH_singleOutDeg_counterexample :
    let G := trivialLoseGoodGame
    G.WellFormed ∧ G.IsGood ∧ ¬ G.EveWins ∧ (buildH G).WellFormed ∧
      IsHistoryDeterministic (buildH G) ∧ ¬ Simulates (buildH G) (buildD G) ∧
      (buildH G).language ≠ (buildD G).language := by
  set G := trivialLoseGoodGame
  obtain ⟨hwf, hgood, hnot_eve⟩ := trivialLoseGoodGame_spec
  have h0 : 0 < G.edges.length := by
    change 0 < trivialLoseGoodGame.edges.length
    rw [trivialLoseGoodGame_edges]; decide
  have h1 : 1 < G.edges.length := by
    change 1 < trivialLoseGoodGame.edges.length
    rw [trivialLoseGoodGame_edges]; decide
  have he0 : G.edges[0]'h0 = { src := 0, dst := 1, prio1 := 0, prio2 := 0 } :=
    List.getElem_of_eq trivialLoseGoodGame_edges h0
  have he1 : G.edges[1]'h1 = { src := 1, dst := 0, prio1 := 2, prio2 := 1 } :=
    List.getElem_of_eq trivialLoseGoodGame_edges h1
  let ρ0 : ℕ → Fin G.edges.length := fun n ↦ if n % 2 = 0 then ⟨0, h0⟩ else ⟨1, h1⟩
  have hρ0_ev : ∀ n, n % 2 = 0 →
      G.edges[ρ0 n] = { src := 0, dst := 1, prio1 := 0, prio2 := 0 } := fun n h ↦ by
    simp only [ρ0, h, ↓reduceIte, Fin.getElem_fin]; exact he0
  have hρ0_odd : ∀ n, n % 2 ≠ 0 →
      G.edges[ρ0 n] = { src := 1, dst := 0, prio1 := 2, prio2 := 1 } := fun n h ↦ by
    simp only [ρ0, h, ↓reduceIte, Fin.getElem_fin]; exact he1
  have hρ0_play : G.IsPlay ρ0 := by
    refine ⟨by rw [hρ0_ev 0 rfl, trivialLoseGoodGame_init], fun n ↦ ?_⟩
    by_cases h : n % 2 = 0
    · rw [hρ0_odd (n + 1) (by omega), hρ0_ev n h]
    · rw [hρ0_ev (n + 1) (by omega), hρ0_odd n h]
  have hρ0_prio1 : SatisfiesParity fun n ↦ (G.edges[ρ0 n]).prio1 := by
    refine ⟨2, ⟨1, rfl⟩,
      frequently_atTop.mpr fun K ↦
        ⟨2 * K + 1, by omega, by dsimp only; rw [hρ0_odd (2 * K + 1) (by omega)]⟩,
      eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
    dsimp only
    by_cases h : n % 2 = 0
    · rw [hρ0_ev n h]; decide
    · rw [hρ0_odd n h]
  have hH_empty : ∀ w, w ∉ (buildH G).language := by
    rintro w ⟨r, hr, hpar⟩
    -- Every transition of `buildH G` from `{4, 5, 7}` stays in `{4, 5, 7}` with prio ≤ 1,
    -- cycling `4 → 5 → 7 → 4` with priorities `0, 0, 1`.
    have hcycle : ∀ t,
        (t % 3 = 0 → (buildH G).trans[r t] = { src := 4, sym := 0, dst := 5, prio := 0 }) ∧
        (t % 3 = 1 → (buildH G).trans[r t] = { src := 5, sym := 2, dst := 7, prio := 0 }) ∧
        (t % 3 = 2 → (buildH G).trans[r t] = { src := 7, sym := 1, dst := 4, prio := 1 }) := by
      have htr : ∀ t ∈ (buildH G).trans,
          (t.src = 4 → t = { src := 4, sym := 0, dst := 5, prio := 0 }) ∧
          (t.src = 5 → t = { src := 5, sym := 2, dst := 7, prio := 0 }) ∧
          (t.src = 7 → t = { src := 7, sym := 1, dst := 4, prio := 1 }) := by
        have hdec : ∀ t ∈ (buildH trivialLoseGoodGame).trans,
            (t.src = 4 → t.sym = 0 ∧ t.dst = 5 ∧ t.prio = 0) ∧
            (t.src = 5 → t.sym = 2 ∧ t.dst = 7 ∧ t.prio = 0) ∧
            (t.src = 7 → t.sym = 1 ∧ t.dst = 4 ∧ t.prio = 1) := by decide
        intro t ht
        have ⟨h4, h5, h7⟩ := hdec t ht
        refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
        · obtain ⟨a, b, c⟩ := h4 hs; exact Transition.ext hs a b c
        · obtain ⟨a, b, c⟩ := h5 hs; exact Transition.ext hs a b c
        · obtain ⟨a, b, c⟩ := h7 hs; exact Transition.ext hs a b c
      intro t
      induction t with
      | zero =>
        refine ⟨fun _ ↦ (htr _ (List.getElem_mem (r 0).2)).1 hr.1,
          fun h ↦ by omega, fun h ↦ by omega⟩
      | succ t ih =>
        have hlink := hr.2.2 t
        have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · rw [ih.1 h0] at hlink
          exact ⟨fun h ↦ by omega, fun _ ↦ (htr _ (List.getElem_mem (r (t + 1)).2)).2.1 hlink,
            fun h ↦ by omega⟩
        · rw [ih.2.1 h1] at hlink
          exact ⟨fun h ↦ by omega, fun h ↦ by omega,
            fun _ ↦ (htr _ (List.getElem_mem (r (t + 1)).2)).2.2 hlink⟩
        · rw [ih.2.2 h2] at hlink
          exact ⟨fun _ ↦ (htr _ (List.getElem_mem (r (t + 1)).2)).1 hlink,
            fun h ↦ by omega, fun h ↦ by omega⟩
    obtain ⟨m, hm_ev, hmf, hmb⟩ := hpar
    have hf1 : ∃ᶠ t in atTop, ((buildH G).trans[r t]).prio = 1 :=
      frequently_atTop.mpr fun K ↦
        ⟨3 * K + 2, by omega, by rw [(hcycle (3 * K + 2)).2.2 (by omega)]⟩
    have hb1 : ∀ᶠ t in atTop, ((buildH G).trans[r t]).prio ≤ 1 :=
      eventually_atTop.mpr ⟨0, fun t _ ↦ by
        have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · rw [(hcycle t).1 h0]; decide
        · rw [(hcycle t).2.1 h1]; decide
        · rw [(hcycle t).2.2 h2]⟩
    have hm1 := eq_of_max_infOcc hmf hmb hf1 hb1
    rw [hm1] at hm_ev
    exact Nat.not_even_one hm_ev
  have hhd : IsHistoryDeterministic (buildH G) := by
    classical
    let σ : LetterStrategy (buildH G) := fun hist a ↦
      (ParityAutomaton.Step.exists_validFrom (buildH G)
        ((buildH G).stepsState (hist.map Prod.snd)) a.1).choose
    refine ⟨σ, fun hist a ↦ (ParityAutomaton.Step.exists_validFrom _ _ _).choose_spec,
      fun w _ _ _ hw ↦ False.elim (hH_empty w hw)⟩
  have hD_nonempty : ∃ w, w ∈ (buildD G).language :=
    ⟨playWord G ρ0, (buildD_language_iff hwf (playWord G ρ0)).mpr ⟨ρ0, hρ0_play, rfl, hρ0_prio1⟩⟩
  have hlang_ne : (buildH G).language ≠ (buildD G).language := by
    intro heq
    obtain ⟨w, hw⟩ := hD_nonempty
    rw [← heq] at hw
    exact hH_empty w hw
  exact ⟨hwf, hgood, hnot_eve, buildH_wellFormed hwf, hhd,
    fun hsim ↦ hnot_eve (eveWins_of_simulates_buildH_buildD hwf hsim), hlang_ne⟩

/-- Polynomial-time gadget ensuring every Eve vertex of `G` has out-degree at least `2` by adding
a 3-vertex losing sink cycle (`n, n + 1` for Adam and `n + 2` for Eve, with `prio1 = 2, prio2 = 1`)
and an escape edge `v → n` from every original Eve vertex `v < n`. -/
@[expose] def ensureOutDegTwo (G : TwoDimParityGame) : TwoDimParityGame :=
  let n := G.owner.length
  let escapeEdges : List TwoDimEdge :=
    ((List.range n).filter fun v ↦ G.owner.getD v false).map fun v ↦
      { src := v, dst := n, prio1 := 0, prio2 := 1 }
  let sinkEdges : List TwoDimEdge :=
    [ { src := n, dst := n + 2, prio1 := 2, prio2 := 1 }
    , { src := n + 1, dst := n + 2, prio1 := 2, prio2 := 1 }
    , { src := n + 2, dst := n, prio1 := 2, prio2 := 1 }
    , { src := n + 2, dst := n + 1, prio1 := 2, prio2 := 1 } ]
  { owner := G.owner ++ [false, false, true]
    init := G.init
    edges := G.edges ++ escapeEdges ++ sinkEdges
    maxPrio1 := if decide (G.maxPrio1 ≤ 2) then 2 else G.maxPrio1
    maxPrio2 := if decide (G.maxPrio2 ≤ 1) then 1 else G.maxPrio2 }

private theorem ensureOutDegTwo_owner_lt (G : TwoDimParityGame) {v : ℕ} (hv : v < G.owner.length)
    (d : Bool) : (ensureOutDegTwo G).owner.getD v d = G.owner.getD v d := by
  simp only [ensureOutDegTwo, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hv]

private theorem ensureOutDegTwo_owner_sink (G : TwoDimParityGame) (d : Bool) :
    (ensureOutDegTwo G).owner.getD G.owner.length d = false ∧
    (ensureOutDegTwo G).owner.getD (G.owner.length + 1) d = false ∧
    (ensureOutDegTwo G).owner.getD (G.owner.length + 2) d = true := by
  have h0 : (G.owner ++ [false, false, true])[G.owner.length]? = some false := by
    rw [List.getElem?_append_right le_rfl]; simp
  have h1 : (G.owner ++ [false, false, true])[G.owner.length + 1]? = some false := by
    rw [List.getElem?_append_right (by omega)]; simp
  have h2 : (G.owner ++ [false, false, true])[G.owner.length + 2]? = some true := by
    rw [List.getElem?_append_right (by omega)]; simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [ensureOutDegTwo, List.getD_eq_getElem?_getD]; rw [h0]; rfl
  · simp only [ensureOutDegTwo, List.getD_eq_getElem?_getD]; rw [h1]; rfl
  · simp only [ensureOutDegTwo, List.getD_eq_getElem?_getD]; rw [h2]; rfl

private theorem ensureOutDegTwo_mem_edges_iff (G : TwoDimParityGame) (e : TwoDimEdge) :
    e ∈ (ensureOutDegTwo G).edges ↔
      e ∈ G.edges ∨
      (∃ v < G.owner.length, G.owner.getD v false = true ∧
        e = { src := v, dst := G.owner.length, prio1 := 0, prio2 := 1 }) ∨
      e = { src := G.owner.length, dst := G.owner.length + 2, prio1 := 2, prio2 := 1 } ∨
      e = { src := G.owner.length + 1, dst := G.owner.length + 2, prio1 := 2, prio2 := 1 } ∨
      e = { src := G.owner.length + 2, dst := G.owner.length, prio1 := 2, prio2 := 1 } ∨
      e = { src := G.owner.length + 2, dst := G.owner.length + 1, prio1 := 2, prio2 := 1 } := by
  unfold ensureOutDegTwo
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc]
  constructor
  · rintro (h | ⟨v, ⟨hv, ho⟩, rfl⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨v, hv, ho, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨v, hv, ho, rfl⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨v, ⟨hv, ho⟩, rfl⟩)
    · exact Or.inr (Or.inr h)

private theorem ensureOutDegTwo_sink_trap {G : TwoDimParityGame} (hG : G.WellFormed)
    {ρ : ℕ → Fin (ensureOutDegTwo G).edges.length} (hplay : (ensureOutDegTwo G).IsPlay ρ)
    {k : ℕ} (hk : G.owner.length ≤ ((ensureOutDegTwo G).edges[ρ k]).dst) :
    (∀ t ≥ k + 1, G.owner.length ≤ ((ensureOutDegTwo G).edges[ρ t]).src ∧
      ((ensureOutDegTwo G).edges[ρ t]).prio1 = 2 ∧
      ((ensureOutDegTwo G).edges[ρ t]).prio2 = 1) ∧
    SatisfiesParity (fun t ↦ ((ensureOutDegTwo G).edges[ρ t]).prio1) ∧
    ¬ SatisfiesParity (fun t ↦ ((ensureOutDegTwo G).edges[ρ t]).prio2) := by
  have hge_edge : ∀ e ∈ (ensureOutDegTwo G).edges, G.owner.length ≤ e.src →
      G.owner.length ≤ e.dst ∧ e.prio1 = 2 ∧ e.prio2 = 1 := by
    intro e he hge
    rcases (ensureOutDegTwo_mem_edges_iff G e).mp he with hOld | ⟨v, hv, _, rfl⟩ |
      rfl | rfl | rfl | rfl
    · exact absurd (hG.2.2.1 e hOld).1 (by omega)
    · dsimp only at hge; omega
    · exact ⟨by dsimp only; omega, rfl, rfl⟩
    · exact ⟨by dsimp only; omega, rfl, rfl⟩
    · exact ⟨by dsimp only; omega, rfl, rfl⟩
    · exact ⟨by dsimp only; omega, rfl, rfl⟩
  have htrap : ∀ t ≥ k + 1, G.owner.length ≤ ((ensureOutDegTwo G).edges[ρ t]).src ∧
      ((ensureOutDegTwo G).edges[ρ t]).prio1 = 2 ∧ ((ensureOutDegTwo G).edges[ρ t]).prio2 = 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have hs : G.owner.length ≤ ((ensureOutDegTwo G).edges[ρ (k + 1)]).src := by
        rw [hplay.2 k]; exact hk
      have ⟨_, hp1, hp2⟩ := hge_edge _ (List.getElem_mem (ρ (k + 1)).2) hs
      exact ⟨hs, hp1, hp2⟩
    | succ t _ ih =>
      have ⟨hd, _, _⟩ := hge_edge _ (List.getElem_mem (ρ t).2) ih.1
      have hs : G.owner.length ≤ ((ensureOutDegTwo G).edges[ρ (t + 1)]).src := by
        rw [hplay.2 t]; exact hd
      have ⟨_, hp1, hp2⟩ := hge_edge _ (List.getElem_mem (ρ (t + 1)).2) hs
      exact ⟨hs, hp1, hp2⟩
  have hev1 : ∀ᶠ t in atTop, ((ensureOutDegTwo G).edges[ρ t]).prio1 = 2 :=
    eventually_atTop.mpr ⟨k + 1, fun t ht ↦ (htrap t ht).2.1⟩
  have hev2 : ∀ᶠ t in atTop, ((ensureOutDegTwo G).edges[ρ t]).prio2 = 1 :=
    eventually_atTop.mpr ⟨k + 1, fun t ht ↦ (htrap t ht).2.2⟩
  refine ⟨htrap, ⟨2, ⟨1, rfl⟩, hev1.frequently, hev1.mono fun _ h ↦ le_of_eq h⟩, ?_⟩
  rintro ⟨m, hm_ev, hmf, hmb⟩
  have hm1 := eq_of_max_infOcc hmf hmb hev2.frequently (hev2.mono fun _ h ↦ le_of_eq h)
  rw [hm1] at hm_ev
  exact Nat.not_even_one hm_ev

private theorem ensureOutDegTwo_owner_length (G : TwoDimParityGame) :
    (ensureOutDegTwo G).owner.length = G.owner.length + 3 := by
  simp [ensureOutDegTwo]

private theorem ensureOutDegTwo_edge_lt (G : TwoDimParityGame) (i : Fin G.edges.length) :
    (ensureOutDegTwo G).edges[i.1]'(Nat.lt_of_lt_of_le i.2 (by simp [ensureOutDegTwo])) =
      G.edges[i] := by
  unfold ensureOutDegTwo
  simp only [List.append_assoc]
  exact List.getElem_append_left i.2

private theorem ensureOutDegTwo_edge_ge (G : TwoDimParityGame)
    (i : Fin (ensureOutDegTwo G).edges.length) (hge : G.edges.length ≤ i.1) :
    (∃ v < G.owner.length, G.owner.getD v false = true ∧
      (ensureOutDegTwo G).edges[i] =
        { src := v, dst := G.owner.length, prio1 := 0, prio2 := 1 }) ∨
    (ensureOutDegTwo G).edges[i] =
      { src := G.owner.length, dst := G.owner.length + 2, prio1 := 2, prio2 := 1 } ∨
    (ensureOutDegTwo G).edges[i] =
      { src := G.owner.length + 1, dst := G.owner.length + 2, prio1 := 2, prio2 := 1 } ∨
    (ensureOutDegTwo G).edges[i] =
      { src := G.owner.length + 2, dst := G.owner.length, prio1 := 2, prio2 := 1 } ∨
    (ensureOutDegTwo G).edges[i] =
      { src := G.owner.length + 2, dst := G.owner.length + 1, prio1 := 2, prio2 := 1 } := by
  let rest : List TwoDimEdge :=
    ((List.range G.owner.length).filter fun v ↦ G.owner.getD v false).map (fun v ↦
      { src := v, dst := G.owner.length, prio1 := 0, prio2 := 1 : TwoDimEdge }) ++
    [ { src := G.owner.length, dst := G.owner.length + 2, prio1 := 2, prio2 := 1 }
    , { src := G.owner.length + 1, dst := G.owner.length + 2, prio1 := 2, prio2 := 1 }
    , { src := G.owner.length + 2, dst := G.owner.length, prio1 := 2, prio2 := 1 }
    , { src := G.owner.length + 2, dst := G.owner.length + 1, prio1 := 2, prio2 := 1 } ]
  have hE : (ensureOutDegTwo G).edges = G.edges ++ rest := by
    unfold ensureOutDegTwo; simp [rest, List.append_assoc]
  have hlen : (ensureOutDegTwo G).edges.length = G.edges.length + rest.length := by
    rw [hE, List.length_append]
  have hidx : i.1 - G.edges.length < rest.length := by have := i.2; omega
  have hmem : (ensureOutDegTwo G).edges[i] ∈ rest := by
    have h1 : (ensureOutDegTwo G).edges[i.1]'i.2 =
        (G.edges ++ rest)[i.1]'(by rw [← hE]; exact i.2) := by
      simp [hE]
    have h2 : (ensureOutDegTwo G).edges[i] = rest[i.1 - G.edges.length]'hidx := by
      simpa only [Fin.getElem_fin] using h1.trans (List.getElem_append_right hge)
    rw [h2]; exact List.getElem_mem _
  simp only [rest, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨v, ⟨hv, ho⟩, heq⟩ | heq | heq | heq | heq
  · exact Or.inl ⟨v, hv, ho, heq.symm⟩
  · exact Or.inr (Or.inl heq)
  · exact Or.inr (Or.inr (Or.inl heq))
  · exact Or.inr (Or.inr (Or.inr (Or.inl heq)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr heq)))

private theorem ensureOutDegTwo_wellFormed {G : TwoDimParityGame} (hG : G.WellFormed) :
    (ensureOutDegTwo G).WellFormed := by
  have hlen' := ensureOutDegTwo_owner_length G
  have hmax1 : (ensureOutDegTwo G).maxPrio1 = max G.maxPrio1 2 := by
    unfold ensureOutDegTwo; dsimp only
    by_cases h : G.maxPrio1 ≤ 2
    · simp [h]
    · simp [h]; omega
  have hmax2 : (ensureOutDegTwo G).maxPrio2 = max G.maxPrio2 1 := by
    unfold ensureOutDegTwo; dsimp only
    by_cases h : G.maxPrio2 ≤ 1
    · simp [h]
    · simp [h]; omega
  have hsinkO := ensureOutDegTwo_owner_sink G false
  refine ⟨by rw [hlen']; change G.init < G.owner.length + 3; have := hG.1; omega, ?_, ?_, ?_⟩
  · change (ensureOutDegTwo G).owner.getD G.init true = false
    rw [ensureOutDegTwo_owner_lt G hG.1 true]; exact hG.2.1
  · intro e he
    rcases (ensureOutDegTwo_mem_edges_iff G e).mp he with hOld | ⟨v, hv, ho, rfl⟩ |
      rfl | rfl | rfl | rfl
    · obtain ⟨hs, hd, hne, hp1, hp2⟩ := hG.2.2.1 e hOld
      refine ⟨by rw [hlen']; omega, by rw [hlen']; omega, ?_,
        by rw [hmax1]; exact le_max_of_le_left hp1,
        by rw [hmax2]; exact le_max_of_le_left hp2⟩
      rw [ensureOutDegTwo_owner_lt G hs false, ensureOutDegTwo_owner_lt G hd false]
      exact hne
    · refine ⟨by rw [hlen']; dsimp only; omega, by rw [hlen']; dsimp only; omega, ?_,
        Nat.zero_le _, by rw [hmax2]; exact le_max_of_le_right le_rfl⟩
      dsimp only
      rw [ensureOutDegTwo_owner_lt G hv false, ho, hsinkO.1]; decide
    · exact ⟨by rw [hlen']; dsimp only; omega, by rw [hlen']; dsimp only; omega,
        by dsimp only; rw [hsinkO.1, hsinkO.2.2]; decide,
        by rw [hmax1]; exact le_max_of_le_right le_rfl,
        by rw [hmax2]; exact le_max_of_le_right le_rfl⟩
    · exact ⟨by rw [hlen']; dsimp only; omega, by rw [hlen']; dsimp only; omega,
        by dsimp only; rw [hsinkO.2.1, hsinkO.2.2]; decide,
        by rw [hmax1]; exact le_max_of_le_right le_rfl,
        by rw [hmax2]; exact le_max_of_le_right le_rfl⟩
    · exact ⟨by rw [hlen']; dsimp only; omega, by rw [hlen']; dsimp only; omega,
        by dsimp only; rw [hsinkO.2.2, hsinkO.1]; decide,
        by rw [hmax1]; exact le_max_of_le_right le_rfl,
        by rw [hmax2]; exact le_max_of_le_right le_rfl⟩
    · exact ⟨by rw [hlen']; dsimp only; omega, by rw [hlen']; dsimp only; omega,
        by dsimp only; rw [hsinkO.2.2, hsinkO.2.1]; decide,
        by rw [hmax1]; exact le_max_of_le_right le_rfl,
        by rw [hmax2]; exact le_max_of_le_right le_rfl⟩
  · intro v hv
    rw [hlen'] at hv
    by_cases hlt : v < G.owner.length
    · obtain ⟨e, he, hsrc⟩ := hG.2.2.2 v hlt
      exact ⟨e, (ensureOutDegTwo_mem_edges_iff G e).mpr (Or.inl he), hsrc⟩
    · have hcases : v = G.owner.length ∨ v = G.owner.length + 1 ∨ v = G.owner.length + 2 := by
        omega
      rcases hcases with rfl | rfl | rfl
      · exact ⟨_, (ensureOutDegTwo_mem_edges_iff G _).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact ⟨_, (ensureOutDegTwo_mem_edges_iff G _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
      · exact ⟨_, (ensureOutDegTwo_mem_edges_iff G _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩

private theorem ensureOutDegTwo_hasEveOutDegTwo {G : TwoDimParityGame} (hG : G.WellFormed) :
    HasEveOutDegTwo (ensureOutDegTwo G) := by
  have hlen' := ensureOutDegTwo_owner_length G
  have hsinkO := ensureOutDegTwo_owner_sink G false
  intro v hv ho
  rw [hlen'] at hv
  by_cases hlt : v < G.owner.length
  · rw [ensureOutDegTwo_owner_lt G hlt false] at ho
    obtain ⟨e, he, hsrc⟩ := hG.2.2.2 v hlt
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hm_esc : { src := v, dst := G.owner.length, prio1 := 0, prio2 := 1 : TwoDimEdge } ∈
        (ensureOutDegTwo G).edges :=
      (ensureOutDegTwo_mem_edges_iff G _).mpr (Or.inr (Or.inl ⟨v, hlt, ho, rfl⟩))
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm_esc
    have hj_ge : G.edges.length ≤ j := by
      by_contra hltj
      have h1 := ensureOutDegTwo_edge_lt G ⟨j, by omega⟩
      have hd := (hG.2.2.1 (G.edges[j]'(by omega)) (List.getElem_mem _)).2.1
      rw [h1] at hjeq
      have hdst : (G.edges[j]'(by omega)).dst = G.owner.length := by
        simpa only [Fin.getElem_fin] using congrArg TwoDimEdge.dst hjeq
      omega
    refine ⟨⟨i, Nat.lt_of_lt_of_le hi (by simp [ensureOutDegTwo])⟩, ⟨j, hj⟩,
      fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega, ?_, ?_⟩
    · simpa only [Fin.getElem_fin] using
        (congrArg TwoDimEdge.src (ensureOutDegTwo_edge_lt G ⟨i, hi⟩)).trans hsrc
    · simpa only [Fin.getElem_fin] using congrArg TwoDimEdge.src hjeq
  · have hv_eq : v = G.owner.length + 2 := by
      have hcases : v = G.owner.length ∨ v = G.owner.length + 1 ∨ v = G.owner.length + 2 := by
        omega
      rcases hcases with rfl | rfl | rfl
      · rw [hsinkO.1] at ho; exact absurd ho (by decide)
      · rw [hsinkO.2.1] at ho; exact absurd ho (by decide)
      · rfl
    subst hv_eq
    obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp
      ((ensureOutDegTwo_mem_edges_iff G _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp
      ((ensureOutDegTwo_mem_edges_iff G _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    refine ⟨⟨i, hi⟩, ⟨j, hj⟩, ?_,
      by simpa only [Fin.getElem_fin] using congrArg TwoDimEdge.src hieq,
      by simpa only [Fin.getElem_fin] using congrArg TwoDimEdge.src hjeq⟩
    intro heq
    have h1 : (ensureOutDegTwo G).edges[i]'hi = (ensureOutDegTwo G).edges[j]'hj := by
      have := congrArg Fin.val heq; subst this; rfl
    rw [hieq, hjeq] at h1
    have := congrArg TwoDimEdge.dst h1; dsimp only at this; omega

private theorem ensureOutDegTwo_isGood {G : TwoDimParityGame}
    (hG : G.WellFormed) (hGood : G.IsGood) : (ensureOutDegTwo G).IsGood := by
  intro ρ hplay hpar2
  by_cases htrap : ∃ k, G.owner.length ≤ ((ensureOutDegTwo G).edges[ρ k]).dst
  · obtain ⟨k, hk⟩ := htrap
    exact absurd hpar2 (ensureOutDegTwo_sink_trap hG hplay hk).2.2
  · push Not at htrap
    have hall_old : ∀ k, (ρ k).1 < G.edges.length := by
      intro k
      by_contra hge
      have hdst_lt := htrap k
      rcases ensureOutDegTwo_edge_ge G (ρ k) (by omega) with ⟨_, _, _, heq⟩ | heq | heq | heq | heq
      · rw [heq] at hdst_lt; dsimp only at hdst_lt; omega
      · rw [heq] at hdst_lt; dsimp only at hdst_lt; omega
      · rw [heq] at hdst_lt; dsimp only at hdst_lt; omega
      · rw [heq] at hdst_lt; dsimp only at hdst_lt; omega
      · rw [heq] at hdst_lt; dsimp only at hdst_lt; omega
    let ρ0 : ℕ → Fin G.edges.length := fun k ↦ ⟨(ρ k).1, hall_old k⟩
    have hedge_eq : ∀ k, (ensureOutDegTwo G).edges[ρ k] = G.edges[ρ0 k] := fun k ↦
      ensureOutDegTwo_edge_lt G (ρ0 k)
    have hplay0 : G.IsPlay ρ0 :=
      ⟨by rw [← hedge_eq 0]; exact hplay.1,
       fun k ↦ by rw [← hedge_eq (k + 1), ← hedge_eq k]; exact hplay.2 k⟩
    have hpar20 : SatisfiesParity fun k ↦ (G.edges[ρ0 k]).prio2 := by
      convert hpar2 using 1; ext k; rw [hedge_eq k]
    have hpar10 := hGood ρ0 hplay0 hpar20
    convert hpar10 using 1; ext k; rw [hedge_eq k]

private theorem ensureOutDegTwo_pos_stay {G : TwoDimParityGame} (hG : G.WellFormed)
    (σ' : ℕ → Fin (ensureOutDegTwo G).edges.length)
    (hσ'v : ∀ v < (ensureOutDegTwo G).owner.length,
      (ensureOutDegTwo G).owner.getD v false = true → ((ensureOutDegTwo G).edges[σ' v]).src = v)
    (hσ'w : ∀ ρ, (ensureOutDegTwo G).IsPlay ρ →
      (∀ t, (ensureOutDegTwo G).owner.getD ((ensureOutDegTwo G).edges[ρ t]).src false = true →
        ρ t = σ' ((ensureOutDegTwo G).edges[ρ t]).src) → (ensureOutDegTwo G).EveWinsPlay ρ)
    (ρ : ℕ → Fin G.edges.length) (hplay : G.IsPlay ρ)
    (hfol_lt : ∀ t, G.owner.getD (G.edges[ρ t]).src false = true →
      (σ' (G.edges[ρ t]).src).1 < G.edges.length → (ρ t).1 = (σ' (G.edges[ρ t]).src).1) :
    ∀ k, G.owner.getD (G.edges[ρ k]).src false = true →
      (σ' (G.edges[ρ k]).src).1 < G.edges.length := by
  classical
  have hlen' := ensureOutDegTwo_owner_length G
  have hsinkO := ensureOutDegTwo_owner_sink G false
  by_contra hbad
  push Not at hbad
  let k := Nat.find hbad
  have hk : G.owner.getD (G.edges[ρ k]).src false = true ∧
      G.edges.length ≤ (σ' (G.edges[ρ k]).src).1 := Nat.find_spec hbad
  have hmin : ∀ j < k, G.owner.getD (G.edges[ρ j]).src false = true →
      (σ' (G.edges[ρ j]).src).1 < G.edges.length := fun j hj hoj ↦ by
    by_contra hge
    exact Nat.find_min hbad hj ⟨hoj, by omega⟩
  obtain ⟨i_n, hi_n, h_in_raw⟩ := List.mem_iff_getElem.mp
    ((ensureOutDegTwo_mem_edges_iff G _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨i_n1, hi_n1, h_in1_raw⟩ := List.mem_iff_getElem.mp
    ((ensureOutDegTwo_mem_edges_iff G _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  let e_n : Fin (ensureOutDegTwo G).edges.length := ⟨i_n, hi_n⟩
  let e_n1 : Fin (ensureOutDegTwo G).edges.length := ⟨i_n1, hi_n1⟩
  have h_in : (ensureOutDegTwo G).edges[e_n] =
      { src := G.owner.length, dst := G.owner.length + 2, prio1 := 2, prio2 := 1 } := h_in_raw
  have h_in1 : (ensureOutDegTwo G).edges[e_n1] =
      { src := G.owner.length + 1, dst := G.owner.length + 2, prio1 := 2, prio2 := 1 } :=
    h_in1_raw
  have hσ'_n2_src : ((ensureOutDegTwo G).edges[σ' (G.owner.length + 2)]).src =
      G.owner.length + 2 := hσ'v (G.owner.length + 2) (by rw [hlen']; omega) hsinkO.2.2
  have hσ'_n2_dst : ((ensureOutDegTwo G).edges[σ' (G.owner.length + 2)]).dst = G.owner.length ∨
      ((ensureOutDegTwo G).edges[σ' (G.owner.length + 2)]).dst = G.owner.length + 1 := by
    have hsrc_v : ((ensureOutDegTwo G).edges[(σ' (G.owner.length + 2)).1]).src =
        G.owner.length + 2 := by simpa only [Fin.getElem_fin] using hσ'_n2_src
    rcases (ensureOutDegTwo_mem_edges_iff G _).mp
        (List.getElem_mem (σ' (G.owner.length + 2)).2) with
      hOld | ⟨v, hv, _, heq⟩ | heq | heq | heq | heq
    · exact absurd (hG.2.2.1 _ hOld).1 (by omega)
    · rw [heq] at hsrc_v; dsimp only at hsrc_v; omega
    · rw [heq] at hsrc_v; dsimp only at hsrc_v; omega
    · rw [heq] at hsrc_v; dsimp only at hsrc_v; omega
    · left; simpa only [Fin.getElem_fin] using congrArg TwoDimEdge.dst heq
    · right; simpa only [Fin.getElem_fin] using congrArg TwoDimEdge.dst heq
  have hvk : (G.edges[ρ k]).src < G.owner.length :=
    (hG.2.2.1 (G.edges[ρ k]) (List.getElem_mem _)).1
  have hσ'_k_src : ((ensureOutDegTwo G).edges[σ' (G.edges[ρ k]).src]).src =
      (G.edges[ρ k]).src :=
    hσ'v (G.edges[ρ k]).src (by rw [hlen']; omega)
      (by rw [ensureOutDegTwo_owner_lt G hvk false]; exact hk.1)
  have hσ'_k_dst : ((ensureOutDegTwo G).edges[σ' (G.edges[ρ k]).src]).dst = G.owner.length := by
    rcases ensureOutDegTwo_edge_ge G (σ' (G.edges[ρ k]).src) hk.2 with
      ⟨_, _, _, heq⟩ | heq | heq | heq | heq
    · rw [heq]
    · rw [heq] at hσ'_k_src; dsimp only at hσ'_k_src; omega
    · rw [heq] at hσ'_k_src; dsimp only at hσ'_k_src; omega
    · rw [heq] at hσ'_k_src; dsimp only at hσ'_k_src; omega
    · rw [heq] at hσ'_k_src; dsimp only at hσ'_k_src; omega
  let stepBack : Fin (ensureOutDegTwo G).edges.length :=
    if ((ensureOutDegTwo G).edges[σ' (G.owner.length + 2)]).dst = G.owner.length then
      e_n else e_n1
  have hsb : ((ensureOutDegTwo G).edges[stepBack]).src =
        ((ensureOutDegTwo G).edges[σ' (G.owner.length + 2)]).dst ∧
      ((ensureOutDegTwo G).edges[stepBack]).dst = G.owner.length + 2 := by
    rcases hσ'_n2_dst with h0 | h1
    · have hs : stepBack = e_n := by simp only [stepBack, ite_eq_left h0]
      rw [getElem_fin_congr_hd hs, h_in, h0]; exact ⟨rfl, rfl⟩
    · have hne : ((ensureOutDegTwo G).edges[σ' (G.owner.length + 2)]).dst ≠ G.owner.length := by
        omega
      have hs : stepBack = e_n1 := by simp only [stepBack, ite_eq_right hne]
      rw [getElem_fin_congr_hd hs, h_in1, h1]; exact ⟨rfl, rfl⟩
  let ρ' : ℕ → Fin (ensureOutDegTwo G).edges.length := fun t ↦
    if t < k then ⟨(ρ t).1, Nat.lt_of_lt_of_le (ρ t).2 (by simp [ensureOutDegTwo])⟩
    else if t = k then σ' (G.edges[ρ k]).src
    else if t = k + 1 then e_n
    else if (t - k) % 2 = 0 then σ' (G.owner.length + 2)
    else stepBack
  have hρ'_lt : ∀ t < k, (ensureOutDegTwo G).edges[ρ' t] = G.edges[ρ t] := fun t ht ↦ by
    have heq : ρ' t =
        ⟨(ρ t).1, Nat.lt_of_lt_of_le (ρ t).2 (by simp [ensureOutDegTwo])⟩ := by
      simp only [ρ', ite_eq_left ht]
    rw [getElem_fin_congr_hd heq]; exact ensureOutDegTwo_edge_lt G (ρ t)
  have hρ'_k : ρ' k = σ' (G.edges[ρ k]).src := by simp [ρ']
  have hρ'_k1 : ρ' (k + 1) = e_n := by
    have h1 : ¬ (k + 1 < k) := by omega
    have h2 : k + 1 ≠ k := by omega
    simp only [ρ', ite_eq_right h1, ite_eq_right h2, ↓reduceIte]
  have hρ'_ev : ∀ d ≥ 1, ρ' (k + 2 * d) = σ' (G.owner.length + 2) := fun d hd ↦ by
    have h1 : ¬ (k + 2 * d < k) := by omega
    have h2 : k + 2 * d ≠ k := by omega
    have h3 : k + 2 * d ≠ k + 1 := by omega
    have h4 : (k + 2 * d - k) % 2 = 0 := by omega
    simp only [ρ', ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
  have hρ'_odd : ∀ d ≥ 1, ρ' (k + 2 * d + 1) = stepBack := fun d hd ↦ by
    have h1 : ¬ (k + 2 * d + 1 < k) := by omega
    have h2 : k + 2 * d + 1 ≠ k := by omega
    have h3 : k + 2 * d + 1 ≠ k + 1 := by omega
    have h4 : (k + 2 * d + 1 - k) % 2 ≠ 0 := by omega
    simp only [ρ', ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have h0 : G.owner.getD (G.edges[ρ 0]).src false = true := by simpa [hk0'] using hk.1
    rw [hplay.1] at h0
    have hi := hG.2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1, Option.getD_some] at hi h0
    rw [hi] at h0; exact Bool.false_ne_true h0
  have hplay' : (ensureOutDegTwo G).IsPlay ρ' := by
    refine ⟨by rw [hρ'_lt 0 hk_pos]; exact hplay.1, fun t ↦ ?_⟩
    by_cases h1 : t + 1 < k
    · rw [hρ'_lt (t + 1) h1, hρ'_lt t (by omega)]; exact hplay.2 t
    · by_cases h2 : t + 1 = k
      · rw [getElem_fin_congr_hd (congrArg ρ' h2), getElem_fin_congr_hd hρ'_k,
          hρ'_lt t (by omega), hσ'_k_src]
        have hstep : (G.edges[ρ k]).src = (G.edges[ρ t]).dst := by
          rw [getElem_fin_congr_hd (congrArg ρ h2.symm)]; exact hplay.2 t
        exact hstep
      · by_cases h3 : t = k
        · subst h3
          rw [getElem_fin_congr_hd hρ'_k1, getElem_fin_congr_hd hρ'_k, hσ'_k_dst, h_in]
        · by_cases h4 : t = k + 1
          · subst h4
            rw [getElem_fin_congr_hd (congrArg ρ' (show k + 1 + 1 = k + 2 * 1 by omega)),
              getElem_fin_congr_hd (hρ'_ev 1 le_rfl), getElem_fin_congr_hd hρ'_k1, h_in]
            exact hσ'_n2_src
          · by_cases hev : (t - k) % 2 = 0
            · set d := (t - k) / 2
              have hd1 : 1 ≤ d := by omega
              have ht_eq : t = k + 2 * d := by omega
              rw [getElem_fin_congr_hd (congrArg ρ' (show t + 1 = k + 2 * d + 1 by omega)),
                getElem_fin_congr_hd (hρ'_odd d hd1),
                getElem_fin_congr_hd (congrArg ρ' ht_eq),
                getElem_fin_congr_hd (hρ'_ev d hd1)]
              exact hsb.1
            · set d := (t - k) / 2
              have hd1 : 1 ≤ d := by omega
              have ht_eq : t = k + 2 * d + 1 := by omega
              rw [getElem_fin_congr_hd (congrArg ρ' (show t + 1 = k + 2 * (d + 1) by omega)),
                getElem_fin_congr_hd (hρ'_ev (d + 1) (by omega)),
                getElem_fin_congr_hd (congrArg ρ' ht_eq),
                getElem_fin_congr_hd (hρ'_odd d hd1), hsb.2]
              exact hσ'_n2_src
  have hfol' : ∀ t, (ensureOutDegTwo G).owner.getD ((ensureOutDegTwo G).edges[ρ' t]).src false =
      true → ρ' t = σ' ((ensureOutDegTwo G).edges[ρ' t]).src := by
    intro t ho
    by_cases h1 : t < k
    · rw [hρ'_lt t h1] at ho ⊢
      have hv := (hG.2.2.1 (G.edges[ρ t]) (List.getElem_mem _)).1
      rw [ensureOutDegTwo_owner_lt G hv false] at ho
      apply Fin.ext
      have hρ't : (ρ' t).1 = (ρ t).1 := by simp [ρ', h1]
      exact hρ't.trans (hfol_lt t ho (hmin t h1 ho))
    · by_cases h2 : t = k
      · subst h2
        have hs : ((ensureOutDegTwo G).edges[ρ' k]).src = (G.edges[ρ k]).src := by
          rw [getElem_fin_congr_hd hρ'_k, hσ'_k_src]
        exact hρ'_k.trans (congrArg σ' hs.symm)
      · by_cases h3 : t = k + 1
        · exfalso; subst h3
          rw [getElem_fin_congr_hd hρ'_k1, h_in] at ho
          dsimp only at ho; rw [hsinkO.1] at ho; exact Bool.false_ne_true ho
        · by_cases hev : (t - k) % 2 = 0
          · set d := (t - k) / 2
            have hd1 : 1 ≤ d := by omega
            have ht_eq : t = k + 2 * d := by omega
            have hs : ((ensureOutDegTwo G).edges[ρ' t]).src = G.owner.length + 2 := by
              rw [getElem_fin_congr_hd (congrArg ρ' ht_eq),
                getElem_fin_congr_hd (hρ'_ev d hd1), hσ'_n2_src]
            exact (congrArg ρ' ht_eq).trans ((hρ'_ev d hd1).trans (congrArg σ' hs.symm))
          · exfalso
            set d := (t - k) / 2
            have hd1 : 1 ≤ d := by omega
            have ht_eq : t = k + 2 * d + 1 := by omega
            rw [getElem_fin_congr_hd (congrArg ρ' ht_eq),
              getElem_fin_congr_hd (hρ'_odd d hd1), hsb.1] at ho
            rcases hσ'_n2_dst with h0 | h0
            · rw [h0, hsinkO.1] at ho; exact Bool.false_ne_true ho
            · rw [h0, hsinkO.2.1] at ho; exact Bool.false_ne_true ho
  have htrap_res := ensureOutDegTwo_sink_trap hG hplay'
    (k := k) (by rw [getElem_fin_congr_hd hρ'_k, hσ'_k_dst])
  exact htrap_res.2.2 (hσ'w ρ' hplay' hfol' htrap_res.2.1)

private theorem ensureOutDegTwo_eveWins_mp {G : TwoDimParityGame} (hG : G.WellFormed)
    (hW : (ensureOutDegTwo G).EveWins) : G.EveWins := by
  classical
  have hwf' := ensureOutDegTwo_wellFormed hG
  have hlen' := ensureOutDegTwo_owner_length G
  rw [(ensureOutDegTwo G).eveWins_iff_exists_positional hwf'] at hW
  rw [G.eveWins_iff_exists_positional hG]
  obtain ⟨σ', hσ'v, hσ'w⟩ := hW
  have hdef_old : 0 < G.edges.length := by
    obtain ⟨e, he, _⟩ := hG.2.2.2 G.init hG.1; exact List.length_pos_of_mem he
  let σG : ℕ → Fin G.edges.length := fun v ↦
    if h : (σ' v).1 < G.edges.length then ⟨(σ' v).1, h⟩
    else if hv : v < G.owner.length then
      (by obtain ⟨e, he, hs⟩ := hG.2.2.2 v hv
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
          exact ⟨⟨i, hi⟩, hs⟩ : ∃ i : Fin G.edges.length, (G.edges[i]).src = v).choose
    else ⟨0, hdef_old⟩
  refine ⟨σG, ?_, ?_⟩
  · intro v hv ho
    dsimp only [σG]
    split_ifs with hlt
    · have hv' : v < (ensureOutDegTwo G).owner.length := by rw [hlen']; omega
      have ho' : (ensureOutDegTwo G).owner.getD v false = true := by
        rwa [ensureOutDegTwo_owner_lt G hv false]
      have h1 := hσ'v v hv' ho'
      have h2 := ensureOutDegTwo_edge_lt G ⟨(σ' v).1, hlt⟩
      rw [Fin.getElem_fin] at h1
      rwa [h2] at h1
    · exact (by obtain ⟨e, he, hs⟩ := hG.2.2.2 v hv
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
                exact ⟨⟨i, hi⟩, hs⟩ : ∃ i : Fin G.edges.length, (G.edges[i]).src = v).choose_spec
  · intro ρ hplay hfol hsat1
    have hfol_lt : ∀ t, G.owner.getD (G.edges[ρ t]).src false = true →
        (σ' (G.edges[ρ t]).src).1 < G.edges.length → (ρ t).1 = (σ' (G.edges[ρ t]).src).1 := by
      intro t ho hlt
      have hft := hfol t ho
      simp only [σG, dite_eq_left hlt] at hft
      exact congrArg Fin.val hft
    have hstay := ensureOutDegTwo_pos_stay hG σ' hσ'v hσ'w ρ hplay hfol_lt
    let ρ' : ℕ → Fin (ensureOutDegTwo G).edges.length := fun t ↦
      ⟨(ρ t).1, Nat.lt_of_lt_of_le (ρ t).2 (by simp [ensureOutDegTwo])⟩
    have hedge' : ∀ t, (ensureOutDegTwo G).edges[ρ' t] = G.edges[ρ t] := fun t ↦
      ensureOutDegTwo_edge_lt G (ρ t)
    have hplay' : (ensureOutDegTwo G).IsPlay ρ' :=
      ⟨by rw [hedge' 0]; exact hplay.1,
       fun t ↦ by rw [hedge' (t + 1), hedge' t]; exact hplay.2 t⟩
    have hfol' : ∀ t, (ensureOutDegTwo G).owner.getD ((ensureOutDegTwo G).edges[ρ' t]).src false =
        true → ρ' t = σ' ((ensureOutDegTwo G).edges[ρ' t]).src := by
      intro t ho
      rw [hedge' t] at ho ⊢
      have hv := (hG.2.2.1 (G.edges[ρ t]) (List.getElem_mem _)).1
      rw [ensureOutDegTwo_owner_lt G hv false] at ho
      exact Fin.ext (hfol_lt t ho (hstay t ho))
    have hsat1' : SatisfiesParity fun t ↦ ((ensureOutDegTwo G).edges[ρ' t]).prio1 := by
      convert hsat1 using 1; ext t; rw [hedge' t]
    have hsat2' := hσ'w ρ' hplay' hfol' hsat1'
    convert hsat2' using 1; ext t; rw [hedge' t]

private theorem ensureOutDegTwo_eveWins_mpr {G : TwoDimParityGame} (hG : G.WellFormed)
    (hW : G.EveWins) : (ensureOutDegTwo G).EveWins := by
  classical
  have hwf' := ensureOutDegTwo_wellFormed hG
  have hlen' := ensureOutDegTwo_owner_length G
  have hsinkO := ensureOutDegTwo_owner_sink G false
  rw [(ensureOutDegTwo G).eveWins_iff_exists_positional hwf']
  rw [G.eveWins_iff_exists_positional hG] at hW
  obtain ⟨σG, hσGv, hσGw⟩ := hW
  obtain ⟨i_n2, hi_n2, h_in2_raw⟩ := List.mem_iff_getElem.mp
    ((ensureOutDegTwo_mem_edges_iff G _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  let e_n2 : Fin (ensureOutDegTwo G).edges.length := ⟨i_n2, hi_n2⟩
  have h_in2 : (ensureOutDegTwo G).edges[e_n2] =
      { src := G.owner.length + 2, dst := G.owner.length, prio1 := 2, prio2 := 1 } := h_in2_raw
  let σ' : ℕ → Fin (ensureOutDegTwo G).edges.length := fun v ↦
    if v < G.owner.length then
      ⟨(σG v).1, Nat.lt_of_lt_of_le (σG v).2 (by simp [ensureOutDegTwo])⟩
    else e_n2
  refine ⟨σ', ?_, ?_⟩
  · intro v hv ho
    rw [hlen'] at hv
    by_cases hlt : v < G.owner.length
    · have heq : σ' v =
          ⟨(σG v).1, Nat.lt_of_lt_of_le (σG v).2 (by simp [ensureOutDegTwo])⟩ := by
        simp [σ', hlt]
      rw [getElem_fin_congr_hd heq, Fin.getElem_fin, ensureOutDegTwo_edge_lt G (σG v)]
      exact hσGv v hlt (by rwa [ensureOutDegTwo_owner_lt G hlt false] at ho)
    · have heq : σ' v = e_n2 := by simp [σ', hlt]
      rw [getElem_fin_congr_hd heq, h_in2]
      have hcases : v = G.owner.length ∨ v = G.owner.length + 1 ∨ v = G.owner.length + 2 := by
        omega
      rcases hcases with rfl | rfl | rfl
      · rw [hsinkO.1] at ho; exact absurd ho (by decide)
      · rw [hsinkO.2.1] at ho; exact absurd ho (by decide)
      · rfl
  · intro ρ' hplay' hfol' hsat1'
    have hall_old : ∀ t, (ρ' t).1 < G.edges.length ∧
        ((ensureOutDegTwo G).edges[ρ' t]).dst < G.owner.length := by
      intro t
      induction t with
      | zero =>
        have hsrc : ((ensureOutDegTwo G).edges[ρ' 0]).src = G.init := hplay'.1
        have hlt : ((ensureOutDegTwo G).edges[ρ' 0]).src < G.owner.length := hsrc ▸ hG.1
        have ho : (ensureOutDegTwo G).owner.getD ((ensureOutDegTwo G).edges[ρ' 0]).src false =
            false := by
          rw [hsrc, ensureOutDegTwo_owner_lt G hG.1 false]
          have h0 := hG.2.1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1, Option.getD_some] at h0 ⊢
          exact h0
        have hmem_old : (ρ' 0).1 < G.edges.length := by
          by_contra hge
          rcases ensureOutDegTwo_edge_ge G (ρ' 0) (by omega) with
            ⟨v, hv, hov, heq⟩ | heq | heq | heq | heq
          · rw [heq] at ho; dsimp only at ho
            rw [ensureOutDegTwo_owner_lt G hv false, hov] at ho
            exact Bool.false_ne_true ho.symm
          · rw [heq] at hlt; dsimp only at hlt; omega
          · rw [heq] at hlt; dsimp only at hlt; omega
          · rw [heq] at hlt; dsimp only at hlt; omega
          · rw [heq] at hlt; dsimp only at hlt; omega
        refine ⟨hmem_old, ?_⟩
        rw [Fin.getElem_fin, ensureOutDegTwo_edge_lt G ⟨(ρ' 0).1, hmem_old⟩]
        exact (hG.2.2.1 _ (List.getElem_mem hmem_old)).2.1
      | succ t ih =>
        have hsrc_lt : ((ensureOutDegTwo G).edges[ρ' (t + 1)]).src < G.owner.length := by
          rw [hplay'.2 t]; exact ih.2
        by_cases ho : (ensureOutDegTwo G).owner.getD
            ((ensureOutDegTwo G).edges[ρ' (t + 1)]).src false = true
        · have hf := hfol' (t + 1) ho
          have hlt : (ρ' (t + 1)).1 < G.edges.length := by
            have h1 := congrArg Fin.val hf
            rw [h1]; simp only [σ', ite_eq_left hsrc_lt]; exact (σG _).2
          refine ⟨hlt, ?_⟩
          rw [Fin.getElem_fin, ensureOutDegTwo_edge_lt G ⟨(ρ' (t + 1)).1, hlt⟩]
          exact (hG.2.2.1 _ (List.getElem_mem hlt)).2.1
        · have hlt : (ρ' (t + 1)).1 < G.edges.length := by
            by_contra hge
            rcases ensureOutDegTwo_edge_ge G (ρ' (t + 1)) (by omega) with
              ⟨v, hv, hov, heq⟩ | heq | heq | heq | heq
            · rw [heq] at ho; dsimp only at ho
              rw [ensureOutDegTwo_owner_lt G hv false] at ho
              exact ho hov
            · rw [heq] at hsrc_lt; dsimp only at hsrc_lt; omega
            · rw [heq] at hsrc_lt; dsimp only at hsrc_lt; omega
            · rw [heq] at hsrc_lt; dsimp only at hsrc_lt; omega
            · rw [heq] at hsrc_lt; dsimp only at hsrc_lt; omega
          refine ⟨hlt, ?_⟩
          rw [Fin.getElem_fin, ensureOutDegTwo_edge_lt G ⟨(ρ' (t + 1)).1, hlt⟩]
          exact (hG.2.2.1 _ (List.getElem_mem hlt)).2.1
    let ρ : ℕ → Fin G.edges.length := fun t ↦ ⟨(ρ' t).1, (hall_old t).1⟩
    have hedge_eq : ∀ t, (ensureOutDegTwo G).edges[ρ' t] = G.edges[ρ t] := fun t ↦
      ensureOutDegTwo_edge_lt G (ρ t)
    have hplay : G.IsPlay ρ :=
      ⟨by rw [← hedge_eq 0]; exact hplay'.1,
       fun t ↦ by rw [← hedge_eq (t + 1), ← hedge_eq t]; exact hplay'.2 t⟩
    have hfol : ∀ t, G.owner.getD (G.edges[ρ t]).src false = true →
        ρ t = σG (G.edges[ρ t]).src := by
      intro t ho
      have hv := (hG.2.2.1 (G.edges[ρ t]) (List.getElem_mem _)).1
      have ho' : (ensureOutDegTwo G).owner.getD ((ensureOutDegTwo G).edges[ρ' t]).src false =
          true := by
        rw [hedge_eq t, ensureOutDegTwo_owner_lt G hv false]; exact ho
      have hf := hfol' t ho'
      apply Fin.ext
      change (ρ' t).1 = (σG (G.edges[ρ t]).src).1
      rw [hf, hedge_eq t]
      simp only [σ', ite_eq_left hv]
    have hsat1 : SatisfiesParity fun t ↦ (G.edges[ρ t]).prio1 := by
      convert hsat1' using 1; ext t; rw [hedge_eq t]
    have hsat2 := hσGw ρ hplay hfol hsat1
    convert hsat2 using 1; ext t; rw [hedge_eq t]

/-- `ensureOutDegTwo G` preserves `WellFormed`, `IsGood`, and `EveWins`, and satisfies
`HasEveOutDegTwo`. -/
theorem ensureOutDegTwo_spec {G : TwoDimParityGame} (hG : G.WellFormed) (hGood : G.IsGood) :
    (ensureOutDegTwo G).WellFormed ∧ (ensureOutDegTwo G).IsGood ∧
      HasEveOutDegTwo (ensureOutDegTwo G) ∧
      ((ensureOutDegTwo G).EveWins ↔ G.EveWins) :=
  ⟨ensureOutDegTwo_wellFormed hG, ensureOutDegTwo_isGood hG hGood,
    ensureOutDegTwo_hasEveOutDegTwo hG,
    ⟨ensureOutDegTwo_eveWins_mp hG, ensureOutDegTwo_eveWins_mpr hG⟩⟩

/-- `ensureOutDegTwo` is computable in polynomial time. -/
theorem computableInPolyTime_ensureOutDegTwo :
    ComputableInPolyTime ensureOutDegTwo encTwoDimParityGame encTwoDimParityGame := by
  unfold ensureOutDegTwo
  have hown : ComputableInPolyTime TwoDimParityGame.owner encTwoDimParityGame encBits := by fun_prop
  have hinit : ComputableInPolyTime TwoDimParityGame.init encTwoDimParityGame encUnary := by
    fun_prop
  have hedges : ComputableInPolyTime TwoDimParityGame.edges encTwoDimParityGame
      (encList encTwoDimEdge) := by fun_prop
  have hm1 : ComputableInPolyTime TwoDimParityGame.maxPrio1 encTwoDimParityGame encNat := by
    fun_prop
  have hm2 : ComputableInPolyTime TwoDimParityGame.maxPrio2 encTwoDimParityGame encNat := by
    fun_prop
  have hn : ComputableInPolyTime (fun G : TwoDimParityGame ↦ G.owner.length)
      encTwoDimParityGame encUnary := (ComputableInPolyTime.length encBool).comp hown
  have hn1 := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hn2 := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 2)
  have hesc : ComputableInPolyTime (fun G : TwoDimParityGame ↦
      ((List.range G.owner.length).filter fun v ↦ G.owner.getD v false).map fun v ↦
        { src := v, dst := G.owner.length, prio1 := 0, prio2 := 1 : TwoDimEdge })
      encTwoDimParityGame (encList encTwoDimEdge) := by
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (G : TwoDimParityGame) (v : ℕ) ↦ G.owner.getD v false)
      (ComputableInPolyTime.range.comp hn)
      (ComputableInPolyTime.bitsGetDWithInput
        (hown.comp (ComputableInPolyTime.fst encTwoDimParityGame encUnary))
        (ComputableInPolyTime.snd encTwoDimParityGame encUnary) false)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hG := ComputableInPolyTime.fst encTwoDimParityGame encUnary
    have hv := ComputableInPolyTime.snd encTwoDimParityGame encUnary
    exact computableInPolyTime_twoDimEdge_mk hv (hn.comp hG)
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1)
  have hsink : ComputableInPolyTime (fun G : TwoDimParityGame ↦
      [ { src := G.owner.length, dst := G.owner.length + 2, prio1 := 2, prio2 := 1 }
      , { src := G.owner.length + 1, dst := G.owner.length + 2, prio1 := 2, prio2 := 1 }
      , { src := G.owner.length + 2, dst := G.owner.length, prio1 := 2, prio2 := 1 }
      , { src := G.owner.length + 2, dst := G.owner.length + 1, prio1 := 2, prio2 := 1 } ])
      encTwoDimParityGame (encList encTwoDimEdge) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_twoDimEdge_mk hn hn2
        (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.cons'
        (computableInPolyTime_twoDimEdge_mk hn1 hn2
          (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_twoDimEdge_mk hn2 hn
            (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.cons'
            (computableInPolyTime_twoDimEdge_mk hn2 hn1
              (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.const []))))
  exact computableInPolyTime_twoDimParityGame_mk
    (ComputableInPolyTime.bitsAppend hown (ComputableInPolyTime.const [false, false, true]))
    hinit
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hedges hesc) hsink)
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_le' hm1 (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 2) hm1)
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_le' hm2 (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 1) hm2)

end Papers.arxiv_2310_13498
