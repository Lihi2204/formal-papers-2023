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
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2310_13498.Encodings
public import Papers.arxiv_2310_13498.GoodTwoDimHardness
public import Papers.arxiv_2310_13498.OneTokenNP
public import Papers.arxiv_2310_13498.OutDegGadget
public import Papers.arxiv_2310_13498.SimulationGadget
public import Papers.arxiv_2310_13498.SimulationHardness
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of History-Determinism and Token Games (§4.2)

Formalizes Section 4.2 (`lem:hd-is-np-hard`, `lemma:token-games-are-hard`, `thm:HD-is-NP-hard`) of
Keya Prakash, *"Checking History-Determinism is NP-hard for Parity Automata"* (`arXiv:2310.13498`).

## Main results

* `Papers.arxiv_2310_13498.language_buildH_eq_buildD`:
  `(buildH G).language = (buildD G).language` for well-formed good `G` with `HasEveOutDegTwo G`.
* `Papers.arxiv_2310_13498.buildH_five_way_equiv`: five-way equivalence between `G.EveWins`,
  `Simulates (buildH G) (buildD G)`, `IsHistoryDeterministic (buildH G)`,
  `EveWinsTokenGame 2 (buildH G)`, and `EveWinsTokenGame 1 (buildH G)`.
* `Papers.arxiv_2310_13498.historyDeterministic_npHard` (`lem:hd-is-np-hard`),
  `Papers.arxiv_2310_13498.oneTokenGameWin_npHard`,
  `Papers.arxiv_2310_13498.twoTokenGameWin_npHard` (`lemma:token-games-are-hard`),
  `Papers.arxiv_2310_13498.oneTokenGameWin_npComplete`,
  `Papers.arxiv_2310_13498.hd_and_token_games_hardness` (`thm:HD-is-NP-hard`).
-/

public section

namespace Papers.arxiv_2310_13498

open Filter Turing.MultiTapeTM Cslib.Complexity Cslib

private theorem getElem_fin_congr_hd {α : Type*} {l : List α} {i j : Fin l.length} (h : i = j) :
    l[i] = l[j] := by subst h; rfl

/-! ### Language Equality `L(H) = L(D)` (§4.2, `main.tex:470`) -/

private theorem buildH_d_closed {G : TwoDimParityGame} (hG : G.WellFormed)
    {w : ωSequence (Fin (buildH G).alphabetSize)} {r : ℕ → Fin (buildH G).trans.length}
    (hr : (buildH G).IsRun w r) (t : ℕ) (hlt : ((buildH G).trans[r t]).src < 2 * G.owner.length) :
    ((buildH G).trans[r t]) ∈ (buildD G).trans ∧
    ((buildH G).trans[r (t + 1)]).src < 2 * G.owner.length := by
  have hDwf := buildD_wellFormed hG
  have hmem : (buildH G).trans[r t] ∈ (buildH G).trans := by
    rw [Fin.getElem_fin]; exact List.getElem_mem (r t).2
  rcases (buildH_mem_trans_iff G _).mp hmem with hDt |
    ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, _, _, _, heq⟩
  · refine ⟨hDt, ?_⟩
    rw [hr.2.2 t]
    exact (hDwf.2.2.2.2.1 _ hDt).2.2.1
  · exfalso; rw [heq] at hlt; dsimp only at hlt; omega
  · exfalso; rw [heq] at hlt; dsimp only at hlt; omega
  · exfalso; rw [heq] at hlt; dsimp only at hlt; omega
  · exfalso; rw [heq] at hlt; dsimp only at hlt; omega

private theorem buildH_honest_inv {G : TwoDimParityGame} (hG : G.WellFormed)
    {w : ωSequence (Fin (buildH G).alphabetSize)} {r : ℕ → Fin (buildH G).trans.length}
    (hr : (buildH G).IsRun w r) (T : ℕ)
    (hge : ∀ t < T, 2 * G.owner.length ≤ ((buildH G).trans[r t]).src) :
    ∀ t < T,
      (t % 3 = 0 → ∃ i : Fin G.edges.length, G.owner.getD (G.edges[i]).src false = false ∧
        (buildH G).trans[r t] =
          { src := 2 * G.owner.length + (G.edges[i]).src, sym := i.1,
            dst := 2 * G.owner.length + (G.edges[i]).dst, prio := (G.edges[i]).prio2 }) ∧
      (t % 3 = 1 → ∃ i : Fin G.edges.length, G.owner.getD (G.edges[i]).src false = true ∧
        (buildH G).trans[r t] =
          { src := 2 * G.owner.length + (G.edges[i]).src, sym := G.edges.length,
            dst := 3 * G.owner.length + i.1, prio := 0 }) ∧
      (t % 3 = 2 → ∃ i : Fin G.edges.length, G.owner.getD (G.edges[i]).src false = true ∧
        ((buildH G).trans[r t] =
            { src := 3 * G.owner.length + i.1, sym := i.1,
              dst := 2 * G.owner.length + (G.edges[i]).dst, prio := (G.edges[i]).prio2 } ∨
         ∃ j : Fin G.edges.length, (G.edges[j]).src = (G.edges[i]).src ∧ j ≠ i ∧
            (buildH G).trans[r t] =
              { src := 3 * G.owner.length + i.1, sym := j.1,
                dst := (G.edges[j]).dst, prio := (G.edges[j]).prio2 })) := by
  have hDwf := buildD_wellFormed hG
  intro t
  induction t with
  | zero =>
    intro h0
    have hsrc : ((buildH G).trans[r 0]).src = 2 * G.owner.length + G.init := hr.1
    have hinit0 : G.owner.getD G.init false = false := by
      have h := hG.2.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1, Option.getD_some] at h ⊢
      exact h
    have hmem : (buildH G).trans[r 0] ∈ (buildH G).trans := by
      rw [Fin.getElem_fin]; exact List.getElem_mem (r 0).2
    rcases (buildH_mem_trans_iff G _).mp hmem with hDt |
      ⟨i, ho, heq⟩ | ⟨i, ho, heq⟩ | ⟨i, _, heq⟩ | ⟨i, _, _, _, _, heq⟩
    · exfalso; have hlt := (hDwf.2.2.2.2.1 _ hDt).1; change _ < 2 * G.owner.length at hlt; omega
    · exact ⟨fun _ ↦ ⟨i, ho, heq⟩, fun h ↦ by omega, fun h ↦ by omega⟩
    · exfalso; rw [heq] at hsrc; dsimp only at hsrc
      have : (G.edges[i]).src = G.init := by omega
      rw [this, hinit0] at ho; exact Bool.false_ne_true ho
    · exfalso; rw [heq] at hsrc; dsimp only at hsrc; have := hG.1; omega
    · exfalso; rw [heq] at hsrc; dsimp only at hsrc; have := hG.1; omega
  | succ t ih =>
    intro htT
    have ih' := ih (by omega)
    have hlink := hr.2.2 t
    have hget1 := hge (t + 1) htT
    have hmem : (buildH G).trans[r (t + 1)] ∈ (buildH G).trans := by
      rw [Fin.getElem_fin]; exact List.getElem_mem (r (t + 1)).2
    rcases (buildH_mem_trans_iff G _).mp hmem with hDt |
      ⟨i, ho, heq⟩ | ⟨i, ho, heq⟩ | ⟨i, ho, heq⟩ | ⟨i, j, ho, hsrcj, hne, heq⟩
    · exfalso; have hlt := (hDwf.2.2.2.2.1 _ hDt).1; change _ < 2 * G.owner.length at hlt; omega
    · have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exfalso; obtain ⟨i0, ho0, heq0⟩ := ih'.1 h0
        rw [heq, heq0] at hlink; dsimp only at hlink
        have hd := (hG.2.2.1 (G.edges[i0]) (List.getElem_mem _)).2.2.1
        have : (G.edges[i]).src = (G.edges[i0]).dst := by omega
        rw [← this, ho, ho0] at hd; exact hd rfl
      · exfalso; obtain ⟨i0, _, heq0⟩ := ih'.2.1 h1
        have := (hG.2.2.1 (G.edges[i]) (List.getElem_mem _)).1
        rw [heq, heq0] at hlink; dsimp only at hlink; omega
      · exact ⟨fun _ ↦ ⟨i, ho, heq⟩, fun h ↦ by omega, fun h ↦ by omega⟩
    · have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exact ⟨fun h ↦ by omega, fun _ ↦ ⟨i, ho, heq⟩, fun h ↦ by omega⟩
      · exfalso; obtain ⟨i0, _, heq0⟩ := ih'.2.1 h1
        have := (hG.2.2.1 (G.edges[i]) (List.getElem_mem _)).1
        rw [heq, heq0] at hlink; dsimp only at hlink; omega
      · exfalso; obtain ⟨i0, ho0, heq0 | ⟨j0, _, _, heq0⟩⟩ := ih'.2.2 h2
        · rw [heq, heq0] at hlink; dsimp only at hlink
          have hd := (hG.2.2.1 (G.edges[i0]) (List.getElem_mem _)).2.2.1
          have : (G.edges[i]).src = (G.edges[i0]).dst := by omega
          rw [← this, ho, ho0] at hd; exact hd rfl
        · rw [heq, heq0] at hlink; dsimp only at hlink
          have := (hG.2.2.1 (G.edges[j0]) (List.getElem_mem _)).2.1; omega
    · have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exfalso; obtain ⟨i0, _, heq0⟩ := ih'.1 h0
        have := (hG.2.2.1 (G.edges[i0]) (List.getElem_mem _)).2.1
        rw [heq, heq0] at hlink; dsimp only at hlink; omega
      · exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨i, ho, Or.inl heq⟩⟩
      · exfalso; obtain ⟨i0, _, heq0 | ⟨j0, _, _, heq0⟩⟩ := ih'.2.2 h2
        · have := (hG.2.2.1 (G.edges[i0]) (List.getElem_mem _)).2.1
          rw [heq, heq0] at hlink; dsimp only at hlink; omega
        · have := (hG.2.2.1 (G.edges[j0]) (List.getElem_mem _)).2.1
          rw [heq, heq0] at hlink; dsimp only at hlink; omega
    · have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exfalso; obtain ⟨i0, _, heq0⟩ := ih'.1 h0
        have := (hG.2.2.1 (G.edges[i0]) (List.getElem_mem _)).2.1
        rw [heq, heq0] at hlink; dsimp only at hlink; omega
      · exact ⟨fun h ↦ by omega, fun h ↦ by omega,
          fun _ ↦ ⟨i, ho, Or.inr ⟨j, hsrcj, hne, heq⟩⟩⟩
      · exfalso; obtain ⟨i0, _, heq0 | ⟨j0, _, _, heq0⟩⟩ := ih'.2.2 h2
        · have := (hG.2.2.1 (G.edges[i0]) (List.getElem_mem _)).2.1
          rw [heq, heq0] at hlink; dsimp only at hlink; omega
        · have := (hG.2.2.1 (G.edges[j0]) (List.getElem_mem _)).2.1
          rw [heq, heq0] at hlink; dsimp only at hlink; omega

private theorem language_buildH_sub_buildD_jump {G : TwoDimParityGame} (hG : G.WellFormed)
    {w : ωSequence (Fin (buildH G).alphabetSize)} {r : ℕ → Fin (buildH G).trans.length}
    (hr : (buildH G).IsRun w r) (hpar : SatisfiesParity fun n ↦ ((buildH G).trans[r n]).prio)
    (hjump : ∃ T, ((buildH G).trans[r T]).src < 2 * G.owner.length) :
    w ∈ (buildD G).language := by
  classical
  set n := G.owner.length
  set m := G.edges.length
  have hex_dEdge : ∀ i : Fin m, ∃ idx : Fin (buildD G).trans.length,
      (buildD G).trans[idx] =
        if G.owner.getD (G.edges[i]).src false then
          { src := (G.edges[i]).src, sym := i.1, dst := (G.edges[i]).dst,
            prio := (G.edges[i]).prio1 }
        else
          { src := (G.edges[i]).src, sym := i.1, dst := n + (G.edges[i]).dst,
            prio := (G.edges[i]).prio1 } := fun i ↦ by
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem ((buildD_mem_trans_iff G _).mpr (Or.inl ⟨i, rfl⟩))
    exact ⟨⟨k, hk⟩, heq⟩
  have hex_dDollar : ∀ v < n, G.owner.getD v false = true →
      ∃ idx : Fin (buildD G).trans.length,
        (buildD G).trans[idx] = { src := n + v, sym := m, dst := v, prio := 0 } :=
    fun v hv ho ↦ by
      obtain ⟨k, hk, heq⟩ :=
        List.getElem_of_mem ((buildD_mem_trans_iff G _).mpr (Or.inr ⟨v, hv, ho, rfl⟩))
      exact ⟨⟨k, hk⟩, heq⟩
  let T := Nat.find hjump
  have hT_lt : ((buildH G).trans[r T]).src < 2 * n := Nat.find_spec hjump
  have hT_min : ∀ t < T, 2 * n ≤ ((buildH G).trans[r t]).src := fun t ht ↦ by
    have := Nat.find_min hjump ht; omega
  have hT_pos : 0 < T := by
    by_contra h0; have hT0 : T = 0 := by omega
    have h0_lt : ((buildH G).trans[r 0]).src < 2 * n := by simpa [hT0] using hT_lt
    rw [hr.1, buildH_init] at h0_lt; omega
  have hD_tail : ∀ t ≥ T, ((buildH G).trans[r t]) ∈ (buildD G).trans := by
    intro t ht
    have hlt : ((buildH G).trans[r t]).src < 2 * n := by
      induction t, ht using Nat.le_induction with
      | base => exact hT_lt
      | succ t _ ih => exact (buildH_d_closed hG hr t ih).2
    exact (buildH_d_closed hG hr t hlt).1
  have hhon := buildH_honest_inv hG hr T hT_min
  have hpref_edge : ∀ t < T, ∃ idx : Fin (buildD G).trans.length,
      ((buildD G).trans[idx]).sym = ((buildH G).trans[r t]).sym ∧
      (t = 0 → ((buildD G).trans[idx]).src = G.init) ∧
      (t % 3 = 0 → ∃ i : Fin m, G.owner.getD (G.edges[i]).src false = false ∧
        ((buildH G).trans[r t]).src = 2 * n + (G.edges[i]).src ∧
        ((buildH G).trans[r t]).dst = 2 * n + (G.edges[i]).dst ∧
        (buildD G).trans[idx] =
          { src := (G.edges[i]).src, sym := i.1, dst := n + (G.edges[i]).dst,
            prio := (G.edges[i]).prio1 }) ∧
      (t % 3 = 1 → ∃ v < n, G.owner.getD v false = true ∧
        ((buildH G).trans[r t]).src = 2 * n + v ∧
        (∃ i : Fin m, (G.edges[i]).src = v ∧ ((buildH G).trans[r t]).dst = 3 * n + i.1) ∧
        (buildD G).trans[idx] = { src := n + v, sym := m, dst := v, prio := 0 }) ∧
      (t % 3 = 2 → ∃ i : Fin m, G.owner.getD (G.edges[i]).src false = true ∧
        ((buildH G).trans[r t]).src = 3 * n + i.1 ∧
        ∃ j : Fin m, (G.edges[j]).src = (G.edges[i]).src ∧
          (((buildH G).trans[r t]).dst = 2 * n + (G.edges[j]).dst ∨
            ((buildH G).trans[r t]).dst = (G.edges[j]).dst) ∧
          (buildD G).trans[idx] =
            { src := (G.edges[j]).src, sym := j.1, dst := (G.edges[j]).dst,
              prio := (G.edges[j]).prio1 }) := by
    intro t ht
    have hi := hhon t ht
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · obtain ⟨i, ho, heq⟩ := hi.1 h0
      refine ⟨(hex_dEdge i).choose, ?_, ?_, ?_, fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [(hex_dEdge i).choose_spec, ho, heq]; rfl
      · intro ht0; subst ht0
        rw [(hex_dEdge i).choose_spec, ho]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hs := hr.1; rw [heq, buildH_init] at hs; dsimp only at hs; omega
      · intro _
        refine ⟨i, ho, by rw [heq], by rw [heq], ?_⟩
        rw [(hex_dEdge i).choose_spec, ho]; rfl
    · obtain ⟨i, ho, heq⟩ := hi.2.1 h1
      have hv := (hG.2.2.1 (G.edges[i]) (List.getElem_mem _)).1
      refine ⟨(hex_dDollar (G.edges[i]).src hv ho).choose, ?_, fun h ↦ by omega,
        fun h ↦ by omega, ?_, fun h ↦ by omega⟩
      · rw [(hex_dDollar _ hv ho).choose_spec, heq]
      · intro _
        exact ⟨(G.edges[i]).src, hv, ho, by rw [heq], ⟨i, rfl, by rw [heq]⟩,
          (hex_dDollar _ hv ho).choose_spec⟩
    · obtain ⟨i, ho, heq | ⟨j, hsrcj, _, heq⟩⟩ := hi.2.2 h2
      · refine ⟨(hex_dEdge i).choose, ?_, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, ?_⟩
        · rw [(hex_dEdge i).choose_spec, ho, heq]; rfl
        · intro _
          refine ⟨i, ho, by rw [heq], i, rfl, Or.inl (by rw [heq]), ?_⟩
          rw [(hex_dEdge i).choose_spec, ho]; rfl
      · have hoj : G.owner.getD (G.edges[j]).src false = true := hsrcj.symm ▸ ho
        refine ⟨(hex_dEdge j).choose, ?_, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, ?_⟩
        · rw [(hex_dEdge j).choose_spec, hoj, heq]; rfl
        · intro _
          refine ⟨i, ho, by rw [heq], j, hsrcj, Or.inr (by rw [heq]), ?_⟩
          rw [(hex_dEdge j).choose_spec, hoj]; rfl
  have htail_idx : ∀ t ≥ T, ∃ idx : Fin (buildD G).trans.length,
      (buildD G).trans[idx] = (buildH G).trans[r t] := fun t ht ↦ by
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem (hD_tail t ht)
    exact ⟨⟨k, hk⟩, heq⟩
  let rD : ℕ → Fin (buildD G).trans.length := fun t ↦
    if h : t < T then (hpref_edge t h).choose else (htail_idx t (by omega)).choose
  have hrD_lt : ∀ t (ht : t < T), rD t = (hpref_edge t ht).choose := fun t ht ↦ by
    simp [rD, dite_eq_left ht]
  have hrD_ge : ∀ t (ht : T ≤ t), (buildD G).trans[rD t] = (buildH G).trans[r t] := fun t ht ↦ by
    have hlt : ¬ (t < T) := by omega
    have heq : rD t = (htail_idx t ht).choose := by simp [rD, dite_eq_right hlt]
    rw [getElem_fin_congr_hd heq]; exact (htail_idx t ht).choose_spec
  refine ⟨rD, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [getElem_fin_congr_hd (hrD_lt 0 hT_pos)]
    exact (hpref_edge 0 hT_pos).choose_spec.2.1 rfl
  · intro t
    by_cases ht : t < T
    · rw [getElem_fin_congr_hd (hrD_lt t ht), (hpref_edge t ht).choose_spec.1]; exact hr.2.1 t
    · rw [hrD_ge t (by omega)]; exact hr.2.1 t
  · intro t
    by_cases ht1 : t + 1 < T
    · have ht : t < T := by omega
      rw [getElem_fin_congr_hd (hrD_lt (t + 1) ht1), getElem_fin_congr_hd (hrD_lt t ht)]
      have hlink := hr.2.2 t
      have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · obtain ⟨i, _, _, hd0, hD0⟩ := (hpref_edge t ht).choose_spec.2.2.1 h0
        obtain ⟨v, _, _, hs1, _, hD1⟩ := (hpref_edge (t + 1) ht1).choose_spec.2.2.2.1 (by omega)
        rw [hD1, hD0]; rw [hs1, hd0] at hlink; dsimp only; omega
      · obtain ⟨v, _, _, _, ⟨i, hisrc, hd1⟩, hD1⟩ := (hpref_edge t ht).choose_spec.2.2.2.1 h1
        obtain ⟨i', _, hs2, j, hjsrc, _, hD2⟩ :=
          (hpref_edge (t + 1) ht1).choose_spec.2.2.2.2 (by omega)
        rw [hD2, hD1]; rw [hs2, hd1] at hlink
        have hii' : i' = i := Fin.ext (by omega)
        subst hii'; dsimp only; exact hjsrc.trans hisrc
      · obtain ⟨_, _, _, j, _, hd2 | hd2, hD2⟩ := (hpref_edge t ht).choose_spec.2.2.2.2 h2
        · obtain ⟨i', _, hs0, _, hD0⟩ := (hpref_edge (t + 1) ht1).choose_spec.2.2.1 (by omega)
          rw [hD0, hD2]; rw [hs0, hd2] at hlink; dsimp only; omega
        · exfalso
          have hsrc_ge := hT_min (t + 1) ht1
          rw [hlink, hd2] at hsrc_ge
          have := (hG.2.2.1 (G.edges[j]) (List.getElem_mem _)).2.1; omega
    · by_cases ht : t < T
      · have hteq : t + 1 = T := by omega
        rw [hrD_ge (t + 1) (by omega), getElem_fin_congr_hd (hrD_lt t ht), hr.2.2 t]
        have hdst_lt : ((buildH G).trans[r t]).dst < 2 * n := by
          rw [← hr.2.2 t, getElem_fin_congr_hd (congrArg r hteq)]; exact hT_lt
        have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · exfalso; obtain ⟨_, _, _, hd0, _⟩ := (hpref_edge t ht).choose_spec.2.2.1 h0; omega
        · exfalso; obtain ⟨_, _, _, _, ⟨_, _, hd1⟩, _⟩ :=
            (hpref_edge t ht).choose_spec.2.2.2.1 h1; omega
        · obtain ⟨_, _, _, j, _, hd2 | hd2, hD2⟩ := (hpref_edge t ht).choose_spec.2.2.2.2 h2
          · exfalso; omega
          · rw [hD2, hd2]
      · rw [hrD_ge (t + 1) (by omega), hrD_ge t (by omega)]; exact hr.2.2 t
  · exact (satisfiesParity_of_eventually_eq (eventually_atTop.mpr ⟨T, fun t ht ↦ by
      rw [hrD_ge t ht]⟩)).mpr hpar

private theorem language_buildH_sub_buildD_honest {G : TwoDimParityGame} (hG : G.WellFormed)
    (hGood : G.IsGood) {w : ωSequence (Fin (buildH G).alphabetSize)}
    {r : ℕ → Fin (buildH G).trans.length} (hr : (buildH G).IsRun w r)
    (hpar : SatisfiesParity fun n ↦ ((buildH G).trans[r n]).prio)
    (hge : ∀ t, 2 * G.owner.length ≤ ((buildH G).trans[r t]).src) :
    w ∈ (buildD G).language := by
  classical
  set n := G.owner.length
  set m := G.edges.length
  have hall := fun t ↦ buildH_honest_inv hG hr (t + 1) (fun s _ ↦ hge s) t (Nat.lt_succ_self t)
  have hhon2 : ∀ k, ∃ i : Fin m, G.owner.getD (G.edges[i]).src false = true ∧
      (buildH G).trans[r (3 * k + 2)] =
        { src := 3 * n + i.1, sym := i.1,
          dst := 2 * n + (G.edges[i]).dst, prio := (G.edges[i]).prio2 } := fun k ↦ by
    obtain ⟨i, ho, heq | ⟨j, _, _, heq⟩⟩ := (hall (3 * k + 2)).2.2 (by omega)
    · exact ⟨i, ho, heq⟩
    · exfalso
      have hge3 := hge (3 * k + 3)
      rw [hr.2.2 (3 * k + 2), heq] at hge3
      have := (hG.2.2.1 (G.edges[j]) (List.getElem_mem _)).2.1; dsimp only at hge3; omega
  let ρ : ℕ → Fin m := fun k ↦
    if k % 2 = 0 then ((hall (3 * (k / 2))).1 (by omega)).choose
    else (hhon2 (k / 2)).choose
  have hρ_ev : ∀ k, (buildH G).trans[r (3 * k)] =
      { src := 2 * n + (G.edges[ρ (2 * k)]).src, sym := (ρ (2 * k)).1,
        dst := 2 * n + (G.edges[ρ (2 * k)]).dst, prio := (G.edges[ρ (2 * k)]).prio2 } :=
    fun k ↦ by
      have hspec := ((hall (3 * k)).1 (by omega)).choose_spec.2
      have hdef : ρ (2 * k) = ((hall (3 * k)).1 (by omega)).choose := by simp [ρ]
      have hc : ∀ a b : Fin m, a = b →
          ({ src := 2 * n + (G.edges[a]).src, sym := a.1,
             dst := 2 * n + (G.edges[a]).dst, prio := (G.edges[a]).prio2 } : Transition) =
          { src := 2 * n + (G.edges[b]).src, sym := b.1,
            dst := 2 * n + (G.edges[b]).dst, prio := (G.edges[b]).prio2 } :=
        fun _ _ h ↦ by subst h; rfl
      exact hspec.trans (hc _ _ hdef.symm)
  have hρ_odd : ∀ k, (buildH G).trans[r (3 * k + 2)] =
      { src := 3 * n + (ρ (2 * k + 1)).1, sym := (ρ (2 * k + 1)).1,
        dst := 2 * n + (G.edges[ρ (2 * k + 1)]).dst,
        prio := (G.edges[ρ (2 * k + 1)]).prio2 } := fun k ↦ by
    have hspec := (hhon2 k).choose_spec.2
    have h1 : (2 * k + 1) / 2 = k := by omega
    have hdef : ρ (2 * k + 1) = (hhon2 k).choose := by simp [ρ, h1]
    have hc : ∀ a b : Fin m, a = b →
        ({ src := 3 * n + a.1, sym := a.1,
           dst := 2 * n + (G.edges[a]).dst, prio := (G.edges[a]).prio2 } : Transition) =
        { src := 3 * n + b.1, sym := b.1,
          dst := 2 * n + (G.edges[b]).dst, prio := (G.edges[b]).prio2 } :=
      fun _ _ h ↦ by subst h; rfl
    exact hspec.trans (hc _ _ hdef.symm)
  have hplay : G.IsPlay ρ := by
    refine ⟨?_, fun k ↦ ?_⟩
    · have h0 : 2 * n + (G.edges[ρ 0]).src = 2 * n + G.init :=
        (congrArg Transition.src (hρ_ev 0)).symm.trans hr.1
      omega
    · by_cases hev : k % 2 = 0
      · have hk : k = 2 * (k / 2) := by omega
        rw [getElem_fin_congr_hd (congrArg ρ (show k + 1 = 2 * (k / 2) + 1 by omega)),
          getElem_fin_congr_hd (congrArg ρ hk)]
        obtain ⟨i, _, hmid⟩ := (hall (3 * (k / 2) + 1)).2.1 (by omega)
        have hl1 := hr.2.2 (3 * (k / 2))
        have hl2 := hr.2.2 (3 * (k / 2) + 1)
        rw [hmid, hρ_ev (k / 2)] at hl1
        rw [hρ_odd (k / 2), hmid] at hl2
        dsimp only at hl1 hl2
        have hi : ρ (2 * (k / 2) + 1) = i := Fin.ext (by omega)
        rw [getElem_fin_congr_hd hi]; omega
      · have hk : k = 2 * (k / 2) + 1 := by omega
        rw [getElem_fin_congr_hd (congrArg ρ (show k + 1 = 2 * (k / 2 + 1) by omega)),
          getElem_fin_congr_hd (congrArg ρ hk)]
        have hl := hr.2.2 (3 * (k / 2) + 2)
        rw [getElem_fin_congr_hd
            (congrArg r (show 3 * (k / 2) + 2 + 1 = 3 * (k / 2 + 1) by omega)),
          hρ_ev (k / 2 + 1), hρ_odd (k / 2)] at hl
        dsimp only at hl; omega
  have hw : w = playWord G ρ := by
    ext t
    have hsym := hr.2.1 t
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h | h | h
    · rw [getElem_fin_congr_hd (congrArg r (show t = 3 * (t / 3) by omega)),
        hρ_ev (t / 3)] at hsym
      change (w t).1 = ((playWord G ρ).get t).1
      rw [playWord_get_mod_zero h]; exact hsym.symm
    · obtain ⟨_, _, hmid⟩ := (hall t).2.1 h
      rw [hmid] at hsym
      change (w t).1 = ((playWord G ρ).get t).1
      rw [playWord_get_mod_one h]; exact hsym.symm
    · rw [getElem_fin_congr_hd (congrArg r (show t = 3 * (t / 3) + 2 by omega)),
        hρ_odd (t / 3)] at hsym
      change (w t).1 = ((playWord G ρ).get t).1
      rw [playWord_get_mod_two h]; exact hsym.symm
  have hsat2 : SatisfiesParity fun k ↦ (G.edges[ρ k]).prio2 :=
    (satisfiesParity_triples (d := G.maxPrio2)
      (fun k ↦ (hG.2.2.1 (G.edges[ρ k]) (List.getElem_mem _)).2.2.2.2)
      (fun k ↦ by rw [hρ_ev k])
      (fun k ↦ by obtain ⟨_, _, hmid⟩ := (hall (3 * k + 1)).2.1 (by omega); rw [hmid])
      (fun k ↦ by rw [hρ_odd k])).mp hpar
  exact (buildD_language_iff hG w).mpr ⟨ρ, hplay, hw, hGood ρ hplay hsat2⟩

private theorem language_buildD_sub_buildH {G : TwoDimParityGame} (hG : G.WellFormed)
    (hDeg : HasEveOutDegTwo G) {w : ωSequence (Fin (buildH G).alphabetSize)}
    (hwD : w ∈ (buildD G).language) : w ∈ (buildH G).language := by
  set n := G.owner.length
  set m := G.edges.length
  obtain ⟨rD, hrD, hparD⟩ := hwD
  obtain ⟨ρ, hplay, hw_eq, _⟩ := (buildD_language_iff hG w).mp ⟨rD, hrD, hparD⟩
  have hinit0 : G.owner.getD (G.edges[ρ 0]).src false = false := by
    rw [hplay.1]
    have h := hG.2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1, Option.getD_some] at h ⊢
    exact h
  have hv1_lt : (G.edges[ρ 1]).src < n := (hG.2.2.1 (G.edges[ρ 1]) (List.getElem_mem _)).1
  have hv1_ho : G.owner.getD (G.edges[ρ 1]).src false = true := by
    rw [hplay.2 0]
    have hne := (hG.2.2.1 (G.edges[ρ 0]) (List.getElem_mem _)).2.2.1
    rw [hinit0] at hne
    cases h : G.owner.getD (G.edges[ρ 0]).dst false <;> simp_all
  obtain ⟨j1, j2, hjne, hj1s, hj2s⟩ := hDeg (G.edges[ρ 1]).src hv1_lt hv1_ho
  have hex_f' : ∃ f' : Fin m, f' ≠ ρ 1 ∧ (G.edges[f']).src = (G.edges[ρ 1]).src := by
    by_cases h : j1 = ρ 1
    · exact ⟨j2, fun h2 ↦ hjne (h.trans h2.symm), hj2s⟩
    · exact ⟨j1, h, hj1s⟩
  obtain ⟨f', hf'ne, hf'src⟩ := hex_f'
  have hf'ho : G.owner.getD (G.edges[f']).src false = true := hf'src.symm ▸ hv1_ho
  obtain ⟨i0, hi0, hi0_eq_raw⟩ := List.getElem_of_mem
    ((buildH_mem_trans_iff G _).mpr (Or.inr (Or.inl ⟨ρ 0, hinit0, rfl⟩)))
  obtain ⟨i1, hi1, hi1_eq_raw⟩ := List.getElem_of_mem
    ((buildH_mem_trans_iff G _).mpr (Or.inr (Or.inr (Or.inl ⟨f', hf'ho, rfl⟩))))
  obtain ⟨i2, hi2, hi2_eq_raw⟩ := List.getElem_of_mem
    ((buildH_mem_trans_iff G _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨f', ρ 1, hf'ho, hf'src.symm, hf'ne.symm, rfl⟩)))))
  let e0 : Fin (buildH G).trans.length := ⟨i0, hi0⟩
  let e1 : Fin (buildH G).trans.length := ⟨i1, hi1⟩
  let e2 : Fin (buildH G).trans.length := ⟨i2, hi2⟩
  have hi0_eq : (buildH G).trans[e0] = _ := hi0_eq_raw
  have hi1_eq : (buildH G).trans[e1] = _ := hi1_eq_raw
  have hi2_eq : (buildH G).trans[e2] = _ := hi2_eq_raw
  have hrD_dst2 : ((buildD G).trans[rD 2]).dst = (G.edges[ρ 1]).dst := by
    have hsym2 : ((buildD G).trans[rD 2]).sym = (ρ 1).1 := by
      rw [hrD.2.1 2, hw_eq]; rfl
    have hmem : (buildD G).trans[rD 2] ∈ (buildD G).trans := by
      rw [Fin.getElem_fin]; exact List.getElem_mem (rD 2).2
    rcases (buildD_mem_trans_iff G _).mp hmem with ⟨i, heq⟩ | ⟨_, _, _, heq⟩
    · have hii : i = ρ 1 := Fin.ext (by
        rw [heq] at hsym2
        cases h : G.owner.getD (G.edges[i]).src false <;> rw [h] at hsym2 <;> simpa using hsym2)
      subst hii; rw [heq, hv1_ho]; rfl
    · exfalso; rw [heq] at hsym2; dsimp only at hsym2; have := (ρ 1).2; omega
  let rH : ℕ → Fin (buildH G).trans.length := fun t ↦
    if t = 0 then e0
    else if t = 1 then e1
    else if t = 2 then e2
    else ⟨(rD t).1, Nat.lt_of_lt_of_le (rD t).2 (buildD_trans_length_le_buildH G)⟩
  have hrH_ge3 : ∀ t ≥ 3, (buildH G).trans[rH t] = (buildD G).trans[rD t] := fun t ht ↦ by
    have hne0 : t ≠ 0 := by omega
    have hne1 : t ≠ 1 := by omega
    have hne2 : t ≠ 2 := by omega
    have heq : rH t =
        ⟨(rD t).1, Nat.lt_of_lt_of_le (rD t).2 (buildD_trans_length_le_buildH G)⟩ := by
      simp [rH, hne0, hne1, hne2]
    rw [getElem_fin_congr_hd heq]
    exact buildH_trans_getElem_of_lt_buildD G (rD t).2
  refine ⟨rH, ⟨?_, ?_, ?_⟩, ?_⟩
  · change ((buildH G).trans[e0]).src = 2 * n + G.init
    rw [hi0_eq]; dsimp only; rw [hplay.1]
  · intro t
    by_cases h0 : t = 0
    · subst h0; change ((buildH G).trans[e0]).sym = (w 0).1; rw [hi0_eq, hw_eq]; rfl
    · by_cases h1 : t = 1
      · subst h1; change ((buildH G).trans[e1]).sym = (w 1).1; rw [hi1_eq, hw_eq]; rfl
      · by_cases h2 : t = 2
        · subst h2; change ((buildH G).trans[e2]).sym = (w 2).1; rw [hi2_eq, hw_eq]; rfl
        · rw [hrH_ge3 t (by omega)]; exact hrD.2.1 t
  · intro t
    by_cases h0 : t = 0
    · subst h0; change ((buildH G).trans[e1]).src = ((buildH G).trans[e0]).dst
      rw [hi1_eq, hi0_eq]; dsimp only; rw [hf'src, hplay.2 0]
    · by_cases h1 : t = 1
      · subst h1; change ((buildH G).trans[e2]).src = ((buildH G).trans[e1]).dst
        rw [hi2_eq, hi1_eq]
      · by_cases h2 : t = 2
        · subst h2; rw [hrH_ge3 3 le_rfl]
          change ((buildD G).trans[rD 3]).src = ((buildH G).trans[e2]).dst
          rw [hi2_eq, hrD.2.2 2, hrD_dst2]
        · rw [hrH_ge3 (t + 1) (by omega), hrH_ge3 t (by omega)]; exact hrD.2.2 t
  · exact (satisfiesParity_of_eventually_eq (eventually_atTop.mpr ⟨3, fun t ht ↦ by
      rw [hrH_ge3 t ht]⟩)).mpr hparD

/-- For every well-formed good 2-D parity game `G` whose Eve vertices have out-degree at least `2`,
`buildH G` and `buildD G` recognize the exact same ω-language (`main.tex:470`). -/
theorem language_buildH_eq_buildD {G : TwoDimParityGame} (hG : G.WellFormed) (hGood : G.IsGood)
    (hDeg : HasEveOutDegTwo G) : (buildH G).language = (buildD G).language := by
  ext w
  constructor
  · rintro ⟨r, hr, hpar⟩
    by_cases hjump : ∃ T, ((buildH G).trans[r T]).src < 2 * G.owner.length
    · exact language_buildH_sub_buildD_jump hG hr hpar hjump
    · push Not at hjump
      exact language_buildH_sub_buildD_honest hG hGood hr hpar hjump
  · exact language_buildD_sub_buildH hG hDeg

/-! ### Five-Way Equivalence and Hardness Theorems (§4.2) -/

private noncomputable def liftLetterToSim (G : TwoDimParityGame) :
    List (Fin (buildH G).alphabetSize × (buildH G).Step) →
      List (Fin (buildD G).alphabetSize × (buildD G).Step × (buildH G).Step) :=
  List.foldl (fun (acc : List (Fin (buildD G).alphabetSize × (buildD G).Step × (buildH G).Step))
      (r : Fin (buildH G).alphabetSize × (buildH G).Step) ↦
    let qD := (buildD G).stepsState (acc.map fun x ↦ x.2.1)
    let sD := (ParityAutomaton.Step.exists_validFrom (buildD G) qD r.1.1).choose
    acc ++ [(r.1.cast (show (buildH G).alphabetSize = (buildD G).alphabetSize from rfl),
      sD, r.2)]) []

private theorem liftLetterToSim_map_H (G : TwoDimParityGame)
    (hist : List (Fin (buildH G).alphabetSize × (buildH G).Step)) :
    ((liftLetterToSim G hist).map fun x ↦ x.2.2) = hist.map Prod.snd := by
  induction hist using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs r ih =>
    simp only [liftLetterToSim, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [ih]

/-- If `buildH G` simulates `buildD G` (and `G` is well-formed, good, with `HasEveOutDegTwo`),
then `buildH G` is history-deterministic. -/
theorem isHistoryDeterministic_buildH_of_simulates {G : TwoDimParityGame} (hG : G.WellFormed)
    (hGood : G.IsGood) (hDeg : HasEveOutDegTwo G) (hsim : Simulates (buildH G) (buildD G)) :
    IsHistoryDeterministic (buildH G) := by
  classical
  obtain ⟨_, σ, hσv, hσw⟩ := hsim
  have hD_det_step : ∀ {q : Option ℕ} {a : ℕ} {s₁ s₂ : (buildD G).Step},
      s₁.ValidFrom q a → s₂.ValidFrom q a → s₁ = s₂ := by
    intro q a s₁ s₂ h1 h2
    cases s₁ with
    | sink =>
      cases s₂ with
      | sink => rfl
      | trans j =>
        cases q with
        | none => rw [ParityAutomaton.Step.validFrom_trans_iff] at h2; exact nomatch h2.1
        | some x =>
          exact absurd ⟨(Option.some.inj h2.1).symm, h2.2⟩ (h1 _ (List.getElem_mem j.2))
    | trans i =>
      cases s₂ with
      | sink =>
        cases q with
        | none => rw [ParityAutomaton.Step.validFrom_trans_iff] at h1; exact nomatch h1.1
        | some x =>
          exact absurd ⟨(Option.some.inj h1.1).symm, h1.2⟩ (h2 _ (List.getElem_mem i.2))
      | trans j =>
        have htr := buildD_isDeterministic G _ (List.getElem_mem i.2) _ (List.getElem_mem j.2)
          (Option.some.inj (h1.1.symm.trans h2.1)) (h1.2.trans h2.2.symm)
        have hnod := (buildD_wellFormed hG).2.2.2.2.2
        have hlen : ((buildD G).trans.map fun t ↦ (t.src, t.sym, t.dst)).length =
            (buildD G).trans.length := List.length_map _
        let mapped := (buildD G).trans.map fun t ↦ (t.src, t.sym, t.dst)
        have heq : mapped[i.1]'(by dsimp only [mapped]; rw [hlen]; exact i.2) =
            mapped[j.1]'(by dsimp only [mapped]; rw [hlen]; exact j.2) := by
          simp only [mapped, List.getElem_map, htr]
        exact congrArg ParityAutomaton.Step.trans
          (Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp heq))
  let σL : LetterStrategy (buildH G) := fun hist a ↦
    let sh := liftLetterToSim G hist
    let qD := (buildD G).stepsState (sh.map fun x ↦ x.2.1)
    let sD := (ParityAutomaton.Step.exists_validFrom (buildD G) qD a.1).choose
    σ sh a sD
  refine ⟨σL, ?_, ?_⟩
  · intro hist a
    have hv := hσv (liftLetterToSim G hist) a _
      (ParityAutomaton.Step.exists_validFrom (buildD G) _ a.1).choose_spec
    rwa [liftLetterToSim_map_H G hist] at hv
  · intro w ρH hrunH hfolH hwH
    have hwD : w ∈ (buildD G).language := by rwa [← language_buildH_eq_buildD hG hGood hDeg]
    obtain ⟨rD, hrD, hparD⟩ := hwD
    let wD : ωSequence (Fin (buildD G).alphabetSize) :=
      ⟨fun t ↦ (w t).cast (show (buildH G).alphabetSize = (buildD G).alphabetSize from rfl)⟩
    let pref : ℕ → List (Fin (buildH G).alphabetSize × (buildH G).Step) := fun n ↦
      List.ofFn fun i : Fin n ↦ (w i.1, ρH i.1)
    let ρD : ℕ → (buildD G).Step := fun n ↦ .trans (rD n)
    have hrunD : (buildD G).IsStepRun wD ρD :=
      ⟨⟨congrArg some hrD.1.symm, hrD.2.1 0⟩,
       fun n ↦ ⟨congrArg some (hrD.2.2 n).symm, hrD.2.1 (n + 1)⟩⟩
    have hlift_eq : ∀ n, liftLetterToSim G (pref n) =
        List.ofFn fun i : Fin n ↦ (wD i.1, ρD i.1, ρH i.1) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hps : pref (n + 1) = pref n ++ [(w n, ρH n)] := by
          simp only [pref, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
        rw [hps]
        have hstep_fold : liftLetterToSim G (pref n ++ [(w n, ρH n)]) =
            let acc := liftLetterToSim G (pref n)
            let qD := (buildD G).stepsState (acc.map fun x ↦ x.2.1)
            let sD := (ParityAutomaton.Step.exists_validFrom (buildD G) qD (w n).1).choose
            acc ++ [((w n).cast (show (buildH G).alphabetSize = (buildD G).alphabetSize from rfl),
              sD, ρH n)] := by
          simp only [liftLetterToSim, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hstep_fold, ih]
        dsimp only
        have hqD : (buildD G).stepsState
            ((List.ofFn fun i : Fin n ↦ (wD i.1, ρD i.1, ρH i.1)).map fun x ↦ x.2.1) =
            match n with | 0 => some (buildD G).init | k + 1 => (ρD k).dst := by
          cases n with
          | zero => rfl
          | succ k =>
            rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
              ParityAutomaton.stepsState_append_singleton]; rfl
        have hval_ρD : (ρD n).ValidFrom ((buildD G).stepsState
            ((List.ofFn fun i : Fin n ↦ (wD i.1, ρD i.1, ρH i.1)).map fun x ↦ x.2.1)) (w n).1 := by
          rw [hqD]; cases n with | zero => exact hrunD.1 | succ k => exact hrunD.2 k
        have hstep_eq : (ParityAutomaton.Step.exists_validFrom (buildD G)
            ((buildD G).stepsState ((List.ofFn fun i : Fin n ↦ (wD i.1, ρD i.1, ρH i.1)).map
              fun x ↦ x.2.1)) (w n).1).choose = ρD n :=
          hD_det_step (ParityAutomaton.Step.exists_validFrom _ _ _).choose_spec hval_ρD
        rw [hstep_eq, List.ofFn_succ', List.concat_eq_append]; rfl
    have hfolSim : FollowsSimStrategy (buildH G) (buildD G) σ wD ρD ρH := fun n ↦ by
      have hf := hfolH n
      dsimp only [σL] at hf
      change ρH n = σ (liftLetterToSim G (pref n)) (wD n)
        (ParityAutomaton.Step.exists_validFrom (buildD G)
          ((buildD G).stepsState ((liftLetterToSim G (pref n)).map fun x ↦ x.2.1))
          (wD n).1).choose at hf
      rw [hlift_eq n] at hf
      have hqD : (buildD G).stepsState
          ((List.ofFn fun i : Fin n ↦ (wD i.1, ρD i.1, ρH i.1)).map fun x ↦ x.2.1) =
          match n with | 0 => some (buildD G).init | k + 1 => (ρD k).dst := by
        cases n with
        | zero => rfl
        | succ k =>
          rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
            ParityAutomaton.stepsState_append_singleton]; rfl
      have hval_ρD : (ρD n).ValidFrom ((buildD G).stepsState
          ((List.ofFn fun i : Fin n ↦ (wD i.1, ρD i.1, ρH i.1)).map fun x ↦ x.2.1)) (wD n).1 := by
        rw [hqD]; cases n with | zero => exact hrunD.1 | succ k => exact hrunD.2 k
      have hstep_eq : (ParityAutomaton.Step.exists_validFrom (buildD G)
          ((buildD G).stepsState ((List.ofFn fun i : Fin n ↦ (wD i.1, ρD i.1, ρH i.1)).map
            fun x ↦ x.2.1)) (wD n).1).choose = ρD n :=
        hD_det_step (ParityAutomaton.Step.exists_validFrom _ _ _).choose_spec hval_ρD
      rwa [hstep_eq] at hf
    exact hσw wD ρD ρH ⟨hrunD, hrunH⟩ hfolSim hparD

private noncomputable def findTrans (A : ParityAutomaton) (t : Transition) (h : t ∈ A.trans) :
    A.Step :=
  .trans ⟨(List.getElem_of_mem h).choose, (List.getElem_of_mem h).choose_spec.choose⟩

private theorem findTrans_spec {A : ParityAutomaton} {t : Transition} (h : t ∈ A.trans) :
    (findTrans A t h).ValidFrom (some t.src) t.sym ∧ (findTrans A t h).dst = some t.dst := by
  have heq : A.trans[(List.getElem_of_mem h).choose]'
      (List.getElem_of_mem h).choose_spec.choose = t :=
    (List.getElem_of_mem h).choose_spec.choose_spec
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change some t.src = some (A.trans[(List.getElem_of_mem h).choose]'_).src; rw [heq]
  · change (A.trans[(List.getElem_of_mem h).choose]'_).sym = t.sym; rw [heq]
  · change some (A.trans[(List.getElem_of_mem h).choose]'_).dst = some t.dst; rw [heq]

private noncomputable def otSA0 (G : TwoDimParityGame) (a0 : ℕ) : (buildH G).Step := by
  classical
  exact if h : ∃ i : Fin G.edges.length, a0 = i.1 ∧ (G.edges[i]).src = G.init ∧
      G.owner.getD (G.edges[i]).src false = false then
    findTrans (buildH G)
      { src := 2 * G.owner.length + (G.edges[h.choose]).src, sym := h.choose.1,
        dst := 2 * G.owner.length + (G.edges[h.choose]).dst, prio := (G.edges[h.choose]).prio2 }
      ((buildH_mem_trans_iff G _).mpr (Or.inr (Or.inl ⟨h.choose, h.choose_spec.2.2, rfl⟩)))
  else .sink

private noncomputable def otPickF' (G : TwoDimParityGame) (a0 a2 : ℕ) :
    Option (Fin G.edges.length) := by
  classical
  exact if h : ∃ i : Fin G.edges.length, a0 = i.1 ∧ (G.edges[i]).src = G.init ∧
      G.owner.getD (G.edges[i]).dst false = true then
    let v := (G.edges[h.choose]).dst
    if hf : ∃ f' : Fin G.edges.length, f'.1 ≠ a2 ∧ (G.edges[f']).src = v then
      some hf.choose else none
  else none

private noncomputable def otSA1 (G : TwoDimParityGame) (a0 a2 : ℕ) : (buildH G).Step := by
  classical
  exact match otPickF' G a0 a2 with
  | none => .sink
  | some f' =>
    if ho : G.owner.getD (G.edges[f']).src false = true then
      findTrans (buildH G)
        { src := 2 * G.owner.length + (G.edges[f']).src, sym := G.edges.length,
          dst := 3 * G.owner.length + f'.1, prio := 0 }
        ((buildH_mem_trans_iff G _).mpr (Or.inr (Or.inr (Or.inl ⟨f', ho, rfl⟩))))
    else .sink

private noncomputable def otSA2 (G : TwoDimParityGame) (a0 a2 : ℕ) : (buildH G).Step := by
  classical
  exact match otPickF' G a0 a2 with
  | none => .sink
  | some f' =>
    if h : G.owner.getD (G.edges[f']).src false = true ∧
        ∃ j : Fin G.edges.length, a2 = j.1 ∧ (G.edges[j]).src = (G.edges[f']).src ∧ j ≠ f' then
      let j := h.2.choose
      findTrans (buildH G)
        { src := 3 * G.owner.length + f'.1, sym := j.1,
          dst := (G.edges[j]).dst, prio := (G.edges[j]).prio2 }
        ((buildH_mem_trans_iff G _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨f', j, h.1, h.2.choose_spec.2.1,
            h.2.choose_spec.2.2, rfl⟩)))))
    else .sink

private theorem otJump_spec {G : TwoDimParityGame} (hG : G.WellFormed)
    (hDeg : HasEveOutDegTwo G) {w : ωSequence (Fin (buildD G).alphabetSize)}
    {ρ : ℕ → Fin G.edges.length} (hGplay : G.IsPlay ρ) (hw_eq : w = playWord G ρ) :
    (otSA0 G (w 0).1).ValidFrom (some (buildH G).init) (w 0).1 ∧
    (otSA0 G (w 0).1).dst = some (2 * G.owner.length + (G.edges[ρ 0]).dst) ∧
    ∃ f' : Fin G.edges.length,
      (otSA1 G (w 0).1 (w 2).1).ValidFrom
        (some (2 * G.owner.length + (G.edges[ρ 0]).dst)) (w 1).1 ∧
      (otSA1 G (w 0).1 (w 2).1).dst = some (3 * G.owner.length + f'.1) ∧
      (otSA2 G (w 0).1 (w 2).1).ValidFrom (some (3 * G.owner.length + f'.1)) (w 2).1 ∧
      (otSA2 G (w 0).1 (w 2).1).dst = some (G.edges[ρ 1]).dst := by
  classical
  have hinit0 : G.owner.getD (G.edges[ρ 0]).src false = false := by
    rw [hGplay.1]
    have h := hG.2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1, Option.getD_some] at h ⊢
    exact h
  have hv1_lt : (G.edges[ρ 1]).src < G.owner.length :=
    (hG.2.2.1 (G.edges[ρ 1]) (List.getElem_mem _)).1
  have hv1_ho : G.owner.getD (G.edges[ρ 1]).src false = true := by
    rw [hGplay.2 0]
    have hne := (hG.2.2.1 (G.edges[ρ 0]) (List.getElem_mem _)).2.2.1
    rw [hinit0] at hne
    cases h : G.owner.getD (G.edges[ρ 0]).dst false <;> simp_all
  have hw0 : (w 0).1 = (ρ 0).1 := by rw [hw_eq]; rfl
  have hw1 : (w 1).1 = G.edges.length := by rw [hw_eq]; rfl
  have hw2 : (w 2).1 = (ρ 1).1 := by rw [hw_eq]; rfl
  have hex0 : ∃ i : Fin G.edges.length, (w 0).1 = i.1 ∧ (G.edges[i]).src = G.init ∧
      G.owner.getD (G.edges[i]).src false = false := ⟨ρ 0, hw0, hGplay.1, hinit0⟩
  have hex0_eq : hex0.choose = ρ 0 := Fin.ext (hex0.choose_spec.1.symm.trans hw0)
  have hsA0 : (otSA0 G (w 0).1).ValidFrom (some (buildH G).init) (w 0).1 ∧
      (otSA0 G (w 0).1).dst = some (2 * G.owner.length + (G.edges[ρ 0]).dst) := by
    unfold otSA0
    rw [dite_eq_left hex0]
    have hsp := findTrans_spec ((buildH_mem_trans_iff G _).mpr
      (Or.inr (Or.inl ⟨hex0.choose, hex0.choose_spec.2.2, rfl⟩)))
    dsimp only at hsp
    generalize findTrans (buildH G) _ _ = step at hsp ⊢
    rw [hex0_eq, hGplay.1, ← hw0] at hsp
    exact hsp
  have hex_pf1 : ∃ i : Fin G.edges.length, (w 0).1 = i.1 ∧ (G.edges[i]).src = G.init ∧
      G.owner.getD (G.edges[i]).dst false = true :=
    ⟨ρ 0, hw0, hGplay.1, (hGplay.2 0) ▸ hv1_ho⟩
  have hex_pf1_eq : hex_pf1.choose = ρ 0 := Fin.ext (hex_pf1.choose_spec.1.symm.trans hw0)
  have hdst_pf1 : (G.edges[hex_pf1.choose]).dst = (G.edges[ρ 0]).dst :=
    congrArg (fun i ↦ (G.edges[i]).dst) hex_pf1_eq
  have hex_pf2 : ∃ f' : Fin G.edges.length, f'.1 ≠ (w 2).1 ∧
      (G.edges[f']).src = (G.edges[hex_pf1.choose]).dst := by
    rw [hdst_pf1, ← hGplay.2 0]
    obtain ⟨j1, j2, hjne, hj1s, hj2s⟩ := hDeg (G.edges[ρ 1]).src hv1_lt hv1_ho
    by_cases h : j1 = ρ 1
    · exact ⟨j2, fun h2 ↦ hjne (h.trans (Fin.ext (hw2.symm.trans h2.symm))), hj2s⟩
    · exact ⟨j1, fun h1 ↦ h (Fin.ext (h1.trans hw2)), hj1s⟩
  let f' := hex_pf2.choose
  have hpick : otPickF' G (w 0).1 (w 2).1 = some f' := by
    unfold otPickF'; simp only [dite_eq_left hex_pf1, dite_eq_left hex_pf2, f']
  have hf'_src : (G.edges[f']).src = (G.edges[ρ 0]).dst :=
    hex_pf2.choose_spec.2.trans hdst_pf1
  have hf'_ho : G.owner.getD (G.edges[f']).src false = true := by
    rw [hf'_src, ← hGplay.2 0]; exact hv1_ho
  have hf'_ne : ρ 1 ≠ f' := fun h ↦ hex_pf2.choose_spec.1 (by
    have hv : (ρ 1).1 = f'.1 := congrArg Fin.val h
    exact hv.symm.trans hw2.symm)
  have hsA1 : (otSA1 G (w 0).1 (w 2).1).ValidFrom
        (some (2 * G.owner.length + (G.edges[ρ 0]).dst)) (w 1).1 ∧
      (otSA1 G (w 0).1 (w 2).1).dst = some (3 * G.owner.length + f'.1) := by
    unfold otSA1; rw [hpick]; dsimp only; rw [dite_eq_left hf'_ho]
    have hsp := findTrans_spec ((buildH_mem_trans_iff G _).mpr
      (Or.inr (Or.inr (Or.inl ⟨f', hf'_ho, rfl⟩))))
    dsimp only at hsp
    generalize findTrans (buildH G) _ _ = step at hsp ⊢
    rw [hf'_src] at hsp
    rw [hw1]
    exact hsp
  have hcond2 : G.owner.getD (G.edges[f']).src false = true ∧
      ∃ j : Fin G.edges.length, (w 2).1 = j.1 ∧ (G.edges[j]).src = (G.edges[f']).src ∧ j ≠ f' :=
    ⟨hf'_ho, ρ 1, hw2, (hGplay.2 0).trans hf'_src.symm, hf'_ne⟩
  have hj_eq : hcond2.2.choose = ρ 1 := Fin.ext (hcond2.2.choose_spec.1.symm.trans hw2)
  have hsA2 : (otSA2 G (w 0).1 (w 2).1).ValidFrom (some (3 * G.owner.length + f'.1)) (w 2).1 ∧
      (otSA2 G (w 0).1 (w 2).1).dst = some (G.edges[ρ 1]).dst := by
    unfold otSA2; rw [hpick]; dsimp only; rw [dite_eq_left hcond2]
    have hsp := findTrans_spec ((buildH_mem_trans_iff G _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨f', hcond2.2.choose, hcond2.1,
        hcond2.2.choose_spec.2.1, hcond2.2.choose_spec.2.2, rfl⟩)))))
    dsimp only at hsp
    generalize findTrans (buildH G) _ _ = step at hsp ⊢
    rw [hj_eq, ← hw2] at hsp
    exact hsp
  exact ⟨hsA0.1, hsA0.2, f', hsA1.1, hsA1.2, hsA2.1, hsA2.2⟩

/-- If Eve wins the 1-token game of `buildH G` (where `G` is well-formed with `HasEveOutDegTwo`),
then `buildH G` simulates `buildD G` (direct reduction bypassing determinacy). -/
theorem simulates_buildH_buildD_of_oneToken {G : TwoDimParityGame} (hG : G.WellFormed)
    (hDeg : HasEveOutDegTwo G) (h1 : EveWinsTokenGame 1 (buildH G)) :
    Simulates (buildH G) (buildD G) := by
  classical
  obtain ⟨σ₁, hσ₁v, hσ₁w⟩ := h1
  let liftTok (hist : List (Fin (buildD G).alphabetSize × (buildD G).Step × (buildH G).Step))
      (a : ℕ) : List (TokenRound 1 (buildH G)) :=
    List.ofFn fun i : Fin hist.length ↦
      let r := hist[i.1]'i.2
      let tok : (buildH G).Step :=
        if hi0 : i.1 = 0 then otSA0 G r.1.1
        else if hi1 : i.1 = 1 then
          let a0 := (hist[0]'(by have := i.2; omega)).1.1
          let a2 := if h2 : 2 < hist.length then (hist[2]'h2).1.1 else a
          otSA1 G a0 a2
        else if hi2 : i.1 = 2 then
          let a0 := (hist[0]'(by have := i.2; omega)).1.1
          otSA2 G a0 r.1.1
        else embedDToH G r.2.1
      (⟨r.1.1, r.1.2⟩, r.2.2, fun _ ↦ tok)
  let σ : SimStrategy (buildH G) (buildD G) :=
    fun hist a _ ↦ σ₁ (liftTok hist a.1) ⟨a.1, a.2⟩
  refine ⟨rfl, σ, ?_, ?_⟩
  · intro hist a _ _
    have hmap : ((liftTok hist a.1).map fun r ↦ r.2.1) = hist.map fun r ↦ r.2.2 := by
      apply List.ext_getElem
      · simp [liftTok]
      · intro i h1 h2; simp only [liftTok, List.getElem_map, List.getElem_ofFn]
    have hv := hσ₁v (liftTok hist a.1) ⟨a.1, a.2⟩
    rwa [hmap] at hv
  · intro w ρD ρH hplay hfol hparD
    let wH : ωSequence (Fin (buildH G).alphabetSize) := ⟨fun t ↦ ⟨(w t).1, (w t).2⟩⟩
    obtain ⟨_, rD, hrD, hrD_eq, _, hwD⟩ := stepRun_to_isRun_of_satisfiesParity hplay.1 hparD
    obtain ⟨ρ, hGplay, hw_eq, _⟩ := (buildD_language_iff hG w).mp hwD
    have hinit0 : G.owner.getD (G.edges[ρ 0]).src false = false := by
      rw [hGplay.1]
      have h := hG.2.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1, Option.getD_some] at h ⊢
      exact h
    have hv1_ho : G.owner.getD (G.edges[ρ 1]).src false = true := by
      rw [hGplay.2 0]
      have hne := (hG.2.2.1 (G.edges[ρ 0]) (List.getElem_mem _)).2.2.1
      rw [hinit0] at hne
      cases h : G.owner.getD (G.edges[ρ 0]).dst false <;> simp_all
    obtain ⟨hsA0_v, hsA0_d, f', hsA1_v, hsA1_d, hsA2_v, hsA2_d⟩ :=
      otJump_spec hG hDeg hGplay hw_eq
    have hρD2_dst : (ρD 2).dst = some (G.edges[ρ 1]).dst := by
      rw [hrD_eq 2, ParityAutomaton.Step.dst_trans]
      have hsym2 : ((buildD G).trans[rD 2]).sym = (ρ 1).1 := by rw [hrD.2.1 2, hw_eq]; rfl
      have hmem : (buildD G).trans[rD 2] ∈ (buildD G).trans := by
        rw [Fin.getElem_fin]; exact List.getElem_mem (rD 2).2
      rcases (buildD_mem_trans_iff G _).mp hmem with ⟨i, heq⟩ | ⟨_, _, _, heq⟩
      · have hii : i = ρ 1 := Fin.ext (by
          rw [heq] at hsym2
          cases h : G.owner.getD (G.edges[i]).src false <;> rw [h] at hsym2 <;> simpa using hsym2)
        subst hii; rw [heq, hv1_ho]; rfl
      · exfalso; rw [heq] at hsym2; dsimp only at hsym2; have := (ρ 1).2; omega
    let ρA : ℕ → (buildH G).Step := fun t ↦
      if t = 0 then otSA0 G (w 0).1
      else if t = 1 then otSA1 G (w 0).1 (w 2).1
      else if t = 2 then otSA2 G (w 0).1 (w 2).1
      else embedDToH G (ρD t)
    have hrunA : (buildH G).IsStepRun wH ρA := by
      refine ⟨hsA0_v, fun t ↦ ?_⟩
      by_cases h0 : t = 0
      · subst h0
        change (otSA1 G (w 0).1 (w 2).1).ValidFrom (otSA0 G (w 0).1).dst (w 1).1
        rw [hsA0_d]; exact hsA1_v
      · by_cases h1 : t = 1
        · subst h1
          change (otSA2 G (w 0).1 (w 2).1).ValidFrom (otSA1 G (w 0).1 (w 2).1).dst (w 2).1
          rw [hsA1_d]; exact hsA2_v
        · by_cases h2 : t = 2
          · subst h2
            have h3 : ρA 3 = embedDToH G (ρD 3) := by simp [ρA]
            have h2' : (ρA 2).dst = (ρD 2).dst := by
              change (otSA2 G (w 0).1 (w 2).1).dst = (ρD 2).dst
              rw [hsA2_d, hρD2_dst]
            rw [h3, h2']
            refine (embedDToH_validFrom_iff (fun x hx ↦ ?_) (w 3).1 (ρD 3)).mpr (hplay.1.2 2)
            rw [hρD2_dst] at hx
            have hlt := (hG.2.2.1 (G.edges[ρ 1]) (List.getElem_mem _)).2.1
            have hx' := Option.some.inj hx; omega
          · have ht_eq : ρA t = embedDToH G (ρD t) := by
              simp only [ρA, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
            have ht1_eq : ρA (t + 1) = embedDToH G (ρD (t + 1)) := by
              have ha : t + 1 ≠ 0 := by omega
              have hb : t + 1 ≠ 1 := by omega
              have hc : t + 1 ≠ 2 := by omega
              simp only [ρA, ite_eq_right ha, ite_eq_right hb, ite_eq_right hc]
            rw [ht1_eq, ht_eq, embedDToH_dst]
            refine (embedDToH_validFrom_iff (fun x hx ↦ ?_) (w (t + 1)).1 (ρD (t + 1))).mpr
              (hplay.1.2 t)
            rw [hrD_eq t, ParityAutomaton.Step.dst_trans] at hx
            have hlt := ((buildD_wellFormed hG).2.2.2.2.1 _ (List.getElem_mem (rD t).2)).2.2.1
            exact (Option.some.inj hx) ▸ hlt
    have hfol1 : FollowsTokenEveStrategy 1 (buildH G) σ₁ wH ρH (fun _ ↦ ρA) := fun t ↦ by
      have hf := hfol t
      dsimp only [σ] at hf
      have hlt_eq : liftTok (List.ofFn fun i : Fin t ↦ (w i.1, ρD i.1, ρH i.1)) (w t).1 =
          List.ofFn fun i : Fin t ↦ (wH i.1, ρH i.1, fun _ ↦ ρA i.1) := by
        apply List.ext_getElem
        · simp only [liftTok, List.length_ofFn]
        · intro i h1 h2
          simp only [liftTok, List.getElem_ofFn]
          refine Prod.ext rfl (Prod.ext rfl (funext fun _ ↦ ?_))
          by_cases hi0 : i = 0
          · subst hi0; simp [ρA]
          · by_cases hi1 : i = 1
            · subst hi1
              simp only [hi0, ↓reduceDIte, ρA, ↓reduceIte]
              by_cases h2t : 2 < (List.ofFn fun i : Fin t ↦ (w i.1, ρD i.1, ρH i.1)).length
              · rw [dite_eq_left h2t]
              · have ht2 : t = 2 := by simp only [liftTok, List.length_ofFn] at h1 h2t; omega
                rw [dite_eq_right h2t]; subst ht2; rfl
            · by_cases hi2 : i = 2
              · subst hi2; simp [ρA]
              · simp [ρA, hi0, hi1, hi2]
      rwa [hlt_eq] at hf
    have hparA : SatisfiesParity fun t ↦ (ρA t).prio := by
      refine (satisfiesParity_of_eventually_eq (eventually_atTop.mpr ⟨3, fun t ht ↦ ?_⟩)).mpr hparD
      have ha : t ≠ 0 := by omega
      have hb : t ≠ 1 := by omega
      have hc : t ≠ 2 := by omega
      simp [ρA, ha, hb, hc, embedDToH_prio]
    exact hσ₁w wH ρH (fun _ ↦ ρA) ⟨hplay.2, fun _ ↦ hrunA⟩ hfol1 ⟨0, hparA⟩

/-- **Five-way equivalence (§4.2, `lem:hd-is-np-hard`, `lemma:token-games-are-hard`):**
For every well-formed good 2-D parity game `G` with `HasEveOutDegTwo G`, the five properties
`G.EveWins`, `Simulates (buildH G) (buildD G)`, `IsHistoryDeterministic (buildH G)`,
`EveWinsTokenGame 2 (buildH G)`, and `EveWinsTokenGame 1 (buildH G)` are all equivalent. -/
theorem buildH_five_way_equiv {G : TwoDimParityGame} (hG : G.WellFormed) (hGood : G.IsGood)
    (hDeg : HasEveOutDegTwo G) :
    (G.EveWins ↔ Simulates (buildH G) (buildD G)) ∧
    (Simulates (buildH G) (buildD G) ↔ IsHistoryDeterministic (buildH G)) ∧
    (IsHistoryDeterministic (buildH G) ↔ EveWinsTokenGame 2 (buildH G)) ∧
    (EveWinsTokenGame 2 (buildH G) ↔ EveWinsTokenGame 1 (buildH G)) := by
  have h1 : G.EveWins → Simulates (buildH G) (buildD G) := simulates_buildH_buildD_of_eveWins hG
  have h2 : Simulates (buildH G) (buildD G) → IsHistoryDeterministic (buildH G) :=
    isHistoryDeterministic_buildH_of_simulates hG hGood hDeg
  have h3 : IsHistoryDeterministic (buildH G) → EveWinsTokenGame 2 (buildH G) :=
    eveWinsTokenGame_of_isHistoryDeterministic 2
  have h4 : EveWinsTokenGame 2 (buildH G) → EveWinsTokenGame 1 (buildH G) :=
    eveWinsTokenGame_mono (by decide) (by decide)
  have h5 : EveWinsTokenGame 1 (buildH G) → Simulates (buildH G) (buildD G) :=
    simulates_buildH_buildD_of_oneToken hG hDeg
  have h6 : Simulates (buildH G) (buildD G) → G.EveWins := eveWins_of_simulates_buildH_buildD hG
  exact ⟨⟨h1, h6⟩, ⟨h2, fun h ↦ h5 (h4 (h3 h))⟩, ⟨h3, fun h ↦ h2 (h5 (h4 h))⟩,
    ⟨h4, fun h ↦ h3 (h2 (h5 h))⟩⟩

private theorem goodTwoDim_polyTime_buildH :
    ComputableInPolyTime (fun G : GoodTwoDimParityGame ↦ buildH (ensureOutDegTwo G.1))
      encGoodTwoDimParityGame encParityAutomaton := by
  have hval : ComputableInPolyTime (fun G : GoodTwoDimParityGame ↦ G.1)
      encGoodTwoDimParityGame encTwoDimParityGame :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact computableInPolyTime_buildH.comp (computableInPolyTime_ensureOutDegTwo.comp hval)

/-- **Lemma `lem:hd-is-np-hard` (§4.2):** Checking history-determinism of parity automata is
`NP`-hard. -/
theorem historyDeterministic_npHard : NPHard encParityAutomaton HistoryDeterministic := by
  refine goodTwoDimParityGameWin_npHard.trans
    ⟨fun G ↦ buildH (ensureOutDegTwo G.1), goodTwoDim_polyTime_buildH, fun G ↦ ?_⟩
  obtain ⟨hwf', hgood', hdeg', heve'⟩ := ensureOutDegTwo_spec G.2.1 G.2.2
  have heq := buildH_five_way_equiv hwf' hgood' hdeg'
  simp only [mem_goodTwoDimParityGameWin_iff, mem_historyDeterministic_iff]
  exact ⟨fun h ↦ ⟨buildH_wellFormed hwf', heq.2.1.mp (heq.1.mp (heve'.mpr h))⟩,
    fun h ↦ heve'.mp (heq.1.mpr (heq.2.1.mpr h.2))⟩

/-- **Lemma `lemma:token-games-are-hard` (part 1, §4.2):** Deciding whether Eve wins the 1-token
game of a parity automaton is `NP`-hard. -/
theorem oneTokenGameWin_npHard : NPHard encParityAutomaton OneTokenGameWin := by
  refine goodTwoDimParityGameWin_npHard.trans
    ⟨fun G ↦ buildH (ensureOutDegTwo G.1), goodTwoDim_polyTime_buildH, fun G ↦ ?_⟩
  obtain ⟨hwf', hgood', hdeg', heve'⟩ := ensureOutDegTwo_spec G.2.1 G.2.2
  have heq := buildH_five_way_equiv hwf' hgood' hdeg'
  simp only [mem_goodTwoDimParityGameWin_iff, mem_oneTokenGameWin_iff]
  exact ⟨fun h ↦ ⟨buildH_wellFormed hwf',
      heq.2.2.2.mp (heq.2.2.1.mp (heq.2.1.mp (heq.1.mp (heve'.mpr h))))⟩,
    fun h ↦ heve'.mp (heq.1.mpr (heq.2.1.mpr (heq.2.2.1.mpr (heq.2.2.2.mpr h.2))))⟩

/-- **Lemma `lemma:token-games-are-hard` (part 2, §4.2):** Deciding whether Eve wins the 2-token
game of a parity automaton is `NP`-hard. -/
theorem twoTokenGameWin_npHard : NPHard encParityAutomaton TwoTokenGameWin := by
  refine goodTwoDimParityGameWin_npHard.trans
    ⟨fun G ↦ buildH (ensureOutDegTwo G.1), goodTwoDim_polyTime_buildH, fun G ↦ ?_⟩
  obtain ⟨hwf', hgood', hdeg', heve'⟩ := ensureOutDegTwo_spec G.2.1 G.2.2
  have heq := buildH_five_way_equiv hwf' hgood' hdeg'
  simp only [mem_goodTwoDimParityGameWin_iff, mem_twoTokenGameWin_iff]
  exact ⟨fun h ↦ ⟨buildH_wellFormed hwf', heq.2.2.1.mp (heq.2.1.mp (heq.1.mp (heve'.mpr h)))⟩,
    fun h ↦ heve'.mp (heq.1.mpr (heq.2.1.mpr (heq.2.2.1.mpr h.2)))⟩

/-- Deciding the 1-token game of a parity automaton is `NP`-complete (Theorem `thm:HD-is-NP-hard`,
§4.2). -/
theorem oneTokenGameWin_npComplete : NPComplete encParityAutomaton OneTokenGameWin :=
  ⟨oneTokenGameWin_mem_NP, oneTokenGameWin_npHard⟩

/-- **Theorem `thm:HD-is-NP-hard` (Main Theorem, §1 & §4.2):**
Checking history-determinism of parity automata and solving the 2-token game are `NP`-hard, and
solving the 1-token game is `NP`-complete. -/
theorem hd_and_token_games_hardness :
    NPHard encParityAutomaton HistoryDeterministic ∧
      NPHard encParityAutomaton TwoTokenGameWin ∧
      NPComplete encParityAutomaton OneTokenGameWin :=
  ⟨historyDeterministic_npHard, twoTokenGameWin_npHard, oneTokenGameWin_npComplete⟩

end Papers.arxiv_2310_13498
