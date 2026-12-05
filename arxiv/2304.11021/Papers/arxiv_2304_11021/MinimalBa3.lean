module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.MinimalGammaTours

/-!
# Edge-Minimal Doubly Eulerian Graphs: Complete $\Gamma(a,b,c,d)$ Classification

This module formalizes the general $\Gamma(a,b,c,d)$ results of Section 4
of G. Erskine, T. Griggs, R. Lewis, and J. Tuite, *Mutually avoiding Eulerian circuits*
(`arXiv:2304.11021`):

1. **Negative criteria for $\Gamma(a,b,c,d)$ (`abc3`, `ca1`)**:
   - `lemma_abc3`: if `d ≥ a + b + c + 3` then `(gammaGraph a b c d).avoidanceIndex = 1`.
   - `lemma_ca1`: if `c ≤ a + 1` then `(gammaGraph a b c d).avoidanceIndex = 1`.
2. **Complete $a = 0$ classification (`a0`)**:
   - `theorem_a0_isBipartite_iff`: `(gammaGraph 0 b c d).IsBipartite ↔ Even b ∧ Even c ∧ Even d`.
   - `theorem_a0`: for `1 ≤ b ≤ c ≤ d < b + c + 3`,
     `(gammaGraph 0 b c d).avoidanceIndex = 2 ↔ (gammaGraph 0 b c d).IsBipartite`.
3. **General $b \ge a + 3$ theorem (`ba3`, `a1b4`)**:
   - `theorem_ba3`: for `1 ≤ a`, `a + 3 ≤ b ≤ c ≤ d < a + b + c + 3`,
     `(gammaGraph a b c d).avoidanceIndex = 2`.
   - `theorem_a1b4`: corollary for $\Gamma(1, 4, m, m)$ with `4 ≤ m`.

## Main declarations

- `Papers.arxiv_2304_11021.lemma_abc3`, `Papers.arxiv_2304_11021.lemma_ca1`
- `Papers.arxiv_2304_11021.theorem_a0_isBipartite_iff`,
  `Papers.arxiv_2304_11021.theorem_a0`
- `Papers.arxiv_2304_11021.theorem_ba3`, `Papers.arxiv_2304_11021.theorem_a1b4`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 4, lines 475–592):
- Lemma `\label{abc3}`: `lemma_abc3`.
- Lemma `\label{ca1}`: `lemma_ca1`.
- Theorem `\label{a0}`: `theorem_a0_isBipartite_iff`, `theorem_a0`.
- Theorem `\label{a1b4}`: `theorem_a1b4`.
- Theorem `\label{ba3}`: `theorem_ba3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Lemmas `abc3` and `ca1` -/

section NegativeGammaLemmas

private lemma avoidanceIndex_eq_one_of_not_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heul : G.IsEulerianGraph)
    (hne : G.edgeFinset.Nonempty) (s : V)
    (hno : ∀ C₁ C₂ : G.Walk s s, ¬ G.IsAvoidingPair C₁ C₂) :
    G.avoidanceIndex = 1 := by
  have hle : G.vertexAvoidanceIndex s ≤ 1 := by
    by_contra hlt
    obtain ⟨C, hC⟩ := exists_mutuallyAvoidingEulerian_of_le heul hne (v := s) (k := 2) (by omega)
    exact hno (C 0) (C 1) ⟨hC.1 0, hC.1 1, hC.2 (by decide : (0 : Fin 2) ≠ 1)⟩
  exact le_antisymm ((G.avoidanceIndex_le_vertexAvoidanceIndex s).trans hle)
    (one_le_avoidanceIndex heul hne)

private lemma walk_isEulerian_reverse {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsEulerian) : p.reverse.IsEulerian := by
  rw [Walk.isEulerian_iff] at hp ⊢
  refine ⟨⟨by rw [Walk.edges_reverse, List.nodup_reverse]; exact hp.1.edges_nodup⟩,
    fun e he ↦ ?_⟩
  rw [Walk.edges_reverse, List.mem_reverse]
  exact hp.2 e he

private lemma gamma_neighborFinset_vert {a b c d : ℕ} (P : GammaPath) (j : ℕ)
    (hj : j < gammaPathLen a b c d P) :
    (gammaGraph a b c d).neighborFinset (gammaPathVert P ⟨j, hj⟩) =
      {if _h0 : j = 0 then .u else gammaPathVert P ⟨j - 1, by omega⟩,
       if hlast : j + 1 = gammaPathLen a b c d P then .v
       else gammaPathVert P ⟨j + 1, by omega⟩} := by
  let pred := if h0 : j = 0 then (.u : GammaVertex a b c d)
    else gammaPathVert P ⟨j - 1, by omega⟩
  let succ := if hlast : j + 1 = gammaPathLen a b c d P then (.v : GammaVertex a b c d)
    else gammaPathVert P ⟨j + 1, by omega⟩
  have hne : pred ≠ succ := by
    dsimp [pred, succ]; split_ifs with h0 hlast
    · simp
    · exact (gammaPathVert_ne_u _ _).symm
    · exact gammaPathVert_ne_v _ _
    · intro h; obtain ⟨_, hv⟩ := gammaPathVert_injective h; dsimp at hv; omega
  have hsub : {pred, succ} ⊆
      (gammaGraph a b c d).neighborFinset (gammaPathVert P ⟨j, hj⟩) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_neighborFinset]
    rcases hy with rfl | rfl
    · dsimp [pred]; split_ifs with h0
      · exact ((gammaGraph_adj_u_vert P ⟨j, hj⟩).mpr h0).symm
      · exact (gammaGraph_adj_vert_vert _ _).mpr ⟨rfl, .inr (by dsimp; omega)⟩
    · dsimp [succ]; split_ifs with hlast
      · exact ((gammaGraph_adj_v_vert P ⟨j, hj⟩).mpr hlast).symm
      · exact (gammaGraph_adj_vert_vert _ _).mpr ⟨rfl, .inl rfl⟩
  have hcard : ((gammaGraph a b c d).neighborFinset (gammaPathVert P ⟨j, hj⟩)).card ≤
      ({pred, succ} : Finset _).card := by
    rw [card_neighborFinset_eq_degree, gammaGraph_degree_vert, Finset.card_pair hne]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private lemma gamma_trace_forward {a b c d : ℕ} (P : GammaPath) (k : ℕ)
    (hk : k < gammaPathLen a b c d P) {v₁ : GammaVertex a b c d}
    (C : (gammaGraph a b c d).Walk (gammaPathVert P ⟨k, hk⟩) v₁) (hC : C.IsTrail)
    (hstep : (k = 0 → C.getVert 1 = if hk1 : k + 1 = gammaPathLen a b c d P then .v
      else gammaPathVert P ⟨k + 1, by omega⟩) ∧
      (1 ≤ k → 1 ≤ C.length → C.getVert 1 = if hk1 : k + 1 = gammaPathLen a b c d P then .v
      else gammaPathVert P ⟨k + 1, by omega⟩)) :
    ∀ j : ℕ, (hj1 : k + j ≤ gammaPathLen a b c d P) → k + j ≤ C.length →
      C.getVert j = if hj : k + j = gammaPathLen a b c d P then .v
        else gammaPathVert P ⟨k + j, by omega⟩ := by
  intro j
  induction j using Nat.strongRecOn with | ind j ih =>
    intro hle1 hle2
    rcases j with _ | _ | j'
    · simp only [Nat.add_zero, Walk.getVert_zero]
      have hk_ne : k ≠ gammaPathLen a b c d P := by omega
      simp [hk_ne]
    · rcases eq_or_ne k 0 with rfl | hk0
      · exact hstep.1 rfl
      · exact hstep.2 (Nat.pos_of_ne_zero hk0) (by omega)
    · have hj1_lt : k + (j' + 1) < gammaPathLen a b c d P := by omega
      have hprev := ih j' (by omega) (by omega) (by omega)
      have hcurr := ih (j' + 1) (by omega) (by omega) (by omega)
      have hj'_ne : k + j' ≠ gammaPathLen a b c d P := by omega
      have hj1_ne : k + (j' + 1) ≠ gammaPathLen a b c d P := by omega
      simp only [hj'_ne, ↓reduceDIte] at hprev
      simp only [hj1_ne, ↓reduceDIte] at hcurr
      have hmem : C.getVert (j' + 2) ∈
          (gammaGraph a b c d).neighborFinset (C.getVert (j' + 1)) := by
        rw [mem_neighborFinset]; exact C.adj_getVert_succ (i := j' + 1) (by omega)
      rw [hcurr, gamma_neighborFinset_vert P (k + (j' + 1)) hj1_lt, Finset.mem_insert,
        Finset.mem_singleton] at hmem
      have hne := walk_isTrail_getVert_add_two_ne hC (j := j') (by omega)
      rw [hprev] at hne
      have hpred_eq : (if h0 : k + (j' + 1) = 0 then (.u : GammaVertex a b c d)
          else gammaPathVert P ⟨k + (j' + 1) - 1, by omega⟩) =
          gammaPathVert P ⟨k + j', by omega⟩ := by
        have : k + (j' + 1) ≠ 0 := by omega
        simp only [this, ↓reduceDIte]; congr 2
      rw [hpred_eq] at hmem
      have hres := hmem.resolve_left hne
      split_ifs with hlast
      · split_ifs at hres with hlast'
        · exact hres
        · omega
      · split_ifs at hres with hlast'
        · omega
        · rw [hres]; congr 2

private lemma gamma_trace_backward {a b c d : ℕ} (P : GammaPath) (k : ℕ)
    (hk : k < gammaPathLen a b c d P) {v₁ : GammaVertex a b c d}
    (C : (gammaGraph a b c d).Walk (gammaPathVert P ⟨k, hk⟩) v₁) (hC : C.IsTrail)
    (h1 : 1 ≤ C.length)
    (hstep : C.getVert 1 = if _hk0 : k = 0 then .u else gammaPathVert P ⟨k - 1, by omega⟩) :
    ∀ j : ℕ, (hj1 : j ≤ k + 1) → j ≤ C.length →
      C.getVert j = if _hj : j = k + 1 then .u else gammaPathVert P ⟨k - j, by omega⟩ := by
  intro j
  induction j using Nat.strongRecOn with | ind j ih =>
    intro hle1 hle2
    rcases j with _ | _ | j'
    · simp only [Walk.getVert_zero, show (0 : ℕ) ≠ k + 1 by omega, ↓reduceDIte, Nat.sub_zero]
    · by_cases hk0 : k = 0
      · subst hk0; simp [hstep]
      · simp only [show (1 : ℕ) ≠ k + 1 by omega, ↓reduceDIte, hstep, hk0]
    · have hj1_le : j' + 1 ≤ k := by omega
      have hprev := ih j' (by omega) (by omega) (by omega)
      have hcurr := ih (j' + 1) (by omega) (by omega) (by omega)
      simp only [show j' ≠ k + 1 by omega, ↓reduceDIte] at hprev
      simp only [show j' + 1 ≠ k + 1 by omega, ↓reduceDIte] at hcurr
      have hmem : C.getVert (j' + 2) ∈
          (gammaGraph a b c d).neighborFinset (C.getVert (j' + 1)) := by
        rw [mem_neighborFinset]; exact C.adj_getVert_succ (i := j' + 1) (by omega)
      rw [hcurr, gamma_neighborFinset_vert P (k - (j' + 1)) (by omega), Finset.mem_insert,
        Finset.mem_singleton] at hmem
      have hne := walk_isTrail_getVert_add_two_ne hC (j := j') (by omega)
      rw [hprev] at hne
      have hsucc_eq : (if hlast : k - (j' + 1) + 1 = gammaPathLen a b c d P then
          (.v : GammaVertex a b c d) else gammaPathVert P ⟨k - (j' + 1) + 1, by omega⟩) =
          gammaPathVert P ⟨k - j', by omega⟩ := by
        have : k - (j' + 1) + 1 ≠ gammaPathLen a b c d P := by omega
        simp only [this, ↓reduceDIte]; congr 2; omega
      rw [hsucc_eq] at hmem
      have hres := hmem.resolve_right hne
      split_ifs with hlast
      · split_ifs at hres with h0
        · exact hres
        · omega
      · split_ifs at hres with h0
        · omega
        · rw [hres]; congr 2

/-- **Lemma `abc3` (`Eulerian.tex:475-480`)**: if `a ≤ b ≤ c ≤ d`, `1 ≤ b`, and
`d ≥ a + b + c + 3`, then `(gammaGraph a b c d).avoidanceIndex = 1`. -/
theorem lemma_abc3 {a b c d : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hd : a + b + c + 3 ≤ d) :
    (gammaGraph a b c d).avoidanceIndex = 1 := by
  have heul := gammaGraph_isEulerianGraph (a := a) hb hbc hcd
  have hcard : (gammaGraph a b c d).edgeFinset.card = a + b + c + d + 4 :=
    gammaGraph_card_edgeFinset hb hbc hcd
  have hne : (gammaGraph a b c d).edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hd3 : 3 ≤ d := by omega
  have hlenD : gammaPathLen a b c d .D = d := rfl
  have hd0 : 0 < gammaPathLen a b c d .D := by rw [hlenD]; omega
  have hd1 : 1 < gammaPathLen a b c d .D := by rw [hlenD]; omega
  let s : GammaVertex a b c d := gammaPathVert .D ⟨0, hd0⟩
  refine avoidanceIndex_eq_one_of_not_pair heul hne s fun C₁ C₂ ⟨h1, h2, hav⟩ ↦ ?_
  have hm : C₁.length = a + b + c + d + 4 := by rw [h1.length_eq_card_edgeFinset, hcard]
  have hm2 : C₂.length = a + b + c + d + 4 := by rw [h2.length_eq_card_edgeFinset, hcard]
  let m := a + b + c + d + 4
  have hnl : ¬ (0 + 1 = gammaPathLen a b c d .D) := by rw [hlenD]; omega
  have hs_nb : (gammaGraph a b c d).neighborFinset s =
      {.u, gammaPathVert .D ⟨1, hd1⟩} := by
    have h := gamma_neighborFinset_vert (a := a) (b := b) (c := c) (d := d) .D 0 hd0
    simpa only [s, hnl, ↓reduceDIte] using h
  have hbranch : ∀ (P₁ P₂ : (gammaGraph a b c d).Walk s s), P₁.IsEulerian → P₂.IsEulerian →
      (gammaGraph a b c d).AreAvoidingWalks P₁ P₂ →
      P₁.getVert 1 = gammaPathVert .D ⟨1, hd1⟩ → P₂.getVert 1 = .u → False := by
    intro P₁ P₂ hP₁ hP₂ hPav hP1_1 hP2_1
    have hPl1 : P₁.length = m := by rw [hP₁.length_eq_card_edgeFinset, hcard]
    have hPl2 : P₂.length = m := by rw [hP₂.length_eq_card_edgeFinset, hcard]
    have hP2'_eul : P₂.reverse.IsEulerian := walk_isEulerian_reverse hP₂
    have hP2'_len : P₂.reverse.length = m := by simp [hPl2]
    have hP2'_1 : P₂.reverse.getVert 1 = gammaPathVert .D ⟨1, hd1⟩ := by
      have hmem : P₂.reverse.getVert 1 ∈ (gammaGraph a b c d).neighborFinset s := by
        rw [mem_neighborFinset]
        simpa only [Walk.getVert_zero] using P₂.reverse.adj_getVert_succ (i := 0) (by omega)
      rw [hs_nb, Finset.mem_insert, Finset.mem_singleton] at hmem
      refine hmem.resolve_left fun hu ↦ ?_
      have he0 : P₂.edges[0]'(by rw [Walk.length_edges]; omega) = s(s, .u) := by
        rw [Walk.getElem_edges, Walk.getVert_zero, hP2_1]
      have hel : P₂.edges[m - 1]'(by rw [Walk.length_edges]; omega) = s(.u, s) := by
        rw [Walk.getElem_edges, show m - 1 + 1 = P₂.length by omega, Walk.getVert_length]
        have hr1 : P₂.reverse.getVert 1 = P₂.getVert (m - 1) := by
          rw [Walk.getVert_reverse, hPl2]
        rw [← hr1, hu]
      have hdup : P₂.edges[0]'(by rw [Walk.length_edges]; omega) =
          P₂.edges[m - 1]'(by rw [Walk.length_edges]; omega) := by
        rw [he0, hel, Sym2.eq_swap]
      have hfin : (⟨0, by rw [Walk.length_edges]; omega⟩ : Fin P₂.edges.length) =
          ⟨m - 1, by rw [Walk.length_edges]; omega⟩ :=
        List.nodup_iff_injective_getElem.mp hP₂.isTrail.edges_nodup hdup
      have := congrArg Fin.val hfin; dsimp at this; omega
    have hstep1 : P₁.getVert 1 = if hk1 : 0 + 1 = gammaPathLen a b c d .D then .v
        else gammaPathVert .D ⟨0 + 1, hd1⟩ := by
      simpa only [Nat.zero_add, hnl, ↓reduceDIte] using hP1_1
    have hstep2 : P₂.reverse.getVert 1 = if hk1 : 0 + 1 = gammaPathLen a b c d .D then .v
        else gammaPathVert .D ⟨0 + 1, hd1⟩ := by
      simpa only [Nat.zero_add, hnl, ↓reduceDIte] using hP2'_1
    have hf1 : ∀ j : ℕ, (hj : j ≤ d) → P₁.getVert j =
        if _ : j = d then .v else gammaPathVert .D ⟨j, by rw [hlenD]; omega⟩ := fun j hj ↦ by
      have h := gamma_trace_forward (a := a) (b := b) (c := c) (d := d) .D 0 hd0 P₁
        hP₁.isTrail ⟨fun _ ↦ hstep1, fun h0 ↦ by omega⟩ j (by rw [hlenD]; omega)
        (by rw [hPl1]; dsimp [m]; omega)
      by_cases hjd : j = d
      · split_ifs at h with h1
        · split_ifs; exact h
        · exfalso; apply h1; rw [hlenD]; omega
      · split_ifs at h with h1
        · exfalso; rw [hlenD] at h1; omega
        · split_ifs; exact h.trans (by congr 2; omega)
    have hf2 : ∀ j : ℕ, (hj : j ≤ d) → P₂.getVert (m - j) =
        if _ : j = d then .v else gammaPathVert .D ⟨j, by rw [hlenD]; omega⟩ := fun j hj ↦ by
      have h := gamma_trace_forward (a := a) (b := b) (c := c) (d := d) .D 0 hd0 P₂.reverse
        hP2'_eul.isTrail ⟨fun _ ↦ hstep2, fun h0 ↦ by omega⟩ j (by rw [hlenD]; omega)
        (by rw [hP2'_len]; dsimp [m]; omega)
      rw [Walk.getVert_reverse, hPl2] at h
      by_cases hjd : j = d
      · split_ifs at h with h1
        · split_ifs; exact h
        · exfalso; apply h1; rw [hlenD]; omega
      · split_ifs at h with h1
        · exfalso; rw [hlenD] at h1; omega
        · split_ifs; exact h.trans (by congr 2; omega)
    by_cases hm_eq : m = 2 * d + 1
    · have hd_lt : d < P₁.length := by rw [hPl1]; dsimp [m]; omega
      have h1d : P₁.getVert d = .v := by simpa using hf1 d le_rfl
      have h2d1 : P₂.getVert (d + 1) = .v := by
        have h := hf2 d le_rfl
        rw [show m - d = d + 1 by dsimp [m]; omega] at h; simpa using h
      have hadj : (gammaGraph a b c d).Adj (P₁.getVert d) (P₂.getVert d) := by
        rw [h1d, ← h2d1]
        exact (P₂.adj_getVert_succ (i := d) (by rw [hPl2]; dsimp [m]; omega)).symm
      exact (hPav.2 d (by omega) hd_lt).2 hadj
    · let k := m / 2
      have hm_le : m ≤ 2 * d + 1 := by dsimp [m]; omega
      have hk1 : 1 ≤ k := by dsimp [k, m]; omega
      have hk_d : k ≤ d := by dsimp [k, m]; omega
      have hk_lt : k < P₁.length := by rw [hPl1]; dsimp [k, m]; omega
      have h1k := hf1 k hk_d
      rcases eq_or_ne (m % 2) 0 with hmod | hmod
      · have h2k := hf2 k hk_d
        rw [show m - k = k by dsimp [k]; omega] at h2k
        exact (hPav.2 k hk1 hk_lt).1 (h1k.trans h2k.symm)
      · have hm_odd : 2 * k + 1 = m := by dsimp [k]; omega
        have hk1_d : k + 1 ≤ d := by omega
        have hk_ltD : k < gammaPathLen a b c d .D := by rw [hlenD]; omega
        have h1k' : P₁.getVert k = gammaPathVert .D ⟨k, hk_ltD⟩ := by
          simpa [show k ≠ d by omega] using h1k
        have h2k := hf2 (k + 1) hk1_d
        rw [show m - (k + 1) = k by omega] at h2k
        have hadj : (gammaGraph a b c d).Adj (P₁.getVert k) (P₂.getVert k) := by
          rw [h1k', h2k]
          split_ifs with hkd
          · exact ((gammaGraph_adj_v_vert .D ⟨k, hk_ltD⟩).mpr
              (by change k + 1 = d; omega)).symm
          · exact (gammaGraph_adj_vert_vert _ _).mpr ⟨rfl, .inl rfl⟩
        exact (hPav.2 k hk1 hk_lt).2 hadj
  have h1m : C₁.getVert 1 ∈ (gammaGraph a b c d).neighborFinset s := by
    rw [mem_neighborFinset]
    simpa only [Walk.getVert_zero] using C₁.adj_getVert_succ (i := 0) (by omega)
  have h2m : C₂.getVert 1 ∈ (gammaGraph a b c d).neighborFinset s := by
    rw [mem_neighborFinset]
    simpa only [Walk.getVert_zero] using C₂.adj_getVert_succ (i := 0) (by omega)
  have h12 : C₁.getVert 1 ≠ C₂.getVert 1 := (hav.2 1 le_rfl (by omega)).1
  rw [hs_nb, Finset.mem_insert, Finset.mem_singleton] at h1m h2m
  rcases h1m with h1a | h1b <;> rcases h2m with h2a | h2b
  · exact h12 (h1a.trans h2a.symm)
  · exact hbranch C₂ C₁ h2 h1 hav.symm h2b h1a
  · exact hbranch C₁ C₂ h1 h2 hav h1b h2a
  · exact h12 (h1b.trans h2b.symm)

private def walkDrop {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ (n : ℕ) (p : G.Walk u v), G.Walk (p.getVert n) v
  | 0, p => p.copy (Walk.getVert_zero p).symm rfl
  | _ + 1, .nil => .nil
  | n + 1, .cons _ q => walkDrop n q

private lemma walkDrop_length {V : Type*} {G : SimpleGraph V} {u v : V}
    (n : ℕ) (p : G.Walk u v) : (walkDrop n p).length = p.length - n := by
  induction n generalizing u p with
  | zero => simp [walkDrop]
  | succ n ih =>
    cases p with
    | nil => simp [walkDrop]
    | cons _ q => simp [walkDrop, ih]

private lemma walkDrop_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (n j : ℕ) (p : G.Walk u v) : (walkDrop n p).getVert j = p.getVert (n + j) := by
  induction n generalizing u p with
  | zero => simp [walkDrop]
  | succ n ih =>
    cases p with
    | nil => simp [walkDrop]
    | cons _ q => simp [walkDrop, ih, Nat.succ_add]

private lemma walkDrop_isTrail {V : Type*} {G : SimpleGraph V} {u v : V}
    (n : ℕ) {p : G.Walk u v} (hp : p.IsTrail) : (walkDrop n p).IsTrail := by
  induction n generalizing u p with
  | zero => simp only [walkDrop, Walk.isTrail_copy]; exact hp
  | succ n ih =>
    cases p with
    | nil => exact hp
    | cons _ q => exact ih ⟨(List.nodup_cons.mp hp.edges_nodup).2⟩

private lemma gamma_u_reaches_v {a b c d : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) {w : GammaVertex a b c d} (W : (gammaGraph a b c d).Walk .u w)
    (hW : W.IsTrail) {L : ℕ} (haL : a ≤ L) (hbL : b ≤ L) (hcL : c ≤ L)
    (hdL : W.getVert 1 = .onD ⟨0, by omega⟩ → d ≤ L) (hlen : L + 1 ≤ W.length) :
    ∃ t : ℕ, a + 1 ≤ t ∧ t ≤ L + 1 ∧ W.getVert t = .v := by
  have reach_along : ∀ (P : GammaPath) (hP : 0 < gammaPathLen a b c d P),
      W.getVert 1 = gammaPathVert P ⟨0, hP⟩ →
      gammaPathLen a b c d P ≤ L →
      ∃ t : ℕ, a + 1 ≤ t ∧ t ≤ L + 1 ∧ W.getVert t = .v := by
    intro P hP h0eq hPL
    let W₁ := (walkDrop 1 W).copy h0eq rfl
    have hW1_tr : W₁.IsTrail := by simpa [W₁] using walkDrop_isTrail 1 hW
    have hW1_len : W₁.length = W.length - 1 := by simp [W₁, walkDrop_length]
    have hW1_get : ∀ j, W₁.getVert j = W.getVert (1 + j) := fun j ↦ by
      simp [W₁, walkDrop_getVert]
    have h2_ne : W₁.getVert 1 ≠ .u := by
      rw [hW1_get 1]
      simpa only [Nat.zero_add, Walk.getVert_zero] using
        walk_isTrail_getVert_add_two_ne hW (j := 0) (by omega)
    have h2_mem : W₁.getVert 1 ∈
        (gammaGraph a b c d).neighborFinset (gammaPathVert P ⟨0, hP⟩) := by
      rw [mem_neighborFinset]
      simpa only [Walk.getVert_zero] using W₁.adj_getVert_succ (i := 0) (by omega)
    rw [gamma_neighborFinset_vert P 0 hP, Finset.mem_insert, Finset.mem_singleton] at h2_mem
    have hstep1 := h2_mem.resolve_left h2_ne
    have hf := gamma_trace_forward P 0 hP W₁ hW1_tr ⟨fun _ ↦ hstep1, fun h0 ↦ by omega⟩
      (gammaPathLen a b c d P) (by omega) (by omega)
    rw [hW1_get] at hf
    have haP : a ≤ gammaPathLen a b c d P := by cases P <;> simp <;> omega
    exact ⟨1 + gammaPathLen a b c d P, by omega, by omega, by simpa using hf⟩
  have h1len : 1 ≤ W.length := by omega
  have hadj1 : (gammaGraph a b c d).Adj .u (W.getVert 1) := by
    simpa only [Walk.getVert_zero] using W.adj_getVert_succ (i := 0) h1len
  cases h1 : W.getVert 1 with
  | u => rw [h1] at hadj1; exact absurd hadj1 ((gammaGraph a b c d).loopless.irrefl .u)
  | v =>
    rw [h1, gammaGraph_adj_u_v] at hadj1
    have ha0 : a = 0 := by rcases hadj1 with h | h | h | h <;> first | exact h | omega
    exact ⟨1, by omega, by omega, h1⟩
  | onA i =>
    rw [h1] at hadj1
    have hi0 : i.val = 0 := gammaGraph_adj_u_onA.mp hadj1
    have hpos : 0 < gammaPathLen a b c d .A := by
      rw [gammaPathLen_A]; exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
    exact reach_along .A hpos (by rw [h1]; congr 1; exact Fin.ext hi0) haL
  | onB i =>
    rw [h1] at hadj1
    have hi0 : i.val = 0 := (gammaGraph_adj_u_vert .B i).mp hadj1
    have hpos : 0 < gammaPathLen a b c d .B := by
      rw [gammaPathLen_B]; exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
    exact reach_along .B hpos (by rw [h1]; congr 1; exact Fin.ext hi0) hbL
  | onC i =>
    rw [h1] at hadj1
    have hi0 : i.val = 0 := (gammaGraph_adj_u_vert .C i).mp hadj1
    have hpos : 0 < gammaPathLen a b c d .C := by
      rw [gammaPathLen_C]; exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
    exact reach_along .C hpos (by rw [h1]; congr 1; exact Fin.ext hi0) hcL
  | onD i =>
    rw [h1] at hadj1
    have hi0 : i.val = 0 := (gammaGraph_adj_u_vert .D i).mp hadj1
    have hpos : 0 < gammaPathLen a b c d .D := by
      rw [gammaPathLen_D]; exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hD0 : W.getVert 1 = .onD ⟨0, by omega⟩ := by rw [h1]; congr 1; exact Fin.ext hi0
    exact reach_along .D hpos hD0 (hdL hD0)

/-- **Lemma `ca1` (`Eulerian.tex:482-488`)**: if `a ≤ b ≤ c ≤ d`, `1 ≤ b`, and `c ≤ a + 1`, then
`(gammaGraph a b c d).avoidanceIndex = 1`. -/
theorem lemma_ca1 {a b c d : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hc : c ≤ a + 1) :
    (gammaGraph a b c d).avoidanceIndex = 1 := by
  have heul := gammaGraph_isEulerianGraph (a := a) hb hbc hcd
  have hcard : (gammaGraph a b c d).edgeFinset.card = a + b + c + d + 4 :=
    gammaGraph_card_edgeFinset hb hbc hcd
  have hne : (gammaGraph a b c d).edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  let m := a + b + c + d + 4
  have h_close_v : ∀ {s : GammaVertex a b c d} (P₁ P₂ : (gammaGraph a b c d).Walk s s),
      (gammaGraph a b c d).AreAvoidingWalks P₁ P₂ →
      P₁.length = m → P₂.length = m →
      ∀ t₁ t₂, 1 ≤ t₁ → t₁ < m → 1 ≤ t₂ → t₂ < m →
      (t₁ = t₂ ∨ t₁ + 1 = t₂ ∨ t₂ + 1 = t₁) →
      P₁.getVert t₁ = .v → P₂.getVert t₂ = .v → False := by
    intro s P₁ P₂ hPav hPl1 hPl2 t₁ t₂ ht1l ht1r ht2l ht2r hnear h1v h2v
    rcases hnear with rfl | h12 | h21
    · exact (hPav.2 t₁ ht1l (by omega)).1 (h1v.trans h2v.symm)
    · have hadj : (gammaGraph a b c d).Adj (P₁.getVert t₁) (P₂.getVert t₁) := by
        rw [h1v, ← h2v, ← h12]
        exact (P₂.adj_getVert_succ (i := t₁) (by omega)).symm
      exact (hPav.2 t₁ ht1l (by omega)).2 hadj
    · have hadj : (gammaGraph a b c d).Adj (P₁.getVert t₂) (P₂.getVert t₂) := by
        rw [h2v, ← h1v, ← h21]
        exact P₁.adj_getVert_succ (i := t₂) (by omega)
      exact (hPav.2 t₂ ht2l (by omega)).2 hadj
  by_cases hd_le : d ≤ a + 1
  · refine avoidanceIndex_eq_one_of_not_pair heul hne .u fun C₁ C₂ ⟨h1, h2, hav⟩ ↦ ?_
    have hm1 : C₁.length = m := by rw [h1.length_eq_card_edgeFinset, hcard]
    have hm2 : C₂.length = m := by rw [h2.length_eq_card_edgeFinset, hcard]
    obtain ⟨t₁, ht1_lo, ht1_hi, h1v⟩ := gamma_u_reaches_v hab hb hbc hcd C₁ h1.isTrail
      (L := a + 1) (by omega) (by omega) (by omega) (fun _ ↦ hd_le) (by omega)
    obtain ⟨t₂, ht2_lo, ht2_hi, h2v⟩ := gamma_u_reaches_v hab hb hbc hcd C₂ h2.isTrail
      (L := a + 1) (by omega) (by omega) (by omega) (fun _ ↦ hd_le) (by omega)
    exact h_close_v C₁ C₂ hav hm1 hm2 t₁ t₂
      (by omega) (by omega) (by omega) (by omega) (by omega) h1v h2v
  · have hd_gt : a + 2 ≤ d := by omega
    let tu := (d - a) / 2
    have htu1 : 1 ≤ tu := by dsimp [tu]; omega
    let k := tu - 1
    have hlenD : gammaPathLen a b c d .D = d := rfl
    have hk_lt : k < gammaPathLen a b c d .D := by
      simp only [hlenD]; dsimp [k, tu]; omega
    let s : GammaVertex a b c d := gammaPathVert .D ⟨k, hk_lt⟩
    refine avoidanceIndex_eq_one_of_not_pair heul hne s fun C₁ C₂ ⟨h1, h2, hav⟩ ↦ ?_
    have hm1 : C₁.length = m := by rw [h1.length_eq_card_edgeFinset, hcard]
    have hm2 : C₂.length = m := by rw [h2.length_eq_card_edgeFinset, hcard]
    let pred : GammaVertex a b c d :=
      if _h0 : k = 0 then .u
      else gammaPathVert .D ⟨k - 1, by simp only [hlenD]; dsimp [k, tu]; omega⟩
    let succ : GammaVertex a b c d :=
      gammaPathVert .D ⟨k + 1, by simp only [hlenD]; dsimp [k, tu]; omega⟩
    have hnl : ¬ k + 1 = gammaPathLen a b c d .D := by
      simp only [hlenD]; dsimp [k, tu]; omega
    have hs_nb : (gammaGraph a b c d).neighborFinset s = {pred, succ} := by
      have h := gamma_neighborFinset_vert (a := a) (b := b) (c := c) (d := d) .D k hk_lt
      simpa only [s, pred, succ, hnl, ↓reduceDIte] using h
    have hbranch : ∀ (P₁ P₂ : (gammaGraph a b c d).Walk s s), P₁.IsEulerian → P₂.IsEulerian →
        (gammaGraph a b c d).AreAvoidingWalks P₁ P₂ →
        P₁.getVert 1 = pred → P₂.getVert 1 = succ → False := by
      intro P₁ P₂ hP1 hP2 hPav hP1_1 hP2_1
      have hPl1 : P₁.length = m := by rw [hP1.length_eq_card_edgeFinset, hcard]
      have hPl2 : P₂.length = m := by rw [hP2.length_eq_card_edgeFinset, hcard]
      have htu_eq : tu = k + 1 := by dsimp [k]; omega
      have hstep1 : P₁.getVert 1 = if _hk0 : k = 0 then .u
          else gammaPathVert .D ⟨k - 1, by simp only [hlenD]; dsimp [k, tu]; omega⟩ := hP1_1
      have hback := gamma_trace_backward (a := a) (b := b) (c := c) (d := d) .D k hk_lt P₁
        hP1.isTrail (by rw [hPl1]; dsimp [m]; omega) hstep1
      have hP1_tu : P₁.getVert tu = .u := by
        have h := hback (k + 1) le_rfl (by rw [hPl1]; dsimp [m, k, tu]; omega)
        simpa only [← htu_eq, ↓reduceDIte] using h
      have hP1_prev : P₁.getVert (tu - 1) = .onD ⟨0, by omega⟩ := by
        have h := hback (tu - 1) (by dsimp [k]; omega) (by rw [hPl1]; dsimp [m, tu]; omega)
        have hne : tu - 1 ≠ k + 1 := by dsimp [k]; omega
        simp only [hne, ↓reduceDIte] at h
        exact h.trans (congrArg (gammaPathVert (a := a) (b := b) (c := c) (d := d) .D)
          (Fin.ext (by dsimp [k]; omega)))
      let W₁ := (walkDrop tu P₁).copy hP1_tu rfl
      have hW1_tr : W₁.IsTrail := by simpa [W₁] using walkDrop_isTrail tu hP1.isTrail
      have hW1_len : W₁.length = m - tu := by simp [W₁, walkDrop_length, hPl1]
      have hW1_get : ∀ j, W₁.getVert j = P₁.getVert (tu + j) := fun j ↦ by
        simp [W₁, walkDrop_getVert]
      have hW1_ne_D0 : W₁.getVert 1 ≠ .onD ⟨0, by omega⟩ := by
        rw [hW1_get 1, ← hP1_prev, show tu + 1 = (tu - 1) + 2 by omega]
        exact walk_isTrail_getVert_add_two_ne hP1.isTrail
          (j := tu - 1) (by rw [hPl1]; dsimp [m, tu]; omega)
      have hW1_len_ge : a + 1 + 1 ≤ W₁.length := by
        rw [hW1_len]; dsimp [m, tu]; omega
      obtain ⟨t0, ht0_lo, ht0_hi, h1v0⟩ := gamma_u_reaches_v hab hb hbc hcd W₁ hW1_tr
        (L := a + 1) (by omega) (by omega) (by omega) (fun h ↦ absurd h hW1_ne_D0)
        hW1_len_ge
      rw [hW1_get t0] at h1v0
      have hstep2 : P₂.getVert 1 = if hk1 : k + 1 = gammaPathLen a b c d .D then .v
          else gammaPathVert .D ⟨k + 1, by simp only [hlenD]; dsimp [k, tu]; omega⟩ := by
        simpa only [hnl, ↓reduceDIte] using hP2_1
      have hfwd := gamma_trace_forward (a := a) (b := b) (c := c) (d := d) .D k hk_lt P₂
        hP2.isTrail ⟨fun _ ↦ hstep2, fun _ _ ↦ hstep2⟩
      have h2v : P₂.getVert (d + 1 - tu) = .v := by
        have h := hfwd (d + 1 - tu)
          (by rw [hlenD]; dsimp [k, tu]; omega)
          (by rw [hPl2]; dsimp [m, k, tu]; omega)
        have heq : k + (d + 1 - tu) = gammaPathLen a b c d .D := by
          rw [hlenD]; dsimp [k, tu]; omega
        simpa only [heq, ↓reduceDIte] using h
      have h1_lt : tu + t0 < m := by dsimp [m, tu]; omega
      have h2_lo : 1 ≤ d + 1 - tu := by dsimp [tu]; omega
      have h2_lt : d + 1 - tu < m := by dsimp [m, tu]; omega
      have hnear : tu + t0 = d + 1 - tu ∨ (tu + t0) + 1 = d + 1 - tu ∨
          (d + 1 - tu) + 1 = tu + t0 := by dsimp [tu]; omega
      exact h_close_v P₁ P₂ hPav hPl1 hPl2 (tu + t0) (d + 1 - tu)
        (by omega) h1_lt h2_lo h2_lt hnear h1v0 h2v
    have h1m : C₁.getVert 1 ∈ (gammaGraph a b c d).neighborFinset s := by
      rw [mem_neighborFinset]
      simpa only [Walk.getVert_zero] using C₁.adj_getVert_succ (i := 0) (by omega)
    have h2m : C₂.getVert 1 ∈ (gammaGraph a b c d).neighborFinset s := by
      rw [mem_neighborFinset]
      simpa only [Walk.getVert_zero] using C₂.adj_getVert_succ (i := 0) (by omega)
    have h12 : C₁.getVert 1 ≠ C₂.getVert 1 := (hav.2 1 le_rfl (by omega)).1
    rw [hs_nb, Finset.mem_insert, Finset.mem_singleton] at h1m h2m
    rcases h1m with h1a | h1b <;> rcases h2m with h2a | h2b
    · exact h12 (h1a.trans h2a.symm)
    · exact hbranch C₁ C₂ h1 h2 hav h1a h2b
    · exact hbranch C₂ C₁ h2 h1 hav.symm h2a h1b
    · exact h12 (h1b.trans h2b.symm)

end NegativeGammaLemmas

/-! ### Positive $\Gamma(a, b, c, d)$ theorems (`a0`, `ba3`, `a1b4`) and `fig:minimal_8` (a) -/

section PositiveGammaTheorems

private lemma gammaVertex_cover {a b c d : ℕ} (y : GammaVertex a b c d) :
    y = .u ∨ y = .v ∨ ∃ (Q : GammaPath) (j : Fin (gammaPathLen a b c d Q)),
      y = gammaPathVert Q j := by
  cases y with
  | u => exact .inl rfl
  | v => exact .inr (.inl rfl)
  | onA j => exact .inr (.inr ⟨.A, j, rfl⟩)
  | onB j => exact .inr (.inr ⟨.B, j, rfl⟩)
  | onC j => exact .inr (.inr ⟨.C, j, rfl⟩)
  | onD j => exact .inr (.inr ⟨.D, j, rfl⟩)

private lemma isAvoidingPair_map_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {u : V} {w : W} (hu : φ u = w)
    (h : ∃ C₁ C₂ : G.Walk u u, G.IsAvoidingPair C₁ C₂) :
    ∃ C₁' C₂' : H.Walk w w, H.IsAvoidingPair C₁' C₂' := by
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := h
  subst hu
  exact ⟨C₁.map φ.toHom, C₂.map φ.toHom, h1.map_iso φ, h2.map_iso φ, hav.map_iso φ⟩

private lemma walk_fin2_coloring {V : Type*} {G : SimpleGraph V} {f : V → Fin 2}
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → f x ≠ f y) {u v : V} (p : G.Walk u v) :
    Even p.length ↔ f u = f v := by
  have h2 : ∀ a b c : Fin 2, a ≠ b → (¬ (b = c) ↔ a = c) := by decide
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    simp only [Walk.length_cons, Nat.even_add_one, ih]
    exact h2 (f x) (f y) (f z) (hf hxy)

private lemma gammaFourWalkUV_eq_1 {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {P₁ P₂ P₃ P₄ : GammaPath} (hperm : [P₁, P₂, P₃, P₄].Perm [.A, .B, .C, .D])
    {t : ℕ} (ht1 : 1 ≤ t) (htm : t < gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
      gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d P₁)
    (h : (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t =
      gammaPathVert P₁ ⟨i, hi⟩) :
    t = i + 1 := by
  obtain ⟨h12, h13, h14, _, _, _⟩ := nodup_four_ne (hperm.nodup_iff.mpr (by decide))
  rcases gammaFourWalkUV_eq_vert hb hbc hcd P₁ P₂ P₃ P₄ ht1 htm hi h with
    ⟨_, ht⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩
  · exact ht
  · exact absurd hZ h12
  · exact absurd hZ h13
  · exact absurd hZ h14

private lemma gammaFourWalkUV_eq_2 {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {P₁ P₂ P₃ P₄ : GammaPath} (hperm : [P₁, P₂, P₃, P₄].Perm [.A, .B, .C, .D])
    {t : ℕ} (ht1 : 1 ≤ t) (htm : t < gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
      gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d P₂)
    (h : (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t =
      gammaPathVert P₂ ⟨i, hi⟩) :
    t = gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 1 - i := by
  obtain ⟨h12, _, _, h23, h24, _⟩ := nodup_four_ne (hperm.nodup_iff.mpr (by decide))
  rcases gammaFourWalkUV_eq_vert hb hbc hcd P₁ P₂ P₃ P₄ ht1 htm hi h with
    ⟨hZ, _⟩ | ⟨_, ht⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩
  · exact absurd hZ h12.symm
  · exact ht
  · exact absurd hZ h23
  · exact absurd hZ h24

private lemma gammaFourWalkUV_eq_3 {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {P₁ P₂ P₃ P₄ : GammaPath} (hperm : [P₁, P₂, P₃, P₄].Perm [.A, .B, .C, .D])
    {t : ℕ} (ht1 : 1 ≤ t) (htm : t < gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
      gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d P₃)
    (h : (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t =
      gammaPathVert P₃ ⟨i, hi⟩) :
    t = gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 3 + i := by
  obtain ⟨_, h13, _, h23, _, h34⟩ := nodup_four_ne (hperm.nodup_iff.mpr (by decide))
  rcases gammaFourWalkUV_eq_vert hb hbc hcd P₁ P₂ P₃ P₄ ht1 htm hi h with
    ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨_, ht⟩ | ⟨hZ, _⟩
  · exact absurd hZ h13.symm
  · exact absurd hZ h23.symm
  · exact ht
  · exact absurd hZ h34

private lemma gammaFourWalkUV_eq_4 {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {P₁ P₂ P₃ P₄ : GammaPath} (hperm : [P₁, P₂, P₃, P₄].Perm [.A, .B, .C, .D])
    {t : ℕ} (ht1 : 1 ≤ t) (htm : t < gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
      gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d P₄)
    (h : (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t =
      gammaPathVert P₄ ⟨i, hi⟩) :
    t = gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
      gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 3 - i := by
  obtain ⟨_, _, h14, _, h24, h34⟩ := nodup_four_ne (hperm.nodup_iff.mpr (by decide))
  rcases gammaFourWalkUV_eq_vert hb hbc hcd P₁ P₂ P₃ P₄ ht1 htm hi h with
    ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨_, ht⟩
  · exact absurd hZ h14.symm
  · exact absurd hZ h24.symm
  · exact absurd hZ h34.symm
  · exact ht

/-- Characterization of bipartiteness for `gammaGraph 0 b c d` (`Eulerian.tex:495-498`):
$\Gamma(0, b, c, d)$ is bipartite if and only if `b`, `c`, and `d` are all even. -/
theorem theorem_a0_isBipartite_iff (b c d : ℕ) :
    (gammaGraph 0 b c d).IsBipartite ↔ Even b ∧ Even c ∧ Even d := by
  constructor
  · rintro ⟨col⟩
    have hadj_uv : (gammaGraph 0 b c d).Adj .u .v := gammaGraph_adj_u_v.mpr (.inl rfl)
    have hne_uv : col .u ≠ col .v := col.valid hadj_uv
    have path_even : ∀ (P : GammaPath), Even (gammaPathLen 0 b c d P) := fun P ↦ by
      by_cases h0 : gammaPathLen 0 b c d P = 0
      · rw [h0]; exact ⟨0, rfl⟩
      · let w := gammaWalkUV (a := 0) (b := b) (c := c) (d := d) P (fun h ↦ absurd h h0)
        have hev := (walk_fin2_coloring (fun _ _ h ↦ col.valid h) w).mp
        rw [gammaWalkUV_length, Nat.even_add_one] at hev
        by_contra hodd
        exact hne_uv (hev hodd)
    exact ⟨path_even .B, path_even .C, path_even .D⟩
  · rintro ⟨hb, hc, hd⟩
    let col : GammaVertex 0 b c d → Fin 2
      | .u => 0
      | .v => 1
      | .onA i => Fin.elim0 i
      | .onB i => if Even i.val then 1 else 0
      | .onC i => if Even i.val then 1 else 0
      | .onD i => if Even i.val then 1 else 0
    have col_vert : ∀ (P : GammaPath) (i : Fin (gammaPathLen 0 b c d P)),
        col (gammaPathVert P i) = if Even i.val then 1 else 0 := fun P i ↦ by
      cases P with
      | A => exact Fin.elim0 i
      | B => rfl
      | C => rfl
      | D => rfl
    have len_even : ∀ P : GammaPath, Even (gammaPathLen 0 b c d P)
      | .A => ⟨0, rfl⟩
      | .B => hb
      | .C => hc
      | .D => hd
    have hstep : ∀ {L : ℕ} (hL : Even L) {i : Fin L}, i.val + 1 = L → ¬ Even i.val := by
      intro L hL i hi hev
      rw [← hi, Nat.even_add_one] at hL
      exact hL hev
    have hconsec : ∀ i j : ℕ, i + 1 = j ∨ j + 1 = i →
        (if Even i then (1 : Fin 2) else 0) ≠ (if Even j then 1 else 0) := by
      intro i j hij
      rcases hij with rfl | rfl
      · simp only [Nat.even_add_one]; by_cases h : Even i <;> simp [h]
      · simp only [Nat.even_add_one]; by_cases h : Even j <;> simp [h]
    refine ⟨Coloring.mk col fun {x y} h ↦ ?_⟩
    rcases gammaVertex_cover x with rfl | rfl | ⟨P, i, rfl⟩
    · rcases gammaVertex_cover y with rfl | rfl | ⟨Q, j, rfl⟩
      · exact absurd h ((gammaGraph 0 b c d).loopless.irrefl .u)
      · simp [col]
      · rw [gammaGraph_adj_u_vert] at h; rw [col_vert]; simp [col, h]
    · rcases gammaVertex_cover y with rfl | rfl | ⟨Q, j, rfl⟩
      · simp [col]
      · exact absurd h ((gammaGraph 0 b c d).loopless.irrefl .v)
      · rw [gammaGraph_adj_v_vert] at h; rw [col_vert]
        simp [col, hstep (len_even Q) h]
    · rcases gammaVertex_cover y with rfl | rfl | ⟨Q, j, rfl⟩
      · rw [adj_comm, gammaGraph_adj_u_vert] at h; rw [col_vert]; simp [col, h]
      · rw [adj_comm, gammaGraph_adj_v_vert] at h; rw [col_vert]
        simp [col, hstep (len_even P) h]
      · rw [gammaGraph_adj_vert_vert] at h
        obtain ⟨rfl, hij⟩ := h
        rw [col_vert, col_vert]
        exact hconsec i.val j.val hij

/-- **Theorem `a0` (`Eulerian.tex:492-515`)**: for `1 ≤ b ≤ c ≤ d` with `d < b + c + 3`,
`(gammaGraph 0 b c d).avoidanceIndex = 2 ↔ (gammaGraph 0 b c d).IsBipartite`. -/
theorem theorem_a0 {b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < b + c + 3) :
    (gammaGraph 0 b c d).avoidanceIndex = 2 ↔ (gammaGraph 0 b c d).IsBipartite := by
  have heul := gammaGraph_isEulerianGraph (a := 0) hb hbc hcd
  have hcard : (gammaGraph 0 b c d).edgeFinset.card = 0 + b + c + d + 4 :=
    gammaGraph_card_edgeFinset hb hbc hcd
  have hne : (gammaGraph 0 b c d).edgeFinset.Nonempty := by
    rw [← Finset.card_pos, hcard]; omega
  constructor
  · intro hav
    by_contra hnbip
    have hodd_case : ∀ P : GammaPath, 1 ≤ gammaPathLen 0 b c d P →
        gammaPathLen 0 b c d P % 2 = 1 → (gammaGraph 0 b c d).avoidanceIndex = 1 := by
      intro P hPpos hPodd
      let lP := gammaPathLen 0 b c d P
      let k := lP / 2
      have hk : k < gammaPathLen 0 b c d P := by dsimp [k, lP]; omega
      let s : GammaVertex 0 b c d := gammaPathVert P ⟨k, hk⟩
      refine avoidanceIndex_eq_one_of_not_pair heul hne s fun C₁ C₂ ⟨h1, h2, hav_pair⟩ ↦ ?_
      let m := 0 + b + c + d + 4
      have hm1 : C₁.length = m := by rw [h1.length_eq_card_edgeFinset, hcard]
      have hm2 : C₂.length = m := by rw [h2.length_eq_card_edgeFinset, hcard]
      have hlP_le : lP ≤ d := by cases P <;> simp [lP] <;> omega
      have hkm : k + 1 < m := by dsimp [k, m]; omega
      let pred : GammaVertex 0 b c d :=
        if _h0 : k = 0 then .u else gammaPathVert P ⟨k - 1, by omega⟩
      let succ : GammaVertex 0 b c d :=
        if _hl : k + 1 = gammaPathLen 0 b c d P then .v
        else gammaPathVert P ⟨k + 1, by omega⟩
      have hs_nb : (gammaGraph 0 b c d).neighborFinset s = {pred, succ} :=
        gamma_neighborFinset_vert P k hk
      have hbranch : ∀ (P₁ P₂ : (gammaGraph 0 b c d).Walk s s),
          P₁.IsEulerian → P₂.IsEulerian → (gammaGraph 0 b c d).AreAvoidingWalks P₁ P₂ →
          P₁.getVert 1 = pred → P₂.getVert 1 = succ → False := by
        intro P₁ P₂ hP1 hP2 hPav hP1_1 hP2_1
        have hPl1 : P₁.length = m := by rw [hP1.length_eq_card_edgeFinset, hcard]
        have hPl2 : P₂.length = m := by rw [hP2.length_eq_card_edgeFinset, hcard]
        have hback := gamma_trace_backward (a := 0) (b := b) (c := c) (d := d) P k hk P₁
          hP1.isTrail (by rw [hPl1]; dsimp [m]; omega) hP1_1
        have h1u : P₁.getVert (k + 1) = .u := by
          have h := hback (k + 1) le_rfl (by rw [hPl1]; omega)
          simpa only [↓reduceDIte] using h
        have hfwd := gamma_trace_forward (a := 0) (b := b) (c := c) (d := d) P k hk P₂
          hP2.isTrail ⟨fun _ ↦ hP2_1, fun _ _ ↦ hP2_1⟩
        have h2v : P₂.getVert (k + 1) = .v := by
          have h := hfwd (k + 1) (by dsimp [lP, k] at *; omega) (by rw [hPl2]; omega)
          have heq : k + (k + 1) = gammaPathLen 0 b c d P := by dsimp [lP, k] at *; omega
          simpa only [heq, ↓reduceDIte] using h
        have hadj : (gammaGraph 0 b c d).Adj (P₁.getVert (k + 1)) (P₂.getVert (k + 1)) := by
          rw [h1u, h2v, gammaGraph_adj_u_v]; exact .inl rfl
        exact (hPav.2 (k + 1) (by omega) (by rw [hPl1]; exact hkm)).2 hadj
      have h1m : C₁.getVert 1 ∈ (gammaGraph 0 b c d).neighborFinset s := by
        rw [mem_neighborFinset]
        simpa only [Walk.getVert_zero] using C₁.adj_getVert_succ (i := 0) (by omega)
      have h2m : C₂.getVert 1 ∈ (gammaGraph 0 b c d).neighborFinset s := by
        rw [mem_neighborFinset]
        simpa only [Walk.getVert_zero] using C₂.adj_getVert_succ (i := 0) (by omega)
      have h12 : C₁.getVert 1 ≠ C₂.getVert 1 := (hav_pair.2 1 le_rfl (by omega)).1
      rw [hs_nb, Finset.mem_insert, Finset.mem_singleton] at h1m h2m
      rcases h1m with h1a | h1b <;> rcases h2m with h2a | h2b
      · exact h12 (h1a.trans h2a.symm)
      · exact hbranch C₁ C₂ h1 h2 hav_pair h1a h2b
      · exact hbranch C₂ C₁ h2 h1 hav_pair.symm h2a h1b
      · exact h12 (h1b.trans h2b.symm)
    have hnot : ¬ (Even b ∧ Even c ∧ Even d) := fun h ↦
      hnbip ((theorem_a0_isBipartite_iff b c d).mpr h)
    have h1 : (gammaGraph 0 b c d).avoidanceIndex = 1 := by
      by_cases hb_ev : Even b
      · by_cases hc_ev : Even c
        · have hd_odd : Odd d := Nat.not_even_iff_odd.mp fun h ↦ hnot ⟨hb_ev, hc_ev, h⟩
          exact hodd_case .D (by simp; omega) (Nat.odd_iff.mp hd_odd)
        · exact hodd_case .C (by simp; omega)
            (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hc_ev))
      · exact hodd_case .B (by simp; omega)
          (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hb_ev))
    omega
  · intro hbip
    obtain ⟨hb_ev, _, _⟩ := (theorem_a0_isBipartite_iff b c d).mp hbip
    have hb2 : 2 ≤ b := by obtain ⟨t, ht⟩ := hb_ev; omega
    refine le_antisymm (gammaGraph_avoidanceIndex_le_two hb hbc hcd) ?_
    refine IsDoublyEulerian.two_le_avoidanceIndex hne ?_
    refine isDoublyEulerian_iff.mpr ⟨heul, fun s ↦ ?_⟩
    obtain ⟨s0, t0, hbip_st⟩ := isBipartite_iff_exists_isBipartiteWith.mp hbip
    have hu_pair : ∃ C₁ C₂ : (gammaGraph 0 b c d).Walk .u .u,
        (gammaGraph 0 b c d).IsAvoidingPair C₁ C₂ := by
      let C₁ := gammaFourWalkUV (a := 0) hb hbc hcd .D .C .B .A
      let C₂ := gammaFourWalkUV (a := 0) hb hbc hcd .A .B .D .C
      have hp1 : [GammaPath.D, .C, .B, .A].Perm [.A, .B, .C, .D] :=
        (List.perm_append_comm (l₁ := [GammaPath.D, .C]) (l₂ := [.B, .A])).trans
          (List.Perm.append
            (List.Perm.swap GammaPath.A .B [])
            (List.Perm.swap GammaPath.C .D []))
      have hp2 : [GammaPath.A, .B, .D, .C].Perm [.A, .B, .C, .D] :=
        List.Perm.cons .A (List.Perm.cons .B (List.Perm.swap GammaPath.C .D []))
      refine ⟨C₁, C₂,
        gammaFourWalkUV_isEulerian hb hbc hcd hp1,
        gammaFourWalkUV_isEulerian hb hbc hcd hp2,
        AreAvoidingWalks.of_isBipartiteWith hbip_st
          (by simp only [C₁, C₂, gammaFourWalkUV_length]; omega)
          fun t ht1 htm heq ↦ ?_⟩
      rw [gammaFourWalkUV_length] at htm
      have htm2 : t < gammaPathLen 0 b c d .A + gammaPathLen 0 b c d .B +
          gammaPathLen 0 b c d .D + gammaPathLen 0 b c d .C + 4 := by
        simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at htm ⊢
        omega
      rcases gammaVertex_cover (C₁.getVert t) with h1u | h1v | ⟨Z, i, h1Z⟩
      · have h1 := gammaFourWalkUV_eq_u hb hbc hcd .D .C .B .A ht1 htm h1u
        have h2 := gammaFourWalkUV_eq_u hb hbc hcd .A .B .D .C ht1 htm2 (heq.symm.trans h1u)
        simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h1 h2
        omega
      · have h1 := gammaFourWalkUV_eq_v hb hbc hcd .D .C .B .A ht1 htm h1v
        have h2 := gammaFourWalkUV_eq_v hb hbc hcd .A .B .D .C ht1 htm2 (heq.symm.trans h1v)
        simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h1 h2
        rcases h1 with ht1' | ht1' <;> rcases h2 with ht2' | ht2' <;> omega
      · have hi := i.isLt
        cases Z
        · have hi' : i.val < 0 := hi; omega
        · have h1 := gammaFourWalkUV_eq_3 hb hbc hcd hp1 ht1 htm hi h1Z
          have h2 := gammaFourWalkUV_eq_2 hb hbc hcd hp2 ht1 htm2 hi (heq.symm.trans h1Z)
          simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h1 h2
          omega
        · have h1 := gammaFourWalkUV_eq_2 hb hbc hcd hp1 ht1 htm hi h1Z
          have h2 := gammaFourWalkUV_eq_4 hb hbc hcd hp2 ht1 htm2 hi (heq.symm.trans h1Z)
          simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h1 h2
          omega
        · have h1 := gammaFourWalkUV_eq_1 hb hbc hcd hp1 ht1 htm hi h1Z
          have h2 := gammaFourWalkUV_eq_3 hb hbc hcd hp2 ht1 htm2 hi (heq.symm.trans h1Z)
          simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_D] at h1 h2
          omega
    have h_any : ∀ (X U V W : GammaPath), [X, U, V, W].Perm [.A, .B, .C, .D] →
        U = .A → gammaPathLen 0 b c d V ≤ gammaPathLen 0 b c d W →
        ∀ i : Fin (gammaPathLen 0 b c d X),
        ∃ C₁ C₂ : (gammaGraph 0 b c d).Walk (gammaPathVert X i) (gammaPathVert X i),
          (gammaGraph 0 b c d).IsAvoidingPair C₁ C₂ := by
      intro X U V W hperm hU hVW i
      let k := i.val
      let r := gammaPathLen 0 b c d X - 1 - k
      have hk : k < gammaPathLen 0 b c d X := i.isLt
      have hkr : k + r + 1 = gammaPathLen 0 b c d X := by dsimp [k, r]; omega
      by_cases hle : k ≤ r
      · simpa [k] using gammaSplit_avoiding_bipartite hbip hb2 hbc hcd hd X U V W
          hperm hU hVW hk hkr hle
      · have hr : r < gammaPathLen 0 b c d X := by omega
        have hrk : r + k + 1 = gammaPathLen 0 b c d X := by omega
        have hswap : gammaSwapIso 0 b c d (gammaPathVert X ⟨r, hr⟩) = gammaPathVert X i := by
          rw [gammaSwapIso_vert]; congr 1; apply Fin.ext; dsimp [k, r]; omega
        exact isAvoidingPair_map_iso (gammaSwapIso 0 b c d) hswap
          (gammaSplit_avoiding_bipartite hbip hb2 hbc hcd hd X U V W hperm hU hVW hr hrk
            (by omega))
    cases s with
    | u => exact hu_pair
    | v => exact isAvoidingPair_map_iso (gammaSwapIso 0 b c d) (gammaSwapIso_u 0 b c d) hu_pair
    | onA i => exact Fin.elim0 i
    | onB i =>
      exact h_any .B .A .C .D (List.Perm.swap GammaPath.A .B [.C, .D]) rfl
        (by simp; omega) i
    | onC i =>
      exact h_any .C .A .B .D
        ((List.Perm.swap GammaPath.A .C [.B, .D]).trans
          (List.Perm.cons GammaPath.A (List.Perm.swap GammaPath.B .C [.D])))
        rfl (by simp; omega) i
    | onD i =>
      exact h_any .D .A .B .C
        ((List.Perm.swap GammaPath.A .D [.B, .C]).trans
          (List.Perm.cons GammaPath.A ((List.Perm.swap GammaPath.B .D [.C]).trans
            (List.Perm.cons GammaPath.B (List.Perm.swap GammaPath.C .D [])))))
        rfl (by simp; omega) i

/-- **Theorem `ba3` (`Eulerian.tex:586-588`)**: for `1 ≤ a`, `a + 3 ≤ b ≤ c ≤ d`, and
`d < a + b + c + 3`, `(gammaGraph a b c d).avoidanceIndex = 2`. -/
theorem theorem_ba3 {a b c d : ℕ} (ha : 1 ≤ a) (hab : a + 3 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hd : d < a + b + c + 3) :
    (gammaGraph a b c d).avoidanceIndex = 2 := by
  have hb1 : 1 ≤ b := by omega
  have heul := gammaGraph_isEulerianGraph (a := a) hb1 hbc hcd
  have hcard : (gammaGraph a b c d).edgeFinset.card = a + b + c + d + 4 :=
    gammaGraph_card_edgeFinset hb1 hbc hcd
  have hne : (gammaGraph a b c d).edgeFinset.Nonempty := by
    rw [← Finset.card_pos, hcard]; omega
  refine le_antisymm (gammaGraph_avoidanceIndex_le_two hb1 hbc hcd) ?_
  refine IsDoublyEulerian.two_le_avoidanceIndex hne ?_
  refine isDoublyEulerian_iff.mpr ⟨heul, fun s ↦ ?_⟩
  have hu_pair : ∃ C₁ C₂ : (gammaGraph a b c d).Walk .u .u,
      (gammaGraph a b c d).IsAvoidingPair C₁ C₂ := by
    let C₁ := gammaFourWalkUV (a := a) hb1 hbc hcd .A .C .D .B
    let C₂ := gammaFourWalkUV (a := a) hb1 hbc hcd .B .C .D .A
    have hp1 : [GammaPath.A, .C, .D, .B].Perm [.A, .B, .C, .D] :=
      List.Perm.cons .A
        ((List.Perm.cons GammaPath.C (List.Perm.swap GammaPath.B .D [])).trans
          (List.Perm.swap GammaPath.B .C [.D]))
    have hp2 : [GammaPath.B, .C, .D, .A].Perm [.A, .B, .C, .D] :=
      (List.Perm.cons GammaPath.B
        (List.Perm.cons GammaPath.C (List.Perm.swap GammaPath.A .D []))).trans
        ((List.Perm.cons GammaPath.B (List.Perm.swap GammaPath.A .C [.D])).trans
          (List.Perm.swap GammaPath.A .B [.C, .D]))
    refine ⟨C₁, C₂,
      gammaFourWalkUV_isEulerian hb1 hbc hcd hp1,
      gammaFourWalkUV_isEulerian hb1 hbc hcd hp2,
      by simp [C₁, C₂, gammaFourWalkUV_length]; omega,
      fun t ht1 htm ↦ ?_⟩
    rw [gammaFourWalkUV_length] at htm
    have htm2 : t < gammaPathLen a b c d .B + gammaPathLen a b c d .C +
        gammaPathLen a b c d .D + gammaPathLen a b c d .A + 4 := by
      simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at htm ⊢
      omega
    rw [gammaConflict_def_eq]
    intro hcon
    rcases gammaVertex_cover (C₁.getVert t) with h1u | h1v | ⟨Z, i, h1Z⟩
    · have h1 := gammaFourWalkUV_eq_u hb1 hbc hcd .A .C .D .B ht1 htm h1u
      simp only [gammaPathLen_A, gammaPathLen_C] at h1
      rcases gammaConflict_u ha hb1 hbc hcd (h1u ▸ hcon) with h2u | ⟨Q, hQ, h2Q⟩
      · have h2 := gammaFourWalkUV_eq_u hb1 hbc hcd .B .C .D .A ht1 htm2 h2u
        simp only [gammaPathLen_B, gammaPathLen_C] at h2
        omega
      · cases Q
        · have h2 := gammaFourWalkUV_eq_4 hb1 hbc hcd hp2 ht1 htm2 hQ h2Q
          simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h2
          omega
        · have h2 := gammaFourWalkUV_eq_1 hb1 hbc hcd hp2 ht1 htm2 hQ h2Q
          omega
        · have h2 := gammaFourWalkUV_eq_2 hb1 hbc hcd hp2 ht1 htm2 hQ h2Q
          simp only [gammaPathLen_B, gammaPathLen_C] at h2
          omega
        · have h2 := gammaFourWalkUV_eq_3 hb1 hbc hcd hp2 ht1 htm2 hQ h2Q
          simp only [gammaPathLen_B, gammaPathLen_C] at h2
          omega
    · have h1 := gammaFourWalkUV_eq_v hb1 hbc hcd .A .C .D .B ht1 htm h1v
      simp only [gammaPathLen_A, gammaPathLen_C, gammaPathLen_D] at h1
      rcases gammaConflict_v ha hb1 hbc hcd (h1v ▸ hcon) with h2v | ⟨Q, hQ, h2Q⟩
      · have h2 := gammaFourWalkUV_eq_v hb1 hbc hcd .B .C .D .A ht1 htm2 h2v
        simp only [gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h2
        rcases h1 with ht1' | ht1' <;> rcases h2 with ht2' | ht2' <;> omega
      · cases Q
        · have h2 := gammaFourWalkUV_eq_4 hb1 hbc hcd hp2 ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q
          simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h2
          rcases h1 with ht1' | ht1' <;> omega
        · have h2 := gammaFourWalkUV_eq_1 hb1 hbc hcd hp2 ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q
          simp only [gammaPathLen_B] at h2
          rcases h1 with ht1' | ht1' <;> omega
        · have h2 := gammaFourWalkUV_eq_2 hb1 hbc hcd hp2 ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q
          simp only [gammaPathLen_B, gammaPathLen_C] at h2
          rcases h1 with ht1' | ht1' <;> omega
        · have h2 := gammaFourWalkUV_eq_3 hb1 hbc hcd hp2 ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q
          simp only [gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h2
          rcases h1 with ht1' | ht1' <;> omega
    · have hi := i.isLt
      rcases gammaConflict_vert i.isLt (h1Z ▸ hcon) with
        ⟨h2u, hi0⟩ | ⟨h2v, hilast⟩ | ⟨j, hj, h2Z, hij⟩
      · have h2 := gammaFourWalkUV_eq_u hb1 hbc hcd .B .C .D .A ht1 htm2 h2u
        simp only [gammaPathLen_B, gammaPathLen_C] at h2
        cases Z
        · have h1 := gammaFourWalkUV_eq_1 hb1 hbc hcd hp1 ht1 htm hi h1Z
          omega
        · have h1 := gammaFourWalkUV_eq_4 hb1 hbc hcd hp1 ht1 htm hi h1Z
          simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h1
          omega
        · have h1 := gammaFourWalkUV_eq_2 hb1 hbc hcd hp1 ht1 htm hi h1Z
          simp only [gammaPathLen_A, gammaPathLen_C] at h1
          omega
        · have h1 := gammaFourWalkUV_eq_3 hb1 hbc hcd hp1 ht1 htm hi h1Z
          simp only [gammaPathLen_A, gammaPathLen_C, gammaPathLen_D] at h1
          omega
      · have h2 := gammaFourWalkUV_eq_v hb1 hbc hcd .B .C .D .A ht1 htm2 h2v
        simp only [gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h2
        cases Z
        · have h1 := gammaFourWalkUV_eq_1 hb1 hbc hcd hp1 ht1 htm hi h1Z
          have hil' : i.val + 1 = a := hilast
          rcases h2 with ht2' | ht2' <;> omega
        · have h1 := gammaFourWalkUV_eq_4 hb1 hbc hcd hp1 ht1 htm hi h1Z
          have hil' : i.val + 1 = b := hilast
          simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h1
          rcases h2 with ht2' | ht2' <;> omega
        · have h1 := gammaFourWalkUV_eq_2 hb1 hbc hcd hp1 ht1 htm hi h1Z
          have hil' : i.val + 1 = c := hilast
          simp only [gammaPathLen_A, gammaPathLen_C] at h1
          rcases h2 with ht2' | ht2' <;> omega
        · have h1 := gammaFourWalkUV_eq_3 hb1 hbc hcd hp1 ht1 htm hi h1Z
          have hil' : i.val + 1 = d := hilast
          simp only [gammaPathLen_A, gammaPathLen_C, gammaPathLen_D] at h1
          rcases h2 with ht2' | ht2' <;> omega
      · cases Z
        · have h1 := gammaFourWalkUV_eq_1 hb1 hbc hcd hp1 ht1 htm hi h1Z
          have h2 := gammaFourWalkUV_eq_4 hb1 hbc hcd hp2 ht1 htm2 hj h2Z
          have hi' : i.val < a := hi; have hj' : j < a := hj
          simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h2
          omega
        · have h1 := gammaFourWalkUV_eq_4 hb1 hbc hcd hp1 ht1 htm hi h1Z
          have h2 := gammaFourWalkUV_eq_1 hb1 hbc hcd hp2 ht1 htm2 hj h2Z
          have hi' : i.val < b := hi; have hj' : j < b := hj
          simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h1
          omega
        · have h1 := gammaFourWalkUV_eq_2 hb1 hbc hcd hp1 ht1 htm hi h1Z
          have h2 := gammaFourWalkUV_eq_2 hb1 hbc hcd hp2 ht1 htm2 hj h2Z
          have hi' : i.val < c := hi; have hj' : j < c := hj
          simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C] at h1 h2
          rcases hij with rfl | hij | hij <;> omega
        · have h1 := gammaFourWalkUV_eq_3 hb1 hbc hcd hp1 ht1 htm hi h1Z
          have h2 := gammaFourWalkUV_eq_3 hb1 hbc hcd hp2 ht1 htm2 hj h2Z
          have hi' : i.val < d := hi; have hj' : j < d := hj
          simp only [gammaPathLen_A, gammaPathLen_B, gammaPathLen_C, gammaPathLen_D] at h1 h2
          rcases hij with rfl | hij | hij <;> omega
  have h_any : ∀ (X U V W : GammaPath), [X, U, V, W].Perm [.A, .B, .C, .D] →
      gammaPathLen a b c d U ≤ gammaPathLen a b c d V →
      gammaPathLen a b c d V ≤ gammaPathLen a b c d W →
      ∀ i : Fin (gammaPathLen a b c d X),
      ∃ C₁ C₂ : (gammaGraph a b c d).Walk (gammaPathVert X i) (gammaPathVert X i),
        (gammaGraph a b c d).IsAvoidingPair C₁ C₂ := by
    intro X U V W hperm hUV hVW i
    let k := i.val
    let r := gammaPathLen a b c d X - 1 - k
    have hk : k < gammaPathLen a b c d X := i.isLt
    have hkr : k + r + 1 = gammaPathLen a b c d X := by dsimp [k, r]; omega
    by_cases hle : k ≤ r
    · simpa [k] using gammaSplit_avoiding_ba3 ha hab hbc hcd hd X U V W
        hperm hUV hVW hk hkr hle
    · have hr : r < gammaPathLen a b c d X := by omega
      have hrk : r + k + 1 = gammaPathLen a b c d X := by omega
      have hswap : gammaSwapIso a b c d (gammaPathVert X ⟨r, hr⟩) = gammaPathVert X i := by
        rw [gammaSwapIso_vert]; congr 1; apply Fin.ext; dsimp [k, r]; omega
      exact isAvoidingPair_map_iso (gammaSwapIso a b c d) hswap
        (gammaSplit_avoiding_ba3 ha hab hbc hcd hd X U V W hperm hUV hVW hr hrk (by omega))
  cases s with
  | u => exact hu_pair
  | v => exact isAvoidingPair_map_iso (gammaSwapIso a b c d) (gammaSwapIso_u a b c d) hu_pair
  | onA i =>
    exact h_any .A .B .C .D (List.Perm.refl _) (by simp; omega) (by simp; omega) i
  | onB i =>
    exact h_any .B .A .C .D (List.Perm.swap GammaPath.A .B [.C, .D])
      (by simp; omega) (by simp; omega) i
  | onC i =>
    exact h_any .C .A .B .D
      ((List.Perm.swap GammaPath.A .C [.B, .D]).trans
        (List.Perm.cons GammaPath.A (List.Perm.swap GammaPath.B .C [.D])))
      (by simp; omega) (by simp; omega) i
  | onD i =>
    exact h_any .D .A .B .C
      ((List.Perm.swap GammaPath.A .D [.B, .C]).trans
        (List.Perm.cons GammaPath.A ((List.Perm.swap GammaPath.B .D [.C]).trans
          (List.Perm.cons GammaPath.B (List.Perm.swap GammaPath.C .D [])))))
      (by simp; omega) (by simp; omega) i

/-- **Theorem `a1b4` (`Eulerian.tex:519-571`)**: for every `m ≥ 4`,
`(gammaGraph 1 4 m m).avoidanceIndex = 2`. -/
theorem theorem_a1b4 {m : ℕ} (hm : 4 ≤ m) :
    (gammaGraph 1 4 m m).avoidanceIndex = 2 :=
  theorem_ba3 le_rfl le_rfl hm le_rfl (by omega)

end PositiveGammaTheorems

end Papers.arxiv_2304_11021

