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

public import Papers.arxiv_2310_13498.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Papers.arxiv_2310_13498.RabinDeterminacy

/-!
# Positional Determinacy of 2-Dimensional Parity Games

Transfers `rabin_positional_determinacy` to finite bipartite 2-dimensional parity games
(`arXiv:2310.13498`, §2.5), showing that every well-formed 2-D parity game is determined and that
positional strategies suffice for Eve.

## Main results

* `Papers.arxiv_2310_13498.TwoDimParityGame.positional_or_adamWins`: either Eve has a positional
  winning strategy or Adam has a winning strategy.
* `Papers.arxiv_2310_13498.TwoDimParityGame.determinacy`: `G.EveWins ↔ ¬ G.AdamWins`.
* `Papers.arxiv_2310_13498.TwoDimParityGame.eveWins_iff_exists_positional`:
  `G.EveWins ↔ ∃ σ, G.IsPositionalWinningEveStrategy σ`.
-/

public section

namespace Papers.arxiv_2310_13498

open Filter

/-- Vertex type of the bipartite vertex-labelled Rabin arena associated with a 2-D parity game `G`:
`inl v` represents vertex `v`, and `inr i` represents edge `i` in transit. -/
private abbrev TwoDimRabinV (G : TwoDimParityGame) : Type :=
  Fin G.owner.length ⊕ Fin G.edges.length

/-- Construct the vertex-labelled arena corresponding to a well-formed 2-D parity game `G`. -/
private def TwoDimParityGame.toVertexArena (G : TwoDimParityGame) (hG : G.WellFormed) :
    VertexArena (TwoDimRabinV G) where
  isEve
    | .inl v => G.owner.getD v.1 false
    | .inr _ => false
  edges
    | .inl v => (Finset.univ.filter fun i : Fin G.edges.length ↦ (G.edges[i]).src = v.1).image
        Sum.inr
    | .inr i => {.inl ⟨(G.edges[i]).dst, (hG.2.2.1 _ (List.getElem_mem i.2)).2.1⟩}
  nonempty_edges
    | .inl v => by
      obtain ⟨e, he, hsrc⟩ := hG.2.2.2 v.1 v.2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨.inr ⟨i, hi⟩, Finset.mem_image.mpr
        ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc⟩, rfl⟩⟩
    | .inr i => Finset.singleton_nonempty _

/-- Rabin pairs encoding `SatisfiesParity prio1 → SatisfiesParity prio2` on `TwoDimRabinV G`. -/
private def TwoDimParityGame.rabinPairs (G : TwoDimParityGame) :
    List (Finset (TwoDimRabinV G) × Finset (TwoDimRabinV G)) :=
  let oddPairs := (List.range (G.maxPrio1 + 1)).filterMap fun c ↦
    if c % 2 = 1 then
      some ((Finset.univ.filter fun i : Fin G.edges.length ↦ (G.edges[i]).prio1 = c).image Sum.inr,
            (Finset.univ.filter fun i : Fin G.edges.length ↦ c < (G.edges[i]).prio1).image Sum.inr)
    else none
  let evenPairs := (List.range (G.maxPrio2 + 1)).filterMap fun c ↦
    if c % 2 = 0 then
      some ((Finset.univ.filter fun i : Fin G.edges.length ↦ (G.edges[i]).prio2 = c).image Sum.inr,
            (Finset.univ.filter fun i : Fin G.edges.length ↦ c < (G.edges[i]).prio2).image Sum.inr)
    else none
  oddPairs ++ evenPairs

/-- On alternating plays `inl v₀, inr (ρ 0), inl v₁, inr (ρ 1), ...`, `RabinWin` matches
`G.EveWinsPlay ρ`. -/
private theorem TwoDimParityGame.rabinWin_iff_eveWinsPlay {G : TwoDimParityGame}
    (hG : G.WellFormed) {ρ : ℕ → Fin G.edges.length} {π : ℕ → TwoDimRabinV G}
    (hπ_even : ∀ n, ∃ v, π (2 * n) = .inl v) (hπ_odd : ∀ n, π (2 * n + 1) = .inr (ρ n)) :
    RabinWin G.rabinPairs π ↔ G.EveWinsPlay ρ := by
  have hmem_image : ∀ (P : Fin G.edges.length → Prop) [DecidablePred P] (x : TwoDimRabinV G),
      x ∈ (Finset.univ.filter P).image Sum.inr ↔
        match x with | .inr i => P i | .inl _ => False := by
    intro P _ x
    cases x with
    | inl v => simp
    | inr i => simp
  have hfreq_inr : ∀ P : Fin G.edges.length → Prop,
      (∃ᶠ k in atTop, match π k with | .inr i => P i | .inl _ => False) ↔
      (∃ᶠ n in atTop, P (ρ n)) := by
    intro P
    rw [frequently_atTop, frequently_atTop]
    constructor
    · intro h N
      obtain ⟨k, hk, hP⟩ := h (2 * N)
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · obtain ⟨v, hv⟩ := hπ_even m
        rw [show m + m = 2 * m by omega, hv] at hP
        exact False.elim hP
      · rw [hπ_odd m] at hP
        exact ⟨m, by omega, hP⟩
    · intro h N
      obtain ⟨n, hn, hP⟩ := h N
      exact ⟨2 * n + 1, by omega, by rw [hπ_odd n]; exact hP⟩
  have hev_inr : ∀ P : Fin G.edges.length → Prop,
      (∀ᶠ k in atTop, ¬ match π k with | .inr i => P i | .inl _ => False) ↔
      (∀ᶠ n in atTop, ¬ P (ρ n)) := by
    intro P
    rw [← not_frequently, ← not_frequently]
    exact not_congr (hfreq_inr P)
  have hbdd1 : ∀ n, (G.edges[ρ n]).prio1 ≤ G.maxPrio1 := fun n ↦
    (hG.2.2.1 _ (List.getElem_mem (ρ n).2)).2.2.2.1
  have hbdd2 : ∀ n, (G.edges[ρ n]).prio2 ≤ G.maxPrio2 := fun n ↦
    (hG.2.2.1 _ (List.getElem_mem (ρ n).2)).2.2.2.2
  obtain ⟨m₁, hm₁f, hm₁b⟩ := exists_max_infOcc_of_bdd hbdd1
  obtain ⟨m₂, hm₂f, hm₂b⟩ := exists_max_infOcc_of_bdd hbdd2
  have hm₁le : m₁ ≤ G.maxPrio1 := by obtain ⟨k, hk⟩ := hm₁f.exists; exact hk ▸ hbdd1 k
  have hm₂le : m₂ ≤ G.maxPrio2 := by obtain ⟨k, hk⟩ := hm₂f.exists; exact hk ▸ hbdd2 k
  rw [rabinWin_iff, TwoDimParityGame.eveWinsPlay_iff]
  unfold TwoDimParityGame.rabinPairs
  constructor
  · rintro ⟨p, hp, hpf, hpb⟩ hsat1
    simp only [List.mem_append, List.mem_filterMap, List.mem_range] at hp
    rcases hp with ⟨c, hc, hce⟩ | ⟨c, hc, hce⟩
    · split_ifs at hce with hodd
      cases hce
      simp only [hmem_image] at hpf hpb
      have h1f := (hfreq_inr fun i ↦ (G.edges[i]).prio1 = c).mp hpf
      have h1b := ((hev_inr fun i ↦ c < (G.edges[i]).prio1).mp hpb).mono
        fun n hn ↦ show (G.edges[ρ n]).prio1 ≤ c by omega
      obtain ⟨m, hm_ev, hmf, hmb⟩ := hsat1
      have hcm : c = m := eq_of_max_infOcc h1f h1b hmf hmb
      subst hcm
      obtain ⟨k, hk⟩ := hm_ev; omega
    · split_ifs at hce with hev
      cases hce
      simp only [hmem_image] at hpf hpb
      have h2f := (hfreq_inr fun i ↦ (G.edges[i]).prio2 = c).mp hpf
      have h2b := ((hev_inr fun i ↦ c < (G.edges[i]).prio2).mp hpb).mono
        fun n hn ↦ show (G.edges[ρ n]).prio2 ≤ c by omega
      exact ⟨c, Nat.even_iff.mpr hev, h2f, h2b⟩
  · intro himp
    by_cases hsat1 : SatisfiesParity fun n ↦ (G.edges[ρ n]).prio1
    · obtain ⟨c, hc_ev, hcf, hcb⟩ := himp hsat1
      have hc_eq : c = m₂ := eq_of_max_infOcc hcf hcb hm₂f hm₂b
      have hm₂_ev : m₂ % 2 = 0 := Nat.even_iff.mp (hc_eq ▸ hc_ev)
      refine ⟨((Finset.univ.filter fun i : Fin G.edges.length ↦ (G.edges[i]).prio2 = m₂).image
          Sum.inr,
        (Finset.univ.filter fun i : Fin G.edges.length ↦ m₂ < (G.edges[i]).prio2).image
          Sum.inr),
        List.mem_append_right _ (List.mem_filterMap.mpr
          ⟨m₂, List.mem_range.mpr (by omega), by simp [hm₂_ev]⟩), ?_, ?_⟩
      · simp only [hmem_image]
        exact (hfreq_inr fun i ↦ (G.edges[i]).prio2 = m₂).mpr hm₂f
      · simp only [hmem_image]
        exact (hev_inr fun i ↦ m₂ < (G.edges[i]).prio2).mpr (hm₂b.mono fun n hn ↦ by omega)
    · have hodd1 : m₁ % 2 = 1 := by
        by_contra hne
        have hev : Even m₁ := Nat.even_iff.mpr (by omega)
        exact hsat1 ⟨m₁, hev, hm₁f, hm₁b⟩
      refine ⟨((Finset.univ.filter fun i : Fin G.edges.length ↦ (G.edges[i]).prio1 = m₁).image
          Sum.inr,
        (Finset.univ.filter fun i : Fin G.edges.length ↦ m₁ < (G.edges[i]).prio1).image
          Sum.inr),
        List.mem_append_left _ (List.mem_filterMap.mpr
          ⟨m₁, List.mem_range.mpr (by omega), by simp [hodd1]⟩), ?_, ?_⟩
      · simp only [hmem_image]
        exact (hfreq_inr fun i ↦ (G.edges[i]).prio1 = m₁).mpr hm₁f
      · simp only [hmem_image]
        exact (hev_inr fun i ↦ m₁ < (G.edges[i]).prio1).mpr (hm₁b.mono fun n hn ↦ by omega)

/-- Lift a play `ρ` of `G` to an alternating play `π` of `G.toVertexArena hG`. -/
private def TwoDimParityGame.liftPlay {G : TwoDimParityGame} (hG : G.WellFormed)
    (ρ : ℕ → Fin G.edges.length) : ℕ → TwoDimRabinV G :=
  fun k ↦
    if k % 2 = 0 then
      match k / 2 with
      | 0 => .inl ⟨G.init, hG.1⟩
      | n + 1 => .inl ⟨(G.edges[ρ n]).dst, (hG.2.2.1 _ (List.getElem_mem (ρ n).2)).2.1⟩
    else .inr (ρ (k / 2))

private theorem TwoDimParityGame.liftPlay_isPlayFrom {G : TwoDimParityGame} (hG : G.WellFormed)
    {ρ : ℕ → Fin G.edges.length} (hρ : G.IsPlay ρ) :
    (G.toVertexArena hG).IsPlayFrom (.inl ⟨G.init, hG.1⟩) (G.liftPlay hG ρ) := by
  refine ⟨by simp [liftPlay], fun k ↦ ?_⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m]
    cases m with
    | zero =>
      simp only [liftPlay, Nat.mul_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_add, Nat.one_mod,
        show (1 : ℕ) ≠ 0 by decide, Nat.div_eq_of_lt (by omega : 1 < 2),
        toVertexArena, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ρ 0, hρ.1, rfl⟩
    | succ m =>
      simp only [liftPlay, Nat.mul_mod_right, ↓reduceIte,
        show (2 * (m + 1) + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide,
        Nat.mul_div_right _ (by omega : 0 < 2), show (2 * (m + 1) + 1) / 2 = m + 1 by omega,
        toVertexArena, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ρ (m + 1), hρ.2 m, rfl⟩
  · simp only [liftPlay, show (2 * m + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, show (2 * m + 1 + 1) % 2 = 0 by omega,
      show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      toVertexArena, Finset.mem_singleton]

/-- If Eve wins `G` with a positional strategy, then Eve wins `G` (with a general strategy). -/
theorem TwoDimParityGame.eveWins_of_positional {G : TwoDimParityGame} (hG : G.WellFormed)
    {σ : ℕ → Fin G.edges.length} (hσ : G.IsPositionalWinningEveStrategy σ) : G.EveWins := by
  refine ⟨fun h ↦ σ (G.lastVertex h), ?_, ?_⟩
  · intro h hh ho
    have hvlt : G.lastVertex h < G.owner.length := by
      cases hlast : h.getLast? with
      | none => rw [TwoDimParityGame.lastVertex_of_getLast?_eq_none hlast]; exact hG.1
      | some i =>
        rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hlast]
        exact (hG.2.2.1 _ (List.getElem_mem i.2)).2.1
    exact hσ.1 _ hvlt ho
  · intro ρ hρ hfol
    apply hσ.2 ρ hρ
    intro n ho
    have hlast : G.lastVertex (List.ofFn fun i : Fin n ↦ ρ i.1) = (G.edges[ρ n]).src := by
      cases n with
      | zero => exact hρ.1.symm
      | succ n =>
        rw [List.ofFn_succ', List.concat_eq_append, TwoDimParityGame.lastVertex_append_singleton]
        exact (hρ.2 n).symm
    simpa only [hlast] using hfol n ho

/-- If Adam wins `G`, then Eve does not win `G`. -/
theorem TwoDimParityGame.not_eveWins_of_adamWins {G : TwoDimParityGame} (hG : G.WellFormed)
    (hA : G.AdamWins) : ¬ G.EveWins := by
  rintro ⟨σ, hσ, hσwin⟩
  obtain ⟨τ, hτ, hτwin⟩ := hA
  let pref : ℕ → List (Fin G.edges.length) :=
    Nat.rec [] fun _ h ↦
      h ++ [if G.owner.getD (G.lastVertex h) false = true then σ h else τ h]
  let ρ : ℕ → Fin G.edges.length := fun n ↦
    if G.owner.getD (G.lastVertex (pref n)) false = true then σ (pref n) else τ (pref n)
  have hpref : ∀ n, pref n = List.ofFn fun i : Fin n ↦ ρ i.1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append]
      change pref n ++ [ρ n] = _
      simp only [Fin.val_castSucc, Fin.val_last, ih]
  have hhist : ∀ n, G.IsHistory (pref n) ∧ (G.edges[ρ n]).src = G.lastVertex (pref n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k hk ↦ by simp [pref] at hk, ?_⟩
      have hlv : G.lastVertex (pref 0) = G.init := rfl
      have ho : G.owner.getD G.init false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1]
        have := hG.2.1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1] at this
        simpa using this
      have hρ0 : ρ 0 = τ [] := by
        dsimp only [ρ]
        rw [hlv, ho]; rfl
      have hsrc : (G.edges[ρ 0]).src = (G.edges[τ []]).src :=
        congrArg (fun i ↦ (G.edges[i]).src) hρ0
      rw [hsrc, hlv]
      exact hτ [] (fun k hk ↦ by simp at hk) hG.2.1
    | succ n ih =>
      have hstep : pref (n + 1) = pref n ++ [ρ n] := rfl
      have happend_hist : ∀ (l : List (Fin G.edges.length)) (e : Fin G.edges.length),
          G.IsHistory l → (G.edges[e]).src = G.lastVertex l → G.IsHistory (l ++ [e]) := by
        intro l e hl he k hk
        simp only [List.length_append, List.length_singleton] at hk
        cases k with
        | zero =>
          cases l with
          | nil => simpa using he
          | cons a as =>
            simp only [List.cons_append, List.getElem_cons_zero]
            exact hl 0 (by simp)
        | succ j =>
          by_cases hjl : j + 1 < l.length
          · simp only [List.getElem_append_left hjl,
              List.getElem_append_left (show j < l.length by omega)]
            exact hl (j + 1) hjl
          · have hlen_l : l.length = j + 1 := by omega
            have hl_ne : l ≠ [] := List.ne_nil_of_length_eq_add_one hlen_l
            simp only [List.getElem_append_right (show l.length ≤ j + 1 by omega),
              show j + 1 - l.length = 0 by omega, List.getElem_singleton,
              List.getElem_append_left (show j < l.length by omega)]
            have hlast : G.lastVertex l = (G.edges[l[j]'(by omega)]).dst := by
              rw [TwoDimParityGame.lastVertex_eq_getLast hl_ne]
              simp [List.getLast_eq_getElem, hlen_l]
            rw [← hlast]; exact he
      have hh : G.IsHistory (pref (n + 1)) := hstep ▸ happend_hist (pref n) (ρ n) ih.1 ih.2
      refine ⟨hh, ?_⟩
      dsimp only [ρ]
      split_ifs with ho
      · exact hσ _ hh ho
      · have hlt : G.lastVertex (pref (n + 1)) < G.owner.length := by
          have hlv : G.lastVertex (pref (n + 1)) = (G.edges[ρ n]).dst := by
            rw [hstep, TwoDimParityGame.lastVertex_append_singleton]
          rw [hlv]
          exact (hG.2.2.1 _ (List.getElem_mem (ρ n).2)).2.1
        have ho' : G.owner.getD (G.lastVertex (pref (n + 1))) true = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at ho ⊢
          simpa using Bool.eq_false_iff.mpr ho
        exact hτ _ hh ho'
  have hplay : G.IsPlay ρ := by
    refine ⟨(hhist 0).2, fun n ↦ ?_⟩
    have h2 := (hhist (n + 1)).2
    have hlast : G.lastVertex (pref (n + 1)) = (G.edges[ρ n]).dst := by
      change G.lastVertex (pref n ++ [ρ n]) = _
      exact TwoDimParityGame.lastVertex_append_singleton G (pref n) (ρ n)
    exact h2.trans hlast
  have hfolE : G.FollowsEveStrategy σ ρ := fun n ho ↦ by
    rw [← hpref n]
    have hsrc : (G.edges[ρ n]).src = G.lastVertex (pref n) := (hhist n).2
    rw [hsrc] at ho
    dsimp only [ρ]
    simp only [ho, ↓reduceIte]
  have hfolA : G.FollowsAdamStrategy τ ρ := fun n ho ↦ by
    rw [← hpref n]
    have hsrc : (G.edges[ρ n]).src = G.lastVertex (pref n) := (hhist n).2
    have hlt : (G.edges[ρ n]).src < G.owner.length :=
      (hG.2.2.1 _ (List.getElem_mem (ρ n).2)).1
    have ho' : G.owner.getD (G.lastVertex (pref n)) false = false := by
      rw [← hsrc]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at ho ⊢
      simpa using ho
    dsimp only [ρ]
    simp only [ho', Bool.false_eq_true, ↓reduceIte]
  exact hτwin ρ hplay hfolA (hσwin ρ hplay hfolE)

/-- **Positional Determinacy of 2-D Parity Games (§2.5, Emerson 1985):**
In every well-formed 2-D parity game `G`, either Eve has a positional winning strategy or Adam has
a winning strategy. -/
theorem TwoDimParityGame.positional_or_adamWins {G : TwoDimParityGame} (hG : G.WellFormed) :
    (∃ σ, G.IsPositionalWinningEveStrategy σ) ∨ G.AdamWins := by
  classical
  let A := G.toVertexArena hG
  obtain ⟨W, σA, τA, hσA_val, hσA_win, hτA_val, hτA_win⟩ :=
    rabin_positional_determinacy A G.rabinPairs
  by_cases hinit : (.inl ⟨G.init, hG.1⟩ : TwoDimRabinV G) ∈ W
  · left
    have hneE : Nonempty (Fin G.edges.length) := by
      obtain ⟨e, he, _⟩ := hG.2.2.2 G.init hG.1
      obtain ⟨i, hi, _⟩ := List.mem_iff_getElem.mp he
      exact ⟨⟨i, hi⟩⟩
    let σ : ℕ → Fin G.edges.length := fun v ↦
      if hv : v < G.owner.length then
        match σA (.inl ⟨v, hv⟩) with
        | .inr i => i
        | .inl _ => Classical.arbitrary _
      else Classical.arbitrary _
    refine ⟨σ, ?_, ?_⟩
    · intro v hv ho
      have hmem : σA (.inl ⟨v, hv⟩) ∈ A.edges (.inl ⟨v, hv⟩) := hσA_val (.inl ⟨v, hv⟩) ho
      simp only [A, toVertexArena, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      obtain ⟨i, hsrc, hi⟩ := hmem
      dsimp only [σ]
      simp only [hv, ↓reduceDIte, ← hi]
      exact hsrc
    · intro ρ hρ hfol
      let π := G.liftPlay hG ρ
      have hplayA : A.IsPlayFrom (.inl ⟨G.init, hG.1⟩) π := G.liftPlay_isPlayFrom hG hρ
      have hfolA : A.FollowsPosEve σA π := by
        intro k ho
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have h2m : m + m = 2 * m := by omega
          rw [h2m] at ho ⊢
          have hv : π (2 * m) = .inl ⟨(G.edges[ρ m]).src,
              (hG.2.2.1 _ (List.getElem_mem (ρ m).2)).1⟩ := by
            cases m with
            | zero => simp only [π, liftPlay, Nat.mul_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
                Sum.inl.injEq, Fin.mk.injEq]; exact hρ.1.symm
            | succ m =>
              simp only [π, liftPlay, Nat.mul_mod_right, ↓reduceIte,
                Nat.mul_div_right _ (by omega : 0 < 2), Sum.inl.injEq, Fin.mk.injEq]
              exact (hρ.2 m).symm
          rw [hv] at ho ⊢
          have hpi1 : π (2 * m + 1) = .inr (ρ m) := by
            simp [π, liftPlay, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
          rw [hpi1]
          have hmem : σA (.inl ⟨(G.edges[ρ m]).src,
              (hG.2.2.1 _ (List.getElem_mem (ρ m).2)).1⟩) ∈
              A.edges (.inl ⟨(G.edges[ρ m]).src, (hG.2.2.1 _ (List.getElem_mem (ρ m).2)).1⟩) :=
            hσA_val _ ho
          simp only [A, toVertexArena, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and] at hmem
          obtain ⟨i, _, hi⟩ := hmem
          have hf := hfol m ho
          dsimp only [σ] at hf
          have hlt : (G.edges[ρ m]).src < G.owner.length :=
            (hG.2.2.1 _ (List.getElem_mem (ρ m).2)).1
          rw [dite_eq_left hlt, ← hi] at hf
          exact (congrArg Sum.inr hf).trans hi
        · simp [π, liftPlay, A, toVertexArena, show (2 * m + 1) % 2 = 1 by omega] at ho
      have hwinA := hσA_win _ hinit π hplayA hfolA
      exact (G.rabinWin_iff_eveWinsPlay hG
        (fun n ↦ by cases n <;> simp [π, liftPlay])
        (fun n ↦ by simp [π, liftPlay, show (2 * n + 1) % 2 = 1 by omega,
          show (2 * n + 1) / 2 = n by omega])).mp hwinA
  · right
    have hneE : Nonempty (Fin G.edges.length) := by
      obtain ⟨e, he, _⟩ := hG.2.2.2 G.init hG.1
      obtain ⟨i, hi, _⟩ := List.mem_iff_getElem.mp he
      exact ⟨⟨i, hi⟩⟩
    let liftHist : List (Fin G.edges.length) → List (TwoDimRabinV G) := fun h ↦
      (List.range h.length).flatMap fun j ↦
        if hj : j < h.length then
          let srcV : TwoDimRabinV G :=
            match j with
            | 0 => .inl ⟨G.init, hG.1⟩
            | k + 1 => .inl ⟨(G.edges[h[k]'(by omega)]).dst,
                (hG.2.2.1 _ (List.getElem_mem (h[k]'(by omega)).2)).2.1⟩
          [srcV, .inr h[j]]
        else []
    let τ : G.Strategy := fun h ↦
      if hv : G.lastVertex h < G.owner.length then
        match τA (liftHist h) (.inl ⟨G.lastVertex h, hv⟩) with
        | .inr i => i
        | .inl _ => Classical.arbitrary _
      else Classical.arbitrary _
    refine ⟨τ, ?_, ?_⟩
    · intro h hh ho
      have hv : G.lastVertex h < G.owner.length := by
        cases hlast : h.getLast? with
        | none => rw [TwoDimParityGame.lastVertex_of_getLast?_eq_none hlast]; exact hG.1
        | some i =>
          rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hlast]
          exact (hG.2.2.1 _ (List.getElem_mem i.2)).2.1
      have ho' : A.isEve (.inl ⟨G.lastVertex h, hv⟩) = false := by
        dsimp only [A, toVertexArena]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv] at ho ⊢
        simpa using ho
      have hmem := hτA_val (liftHist h) (.inl ⟨G.lastVertex h, hv⟩) ho'
      simp only [A, toVertexArena, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      obtain ⟨i, hsrc, hi⟩ := hmem
      dsimp only [τ]
      simp only [hv, ↓reduceDIte, ← hi]
      exact hsrc
    · intro ρ hρ hfol hwin
      let π := G.liftPlay hG ρ
      have hplayA : A.IsPlayFrom (.inl ⟨G.init, hG.1⟩) π := G.liftPlay_isPlayFrom hG hρ
      have hfolA : A.FollowsAdam τA π := by
        intro k ho
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have h2m : m + m = 2 * m := by omega
          rw [h2m] at ho ⊢
          have hsrc_lt : (G.edges[ρ m]).src < G.owner.length :=
            (hG.2.2.1 _ (List.getElem_mem (ρ m).2)).1
          have hv : π (2 * m) = .inl ⟨(G.edges[ρ m]).src, hsrc_lt⟩ := by
            cases m with
            | zero => simp only [π, liftPlay, Nat.mul_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
                Sum.inl.injEq, Fin.mk.injEq]; exact hρ.1.symm
            | succ m =>
              simp only [π, liftPlay, Nat.mul_mod_right, ↓reduceIte,
                Nat.mul_div_right _ (by omega : 0 < 2), Sum.inl.injEq, Fin.mk.injEq]
              exact (hρ.2 m).symm
          have hpi1 : π (2 * m + 1) = .inr (ρ m) := by
            simp [π, liftPlay, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
          rw [hv] at ho ⊢
          rw [hpi1]
          have hoG : G.owner.getD (G.edges[ρ m]).src true = false := by
            dsimp only [A, toVertexArena] at ho
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsrc_lt] at ho ⊢
            simpa using ho
          have hlast_eq : G.lastVertex (List.ofFn fun i : Fin m ↦ ρ i.1) = (G.edges[ρ m]).src := by
            cases m with
            | zero => exact hρ.1.symm
            | succ m =>
              rw [List.ofFn_succ', List.concat_eq_append,
                TwoDimParityGame.lastVertex_append_singleton]
              exact (hρ.2 m).symm
          have hlif_eq : liftHist (List.ofFn fun i : Fin m ↦ ρ i.1) =
              List.ofFn fun i : Fin (2 * m) ↦ π i.1 := by
            have hstep_lift : ∀ n, liftHist (List.ofFn fun i : Fin n ↦ ρ i.1) =
                List.ofFn fun i : Fin (2 * n) ↦ π i.1 := by
              intro n
              induction n with
              | zero => simp [liftHist]
              | succ n ihn =>
                have hfl : liftHist (List.ofFn fun i : Fin (n + 1) ↦ ρ i.1) =
                    liftHist (List.ofFn fun i : Fin n ↦ ρ i.1) ++ [π (2 * n), π (2 * n + 1)] := by
                  simp only [liftHist, List.length_ofFn, List.range_succ, List.flatMap_append,
                    List.flatMap_singleton]
                  congr 1
                  · refine List.flatMap_congr fun j hj ↦ ?_
                    have hjn : j < n := List.mem_range.mp hj
                    have hjn1 : j < n + 1 := by omega
                    simp only [hjn, hjn1, ↓reduceDIte, List.getElem_ofFn]
                    cases j <;> rfl
                  · simp only [Nat.lt_succ_self, ↓reduceDIte, List.getElem_ofFn]
                    have h1 : π (2 * n) = match n with
                      | 0 => .inl ⟨G.init, hG.1⟩
                      | k + 1 => .inl ⟨(G.edges[ρ k]).dst,
                          (hG.2.2.1 _ (List.getElem_mem (ρ k).2)).2.1⟩ := by
                      cases n <;> simp [π, liftPlay]
                    have h2 : π (2 * n + 1) = .inr (ρ n) := by
                      simp [π, liftPlay, show (2 * n + 1) % 2 = 1 by omega,
                        show (2 * n + 1) / 2 = n by omega]
                    rw [h1, h2]; cases n <;> rfl
                rw [hfl, ihn]
                have hof : (List.ofFn fun i : Fin (2 * (n + 1)) ↦ π i.1) =
                    (List.ofFn fun i : Fin (2 * n) ↦ π i.1) ++ [π (2 * n), π (2 * n + 1)] := by
                  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.ofFn_succ', List.ofFn_succ',
                    List.concat_eq_append, List.concat_eq_append, List.append_assoc]
                  simp [Fin.val_castSucc, Fin.val_last]
                rw [hof]
            exact hstep_lift m
          have hmem := hτA_val (liftHist (List.ofFn fun i : Fin m ↦ ρ i.1))
            (.inl ⟨(G.edges[ρ m]).src, hsrc_lt⟩) ho
          simp only [A, toVertexArena, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and] at hmem
          obtain ⟨i, _, hi⟩ := hmem
          have hf := hfol m hoG
          dsimp only [τ] at hf
          have hlt' : G.lastVertex (List.ofFn fun i : Fin m ↦ ρ i.1) < G.owner.length :=
            hlast_eq ▸ hsrc_lt
          simp only [hlt', ↓reduceDIte] at hf
          have hsub : (⟨G.lastVertex (List.ofFn fun i : Fin m ↦ ρ i.1), hlt'⟩ :
              Fin G.owner.length) = ⟨(G.edges[ρ m]).src, hsrc_lt⟩ := Fin.ext hlast_eq
          rw [hsub, ← hi] at hf
          rw [← hlif_eq, ← hi, hf]
        · have hmem := hτA_val (List.ofFn fun i : Fin (2 * m + 1) ↦ π i.1) (π (2 * m + 1)) ho
          have hpi1 : π (2 * m + 1) = .inr (ρ m) := by
            dsimp only [π, liftPlay]
            rw [ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega]
          have hpi2 : π (2 * m + 1 + 1) =
              .inl ⟨(G.edges[ρ m]).dst, (hG.2.2.1 _ (List.getElem_mem (ρ m).2)).2.1⟩ := by
            dsimp only [π, liftPlay]
            rw [ite_eq_left (by omega), show (2 * m + 1 + 1) / 2 = m + 1 by omega]
          rw [hpi1] at hmem ⊢
          simp only [A, toVertexArena, Finset.mem_singleton] at hmem
          rw [hpi2, hmem]
      have hwinA := (G.rabinWin_iff_eveWinsPlay hG (π := π)
        (fun n ↦ by cases n <;> simp [π, liftPlay])
        (fun n ↦ by simp [π, liftPlay, show (2 * n + 1) % 2 = 1 by omega,
          show (2 * n + 1) / 2 = n by omega])).mpr hwin
      exact hτA_win _ hinit π hplayA hfolA hwinA

/-- **Determinacy of 2-D Parity Games (§2.5):** a well-formed 2-D parity game is won by Eve iff
it is not won by Adam. -/
theorem TwoDimParityGame.determinacy {G : TwoDimParityGame} (hG : G.WellFormed) :
    G.EveWins ↔ ¬ G.AdamWins := by
  constructor
  · intro hE hA
    exact G.not_eveWins_of_adamWins hG hA hE
  · intro hnotA
    rcases G.positional_or_adamWins hG with ⟨σ, hσ⟩ | hA
    · exact G.eveWins_of_positional hG hσ
    · exact absurd hA hnotA

/-- **Positional strategies suffice for Eve in 2-D Parity Games (§2.5, Emerson 1985):**
Eve wins a well-formed 2-D parity game iff she has a positional winning strategy. -/
theorem TwoDimParityGame.eveWins_iff_exists_positional {G : TwoDimParityGame} (hG : G.WellFormed) :
    G.EveWins ↔ ∃ σ, G.IsPositionalWinningEveStrategy σ := by
  constructor
  · intro hE
    rcases G.positional_or_adamWins hG with hpos | hA
    · exact hpos
    · exact absurd hE (G.not_eveWins_of_adamWins hG hA)
  · rintro ⟨σ, hσ⟩
    exact G.eveWins_of_positional hG hσ

end Papers.arxiv_2310_13498
