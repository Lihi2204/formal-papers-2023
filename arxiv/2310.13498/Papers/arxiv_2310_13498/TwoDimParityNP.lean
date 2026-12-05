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

public import CslibFrontier.Algorithms.Reachability.BreadthFirst
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2310_13498.Encodings
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Papers.arxiv_2310_13498.TwoDimParityDeterminacy

/-!
# NP Membership of 2-D Parity Games and Disjunctive Equivalence (§2.5)

Proves two foundational results from Section 2.5 of Keya Prakash, *"Checking History-Determinism is
NP-hard for Parity Automata"* (`arXiv:2310.13498`):

1. **NP membership (`twoDimParityGameWin_mem_NP`)**: Using positional determinacy of 2-D parity
   games (`TwoDimParityGame.eveWins_iff_exists_positional`) and a polynomial-time breadth-first
   search cycle verifier via `Cslib.Complexity.mem_NP_of_subsetWitness` and
   `Cslib.Reachability.search`, `TwoDimParityGameWin ∈ NP encTwoDimParityGame`.
2. **Remark (§2.5, L189–191)**: Implicative 2-D parity games (`χ₁ → χ₂`) and disjunctive 2-D parity
   games (`χ₁ ∨ χ₂`) of Chatterjee–Henzinger–Piterman are polynomial-time inter-reducible via
   `TwoDimParityGame.dualizeFirst` (adding `1` to `prio1`).

## Main definitions

* `Papers.arxiv_2310_13498.TwoDimParityGame.dualizeFirst`: adds `1` to every first-coordinate
  priority (`prio1`) and `maxPrio1`.
* `Papers.arxiv_2310_13498.checkTwoDimStrat`: polynomial-time verifier checking whether a subset
  `S ⊆ G.edges` defines a positional winning strategy for Eve in `G`.

## Main results

* `Papers.arxiv_2310_13498.twoDimParityGameWin_mem_NP`:
  `TwoDimParityGameWin ∈ Cslib.Complexity.NP encTwoDimParityGame`.
* `Papers.arxiv_2310_13498.twoDimParityGameWin_polyTimeReducible_disj` and
  `Papers.arxiv_2310_13498.disjTwoDimParityGameWin_polyTimeReducible`:
  polynomial-time inter-reducibility between implicative and disjunctive 2-D parity games.
-/

public section

namespace Papers.arxiv_2310_13498

open Filter Turing.MultiTapeTM Cslib.Complexity

/-! ### Disjunctive / Implicative Inter-Reduction (Remark, §2.5, L189–191) -/

/-- Dualise the first priority coordinate of a 2-D parity game by adding `1` to every edge's
`prio1` and to `maxPrio1` (Remark, §2.5). -/
@[expose] def TwoDimParityGame.dualizeFirst (G : TwoDimParityGame) : TwoDimParityGame where
  owner := G.owner
  init := G.init
  edges := G.edges.map fun e ↦ { e with prio1 := e.prio1 + 1 }
  maxPrio1 := G.maxPrio1 + 1
  maxPrio2 := G.maxPrio2

/-- `dualizeFirst` preserves `WellFormed`. -/
theorem TwoDimParityGame.wellFormed_dualizeFirst_iff (G : TwoDimParityGame) :
    G.dualizeFirst.WellFormed ↔ G.WellFormed := by
  rw [TwoDimParityGame.wellFormed_iff, TwoDimParityGame.wellFormed_iff]
  unfold dualizeFirst
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun e he ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨hs, hd, hb, hp1, hp2⟩ := h3 e he
      exact ⟨hs, hd, hb, by omega, hp2⟩
    · obtain ⟨_, ⟨e, he, rfl⟩, hsrc⟩ := h4 v hv
      exact ⟨e, he, hsrc⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun e he ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨hs, hd, hb, hp1, hp2⟩ := h3 e he
      exact ⟨hs, hd, hb, by omega, hp2⟩
    · obtain ⟨e, he, hsrc⟩ := h4 v hv
      exact ⟨{ e with prio1 := e.prio1 + 1 }, ⟨e, he, rfl⟩, hsrc⟩

private theorem TwoDimParityGame.dualizeFirst_equiv_play {G : TwoDimParityGame} (hG : G.WellFormed)
    (ρ : ℕ → Fin G.edges.length) :
    let eFin : Fin G.edges.length ≃ Fin G.dualizeFirst.edges.length :=
      finCongr (List.length_map _).symm
    (G.dualizeFirst.EveWinsPlayDisj (fun n ↦ eFin (ρ n)) ↔ G.EveWinsPlay ρ) ∧
    (G.dualizeFirst.EveWinsPlay (fun n ↦ eFin (ρ n)) ↔ G.EveWinsPlayDisj ρ) := by
  intro eFin
  have hget : ∀ i : Fin G.edges.length,
      G.dualizeFirst.edges[eFin i] = { G.edges[i] with prio1 := (G.edges[i]).prio1 + 1 } :=
    fun i ↦ by
      change (G.edges.map fun e ↦ { e with prio1 := e.prio1 + 1 })[i.1] = _
      exact List.getElem_map _
  have hbdd1 : ∀ n, (G.edges[ρ n]).prio1 ≤ G.maxPrio1 := fun n ↦
    (hG.2.2.1 _ (List.getElem_mem (ρ n).2)).2.2.2.1
  have hdual : SatisfiesParity (fun n ↦ (G.dualizeFirst.edges[eFin (ρ n)]).prio1) ↔
      ¬ SatisfiesParity (fun n ↦ (G.edges[ρ n]).prio1) := by
    simpa only [hget] using satisfiesParity_add_one_iff hbdd1
  have h2 : (fun n ↦ (G.dualizeFirst.edges[eFin (ρ n)]).prio2) =
      fun n ↦ (G.edges[ρ n]).prio2 := funext fun n ↦ by simp [hget]
  rw [TwoDimParityGame.eveWinsPlay_iff, TwoDimParityGame.eveWinsPlayDisj_iff,
    TwoDimParityGame.eveWinsPlay_iff, TwoDimParityGame.eveWinsPlayDisj_iff, hdual, h2]
  tauto

/-- On well-formed games, `G.dualizeFirst.EveWinsDisj ↔ G.EveWins` and
`G.dualizeFirst.EveWins ↔ G.EveWinsDisj`. -/
theorem TwoDimParityGame.eveWins_dualizeFirst_iff {G : TwoDimParityGame} (hG : G.WellFormed) :
    (G.dualizeFirst.EveWinsDisj ↔ G.EveWins) ∧ (G.dualizeFirst.EveWins ↔ G.EveWinsDisj) := by
  let eFin : Fin G.edges.length ≃ Fin G.dualizeFirst.edges.length :=
    finCongr (List.length_map _).symm
  have hget : ∀ i : Fin G.edges.length,
      G.dualizeFirst.edges[eFin i] = { G.edges[i] with prio1 := (G.edges[i]).prio1 + 1 } :=
    fun i ↦ by
      change (G.edges.map fun e ↦ { e with prio1 := e.prio1 + 1 })[i.1] = _
      exact List.getElem_map _
  have hlast : ∀ h : List (Fin G.edges.length),
      G.dualizeFirst.lastVertex (h.map eFin) = G.lastVertex h := fun h ↦ by
    cases hlast_h : h.getLast? with
    | none =>
      have hemp : h = [] := List.getLast?_eq_none_iff.mp hlast_h
      subst hemp; rfl
    | some i =>
      rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hlast_h,
        TwoDimParityGame.lastVertex_of_getLast?_eq_some (by rw [List.getLast?_map, hlast_h]; rfl)]
      simp [hget]
  have hhist : ∀ h : List (Fin G.edges.length),
      G.dualizeFirst.IsHistory (h.map eFin) ↔ G.IsHistory h := fun h ↦ by
    rw [TwoDimParityGame.isHistory_iff, TwoDimParityGame.isHistory_iff]
    simp only [List.length_map, List.getElem_map]
    constructor
    · intro hh k hk
      have h1 := hh k hk
      cases k with
      | zero =>
        change (G.dualizeFirst.edges[eFin h[0]]).src = G.init at h1
        rwa [hget] at h1
      | succ j =>
        change (G.dualizeFirst.edges[eFin h[j + 1]]).src =
          (G.dualizeFirst.edges[eFin h[j]]).dst at h1
        rwa [hget, hget] at h1
    · intro hh k hk
      have h1 := hh k hk
      cases k with
      | zero =>
        change (G.dualizeFirst.edges[eFin h[0]]).src = G.init
        rwa [hget]
      | succ j =>
        change (G.dualizeFirst.edges[eFin h[j + 1]]).src =
          (G.dualizeFirst.edges[eFin h[j]]).dst
        rwa [hget, hget]
  have hplay : ∀ ρ : ℕ → Fin G.edges.length,
      G.dualizeFirst.IsPlay (fun n ↦ eFin (ρ n)) ↔ G.IsPlay ρ := fun ρ ↦ by
    rw [TwoDimParityGame.isPlay_iff, TwoDimParityGame.isPlay_iff]
    constructor
    · rintro ⟨h0, hstep⟩
      refine ⟨by rw [hget] at h0; exact h0, fun n ↦ ?_⟩
      have hn := hstep n; rw [hget, hget] at hn; exact hn
    · rintro ⟨h0, hstep⟩
      refine ⟨by rw [hget]; exact h0, fun n ↦ ?_⟩
      rw [hget, hget]; exact hstep n
  have htransfer : ∀ (P : (ℕ → Fin G.edges.length) → Prop)
      (Q : (ℕ → Fin G.dualizeFirst.edges.length) → Prop),
      (∀ ρ, Q (fun n ↦ eFin (ρ n)) ↔ P ρ) →
      ((∃ σ : G.dualizeFirst.Strategy, G.dualizeFirst.IsValidEveStrategy σ ∧
          ∀ ρ', G.dualizeFirst.IsPlay ρ' → G.dualizeFirst.FollowsEveStrategy σ ρ' → Q ρ') ↔
        (∃ σ : G.Strategy, G.IsValidEveStrategy σ ∧
          ∀ ρ, G.IsPlay ρ → G.FollowsEveStrategy σ ρ → P ρ)) := by
    intro P Q hPQ
    constructor
    · rintro ⟨σ', hσ', hwin'⟩
      refine ⟨fun h ↦ eFin.symm (σ' (h.map eFin)), ?_, ?_⟩
      · intro h hh ho
        have hv := hσ' (h.map eFin) ((hhist h).mpr hh) (by rwa [hlast])
        rw [hlast] at hv
        have hsrc : (G.dualizeFirst.edges[σ' (h.map eFin)]).src =
            (G.edges[eFin.symm (σ' (h.map eFin))]).src := by
          have := hget (eFin.symm (σ' (h.map eFin)))
          simp only [Equiv.apply_symm_apply] at this
          rw [this]
        rwa [hsrc] at hv
      · intro ρ hρ hfol
        have hfol' : G.dualizeFirst.FollowsEveStrategy σ' (fun n ↦ eFin (ρ n)) := fun n ho ↦ by
          rw [hget] at ho
          have hf := hfol n ho
          have hmap : (List.ofFn fun i : Fin n ↦ eFin (ρ i.1)) =
              (List.ofFn fun i : Fin n ↦ ρ i.1).map eFin := by
            simp [List.map_ofFn, Function.comp_def]
          rw [hmap]
          have := congrArg eFin hf
          simpa only [Equiv.apply_symm_apply] using this
        exact (hPQ ρ).mp (hwin' _ ((hplay ρ).mpr hρ) hfol')
    · rintro ⟨σ, hσ, hwin⟩
      refine ⟨fun h' ↦ eFin (σ (h'.map eFin.symm)), ?_, ?_⟩
      · intro h' hh' ho'
        have hm : (h'.map eFin.symm).map eFin = h' := by
          rw [List.map_map]; simp [Function.comp_def]
        have hh : G.IsHistory (h'.map eFin.symm) := (hhist _).mp (hm.symm ▸ hh')
        have hlv : G.dualizeFirst.lastVertex h' = G.lastVertex (h'.map eFin.symm) := by
          rw [← hlast, hm]
        rw [hlv] at ho' ⊢
        have hv := hσ _ hh ho'
        simpa only [hget] using hv
      · intro ρ' hρ' hfol'
        let ρ : ℕ → Fin G.edges.length := fun n ↦ eFin.symm (ρ' n)
        have hρ'_eq : (fun n ↦ eFin (ρ n)) = ρ' := funext fun n ↦ eFin.apply_symm_apply (ρ' n)
        have hρ : G.IsPlay ρ := (hplay ρ).mp (hρ'_eq.symm ▸ hρ')
        have hfol : G.FollowsEveStrategy σ ρ := fun n ho ↦ by
          have ho' : G.dualizeFirst.owner.getD (G.dualizeFirst.edges[ρ' n]).src false = true := by
            have h1 := hget (ρ n)
            simp only [ρ, Equiv.apply_symm_apply] at h1
            have hsrc : (G.dualizeFirst.edges[ρ' n]).src = (G.edges[ρ n]).src := by
              rw [h1]
            change G.owner.getD (G.dualizeFirst.edges[ρ' n]).src false = true
            rw [hsrc]
            exact ho
          have hf := hfol' n ho'
          have hmap : (List.ofFn fun i : Fin n ↦ ρ' i.1).map eFin.symm =
              List.ofFn fun i : Fin n ↦ ρ i.1 := by
            simp [List.map_ofFn, Function.comp_def, ρ]
          dsimp only at hf
          rw [hmap] at hf
          have := congrArg eFin.symm hf
          simpa only [ρ, Equiv.symm_apply_apply] using this
        exact hρ'_eq ▸ (hPQ ρ).mpr (hwin ρ hρ hfol)
  exact ⟨htransfer _ _ (fun ρ ↦ (dualizeFirst_equiv_play hG ρ).1),
    htransfer _ _ (fun ρ ↦ (dualizeFirst_equiv_play hG ρ).2)⟩

/-- `TwoDimParityGame.dualizeFirst` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dualizeFirst :
    ComputableInPolyTime TwoDimParityGame.dualizeFirst encTwoDimParityGame encTwoDimParityGame := by
  unfold TwoDimParityGame.dualizeFirst
  have hedge : ComputableInPolyTime
      (fun e : TwoDimEdge ↦ TwoDimEdge.mk e.src e.dst (e.prio1 + 1) e.prio2)
      encTwoDimEdge encTwoDimEdge := by
    fun_prop
  have hedges : ComputableInPolyTime
      (fun G : TwoDimParityGame ↦ G.edges.map fun e ↦ { e with prio1 := e.prio1 + 1 })
      encTwoDimParityGame (encList encTwoDimEdge) :=
    (ComputableInPolyTime.map hedge).comp (by fun_prop)
  exact computableInPolyTime_twoDimParityGame_mk (by fun_prop) (by fun_prop) hedges
    (by fun_prop) (by fun_prop)

/-- **Remark (§2.5, L189–191):** Implicative 2-D parity games polynomial-time reduce to disjunctive
2-D parity games. -/
theorem twoDimParityGameWin_polyTimeReducible_disj :
    PolyTimeReducible encTwoDimParityGame encTwoDimParityGame
      TwoDimParityGameWin DisjTwoDimParityGameWin := by
  refine ⟨TwoDimParityGame.dualizeFirst, computableInPolyTime_dualizeFirst, fun G ↦ ?_⟩
  simp only [mem_twoDimParityGameWin_iff, mem_disjTwoDimParityGameWin_iff,
    TwoDimParityGame.wellFormed_dualizeFirst_iff]
  exact and_congr_right fun hG ↦ (G.eveWins_dualizeFirst_iff hG).1.symm

/-- **Remark (§2.5, L189–191):** Disjunctive 2-D parity games polynomial-time reduce to implicative
2-D parity games. -/
theorem disjTwoDimParityGameWin_polyTimeReducible :
    PolyTimeReducible encTwoDimParityGame encTwoDimParityGame
      DisjTwoDimParityGameWin TwoDimParityGameWin := by
  refine ⟨TwoDimParityGame.dualizeFirst, computableInPolyTime_dualizeFirst, fun G ↦ ?_⟩
  simp only [mem_twoDimParityGameWin_iff, mem_disjTwoDimParityGameWin_iff,
    TwoDimParityGame.wellFormed_dualizeFirst_iff]
  exact and_congr_right fun hG ↦ (G.eveWins_dualizeFirst_iff hG).2.symm

/-! ### Polynomial-Time Reachability on Edge Lists and 2-D Parity NP Verifier (§2.5) -/

/-- Outgoing neighbour vertices of `v` along edge list `E`. -/
@[expose] def edgeSucc (E : List TwoDimEdge) (v : ℕ) : List ℕ :=
  (E.filter fun e ↦ decide (e.src = v)).map TwoDimEdge.dst

/-- Breadth-first reachability test from `u` to `v` in `n` rounds along edge list `E`. -/
@[expose] def edgeReach (n : ℕ) (E : List TwoDimEdge) (u v : ℕ) : Bool :=
  (Cslib.Reachability.search (edgeSucc E) n u).any fun x ↦ decide (x = v)

/-- Check whether binary natural `k` is odd (`k % 2 = 1`) via its least significant bit. -/
@[expose] def isOddNat (k : ℕ) : Bool := k.bits.headD false

private theorem isOddNat_eq_decide (k : ℕ) : isOddNat k = decide (k % 2 = 1) := by
  unfold isOddNat
  cases k with
  | zero => simp
  | succ k =>
    have hbit : Nat.bit (decide ((k + 1) % 2 = 1)) ((k + 1) / 2) = k + 1 := by
      unfold Nat.bit
      cases hb : decide ((k + 1) % 2 = 1) <;> simp at hb ⊢ <;> omega
    have hcons := Nat.bits_append_bit ((k + 1) / 2) (decide ((k + 1) % 2 = 1))
      (fun h ↦ by simp; omega)
    rw [hbit] at hcons
    rw [hcons, List.headD_cons]

/-- Polynomial-time verifier checking whether a candidate list `S` of edges from `G.edges` defines
a positional winning strategy for Eve in `G`. -/
@[expose] def checkTwoDimStrat (x : TwoDimParityGame × List TwoDimEdge) : Bool :=
  let G := x.1
  let S := x.2
  let n := G.owner.length
  let wfOk := G.isWellFormed
  let stratSrcOk := S.all fun e ↦ G.owner.getD e.src false
  let uniqueChoiceOk := (List.range n).all fun v ↦
    !(G.owner.getD v false) || decide (S.countP (fun e ↦ decide (e.src = v)) = 1)
  let E_S := G.edges.filter fun e ↦ !(G.owner.getD e.src false) || S.any (fun e' ↦ decide (e' = e))
  let initReach := Cslib.Reachability.search (edgeSucc E_S) n G.init
  let noBadCycle := E_S.all fun e₁ ↦
    if !(isOddNat e₁.prio1) && initReach.any (fun u ↦ decide (u = e₁.src)) then
      E_S.all fun e₂ ↦
        if isOddNat e₂.prio2 && decide (e₂.prio1 ≤ e₁.prio1) && decide (e₁.prio2 ≤ e₂.prio2) then
          let E_sub := E_S.filter fun e ↦
            decide (e.prio1 ≤ e₁.prio1) && decide (e.prio2 ≤ e₂.prio2)
          !(edgeReach n E_sub e₁.dst e₂.src && edgeReach n E_sub e₂.dst e₁.src)
        else true
    else true
  wfOk && stratSrcOk && uniqueChoiceOk && noBadCycle

/-! ### Polynomial-Time Certificate for `checkTwoDimStrat` -/

private theorem computableInPolyTime_isOddNat :
    ComputableInPolyTime isOddNat encNat encBool := by
  unfold isOddNat
  have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hbits

private theorem computableInPolyTime_edgeSucc :
    ComputableInPolyTime (fun p : List TwoDimEdge × ℕ ↦ edgeSucc p.1 p.2)
      (encPair (encList encTwoDimEdge) encUnary) (encList encUnary) := by
  unfold edgeSucc
  have hfilt : ComputableInPolyTime
      (fun p : List TwoDimEdge × ℕ ↦ p.1.filter fun e ↦ decide (e.src = p.2))
      (encPair (encList encTwoDimEdge) encUnary) (encList encTwoDimEdge) :=
    ComputableInPolyTime.filterWithInput (by fun_prop)
      (ComputableInPolyTime.decide_eq'
        (computableInPolyTime_twoDimEdge_src (by fun_prop))
        ((ComputableInPolyTime.snd (encList encTwoDimEdge) encUnary).comp (by fun_prop)))
  exact (ComputableInPolyTime.map (computableInPolyTime_twoDimEdge_dst (by fun_prop))).comp hfilt

private theorem computableInPolyTime_edgeExpand :
    ComputableInPolyTime
      (fun p : List TwoDimEdge × List ℕ ↦ Cslib.Reachability.expand (edgeSucc p.1) p.2)
      (encPair (encList encTwoDimEdge) (encList encUnary)) (encList encUnary) := by
  unfold Cslib.Reachability.expand
  have hflat : ComputableInPolyTime
      (fun p : List TwoDimEdge × List ℕ ↦ p.2.flatMap (edgeSucc p.1))
      (encPair (encList encTwoDimEdge) (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput (by fun_prop)
      (computableInPolyTime_edgeSucc.comp
        (((ComputableInPolyTime.fst (encList encTwoDimEdge) (encList encUnary)).comp
          (by fun_prop)).prod (by fun_prop)))
  let encP := encPair (encList encTwoDimEdge) (encList encUnary)
  let encS := encPair encP (encList encUnary)
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (step := fun _ acc a ↦ Cslib.Reachability.insertNew acc a) (by fun_prop)
    ⟨hflat, ComputableInPolyTime.insertNew.comp
      (((ComputableInPolyTime.snd encP (encList encUnary)).comp
          (ComputableInPolyTime.fst encS encUnary)).prod
        (ComputableInPolyTime.snd encS encUnary)),
      inferInstance, inferInstance⟩
    (growth := fun p ↦ 2 * (encList encUnary (p.2.flatMap (edgeSucc p.1))).length + 1)
    ⟨((PolyBounded.const 2).mul hflat.polyBounded_length).add (.const 1), fun p _ a ha ↦ ?_⟩
  unfold Cslib.Reachability.insertNew
  split_ifs
  · omega
  · have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) _ a ha
    simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
      length_frame]
    omega

private theorem length_encList_unary_le {l : List ℕ} {B : ℕ} (hB : ∀ x ∈ l, x ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 2) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : a ≤ B := hB a List.mem_cons_self
    have has := ih fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, List.length_cons]
    have hmul : (as.length + 1) * (2 * B + 2) = as.length * (2 * B + 2) + (2 * B + 2) := by ring
    omega

private theorem computableInPolyTime_edgeSearch {α : Type} {encIn : α ↪ List Bool}
    {n u : α → ℕ} {E : α → List TwoDimEdge}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hE : ComputableInPolyTime E encIn (encList encTwoDimEdge))
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x ↦ Cslib.Reachability.search (edgeSucc (E x)) (n x) (u x))
      encIn (encList encUnary) := by
  unfold Cslib.Reachability.search
  let B : α → ℕ := fun x ↦ u x + (E x).foldl (fun m e ↦ max m e.dst) 0
  have hmem_le : ∀ (x : α) (i : ℕ) (v : ℕ),
      v ∈ (Cslib.Reachability.expand (edgeSucc (E x)))^[i] [u x] →
        v = u x ∨ ∃ e ∈ E x, e.dst = v := by
    intro x i v hv
    have hreach := Cslib.Reachability.reflTransGen_of_mem_search hv
    cases hreach with
    | refl => exact Or.inl rfl
    | tail _ hstep =>
      simp only [edgeSucc, List.mem_map, List.mem_filter, decide_eq_true_eq] at hstep
      obtain ⟨e, ⟨he, _⟩, rfl⟩ := hstep
      exact Or.inr ⟨e, he, rfl⟩
  have hlen_le : ∀ (x : α) (i : ℕ),
      ((Cslib.Reachability.expand (edgeSucc (E x)))^[i] [u x]).length ≤ (E x).length + 1 := by
    intro x i
    have hsub : ((Cslib.Reachability.expand (edgeSucc (E x)))^[i] [u x]).toFinset ⊆
        insert (u x) ((E x).map TwoDimEdge.dst).toFinset := by
      intro v hv
      rcases hmem_le x i v (List.mem_toFinset.mp hv) with rfl | ⟨e, he, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
    have hnodup := Cslib.Reachability.nodup_search (succ := edgeSucc (E x)) i (u x)
    calc ((Cslib.Reachability.expand (edgeSucc (E x)))^[i] [u x]).length
        = ((Cslib.Reachability.expand (edgeSucc (E x)))^[i] [u x]).toFinset.card :=
            (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (insert (u x) ((E x).map TwoDimEdge.dst).toFinset).card := Finset.card_le_card hsub
      _ ≤ ((E x).map TwoDimEdge.dst).toFinset.card + 1 := Finset.card_insert_le _ _
      _ ≤ ((E x).map TwoDimEdge.dst).length + 1 :=
            Nat.add_le_add_right (List.toFinset_card_le _) 1
      _ = (E x).length + 1 := by simp
  have hval_le : ∀ (x : α) (i : ℕ) (v : ℕ),
      v ∈ (Cslib.Reachability.expand (edgeSucc (E x)))^[i] [u x] →
        v ≤ u x + (encList encTwoDimEdge (E x)).length := by
    intro x i v hv
    rcases hmem_le x i v hv with rfl | ⟨e, he, rfl⟩
    · omega
    · have he_le := SizedListEncoding.length_elem_le (encA := encTwoDimEdge)
        (encL := encList encTwoDimEdge) (E x) e he
      have hdst_le : e.dst ≤ (encTwoDimEdge e).length := dst_le_length_encTwoDimEdge e
      omega
  have hbound_poly : PolyBounded (fun x ↦ (encIn x).length)
      (fun x ↦ ((encList encTwoDimEdge (E x)).length + 1) *
        (2 * (u x + (encList encTwoDimEdge (E x)).length) + 2)) :=
    (hE.polyBounded_length.add (.const 1)).mul
      (((PolyBounded.const 2).mul (hu.polyBounded.add hE.polyBounded_length)).add (.const 2))
  refine ComputableInPolyTime.iterateWith
    (step := fun E l ↦ Cslib.Reachability.expand (edgeSucc E) l) hE hn
    (ComputableInPolyTime.cons' hu (ComputableInPolyTime.const []))
    computableInPolyTime_edgeExpand hbound_poly fun x i _ ↦ ?_
  have h1 := length_encList_unary_le (hval_le x i)
  have h2 : ((Cslib.Reachability.expand (edgeSucc (E x)))^[i] [u x]).length ≤
      (encList encTwoDimEdge (E x)).length + 1 :=
    (hlen_le x i).trans (Nat.add_le_add_right (length_le_length_encList encTwoDimEdge (E x)) 1)
  exact h1.trans (Nat.mul_le_mul_right _ h2)

private theorem computableInPolyTime_edgeReach {α : Type} {encIn : α ↪ List Bool}
    {n u v : α → ℕ} {E : α → List TwoDimEdge}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hE : ComputableInPolyTime E encIn (encList encTwoDimEdge))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ edgeReach (n x) (E x) (u x) (v x)) encIn encBool := by
  unfold edgeReach
  exact ComputableInPolyTime.anyWithInput (computableInPolyTime_edgeSearch hn hE hu)
    (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd encIn encUnary)
      (hv.comp (ComputableInPolyTime.fst encIn encUnary)))

private theorem computableInPolyTime_twoDimIsWellFormed :
    ComputableInPolyTime TwoDimParityGame.isWellFormed encTwoDimParityGame encBool := by
  let f : TwoDimParityGame → Bool := fun G ↦
    decide (G.init < G.owner.length) &&
      (G.owner.getD G.init true == false) &&
      G.edges.all (fun e ↦
        decide (e.src < G.owner.length) && decide (e.dst < G.owner.length) &&
          (G.owner.getD e.src false != G.owner.getD e.dst false) &&
          decide (e.prio1 ≤ G.maxPrio1) && decide (e.prio2 ≤ G.maxPrio2)) &&
      (List.range G.owner.length).all (fun v ↦ G.edges.any fun e ↦ e.src == v)
  have hfeq : TwoDimParityGame.isWellFormed = f := by
    funext G
    apply Bool.eq_iff_iff.mpr
    rw [TwoDimParityGame.isWellFormed_eq_true_iff, TwoDimParityGame.wellFormed_iff]
    simp only [f, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
      List.all_eq_true, List.any_eq_true, List.mem_range, and_assoc]
  rw [hfeq]
  dsimp only [f]
  have howner : ComputableInPolyTime TwoDimParityGame.owner encTwoDimParityGame encBits := by
    fun_prop
  have hlen : ComputableInPolyTime (fun G : TwoDimParityGame ↦ G.owner.length)
      encTwoDimParityGame encUnary :=
    (ComputableInPolyTime.length encBool).comp howner
  have hinit : ComputableInPolyTime TwoDimParityGame.init encTwoDimParityGame encUnary := by
    fun_prop
  have hedges : ComputableInPolyTime TwoDimParityGame.edges encTwoDimParityGame
      (encList encTwoDimEdge) := by fun_prop
  have h1 : ComputableInPolyTime (fun G : TwoDimParityGame ↦ decide (G.init < G.owner.length))
      encTwoDimParityGame encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun G : TwoDimParityGame ↦ (G.owner.getD G.init true == false))
      encTwoDimParityGame encBool := by
    have hg : ComputableInPolyTime (fun G : TwoDimParityGame ↦ G.owner.getD G.init true)
        encTwoDimParityGame encBool :=
      ComputableInPolyTime.bitsGetDWithInput howner hinit true
    have : (fun G : TwoDimParityGame ↦ (G.owner.getD G.init true == false)) =
        fun G ↦ decide (G.owner.getD G.init true = false) := funext fun _ ↦ rfl
    rw [this]
    exact ComputableInPolyTime.decide_eq' hg (ComputableInPolyTime.const false)
  have h3 : ComputableInPolyTime
      (fun G : TwoDimParityGame ↦ G.edges.all fun e ↦
        decide (e.src < G.owner.length) && decide (e.dst < G.owner.length) &&
          (G.owner.getD e.src false != G.owner.getD e.dst false) &&
          decide (e.prio1 ≤ G.maxPrio1) && decide (e.prio2 ≤ G.maxPrio2))
      encTwoDimParityGame encBool := by
    refine ComputableInPolyTime.allWithInput hedges ?_
    have hp1 : ComputableInPolyTime
        (fun p : TwoDimParityGame × TwoDimEdge ↦ decide (p.2.src < p.1.owner.length))
        (encPair encTwoDimParityGame encTwoDimEdge) encBool := by
      have hL := hlen.comp (ComputableInPolyTime.fst encTwoDimParityGame encTwoDimEdge)
      have hS := computableInPolyTime_twoDimEdge_src
        (ComputableInPolyTime.snd encTwoDimParityGame encTwoDimEdge)
      fun_prop
    have hp2 : ComputableInPolyTime
        (fun p : TwoDimParityGame × TwoDimEdge ↦ decide (p.2.dst < p.1.owner.length))
        (encPair encTwoDimParityGame encTwoDimEdge) encBool := by
      have hL := hlen.comp (ComputableInPolyTime.fst encTwoDimParityGame encTwoDimEdge)
      have hD := computableInPolyTime_twoDimEdge_dst
        (ComputableInPolyTime.snd encTwoDimParityGame encTwoDimEdge)
      fun_prop
    have hp3 : ComputableInPolyTime
        (fun p : TwoDimParityGame × TwoDimEdge ↦
          (p.1.owner.getD p.2.src false != p.1.owner.getD p.2.dst false))
        (encPair encTwoDimParityGame encTwoDimEdge) encBool := by
      have ho := howner.comp (ComputableInPolyTime.fst encTwoDimParityGame encTwoDimEdge)
      have hs := ComputableInPolyTime.bitsGetDWithInput ho
        (computableInPolyTime_twoDimEdge_src
          (ComputableInPolyTime.snd encTwoDimParityGame encTwoDimEdge)) false
      have hd := ComputableInPolyTime.bitsGetDWithInput ho
        (computableInPolyTime_twoDimEdge_dst
          (ComputableInPolyTime.snd encTwoDimParityGame encTwoDimEdge)) false
      have : (fun p : TwoDimParityGame × TwoDimEdge ↦
          (p.1.owner.getD p.2.src false != p.1.owner.getD p.2.dst false)) =
          fun p ↦ !decide (p.1.owner.getD p.2.src false = p.1.owner.getD p.2.dst false) :=
        funext fun p ↦ by
          cases p.1.owner.getD p.2.src false <;> cases p.1.owner.getD p.2.dst false <;> rfl
      rw [this]
      exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hs hd)
    have hp4 : ComputableInPolyTime
        (fun p : TwoDimParityGame × TwoDimEdge ↦ decide (p.2.prio1 ≤ p.1.maxPrio1))
        (encPair encTwoDimParityGame encTwoDimEdge) encBool := by
      exact ComputableInPolyTime.binary_le'
        (computableInPolyTime_twoDimEdge_prio1 (by fun_prop))
        (computableInPolyTime_twoDimParityGame_maxPrio1 (by fun_prop))
    have hp5 : ComputableInPolyTime
        (fun p : TwoDimParityGame × TwoDimEdge ↦ decide (p.2.prio2 ≤ p.1.maxPrio2))
        (encPair encTwoDimParityGame encTwoDimEdge) encBool := by
      exact ComputableInPolyTime.binary_le'
        (computableInPolyTime_twoDimEdge_prio2 (by fun_prop))
        (computableInPolyTime_twoDimParityGame_maxPrio2 (by fun_prop))
    fun_prop
  have h4 : ComputableInPolyTime
      (fun G : TwoDimParityGame ↦
        (List.range G.owner.length).all fun v ↦ G.edges.any fun e ↦ e.src == v)
      encTwoDimParityGame encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hlen) ?_
    refine ComputableInPolyTime.anyWithInput (hedges.comp (by fun_prop)) ?_
    have : (fun q : (TwoDimParityGame × ℕ) × TwoDimEdge ↦ q.2.src == q.1.2) =
        fun q ↦ decide (q.2.src = q.1.2) := funext fun _ ↦ rfl
    rw [this]
    exact ComputableInPolyTime.decide_eq'
      (computableInPolyTime_twoDimEdge_src (by fun_prop))
      ((ComputableInPolyTime.snd encTwoDimParityGame encUnary).comp (by fun_prop))
  fun_prop

private theorem computableInPolyTime_noBadCycleOuter :
    let encP1 := encPair encUnary (encPair (encList encTwoDimEdge) (encList encUnary))
    ComputableInPolyTime
      (fun p : (ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge ↦
        if !(isOddNat p.2.prio1) && p.1.2.2.any (fun u ↦ decide (u = p.2.src)) then
          p.1.2.1.all fun e₂ ↦
            if isOddNat e₂.prio2 && decide (e₂.prio1 ≤ p.2.prio1) &&
                decide (p.2.prio2 ≤ e₂.prio2) then
              let E_sub := p.1.2.1.filter fun e ↦
                decide (e.prio1 ≤ p.2.prio1) && decide (e.prio2 ≤ e₂.prio2)
              !(edgeReach p.1.1 E_sub p.2.dst e₂.src && edgeReach p.1.1 E_sub e₂.dst p.2.src)
            else true
        else true)
      (encPair encP1 encTwoDimEdge) encBool := by
  intro encP1
  let enc1 := encPair encP1 encTwoDimEdge
  have hfst1 := ComputableInPolyTime.fst encP1 encTwoDimEdge
  have hsnd1 := ComputableInPolyTime.snd encP1 encTwoDimEdge
  have hcond1 : ComputableInPolyTime
      (fun p : (ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge ↦
        !(isOddNat p.2.prio1) && p.1.2.2.any fun u ↦ decide (u = p.2.src))
      enc1 encBool := by
    have hodd := computableInPolyTime_isOddNat.comp (computableInPolyTime_twoDimEdge_prio1 hsnd1)
    have hlist : ComputableInPolyTime
        (fun p : (ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge ↦ p.1.2.2)
        enc1 (encList encUnary) := (hfst1.snd').snd'
    have hany : ComputableInPolyTime
        (fun p : (ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge ↦
          p.1.2.2.any fun u ↦ decide (u = p.2.src))
        enc1 encBool :=
      ComputableInPolyTime.anyWithInput hlist
        (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.snd enc1 encUnary)
          (computableInPolyTime_twoDimEdge_src
            (hsnd1.comp (ComputableInPolyTime.fst enc1 encUnary))))
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_not.comp hodd).prod hany)
  have hthen1 : ComputableInPolyTime
      (fun p : (ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge ↦
        p.1.2.1.all fun e₂ ↦
          if isOddNat e₂.prio2 && decide (e₂.prio1 ≤ p.2.prio1) &&
              decide (p.2.prio2 ≤ e₂.prio2) then
            let E_sub := p.1.2.1.filter fun e ↦
              decide (e.prio1 ≤ p.2.prio1) && decide (e.prio2 ≤ e₂.prio2)
            !(edgeReach p.1.1 E_sub p.2.dst e₂.src && edgeReach p.1.1 E_sub e₂.dst p.2.src)
          else true)
      enc1 encBool := by
    refine ComputableInPolyTime.allWithInput ((hfst1.snd').fst') ?_
    let enc2 := encPair enc1 encTwoDimEdge
    have hfst2 := ComputableInPolyTime.fst enc1 encTwoDimEdge
    have hsnd2 := ComputableInPolyTime.snd enc1 encTwoDimEdge
    have hcond2 : ComputableInPolyTime
        (fun q : ((ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge) × TwoDimEdge ↦
          isOddNat q.2.prio2 && decide (q.2.prio1 ≤ q.1.2.prio1) &&
            decide (q.1.2.prio2 ≤ q.2.prio2))
        enc2 encBool := by
      have ho2 := computableInPolyTime_isOddNat.comp (computableInPolyTime_twoDimEdge_prio2 hsnd2)
      have hle1 := ComputableInPolyTime.binary_le'
        (computableInPolyTime_twoDimEdge_prio1 hsnd2)
        (computableInPolyTime_twoDimEdge_prio1 hfst2.snd')
      have hle2 := ComputableInPolyTime.binary_le'
        (computableInPolyTime_twoDimEdge_prio2 hfst2.snd')
        (computableInPolyTime_twoDimEdge_prio2 hsnd2)
      fun_prop
    have hEsub : ComputableInPolyTime
        (fun q : ((ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge) × TwoDimEdge ↦
          q.1.1.2.1.filter fun e ↦
            decide (e.prio1 ≤ q.1.2.prio1) && decide (e.prio2 ≤ q.2.prio2))
        enc2 (encList encTwoDimEdge) := by
      refine ComputableInPolyTime.filterWithInput ((hfst2.fst'.snd').fst') ?_
      have hfst3 := ComputableInPolyTime.fst enc2 encTwoDimEdge
      have hsnd3 := ComputableInPolyTime.snd enc2 encTwoDimEdge
      have h1 := ComputableInPolyTime.binary_le'
        (computableInPolyTime_twoDimEdge_prio1 hsnd3)
        (computableInPolyTime_twoDimEdge_prio1 (hfst3.fst').snd')
      have h2 := ComputableInPolyTime.binary_le'
        (computableInPolyTime_twoDimEdge_prio2 hsnd3)
        (computableInPolyTime_twoDimEdge_prio2 hfst3.snd')
      fun_prop
    have hn2 : ComputableInPolyTime
        (fun q : ((ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge) × TwoDimEdge ↦ q.1.1.1)
        enc2 encUnary := (hfst2.fst').fst'
    have hr1 := computableInPolyTime_edgeReach hn2 hEsub
      (computableInPolyTime_twoDimEdge_dst hfst2.snd')
      (computableInPolyTime_twoDimEdge_src hsnd2)
    have hr2 := computableInPolyTime_edgeReach hn2 hEsub
      (computableInPolyTime_twoDimEdge_dst hsnd2)
      (computableInPolyTime_twoDimEdge_src hfst2.snd')
    have hbody : ComputableInPolyTime
        (fun q : ((ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge) × TwoDimEdge ↦
          !(isOddNat q.2.prio2 && decide (q.2.prio1 ≤ q.1.2.prio1) &&
              decide (q.1.2.prio2 ≤ q.2.prio2)) ||
            !(edgeReach q.1.1.1
                (q.1.1.2.1.filter fun e ↦
                  decide (e.prio1 ≤ q.1.2.prio1) && decide (e.prio2 ≤ q.2.prio2))
                q.1.2.dst q.2.src &&
              edgeReach q.1.1.1
                (q.1.1.2.1.filter fun e ↦
                  decide (e.prio1 ≤ q.1.2.prio1) && decide (e.prio2 ≤ q.2.prio2))
                q.2.dst q.1.2.src))
        enc2 encBool := by fun_prop
    have heq : (fun q : ((ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge) × TwoDimEdge ↦
        if isOddNat q.2.prio2 && decide (q.2.prio1 ≤ q.1.2.prio1) &&
            decide (q.1.2.prio2 ≤ q.2.prio2) then
          let E_sub := q.1.1.2.1.filter fun e ↦
            decide (e.prio1 ≤ q.1.2.prio1) && decide (e.prio2 ≤ q.2.prio2)
          !(edgeReach q.1.1.1 E_sub q.1.2.dst q.2.src &&
            edgeReach q.1.1.1 E_sub q.2.dst q.1.2.src)
        else true) =
        (fun q ↦
          !(isOddNat q.2.prio2 && decide (q.2.prio1 ≤ q.1.2.prio1) &&
              decide (q.1.2.prio2 ≤ q.2.prio2)) ||
            !(edgeReach q.1.1.1
                (q.1.1.2.1.filter fun e ↦
                  decide (e.prio1 ≤ q.1.2.prio1) && decide (e.prio2 ≤ q.2.prio2))
                q.1.2.dst q.2.src &&
              edgeReach q.1.1.1
                (q.1.1.2.1.filter fun e ↦
                  decide (e.prio1 ≤ q.1.2.prio1) && decide (e.prio2 ≤ q.2.prio2))
                q.2.dst q.1.2.src)) := funext fun q ↦ by
      cases isOddNat q.2.prio2 && decide (q.2.prio1 ≤ q.1.2.prio1) &&
        decide (q.1.2.prio2 ≤ q.2.prio2) <;> rfl
    rwa [heq]
  have houter_or : ComputableInPolyTime
      (fun p : (ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge ↦
        !(!(isOddNat p.2.prio1) && p.1.2.2.any fun u ↦ decide (u = p.2.src)) ||
          p.1.2.1.all fun e₂ ↦
            if isOddNat e₂.prio2 && decide (e₂.prio1 ≤ p.2.prio1) &&
                decide (p.2.prio2 ≤ e₂.prio2) then
              let E_sub := p.1.2.1.filter fun e ↦
                decide (e.prio1 ≤ p.2.prio1) && decide (e.prio2 ≤ e₂.prio2)
              !(edgeReach p.1.1 E_sub p.2.dst e₂.src && edgeReach p.1.1 E_sub e₂.dst p.2.src)
            else true)
      enc1 encBool := by fun_prop
  have heq : (fun p : (ℕ × (List TwoDimEdge × List ℕ)) × TwoDimEdge ↦
      if !(isOddNat p.2.prio1) && p.1.2.2.any (fun u ↦ decide (u = p.2.src)) then
        p.1.2.1.all fun e₂ ↦
          if isOddNat e₂.prio2 && decide (e₂.prio1 ≤ p.2.prio1) &&
              decide (p.2.prio2 ≤ e₂.prio2) then
            let E_sub := p.1.2.1.filter fun e ↦
              decide (e.prio1 ≤ p.2.prio1) && decide (e.prio2 ≤ e₂.prio2)
            !(edgeReach p.1.1 E_sub p.2.dst e₂.src && edgeReach p.1.1 E_sub e₂.dst p.2.src)
          else true
      else true) =
      (fun p ↦
        !(!(isOddNat p.2.prio1) && p.1.2.2.any fun u ↦ decide (u = p.2.src)) ||
          p.1.2.1.all fun e₂ ↦
            if isOddNat e₂.prio2 && decide (e₂.prio1 ≤ p.2.prio1) &&
                decide (p.2.prio2 ≤ e₂.prio2) then
              let E_sub := p.1.2.1.filter fun e ↦
                decide (e.prio1 ≤ p.2.prio1) && decide (e.prio2 ≤ e₂.prio2)
              !(edgeReach p.1.1 E_sub p.2.dst e₂.src && edgeReach p.1.1 E_sub e₂.dst p.2.src)
            else true) := funext fun p ↦ by
    cases !(isOddNat p.2.prio1) && p.1.2.2.any (fun u ↦ decide (u = p.2.src)) <;> rfl
  rwa [heq]

/-- `checkTwoDimStrat` is computable in polynomial time. -/
theorem computableInPolyTime_checkTwoDimStrat :
    ComputableInPolyTime checkTwoDimStrat
      (encWithEntries encTwoDimParityGame encTwoDimEdge) encBool := by
  unfold checkTwoDimStrat
  let encIn := encWithEntries encTwoDimParityGame encTwoDimEdge
  have hG : ComputableInPolyTime (fun x : TwoDimParityGame × List TwoDimEdge ↦ x.1)
      encIn encTwoDimParityGame := ComputableInPolyTime.fst _ _
  have hS : ComputableInPolyTime (fun x : TwoDimParityGame × List TwoDimEdge ↦ x.2)
      encIn (encList encTwoDimEdge) := ComputableInPolyTime.snd _ _
  have howner : ComputableInPolyTime (fun x : TwoDimParityGame × List TwoDimEdge ↦ x.1.owner)
      encIn encBits := computableInPolyTime_twoDimParityGame_owner hG
  have hn : ComputableInPolyTime (fun x : TwoDimParityGame × List TwoDimEdge ↦ x.1.owner.length)
      encIn encUnary := (ComputableInPolyTime.length encBool).comp howner
  have hwf : ComputableInPolyTime (fun x : TwoDimParityGame × List TwoDimEdge ↦ x.1.isWellFormed)
      encIn encBool := computableInPolyTime_twoDimIsWellFormed.comp hG
  have hsrcOk : ComputableInPolyTime
      (fun x : TwoDimParityGame × List TwoDimEdge ↦ x.2.all fun e ↦ x.1.owner.getD e.src false)
      encIn encBool :=
    ComputableInPolyTime.allWithInput hS
      (ComputableInPolyTime.bitsGetDWithInput
        (howner.comp (ComputableInPolyTime.fst encIn encTwoDimEdge))
        (computableInPolyTime_twoDimEdge_src (ComputableInPolyTime.snd encIn encTwoDimEdge)) false)
  have huniq : ComputableInPolyTime
      (fun x : TwoDimParityGame × List TwoDimEdge ↦
        (List.range x.1.owner.length).all fun v ↦
          !(x.1.owner.getD v false) || decide (x.2.countP (fun e ↦ decide (e.src = v)) = 1))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hown : ComputableInPolyTime
        (fun p : (TwoDimParityGame × List TwoDimEdge) × ℕ ↦ p.1.1.owner.getD p.2 false)
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput
        (howner.comp (ComputableInPolyTime.fst encIn encUnary))
        (ComputableInPolyTime.snd encIn encUnary) false
    have hcnt : ComputableInPolyTime
        (fun p : (TwoDimParityGame × List TwoDimEdge) × ℕ ↦
          p.1.2.countP fun e ↦ decide (e.src = p.2))
        (encPair encIn encUnary) encUnary :=
      ComputableInPolyTime.countPWithInput (hS.comp (ComputableInPolyTime.fst encIn encUnary))
        (ComputableInPolyTime.decide_eq'
          (computableInPolyTime_twoDimEdge_src
            (ComputableInPolyTime.snd (encPair encIn encUnary) encTwoDimEdge))
          ((ComputableInPolyTime.snd encIn encUnary).comp
            (ComputableInPolyTime.fst (encPair encIn encUnary) encTwoDimEdge)))
    have hcnt1 : ComputableInPolyTime
        (fun p : (TwoDimParityGame × List TwoDimEdge) × ℕ ↦
          decide (p.1.2.countP (fun e ↦ decide (e.src = p.2)) = 1))
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.decide_eq' hcnt (ComputableInPolyTime.const 1)
    fun_prop
  have hES : ComputableInPolyTime
      (fun x : TwoDimParityGame × List TwoDimEdge ↦
        x.1.edges.filter fun e ↦
          !(x.1.owner.getD e.src false) || x.2.any fun e' ↦ decide (e' = e))
      encIn (encList encTwoDimEdge) := by
    refine ComputableInPolyTime.filterWithInput (computableInPolyTime_twoDimParityGame_edges hG) ?_
    have hown := ComputableInPolyTime.bitsGetDWithInput
      (howner.comp (ComputableInPolyTime.fst encIn encTwoDimEdge))
      (computableInPolyTime_twoDimEdge_src (ComputableInPolyTime.snd encIn encTwoDimEdge)) false
    have hany : ComputableInPolyTime
        (fun p : (TwoDimParityGame × List TwoDimEdge) × TwoDimEdge ↦
          p.1.2.any fun e' ↦ decide (e' = p.2))
        (encPair encIn encTwoDimEdge) encBool :=
      ComputableInPolyTime.anyWithInput (hS.comp (ComputableInPolyTime.fst encIn encTwoDimEdge))
        (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.snd (encPair encIn encTwoDimEdge) encTwoDimEdge)
          ((ComputableInPolyTime.snd encIn encTwoDimEdge).comp
            (ComputableInPolyTime.fst (encPair encIn encTwoDimEdge) encTwoDimEdge)))
    fun_prop
  have hinitReach : ComputableInPolyTime
      (fun x : TwoDimParityGame × List TwoDimEdge ↦
        Cslib.Reachability.search
          (edgeSucc (x.1.edges.filter fun e ↦
            !(x.1.owner.getD e.src false) || x.2.any fun e' ↦ decide (e' = e)))
          x.1.owner.length x.1.init)
      encIn (encList encUnary) :=
    computableInPolyTime_edgeSearch hn hES (computableInPolyTime_twoDimParityGame_init hG)
  have hnoBad : ComputableInPolyTime
      (fun x : TwoDimParityGame × List TwoDimEdge ↦
        let E_S := x.1.edges.filter fun e ↦
          !(x.1.owner.getD e.src false) || x.2.any fun e' ↦ decide (e' = e)
        let initReach := Cslib.Reachability.search (edgeSucc E_S) x.1.owner.length x.1.init
        E_S.all fun e₁ ↦
          if !(isOddNat e₁.prio1) && initReach.any (fun u ↦ decide (u = e₁.src)) then
            E_S.all fun e₂ ↦
              if isOddNat e₂.prio2 && decide (e₂.prio1 ≤ e₁.prio1) &&
                  decide (e₁.prio2 ≤ e₂.prio2) then
                let E_sub := E_S.filter fun e ↦
                  decide (e.prio1 ≤ e₁.prio1) && decide (e.prio2 ≤ e₂.prio2)
                !(edgeReach x.1.owner.length E_sub e₁.dst e₂.src &&
                  edgeReach x.1.owner.length E_sub e₂.dst e₁.src)
              else true
          else true)
      encIn encBool :=
    ComputableInPolyTime.allWith computableInPolyTime_noBadCycleOuter
      (hn.prod (hES.prod hinitReach)) hES
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hwf.prod hsrcOk)).prod huniq)).prod hnoBad)

/-! ### Correctness of `checkTwoDimStrat` and NP Membership (§2.5) -/

private theorem mem_edgeSearch_iff {n : ℕ} {E : List TwoDimEdge}
    (hE : ∀ e ∈ E, e.src < n ∧ e.dst < n) {u v : ℕ} (hu : u < n) :
    v ∈ Cslib.Reachability.search (edgeSucc E) n u ↔
      Relation.ReflTransGen (fun a b ↦ ∃ e ∈ E, e.src = a ∧ e.dst = b) u v := by
  have hstep_iff : ∀ a b, b ∈ edgeSucc E a ↔ ∃ e ∈ E, e.src = a ∧ e.dst = b := fun a b ↦ by
    simp only [edgeSucc, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨e, ⟨he, hsrc⟩, rfl⟩; exact ⟨e, he, hsrc, rfl⟩
    · rintro ⟨e, he, hsrc, rfl⟩; exact ⟨e, ⟨he, hsrc⟩, rfl⟩
  have hrel_eq : (fun a b ↦ b ∈ edgeSucc E a) = (fun a b ↦ ∃ e ∈ E, e.src = a ∧ e.dst = b) := by
    ext a b; exact hstep_iff a b
  rw [← hrel_eq]
  refine Cslib.Reachability.mem_search_iff (bound := n) (fun l hnodup hreach ↦ ?_) le_rfl
  have hsub : l.toFinset ⊆ Finset.range n := by
    intro b hb
    refine Finset.mem_range.mpr ?_
    have hr := hreach b (List.mem_toFinset.mp hb)
    cases hr with
    | refl => exact hu
    | tail _ hst =>
      obtain ⟨e, he, _, rfl⟩ := (hstep_iff _ _).mp hst
      exact (hE e he).2
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

private theorem edgeReach_eq_true_iff {n : ℕ} {E : List TwoDimEdge}
    (hE : ∀ e ∈ E, e.src < n ∧ e.dst < n) {u v : ℕ} (hu : u < n) :
    edgeReach n E u v = true ↔
      Relation.ReflTransGen (fun a b ↦ ∃ e ∈ E, e.src = a ∧ e.dst = b) u v := by
  simp only [edgeReach, List.any_eq_true, decide_eq_true_eq, exists_eq_right]
  exact mem_edgeSearch_iff hE hu

/-- Extract a finite list of edges witnessing `Relation.ReflTransGen`. -/
private theorem exists_edgeList_of_reflTransGen {E : List TwoDimEdge} {u v : ℕ}
    (h : Relation.ReflTransGen (fun a b ↦ ∃ e ∈ E, e.src = a ∧ e.dst = b) u v) :
    ∃ l : List TwoDimEdge, (∀ e ∈ l, e ∈ E) ∧
      (∀ k (hk : k < l.length),
        l[k].src = match k with | 0 => u | j + 1 => l[j].dst) ∧
      (match l.getLast? with | none => u | some e => e.dst) = v := by
  induction h with
  | refl => exact ⟨[], by simp, fun k hk ↦ by simp at hk, rfl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨l, hlE, hlsrc, hllast⟩ := ih
    obtain ⟨e, heE, hesrc, hedst⟩ := hstep
    refine ⟨l ++ [e], fun x hx ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hx with h1 | h2
      · exact hlE x h1
      · rw [List.mem_singleton.mp h2]; exact heE
    · simp only [List.length_append, List.length_singleton] at hk
      cases k with
      | zero =>
        cases l with
        | nil =>
          simp only [List.nil_append, List.getElem_singleton]
          exact hesrc.trans hllast.symm
        | cons a as =>
          simp only [List.cons_append, List.getElem_cons_zero]
          exact hlsrc 0 (by simp)
      | succ j =>
        by_cases hjl : j + 1 < l.length
        · simp only [List.getElem_append_left hjl,
            List.getElem_append_left (show j < l.length by omega)]
          exact hlsrc (j + 1) hjl
        · have hlen : l.length = j + 1 := by omega
          have hne : l ≠ [] := List.ne_nil_of_length_eq_add_one hlen
          simp only [List.getElem_append_right (show l.length ≤ j + 1 by omega),
            show j + 1 - l.length = 0 by omega, List.getElem_singleton,
            List.getElem_append_left (show j < l.length by omega)]
          have hgl : l.getLast? = some (l[j]'(by omega)) := by
            rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
            simp [hlen]
          rw [hgl] at hllast
          exact hesrc.trans hllast.symm
    · rw [List.getLast?_concat]; exact hedst

private theorem checkTwoDimStrat_unpack (G : TwoDimParityGame) (l : List TwoDimEdge) :
    let n := G.owner.length
    let E_S := G.edges.filter fun e ↦
      !(G.owner.getD e.src false) || l.any (fun e' ↦ decide (e' = e))
    checkTwoDimStrat (G, l) = true ↔
      G.WellFormed ∧
      (∀ e ∈ l, G.owner.getD e.src false = true) ∧
      (∀ v < n, G.owner.getD v false = true → l.countP (fun e ↦ decide (e.src = v)) = 1) ∧
      (∀ e₁ ∈ E_S, Even e₁.prio1 →
        e₁.src ∈ Cslib.Reachability.search (edgeSucc E_S) n G.init →
        ∀ e₂ ∈ E_S, Odd e₂.prio2 → e₂.prio1 ≤ e₁.prio1 → e₁.prio2 ≤ e₂.prio2 →
          ¬ (edgeReach n (E_S.filter fun e ↦
                decide (e.prio1 ≤ e₁.prio1) && decide (e.prio2 ≤ e₂.prio2)) e₁.dst e₂.src = true ∧
             edgeReach n (E_S.filter fun e ↦
                decide (e.prio1 ≤ e₁.prio1) && decide (e.prio2 ≤ e₂.prio2)) e₂.dst e₁.src =
                true)) := by
  intro n E_S
  unfold checkTwoDimStrat
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  simp only [TwoDimParityGame.isWellFormed_eq_true_iff, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨hwf, hsrc⟩, huniq⟩, hno⟩
    refine ⟨hwf, hsrc, ?_, ?_⟩
    · intro v hv ho
      have hv' := huniq v hv
      simp only [ho, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hv'
      exact hv'
    · intro e₁ he₁ hev1 hreach1 e₂ he₂ hodd2 hp21 hp12 hcyc
      have h1 := hno e₁ he₁
      have hcond1 : (!(isOddNat e₁.prio1) &&
          (Cslib.Reachability.search (edgeSucc E_S) n G.init).any
            (fun u ↦ decide (u = e₁.src))) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', isOddNat_eq_decide, decide_eq_false_iff_not,
          List.any_eq_true, decide_eq_true_eq, exists_eq_right]
        exact ⟨by obtain ⟨k, hk⟩ := hev1; omega, hreach1⟩
      rw [ite_eq_left hcond1, List.all_eq_true] at h1
      have h2 := h1 e₂ he₂
      have hcond2 : (isOddNat e₂.prio2 && decide (e₂.prio1 ≤ e₁.prio1) &&
          decide (e₁.prio2 ≤ e₂.prio2)) = true := by
        simp only [Bool.and_eq_true, isOddNat_eq_decide, decide_eq_true_eq]
        exact ⟨⟨by obtain ⟨k, hk⟩ := hodd2; omega, hp21⟩, hp12⟩
      rw [ite_eq_left hcond2] at h2
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h2
      rcases h2 with h2 | h2
      · exact absurd hcyc.1 (by dsimp only [E_S]; rw [h2]; decide)
      · exact absurd hcyc.2 (by dsimp only [E_S]; rw [h2]; decide)
  · rintro ⟨hwf, hsrc, huniq, hno⟩
    refine ⟨⟨⟨hwf, hsrc⟩, fun v hv ↦ ?_⟩, fun e₁ he₁ ↦ ?_⟩
    · by_cases ho : G.owner.getD v false = true
      · simp only [ho, Bool.not_true, Bool.false_or, decide_eq_true_eq]
        exact huniq v hv ho
      · have hof : G.owner.getD v false = false := Bool.eq_false_iff.mpr ho
        simp only [hof, Bool.not_false, Bool.true_or]
    · split_ifs with h1
      · simp only [Bool.and_eq_true, Bool.not_eq_true', isOddNat_eq_decide, decide_eq_false_iff_not,
          List.any_eq_true, decide_eq_true_eq, exists_eq_right] at h1
        simp only [List.all_eq_true]
        intro e₂ he₂
        split_ifs with h2
        · simp only [Bool.and_eq_true, isOddNat_eq_decide, decide_eq_true_eq] at h2
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
          by_contra hboth
          push Not at hboth
          have h1t : edgeReach n (E_S.filter fun e ↦
              decide (e.prio1 ≤ e₁.prio1) && decide (e.prio2 ≤ e₂.prio2)) e₁.dst e₂.src = true :=
            Bool.eq_true_of_not_eq_false hboth.1
          have h2t : edgeReach n (E_S.filter fun e ↦
              decide (e.prio1 ≤ e₁.prio1) && decide (e.prio2 ≤ e₂.prio2)) e₂.dst e₁.src = true :=
            Bool.eq_true_of_not_eq_false hboth.2
          exact hno e₁ he₁ (Nat.even_iff.mpr (by omega)) h1.2 e₂ he₂
            (Nat.odd_iff.mpr h2.1.1) h2.1.2 h2.2 ⟨h1t, h2t⟩
        · rfl
      · rfl

private theorem checkTwoDimStrat_mp (G : TwoDimParityGame) (l : List TwoDimEdge)
    (hsub : ∀ e ∈ l, e ∈ G.edges) (hchk : checkTwoDimStrat (G, l) = true) :
    G.WellFormed ∧
      ∃ σ : ℕ → Fin G.edges.length, G.IsPositionalWinningEveStrategy σ ∧
        (∀ v < G.owner.length, G.owner.getD v false = true → G.edges[σ v] ∈ l.toFinset) ∧
        (∀ e ∈ l.toFinset, G.owner.getD e.src false = true ∧ e = G.edges[σ e.src]) := by
  classical
  set n := G.owner.length
  set E_S := G.edges.filter fun e ↦ !(G.owner.getD e.src false) || l.any (fun e' ↦ decide (e' = e))
  have hES_mem : ∀ e, e ∈ E_S ↔
      e ∈ G.edges ∧ (G.owner.getD e.src false = false ∨ e ∈ l) := fun e ↦ by
    simp only [E_S, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
      decide_eq_true_eq, exists_eq_right]
  obtain ⟨hwf, hsrc, huniq, hno⟩ := (checkTwoDimStrat_unpack G l).mp hchk
  have hE_bdd : ∀ e ∈ E_S, e.src < n ∧ e.dst < n := fun e he ↦
    let h := hwf.2.2.1 e (hES_mem e |>.mp he).1
    ⟨h.1, h.2.1⟩
  have huniq_edge : ∀ v < n, G.owner.getD v false = true →
      ∃! e, e ∈ l ∧ e.src = v := by
    intro v hv ho
    have hc := huniq v hv ho
    have hlen : (l.filter fun e ↦ decide (e.src = v)).length = 1 := by
      simpa [List.countP_eq_length_filter] using hc
    obtain ⟨e, heq⟩ := List.length_eq_one_iff.mp hlen
    have he_mem : e ∈ l.filter fun e ↦ decide (e.src = v) := by rw [heq]; simp
    simp only [List.mem_filter, decide_eq_true_eq] at he_mem
    refine ⟨e, he_mem, fun e' ⟨he'l, he'src⟩ ↦ ?_⟩
    have hmem' : e' ∈ l.filter fun e ↦ decide (e.src = v) :=
      List.mem_filter.mpr ⟨he'l, decide_eq_true he'src⟩
    rw [heq, List.mem_singleton] at hmem'
    exact hmem'
  have hneE : Nonempty (Fin G.edges.length) := by
    obtain ⟨e, he, _⟩ := hwf.2.2.2 G.init hwf.1
    obtain ⟨i, hi, _⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨i, hi⟩⟩
  have hex_edge : ∀ v, v < n ∧ G.owner.getD v false = true →
      ∃ i : Fin G.edges.length, G.edges[i] ∈ l ∧ (G.edges[i]).src = v := by
    rintro v ⟨hv, ho⟩
    obtain ⟨e, ⟨hel, hesrc⟩, _⟩ := huniq_edge v hv ho
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hsub e hel)
    exact ⟨⟨i, hi⟩, hel, hesrc⟩
  let σ : ℕ → Fin G.edges.length := fun v ↦
    if h : v < n ∧ G.owner.getD v false = true then (hex_edge v h).choose
    else Classical.arbitrary _
  have hσ_spec : ∀ v < n, G.owner.getD v false = true →
      G.edges[σ v] ∈ l ∧ (G.edges[σ v]).src = v := fun v hv ho ↦ by
    have hσeq : σ v = (hex_edge v ⟨hv, ho⟩).choose := by
      simp only [σ, hv, ho, and_self, ↓reduceDIte]
    have hget := congrArg (fun i : Fin G.edges.length ↦ G.edges[i]) hσeq
    rw [hget]
    exact (hex_edge v ⟨hv, ho⟩).choose_spec
  refine ⟨hwf, σ, ⟨fun v hv ho ↦ (hσ_spec v hv ho).2, ?_⟩,
    fun v hv ho ↦ List.mem_toFinset.mpr (hσ_spec v hv ho).1, fun e he ↦ ?_⟩
  · intro ρ hρ hfol hsat1
    by_contra hnot2
    have hbdd1 : ∀ k, (G.edges[ρ k]).prio1 ≤ G.maxPrio1 := fun k ↦
      (hwf.2.2.1 _ (List.getElem_mem (ρ k).2)).2.2.2.1
    have hbdd2 : ∀ k, (G.edges[ρ k]).prio2 ≤ G.maxPrio2 := fun k ↦
      (hwf.2.2.1 _ (List.getElem_mem (ρ k).2)).2.2.2.2
    obtain ⟨m₁, hm₁_ev, hm₁f, hm₁b⟩ := hsat1
    obtain ⟨m₂, hm₂f, hm₂b⟩ := exists_max_infOcc_of_bdd hbdd2
    have hm₂_odd : Odd m₂ := by
      rw [Nat.odd_iff]
      by_contra hne
      exact hnot2 ⟨m₂, Nat.even_iff.mpr (by omega), hm₂f, hm₂b⟩
    have hρ_ES : ∀ k, G.edges[ρ k] ∈ E_S := fun k ↦ by
      rw [hES_mem]
      refine ⟨List.getElem_mem (ρ k).2, ?_⟩
      by_cases ho : G.owner.getD (G.edges[ρ k]).src false = true
      · right
        have hfeq : G.edges[ρ k] = G.edges[σ (G.edges[ρ k]).src] :=
          congrArg (fun i : Fin G.edges.length ↦ G.edges[i]) (hfol k ho)
        rw [hfeq]
        exact (hσ_spec _ (hwf.2.2.1 _ (List.getElem_mem (ρ k).2)).1 ho).1
      · exact Or.inl (Bool.eq_false_iff.mpr ho)
    have hex_i₁ : ∃ i₁ : Fin G.edges.length,
        (∃ᶠ k in atTop, ρ k = i₁) ∧ (G.edges[i₁]).prio1 = m₁ := by
      have hfin : (Set.univ : Set (Fin G.edges.length)).Finite := Set.finite_univ
      obtain ⟨i₁, _, hfreq⟩ := (hfin.frequently_exists (l := atTop)
          (p := fun i k ↦ ρ k = i ∧ (G.edges[i]).prio1 = m₁)).mp
        (hm₁f.mono fun k hk ↦ ⟨ρ k, trivial, rfl, hk⟩)
      obtain ⟨k₀, _, hk₀⟩ := hfreq.exists
      exact ⟨i₁, hfreq.mono fun _ h ↦ h.1, hk₀⟩
    have hex_i₂ : ∃ i₂ : Fin G.edges.length,
        (∃ᶠ k in atTop, ρ k = i₂) ∧ (G.edges[i₂]).prio2 = m₂ := by
      have hfin : (Set.univ : Set (Fin G.edges.length)).Finite := Set.finite_univ
      obtain ⟨i₂, _, hfreq⟩ := (hfin.frequently_exists (l := atTop)
          (p := fun i k ↦ ρ k = i ∧ (G.edges[i]).prio2 = m₂)).mp
        (hm₂f.mono fun k hk ↦ ⟨ρ k, trivial, rfl, hk⟩)
      obtain ⟨k₀, _, hk₀⟩ := hfreq.exists
      exact ⟨i₂, hfreq.mono fun _ h ↦ h.1, hk₀⟩
    obtain ⟨i₁, hi₁f, hi₁p⟩ := hex_i₁
    obtain ⟨i₂, hi₂f, hi₂p⟩ := hex_i₂
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hm₁b
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hm₂b
    let N := max N₁ N₂
    obtain ⟨k₁, hk₁N, hk₁⟩ := frequently_atTop.mp hi₁f N
    obtain ⟨k₂, hk₂, hk₂eq⟩ := frequently_atTop.mp hi₂f (k₁ + 1)
    obtain ⟨k₃, hk₃, hk₃eq⟩ := frequently_atTop.mp hi₁f (k₂ + 1)
    let e₁ := G.edges[i₁]
    let e₂ := G.edges[i₂]
    have he₁_eq : G.edges[ρ k₁] = e₁ := congrArg (fun i : Fin G.edges.length ↦ G.edges[i]) hk₁
    have he₂_eq : G.edges[ρ k₂] = e₂ := congrArg (fun i : Fin G.edges.length ↦ G.edges[i]) hk₂eq
    have he₃_eq : G.edges[ρ k₃] = e₁ := congrArg (fun i : Fin G.edges.length ↦ G.edges[i]) hk₃eq
    have he₁_ES : e₁ ∈ E_S := he₁_eq ▸ hρ_ES k₁
    have he₂_ES : e₂ ∈ E_S := he₂_eq ▸ hρ_ES k₂
    have hp21 : e₂.prio1 ≤ e₁.prio1 := by
      have h1 : (G.edges[ρ k₂]).prio1 ≤ m₁ := hN₁ k₂ (by omega)
      rw [he₂_eq, ← hi₁p] at h1
      exact h1
    have hp12 : e₁.prio2 ≤ e₂.prio2 := by
      have h2 : (G.edges[ρ k₁]).prio2 ≤ m₂ := hN₂ k₁ (by omega)
      rw [he₁_eq, ← hi₂p] at h2
      exact h2
    have hseg : ∀ (E' : List TwoDimEdge) (a b : ℕ), a ≤ b →
        (∀ t, a ≤ t → t < b → G.edges[ρ t] ∈ E') →
        Relation.ReflTransGen (fun x y ↦ ∃ e ∈ E', e.src = x ∧ e.dst = y)
          (G.edges[ρ a]).src (G.edges[ρ b]).src := by
      intro E' a b hab hmem
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact .refl
      | succ d ih =>
        have hprev := ih (by omega) fun t ht1 ht2 ↦ hmem t ht1 (by omega)
        refine hprev.tail ⟨G.edges[ρ (a + d)], hmem (a + d) (by omega) (by omega), rfl, ?_⟩
        rw [show a + (d + 1) = (a + d) + 1 by omega]
        exact (hρ.2 (a + d)).symm
    have hreach_init : e₁.src ∈ Cslib.Reachability.search (edgeSucc E_S) n G.init := by
      rw [mem_edgeSearch_iff hE_bdd hwf.1]
      have hr := hseg E_S 0 k₁ (Nat.zero_le _) fun t _ _ ↦ hρ_ES t
      rwa [hρ.1, he₁_eq] at hr
    let E_sub := E_S.filter fun e ↦ decide (e.prio1 ≤ e₁.prio1) && decide (e.prio2 ≤ e₂.prio2)
    have hEsub_bdd : ∀ e ∈ E_sub, e.src < n ∧ e.dst < n := fun e he ↦
      hE_bdd e (List.mem_filter.mp he).1
    have hseg_sub : ∀ t ≥ N, G.edges[ρ t] ∈ E_sub := fun t ht ↦ by
      refine List.mem_filter.mpr ⟨hρ_ES t, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      change (G.edges[ρ t]).prio1 ≤ (G.edges[i₁]).prio1 ∧
        (G.edges[ρ t]).prio2 ≤ (G.edges[i₂]).prio2
      rw [hi₁p, hi₂p]
      exact ⟨hN₁ t (by omega), hN₂ t (by omega)⟩
    have hr12 : edgeReach n E_sub e₁.dst e₂.src = true := by
      rw [edgeReach_eq_true_iff hEsub_bdd (hE_bdd e₁ he₁_ES).2]
      have hr := hseg E_sub (k₁ + 1) k₂ hk₂ fun t ht _ ↦ hseg_sub t (by omega)
      rwa [hρ.2 k₁, he₁_eq, he₂_eq] at hr
    have hr21 : edgeReach n E_sub e₂.dst e₁.src = true := by
      rw [edgeReach_eq_true_iff hEsub_bdd (hE_bdd e₂ he₂_ES).2]
      have hr := hseg E_sub (k₂ + 1) k₃ hk₃ fun t ht _ ↦ hseg_sub t (by omega)
      rwa [hρ.2 k₂, he₂_eq, he₃_eq] at hr
    exact hno e₁ he₁_ES (hi₁p.symm ▸ hm₁_ev) hreach_init e₂ he₂_ES (hi₂p.symm ▸ hm₂_odd)
      hp21 hp12 ⟨hr12, hr21⟩
  · have hel : e ∈ l := List.mem_toFinset.mp he
    have ho : G.owner.getD e.src false = true := hsrc e hel
    have hlt : e.src < n := (hwf.2.2.1 e (hsub e hel)).1
    refine ⟨ho, ?_⟩
    obtain ⟨e₀, _, huniq_e⟩ := huniq_edge e.src hlt ho
    have h1 := huniq_e e ⟨hel, rfl⟩
    have h2 := huniq_e (G.edges[σ e.src]) (hσ_spec e.src hlt ho)
    exact h1.trans h2.symm

private theorem checkTwoDimStrat_mpr (G : TwoDimParityGame) (l : List TwoDimEdge)
    (hnodup : l.Nodup)
    (hstrat : G.WellFormed ∧
      ∃ σ : ℕ → Fin G.edges.length, G.IsPositionalWinningEveStrategy σ ∧
        (∀ v < G.owner.length, G.owner.getD v false = true → G.edges[σ v] ∈ l.toFinset) ∧
        (∀ e ∈ l.toFinset, G.owner.getD e.src false = true ∧ e = G.edges[σ e.src])) :
    checkTwoDimStrat (G, l) = true := by
  classical
  set n := G.owner.length
  set E_S := G.edges.filter fun e ↦ !(G.owner.getD e.src false) || l.any (fun e' ↦ decide (e' = e))
  have hES_mem : ∀ e, e ∈ E_S ↔
      e ∈ G.edges ∧ (G.owner.getD e.src false = false ∨ e ∈ l) := fun e ↦ by
    simp only [E_S, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
      decide_eq_true_eq, exists_eq_right]
  refine (checkTwoDimStrat_unpack G l).mpr ?_
  obtain ⟨hwf, σ, hσ, hmem_l, honly_l⟩ := hstrat
  have hE_bdd : ∀ e ∈ E_S, e.src < n ∧ e.dst < n := fun e he ↦
    let h := hwf.2.2.1 e (hES_mem e |>.mp he).1
    ⟨h.1, h.2.1⟩
  refine ⟨hwf, fun e hel ↦ (honly_l e (List.mem_toFinset.mpr hel)).1, fun v hv ho ↦ ?_,
    fun e₁ he₁ hev1 hreach1 e₂ he₂ hodd2 hp21 hp12 ⟨hr12, hr21⟩ ↦ ?_⟩
  · rw [List.countP_eq_length_filter]
    have hfilt : l.filter (fun e ↦ decide (e.src = v)) = [G.edges[σ v]] := by
      have hnd : (l.filter fun e ↦ decide (e.src = v)).Nodup := hnodup.filter _
      have hmem_iff : ∀ e, e ∈ l.filter (fun e ↦ decide (e.src = v)) ↔ e = G.edges[σ v] := by
        intro e
        simp only [List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hel, rfl⟩
          exact (honly_l e (List.mem_toFinset.mpr hel)).2
        · rintro rfl
          exact ⟨List.mem_toFinset.mp (hmem_l v hv ho), hσ.1 v hv ho⟩
      cases hf : l.filter (fun e ↦ decide (e.src = v)) with
      | nil =>
        have := (hmem_iff (G.edges[σ v])).mpr rfl
        rw [hf] at this; simp at this
      | cons a as =>
        have ha : a = G.edges[σ v] := (hmem_iff a).mp (by rw [hf]; simp)
        subst ha
        have has : as = [] := by
          cases as with
          | nil => rfl
          | cons b bs =>
            have hb : b = G.edges[σ v] := (hmem_iff b).mp (by rw [hf]; simp)
            rw [hf, List.nodup_cons] at hnd
            exact absurd (hb ▸ List.mem_cons_self) hnd.1
        rw [has]
    rw [hfilt]; rfl
  · let E_sub := E_S.filter fun e ↦ decide (e.prio1 ≤ e₁.prio1) && decide (e.prio2 ≤ e₂.prio2)
    have hEsub_bdd : ∀ e ∈ E_sub, e.src < n ∧ e.dst < n := fun e he ↦
      hE_bdd e (List.mem_filter.mp he).1
    rw [mem_edgeSearch_iff hE_bdd hwf.1] at hreach1
    rw [edgeReach_eq_true_iff hEsub_bdd (hE_bdd e₁ he₁).2] at hr12
    rw [edgeReach_eq_true_iff hEsub_bdd (hE_bdd e₂ he₂).2] at hr21
    obtain ⟨p₀, hp₀E, hp₀src, hp₀last⟩ := exists_edgeList_of_reflTransGen hreach1
    obtain ⟨p₁, hp₁E, hp₁src, hp₁last⟩ := exists_edgeList_of_reflTransGen hr12
    obtain ⟨p₂, hp₂E, hp₂src, hp₂last⟩ := exists_edgeList_of_reflTransGen hr21
    have hidx : ∀ e ∈ E_S, ∃ i : Fin G.edges.length, G.edges[i] = e ∧
        (G.owner.getD e.src false = true → i = σ e.src) := by
      intro e he
      rcases (hES_mem e).mp he with ⟨heG, hoF | hel⟩
      · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp heG
        exact ⟨⟨i, hi⟩, heq, fun hoT ↦ by rw [hoF] at hoT; cases hoT⟩
      · obtain ⟨_, heσ⟩ := honly_l e (List.mem_toFinset.mpr hel)
        exact ⟨σ e.src, heσ.symm, fun _ ↦ rfl⟩
    let cyc : List TwoDimEdge := e₁ :: p₁ ++ e₂ :: p₂
    have hcyc_pos : 0 < cyc.length := by simp [cyc]
    have hcyc_sub : ∀ e ∈ cyc, e ∈ E_S ∧ e.prio1 ≤ e₁.prio1 ∧ e.prio2 ≤ e₂.prio2 := by
      intro e he
      simp only [cyc, List.mem_append, List.mem_cons] at he
      rcases he with (rfl | h1) | (rfl | h2)
      · exact ⟨he₁, le_rfl, hp12⟩
      · have hf := List.mem_filter.mp (hp₁E e h1)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
        exact ⟨hf.1, hf.2.1, hf.2.2⟩
      · exact ⟨he₂, hp21, le_rfl⟩
      · have hf := List.mem_filter.mp (hp₂E e h2)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
        exact ⟨hf.1, hf.2.1, hf.2.2⟩
    let rawEdge : ℕ → TwoDimEdge := fun k ↦
      if hk : k < p₀.length then p₀[k]
      else cyc[(k - p₀.length) % cyc.length]'(Nat.mod_lt _ hcyc_pos)
    have hraw_ES : ∀ k, rawEdge k ∈ E_S := fun k ↦ by
      dsimp only [rawEdge]
      split_ifs with hk
      · exact hp₀E _ (List.getElem_mem hk)
      · exact (hcyc_sub _ (List.getElem_mem _)).1
    let ρ : ℕ → Fin G.edges.length := fun k ↦ (hidx (rawEdge k) (hraw_ES k)).choose
    have hρ_eq : ∀ k, G.edges[ρ k] = rawEdge k := fun k ↦
      (hidx (rawEdge k) (hraw_ES k)).choose_spec.1
    have hρ_fol : ∀ k, G.owner.getD (G.edges[ρ k]).src false = true →
        ρ k = σ (G.edges[ρ k]).src := fun k ho ↦ by
      rw [hρ_eq k] at ho ⊢
      exact (hidx (rawEdge k) (hraw_ES k)).choose_spec.2 ho
    have hcyc_congr : ∀ {a b : ℕ} (ha : a < cyc.length) (hb : b < cyc.length),
        a = b → cyc[a]'ha = cyc[b]'hb := by rintro a _ ha hb rfl; rfl
    have hcyc_chain : ∀ (j : ℕ) (hj : j < cyc.length),
        (cyc[(j + 1) % cyc.length]'(Nat.mod_lt _ hcyc_pos)).src = cyc[j].dst := by
      intro j hj
      have hlen_c : cyc.length = 1 + p₁.length + 1 + p₂.length := by
        simp [cyc]; omega
      have hget_cyc : ∀ (i : ℕ) (hi : i < cyc.length),
          cyc[i] =
            if h0 : i = 0 then e₁
            else if h1 : i - 1 < p₁.length then p₁[i - 1]
            else if h2 : i = 1 + p₁.length then e₂
            else p₂[i - (2 + p₁.length)]'(by omega) := by
        intro i hi
        cases i with
        | zero => rfl
        | succ m =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel]
          have h1' : cyc[m + 1] = (p₁ ++ e₂ :: p₂)[m]'(by simp [cyc] at hi ⊢; omega) := rfl
          rw [h1']
          by_cases hm : m < p₁.length
          · rw [dite_eq_left hm, List.getElem_append_left hm]
          · rw [dite_eq_right hm, List.getElem_append_right (by omega)]
            by_cases hm2 : m + 1 = 1 + p₁.length
            · rw [dite_eq_left hm2]
              have hsub : m - p₁.length = 0 := by omega
              simp only [hsub, List.getElem_cons_zero]
            · rw [dite_eq_right hm2]
              have hsub : m - p₁.length = (m + 1 - (2 + p₁.length)) + 1 := by omega
              simp only [hsub, List.getElem_cons_succ]
      by_cases hj0 : j = 0
      · subst hj0
        change (cyc[(0 + 1) % cyc.length]'(Nat.mod_lt _ hcyc_pos)).src = e₁.dst
        rw [hcyc_congr (Nat.mod_lt _ hcyc_pos) (by omega) (Nat.mod_eq_of_lt (by omega)),
          hget_cyc 1 (by omega)]
        by_cases hp1 : 0 < p₁.length
        · simp only [Nat.one_ne_zero, ↓reduceDIte, Nat.sub_self, hp1]
          exact hp₁src 0 hp1
        · simp only [Nat.one_ne_zero, ↓reduceDIte, Nat.sub_self]
          rw [dite_eq_right hp1, dite_eq_left (by omega)]
          have hp1_nil : p₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hp1_nil] at hp₁last
          exact hp₁last.symm
      · by_cases hj1 : j < 1 + p₁.length
        · rw [hcyc_congr (Nat.mod_lt _ hcyc_pos) (by omega) (Nat.mod_eq_of_lt (by omega)),
            hget_cyc j hj, hget_cyc (j + 1) (by omega)]
          simp only [hj0, ↓reduceDIte, show j - 1 < p₁.length by omega,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
          by_cases hlast1 : j < p₁.length
          · rw [dite_eq_left hlast1]
            obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
            exact hp₁src (m + 1) hlast1
          · rw [dite_eq_right hlast1, dite_eq_left (by omega)]
            have hjeq : p₁.length = j := by omega
            have hp₁_ne : p₁ ≠ [] := by intro hemp; rw [hemp] at hjeq; simp at hjeq; omega
            have hgl : p₁.getLast? = some (p₁[j - 1]'(by omega)) := by
              rw [List.getLast?_eq_some_getLast hp₁_ne, List.getLast_eq_getElem]
              congr 1; congr 1; omega
            rw [hgl] at hp₁last
            exact hp₁last.symm
        · by_cases hj2 : j = 1 + p₁.length
          · rw [hget_cyc j hj, dite_eq_right hj0, dite_eq_right (by omega), dite_eq_left hj2]
            by_cases hp2 : 0 < p₂.length
            · rw [hcyc_congr (Nat.mod_lt _ hcyc_pos) (by omega) (Nat.mod_eq_of_lt (by omega)),
                hget_cyc (j + 1) (by omega)]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                Nat.add_sub_cancel, show ¬ j < p₁.length by omega,
                show j + 1 ≠ 1 + p₁.length by omega,
                show j + 1 - (2 + p₁.length) = 0 by omega]
              exact hp₂src 0 hp2
            · have hmod : (j + 1) % cyc.length = 0 := by
                rw [show j + 1 = cyc.length by omega, Nat.mod_self]
              rw [hcyc_congr (Nat.mod_lt _ hcyc_pos) hcyc_pos hmod]
              have hp2_nil : p₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
              rw [hp2_nil] at hp₂last
              exact hp₂last.symm
          · rw [hget_cyc j hj]
            simp only [hj0, ↓reduceDIte, show ¬ j - 1 < p₁.length by omega, hj2]
            by_cases hlast2 : j + 1 < cyc.length
            · rw [hcyc_congr (Nat.mod_lt _ hcyc_pos) hlast2 (Nat.mod_eq_of_lt hlast2),
                hget_cyc (j + 1) hlast2]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                Nat.add_sub_cancel, show ¬ j < p₁.length by omega,
                show j + 1 ≠ 1 + p₁.length by omega]
              have hsub : j + 1 - (2 + p₁.length) = (j - (2 + p₁.length)) + 1 := by omega
              rw [show p₂[j + 1 - (2 + p₁.length)]'(by omega) =
                  p₂[(j - (2 + p₁.length)) + 1]'(by omega) by
                have hc : ∀ {a b : ℕ} (ha : a < p₂.length) (hb : b < p₂.length),
                    a = b → p₂[a]'ha = p₂[b]'hb := by rintro a _ ha hb rfl; rfl
                exact hc _ _ hsub]
              exact hp₂src ((j - (2 + p₁.length)) + 1) (by omega)
            · have hmod : (j + 1) % cyc.length = 0 := by
                rw [show j + 1 = cyc.length by omega, Nat.mod_self]
              rw [hcyc_congr (Nat.mod_lt _ hcyc_pos) hcyc_pos hmod]
              have hp₂_ne : p₂ ≠ [] := by intro hemp; rw [hemp] at hlen_c; simp at hlen_c; omega
              have hgl : p₂.getLast? = some (p₂[j - (2 + p₁.length)]'(by omega)) := by
                rw [List.getLast?_eq_some_getLast hp₂_ne, List.getLast_eq_getElem]
                congr 1; congr 1; omega
              rw [hgl] at hp₂last
              exact hp₂last.symm
    have hplay : G.IsPlay ρ := by
      refine ⟨?_, fun k ↦ ?_⟩
      · rw [hρ_eq 0]; dsimp only [rawEdge]
        split_ifs with h0
        · exact hp₀src 0 h0
        · rw [hcyc_congr (Nat.mod_lt _ hcyc_pos) hcyc_pos (by simp)]
          have hp0_nil : p₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hp0_nil] at hp₀last
          exact hp₀last.symm
      · rw [hρ_eq (k + 1), hρ_eq k]; dsimp only [rawEdge]
        by_cases hk1 : k + 1 < p₀.length
        · rw [dite_eq_left hk1, dite_eq_left (by omega)]
          exact hp₀src (k + 1) hk1
        · by_cases hk : k < p₀.length
          · rw [dite_eq_right hk1, dite_eq_left hk]
            have hkeq : p₀.length = k + 1 := by omega
            rw [hcyc_congr (Nat.mod_lt _ hcyc_pos) hcyc_pos (by simp [hkeq])]
            have hgl : p₀.getLast? = some (p₀[k]'hk) := by
              rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_eq_add_one hkeq),
                List.getLast_eq_getElem]
              simp [hkeq]
            rw [hgl] at hp₀last
            exact hp₀last.symm
          · rw [dite_eq_right hk1, dite_eq_right hk]
            have hmod : (k + 1 - p₀.length) % cyc.length =
                ((k - p₀.length) % cyc.length + 1) % cyc.length := by
              rw [show k + 1 - p₀.length = (k - p₀.length) + 1 by omega,
                Nat.add_mod (k - p₀.length) 1 cyc.length,
                Nat.add_mod ((k - p₀.length) % cyc.length) 1 cyc.length, Nat.mod_mod]
            rw [hcyc_congr (Nat.mod_lt _ hcyc_pos) (Nat.mod_lt _ hcyc_pos) hmod]
            exact hcyc_chain ((k - p₀.length) % cyc.length) (Nat.mod_lt _ hcyc_pos)
    have hsat1 : SatisfiesParity fun k ↦ (G.edges[ρ k]).prio1 := by
      refine ⟨e₁.prio1, hev1, ?_, ?_⟩
      · rw [frequently_atTop]
        intro K
        refine ⟨p₀.length + K * cyc.length, by nlinarith [hcyc_pos], ?_⟩
        dsimp only
        rw [hρ_eq]; dsimp only [rawEdge]; rw [dite_eq_right (by omega)]
        rw [hcyc_congr (Nat.mod_lt _ hcyc_pos) hcyc_pos (by simp [Nat.mul_mod_left])]
        rfl
      · rw [eventually_atTop]
        refine ⟨p₀.length, fun k hk ↦ ?_⟩
        dsimp only; rw [hρ_eq]; dsimp only [rawEdge]; rw [dite_eq_right (by omega)]
        exact (hcyc_sub _ (List.getElem_mem _)).2.1
    have hsat2 := hσ.2 ρ hplay hρ_fol hsat1
    have hfreq2 : ∃ᶠ k in atTop, (G.edges[ρ k]).prio2 = e₂.prio2 := by
      rw [frequently_atTop]
      intro K
      refine ⟨p₀.length + K * cyc.length + (1 + p₁.length), by nlinarith [hcyc_pos], ?_⟩
      rw [hρ_eq]; dsimp only [rawEdge]; rw [dite_eq_right (by omega)]
      have hidx2 : (p₀.length + K * cyc.length + (1 + p₁.length) - p₀.length) % cyc.length =
          1 + p₁.length := by
        have hsub : p₀.length + K * cyc.length + (1 + p₁.length) - p₀.length =
            (1 + p₁.length) + cyc.length * K := by
          rw [Nat.add_assoc p₀.length, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm]
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simp [cyc]; omega)]
      rw [hcyc_congr (Nat.mod_lt _ hcyc_pos) (by simp [cyc]; omega) hidx2]
      have h1' : cyc[1 + p₁.length]'(by simp [cyc]; omega) =
          (p₁ ++ e₂ :: p₂)[p₁.length]'(by simp) :=
        hcyc_congr (a := 1 + p₁.length) (b := p₁.length + 1)
          (by simp [cyc]; omega) (by simp [cyc]) (by omega)
      rw [h1', List.getElem_append_right le_rfl]
      simp
    have hbdd2 : ∀ᶠ k in atTop, (G.edges[ρ k]).prio2 ≤ e₂.prio2 := by
      rw [eventually_atTop]
      refine ⟨p₀.length, fun k hk ↦ ?_⟩
      rw [hρ_eq]
      dsimp only [rawEdge]
      rw [dite_eq_right (by omega)]
      exact (hcyc_sub _ (List.getElem_mem _)).2.2
    obtain ⟨m, hm_ev, hmf, hmb⟩ := hsat2
    have hmeq : m = e₂.prio2 := eq_of_max_infOcc hmf hmb hfreq2 hbdd2
    rw [hmeq] at hm_ev
    exact (Nat.not_even_iff_odd.mpr hodd2) hm_ev

/-- Correctness of `checkTwoDimStrat` on duplicate-free subsets `l` of `G.edges`. -/
theorem checkTwoDimStrat_iff (G : TwoDimParityGame) (l : List TwoDimEdge)
    (hnodup : l.Nodup) (hsub : ∀ e ∈ l, e ∈ G.edges) :
    checkTwoDimStrat (G, l) = true ↔
      G.WellFormed ∧
        ∃ σ : ℕ → Fin G.edges.length, G.IsPositionalWinningEveStrategy σ ∧
          (∀ v < G.owner.length, G.owner.getD v false = true → G.edges[σ v] ∈ l.toFinset) ∧
          (∀ e ∈ l.toFinset, G.owner.getD e.src false = true ∧ e = G.edges[σ e.src]) :=
  ⟨checkTwoDimStrat_mp G l hsub, checkTwoDimStrat_mpr G l hnodup⟩

/-- **2-D Parity Games lie in `NP` (§2.5, Chatterjee–Henzinger–Piterman 2007):**
Deciding whether Eve wins a well-formed 2-D parity game is in `NP`. -/
theorem twoDimParityGameWin_mem_NP :
    TwoDimParityGameWin ∈ NP encTwoDimParityGame := by
  have hset : TwoDimParityGameWin =
      { G | ∃ S : Finset TwoDimEdge, (∀ e ∈ S, e ∈ G.edges) ∧
          G.WellFormed ∧
          ∃ σ : ℕ → Fin G.edges.length, G.IsPositionalWinningEveStrategy σ ∧
            (∀ v < G.owner.length, G.owner.getD v false = true → G.edges[σ v] ∈ S) ∧
            (∀ e ∈ S, G.owner.getD e.src false = true ∧ e = G.edges[σ e.src]) } := by
    ext G
    simp only [mem_twoDimParityGameWin_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hwf, heve⟩
      obtain ⟨σ, hσ⟩ := (G.eveWins_iff_exists_positional hwf).mp heve
      let S : Finset TwoDimEdge :=
        ((Finset.range G.owner.length).filter fun v ↦ G.owner.getD v false = true).image
          fun v ↦ G.edges[σ v]
      refine ⟨S, ?_, hwf, σ, hσ, ?_, ?_⟩
      · intro e he
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
        exact List.getElem_mem (σ v).2
      · intro v hv ho
        exact Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, ho⟩, rfl⟩
      · intro e he
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hvlt, hvo⟩ := Finset.mem_filter.mp hv
        have hsrc : (G.edges[σ v]).src = v := hσ.1 v (Finset.mem_range.mp hvlt) hvo
        exact ⟨hsrc.symm ▸ hvo,
          congrArg (fun u ↦ G.edges[σ u]) hsrc.symm⟩
    · rintro ⟨_, _, hwf, σ, hσ, _, _⟩
      exact ⟨hwf, (G.eveWins_iff_exists_positional hwf).mpr ⟨σ, hσ⟩⟩
  rw [hset]
  exact mem_NP_of_subsetWitness
    (computableInPolyTime_twoDimParityGame_edges ComputableInPolyTime.id')
    computableInPolyTime_checkTwoDimStrat
    checkTwoDimStrat_iff

end Papers.arxiv_2310_13498
