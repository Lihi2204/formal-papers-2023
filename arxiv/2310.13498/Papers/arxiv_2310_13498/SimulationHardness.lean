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
public import Papers.arxiv_2310_13498.SimulationGadget
public import Papers.arxiv_2310_13498.SimulationNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Papers.arxiv_2310_13498.TwoDimParityDeterminacy

/-!
# NP-Completeness of Parity Automaton Simulation (§3)

Formalizes the main correctness and complexity theorems of Section 3 (`main.tex:385–407`) of Keya
Prakash, *"Checking History-Determinism is NP-hard for Parity Automata"* (`arXiv:2310.13498`):
`Simulates (buildH G) (buildD G) ↔ G.EveWins`, polynomial-time computability of `buildD` and
`buildH`, and Theorem `thm:Sim-is-NP-hard` (`NPComplete encSimInstance Simulation`).

## Main results

* `Papers.arxiv_2310_13498.simulates_buildH_buildD_of_eveWins`,
  `Papers.arxiv_2310_13498.eveWins_of_simulates_buildH_buildD`,
  `Papers.arxiv_2310_13498.simulates_buildH_buildD_iff_eveWins`:
  `Simulates (buildH G) (buildD G) ↔ G.EveWins`.
* `Papers.arxiv_2310_13498.computableInPolyTime_buildD`,
  `Papers.arxiv_2310_13498.computableInPolyTime_buildH`: polynomial-time computability.
* `Papers.arxiv_2310_13498.goodTwoDimParityGameWin_polyTimeReducible_simulation`:
  polynomial-time reduction from `GoodTwoDimParityGameWin` to `Simulation`.
* `Papers.arxiv_2310_13498.simulation_npHard`, `Papers.arxiv_2310_13498.simulation_npComplete`:
  Theorem `thm:Sim-is-NP-hard` (`NPComplete encSimInstance Simulation`).
-/

public section

namespace Papers.arxiv_2310_13498

open Filter Turing.MultiTapeTM Cslib.Complexity Cslib

private theorem getElem_fin_congr_sh {α : Type*} {l : List α} {i j : Fin l.length} (h : i = j) :
    l[i] = l[j] := by subst h; rfl

private def liftHistGen {α β : Type*} (mkA : α → β) (mkE : α → List β) : List α → List β
  | [] => []
  | [i] => [mkA i]
  | i :: j :: rest => mkA i :: mkE j ++ liftHistGen mkA mkE rest

private theorem liftHistGen_append {α β : Type*} (mkA : α → β) (mkE : α → List β)
    (p : List α) (hp : p.length % 2 = 0) (q : List α) :
    liftHistGen mkA mkE (p ++ q) = liftHistGen mkA mkE p ++ liftHistGen mkA mkE q := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton a => simp at hp
  | cons_cons a b rest ih =>
    simp only [List.cons_append, liftHistGen, List.append_assoc]
    have hrest : rest.length % 2 = 0 := by simp at hp; omega
    rw [ih hrest]

/-- Forward direction (§3): if Eve wins `G`, then `buildH G` simulates `buildD G`. -/
theorem simulates_buildH_buildD_of_eveWins {G : TwoDimParityGame} (hG : G.WellFormed)
    (heve : G.EveWins) : Simulates (buildH G) (buildD G) := by
  classical
  set n := G.owner.length
  set m := G.edges.length
  obtain ⟨σG, hσGv, hσGw⟩ := (G.eveWins_iff_exists_positional hG).mp heve
  have hex_dollar : ∀ v < n, G.owner.getD v false = true →
      ∃ idx : Fin (buildH G).trans.length,
        (buildH G).trans[idx] =
          { src := 2 * n + v, sym := m, dst := 3 * n + (σG v).1, prio := 0 } := fun v hv ho ↦ by
    have hsrc := hσGv v hv ho
    have hm : { src := 2 * n + v, sym := m, dst := 3 * n + (σG v).1, prio := 0 : Transition } ∈
        (buildH G).trans := by
      rw [buildH_mem_trans_iff]
      right; right; left
      exact ⟨σG v, hsrc.symm ▸ ho, by rw [hsrc]⟩
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hm
    exact ⟨⟨k, hk⟩, heq⟩
  -- Define Eve's positional simulation strategy `σ`:
  -- sync with `D` whenever already in `D`'s copy; choose `σG v` on `$` from `v_H`;
  -- take the unique deterministic step everywhere else.
  let σ : SimStrategy (buildH G) (buildD G) := fun hist a sD ↦
    let qD := (buildD G).stepsState (hist.map fun r ↦ r.2.1)
    let qH := (buildH G).stepsState (hist.map fun r ↦ r.2.2)
    if _ : qH = qD ∧ ∀ x, qD = some x → x < 2 * n then
      embedDToH G sD
    else if h : ∃ v < n, G.owner.getD v false = true ∧ qH = some (2 * n + v) ∧ a.1 = m then
      .trans (hex_dollar h.choose h.choose_spec.1 h.choose_spec.2.1).choose
    else
      (ParityAutomaton.Step.exists_validFrom (buildH G) qH a.1).choose
  refine ⟨rfl, σ, ?_, ?_⟩
  · intro hist a sD hvalD
    dsimp only [σ]
    split_ifs with h1 h2
    · rw [h1.1, embedDToH_validFrom_iff h1.2]
      exact hvalD
    · have hspec := (hex_dollar h2.choose h2.choose_spec.1 h2.choose_spec.2.1).choose_spec
      exact ⟨by simp only [hspec]; exact h2.choose_spec.2.2.1,
        by simp only [hspec]; exact h2.choose_spec.2.2.2.symm⟩
    · exact (ParityAutomaton.Step.exists_validFrom (buildH G) _ a.1).choose_spec
  · intro w ρD ρH hplay hfol hparD
    let stD : ℕ → Option ℕ := fun t ↦ match t with | 0 => some G.init | k + 1 => (ρD k).dst
    let stH : ℕ → Option ℕ := fun t ↦
      match t with | 0 => some (2 * n + G.init) | k + 1 => (ρH k).dst
    have hstepsD : ∀ t, (buildD G).stepsState
        ((List.ofFn fun i : Fin t ↦ (w i.1, ρD i.1, ρH i.1)).map fun r ↦ r.2.1) = stD t :=
      fun t ↦ by
      cases t with
      | zero => rfl
      | succ k =>
        rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
          ParityAutomaton.stepsState_append_singleton]
        rfl
    have hstepsH : ∀ t, (buildH G).stepsState
        ((List.ofFn fun i : Fin t ↦ (w i.1, ρD i.1, ρH i.1)).map fun r ↦ r.2.2) = stH t :=
      fun t ↦ by
      cases t with
      | zero => rfl
      | succ k =>
        rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
          ParityAutomaton.stepsState_append_singleton]
        rfl
    have hvalD : ∀ t, (ρD t).ValidFrom (stD t) (w t).1 := fun t ↦ by
      cases t with
      | zero => exact hplay.1.1
      | succ k => exact hplay.1.2 k
    have hvalH : ∀ t, (ρH t).ValidFrom (stH t) (w t).1 := fun t ↦ by
      cases t with
      | zero => exact hplay.2.1
      | succ k => exact hplay.2.2 k
    have hD_bdd : ∀ s : (buildD G).Step, ∀ x, s.dst = some x → x < 2 * n := fun s x hx ↦ by
      cases s with
      | sink => simp at hx
      | trans i =>
        exact (Option.some.inj hx) ▸
          ((buildD_wellFormed hG).2.2.2.2.1 _ (List.getElem_mem i.2)).2.2.1
    -- Define `Synced t` and `Honest t`.
    let Synced : ℕ → Prop := fun t ↦ stH t = stD t ∧ ∀ x, stD t = some x → x < 2 * n
    let Honest : ℕ → Prop := fun t ↦
      (t % 3 = 0 → ∃ u < n, G.owner.getD u false = false ∧
        stD t = some u ∧ stH t = some (2 * n + u)) ∧
      (t % 3 = 1 → ∃ v < n, G.owner.getD v false = true ∧
        stD t = some (n + v) ∧ stH t = some (2 * n + v)) ∧
      (t % 3 = 2 → ∃ v < n, G.owner.getD v false = true ∧
        stD t = some v ∧ stH t = some (3 * n + (σG v).1))
    have hsync_step : ∀ t, Synced t → Synced (t + 1) ∧ (ρH t).prio = (ρD t).prio := by
      intro t hsync
      have hρt : ρH t = embedDToH G (ρD t) := by
        have hf := hfol t
        simp only [σ, hstepsD t, hstepsH t] at hf
        dsimp only [Synced] at hsync
        rwa [dite_eq_left hsync] at hf
      refine ⟨⟨by simp [stH, stD, hρt, embedDToH_dst], fun x hx ↦ hD_bdd (ρD t) x hx⟩,
        by rw [hρt, embedDToH_prio]⟩
    have hinv : ∀ t, Synced t ∨ Honest t := by
      intro t
      induction t with
      | zero =>
        right
        refine ⟨fun _ ↦ ⟨G.init, hG.1, ?_, rfl, rfl⟩, fun h ↦ by omega, fun h ↦ by omega⟩
        have h0 := hG.2.1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1, Option.getD_some] at h0 ⊢
        exact h0
      | succ t ih =>
        rcases ih with hsync | hhon
        · exact Or.inl (hsync_step t hsync).1
        · have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
          rcases hmod with ht0 | ht1 | ht2
          · obtain ⟨u, hu, ho, hD_eq, hH_eq⟩ := hhon.1 ht0
            have hDstep := buildD_step_from_vert hu (hD_eq ▸ hvalD t)
            have hHstep := buildH_step_from_adam_unique hG hu ho (hH_eq ▸ hvalH t)
            rcases hDstep with ⟨i, ha, hsrc, hdstD, _⟩ | ⟨hsD, hnoD⟩
            · rcases hHstep with ⟨i', ha', _, hdstH, _⟩ | ⟨_, hnoH⟩
              · have hii' : i = i' := Fin.ext (ha.symm.trans ha')
                subst hii'
                right
                have he := hG.2.2.1 (G.edges[i]) (List.getElem_mem i.2)
                have hodst : G.owner.getD (G.edges[i]).dst false = true := by
                  have hne := he.2.2.1; rw [hsrc, ho] at hne
                  cases h : G.owner.getD (G.edges[i]).dst false <;> simp_all
                simp only [ho, Bool.false_eq_true, ↓reduceIte] at hdstD
                exact ⟨fun h ↦ by omega, fun _ ↦ ⟨(G.edges[i]).dst, he.2.1, hodst, hdstD, hdstH⟩,
                  fun h ↦ by omega⟩
              · exact absurd ⟨ha, hsrc⟩ (hnoH i)
            · rcases hHstep with ⟨i', ha', hsrc', _, _⟩ | ⟨hsH, _⟩
              · exact absurd ⟨ha', hsrc'⟩ (hnoD i')
              · left
                exact ⟨by simp [stH, stD, hsH, hsD], fun x hx ↦ by simp [stD, hsD] at hx⟩
          · obtain ⟨v, hv, ho, hD_eq, hH_eq⟩ := hhon.2.1 ht1
            have hDstep := buildD_step_from_dollar hG hv ho (hD_eq ▸ hvalD t)
            have hHstep := buildH_step_from_eve_dollar hG hv ho (hH_eq ▸ hvalH t)
            rcases hDstep with ⟨ha, hdstD, _⟩ | ⟨hsD, hne⟩
            · -- Check `σ` chooses `hex_dollar v` on `$`.
              have hnsync : ¬ (stH t = stD t ∧ ∀ x, stD t = some x → x < 2 * n) := by
                rintro ⟨heq, _⟩; rw [hH_eq, hD_eq] at heq
                have := Option.some.inj heq; omega
              have hex_cond : ∃ v' < n, G.owner.getD v' false = true ∧
                  stH t = some (2 * n + v') ∧ (w t).1 = m := ⟨v, hv, ho, hH_eq, ha⟩
              have hv_eq : hex_cond.choose = v := by
                set c := hex_cond.choose
                have hc : stH t = some (2 * n + c) := hex_cond.choose_spec.2.2.1
                rw [hH_eq] at hc
                have := Option.some.inj hc; omega
              have hf := hfol t
              simp only [σ, hstepsD t, hstepsH t] at hf
              rw [dite_eq_right hnsync, dite_eq_left hex_cond] at hf
              have hspec := (hex_dollar hex_cond.choose hex_cond.choose_spec.1
                hex_cond.choose_spec.2.1).choose_spec
              have hdstH : (ρH t).dst = some (3 * n + (σG v).1) := by
                rw [hf, ParityAutomaton.Step.dst_trans, hspec, hv_eq]
              right
              exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨v, hv, ho, hdstD, hdstH⟩⟩
            · rcases hHstep with ⟨ha, _⟩ | ⟨hsH, _⟩
              · exact absurd ha hne
              · left
                exact ⟨by simp [stH, stD, hsH, hsD], fun x hx ↦ by simp [stD, hsD] at hx⟩
          · obtain ⟨v, hv, ho, hD_eq, hH_eq⟩ := hhon.2.2 ht2
            have hsrc_σ : (G.edges[σG v]).src = v := hσGv v hv ho
            have hDstep := buildD_step_from_vert hv (hD_eq ▸ hvalD t)
            have hHstep := buildH_step_from_choice_unique hG (hsrc_σ.symm ▸ ho) (hH_eq ▸ hvalH t)
            rcases hDstep with ⟨j, ha, hsrc, hdstD, _⟩ | ⟨hsD, hnoD⟩
            · simp only [ho, ↓reduceIte] at hdstD
              rcases hHstep with ⟨ha', hdstH, _⟩ | ⟨j', ha', hne, _, hdstH, _⟩ | ⟨_, hnoH⟩
              · have hj : j = σG v := Fin.ext (ha.symm.trans ha')
                subst hj
                right
                have he := hG.2.2.1 (G.edges[σG v]) (List.getElem_mem (σG v).2)
                have hodst : G.owner.getD (G.edges[σG v]).dst false = false := by
                  have hneq := he.2.2.1; rw [hsrc_σ, ho] at hneq
                  cases h : G.owner.getD (G.edges[σG v]).dst false <;> simp_all
                exact ⟨fun _ ↦ ⟨(G.edges[σG v]).dst, he.2.1, hodst, hdstD, hdstH⟩,
                  fun h ↦ by omega, fun h ↦ by omega⟩
              · have hjj' : j = j' := Fin.ext (ha.symm.trans ha')
                subst hjj'
                left
                exact ⟨by simp [stH, stD, hdstH, hdstD], fun x hx ↦ hD_bdd (ρD t) x hx⟩
              · exact absurd ⟨ha, hsrc.trans hsrc_σ.symm⟩ (hnoH j)
            · rcases hHstep with ⟨ha', _, _⟩ | ⟨j', ha', _, hsrc', _, _⟩ | ⟨hsH, _⟩
              · exact absurd ⟨ha', hsrc_σ⟩ (hnoD (σG v))
              · exact absurd ⟨ha', hsrc'.trans hsrc_σ⟩ (hnoD j')
              · left
                exact ⟨by simp [stH, stD, hsH, hsD], fun x hx ↦ by simp [stD, hsD] at hx⟩
    by_cases hsync_ex : ∃ K, Synced K
    · obtain ⟨K, hK⟩ := hsync_ex
      have hsync_ge : ∀ t ≥ K, Synced t ∧ (ρH t).prio = (ρD t).prio := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact ⟨hK, (hsync_step K hK).2⟩
        | succ t _ ih => exact ⟨(hsync_step t ih.1).1, (hsync_step (t + 1) (hsync_step t ih.1).1).2⟩
      have hev : ∀ᶠ t in atTop, (ρH t).prio = (ρD t).prio :=
        eventually_atTop.mpr ⟨K, fun t ht ↦ (hsync_ge t ht).2⟩
      exact (satisfiesParity_of_eventually_eq hev).mpr hparD
    · -- Honest play forever: extract the corresponding play `ρ` in `G` following `σG`.
      have hhon_all : ∀ t, Honest t := fun t ↦ (hinv t).resolve_left fun h ↦ hsync_ex ⟨t, h⟩
      have hstep0 : ∀ k, ∃ i : Fin m, (w (3 * k)).1 = i.1 ∧
          stD (3 * k) = some (G.edges[i]).src ∧
          G.owner.getD (G.edges[i]).src false = false ∧
          stD (3 * k + 1) = some (n + (G.edges[i]).dst) ∧
          (ρD (3 * k)).prio = (G.edges[i]).prio1 ∧
          (ρH (3 * k)).prio = (G.edges[i]).prio2 := fun k ↦ by
        obtain ⟨u, hu, ho, hD_eq, hH_eq⟩ := (hhon_all (3 * k)).1 (by omega)
        have hDstep := buildD_step_from_vert hu (hD_eq ▸ hvalD (3 * k))
        have hHstep := buildH_step_from_adam_unique hG hu ho (hH_eq ▸ hvalH (3 * k))
        rcases hDstep with ⟨i, ha, hsrc, hdstD, hp1⟩ | ⟨hsD, _⟩
        · rcases hHstep with ⟨i', ha', _, _, hp2⟩ | ⟨_, hnoH⟩
          · have hii' : i = i' := Fin.ext (ha.symm.trans ha')
            subst hii'
            simp only [ho, Bool.false_eq_true, ↓reduceIte] at hdstD
            exact ⟨i, ha, hsrc.symm ▸ hD_eq, hsrc.symm ▸ ho, hdstD, hp1, hp2⟩
          · exact absurd ⟨ha, hsrc⟩ (hnoH i)
        · exfalso
          obtain ⟨v, _, _, hD1, _⟩ := (hhon_all (3 * k + 1)).2.1 (by omega)
          simp [stD, hsD] at hD1
      have hstep1 : ∀ k, (ρD (3 * k + 1)).prio = 0 ∧ (ρH (3 * k + 1)).prio = 0 ∧
          ∃ v < n, G.owner.getD v false = true ∧
            stD (3 * k + 1) = some (n + v) ∧ stD (3 * k + 2) = some v ∧
            stH (3 * k + 2) = some (3 * n + (σG v).1) := fun k ↦ by
        obtain ⟨v, hv, ho, hD_eq, hH_eq⟩ := (hhon_all (3 * k + 1)).2.1 (by omega)
        obtain ⟨v', _, _, hD2, hH2⟩ := (hhon_all (3 * k + 2)).2.2 (by omega)
        have hDstep := buildD_step_from_dollar hG hv ho (hD_eq ▸ hvalD (3 * k + 1))
        have hHstep := buildH_step_from_eve_dollar hG hv ho (hH_eq ▸ hvalH (3 * k + 1))
        rcases hDstep with ⟨ha, hdstD, hpD⟩ | ⟨hsD, _⟩
        · rcases hHstep with ⟨_, _, _, _, hpH⟩ | ⟨_, hne⟩
          · have hvv' : v' = v := Option.some.inj (hD2.symm.trans hdstD)
            subst hvv'
            exact ⟨hpD, hpH, v', hv, ho, hD_eq, hdstD, hH2⟩
          · exact absurd ha hne
        · exfalso; simp [stD, hsD] at hD2
      have hstep2 : ∀ k, ∃ v < n, G.owner.getD v false = true ∧
          stD (3 * k + 2) = some v ∧
          stD (3 * (k + 1)) = some (G.edges[σG v]).dst ∧
          (ρD (3 * k + 2)).prio = (G.edges[σG v]).prio1 ∧
          (ρH (3 * k + 2)).prio = (G.edges[σG v]).prio2 := fun k ↦ by
        obtain ⟨v, hv, ho, hD_eq, hH_eq⟩ := (hhon_all (3 * k + 2)).2.2 (by omega)
        have hsrc_σ : (G.edges[σG v]).src = v := hσGv v hv ho
        have hDstep := buildD_step_from_vert hv (hD_eq ▸ hvalD (3 * k + 2))
        have hHstep := buildH_step_from_choice_unique hG (hsrc_σ.symm ▸ ho)
          (hH_eq ▸ hvalH (3 * k + 2))
        rcases hDstep with ⟨j, ha, hsrc, hdstD, hp1⟩ | ⟨hsD, _⟩
        · simp only [ho, ↓reduceIte] at hdstD
          rcases hHstep with ⟨ha', _, hp2⟩ | ⟨j', _, _, _, hdstH, _⟩ | ⟨_, hnoH⟩
          · have hj : j = σG v := Fin.ext (ha.symm.trans ha')
            subst hj
            exact ⟨v, hv, ho, hD_eq, hdstD, hp1, hp2⟩
          · exfalso
            obtain ⟨u, _, _, _, hH3⟩ := (hhon_all (3 * (k + 1))).1 (by omega)
            have h3 : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
            rw [h3] at hH3
            have heq := Option.some.inj (hH3.symm.trans hdstH)
            have := (hG.2.2.1 (G.edges[j']) (List.getElem_mem j'.2)).2.1
            omega
          · exact absurd ⟨ha, hsrc.trans hsrc_σ.symm⟩ (hnoH j)
        · exfalso
          obtain ⟨u, _, _, hD3, _⟩ := (hhon_all (3 * (k + 1))).1 (by omega)
          have h3 : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
          rw [h3] at hD3; simp [stD, hsD] at hD3
      let ρ : ℕ → Fin m := fun t ↦
        if t % 2 = 0 then (hstep0 (t / 2)).choose
        else σG (hstep2 (t / 2)).choose
      have hρ_ev : ∀ k, ρ (2 * k) = (hstep0 k).choose := fun k ↦ by simp [ρ]
      have hρ_odd : ∀ k, ρ (2 * k + 1) = σG (hstep2 k).choose := fun k ↦ by
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp [ρ, h2]
      have hGplay : G.IsPlay ρ := by
        refine ⟨?_, fun t ↦ ?_⟩
        · rw [getElem_fin_congr_sh (hρ_ev 0)]
          exact (Option.some.inj (hstep0 0).choose_spec.2.1).symm
        · by_cases hev : t % 2 = 0
          · have ht : t = 2 * (t / 2) := by omega
            rw [getElem_fin_congr_sh (congrArg ρ (show t + 1 = 2 * (t / 2) + 1 by omega)),
              getElem_fin_congr_sh (congrArg ρ ht), getElem_fin_congr_sh (hρ_odd (t / 2)),
              getElem_fin_congr_sh (hρ_ev (t / 2))]
            obtain ⟨_, _, v, _, _, hD1, hD2, _⟩ := hstep1 (t / 2)
            have hv1 : (G.edges[(hstep0 (t / 2)).choose]).dst = v := by
              have := Option.some.inj ((hstep0 (t / 2)).choose_spec.2.2.2.1.symm.trans hD1); omega
            have hv2 : (hstep2 (t / 2)).choose = v :=
              Option.some.inj ((hstep2 (t / 2)).choose_spec.2.2.1.symm.trans hD2)
            rw [hσGv _ (hstep2 (t / 2)).choose_spec.1 (hstep2 (t / 2)).choose_spec.2.1, hv2, hv1]
          · have ht : t = 2 * (t / 2) + 1 := by omega
            rw [getElem_fin_congr_sh (congrArg ρ (show t + 1 = 2 * (t / 2 + 1) by omega)),
              getElem_fin_congr_sh (congrArg ρ ht), getElem_fin_congr_sh (hρ_ev (t / 2 + 1)),
              getElem_fin_congr_sh (hρ_odd (t / 2))]
            exact Option.some.inj
              ((hstep0 (t / 2 + 1)).choose_spec.2.1.symm.trans
                (hstep2 (t / 2)).choose_spec.2.2.2.1)
      have hGfol : ∀ t, G.owner.getD (G.edges[ρ t]).src false = true →
          ρ t = σG (G.edges[ρ t]).src := by
        intro t ho
        by_cases hev : t % 2 = 0
        · exfalso
          have ht : t = 2 * (t / 2) := by omega
          rw [getElem_fin_congr_sh ((congrArg ρ ht).trans (hρ_ev (t / 2)))] at ho
          have h0f := (hstep0 (t / 2)).choose_spec.2.2.1
          rw [h0f] at ho; exact Bool.false_ne_true ho
        · have ht : t = 2 * (t / 2) + 1 := by omega
          rw [getElem_fin_congr_sh ((congrArg ρ ht).trans (hρ_odd (t / 2))),
            hσGv _ (hstep2 (t / 2)).choose_spec.1 (hstep2 (t / 2)).choose_spec.2.1]
          exact (congrArg ρ ht).trans (hρ_odd (t / 2))
      have hsat1 : SatisfiesParity fun t ↦ (G.edges[ρ t]).prio1 := by
        refine (satisfiesParity_triples (d := G.maxPrio1)
          (fun t ↦ (hG.2.2.1 (G.edges[ρ t]) (List.getElem_mem (ρ t).2)).2.2.2.1)
          (fun k ↦ by rw [getElem_fin_congr_sh (hρ_ev k)]; exact (hstep0 k).choose_spec.2.2.2.2.1)
          (fun k ↦ (hstep1 k).1)
          (fun k ↦ by rw [getElem_fin_congr_sh (hρ_odd k)]
                      exact (hstep2 k).choose_spec.2.2.2.2.1)).mp hparD
      have hsat2 := hσGw ρ hGplay hGfol hsat1
      exact (satisfiesParity_triples (d := G.maxPrio2)
        (fun t ↦ (hG.2.2.1 (G.edges[ρ t]) (List.getElem_mem (ρ t).2)).2.2.2.2)
        (fun k ↦ by rw [getElem_fin_congr_sh (hρ_ev k)]; exact (hstep0 k).choose_spec.2.2.2.2.2)
        (fun k ↦ (hstep1 k).2.1)
        (fun k ↦ by rw [getElem_fin_congr_sh (hρ_odd k)]
                    exact (hstep2 k).choose_spec.2.2.2.2.2)).mpr hsat2

private theorem shDEdgeIdx_exists (G : TwoDimParityGame) (i : Fin G.edges.length) :
    ∃ idx : Fin (buildD G).trans.length,
      (buildD G).trans[idx] =
        if G.owner.getD (G.edges[i]).src false then
          { src := (G.edges[i]).src, sym := i.1, dst := (G.edges[i]).dst,
            prio := (G.edges[i]).prio1 }
        else
          { src := (G.edges[i]).src, sym := i.1, dst := G.owner.length + (G.edges[i]).dst,
            prio := (G.edges[i]).prio1 } := by
  obtain ⟨k, hk, heq⟩ := List.getElem_of_mem ((buildD_mem_trans_iff G _).mpr (Or.inl ⟨i, rfl⟩))
  exact ⟨⟨k, hk⟩, heq⟩

private noncomputable def shDEdgeIdx (G : TwoDimParityGame) (i : Fin G.edges.length) :
    Fin (buildD G).trans.length := (shDEdgeIdx_exists G i).choose

private theorem shDEdgeIdx_spec (G : TwoDimParityGame) (i : Fin G.edges.length) :
    (buildD G).trans[shDEdgeIdx G i] =
      if G.owner.getD (G.edges[i]).src false then
        { src := (G.edges[i]).src, sym := i.1, dst := (G.edges[i]).dst,
          prio := (G.edges[i]).prio1 }
      else
        { src := (G.edges[i]).src, sym := i.1, dst := G.owner.length + (G.edges[i]).dst,
          prio := (G.edges[i]).prio1 } := (shDEdgeIdx_exists G i).choose_spec

private theorem shDDollarIdx_exists (G : TwoDimParityGame) (v : ℕ) (hv : v < G.owner.length)
    (ho : G.owner.getD v false = true) :
    ∃ idx : Fin (buildD G).trans.length,
      (buildD G).trans[idx] =
        { src := G.owner.length + v, sym := G.edges.length, dst := v, prio := 0 } := by
  obtain ⟨k, hk, heq⟩ :=
    List.getElem_of_mem ((buildD_mem_trans_iff G _).mpr (Or.inr ⟨v, hv, ho, rfl⟩))
  exact ⟨⟨k, hk⟩, heq⟩

private noncomputable def shDDollarIdx (G : TwoDimParityGame) (v : ℕ) (hv : v < G.owner.length)
    (ho : G.owner.getD v false = true) : Fin (buildD G).trans.length :=
  (shDDollarIdx_exists G v hv ho).choose

private theorem shDDollarIdx_spec (G : TwoDimParityGame) (v : ℕ) (hv : v < G.owner.length)
    (ho : G.owner.getD v false = true) :
    (buildD G).trans[shDDollarIdx G v hv ho] =
      { src := G.owner.length + v, sym := G.edges.length, dst := v, prio := 0 } :=
  (shDDollarIdx_exists G v hv ho).choose_spec

private theorem shHAdamIdx_exists (G : TwoDimParityGame) (i : Fin G.edges.length)
    (ho : G.owner.getD (G.edges[i]).src false = false) :
    ∃ idx : Fin (buildH G).trans.length,
      (buildH G).trans[idx] =
        { src := 2 * G.owner.length + (G.edges[i]).src, sym := i.1,
          dst := 2 * G.owner.length + (G.edges[i]).dst, prio := (G.edges[i]).prio2 } := by
  obtain ⟨k, hk, heq⟩ :=
    List.getElem_of_mem ((buildH_mem_trans_iff G _).mpr (Or.inr (Or.inl ⟨i, ho, rfl⟩)))
  exact ⟨⟨k, hk⟩, heq⟩

private noncomputable def shHAdamIdx (G : TwoDimParityGame) (i : Fin G.edges.length)
    (ho : G.owner.getD (G.edges[i]).src false = false) : Fin (buildH G).trans.length :=
  (shHAdamIdx_exists G i ho).choose

private theorem shHAdamIdx_spec (G : TwoDimParityGame) (i : Fin G.edges.length)
    (ho : G.owner.getD (G.edges[i]).src false = false) :
    (buildH G).trans[shHAdamIdx G i ho] =
      { src := 2 * G.owner.length + (G.edges[i]).src, sym := i.1,
        dst := 2 * G.owner.length + (G.edges[i]).dst, prio := (G.edges[i]).prio2 } :=
  (shHAdamIdx_exists G i ho).choose_spec

private theorem shHDollarIdx_exists (G : TwoDimParityGame) (i : Fin G.edges.length)
    (ho : G.owner.getD (G.edges[i]).src false = true) :
    ∃ idx : Fin (buildH G).trans.length,
      (buildH G).trans[idx] =
        { src := 2 * G.owner.length + (G.edges[i]).src, sym := G.edges.length,
          dst := 3 * G.owner.length + i.1, prio := 0 } := by
  obtain ⟨k, hk, heq⟩ :=
    List.getElem_of_mem ((buildH_mem_trans_iff G _).mpr (Or.inr (Or.inr (Or.inl ⟨i, ho, rfl⟩))))
  exact ⟨⟨k, hk⟩, heq⟩

private noncomputable def shHDollarIdx (G : TwoDimParityGame) (i : Fin G.edges.length)
    (ho : G.owner.getD (G.edges[i]).src false = true) : Fin (buildH G).trans.length :=
  (shHDollarIdx_exists G i ho).choose

private theorem shHDollarIdx_spec (G : TwoDimParityGame) (i : Fin G.edges.length)
    (ho : G.owner.getD (G.edges[i]).src false = true) :
    (buildH G).trans[shHDollarIdx G i ho] =
      { src := 2 * G.owner.length + (G.edges[i]).src, sym := G.edges.length,
        dst := 3 * G.owner.length + i.1, prio := 0 } :=
  (shHDollarIdx_exists G i ho).choose_spec

private theorem shHHonestIdx_exists (G : TwoDimParityGame) (i : Fin G.edges.length)
    (ho : G.owner.getD (G.edges[i]).src false = true) :
    ∃ idx : Fin (buildH G).trans.length,
      (buildH G).trans[idx] =
        { src := 3 * G.owner.length + i.1, sym := i.1,
          dst := 2 * G.owner.length + (G.edges[i]).dst, prio := (G.edges[i]).prio2 } := by
  obtain ⟨k, hk, heq⟩ := List.getElem_of_mem
    ((buildH_mem_trans_iff G _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ho, rfl⟩)))))
  exact ⟨⟨k, hk⟩, heq⟩

private noncomputable def shHHonestIdx (G : TwoDimParityGame) (i : Fin G.edges.length)
    (ho : G.owner.getD (G.edges[i]).src false = true) : Fin (buildH G).trans.length :=
  (shHHonestIdx_exists G i ho).choose

private theorem shHHonestIdx_spec (G : TwoDimParityGame) (i : Fin G.edges.length)
    (ho : G.owner.getD (G.edges[i]).src false = true) :
    (buildH G).trans[shHHonestIdx G i ho] =
      { src := 3 * G.owner.length + i.1, sym := i.1,
        dst := 2 * G.owner.length + (G.edges[i]).dst, prio := (G.edges[i]).prio2 } :=
  (shHHonestIdx_exists G i ho).choose_spec

private noncomputable def shMkAdamRound (G : TwoDimParityGame) (i : Fin G.edges.length) :
    Fin (buildD G).alphabetSize × (buildD G).Step × (buildH G).Step :=
  if ho : G.owner.getD (G.edges[i]).src false = false then
    (⟨i.1, Nat.lt_succ_of_lt i.2⟩, .trans (shDEdgeIdx G i), .trans (shHAdamIdx G i ho))
  else (⟨i.1, Nat.lt_succ_of_lt i.2⟩, .sink, .sink)

private noncomputable def shMkEveRounds (G : TwoDimParityGame) (hG : G.WellFormed)
    (j : Fin G.edges.length) :
    List (Fin (buildD G).alphabetSize × (buildD G).Step × (buildH G).Step) :=
  if ho : G.owner.getD (G.edges[j]).src false = true then
    let v := (G.edges[j]).src
    let hv : v < G.owner.length := (hG.2.2.1 (G.edges[j]) (List.getElem_mem j.2)).1
    [(⟨G.edges.length, Nat.lt_succ_self _⟩, .trans (shDDollarIdx G v hv ho),
        .trans (shHDollarIdx G j ho)),
     (⟨j.1, Nat.lt_succ_of_lt j.2⟩, .trans (shDEdgeIdx G j),
        .trans (shHHonestIdx G j ho))]
  else []

private noncomputable def shLiftHist (G : TwoDimParityGame) (hG : G.WellFormed) :
    List (Fin G.edges.length) →
      List (Fin (buildD G).alphabetSize × (buildD G).Step × (buildH G).Step) :=
  liftHistGen (shMkAdamRound G) (shMkEveRounds G hG)

private theorem shLiftHist_inv {G : TwoDimParityGame} (hG : G.WellFormed)
    (h : List (Fin G.edges.length)) (hh : G.IsHistory h) :
    (∀ k (hk : k < h.length),
      (k % 2 = 0 → G.owner.getD (G.edges[h[k]]).src false = false ∧
        G.owner.getD (G.edges[h[k]]).dst false = true) ∧
      (k % 2 = 1 → G.owner.getD (G.edges[h[k]]).src false = true ∧
        G.owner.getD (G.edges[h[k]]).dst false = false)) ∧
    (h.length % 2 = 0 →
      (buildD G).stepsState ((shLiftHist G hG h).map fun r ↦ r.2.1) = some (G.lastVertex h) ∧
      (buildH G).stepsState ((shLiftHist G hG h).map fun r ↦ r.2.2) =
        some (2 * G.owner.length + G.lastVertex h)) ∧
    (h.length % 2 = 1 →
      (buildD G).stepsState ((shLiftHist G hG h).map fun r ↦ r.2.1) =
        some (G.owner.length + G.lastVertex h) ∧
      (buildH G).stepsState ((shLiftHist G hG h).map fun r ↦ r.2.2) =
        some (2 * G.owner.length + G.lastVertex h)) := by
  have halt : ∀ k (hk : k < h.length),
      (k % 2 = 0 → G.owner.getD (G.edges[h[k]]).src false = false ∧
        G.owner.getD (G.edges[h[k]]).dst false = true) ∧
      (k % 2 = 1 → G.owner.getD (G.edges[h[k]]).src false = true ∧
        G.owner.getD (G.edges[h[k]]).dst false = false) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : G.owner.getD (G.edges[h[0]'hk]).src false = false := by
        rw [hh 0 hk]
        have h := hG.2.1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1, Option.getD_some] at h ⊢
        exact h
      have hne := (hG.2.2.1 (G.edges[h[0]'hk]) (List.getElem_mem _)).2.2.1
      refine ⟨fun _ ↦ ⟨h0, by cases hd : G.owner.getD (G.edges[h[0]'hk]).dst false <;> simp_all⟩,
        fun h ↦ by omega⟩
    | succ k ih =>
      intro hk
      have hlink := hh (k + 1) hk
      have hne := (hG.2.2.1 (G.edges[h[k + 1]'hk]) (List.getElem_mem _)).2.2.1
      by_cases hev : k % 2 = 0
      · have hs : G.owner.getD (G.edges[h[k + 1]'hk]).src false = true := by
          dsimp only at hlink; rw [hlink]; exact (ih (by omega)).1 hev |>.2
        exact ⟨fun h ↦ by omega, fun _ ↦
          ⟨hs, by cases hd : G.owner.getD (G.edges[h[k + 1]'hk]).dst false <;> simp_all⟩⟩
      · have hs : G.owner.getD (G.edges[h[k + 1]'hk]).src false = false := by
          dsimp only at hlink; rw [hlink]; exact (ih (by omega)).2 (by omega) |>.2
        exact ⟨fun _ ↦
          ⟨hs, by cases hd : G.owner.getD (G.edges[h[k + 1]'hk]).dst false <;> simp_all⟩,
          fun h ↦ by omega⟩
  refine ⟨halt, ?_, ?_⟩
  · intro hev
    cases hlen : h.length with
    | zero =>
      have hemp : h = [] := List.eq_nil_of_length_eq_zero hlen
      simp [hemp, shLiftHist, liftHistGen]
    | succ l =>
      have hge2 : 2 ≤ h.length := by omega
      set pre := h.take (h.length - 2)
      have hpre_len : pre.length = h.length - 2 := by simp [pre]
      set a := h[h.length - 2]'(by omega)
      set b := h[h.length - 1]'(by omega)
      have hsplit : h = pre ++ [a, b] := by
        apply List.ext_getElem
        · simp [hpre_len]; omega
        · intro k hk1 hk2
          by_cases hk : k < h.length - 2
          · rw [List.getElem_append_left (by omega), List.getElem_take]
          · rw [List.getElem_append_right (by omega)]
            have hk' : k - pre.length = 0 ∨ k - pre.length = 1 := by omega
            rcases hk' with h0 | h1
            · simp [h0, a]; congr 1; omega
            · simp [h1, b]; congr 1; omega
      have hb_ho : G.owner.getD (G.edges[b]).src false = true :=
        (halt (h.length - 1) (by omega)).2 (by omega) |>.1
      have hgl_h : h.getLast? = some b := by
        rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hlift_eq : shLiftHist G hG h =
          shLiftHist G hG pre ++ [shMkAdamRound G a] ++ shMkEveRounds G hG b := by
        rw [hsplit, shLiftHist, liftHistGen_append _ _ pre (by omega) [a, b]]
        simp [liftHistGen]
      rw [hlift_eq, shMkEveRounds, dite_eq_left hb_ho]
      constructor
      · rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl_h,
          ParityAutomaton.stepsState_of_getLast?_eq_some (s := .trans (shDEdgeIdx G b)) (by simp)]
        simp only [ParityAutomaton.Step.dst_trans, shDEdgeIdx_spec G b, hb_ho, ↓reduceIte]
      · rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl_h,
          ParityAutomaton.stepsState_of_getLast?_eq_some (s := .trans (shHHonestIdx G b hb_ho))
            (by simp)]
        simp only [ParityAutomaton.Step.dst_trans, shHHonestIdx_spec G b hb_ho]
  · intro hodd
    set pre := h.take (h.length - 1)
    have hpre_len : pre.length = h.length - 1 := by simp [pre]
    set a := h[h.length - 1]'(by omega)
    have hsplit : h = pre ++ [a] := by
      apply List.ext_getElem
      · simp [hpre_len]; omega
      · intro k hk1 hk2
        by_cases hk : k < h.length - 1
        · rw [List.getElem_append_left (by omega), List.getElem_take]
        · rw [List.getElem_append_right (by omega)]
          have hk0 : k - pre.length = 0 := by omega
          simp [hk0, a]; congr 1; omega
    have ha_ho : G.owner.getD (G.edges[a]).src false = false :=
      (halt (h.length - 1) (by omega)).1 (by omega) |>.1
    have hgl_h : h.getLast? = some a := by
      rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have hlift_eq : shLiftHist G hG h = shLiftHist G hG pre ++ [shMkAdamRound G a] := by
      rw [hsplit, shLiftHist, liftHistGen_append _ _ pre (by omega) [a]]; rfl
    rw [hlift_eq, shMkAdamRound, dite_eq_left ha_ho]
    constructor
    · simp only [List.map_append, List.map_singleton,
        ParityAutomaton.stepsState_append_singleton,
        TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl_h,
        ParityAutomaton.Step.dst_trans, shDEdgeIdx_spec G a, ha_ho, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.map_append, List.map_singleton,
        ParityAutomaton.stepsState_append_singleton,
        TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl_h,
        ParityAutomaton.Step.dst_trans, shHAdamIdx_spec G a ha_ho]

/-- Reverse direction (§3): if `buildH G` simulates `buildD G`, then Eve wins `G`. -/
theorem eveWins_of_simulates_buildH_buildD {G : TwoDimParityGame} (hG : G.WellFormed)
    (hsim : Simulates (buildH G) (buildD G)) : G.EveWins := by
  classical
  set n := G.owner.length
  set m := G.edges.length
  obtain ⟨_, σ, hσv, hσw⟩ := hsim
  have hdef_edge : 0 < m := by
    obtain ⟨e, he, _⟩ := hG.2.2.2 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hG.1)
    exact List.length_pos_of_mem he
  let σG : G.Strategy := fun h ↦
    let v := G.lastVertex h
    if hv : v < n ∧ G.owner.getD v false = true then
      let sH := σ (shLiftHist G hG h) ⟨m, Nat.lt_succ_self m⟩
        (.trans (shDDollarIdx G v hv.1 hv.2))
      if hex : ∃ j : Fin m, (G.edges[j]).src = v ∧ sH.dst = some (3 * n + j.1) then
        hex.choose
      else ⟨0, hdef_edge⟩
    else ⟨0, hdef_edge⟩
  refine ⟨σG, ?_, ?_⟩
  · intro h hh ho
    have hv_lt : G.lastVertex h < n := by
      cases hgl : h.getLast? with
      | none => rw [TwoDimParityGame.lastVertex_of_getLast?_eq_none hgl]; exact hG.1
      | some e =>
        rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl]
        exact (hG.2.2.1 (G.edges[e]) (List.getElem_mem e.2)).2.1
    have hodd : h.length % 2 = 1 := by
      by_contra hev
      have h0 : G.owner.getD (G.lastVertex h) false = false := by
        cases hlen : h.length with
        | zero =>
          have hemp : h = [] := List.eq_nil_of_length_eq_zero hlen
          simp only [hemp, TwoDimParityGame.lastVertex_nil]
          have h0 := hG.2.1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1, Option.getD_some] at h0 ⊢
          exact h0
        | succ l =>
          have hgl : h.getLast? = some (h[l]'(by omega)) := by
            rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_eq_add_one hlen),
              List.getLast_eq_getElem]
            simp [hlen]
          rw [TwoDimParityGame.lastVertex_of_getLast?_eq_some hgl]
          exact ((shLiftHist_inv hG h hh).1 l (by omega)).2 (by omega) |>.2
      rw [h0] at ho; exact Bool.false_ne_true ho
    obtain ⟨hstD, hstH⟩ := (shLiftHist_inv hG h hh).2.2 hodd
    have hvalD : (ParityAutomaton.Step.trans (shDDollarIdx G (G.lastVertex h) hv_lt ho)).ValidFrom
        ((buildD G).stepsState ((shLiftHist G hG h).map fun r ↦ r.2.1)) m := by
      rw [hstD, ParityAutomaton.Step.validFrom_trans_iff]
      simp [shDDollarIdx_spec G _ hv_lt ho, m]
    have hvalH := hσv (shLiftHist G hG h) ⟨m, Nat.lt_succ_self m⟩ _ hvalD
    rw [hstH] at hvalH
    rcases buildH_step_from_eve_dollar hG hv_lt ho hvalH with
      ⟨_, j, hsrcj, hdstj, _⟩ | ⟨_, hne⟩
    · have hex : ∃ j : Fin m, (G.edges[j]).src = G.lastVertex h ∧
          (σ (shLiftHist G hG h) ⟨m, Nat.lt_succ_self m⟩
            (.trans (shDDollarIdx G (G.lastVertex h) hv_lt ho))).dst =
          some (3 * n + j.1) := ⟨j, hsrcj, hdstj⟩
      have hcond : G.lastVertex h < n ∧ G.owner.getD (G.lastVertex h) false = true := ⟨hv_lt, ho⟩
      have hσ_eq : σG h = hex.choose := by
        simp only [σG, dite_eq_left hcond, dite_eq_left hex]
      rw [getElem_fin_congr_sh hσ_eq]
      exact hex.choose_spec.1
    · exact absurd rfl hne
  · intro ρ hplay hfol hsat1
    have hpref_hist : ∀ k, G.IsHistory (List.ofFn fun i : Fin k ↦ ρ i.1) := fun k j hj ↦ by
      simp only [List.length_ofFn] at hj; simp only [List.getElem_ofFn]
      cases j with | zero => exact hplay.1 | succ l => exact hplay.2 l
    have halt : ∀ k, (k % 2 = 0 → G.owner.getD (G.edges[ρ k]).src false = false ∧
        G.owner.getD (G.edges[ρ k]).dst false = true) ∧
      (k % 2 = 1 → G.owner.getD (G.edges[ρ k]).src false = true ∧
        G.owner.getD (G.edges[ρ k]).dst false = false) := fun k ↦ by
      have h := (shLiftHist_inv hG _ (hpref_hist (k + 1))).1 k (by simp)
      simpa only [List.getElem_ofFn] using h
    have hho0 : ∀ k, G.owner.getD (G.edges[ρ (2 * k)]).src false = false := fun k ↦
      (halt (2 * k)).1 (by omega) |>.1
    have hho1 : ∀ k, G.owner.getD (G.edges[ρ (2 * k + 1)]).src false = true := fun k ↦
      (halt (2 * k + 1)).2 (by omega) |>.1
    have hhv1 : ∀ k, (G.edges[ρ (2 * k + 1)]).src < n := fun k ↦
      (hG.2.2.1 (G.edges[ρ (2 * k + 1)]) (List.getElem_mem _)).1
    let roundAt : ℕ → Fin (buildD G).alphabetSize × (buildD G).Step × (buildH G).Step := fun t ↦
      let k := t / 3
      if t % 3 = 0 then shMkAdamRound G (ρ (2 * k))
      else if t % 3 = 1 then
        (⟨m, Nat.lt_succ_self m⟩, .trans (shDDollarIdx G _ (hhv1 k) (hho1 k)),
          .trans (shHDollarIdx G (ρ (2 * k + 1)) (hho1 k)))
      else
        (⟨(ρ (2 * k + 1)).1, Nat.lt_succ_of_lt (ρ _).2⟩, .trans (shDEdgeIdx G (ρ (2 * k + 1))),
          .trans (shHHonestIdx G (ρ (2 * k + 1)) (hho1 k)))
    let w : ωSequence (Fin (buildD G).alphabetSize) := ⟨fun t ↦ (roundAt t).1⟩
    let ρD : ℕ → (buildD G).Step := fun t ↦ (roundAt t).2.1
    let ρH : ℕ → (buildH G).Step := fun t ↦ (roundAt t).2.2
    have hround0 : ∀ k, roundAt (3 * k) =
        (⟨(ρ (2 * k)).1, Nat.lt_succ_of_lt (ρ _).2⟩, .trans (shDEdgeIdx G (ρ (2 * k))),
          .trans (shHAdamIdx G (ρ (2 * k)) (hho0 k))) := fun k ↦ by
      simp only [roundAt, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 3),
        shMkAdamRound, dite_eq_left (hho0 k)]
    have hround1 : ∀ k, roundAt (3 * k + 1) =
        (⟨m, Nat.lt_succ_self m⟩, .trans (shDDollarIdx G _ (hhv1 k) (hho1 k)),
          .trans (shHDollarIdx G (ρ (2 * k + 1)) (hho1 k))) := fun k ↦ by
      have h1 : (3 * k + 1) % 3 = 1 := by omega
      have h2 : (3 * k + 1) / 3 = k := by omega
      simp only [roundAt, h1, h2, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hround2 : ∀ k, roundAt (3 * k + 2) =
        (⟨(ρ (2 * k + 1)).1, Nat.lt_succ_of_lt (ρ _).2⟩, .trans (shDEdgeIdx G (ρ (2 * k + 1))),
          .trans (shHHonestIdx G (ρ (2 * k + 1)) (hho1 k))) := fun k ↦ by
      have h1 : (3 * k + 2) % 3 = 2 := by omega
      have h2 : (3 * k + 2) / 3 = k := by omega
      simp only [roundAt, h1, h2, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hlift_even : ∀ k,
        shLiftHist G hG (List.ofFn fun i : Fin (2 * k) ↦ ρ i.1) =
          List.ofFn fun i : Fin (3 * k) ↦ roundAt i.1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have h1 : (List.ofFn fun i : Fin (2 * (k + 1)) ↦ ρ i.1) =
            (List.ofFn fun i : Fin (2 * k) ↦ ρ i.1) ++ [ρ (2 * k), ρ (2 * k + 1)] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            by_cases hi : i < 2 * k
            · rw [List.getElem_append_left (by simpa using hi)]; simp only [List.getElem_ofFn]
            · rw [List.getElem_append_right (by simpa using hi)]
              simp only [List.length_ofFn, List.getElem_ofFn]
              have : i - 2 * k = 0 ∨ i - 2 * k = 1 := by simp at hi1; omega
              rcases this with h0 | h1
              · simp only [h0, List.getElem_cons_zero]; exact congrArg ρ (by omega)
              · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
                exact congrArg ρ (by omega)
        rw [h1, shLiftHist, liftHistGen_append _ _ _ (by simp) _]
        change shLiftHist G hG (List.ofFn fun i : Fin (2 * k) ↦ ρ i.1) ++ _ = _
        rw [ih]
        apply List.ext_getElem
        · simp only [liftHistGen, shMkEveRounds, dite_eq_left (hho1 k), List.length_append,
            List.length_ofFn, List.length_cons, List.length_nil]; omega
        · intro i hi1 hi2
          by_cases hi : i < 3 * k
          · rw [List.getElem_append_left (by simpa using hi)]; simp only [List.getElem_ofFn]
          · rw [List.getElem_append_right (by simpa using hi)]
            simp only [List.length_ofFn, List.getElem_ofFn, liftHistGen, shMkEveRounds,
              dite_eq_left (hho1 k), List.cons_append, List.nil_append]
            have hcases : i - 3 * k = 0 ∨ i - 3 * k = 1 ∨ i - 3 * k = 2 := by simp at hi2; omega
            rcases hcases with h0 | h1 | h2
            · simp only [h0, List.getElem_cons_zero]
              rw [show i = 3 * k by omega, hround0 k, shMkAdamRound, dite_eq_left (hho0 k)]
            · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [show i = 3 * k + 1 by omega, hround1 k]
            · simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [show i = 3 * k + 2 by omega, hround2 k]
    have hlift_odd : ∀ k,
        shLiftHist G hG (List.ofFn fun i : Fin (2 * k + 1) ↦ ρ i.1) =
          List.ofFn fun i : Fin (3 * k + 1) ↦ roundAt i.1 := fun k ↦ by
      have h1 : (List.ofFn fun i : Fin (2 * k + 1) ↦ ρ i.1) =
          (List.ofFn fun i : Fin (2 * k) ↦ ρ i.1) ++ [ρ (2 * k)] := by
        rw [List.ofFn_succ', List.concat_eq_append]; rfl
      rw [h1, shLiftHist, liftHistGen_append _ _ _ (by simp) _]
      change shLiftHist G hG (List.ofFn fun i : Fin (2 * k) ↦ ρ i.1) ++ _ = _
      rw [hlift_even k]
      simp only [liftHistGen, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc,
        Fin.val_last, hround0 k, shMkAdamRound, dite_eq_left (hho0 k)]
    have hstepD_dst : ∀ k,
        (ρD (3 * k)).dst = some (n + (G.edges[ρ (2 * k)]).dst) ∧
        (ρD (3 * k + 1)).dst = some (G.edges[ρ (2 * k + 1)]).src ∧
        (ρD (3 * k + 2)).dst = some (G.edges[ρ (2 * k + 1)]).dst := fun k ↦
      ⟨by simp only [ρD, hround0 k, ParityAutomaton.Step.dst_trans, shDEdgeIdx_spec G (ρ (2 * k)),
            hho0 k, Bool.false_eq_true, ↓reduceIte, n],
       by simp only [ρD, hround1 k, ParityAutomaton.Step.dst_trans,
            shDDollarIdx_spec G _ (hhv1 k) (hho1 k)],
       by simp only [ρD, hround2 k, ParityAutomaton.Step.dst_trans,
            shDEdgeIdx_spec G (ρ (2 * k + 1)), hho1 k, ↓reduceIte]⟩
    have hstepH_dst : ∀ k,
        (ρH (3 * k)).dst = some (2 * n + (G.edges[ρ (2 * k)]).dst) ∧
        (ρH (3 * k + 1)).dst = some (3 * n + (ρ (2 * k + 1)).1) ∧
        (ρH (3 * k + 2)).dst = some (2 * n + (G.edges[ρ (2 * k + 1)]).dst) := fun k ↦
      ⟨by simp only [ρH, hround0 k, ParityAutomaton.Step.dst_trans,
            shHAdamIdx_spec G (ρ (2 * k)) (hho0 k), n],
       by simp only [ρH, hround1 k, ParityAutomaton.Step.dst_trans,
            shHDollarIdx_spec G (ρ (2 * k + 1)) (hho1 k), n],
       by simp only [ρH, hround2 k, ParityAutomaton.Step.dst_trans,
            shHHonestIdx_spec G (ρ (2 * k + 1)) (hho1 k), n]⟩
    have hw_at : (∀ k, (w (3 * k)).1 = (ρ (2 * k)).1) ∧ (∀ k, (w (3 * k + 1)).1 = m) ∧
        (∀ k, (w (3 * k + 2)).1 = (ρ (2 * k + 1)).1) :=
      ⟨fun k ↦ by change (roundAt (3 * k)).1.1 = _; rw [hround0 k],
       fun k ↦ by change (roundAt (3 * k + 1)).1.1 = _; rw [hround1 k],
       fun k ↦ by change (roundAt (3 * k + 2)).1.1 = _; rw [hround2 k]⟩
    have hsim_play : IsSimPlay (buildH G) (buildD G) rfl w ρD ρH := by
      refine ⟨⟨?_, fun t ↦ ?_⟩, ⟨?_, fun t ↦ ?_⟩⟩
      · have hw0 : (w 0).1 = (ρ 0).1 := hw_at.1 0
        rw [hw0]
        change (ρD (3 * 0)).ValidFrom (some G.init) (ρ 0).1
        simp only [ρD, hround0 0, ParityAutomaton.Step.validFrom_trans_iff,
          shDEdgeIdx_spec G (ρ 0)]
        rw [hho0 0]
        simp only [Bool.false_eq_true, ↓reduceIte, hplay.1, and_self]
      · obtain ⟨k, hk⟩ : ∃ k, t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := ⟨t / 3, by omega⟩
        rcases hk with rfl | rfl | rfl
        · rw [(hstepD_dst k).1, hw_at.2.1 k]
          simp only [ρD, hround1 k, ParityAutomaton.Step.validFrom_trans_iff]
          rw [shDDollarIdx_spec G _ (hhv1 k) (hho1 k)]
          simp only [hplay.2 (2 * k), n, m, and_self]
        · rw [(hstepD_dst k).2.1, hw_at.2.2 k]
          simp only [ρD, hround2 k, ParityAutomaton.Step.validFrom_trans_iff,
            shDEdgeIdx_spec G (ρ (2 * k + 1))]
          rw [hho1 k]; simp only [↓reduceIte, and_self]
        · rw [show 3 * k + 2 + 1 = 3 * (k + 1) by omega, (hstepD_dst k).2.2, hw_at.1 (k + 1)]
          simp only [ρD, hround0 (k + 1), ParityAutomaton.Step.validFrom_trans_iff,
            shDEdgeIdx_spec G (ρ (2 * (k + 1)))]
          rw [hho0 (k + 1)]
          have hlnk : (G.edges[ρ (2 * (k + 1))]).src = (G.edges[ρ (2 * k + 1)]).dst :=
            hplay.2 (2 * k + 1)
          simp only [Bool.false_eq_true, ↓reduceIte, hlnk, and_self]
      · have hw0 : (w 0).1 = (ρ 0).1 := hw_at.1 0
        change (ρH (3 * 0)).ValidFrom (some (2 * n + G.init)) ((w 0).1)
        rw [hw0]
        simp only [ρH, hround0 0, ParityAutomaton.Step.validFrom_trans_iff,
          shHAdamIdx_spec G (ρ 0) (hho0 0), hplay.1, n, and_self]
      · obtain ⟨k, hk⟩ : ∃ k, t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := ⟨t / 3, by omega⟩
        rcases hk with rfl | rfl | rfl
        · change (ρH (3 * k + 1)).ValidFrom (ρH (3 * k)).dst (w (3 * k + 1)).1
          rw [(hstepH_dst k).1, hw_at.2.1 k]
          simp only [ρH, hround1 k, ParityAutomaton.Step.validFrom_trans_iff,
            shHDollarIdx_spec G (ρ (2 * k + 1)) (hho1 k), hplay.2 (2 * k), n, m, and_self]
        · change (ρH (3 * k + 2)).ValidFrom (ρH (3 * k + 1)).dst (w (3 * k + 2)).1
          rw [(hstepH_dst k).2.1, hw_at.2.2 k]
          simp only [ρH, hround2 k, ParityAutomaton.Step.validFrom_trans_iff,
            shHHonestIdx_spec G (ρ (2 * k + 1)) (hho1 k), n, and_self]
        · change (ρH (3 * k + 2 + 1)).ValidFrom (ρH (3 * k + 2)).dst (w (3 * k + 2 + 1)).1
          rw [show 3 * k + 2 + 1 = 3 * (k + 1) by omega, (hstepH_dst k).2.2, hw_at.1 (k + 1)]
          simp only [ρH, hround0 (k + 1), ParityAutomaton.Step.validFrom_trans_iff,
            shHAdamIdx_spec G (ρ (2 * (k + 1))) (hho0 (k + 1)), n]
          have hlnk : (G.edges[ρ (2 * (k + 1))]).src = (G.edges[ρ (2 * k + 1)]).dst :=
            hplay.2 (2 * k + 1)
          simp only [hlnk, and_self]
    have hH_det_step : ∀ {q : Option ℕ} {a : ℕ} {s₁ s₂ : (buildH G).Step},
        s₁.ValidFrom q a → s₂.ValidFrom q a → s₁.dst = s₂.dst → s₁ = s₂ := by
      intro q a s₁ s₂ h1 h2 hd
      cases s₁ with
      | sink =>
        cases s₂ with
        | sink => rfl
        | trans j => simp at hd
      | trans i =>
        cases s₂ with
        | sink => simp at hd
        | trans j =>
          have hnod := (buildH_wellFormed hG).2.2.2.2.2
          have hlen : ((buildH G).trans.map fun t ↦ (t.src, t.sym, t.dst)).length =
              (buildH G).trans.length := List.length_map _
          let mapped := (buildH G).trans.map fun t ↦ (t.src, t.sym, t.dst)
          have heq : mapped[i.1]'(by dsimp only [mapped]; rw [hlen]; exact i.2) =
              mapped[j.1]'(by dsimp only [mapped]; rw [hlen]; exact j.2) := by
            simp only [mapped, List.getElem_map, Prod.mk.injEq]
            exact ⟨Option.some.inj (h1.1.symm.trans h2.1), h1.2.trans h2.2.symm,
              Option.some.inj hd⟩
          exact congrArg ParityAutomaton.Step.trans
            (Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp heq))
    have hstD_all : ∀ t, (buildD G).stepsState
        ((List.ofFn fun i : Fin t ↦ (w i.1, ρD i.1, ρH i.1)).map fun r ↦ r.2.1) =
        match t with | 0 => some (buildD G).init | l + 1 => (ρD l).dst := fun t ↦ by
      cases t with
      | zero => rfl
      | succ l =>
        rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
          ParityAutomaton.stepsState_append_singleton]; rfl
    have hstH_all : ∀ t, (buildH G).stepsState
        ((List.ofFn fun i : Fin t ↦ (w i.1, ρD i.1, ρH i.1)).map fun r ↦ r.2.2) =
        match t with | 0 => some (buildH G).init | l + 1 => (ρH l).dst := fun t ↦ by
      cases t with
      | zero => rfl
      | succ l =>
        rw [List.map_ofFn, List.ofFn_succ', List.concat_eq_append,
          ParityAutomaton.stepsState_append_singleton]; rfl
    have hvalσ_all : ∀ t, (σ (List.ofFn fun i : Fin t ↦ (w i.1, ρD i.1, ρH i.1))
        (w t) (ρD t)).ValidFrom
        (match t with | 0 => some (buildH G).init | l + 1 => (ρH l).dst) (w t).1 := fun t ↦ by
      rw [← hstH_all t]
      refine hσv _ (w t) (ρD t) ?_
      rw [hstD_all t]; cases t with | zero => exact hsim_play.1.1 | succ l => exact hsim_play.1.2 l
    have hvalρ_all : ∀ t, (ρH t).ValidFrom
        (match t with | 0 => some (buildH G).init | l + 1 => (ρH l).dst) (w t).1 := fun t ↦ by
      cases t with | zero => exact hsim_play.2.1 | succ l => exact hsim_play.2.2 l
    have hsim_fol : FollowsSimStrategy (buildH G) (buildD G) σ w ρD ρH := fun t ↦ by
      obtain ⟨k, hk⟩ : ∃ k, t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := ⟨t / 3, by omega⟩
      rcases hk with rfl | rfl | rfl
      · have hvalσ := hvalσ_all (3 * k)
        have hvalρ := hvalρ_all (3 * k)
        have hst : (match 3 * k with | 0 => some (buildH G).init | l + 1 => (ρH l).dst) =
            some (2 * n + (G.edges[ρ (2 * k)]).src) := by
          cases k with
          | zero => change some (2 * n + G.init) = _; rw [hplay.1]
          | succ j =>
            change (ρH (3 * j + 2)).dst = _
            rw [(hstepH_dst j).2.2, ← hplay.2 (2 * j + 1)]
            exact congrArg (fun x ↦ some (2 * n + (G.edges[ρ x]).src)) (by omega)
        rw [hst] at hvalσ hvalρ
        have hu := (hG.2.2.1 (G.edges[ρ (2 * k)]) (List.getElem_mem _)).1
        have hwa : (w (3 * k)).1 = (ρ (2 * k)).1 := hw_at.1 k
        rcases buildH_step_from_adam_unique hG hu (hho0 k) hvalσ with ⟨i, ha, _, hdst, _⟩ | ⟨_, hno⟩
        · have hi : i = ρ (2 * k) := Fin.ext (ha.symm.trans hwa)
          subst hi
          refine hH_det_step hvalρ hvalσ ?_
          rw [(hstepH_dst k).1, ← hdst]
        · exact absurd ⟨hwa, rfl⟩ (hno (ρ (2 * k)))
      · have hvalσ := hvalσ_all (3 * k + 1)
        have hvalρ := hvalρ_all (3 * k + 1)
        set hG_pref := List.ofFn fun i : Fin (2 * k + 1) ↦ ρ i.1
        have hlast_v : G.lastVertex hG_pref = (G.edges[ρ (2 * k + 1)]).src := by
          simp only [hG_pref, List.ofFn_succ', List.concat_eq_append,
            TwoDimParityGame.lastVertex_append_singleton, Fin.val_last]
          exact (hplay.2 (2 * k)).symm
        have hfol_k : ρ (2 * k + 1) = σG hG_pref := hfol (2 * k + 1) (hho1 k)
        have hpref_eq : (List.ofFn fun i : Fin (3 * k + 1) ↦ (w i.1, ρD i.1, ρH i.1)) =
            shLiftHist G hG hG_pref := (hlift_odd k).symm
        have hwt : w (3 * k + 1) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (hw_at.2.1 k)
        have hρDt : ρD (3 * k + 1) = .trans (shDDollarIdx G (G.lastVertex hG_pref)
            (hlast_v ▸ hhv1 k) (hlast_v ▸ hho1 k)) := by
          simp only [ρD, hround1 k]; congr 1
          have h1 := shDDollarIdx_spec G _ (hhv1 k) (hho1 k)
          have h2 := shDDollarIdx_spec G _ (hlast_v ▸ hhv1 k) (hlast_v ▸ hho1 k)
          have heq_t : (buildD G).trans[shDDollarIdx G _ (hhv1 k) (hho1 k)] =
              (buildD G).trans[shDDollarIdx G _ (hlast_v ▸ hhv1 k) (hlast_v ▸ hho1 k)] := by
            rw [h1, h2, hlast_v]
          have hnod := (buildD_wellFormed hG).2.2.2.2.2
          have hlen : ((buildD G).trans.map fun tr ↦ (tr.src, tr.sym, tr.dst)).length =
              (buildD G).trans.length := List.length_map _
          let mapped := (buildD G).trans.map fun tr ↦ (tr.src, tr.sym, tr.dst)
          have hm_eq : mapped[(shDDollarIdx G _ (hhv1 k) (hho1 k)).1]'(by
              dsimp only [mapped]; rw [hlen]; exact (shDDollarIdx _ _ _ _).2) =
              mapped[(shDDollarIdx G _ (hlast_v ▸ hhv1 k) (hlast_v ▸ hho1 k)).1]'(by
              dsimp only [mapped]; rw [hlen]; exact (shDDollarIdx _ _ _ _).2) := by
            simp only [mapped, List.getElem_map]
            exact congrArg (fun tr ↦ (tr.src, tr.sym, tr.dst)) heq_t
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hm_eq)
        have hst : (match 3 * k + 1 with | 0 => some (buildH G).init | l + 1 => (ρH l).dst) =
            some (2 * n + (G.edges[ρ (2 * k + 1)]).src) := by
          change (ρH (3 * k)).dst = _; rw [(hstepH_dst k).1, hplay.2 (2 * k)]
        rw [hst] at hvalσ hvalρ
        rcases buildH_step_from_eve_dollar hG (hhv1 k) (hho1 k) hvalσ with
          ⟨_, j, hsrcj, hdstj, _⟩ | ⟨_, hne⟩
        · have hex : ∃ j : Fin m, (G.edges[j]).src = G.lastVertex hG_pref ∧
              (σ (shLiftHist G hG hG_pref) ⟨m, Nat.lt_succ_self m⟩
                (.trans (shDDollarIdx G (G.lastVertex hG_pref) (hlast_v ▸ hhv1 k)
                  (hlast_v ▸ hho1 k)))).dst = some (3 * n + j.1) := by
            refine ⟨j, hsrcj.trans hlast_v.symm, ?_⟩
            rwa [← hpref_eq, ← hwt, ← hρDt]
          have hcond : G.lastVertex hG_pref < n ∧
              G.owner.getD (G.lastVertex hG_pref) false = true :=
            ⟨hlast_v ▸ hhv1 k, hlast_v ▸ hho1 k⟩
          have hρ_eq : ρ (2 * k + 1) = hex.choose :=
            hfol_k.trans (by simp only [σG, dite_eq_left hcond, dite_eq_left hex])
          refine hH_det_step hvalρ hvalσ ?_
          rw [(hstepH_dst k).2.1, hρ_eq, hpref_eq, hwt, hρDt]
          exact hex.choose_spec.2.symm
        · exact absurd (congrArg Fin.val hwt) hne
      · have hvalσ := hvalσ_all (3 * k + 2)
        have hvalρ := hvalρ_all (3 * k + 2)
        have hst : (match 3 * k + 2 with | 0 => some (buildH G).init | l + 1 => (ρH l).dst) =
            some (3 * n + (ρ (2 * k + 1)).1) := by
          change (ρH (3 * k + 1)).dst = _; rw [(hstepH_dst k).2.1]
        rw [hst] at hvalσ hvalρ
        have hwa : (w (3 * k + 2)).1 = (ρ (2 * k + 1)).1 := hw_at.2.2 k
        rcases buildH_step_from_choice_unique hG (hho1 k) hvalσ with
          ⟨_, hdst, _⟩ | ⟨j', ha', hne, _, _, _⟩ | ⟨_, hno⟩
        · refine hH_det_step hvalρ hvalσ ?_
          rw [(hstepH_dst k).2.2, ← hdst]
        · exact absurd (Fin.ext (ha'.symm.trans hwa)) hne
        · exact absurd ⟨hwa, rfl⟩ (hno (ρ (2 * k + 1)))
    have hparD : SatisfiesParity fun t ↦ (ρD t).prio := by
      refine (satisfiesParity_triples (d := G.maxPrio1)
        (fun k ↦ (hG.2.2.1 (G.edges[ρ k]) (List.getElem_mem (ρ k).2)).2.2.2.1)
        (fun k ↦ by simp only [ρD, hround0 k, ParityAutomaton.Step.prio_trans,
          shDEdgeIdx_spec G (ρ (2 * k)), hho0 k, Bool.false_eq_true, ↓reduceIte])
        (fun k ↦ by simp only [ρD, hround1 k, ParityAutomaton.Step.prio_trans,
          shDDollarIdx_spec G _ (hhv1 k) (hho1 k)])
        (fun k ↦ by simp only [ρD, hround2 k, ParityAutomaton.Step.prio_trans,
          shDEdgeIdx_spec G (ρ (2 * k + 1)), hho1 k, ↓reduceIte])).mpr hsat1
    have hparH := hσw w ρD ρH hsim_play hsim_fol hparD
    exact (satisfiesParity_triples (d := G.maxPrio2)
      (fun k ↦ (hG.2.2.1 (G.edges[ρ k]) (List.getElem_mem (ρ k).2)).2.2.2.2)
      (fun k ↦ by simp only [ρH, hround0 k, ParityAutomaton.Step.prio_trans,
        shHAdamIdx_spec G (ρ (2 * k)) (hho0 k)])
      (fun k ↦ by simp only [ρH, hround1 k, ParityAutomaton.Step.prio_trans,
        shHDollarIdx_spec G (ρ (2 * k + 1)) (hho1 k)])
      (fun k ↦ by simp only [ρH, hround2 k, ParityAutomaton.Step.prio_trans,
        shHHonestIdx_spec G (ρ (2 * k + 1)) (hho1 k)])).mp hparH

/-- **Core §3 reduction correctness:** For every well-formed 2-D parity game `G`, `buildH G`
simulates `buildD G` if and only if Eve wins `G`. -/
theorem simulates_buildH_buildD_iff_eveWins {G : TwoDimParityGame} (hG : G.WellFormed) :
    Simulates (buildH G) (buildD G) ↔ G.EveWins :=
  ⟨eveWins_of_simulates_buildH_buildD hG, simulates_buildH_buildD_of_eveWins hG⟩

/-! ### Polynomial-Time Computability and Theorem `thm:Sim-is-NP-hard` -/

/-- `buildD` is computable in polynomial time. -/
theorem computableInPolyTime_buildD :
    ComputableInPolyTime buildD encTwoDimParityGame encParityAutomaton := by
  have hown : ComputableInPolyTime TwoDimParityGame.owner encTwoDimParityGame encBits := by fun_prop
  have hinit : ComputableInPolyTime TwoDimParityGame.init encTwoDimParityGame encUnary := by
    fun_prop
  have hedges : ComputableInPolyTime TwoDimParityGame.edges encTwoDimParityGame
      (encList encTwoDimEdge) := by fun_prop
  have hm1 : ComputableInPolyTime TwoDimParityGame.maxPrio1 encTwoDimParityGame encNat := by
    fun_prop
  have hn : ComputableInPolyTime (fun G : TwoDimParityGame ↦ G.owner.length)
      encTwoDimParityGame encUnary := (ComputableInPolyTime.length encBool).comp hown
  have hm : ComputableInPolyTime (fun G : TwoDimParityGame ↦ G.edges.length)
      encTwoDimParityGame encUnary := (ComputableInPolyTime.length_list encTwoDimEdge).comp hedges
  have hzi : ComputableInPolyTime (fun G : TwoDimParityGame ↦ G.edges.zipIdx)
      encTwoDimParityGame (encList (encPair encTwoDimEdge encUnary)) :=
    (ComputableInPolyTime.zipIdx encTwoDimEdge).comp hedges
  have hdEdge : ComputableInPolyTime (fun G : TwoDimParityGame ↦
      G.edges.zipIdx.map fun p ↦
        if G.owner.getD p.1.src false then
          { src := p.1.src, sym := p.2, dst := p.1.dst, prio := p.1.prio1 : Transition }
        else
          { src := p.1.src, sym := p.2, dst := G.owner.length + p.1.dst,
            prio := p.1.prio1 : Transition })
      encTwoDimParityGame (encList encTransition) := by
    refine ComputableInPolyTime.mapWithInput hzi ?_
    let encP := encPair encTwoDimParityGame (encPair encTwoDimEdge encUnary)
    have hG := ComputableInPolyTime.fst encTwoDimParityGame (encPair encTwoDimEdge encUnary)
    have hp := ComputableInPolyTime.snd encTwoDimParityGame (encPair encTwoDimEdge encUnary)
    have hcond : ComputableInPolyTime
        (fun x : TwoDimParityGame × (TwoDimEdge × ℕ) ↦ x.1.owner.getD x.2.1.src false)
        encP encBool :=
      ComputableInPolyTime.bitsGetDWithInput (hown.comp hG)
        (computableInPolyTime_twoDimEdge_src hp.fst') false
    have ht1 := computableInPolyTime_transition_mk
      (computableInPolyTime_twoDimEdge_src hp.fst') hp.snd'
      (computableInPolyTime_twoDimEdge_dst hp.fst')
      (computableInPolyTime_twoDimEdge_prio1 hp.fst')
    have ht2 := computableInPolyTime_transition_mk
      (computableInPolyTime_twoDimEdge_src hp.fst') hp.snd'
      (ComputableInPolyTime.unary_add' (hn.comp hG) (computableInPolyTime_twoDimEdge_dst hp.fst'))
      (computableInPolyTime_twoDimEdge_prio1 hp.fst')
    exact ComputableInPolyTime.ite' hcond ht1 ht2
  have hdDol : ComputableInPolyTime (fun G : TwoDimParityGame ↦
      ((List.range G.owner.length).filter fun v ↦ G.owner.getD v false).map fun v ↦
        { src := G.owner.length + v, sym := G.edges.length, dst := v, prio := 0 : Transition })
      encTwoDimParityGame (encList encTransition) := by
    have hfilt : ComputableInPolyTime (fun G : TwoDimParityGame ↦
        (List.range G.owner.length).filter fun v ↦ G.owner.getD v false)
        encTwoDimParityGame (encList encUnary) :=
      ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hn)
        (ComputableInPolyTime.bitsGetDWithInput
          (hown.comp (ComputableInPolyTime.fst encTwoDimParityGame encUnary))
          (ComputableInPolyTime.snd encTwoDimParityGame encUnary) false)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hG := ComputableInPolyTime.fst encTwoDimParityGame encUnary
    have hv := ComputableInPolyTime.snd encTwoDimParityGame encUnary
    exact computableInPolyTime_transition_mk
      (ComputableInPolyTime.unary_add' (hn.comp hG) hv) (hm.comp hG) hv
      (ComputableInPolyTime.const 0)
  exact (computableInPolyTime_parityAutomaton_mk
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
    (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1))
    hinit (ComputableInPolyTime.listAppend' hdEdge hdDol)
    (ComputableInPolyTime.const 0) hm1).of_enc_eq fun G ↦ congrArg encParityAutomaton
      (ParityAutomaton.ext (buildD_numStates G).symm (buildD_alphabetSize G).symm
        (buildD_init G).symm (buildD_trans_eq G).symm
        (buildD_minPrio G).symm (buildD_maxPrio G).symm)

/-- `buildH` is computable in polynomial time. -/
theorem computableInPolyTime_buildH :
    ComputableInPolyTime buildH encTwoDimParityGame encParityAutomaton := by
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
  have hm : ComputableInPolyTime (fun G : TwoDimParityGame ↦ G.edges.length)
      encTwoDimParityGame encUnary := (ComputableInPolyTime.length_list encTwoDimEdge).comp hedges
  have h2n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
  have h3n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn
  have hzi : ComputableInPolyTime (fun G : TwoDimParityGame ↦ G.edges.zipIdx)
      encTwoDimParityGame (encList (encPair encTwoDimEdge encUnary)) :=
    (ComputableInPolyTime.zipIdx encTwoDimEdge).comp hedges
  have hziEve : ComputableInPolyTime (fun G : TwoDimParityGame ↦
      G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false)
      encTwoDimParityGame (encList (encPair encTwoDimEdge encUnary)) :=
    ComputableInPolyTime.filterWithInput hzi
      (ComputableInPolyTime.bitsGetDWithInput
        (hown.comp (ComputableInPolyTime.fst _ _))
        (computableInPolyTime_twoDimEdge_src (ComputableInPolyTime.snd _ _).fst') false)
  have hziAdam : ComputableInPolyTime (fun G : TwoDimParityGame ↦
      G.edges.zipIdx.filter fun p ↦ !(G.owner.getD p.1.src false))
      encTwoDimParityGame (encList (encPair encTwoDimEdge encUnary)) :=
    ComputableInPolyTime.filterWithInput hzi
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput
          (hown.comp (ComputableInPolyTime.fst _ _))
          (computableInPolyTime_twoDimEdge_src (ComputableInPolyTime.snd _ _).fst') false))
  have hAdam : ComputableInPolyTime (fun G : TwoDimParityGame ↦
      (G.edges.zipIdx.filter fun p ↦ !(G.owner.getD p.1.src false)).map fun p ↦
        { src := 2 * G.owner.length + p.1.src, sym := p.2,
          dst := 2 * G.owner.length + p.1.dst, prio := p.1.prio2 : Transition })
      encTwoDimParityGame (encList encTransition) := by
    refine ComputableInPolyTime.mapWithInput hziAdam ?_
    have hG := ComputableInPolyTime.fst encTwoDimParityGame (encPair encTwoDimEdge encUnary)
    have hp := ComputableInPolyTime.snd encTwoDimParityGame (encPair encTwoDimEdge encUnary)
    exact computableInPolyTime_transition_mk
      (ComputableInPolyTime.unary_add' (h2n.comp hG) (computableInPolyTime_twoDimEdge_src hp.fst'))
      hp.snd'
      (ComputableInPolyTime.unary_add' (h2n.comp hG) (computableInPolyTime_twoDimEdge_dst hp.fst'))
      (computableInPolyTime_twoDimEdge_prio2 hp.fst')
  have hDollar : ComputableInPolyTime (fun G : TwoDimParityGame ↦
      (G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).map fun p ↦
        { src := 2 * G.owner.length + p.1.src, sym := G.edges.length,
          dst := 3 * G.owner.length + p.2, prio := 0 : Transition })
      encTwoDimParityGame (encList encTransition) := by
    refine ComputableInPolyTime.mapWithInput hziEve ?_
    have hG := ComputableInPolyTime.fst encTwoDimParityGame (encPair encTwoDimEdge encUnary)
    have hp := ComputableInPolyTime.snd encTwoDimParityGame (encPair encTwoDimEdge encUnary)
    exact computableInPolyTime_transition_mk
      (ComputableInPolyTime.unary_add' (h2n.comp hG) (computableInPolyTime_twoDimEdge_src hp.fst'))
      (hm.comp hG)
      (ComputableInPolyTime.unary_add' (h3n.comp hG) hp.snd')
      (ComputableInPolyTime.const 0)
  have hHonest : ComputableInPolyTime (fun G : TwoDimParityGame ↦
      (G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).map fun p ↦
        { src := 3 * G.owner.length + p.2, sym := p.2,
          dst := 2 * G.owner.length + p.1.dst, prio := p.1.prio2 : Transition })
      encTwoDimParityGame (encList encTransition) := by
    refine ComputableInPolyTime.mapWithInput hziEve ?_
    have hG := ComputableInPolyTime.fst encTwoDimParityGame (encPair encTwoDimEdge encUnary)
    have hp := ComputableInPolyTime.snd encTwoDimParityGame (encPair encTwoDimEdge encUnary)
    exact computableInPolyTime_transition_mk
      (ComputableInPolyTime.unary_add' (h3n.comp hG) hp.snd') hp.snd'
      (ComputableInPolyTime.unary_add' (h2n.comp hG) (computableInPolyTime_twoDimEdge_dst hp.fst'))
      (computableInPolyTime_twoDimEdge_prio2 hp.fst')
  have hDishonest : ComputableInPolyTime (fun G : TwoDimParityGame ↦
      (G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).flatMap fun p ↦
        (G.edges.zipIdx.filter fun q ↦
          decide (q.1.src = p.1.src) && !(decide (q.2 = p.2))).map fun q ↦
            { src := 3 * G.owner.length + p.2, sym := q.2,
              dst := q.1.dst, prio := q.1.prio2 : Transition })
      encTwoDimParityGame (encList encTransition) := by
    let encZI := encPair encTwoDimEdge encUnary
    refine ComputableInPolyTime.flatMapWithInput hziEve ?_
    have hG := ComputableInPolyTime.fst encTwoDimParityGame encZI
    have hp := ComputableInPolyTime.snd encTwoDimParityGame encZI
    have hfiltQ : ComputableInPolyTime (fun x : TwoDimParityGame × (TwoDimEdge × ℕ) ↦
        x.1.edges.zipIdx.filter fun q ↦
          decide (q.1.src = x.2.1.src) && !(decide (q.2 = x.2.2)))
        (encPair encTwoDimParityGame encZI) (encList encZI) :=
      ComputableInPolyTime.filterWithInput (hzi.comp hG)
        (ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.decide_eq'
              (computableInPolyTime_twoDimEdge_src (ComputableInPolyTime.snd _ _).fst')
              (computableInPolyTime_twoDimEdge_src
                (hp.comp (ComputableInPolyTime.fst _ _)).fst')).prod
            (ComputableInPolyTime.bool_not.comp
              (ComputableInPolyTime.decide_eq'
                (ComputableInPolyTime.snd _ _).snd'
                (hp.comp (ComputableInPolyTime.fst _ _)).snd'))))
    refine ComputableInPolyTime.mapWithInput hfiltQ ?_
    have h1 := ComputableInPolyTime.fst (encPair encTwoDimParityGame encZI) encZI
    have hq := ComputableInPolyTime.snd (encPair encTwoDimParityGame encZI) encZI
    exact computableInPolyTime_transition_mk
      (ComputableInPolyTime.unary_add' ((h3n.comp hG).comp h1) (hp.comp h1).snd')
      hq.snd' (computableInPolyTime_twoDimEdge_dst hq.fst')
      (computableInPolyTime_twoDimEdge_prio2 hq.fst')
  have hDtrans : ComputableInPolyTime (fun G : TwoDimParityGame ↦ (buildD G).trans)
      encTwoDimParityGame (encList encTransition) :=
    computableInPolyTime_parityAutomaton_trans computableInPolyTime_buildD
  have hallTrans := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hDtrans hAdam) hDollar) hHonest) hDishonest
  have hmax : ComputableInPolyTime
      (fun G : TwoDimParityGame ↦
        if decide (G.maxPrio1 ≤ G.maxPrio2) then G.maxPrio2 else G.maxPrio1)
      encTwoDimParityGame encNat :=
    ComputableInPolyTime.ite' (ComputableInPolyTime.binary_le' hm1 hm2) hm2 hm1
  exact (computableInPolyTime_parityAutomaton_mk
    (ComputableInPolyTime.unary_add' h3n hm)
    (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.unary_add' h2n hinit)
    hallTrans (ComputableInPolyTime.const 0) hmax).of_enc_eq fun G ↦ congrArg encParityAutomaton
      (ParityAutomaton.ext (buildH_numStates G).symm (buildH_alphabetSize G).symm
        (buildH_init G).symm (buildH_trans_eq G).symm
        (buildH_minPrio G).symm (buildH_maxPrio G).symm)

/-- Polynomial-time reduction from `GoodTwoDimParityGameWin` to `Simulation` (§3). -/
theorem goodTwoDimParityGameWin_polyTimeReducible_simulation :
    PolyTimeReducible encGoodTwoDimParityGame encSimInstance
      GoodTwoDimParityGameWin Simulation := by
  let f : GoodTwoDimParityGame → SimInstance := fun G ↦ ⟨buildH G.1, buildD G.1⟩
  refine ⟨f, ?_, ?_⟩
  · have hval : ComputableInPolyTime (fun G : GoodTwoDimParityGame ↦ G.1)
        encGoodTwoDimParityGame encTwoDimParityGame :=
      ComputableInPolyTime.of_eq fun _ ↦ rfl
    exact computableInPolyTime_simInstance_mk
      (computableInPolyTime_buildH.comp hval)
      (computableInPolyTime_buildD.comp hval)
  · intro G
    simp only [mem_goodTwoDimParityGameWin_iff, mem_simulation_iff, f]
    have hH := buildH_wellFormed G.2.1
    have hD := buildD_wellFormed G.2.1
    have hα : (buildH G.1).alphabetSize = (buildD G.1).alphabetSize := rfl
    constructor
    · intro heve
      exact ⟨hH, hD, hα, (simulates_buildH_buildD_iff_eveWins G.2.1).mpr heve⟩
    · rintro ⟨_, _, _, hsim⟩
      exact (simulates_buildH_buildD_iff_eveWins G.2.1).mp hsim

/-- **`Simulation` is `NP`-hard (§3, Theorem `thm:Sim-is-NP-hard`).** -/
theorem simulation_npHard : NPHard encSimInstance Simulation :=
  goodTwoDimParityGameWin_npHard.trans goodTwoDimParityGameWin_polyTimeReducible_simulation

/-- **Theorem `thm:Sim-is-NP-hard` (§3):** Deciding whether a parity automaton simulates another
is `NP`-complete. -/
theorem simulation_npComplete : NPComplete encSimInstance Simulation :=
  ⟨simulation_mem_NP, simulation_npHard⟩

end Papers.arxiv_2310_13498
