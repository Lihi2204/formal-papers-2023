module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Rincon Galeana, Ulrich Schmid,
   "Network Abstractions for Characterizing Communication Requirements in Asynchronous
   Distributed Systems", arXiv:2310.12615, https://arxiv.org/abs/2310.12615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12615.AlgFRRCore
import Mathlib.Data.Finset.Max

/-!
# Firing Rebels With Relay: Algorithm 2 Correctness and Relay Proofs

Main positive soundness theorems for Algorithm 2 (`alg:FRR`, `main.tex:534-555, 605-607`):
- `algFRR_correctness` (`lem:alg2corr`, `main.tex:534-544`): Algorithm 2 satisfies Correctness
  whenever `ST · G₁ · G₂ · G₃` is a finite communication abstraction where `S` is a
  `(2f + 1)`-strong root of `G₁`, `G₂` has a `(2f + 1)`-co-root of size `f + 1` w.r.t. every
  size-`f` set `B`, and `G₃` is `(2f + 1)`-strongly vertex connected.
- `algFRR_relay` (`lem:alg2rel`, `main.tex:546-555`): Algorithm 2 satisfies Relay on every
  Zeno-free run admitting an infinite dynamic network abstraction of `(2f + 1)`-strongly vertex
  connected graphs having `(2f + 1)`-co-roots of size `f + 1` w.r.t. every size-`f` set `B`.
- `algFRR_solvesFiringRebelsWithRelay`: sufficiency direction of `thm:firingrebelsrelay`
  (`main.tex:605-607`).
-/

public section

namespace Papers.arxiv_2310_12615

open Digraph Finset

universe u

section AlgFRRSoundness

variable {P : Type u}

/-- Helper: if `d ≤ dmax` and `wakeTime p ≤ dmax`, then `startChains (d + 1)` is contained in
`startChains dmax ∪ algFRRRecvStart p (deliveredAt ... dmax p)`. -/
private theorem algFRR_startChains_succ_sub_step {f : ℕ} {cfg : RunConfig P (AlgFRRMsg P)}
    {p : P} {d dmax : ℕ} (hle : d ≤ dmax) (hwake : cfg.env.wakeTime p ≤ dmax) :
    (runState (algFRR f) cfg (d + 1) p).startChains ⊆
      (runState (algFRR f) cfg dmax p).startChains ∪
        algFRRRecvStart p (deliveredAt (algFRR f) cfg dmax p) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [runState_succ]
    have hnw : ¬ (d < cfg.env.wakeTime p) := not_lt.mpr hwake
    simp only [hnw, ↓reduceIte, algFRR_step_startChains]
    exact Set.Subset.rfl
  · exact (algFRR_startChains_mono f cfg p (by omega)).trans Set.subset_union_left

/-- Helper: if `d ≤ dmax` and `wakeTime p ≤ dmax`, then `readyChains (d + 1)` is contained in
`readyChains dmax ∪ algFRRRecvReady p (deliveredAt ... dmax p)`. -/
private theorem algFRR_readyChains_succ_sub_step {f : ℕ} {cfg : RunConfig P (AlgFRRMsg P)}
    {p : P} {d dmax : ℕ} (hle : d ≤ dmax) (hwake : cfg.env.wakeTime p ≤ dmax) :
    (runState (algFRR f) cfg (d + 1) p).readyChains ⊆
      (runState (algFRR f) cfg dmax p).readyChains ∪
        algFRRRecvReady p (deliveredAt (algFRR f) cfg dmax p) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [runState_succ]
    have hnw : ¬ (d < cfg.env.wakeTime p) := not_lt.mpr hwake
    simp only [hnw, ↓reduceIte, algFRR_step_readyChains]
    exact Set.Subset.rfl
  · exact (algFRR_readyChains_mono f cfg p (by omega)).trans Set.subset_union_left

/-- **Unified 3-graph firing theorem for Algorithm 2**:
Given a set `S_wit` of correct processes already holding `wit = true` at ticks `readyTime s`,
a `(2f + 1)`-strong root `S_root` of `G₁` with `S_root \ B ⊆ S_wit`, a size-`f` superset
`B ⊇ cfg.byz` with a `(2f + 1)`-co-root `Q` of `G₂` (`#Q = f + 1`), a `(2f + 1)`-strongly vertex
connected graph `G₃`, and 3-graph causal realizations from `readyTime s` onward, every correct
process `v ∉ cfg.byz` eventually fires under Algorithm 2. -/
private theorem algFRR_fired_of_three_graphs [Finite P]
    {f : ℕ} {cfg : RunConfig P (AlgFRRMsg P)}
    (hawake : cfg.env.IsAwakeBeforeComm) (hbyz : #cfg.byz ≤ f)
    {B : Finset P} (hbyzB : cfg.byz ⊆ B) (hBcard : #B = f)
    {G₁ G₂ G₃ : Digraph P} {S_root S_wit : Finset P}
    (hsub_wit : ∀ s ∈ S_root, s ∉ B → s ∈ S_wit)
    (readyTime : P → ℕ)
    (hSwit_wit : ∀ s ∈ S_wit, (runState (algFRR f) cfg (readyTime s) s).wit = true)
    (hG₁_root : IsStrongRoot G₁ (2 * f + 1) S_root)
    {Q : Finset P} (hQcard : #Q = f + 1) (hQco : IsCoRoot G₂ (2 * f + 1) B Q)
    (hG₃_conn : IsStronglyVertexConnected G₃ (2 * f + 1))
    (hreal : ∀ s ∈ S_wit, ∀ w q v p₁ p₃,
      G₁.IsDipath s w p₁ → w ≠ q → G₂.Adj w q → G₃.IsDipath q v p₃ →
      HasThreeGraphRealization cfg.env.messages (readyTime s) p₁ w q p₃) :
    ∀ v, v ∉ cfg.byz → fired (algFRR f) cfg v := by
  classical
  have := Fintype.ofFinite P
  -- Step 1: Every `q ∈ Q` attains `ready = true` before a causal realization of any `p₃` in `G₃`.
  have hq_ready_before : ∀ q ∈ Q, ∀ v p₃, G₃.IsDipath q v p₃ →
      ∃ (ts₃ : Fin (p₃.length - 1) → ℕ),
        (∀ h₃ : 0 < p₃.length - 1,
          (runState (algFRR f) cfg (ts₃ ⟨0, h₃⟩) q).ready = true) ∧
        (p₃.length ≤ 1 → fired (algFRR f) cfg q) ∧
        (∀ j : Fin (p₃.length - 1),
          (p₃[j.1]'(by omega), p₃[j.1 + 1]'(by omega), ts₃ j) ∈ cfg.env.messages.domain) ∧
        (∀ (j : Fin (p₃.length - 1)) (hj : j.1 + 1 < p₃.length - 1),
          cfg.env.messages.schedule.deliver (p₃[j.1]'(by omega)) (p₃[j.1 + 1]'(by omega)) (ts₃ j) <
            (ts₃ ⟨j.1 + 1, hj⟩ : WithTop ℕ)) ∧
        (∀ h₃ : 0 < p₃.length - 1,
          cfg.env.messages.schedule.deliver (p₃[p₃.length - 2]'(by omega))
            (p₃[p₃.length - 1]'(by omega)) (ts₃ ⟨p₃.length - 2, by omega⟩) < ⊤) := by
    intro q hqQ v p₃ hp₃
    have hdeg := ((isCoRoot_iff_inDegree G₂ (2 * f + 1) B Q).mp hQco).2 q hqQ
    obtain ⟨Wset, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hdeg
    let ew : Fin (2 * f + 1) ≃ Wset := (Fintype.equivOfCardEq (by simp [hWcard])).symm
    let w : Fin (2 * f + 1) → P := fun i ↦ (ew i).1
    have hw_inj : Function.Injective w := fun i j h ↦ ew.injective (Subtype.ext h)
    have hw_prop : ∀ i, w i ∉ B ∧ w i ≠ q ∧ G₂.Adj (w i) q := fun i ↦ by
      have hm := hWsub (ew i).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    have hw_corr : ∀ i, w i ∉ cfg.byz := fun i h ↦ (hw_prop i).1 (hbyzB h)
    have hwi_deliver : ∀ i : Fin (2 * f + 1),
        ∃ (e_i : ℕ) (ts₃_i : Fin (p₃.length - 1) → ℕ),
          cfg.env.wakeTime q ≤ e_i ∧
          [w i] ∈ (runState (algFRR f) cfg (e_i + 1) q).startChains ∧
          (∀ h₃ : 0 < p₃.length - 1, e_i < ts₃_i ⟨0, h₃⟩) ∧
          (∀ j : Fin (p₃.length - 1),
            (p₃[j.1]'(by omega), p₃[j.1 + 1]'(by omega), ts₃_i j) ∈ cfg.env.messages.domain) ∧
          (∀ (j : Fin (p₃.length - 1)) (hj : j.1 + 1 < p₃.length - 1),
            cfg.env.messages.schedule.deliver (p₃[j.1]'(by omega)) (p₃[j.1 + 1]'(by omega))
              (ts₃_i j) < (ts₃_i ⟨j.1 + 1, hj⟩ : WithTop ℕ)) ∧
          (∀ h₃ : 0 < p₃.length - 1,
            cfg.env.messages.schedule.deliver (p₃[p₃.length - 2]'(by omega))
              (p₃[p₃.length - 1]'(by omega)) (ts₃_i ⟨p₃.length - 2, by omega⟩) < ⊤) := by
      intro i
      by_cases hwiS : w i ∈ S_wit
      · have htriv : G₁.IsDipath (w i) (w i) [w i] :=
          ⟨List.nodup_singleton _, rfl, rfl, List.isChain_singleton _⟩
        obtain ⟨_, t_mid, ts₃, -, -, -, -, hrt_le, hmid_mem, hmid_fin, hmid_lt3, h3mem, h3step,
            h3fin⟩ := (hasThreeGraphRealization_iff _ _ _ _ _ _).mp
          (hreal (w i) hwiS (w i) q v [w i] p₃ htriv (hw_prop i).2.1 (hw_prop i).2.2 hp₃)
        cases hdel : cfg.env.messages.schedule.deliver (w i) q t_mid with
        | top => rw [hdel] at hmid_fin; exact absurd hmid_fin (lt_irrefl _)
        | coe e_i =>
          have hwi_wit : (runState (algFRR f) cfg t_mid (w i)).wit = true :=
            algFRR_wit_mono f cfg (w i) hrt_le (hSwit_wit (w i) hwiS)
          have hwi_wake : cfg.env.wakeTime (w i) ≤ t_mid :=
            ((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ hmid_mem |>.1
          have hq_wake : cfg.env.wakeTime q ≤ e_i :=
            ((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ hmid_mem |>.2 e_i hdel
          have hsent : sentAt (algFRR f) cfg t_mid (w i) q =
              some ({[]}, if (runState (algFRR f) cfg t_mid (w i)).ready = true
                then {[]} else (runState (algFRR f) cfg t_mid (w i)).readyChains) := by
            rw [sentAt_of_not_mem_byz_of_le _ _ (hw_corr i) hwi_wake, algFRR_send_eq, hwi_wit]
            rfl
          have hdel_mem := mem_deliveredAt_of_sentAt hmid_mem hdel hsent
          have hchain_q : [w i] ∈ (runState (algFRR f) cfg (e_i + 1) q).startChains := by
            rw [runState_succ]
            have hnw : ¬ (e_i < cfg.env.wakeTime q) := not_lt.mpr hq_wake
            simp only [hnw, ↓reduceIte, algFRR_step_startChains]
            exact Or.inr ((mem_algFRRRecvStart_iff _ _ _).mpr ⟨w i, _, [], hdel_mem,
              Set.mem_singleton [], List.not_mem_nil, List.not_mem_nil, rfl⟩)
          refine ⟨e_i, ts₃, hq_wake, hchain_q, fun h₃ ↦ ?_, h3mem, h3step, h3fin⟩
          have hlt := hmid_lt3 h₃
          rw [hdel] at hlt
          exact WithTop.coe_lt_coe.mp hlt
      · have hwiR : w i ∉ S_root := fun h ↦ hwiS (hsub_wit (w i) h (hw_prop i).1)
        obtain ⟨P₁, hP₁, hP₁disj⟩ :=
          exists_good_paths_of_strongRoot (le_of_eq hBcard) hG₁_root (hw_prop i).1 hwiR
        choose s₁ hs₁R hs₁B hP₁dip hP₁corrB using hP₁
        have hP₁corr : ∀ j, ∀ x ∈ P₁ j, x ∉ cfg.byz := fun j x hx hxb ↦
          hP₁corrB j x hx (hbyzB hxb)
        have hs₁W : ∀ j, s₁ j ∈ S_wit := fun j ↦ hsub_wit (s₁ j) (hs₁R j) (hs₁B j)
        have hreal_j : ∀ j : Fin (f + 1),
            HasThreeGraphRealization cfg.env.messages (readyTime (s₁ j)) (P₁ j) (w i) q p₃ :=
          fun j ↦ hreal (s₁ j) (hs₁W j) (w i) q v (P₁ j) p₃ (hP₁dip j)
            (hw_prop i).2.1 (hw_prop i).2.2 hp₃
        choose ts₁ t_mid ts₃ hbase h1mem h1step h1lt_mid _ hmid_mem hmid_fin hmid_lt3 h3mem h3step
            h3fin using fun j ↦ (hasThreeGraphRealization_iff _ _ _ _ _ _).mp (hreal_j j)
        have hne_fin : (Finset.univ : Finset (Fin (f + 1))).Nonempty :=
          ⟨⟨0, Nat.zero_lt_succ f⟩, Finset.mem_univ _⟩
        obtain ⟨jstar, -, hjstar_max⟩ := Finset.exists_max_image Finset.univ t_mid hne_fin
        have hdj_ex : ∀ j : Fin (f + 1),
            ∃ dj : ℕ, dj < t_mid jstar ∧ cfg.env.wakeTime (w i) ≤ dj ∧
              ((runState (algFRR f) cfg (dj + 1) (w i)).wit = true ∨
                ∃ c ∈ (runState (algFRR f) cfg (dj + 1) (w i)).startChains,
                  c ≠ [] ∧ ∀ x ∈ c, x ∈ P₁ j ∧ x ≠ w i) := by
          intro j
          have hswi : s₁ j ≠ w i := fun h ↦ hwiS (h ▸ hs₁W j)
          have hlen1 : 2 ≤ (P₁ j).length := by
            rcases hPj : P₁ j with _ | ⟨a, rest⟩
            · have hh := (hP₁dip j).2.1; rw [hPj] at hh; cases hh
            rcases rest with _ | ⟨b, bs⟩
            · have h1 : a = s₁ j := Option.some.inj (by simpa [hPj] using (hP₁dip j).2.1)
              have h2 : a = w i := Option.some.inj (by simpa [hPj] using (hP₁dip j).2.2.1)
              exact absurd (h1.symm.trans h2) hswi
            · simp
          have hpne : P₁ j ≠ [] := by intro h; rw [h] at hlen1; simp at hlen1
          have hfirst : (P₁ j)[0]'(by omega) = s₁ j := by
            have h1 := List.head?_eq_some_head hpne
            rw [(hP₁dip j).2.1] at h1
            rw [← List.head_eq_getElem_zero hpne]
            exact (Option.some.inj h1).symm
          have hlast : (P₁ j)[(P₁ j).length - 1]'(by omega) = w i := by
            have h1 := List.getLast?_eq_some_getLast hpne
            rw [(hP₁dip j).2.2.1] at h1
            rw [← List.getLast_eq_getElem hpne]
            exact (Option.some.inj h1).symm
          have hlt_m := h1lt_mid j (by omega)
          cases hdl : cfg.env.messages.schedule.deliver ((P₁ j)[(P₁ j).length - 2]'(by omega))
              ((P₁ j)[(P₁ j).length - 1]'(by omega)) (ts₁ j ⟨(P₁ j).length - 2, by omega⟩) with
          | top => rw [hdl] at hlt_m; exact absurd hlt_m (not_lt_of_ge le_top)
          | coe dj =>
            have hdj_lt_j : dj < t_mid j := WithTop.coe_lt_coe.mp (hdl ▸ hlt_m)
            have hdj_lt : dj < t_mid jstar :=
              lt_of_lt_of_le hdj_lt_j (hjstar_max j (Finset.mem_univ j))
            have hdj_wake : cfg.env.wakeTime (w i) ≤ dj := by
              have hml := h1mem j ⟨(P₁ j).length - 2, by omega⟩
              have hidx : (P₁ j).length - 2 + 1 = (P₁ j).length - 1 := by omega
              have hml' : ((P₁ j)[(P₁ j).length - 2]'(by omega), w i,
                  ts₁ j ⟨(P₁ j).length - 2, by omega⟩) ∈ cfg.env.messages.domain := by
                simpa [hidx, hlast] using hml
              have hdl' : cfg.env.messages.schedule.deliver ((P₁ j)[(P₁ j).length - 2]'(by omega))
                  (w i) (ts₁ j ⟨(P₁ j).length - 2, by omega⟩) = (dj : WithTop ℕ) := by
                simpa [hlast] using hdl
              exact (((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ hml').2 dj hdl'
            have hprop := algFRR_start_chain_of_causal_path f cfg hawake (hP₁dip j).1 hlen1
              (hP₁corr j) (hfirst.symm ▸ hSwit_wit (s₁ j) (hs₁W j)) (hbase j ⟨0, by omega⟩)
              (h1mem j) (h1step j) hdl
            rw [hlast] at hprop
            exact ⟨dj, hdj_lt, hdj_wake, hprop⟩
        choose dj hdj_lt hdj_wake hdj_prop using hdj_ex
        have hwi_wit : (runState (algFRR f) cfg (t_mid jstar) (w i)).wit = true := by
          set dmax := Finset.univ.sup dj
          have hdmax_lt : dmax < t_mid jstar := by
            have h0 := hdj_lt ⟨0, Nat.zero_lt_succ f⟩
            have hle : dmax ≤ t_mid jstar - 1 := Finset.sup_le fun j _ ↦ by
              have := hdj_lt j; omega
            omega
          have hdmax_wake : cfg.env.wakeTime (w i) ≤ dmax :=
            (hdj_wake ⟨0, Nat.zero_lt_succ f⟩).trans (Finset.le_sup (Finset.mem_univ _))
          by_cases hex_wit : ∃ j, (runState (algFRR f) cfg (dj j + 1) (w i)).wit = true
          · obtain ⟨j, hwj⟩ := hex_wit
            exact algFRR_wit_mono f cfg (w i) (by have := hdj_lt j; omega) hwj
          · push Not at hex_wit
            have hc_ex : ∀ j, ∃ c ∈ (runState (algFRR f) cfg (dj j + 1) (w i)).startChains,
                c ≠ [] ∧ ∀ x ∈ c, x ∈ P₁ j ∧ x ≠ w i := fun j ↦
              (hdj_prop j).resolve_left (hex_wit j)
            choose c hc_mem hc_ne hc_sub using hc_ex
            have hdisj : HasDisjointChains (f + 1)
                ((runState (algFRR f) cfg dmax (w i)).startChains ∪
                  algFRRRecvStart (w i) (deliveredAt (algFRR f) cfg dmax (w i))) := by
              rw [hasDisjointChains_iff]
              refine ⟨c, fun j ↦ ⟨?_, hc_ne j⟩, fun j₁ j₂ hjne x hx₁ hx₂ ↦ ?_⟩
              · exact algFRR_startChains_succ_sub_step
                  (Finset.le_sup (Finset.mem_univ j)) hdmax_wake (hc_mem j)
              · exact (hc_sub j₁ x hx₁).2 (hP₁disj hjne x (hc_sub j₁ x hx₁).1 (hc_sub j₂ x hx₂).1)
            have hwit_succ : (runState (algFRR f) cfg (dmax + 1) (w i)).wit = true := by
              rw [runState_succ]
              have hnw : ¬ (dmax < cfg.env.wakeTime (w i)) := not_lt.mpr hdmax_wake
              simp only [hnw, ↓reduceIte]
              exact (algFRR_step_wit_iff f (w i) _ _ _).mpr (Or.inr (Or.inr (Or.inr hdisj)))
            exact algFRR_wit_mono f cfg (w i) (by omega) hwit_succ
        cases hdel : cfg.env.messages.schedule.deliver (w i) q (t_mid jstar) with
        | top =>
          have hfin_j := hmid_fin jstar
          rw [hdel] at hfin_j
          exact absurd hfin_j (lt_irrefl _)
        | coe e_i =>
          have hwi_wake : cfg.env.wakeTime (w i) ≤ t_mid jstar :=
            ((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ (hmid_mem jstar) |>.1
          have hq_wake : cfg.env.wakeTime q ≤ e_i :=
            ((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ (hmid_mem jstar) |>.2 e_i hdel
          have hsent : sentAt (algFRR f) cfg (t_mid jstar) (w i) q =
              some ({[]}, if (runState (algFRR f) cfg (t_mid jstar) (w i)).ready = true
                then {[]} else (runState (algFRR f) cfg (t_mid jstar) (w i)).readyChains) := by
            rw [sentAt_of_not_mem_byz_of_le _ _ (hw_corr i) hwi_wake, algFRR_send_eq, hwi_wit]
            rfl
          have hdel_mem := mem_deliveredAt_of_sentAt (hmid_mem jstar) hdel hsent
          have hchain_q : [w i] ∈ (runState (algFRR f) cfg (e_i + 1) q).startChains := by
            rw [runState_succ]
            have hnw : ¬ (e_i < cfg.env.wakeTime q) := not_lt.mpr hq_wake
            simp only [hnw, ↓reduceIte, algFRR_step_startChains]
            exact Or.inr ((mem_algFRRRecvStart_iff _ _ _).mpr ⟨w i, _, [], hdel_mem,
              Set.mem_singleton [], List.not_mem_nil, List.not_mem_nil, rfl⟩)
          refine ⟨e_i, ts₃ jstar, hq_wake, hchain_q, fun h₃ ↦ ?_,
            h3mem jstar, h3step jstar, h3fin jstar⟩
          have hlt := hmid_lt3 jstar h₃
          rw [hdel] at hlt
          exact WithTop.coe_lt_coe.mp hlt
    choose e_i ts₃_i he_wake he_chain he_lt3 h3mem h3step h3fin using hwi_deliver
    have hne_2f : (Finset.univ : Finset (Fin (2 * f + 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    set emax : ℕ := Finset.univ.sup e_i
    have hemax_wake : cfg.env.wakeTime q ≤ emax :=
      (he_wake ⟨0, by omega⟩).trans (Finset.le_sup (Finset.mem_univ _))
    have hq_ready_emax : (runState (algFRR f) cfg (emax + 1) q).ready = true := by
      rw [runState_succ]
      have hnw : ¬ (emax < cfg.env.wakeTime q) := not_lt.mpr hemax_wake
      simp only [hnw, ↓reduceIte]
      refine (algFRR_step_ready_iff f q _ _ _).mpr (Or.inr (Or.inr ?_))
      rw [hasDisjointChains_iff]
      refine ⟨fun i ↦ [w i], fun i ↦ ⟨?_, List.cons_ne_nil _ _⟩, fun i j hij x hx₁ hx₂ ↦ ?_⟩
      · exact algFRR_startChains_succ_sub_step (Finset.le_sup (Finset.mem_univ i)) hemax_wake
          (he_chain i)
      · simp only [List.mem_singleton] at hx₁ hx₂
        exact hij (hw_inj (hx₁.symm.trans hx₂))
    by_cases hlen3 : 0 < p₃.length - 1
    · obtain ⟨istar, -, histar_max⟩ :=
        Finset.exists_max_image Finset.univ (fun i ↦ ts₃_i i ⟨0, hlen3⟩) hne_2f
      refine ⟨ts₃_i istar, fun _ ↦ ?_, fun hle ↦ absurd hlen3 (by omega),
        h3mem istar, h3step istar, h3fin istar⟩
      have hemax_lt : emax < ts₃_i istar ⟨0, hlen3⟩ := by
        have h0 := he_lt3 ⟨0, by omega⟩ hlen3
        have hpos : 0 < ts₃_i istar ⟨0, hlen3⟩ :=
          lt_of_lt_of_le (Nat.zero_le _ |>.trans_lt h0)
            (histar_max ⟨0, by omega⟩ (Finset.mem_univ _))
        have hle : emax ≤ ts₃_i istar ⟨0, hlen3⟩ - 1 := Finset.sup_le fun i _ ↦ by
          have hi := he_lt3 i hlen3
          have hm := histar_max i (Finset.mem_univ i)
          omega
        omega
      exact algFRR_ready_mono f cfg q (by omega) hq_ready_emax
    · let i0 : Fin (2 * f + 1) := ⟨0, by omega⟩
      refine ⟨ts₃_i i0, fun h₃ ↦ absurd h₃ hlen3, fun _ ↦ ?_, h3mem i0, h3step i0, h3fin i0⟩
      exact (fired_iff _ _ _).mpr ⟨emax + 1,
        (firedAt_iff _ _ _ _).mpr (by rw [algFRR_hasFired_eq]; exact hq_ready_emax)⟩
  -- Step 2: Every correct process `v ∉ cfg.byz` fires (uniformly handling all `v ∉ Q`).
  intro v hvB
  by_cases hvQ : v ∈ Q
  · have htriv : G₃.IsDipath v v [v] :=
      ⟨List.nodup_singleton v, rfl, rfl, List.isChain_singleton v⟩
    obtain ⟨_, -, hfired, -, -, -⟩ := hq_ready_before v hvQ v [v] htriv
    exact hfired (by simp)
  · have hcard_G3 : 2 * f + 1 < Fintype.card P := hG₃_conn.lt_fintype_card
    have hsub_compl : cfg.byz ⊆ (Finset.univ.erase v) \ Q := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ hvB (h ▸ hx), Finset.mem_univ x⟩,
        fun hxQ ↦ Finset.disjoint_left.mp ((isCoRoot_iff _ _ _ _).mp hQco).1 hxQ (hbyzB hx)⟩
    have hcard_compl : f ≤ #((Finset.univ.erase v) \ Q) := by
      have hQsub : Q ⊆ Finset.univ.erase v := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hvQ (h ▸ hx), Finset.mem_univ x⟩
      have hs := Finset.card_sdiff_add_card_eq_card hQsub
      have he : #(Finset.univ.erase v) = Fintype.card P - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      omega
    have hdiff : f - #cfg.byz ≤ #(((Finset.univ.erase v) \ Q) \ cfg.byz) := by
      have := Finset.card_sdiff_add_card_eq_card hsub_compl
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff
    let B' : Finset P := cfg.byz ∪ T
    have hdisj_bT : Disjoint cfg.byz T := Finset.disjoint_sdiff.mono_right hTsub
    have hB'card : #B' = f := by
      rw [Finset.card_union_of_disjoint hdisj_bT, hTcard]; omega
    have hB'sub : B' ⊆ (Finset.univ.erase v) \ Q :=
      Finset.union_subset hsub_compl (hTsub.trans Finset.sdiff_subset)
    have hdisj_QB' : Disjoint Q B' :=
      Finset.disjoint_left.mpr fun x hxQ hxB' ↦ (Finset.mem_sdiff.mp (hB'sub hxB')).2 hxQ
    have hvQB' : v ∉ Q ∪ B' := by
      rw [Finset.mem_union]; push Not
      exact ⟨hvQ, fun hvB'' ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB'sub hvB'')).1).1 rfl⟩
    have hQB'card : #(Q ∪ B') = 2 * f + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_QB', hQcard, hB'card]; omega
    have hQB'root : IsStrongRoot G₃ (2 * f + 1) (Q ∪ B') := by
      rw [isStrongRoot_iff]
      intro u hu
      exact source_lemma hG₃_conn hQB'card hu
    obtain ⟨R', hR', hR'disj⟩ := exists_good_paths_of_strongRoot (le_of_eq hB'card) hQB'root
      (fun h ↦ hvQB' (Finset.mem_union_right Q h)) hvQB'
    choose qr hqrQB hqrB' hR'dip hR'corrB' using hR'
    have hqrQ : ∀ r, qr r ∈ Q := fun r ↦
      (Finset.mem_union.mp (hqrQB r)).resolve_right (hqrB' r)
    have hR'corr : ∀ r, ∀ x ∈ R' r, x ∉ cfg.byz := fun r x hx hxbyz ↦
      hR'corrB' r x hx (Finset.mem_union_left T hxbyz)
    have hready_r : ∀ r : Fin (f + 1),
        ∃ dr : ℕ, cfg.env.wakeTime v ≤ dr ∧
          ((runState (algFRR f) cfg (dr + 1) v).ready = true ∨
            ∃ c ∈ (runState (algFRR f) cfg (dr + 1) v).readyChains,
              c ≠ [] ∧ ∀ x ∈ c, x ∈ R' r ∧ x ≠ v) := by
      intro r
      obtain ⟨ts₃, hq_rdy, -, h3mem, h3step, h3fin⟩ := hq_ready_before (qr r) (hqrQ r) v (R' r)
        (hR'dip r)
      have hqv : qr r ≠ v := fun h ↦ hvQ (h ▸ hqrQ r)
      have hlen3 : 2 ≤ (R' r).length := by
        rcases hRr : R' r with _ | ⟨a, rest⟩
        · have hh := (hR'dip r).2.1; rw [hRr] at hh; cases hh
        rcases rest with _ | ⟨b, bs⟩
        · have h1 : a = qr r := Option.some.inj (by simpa [hRr] using (hR'dip r).2.1)
          have h2 : a = v := Option.some.inj (by simpa [hRr] using (hR'dip r).2.2.1)
          exact absurd (h1.symm.trans h2) hqv
        · simp
      have hrne : R' r ≠ [] := by intro h; rw [h] at hlen3; simp at hlen3
      have hfirst : (R' r)[0]'(by omega) = qr r := by
        have h1 := List.head?_eq_some_head hrne
        rw [(hR'dip r).2.1] at h1
        rw [← List.head_eq_getElem_zero hrne]
        exact (Option.some.inj h1).symm
      have hlast : (R' r)[(R' r).length - 1]'(by omega) = v := by
        have h1 := List.getLast?_eq_some_getLast hrne
        rw [(hR'dip r).2.2.1] at h1
        rw [← List.getLast_eq_getElem hrne]
        exact (Option.some.inj h1).symm
      have hfin' := h3fin (by omega)
      cases hdl : cfg.env.messages.schedule.deliver ((R' r)[(R' r).length - 2]'(by omega))
          ((R' r)[(R' r).length - 1]'(by omega)) (ts₃ ⟨(R' r).length - 2, by omega⟩) with
      | top => rw [hdl] at hfin'; exact absurd hfin' (lt_irrefl _)
      | coe dr =>
        have hdr_wake : cfg.env.wakeTime v ≤ dr := by
          have hml := h3mem ⟨(R' r).length - 2, by omega⟩
          have hidx : (R' r).length - 2 + 1 = (R' r).length - 1 := by omega
          have hml' : ((R' r)[(R' r).length - 2]'(by omega), v,
              ts₃ ⟨(R' r).length - 2, by omega⟩) ∈ cfg.env.messages.domain := by
            simpa [hidx, hlast] using hml
          have hdl' : cfg.env.messages.schedule.deliver ((R' r)[(R' r).length - 2]'(by omega))
              v (ts₃ ⟨(R' r).length - 2, by omega⟩) = (dr : WithTop ℕ) := by
            simpa [hlast] using hdl
          exact (((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ hml').2 dr hdl'
        have hprop := algFRR_ready_chain_of_causal_path f cfg hawake (hR'dip r).1 hlen3
          (hR'corr r) (hfirst.symm ▸ hq_rdy (by omega)) (le_refl _) h3mem h3step hdl
        rw [hlast] at hprop
        exact ⟨dr, hdr_wake, hprop⟩
    choose dr hdr_wake hdr_prop using hready_r
    set dmax := Finset.univ.sup dr
    have hdmax_wake : cfg.env.wakeTime v ≤ dmax :=
      (hdr_wake ⟨0, Nat.zero_lt_succ f⟩).trans (Finset.le_sup (Finset.mem_univ _))
    by_cases hex_r : ∃ r, (runState (algFRR f) cfg (dr r + 1) v).ready = true
    · obtain ⟨r, hrr⟩ := hex_r
      exact (fired_iff _ _ _).mpr ⟨dr r + 1,
        (firedAt_iff _ _ _ _).mpr (by rw [algFRR_hasFired_eq]; exact hrr)⟩
    · push Not at hex_r
      have hc_ex : ∀ r, ∃ c ∈ (runState (algFRR f) cfg (dr r + 1) v).readyChains,
          c ≠ [] ∧ ∀ x ∈ c, x ∈ R' r ∧ x ≠ v := fun r ↦
        (hdr_prop r).resolve_left (hex_r r)
      choose c hc_mem hc_ne hc_sub using hc_ex
      refine (fired_iff _ _ _).mpr ⟨dmax + 1, (firedAt_iff _ _ _ _).mpr ?_⟩
      rw [algFRR_hasFired_eq, runState_succ]
      have hnw : ¬ (dmax < cfg.env.wakeTime v) := not_lt.mpr hdmax_wake
      simp only [hnw, ↓reduceIte]
      refine (algFRR_step_ready_iff f v _ _ _).mpr (Or.inr (Or.inl ?_))
      rw [hasDisjointChains_iff]
      refine ⟨c, fun r ↦ ⟨?_, hc_ne r⟩, fun r₁ r₂ hrne x hx₁ hx₂ ↦ ?_⟩
      · exact algFRR_readyChains_succ_sub_step (Finset.le_sup (Finset.mem_univ r))
          hdmax_wake (hc_mem r)
      · exact (hc_sub r₁ x hx₁).2 (hR'disj hrne x (hc_sub r₁ x hx₁).1 (hc_sub r₂ x hx₂).1)

/-! ### Main lemmas for Algorithm 2 (`lem:alg2corr`, `lem:alg2rel`, sufficiency) -/

/-- **Lemma `lem:alg2corr` (`main.tex:534-544`)**:
Algorithm 2 (`algFRR`) satisfies Correctness for any run whose run fragment admits a finite
communication abstraction `ST · G₁ · G₂ · G₃` where the `START` participating set `S` is a
`(2f + 1)`-strong root of `G₁`, `G₂` has a `(2f + 1)`-co-root of size `f + 1` w.r.t. every
size-`f` set `B`, and `G₃` is `(2f + 1)`-strongly vertex connected. -/
theorem algFRR_correctness [Finite P] (f : ℕ) (cfg : RunConfig P (AlgFRRMsg P))
    (hawake : cfg.env.IsAwakeBeforeComm) (hbyz : #cfg.byz ≤ f)
    {G₁ G₂ G₃ : Digraph P} {S : Finset P}
    (hS : (S : Set P) = cfg.env.startSched.participating)
    (habs : IsFiniteCommAbstraction cfg.env.toRunFragment
      [.event .start, .network G₁, .network G₂, .network G₃])
    (hG₁_root : IsStrongRoot G₁ (2 * f + 1) S)
    (hG₂_coroot : ∀ B : Finset P, #B = f → ∃ Q : Finset P, #Q = f + 1 ∧
      IsCoRoot G₂ (2 * f + 1) B Q)
    (hG₃_conn : IsStronglyVertexConnected G₃ (2 * f + 1)) :
    SatisfiesCorrectness (algFRR f) cfg f := by
  classical
  have := Fintype.ofFinite P
  rw [satisfiesCorrectness_iff]
  intro hcard
  have hScard : 2 * f + 1 ≤ #S := by
    rw [← hS, Set.ncard_coe_finset] at hcard
    exact hcard
  have hcardP : f ≤ Fintype.card P := by
    have : #S ≤ Fintype.card P := Finset.card_le_univ S
    omega
  have hdiff : f - #cfg.byz ≤ #(Finset.univ \ cfg.byz) := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ cfg.byz)
    rw [Finset.card_univ] at this
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff
  let B : Finset P := cfg.byz ∪ T
  have hbyzB : cfg.byz ⊆ B := Finset.subset_union_left
  have hBcard : #B = f := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hTsub), hTcard]
    omega
  obtain ⟨Q, hQcard, hQco⟩ := hG₂_coroot B hBcard
  let S_wit : Finset P := S \ cfg.byz
  have htim_ex : ∀ s : P,
      ∃ t_f : ℕ, s ∈ S_wit → ∃ t_i, cfg.env.startSched.timing s = some (t_i, t_f) := by
    intro s
    by_cases hs : s ∈ S_wit
    · have hsS : s ∈ cfg.env.startSched.participating := hS ▸ (Finset.mem_sdiff.mp hs).1
      obtain ⟨t_i, t_f, htim⟩ := (EventSchedule.mem_participating_iff _ _).mp hsS
      exact ⟨t_f, fun _ ↦ ⟨t_i, htim⟩⟩
    · exact ⟨0, fun h ↦ absurd h hs⟩
  choose tf htf using htim_ex
  let readyTime : P → ℕ := fun s ↦ tf s + 1
  have hSwit_wit : ∀ s ∈ S_wit, (runState (algFRR f) cfg (readyTime s) s).wit = true := by
    intro s hs
    obtain ⟨t_i, htim⟩ := htf s hs
    simp only [readyTime]
    rw [runState_succ]
    have hnw : ¬ (tf s < cfg.env.wakeTime s) :=
      not_lt.mpr (((CommEnv.isAwakeBeforeComm_iff _).mp hawake).1 s t_i (tf s) htim)
    simp only [hnw, ↓reduceIte]
    have hwit : cfg.env.witnessStartAt (tf s) s = true :=
      (CommEnv.witnessStartAt_eq_true_iff _ _ _).mpr ⟨t_i, htim⟩
    exact (algFRR_step_wit_iff f s _ _ _).mpr (Or.inr (Or.inr (Or.inl hwit)))
  exact algFRR_fired_of_three_graphs hawake hbyz hbyzB hBcard
    (fun s hs hB ↦ Finset.mem_sdiff.mpr ⟨hs, fun h ↦ hB (hbyzB h)⟩)
    readyTime hSwit_wit hG₁_root hQcard hQco hG₃_conn
    (fun s hs w q v p₁ p₃ hp₁ hwq hadj hp₃ ↦ by
      obtain ⟨t_i, htim⟩ := htf s hs
      exact hasThreeGraphRealization_of_commAbs habs htim hp₁ hwq hadj hp₃)

/-- **Lemma `lem:alg2rel` (`main.tex:546-555`)**:
Algorithm 2 (`algFRR`) satisfies Relay for any Zeno-free run (with processes awake before
communication and `#cfg.byz ≤ f`) whose message fragment admits a dynamic network abstraction
`Gseq` in which every `Gseq i` is `(2f + 1)`-strongly vertex connected and has a
`(2f + 1)`-co-root of size `f + 1` w.r.t. every size-`f` set `B`. -/
theorem algFRR_relay [Finite P] (f : ℕ) (cfg : RunConfig P (AlgFRRMsg P))
    (hawake : cfg.env.IsAwakeBeforeComm) (hbyz : #cfg.byz ≤ f)
    {Gseq : ℕ → Digraph P}
    (habs : IsDynamicNetworkAbstraction cfg.env.messages Gseq)
    (hconn : ∀ i : ℕ, IsStronglyVertexConnected (Gseq i) (2 * f + 1))
    (hcoroot : ∀ i : ℕ, ∀ B : Finset P, #B = f →
      ∃ Q : Finset P, #Q = f + 1 ∧ IsCoRoot (Gseq i) (2 * f + 1) B Q) :
    SatisfiesRelay (algFRR f) cfg := by
  classical
  have := Fintype.ofFinite P
  rw [satisfiesRelay_iff]
  rintro ⟨p_init, hp_corr, hp_fired⟩
  obtain ⟨t_init, ht_init⟩ := (fired_iff _ _ _).mp hp_fired
  have hex_rdy : ∃ t : ℕ, ∃ p, p ∉ cfg.byz ∧ (runState (algFRR f) cfg t p).ready = true :=
    ⟨t_init, p_init, hp_corr, by
      have h := (firedAt_iff _ _ _ _).mp ht_init
      rwa [algFRR_hasFired_eq] at h⟩
  set t₀ : ℕ := Nat.find hex_rdy with ht₀_def
  obtain ⟨p₀, hp₀B, hp₀_rdy⟩ := Nat.find_spec hex_rdy
  rw [← ht₀_def] at hp₀_rdy
  have ht₀_min : ∀ s < t₀, ∀ q, q ∉ cfg.byz → (runState (algFRR f) cfg s q).ready = false := by
    intro s hs q hqB
    have hnot : ¬ (runState (algFRR f) cfg s q).ready = true := fun h ↦
      Nat.find_min hex_rdy hs ⟨q, hqB, h⟩
    exact Bool.eq_false_iff.mpr hnot
  cases ht₀_eq : t₀ with
  | zero =>
    rw [ht₀_eq, runState_zero, algFRR_init_ready] at hp₀_rdy
    cases hp₀_rdy
  | succ t' =>
    rw [ht₀_eq] at hp₀_rdy ht₀_min
    have hV_hits : ∀ s ≤ t', ∀ q, q ∉ cfg.byz →
        ∀ c ∈ (runState (algFRR f) cfg s q).readyChains, ∃ b ∈ cfg.byz, b ∈ c := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        intro hs q hqB c hc
        cases s with
        | zero =>
          rw [runState_zero, algFRR_init_readyChains] at hc
          exact hc.elim
        | succ s' =>
          rw [runState_succ] at hc
          split_ifs at hc with hw
          · rw [algFRR_init_readyChains] at hc; exact hc.elim
          · rw [algFRR_step_readyChains] at hc
            rcases hc with hc | hc
            · exact ih s' (Nat.lt_succ_self s') (by omega) q hqB c hc
            · obtain ⟨sendid, msg, c₀, hdel, hc₀, -, -, rfl⟩ :=
                (mem_algFRRRecvReady_iff _ _ _).mp hc
              by_cases hsB : sendid ∈ cfg.byz
              · exact ⟨sendid, hsB, by simp⟩
              · obtain ⟨t_s, hts, -, -, hsent⟩ := (mem_deliveredAt_iff _ _ _ _ _ _).mp hdel
                by_cases hsw : t_s < cfg.env.wakeTime sendid
                · rw [sentAt_of_not_mem_byz_of_lt _ _ hsB hsw] at hsent; cases hsent
                · rw [sentAt_of_not_mem_byz_of_le _ _ hsB (not_lt.mp hsw), algFRR_send_eq] at hsent
                  have hmsg := Option.some.inj hsent
                  rw [← hmsg] at hc₀
                  simp only [ht₀_min t_s (by omega) sendid hsB, Bool.false_eq_true,
                    ↓reduceIte] at hc₀
                  obtain ⟨b, hbB, hbc⟩ := ih t_s (by omega) (by omega) sendid hsB c₀ hc₀
                  exact ⟨b, hbB, List.mem_append_left _ hbc⟩
    have hV'_hits : ∀ c ∈ (runState (algFRR f) cfg t' p₀).readyChains ∪
        algFRRRecvReady p₀ (deliveredAt (algFRR f) cfg t' p₀), ∃ b ∈ cfg.byz, b ∈ c := by
      intro c hc
      rcases hc with hc | hc
      · exact hV_hits t' (le_refl _) p₀ hp₀B c hc
      · obtain ⟨sendid, msg, c₀, hdel, hc₀, -, -, rfl⟩ :=
          (mem_algFRRRecvReady_iff _ _ _).mp hc
        by_cases hsB : sendid ∈ cfg.byz
        · exact ⟨sendid, hsB, by simp⟩
        · obtain ⟨t_s, hts, -, -, hsent⟩ := (mem_deliveredAt_iff _ _ _ _ _ _).mp hdel
          by_cases hsw : t_s < cfg.env.wakeTime sendid
          · rw [sentAt_of_not_mem_byz_of_lt _ _ hsB hsw] at hsent; cases hsent
          · rw [sentAt_of_not_mem_byz_of_le _ _ hsB (not_lt.mp hsw), algFRR_send_eq] at hsent
            have hmsg := Option.some.inj hsent
            rw [← hmsg] at hc₀
            simp only [ht₀_min t_s (by omega) sendid hsB, Bool.false_eq_true, ↓reduceIte] at hc₀
            obtain ⟨b, hbB, hbc⟩ := hV_hits t_s (by omega) sendid hsB c₀ hc₀
            exact ⟨b, hbB, List.mem_append_left _ hbc⟩
    have hnoV1 : ¬ HasDisjointChains (f + 1) ((runState (algFRR f) cfg t' p₀).readyChains ∪
        algFRRRecvReady p₀ (deliveredAt (algFRR f) cfg t' p₀)) :=
      not_hasDisjointChains_of_forall_hits (by omega) hV'_hits
    rw [runState_succ] at hp₀_rdy
    have hnw : ¬ (t' < cfg.env.wakeTime p₀) := by
      intro hlt
      simp only [hlt, ↓reduceIte, algFRR_init_ready] at hp₀_rdy
      cases hp₀_rdy
    simp only [hnw, ↓reduceIte] at hp₀_rdy
    have hH2 : HasDisjointChains (2 * f + 1)
        (runState (algFRR f) cfg (t' + 1) p₀).startChains := by
      rw [runState_succ]
      simp only [hnw, ↓reduceIte, algFRR_step_startChains]
      rcases (algFRR_step_ready_iff f p₀ _ _ _).mp hp₀_rdy with hr_prev | hV1 | hH2'
      · rw [ht₀_min t' (Nat.lt_succ_self t') p₀ hp₀B] at hr_prev; cases hr_prev
      · exact absurd hV1 hnoV1
      · exact hH2'
    obtain ⟨c, hc, hc_disj⟩ := (hasDisjointChains_iff _ _).mp hH2
    let bad : Finset (Fin (2 * f + 1)) := Finset.univ.filter fun i ↦ ∃ b ∈ cfg.byz, b ∈ c i
    let good : Finset (Fin (2 * f + 1)) := Finset.univ.filter fun i ↦ ∀ b ∈ cfg.byz, b ∉ c i
    have hbad_le : #bad ≤ #cfg.byz := by
      have hex : ∀ i ∈ bad, ∃ b ∈ cfg.byz, b ∈ c i := fun i hi ↦ by
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
      let pick : Fin (2 * f + 1) → P := fun i ↦ if hi : i ∈ bad then (hex i hi).choose else p₀
      have hmaps : ∀ i ∈ bad, pick i ∈ cfg.byz := fun i hi ↦ by
        simp only [pick, hi, ↓reduceDIte]; exact (hex i hi).choose_spec.1
      have hinj : Set.InjOn pick ↑bad := by
        intro i hi j hj heq
        by_contra hne
        have hi' : i ∈ bad := hi
        have hj' : j ∈ bad := hj
        have h1 : pick i ∈ c i := by
          simp only [pick, hi', ↓reduceDIte]; exact (hex i hi').choose_spec.2
        have h2 : pick i ∈ c j := heq ▸ by
          simp only [pick, hj', ↓reduceDIte]; exact (hex j hj').choose_spec.2
        exact hc_disj hne h1 h2
      exact Finset.card_le_card_of_injOn pick hmaps hinj
    have hpart : #bad + #good = 2 * f + 1 := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * f + 1)))) (p := fun i ↦ ∃ b ∈ cfg.byz, b ∈ c i)
      have hgeq : good = Finset.univ.filter fun i ↦ ¬ ∃ b ∈ cfg.byz, b ∈ c i := by
        ext i; simp [good]
      rw [← hgeq] at h1
      simpa [bad] using h1
    have hgood_ge : f + 1 ≤ #good := by omega
    obtain ⟨Gset, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hgood_ge
    let eg : Fin (f + 1) ≃ Gset := (Fintype.equivOfCardEq (by simp [hGcard])).symm
    have hw_ex : ∀ j : Fin (f + 1),
        ∃ w ∈ c (eg j).1, w ∉ cfg.byz ∧ (runState (algFRR f) cfg (t' + 1) w).wit = true := by
      intro j
      have hnob : ¬ ∃ b ∈ cfg.byz, b ∈ c (eg j).1 := by
        have hg := hGsub (eg j).2
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rintro ⟨b, hbB, hbc⟩; exact hg b hbB hbc
      exact (algFRR_startChains_origin_invariant f cfg (t' + 1) p₀ hp₀B (c (eg j).1)
        (hc (eg j).1).1).resolve_left hnob
    choose w hw_mem hw_corr hw_wit using hw_ex
    have hw_inj : Function.Injective w := by
      intro j₁ j₂ heq
      by_contra hne
      have hene : (eg j₁).1 ≠ (eg j₂).1 := fun h ↦ hne (eg.injective (Subtype.ext h))
      exact hc_disj hene (hw_mem j₁) (heq ▸ hw_mem j₂)
    let S_wit : Finset P := Finset.univ.image w
    have hSwit_card : #S_wit = f + 1 := by
      rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
    have hSwit_corr : ∀ s ∈ S_wit, s ∉ cfg.byz := by
      intro s hs
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
      exact hw_corr j
    have hSwit_wit : ∀ s ∈ S_wit, (runState (algFRR f) cfg (t' + 1) s).wit = true := by
      intro s hs
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
      exact hw_wit j
    let shift : ℕ := t' + 1
    have hshift : IsDynamicNetworkAbstraction (cfg.env.messages.after t')
        (fun i ↦ Gseq (shift + i)) :=
      isDynamicNetworkAbstraction_shift_after habs
        (fun n v ↦ (hconn n).exists_inNeighbor (by omega) v) t'
    have hfin3 : IsFiniteNetworkAbstraction (cfg.env.messages.after t')
        [Gseq shift, Gseq (shift + 1), Gseq (shift + 2)] := by
      have h3 := ((isDynamicNetworkAbstraction_iff _ _).mp hshift) 3
      simpa [List.ofFn_succ, List.ofFn_zero] using h3
    have hcard_P : 2 * f + 1 < Fintype.card P := (hconn shift).lt_fintype_card
    have hbyz_sub : cfg.byz ⊆ Finset.univ \ S_wit := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxS ↦ hSwit_corr x hxS hx⟩
    have hcard_compl : f ≤ #(Finset.univ \ S_wit) := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S_wit)
      rw [Finset.card_univ, hSwit_card] at this
      omega
    have hdiff : f - #cfg.byz ≤ #((Finset.univ \ S_wit) \ cfg.byz) := by
      have := Finset.card_sdiff_add_card_eq_card hbyz_sub
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff
    let B : Finset P := cfg.byz ∪ T
    have hbyzB : cfg.byz ⊆ B := Finset.subset_union_left
    have hBcard : #B = f := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hTsub), hTcard]; omega
    have hB_sub : B ⊆ Finset.univ \ S_wit :=
      Finset.union_subset hbyz_sub (hTsub.trans Finset.sdiff_subset)
    have hdisj_SB : Disjoint S_wit B :=
      Finset.disjoint_left.mpr fun x hxS hxB ↦ (Finset.mem_sdiff.mp (hB_sub hxB)).2 hxS
    let S_root : Finset P := S_wit ∪ B
    have hSroot_card : #S_root = 2 * f + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_SB, hSwit_card, hBcard]; omega
    have hG₁_root : IsStrongRoot (Gseq shift) (2 * f + 1) S_root := by
      rw [isStrongRoot_iff]
      intro u hu
      exact source_lemma (hconn shift) hSroot_card hu
    obtain ⟨Q, hQcard, hQco⟩ := hcoroot (shift + 1) B hBcard
    exact algFRR_fired_of_three_graphs hawake hbyz hbyzB hBcard
      (fun s hs hB_not ↦ (Finset.mem_union.mp hs).resolve_right hB_not)
      (fun _ ↦ t' + 1) hSwit_wit hG₁_root hQcard hQco (hconn (shift + 2))
      (fun _ _ _ _ _ _ _ hp₁ hwq hadj hp₃ ↦
        hasThreeGraphRealization_of_netAbs_after hfin3 hp₁ hwq hadj hp₃)

/-- **Sufficiency half of `thm:firingrebelsrelay` (`main.tex:605-607`)**:
If every admissible environment is Zeno-free, awake before communication, and admits a dynamic
network abstraction `G^ω` where `G` is `(2f + 1)`-strongly vertex connected and has a
`(2f + 1)`-co-root of size `f + 1` w.r.t. every size-`f` set `B` (plus `ST · G · G · G` when
`2f + 1 ≤ #S`), then Algorithm 2 (`algFRR`) solves Firing Rebels with Relay in `sys`. -/
theorem algFRR_solvesFiringRebelsWithRelay [Finite P] (sys : UniformByzantineSystem P)
    (hawake : ∀ env ∈ sys.envs, env.IsAwakeBeforeComm)
    (hgraph : ∀ env ∈ sys.envs,
      ∃ G : Digraph P,
        IsStronglyVertexConnected G (2 * sys.f + 1) ∧
        (∀ B : Finset P, #B = sys.f → ∃ Q : Finset P, #Q = sys.f + 1 ∧
          IsCoRoot G (2 * sys.f + 1) B Q) ∧
        IsDynamicNetworkAbstraction env.messages (fun _ ↦ G) ∧
        (2 * sys.f + 1 ≤ env.startSched.participating.ncard →
          IsFiniteCommAbstraction env.toRunFragment
            [.event .start, .network G, .network G, .network G])) :
    SolvesFiringRebelsWithRelay sys (algFRR sys.f) := by
  classical
  have := Fintype.ofFinite P
  rw [solvesFiringRebelsWithRelay_iff]
  intro cfg hcfg hbyz
  obtain ⟨G, hGconn, hGco, hGdyn, hGcomm⟩ := hgraph cfg.env hcfg
  refine ⟨?_, algFRR_unforgeability sys.f cfg hbyz,
    algFRR_relay sys.f cfg (hawake cfg.env hcfg) hbyz hGdyn
      (fun _ ↦ hGconn) (fun _ ↦ hGco)⟩
  rw [satisfiesCorrectness_iff]
  intro hcard
  let S : Finset P := Finset.univ.filter fun p ↦ p ∈ cfg.env.startSched.participating
  have hS : (S : Set P) = cfg.env.startSched.participating := by
    ext p; simp [S]
  have hScard : 2 * sys.f + 1 ≤ #S := by
    rw [← hS, Set.ncard_coe_finset] at hcard; exact hcard
  have hSroot : IsStrongRoot G (2 * sys.f + 1) S := by
    rw [isStrongRoot_iff]
    intro v hv
    exact source_lemma_of_le hGconn hScard hv
  exact (satisfiesCorrectness_iff _ _ _).mp
    (algFRR_correctness sys.f cfg (hawake cfg.env hcfg) hbyz hS (hGcomm hcard)
      hSroot hGco hGconn) hcard

end AlgFRRSoundness

end Papers.arxiv_2310_12615

end
