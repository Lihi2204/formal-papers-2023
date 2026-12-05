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

public import CslibFrontier.Computability.Complexity.Classes.Time
public import Papers.arxiv_2310_13498.Encodings
public import Papers.arxiv_2310_13498.ParityGameZielonka
public import Papers.arxiv_2310_13498.UniversalTreePolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import Mathlib.Tactic.Linarith

/-!
# Quasi-Polynomial and Fixed-Index Polynomial Parity Game Solver

Compiles the Jurdziński–Lazić (2017) universal-tree progress-measure lifting algorithm into an
explicit multi-tape Turing machine (`exists_computableInTimeAndSpace_iterateWhile`) solving
`ParityGameWin`:

* Priority compression (`compressParityGame`) reduces `maxPrio` to `min G.maxPrio (2 * |E|)` in
  polynomial time while preserving `WellFormed` and `EveWins`.
* `parityGameWin_decidableIn_qpoly_time_and_poly_space`: `ParityGameWin` is decided by a single
  multi-tape Turing machine running in parametric quasi-polynomial time
  `C * (N + 1) ^ (K * (Nat.log 2 (min G.maxPrio (2 * G.edges.length) + 2) + 1))` and polynomial
  space `C * (N + 1) ^ K`, where `N = (encParityGame G).length`.
* `parityGameWin_mem_DTIME_qpoly`: `ParityGameWin` lies in quasi-polynomial `DTIME`.
* `fixedPriorityParityGameWin_mem_P`: for every fixed priority cap `d`, solving parity games with
  `maxPrio ≤ d` belongs to `Cslib.Complexity.P`.

## Main definitions

* `Papers.arxiv_2310_13498.compressParityGame`: priority-compressing polynomial-time reduction.
* `Papers.arxiv_2310_13498.FixedPriorityParityGame`,
  `Papers.arxiv_2310_13498.encFixedPriorityParityGame`,
  `Papers.arxiv_2310_13498.FixedPriorityParityGameWin`: parity games with bounded priority index.
* `Papers.arxiv_2310_13498.listLiftAll`: executable list-based progress-measure lifting operator.

## Main results

* `Papers.arxiv_2310_13498.parityGameWin_decidableIn_qpoly_time_and_poly_space`: parametric
  quasi-polynomial time and polynomial space solver for `ParityGameWin`.
* `Papers.arxiv_2310_13498.parityGameWin_mem_DTIME_qpoly`: `ParityGameWin` in quasi-polynomial
  `DTIME`.
* `Papers.arxiv_2310_13498.fixedPriorityParityGameWin_mem_P`: fixed-priority parity games in `P`.
-/

public section

open Filter Turing.MultiTapeTM Cslib.Complexity

namespace Papers.arxiv_2310_13498

/-! ### Priority Compression (`maxPrio ≤ 2 * |E|`) -/

/-- Compress edge priorities of a parity game whenever `2 * |E| < maxPrio`, mapping each priority
`p` to `2 * #{distinct q ∈ ps | q < p} + (p % 2)` so that `maxPrio ≤ min G.maxPrio (2 * |E|)` while
preserving relative order and parity on all edges. -/
@[expose] def compressParityGame (G : ParityGame) : ParityGame :=
  if decide (2 * G.edges.length < G.maxPrio) then
    let ps := (G.edges.map ParityEdge.prio).eraseDupsBy fun a b ↦ decide (a = b)
    { owner := G.owner
      init := G.init
      edges := G.edges.map fun e ↦
        { src := e.src
          dst := e.dst
          prio := 2 * (ps.filter fun q ↦ decide (q < e.prio)).length + (e.prio &&& 1) }
      maxPrio := 2 * G.edges.length }
  else G

theorem compressParityGame_maxPrio_le (G : ParityGame) :
    (compressParityGame G).maxPrio ≤ min G.maxPrio (2 * G.edges.length) := by
  unfold compressParityGame
  by_cases h : 2 * G.edges.length < G.maxPrio
  · simp only [h, decide_true, ↓reduceIte]
    exact le_min (by omega) le_rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact le_min le_rfl (by omega)

theorem compressParityGame_owner (G : ParityGame) : (compressParityGame G).owner = G.owner := by
  unfold compressParityGame; split_ifs <;> rfl

theorem compressParityGame_init (G : ParityGame) : (compressParityGame G).init = G.init := by
  unfold compressParityGame; split_ifs <;> rfl

theorem compressParityGame_edges_length (G : ParityGame) :
    (compressParityGame G).edges.length = G.edges.length := by
  unfold compressParityGame; split_ifs <;> simp

private theorem mem_eraseDupsBy_eq_iff {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    x ∈ l.eraseDupsBy (fun a b ↦ decide (a = b)) ↔ x ∈ l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      simp only [List.eraseDupsBy_cons, List.mem_cons]
      have hlen : (as.filter fun b ↦ decide (decide (b = a) = false)).length < n := by
        have := List.length_filter_le (fun b ↦ decide (decide (b = a) = false)) as
        simp only [List.length_cons] at hn; omega
      have hih := ih _ hlen (as.filter fun b ↦ decide (decide (b = a) = false)) rfl
      rw [hih, List.mem_filter]
      by_cases hxa : x = a
      · subst hxa; simp
      · simp [hxa]

private theorem eraseDupsBy_length_le {α : Type*} (r : α → α → Bool) (l : List α) :
    (l.eraseDupsBy r).length ≤ l.length := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      simp only [List.eraseDupsBy_cons, List.length_cons] at hn ⊢
      have hfl := List.length_filter_le (fun b ↦ decide (r b a = false)) as
      have hlt : (as.filter fun b ↦ decide (r b a = false)).length < n := by omega
      have hih := ih _ hlt (as.filter fun b ↦ decide (r b a = false)) rfl
      omega

private theorem filter_length_le_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (himp : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [List.filter_cons]
    have h1 := ih fun x hx ↦ himp x (List.mem_cons_of_mem _ hx)
    by_cases hpc : p c = true
    · have hqc := himp c List.mem_cons_self hpc
      simp only [hpc, hqc, ↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ h1
    · have hpcf : p c = false := Bool.eq_false_iff.mpr hpc
      simp only [hpcf, Bool.false_eq_true, ↓reduceIte]
      by_cases hqc : q c = true
      · simp only [hqc, ↓reduceIte, List.length_cons]; omega
      · have hqcf : q c = false := Bool.eq_false_iff.mpr hqc
        simp only [hqcf, Bool.false_eq_true, ↓reduceIte]; exact h1

private theorem filter_length_lt_of_mem_not_pred {α : Type*} (l : List α) (p q : α → Bool)
    (himp : ∀ x ∈ l, p x = true → q x = true) {a : α} (ha : a ∈ l)
    (hp : p a = false) (hq : q a = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    have himp' : ∀ x ∈ bs, p x = true → q x = true := fun x hx ↦ himp x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (filter_length_le_of_imp bs p q himp')
    · by_cases hpb : p b = true
      · have hqb := himp b List.mem_cons_self hpb
        simp only [hpb, hqb, ↓reduceIte, List.length_cons]
        exact Nat.succ_lt_succ (ih himp' ha')
      · have hpbf : p b = false := Bool.eq_false_iff.mpr hpb
        simp only [hpbf, Bool.false_eq_true, ↓reduceIte]
        by_cases hqb : q b = true
        · simp only [hqb, ↓reduceIte, List.length_cons]
          exact (ih himp' ha').trans (Nat.lt_succ_self _)
        · have hqbf : q b = false := Bool.eq_false_iff.mpr hqb
          simp only [hqbf, Bool.false_eq_true, ↓reduceIte]
          exact ih himp' ha'

private theorem filter_lt_length_lt_of_mem {ps : List ℕ} {p : ℕ} (hp : p ∈ ps) :
    (ps.filter fun q ↦ decide (q < p)).length < ps.length := by
  have h1 := filter_length_lt_of_mem_not_pred ps (fun q ↦ decide (q < p)) (fun _ ↦ true)
    (fun _ _ _ ↦ rfl) hp (by simp) rfl
  simpa using h1

/-- `compressParityGame` preserves `WellFormed` and `EveWins`. -/
theorem compressParityGame_spec (G : ParityGame) (hwf : G.WellFormed) :
    (compressParityGame G).WellFormed ∧ ((compressParityGame G).EveWins ↔ G.EveWins) := by
  unfold compressParityGame
  split_ifs with hlt
  · set ps := (G.edges.map ParityEdge.prio).eraseDupsBy fun a b ↦ decide (a = b)
    set c : ℕ → ℕ := fun p ↦ 2 * (ps.filter fun q ↦ decide (q < p)).length + (p &&& 1)
    set G' : ParityGame :=
      { owner := G.owner
        init := G.init
        edges := G.edges.map fun e ↦ { src := e.src, dst := e.dst, prio := c e.prio }
        maxPrio := 2 * G.edges.length }
    have hc_mod : ∀ p, c p % 2 = p % 2 := fun p ↦ by
      simp only [c, Nat.and_one_is_mod]; omega
    have hc_even : ∀ p, Even (c p) ↔ Even p := fun p ↦ by
      rw [Nat.even_iff, Nat.even_iff, hc_mod]
    have hc_lt : ∀ {p₁ p₂}, p₁ ∈ ps → p₂ ∈ ps → p₁ < p₂ → c p₁ < c p₂ := by
      intro p₁ p₂ hp₁ _ h12
      have hfl : (ps.filter fun q ↦ decide (q < p₁)).length <
          (ps.filter fun q ↦ decide (q < p₂)).length :=
        filter_length_lt_of_mem_not_pred ps (fun q ↦ decide (q < p₁)) (fun q ↦ decide (q < p₂))
          (fun q _ hq ↦ decide_eq_true (Nat.lt_trans (of_decide_eq_true hq) h12))
          hp₁ (by simp) (decide_eq_true h12)
      simp only [c, Nat.and_one_is_mod]
      omega
    have hc_le_iff : ∀ {p₁ p₂}, p₁ ∈ ps → p₂ ∈ ps → (c p₁ ≤ c p₂ ↔ p₁ ≤ p₂) := by
      intro p₁ p₂ hp₁ hp₂
      constructor
      · intro hle
        by_contra hgt
        have := hc_lt hp₂ hp₁ (by omega)
        omega
      · intro hle
        rcases eq_or_lt_of_le hle with rfl | h12
        · exact le_rfl
        · exact (hc_lt hp₁ hp₂ h12).le
    have hc_eq_iff : ∀ {p₁ p₂}, p₁ ∈ ps → p₂ ∈ ps → (c p₁ = c p₂ ↔ p₁ = p₂) := by
      intro p₁ p₂ hp₁ hp₂
      constructor
      · intro heq
        have h1 := (hc_le_iff hp₁ hp₂).mp heq.le
        have h2 := (hc_le_iff hp₂ hp₁).mp heq.symm.le
        omega
      · exact congrArg c
    have hps_mem : ∀ e ∈ G.edges, e.prio ∈ ps := fun e he ↦
      (mem_eraseDupsBy_eq_iff _ _).mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hps_len : ps.length ≤ G.edges.length := by
      have := eraseDupsBy_length_le (fun a b : ℕ ↦ decide (a = b)) (G.edges.map ParityEdge.prio)
      simpa using this
    have hwf' : G'.WellFormed := by
      refine ⟨hwf.1, hwf.2.1, ?_, ?_⟩
      · intro e' he'
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
        have hewf := hwf.2.2.1 e he
        refine ⟨hewf.1, hewf.2.1, hewf.2.2.1, ?_⟩
        have hfl := filter_lt_length_lt_of_mem (hps_mem e he)
        have hmod : e.prio % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt e.prio (by decide))
        simp only [c, G', Nat.and_one_is_mod]
        omega
      · intro v hv
        obtain ⟨e, he, hsrc⟩ := hwf.2.2.2 v hv
        exact ⟨{ src := e.src, dst := e.dst, prio := c e.prio },
          List.mem_map.mpr ⟨e, he, rfl⟩, hsrc⟩
    have hlen : G'.edges.length = G.edges.length := List.length_map _
    let castFin : Fin G'.edges.length ≃ Fin G.edges.length := finCongr hlen
    have hsrc_eq : ∀ i : Fin G'.edges.length, (G'.edges[i]).src = (G.edges[castFin i]).src := by
      intro i; simp [G', castFin]
    have hdst_eq : ∀ i : Fin G'.edges.length, (G'.edges[i]).dst = (G.edges[castFin i]).dst := by
      intro i; simp [G', castFin]
    have hprio_eq : ∀ i : Fin G'.edges.length,
        (G'.edges[i]).prio = c (G.edges[castFin i]).prio := by
      intro i; simp [G', castFin]
    have hpar_eq : ∀ ρ : ℕ → Fin G'.edges.length,
        SatisfiesParity (fun k ↦ (G'.edges[ρ k]).prio) ↔
          SatisfiesParity (fun k ↦ (G.edges[castFin (ρ k)]).prio) := by
      intro ρ
      have hmem_k : ∀ k, (G.edges[castFin (ρ k)]).prio ∈ ps := fun k ↦
        hps_mem _ (List.getElem_mem (castFin (ρ k)).2)
      simp only [hprio_eq]
      constructor
      · rintro ⟨M, hMeven, hMfreq, hMev⟩
        obtain ⟨k₀, hk₀⟩ := hMfreq.exists
        have hM_eq : M = c (G.edges[castFin (ρ k₀)]).prio := hk₀.symm
        rw [hM_eq] at hMeven hMfreq hMev
        refine ⟨(G.edges[castFin (ρ k₀)]).prio, (hc_even _).mp hMeven, ?_, ?_⟩
        · exact hMfreq.mono fun k hk ↦ (hc_eq_iff (hmem_k k) (hmem_k k₀)).mp hk
        · exact hMev.mono fun k hk ↦ (hc_le_iff (hmem_k k) (hmem_k k₀)).mp hk
      · rintro ⟨m, hmeven, hmfreq, hmev⟩
        obtain ⟨k₀, hk₀⟩ := hmfreq.exists
        have hm_ps : m ∈ ps := hk₀ ▸ hmem_k k₀
        refine ⟨c m, (hc_even m).mpr hmeven, ?_, ?_⟩
        · exact hmfreq.mono fun k hk ↦ (hc_eq_iff (hmem_k k) hm_ps).mpr hk
        · exact hmev.mono fun k hk ↦ (hc_le_iff (hmem_k k) hm_ps).mpr hk
    have hlast_eq : ∀ h : List (Fin G'.edges.length),
        G'.lastVertex h = G.lastVertex (h.map castFin) := by
      intro h
      cases h using List.reverseRecOn with
      | nil => rfl
      | append_singleton xs x =>
        simp only [List.map_append, List.map_singleton, ParityGame.lastVertex_append_singleton,
          hdst_eq]
    have hhist_eq : ∀ h : List (Fin G'.edges.length),
        G'.IsHistory h ↔ G.IsHistory (h.map castFin) := by
      intro h
      constructor
      · intro hh j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        have h1 := hh j hj
        cases j with
        | zero => exact (hsrc_eq _).symm.trans h1
        | succ j => exact (hsrc_eq _).symm.trans (h1.trans (hdst_eq _))
      · intro hh j hj
        have h1 := hh j (by simpa using hj)
        simp only [List.getElem_map] at h1
        cases j with
        | zero => exact (hsrc_eq _).trans h1
        | succ j => exact (hsrc_eq _).trans (h1.trans (hdst_eq _).symm)
    have hplay_eq : ∀ ρ : ℕ → Fin G'.edges.length,
        G'.IsPlay ρ ↔ G.IsPlay (fun k ↦ castFin (ρ k)) := by
      intro ρ
      constructor
      · rintro ⟨h0, hs⟩
        exact ⟨(hsrc_eq _).symm.trans h0, fun k ↦ (hsrc_eq _).symm.trans ((hs k).trans (hdst_eq _))⟩
      · rintro ⟨h0, hs⟩
        exact ⟨(hsrc_eq _).trans h0, fun k ↦ (hsrc_eq _).trans ((hs k).trans (hdst_eq _).symm)⟩
    refine ⟨hwf', ?_⟩
    constructor
    · rintro ⟨σ', hσ'v, hσ'w⟩
      let σ : List (Fin G.edges.length) → Fin G.edges.length := fun h ↦
        castFin (σ' (h.map castFin.symm))
      refine ⟨σ, ?_, ?_⟩
      · intro h hh ho
        have hmap : (h.map castFin.symm).map castFin = h := by
          simp [List.map_map]
        have hh' : G'.IsHistory (h.map castFin.symm) := (hhist_eq _).mpr (by rwa [hmap])
        have ho' : G'.owner.getD (G'.lastVertex (h.map castFin.symm)) false = true := by
          rw [hlast_eq, hmap]; exact ho
        have hres := hσ'v (h.map castFin.symm) hh' ho'
        rw [hsrc_eq, hlast_eq, hmap] at hres
        exact hres
      · intro ρ hplay hfol
        let ρ' : ℕ → Fin G'.edges.length := fun k ↦ castFin.symm (ρ k)
        have hρ_eq : (fun k ↦ castFin (ρ' k)) = ρ := funext fun k ↦ castFin.apply_symm_apply _
        have hplay' : G'.IsPlay ρ' := (hplay_eq ρ').mpr (hρ_eq ▸ hplay)
        have hfol' : G'.FollowsEveStrategy σ' ρ' := by
          intro k ho
          have hoG : G.owner.getD (G.edges[ρ k]).src false = true := by
            have := hsrc_eq (ρ' k)
            simp only [ρ', Equiv.apply_symm_apply] at this
            rwa [this] at ho
          have hstep := hfol k hoG
          have hm : (List.ofFn fun i : Fin k ↦ ρ i.1).map castFin.symm =
              List.ofFn fun i : Fin k ↦ ρ' i.1 := by
            refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
            simp [ρ']
          apply castFin.injective
          simp only [ρ', Equiv.apply_symm_apply]
          simpa [σ, hm] using hstep
        have hw := (hpar_eq ρ').mp (hσ'w ρ' hplay' hfol')
        change SatisfiesParity fun k ↦ (G.edges[ρ k]).prio
        simpa only [ρ', Equiv.apply_symm_apply] using hw
    · rintro ⟨σ, hσv, hσw⟩
      let σ' : List (Fin G'.edges.length) → Fin G'.edges.length := fun h ↦
        castFin.symm (σ (h.map castFin))
      refine ⟨σ', ?_, ?_⟩
      · intro h hh ho
        have hhG : G.IsHistory (h.map castFin) := (hhist_eq h).mp hh
        have hoG : G.owner.getD (G.lastVertex (h.map castFin)) false = true := by
          rwa [← hlast_eq]
        have hres := hσv (h.map castFin) hhG hoG
        rw [hsrc_eq, hlast_eq]
        simpa [σ'] using hres
      · intro ρ' hplay' hfol'
        let ρ : ℕ → Fin G.edges.length := fun k ↦ castFin (ρ' k)
        have hplay : G.IsPlay ρ := (hplay_eq ρ').mp hplay'
        have hfol : G.FollowsEveStrategy σ ρ := by
          intro k ho
          have ho' : G'.owner.getD (G'.edges[ρ' k]).src false = true := by
            rw [hsrc_eq]; exact ho
          have hstep := hfol' k ho'
          have hm : (List.ofFn fun i : Fin k ↦ ρ' i.1).map castFin =
              List.ofFn fun i : Fin k ↦ ρ i.1 := by
            refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
            simp [ρ]
          apply castFin.symm.injective
          simp only [ρ, Equiv.symm_apply_apply]
          simpa [σ', hm] using hstep
        exact (hpar_eq ρ').mpr (hσw ρ hplay hfol)
  · exact ⟨hwf, Iff.rfl⟩

/-- `compressParityGame` is computable in polynomial time. -/
theorem computableInPolyTime_compressParityGame :
    ComputableInPolyTime compressParityGame encParityGame encParityGame := by
  have hps : ComputableInPolyTime
      (fun G : ParityGame ↦
        (G.edges.map ParityEdge.prio).eraseDupsBy fun a b ↦ decide (a = b))
      encParityGame (encList encNat) := by
    have hmap : ComputableInPolyTime (fun G : ParityGame ↦ G.edges.map ParityEdge.prio)
        encParityGame (encList encNat) :=
      ComputableInPolyTime.mapWithInput
        (computableInPolyTime_parityGame_edges ComputableInPolyTime.id')
        (computableInPolyTime_parityEdge_prio
          (ComputableInPolyTime.snd encParityGame encParityEdge))
    exact ComputableInPolyTime.eraseDupsByWithInput hmap
      (ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.fst (encPair encParityGame encNat) encNat).snd')
        (ComputableInPolyTime.snd (encPair encParityGame encNat) encNat))
  have hcond : ComputableInPolyTime (fun G : ParityGame ↦ decide (2 * G.edges.length < G.maxPrio))
      encParityGame encBool := by
    have hlen : ComputableInPolyTime (fun G : ParityGame ↦ 2 * G.edges.length)
        encParityGame encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        ((ComputableInPolyTime.length_list encParityEdge).comp
          (computableInPolyTime_parityGame_edges ComputableInPolyTime.id'))
    have hbin : ComputableInPolyTime (fun G : ParityGame ↦ 2 * G.edges.length)
        encParityGame encNat := ComputableInPolyTime.unary_to_binary.comp hlen
    exact ComputableInPolyTime.binary_lt' hbin
      (computableInPolyTime_parityGame_maxPrio ComputableInPolyTime.id')
  have hprios : ComputableInPolyTime
      (fun p : (ParityGame × List ℕ) × ParityEdge ↦
        2 * (p.1.2.filter fun q ↦ decide (q < p.2.prio)).length + (p.2.prio &&& 1))
      (encPair (encPair encParityGame (encList encNat)) encParityEdge) encNat := by
    let encIn := encPair (encPair encParityGame (encList encNat)) encParityEdge
    have hp1 := ComputableInPolyTime.fst (encPair encParityGame (encList encNat)) encParityEdge
    have he := ComputableInPolyTime.snd (encPair encParityGame (encList encNat)) encParityEdge
    have hfilt : ComputableInPolyTime
        (fun p : (ParityGame × List ℕ) × ParityEdge ↦
          p.1.2.filter fun q ↦ decide (q < p.2.prio))
        encIn (encList encNat) :=
      ComputableInPolyTime.filterWithInput hp1.snd'
        (ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.snd encIn encNat)
          (computableInPolyTime_parityEdge_prio
            ((ComputableInPolyTime.fst encIn encNat).snd')))
    have h2cnt : ComputableInPolyTime
        (fun p : (ParityGame × List ℕ) × ParityEdge ↦
          2 * (p.1.2.filter fun q ↦ decide (q < p.2.prio)).length)
        encIn encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          ((ComputableInPolyTime.length_list encNat).comp hfilt))
    have hmod : ComputableInPolyTime
        (fun p : (ParityGame × List ℕ) × ParityEdge ↦ p.2.prio &&& 1)
        encIn encNat :=
      ComputableInPolyTime.binary_and' (computableInPolyTime_parityEdge_prio he)
        (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.binary_add' h2cnt hmod
  have hedges : ComputableInPolyTime
      (fun p : ParityGame × List ℕ ↦
        p.1.edges.map fun e ↦
          { src := e.src
            dst := e.dst
            prio := 2 * (p.2.filter fun q ↦ decide (q < e.prio)).length + (e.prio &&& 1) })
      (encPair encParityGame (encList encNat)) (encList encParityEdge) :=
    ComputableInPolyTime.mapWithInput
      (computableInPolyTime_parityGame_edges
        (ComputableInPolyTime.fst encParityGame (encList encNat)))
      (computableInPolyTime_parityEdge_mk
        (computableInPolyTime_parityEdge_src
          (ComputableInPolyTime.snd (encPair encParityGame (encList encNat)) encParityEdge))
        (computableInPolyTime_parityEdge_dst
          (ComputableInPolyTime.snd (encPair encParityGame (encList encNat)) encParityEdge))
        hprios)
  have hcomp : ComputableInPolyTime
      (fun G : ParityGame ↦
        let ps := (G.edges.map ParityEdge.prio).eraseDupsBy fun a b ↦ decide (a = b)
        ParityGame.mk G.owner G.init
          (G.edges.map fun e ↦
            { src := e.src, dst := e.dst,
              prio := 2 * (ps.filter fun q ↦ decide (q < e.prio)).length + (e.prio &&& 1) })
          (2 * G.edges.length))
      encParityGame encParityGame :=
    computableInPolyTime_parityGame_mk
      (computableInPolyTime_parityGame_owner ComputableInPolyTime.id')
      (computableInPolyTime_parityGame_init ComputableInPolyTime.id')
      (hedges.comp (ComputableInPolyTime.id'.prod hps))
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          ((ComputableInPolyTime.length_list encParityEdge).comp
            (computableInPolyTime_parityGame_edges ComputableInPolyTime.id'))))
  exact ComputableInPolyTime.ite' hcond hcomp ComputableInPolyTime.id'

/-- `ParityGame.isWellFormed` is computable in polynomial time. -/
theorem computableInPolyTime_parityGame_isWellFormed :
    ComputableInPolyTime ParityGame.isWellFormed encParityGame encBool := by
  have h1 : ComputableInPolyTime (fun G : ParityGame ↦ decide (G.init < G.owner.length))
      encParityGame encBool :=
    ComputableInPolyTime.unary_lt'
      (computableInPolyTime_parityGame_init ComputableInPolyTime.id')
      (ComputableInPolyTime.length_bits_comp
        (computableInPolyTime_parityGame_owner ComputableInPolyTime.id'))
  have h2 : ComputableInPolyTime (fun G : ParityGame ↦ G.owner.getD G.init true == false)
      encParityGame encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.bitsGetDWithInput
        (computableInPolyTime_parityGame_owner ComputableInPolyTime.id')
        (computableInPolyTime_parityGame_init ComputableInPolyTime.id') true)
      (ComputableInPolyTime.const false)
  have h3 : ComputableInPolyTime
      (fun G : ParityGame ↦ G.edges.all fun e ↦
        decide (e.src < G.owner.length) && decide (e.dst < G.owner.length) &&
          (G.owner.getD e.src false != G.owner.getD e.dst false) &&
          decide (e.prio ≤ G.maxPrio))
      encParityGame encBool := by
    refine ComputableInPolyTime.allWithInput
      (computableInPolyTime_parityGame_edges ComputableInPolyTime.id') ?_
    have hG := ComputableInPolyTime.fst encParityGame encParityEdge
    have he := ComputableInPolyTime.snd encParityGame encParityEdge
    have hsrc := ComputableInPolyTime.unary_lt'
      (computableInPolyTime_parityEdge_src he)
      (ComputableInPolyTime.length_bits_comp (computableInPolyTime_parityGame_owner hG))
    have hdst := ComputableInPolyTime.unary_lt'
      (computableInPolyTime_parityEdge_dst he)
      (ComputableInPolyTime.length_bits_comp (computableInPolyTime_parityGame_owner hG))
    have hbip : ComputableInPolyTime
        (fun p : ParityGame × ParityEdge ↦
          p.1.owner.getD p.2.src false != p.1.owner.getD p.2.dst false)
        (encPair encParityGame encParityEdge) encBool := by
      have heq := ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.bitsGetDWithInput
          (computableInPolyTime_parityGame_owner hG)
          (computableInPolyTime_parityEdge_src he) false)
        (ComputableInPolyTime.bitsGetDWithInput
          (computableInPolyTime_parityGame_owner hG)
          (computableInPolyTime_parityEdge_dst he) false)
      exact (ComputableInPolyTime.bool_not.comp heq).of_enc_eq fun p ↦
        congrArg encBool <| by
          dsimp only [Function.comp_apply]
          cases p.1.owner.getD p.2.src false <;>
            cases p.1.owner.getD p.2.dst false <;> decide
    have hpr := ComputableInPolyTime.binary_le'
      (computableInPolyTime_parityEdge_prio he)
      (computableInPolyTime_parityGame_maxPrio hG)
    exact ((hsrc.bool_and' hdst).bool_and' hbip).bool_and' hpr
  have h4 : ComputableInPolyTime
      (fun G : ParityGame ↦ (List.range G.owner.length).all fun v ↦
        G.edges.any fun e ↦ e.src == v)
      encParityGame encBool := by
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.length_bits_comp
          (computableInPolyTime_parityGame_owner ComputableInPolyTime.id'))) ?_
    refine ComputableInPolyTime.anyWithInput
      (computableInPolyTime_parityGame_edges (ComputableInPolyTime.fst encParityGame encUnary)) ?_
    exact ComputableInPolyTime.unary_beq
      (computableInPolyTime_parityEdge_src
        (ComputableInPolyTime.snd (encPair encParityGame encUnary) encParityEdge))
      ((ComputableInPolyTime.fst (encPair encParityGame encUnary) encParityEdge).snd')
  exact ((h1.bool_and' h2).bool_and' h3).bool_and' h4

/-! ### List-Based Lifting Operator and Equivalence with `edgeToVertexGame` -/

/-- Compute one lifted progress-measure value at vertex `v` of the edge-subdivided parity game. -/
@[expose] def listLiftVert (G : ParityGame) (h b : ℕ) (μ : List (Option (List (List Bool))))
    (v : ℕ) : Option (List (List Bool)) :=
  if decide (v < G.owner.length) then
    let succVals := (G.edges.zipIdx.filter fun p ↦ p.1.src == v).map fun p ↦
      liftVal h b 0 (μ.getD (G.owner.length + p.2) none)
    if G.owner.getD v false then utOptMinList succVals else utOptMaxList h b succVals
  else
    let e := G.edges.getD (v - G.owner.length) default
    liftVal h b e.prio (μ.getD e.dst none)

/-- Synchronous progress-measure lifting across all `|V| + |E|` vertices of the edge-subdivided
parity game. -/
@[expose] def listLiftAll (G : ParityGame) (h b : ℕ) (μ : List (Option (List (List Bool)))) :
    List (Option (List (List Bool))) :=
  (List.range (G.owner.length + G.edges.length)).map (listLiftVert G h b μ)

theorem listLiftAll_length (G : ParityGame) (h b : ℕ) (μ : List (Option (List (List Bool)))) :
    (listLiftAll G h b μ).length = G.owner.length + G.edges.length := by
  simp [listLiftAll]

private theorem poly_listLiftVert :
    ComputableInPolyTime
      (fun q : ((ParityGame × (ℕ × ℕ)) × List (Option (List (List Bool)))) × ℕ ↦
        listLiftVert q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair (encPair encParityGame (encPair encUnary encUnary)) (encList encUTOpt))
        encUnary)
      encUTOpt := by
  let encS := encPair (encPair encParityGame (encPair encUnary encUnary)) (encList encUTOpt)
  let encQ := encPair encS encUnary
  have hS := ComputableInPolyTime.fst encS encUnary
  have hv := ComputableInPolyTime.snd encS encUnary
  have hG := hS.fst'.fst'
  have hhb := hS.fst'.snd'
  have hμ := hS.snd'
  have hn := ComputableInPolyTime.length_bits_comp (computableInPolyTime_parityGame_owner hG)
  have hcond := ComputableInPolyTime.unary_lt' hv hn
  have hsucc : ComputableInPolyTime
      (fun q : ((ParityGame × (ℕ × ℕ)) × List (Option (List (List Bool)))) × ℕ ↦
        (q.1.1.1.edges.zipIdx.filter fun p ↦ p.1.src == q.2).map fun p ↦
          liftVal q.1.1.2.1 q.1.1.2.2 0 (q.1.2.getD (q.1.1.1.owner.length + p.2) none))
      encQ (encList encUTOpt) := by
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (q : ((ParityGame × (ℕ × ℕ)) × List (Option (List (List Bool)))) × ℕ)
          (p : ParityEdge × ℕ) ↦ p.1.src == q.2)
      ((ComputableInPolyTime.zipIdx encParityEdge).comp (computableInPolyTime_parityGame_edges hG))
      (ComputableInPolyTime.unary_beq
        (computableInPolyTime_parityEdge_src
          ((ComputableInPolyTime.snd encQ (encPair encParityEdge encUnary)).fst'))
        ((ComputableInPolyTime.fst encQ (encPair encParityEdge encUnary)).snd'))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hq' := ComputableInPolyTime.fst encQ (encPair encParityEdge encUnary)
    have hp' := ComputableInPolyTime.snd encQ (encPair encParityEdge encUnary)
    have hmu := ComputableInPolyTime.listGetDWithInput (hμ.comp hq')
      (ComputableInPolyTime.unary_add' (hn.comp hq') hp'.snd') none
    exact poly_liftVal.comp
      ((((hhb.comp hq').prod (ComputableInPolyTime.const 0)).prod hmu))
  have hbr1 := ComputableInPolyTime.ite'
    (ComputableInPolyTime.bitsGetDWithInput (computableInPolyTime_parityGame_owner hG) hv false)
    (poly_utOptMinList.comp hsucc)
    (poly_utOptMaxList.comp (hhb.prod hsucc))
  have hbr2 : ComputableInPolyTime
      (fun q : ((ParityGame × (ℕ × ℕ)) × List (Option (List (List Bool)))) × ℕ ↦
        let e := q.1.1.1.edges.getD (q.2 - q.1.1.1.owner.length) default
        liftVal q.1.1.2.1 q.1.1.2.2 e.prio (q.1.2.getD e.dst none))
      encQ encUTOpt := by
    have he := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_parityGame_edges hG)
      (ComputableInPolyTime.unary_sub' hv hn) default
    have hmu := ComputableInPolyTime.listGetDWithInput hμ (computableInPolyTime_parityEdge_dst he)
      none
    exact poly_liftVal.comp ((hhb.prod (computableInPolyTime_parityEdge_prio he)).prod hmu)
  exact ComputableInPolyTime.ite' hcond hbr1 hbr2

private theorem poly_listLiftAll :
    ComputableInPolyTime
      (fun q : (ParityGame × (ℕ × ℕ)) × List (Option (List (List Bool))) ↦
        listLiftAll q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encParityGame (encPair encUnary encUnary)) (encList encUTOpt))
      (encList encUTOpt) :=
  let encS := encPair (encPair encParityGame (encPair encUnary encUnary)) (encList encUTOpt)
  let hG := (ComputableInPolyTime.fst (encPair encParityGame (encPair encUnary encUnary))
    (encList encUTOpt)).fst'
  ComputableInPolyTime.mapWithInput (encIn := encS)
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.length_bits_comp (computableInPolyTime_parityGame_owner hG))
        ((ComputableInPolyTime.length_list encParityEdge).comp
          (computableInPolyTime_parityGame_edges hG))))
    poly_listLiftVert

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem listLiftAll_getD_eq_vLiftAll (G : ParityGame) (hwf : G.WellFormed) (h b : ℕ)
    (μ : List (Option (List (List Bool))))
    (hvalid : ∀ v : Fin (G.owner.length + G.edges.length), IsUTreeOpt h b (μ.getD v.1 none))
    (v : Fin (G.owner.length + G.edges.length)) :
    (listLiftAll G h b μ).getD v.1 none =
      (edgeToVertexGame G hwf).vLiftAll h b (fun u ↦ μ.getD u.1 none) v := by
  let V := edgeToVertexGame G hwf
  have hget : (listLiftAll G h b μ).getD v.1 none = listLiftVert G h b μ v.1 := by
    rw [list_getD_eq_getElem _ _ (by simp [listLiftAll, v.2])]
    simp [listLiftAll]
  rw [hget, VParityGame.vLiftAll_apply]
  unfold listLiftVert
  by_cases hv : v.1 < G.owner.length
  · simp only [hv, decide_true, ↓reduceIte]
    have hisEve : V.arena.isEve v = G.owner.getD v.1 false :=
      edgeToVertexGame_isEve_orig hwf hv
    have hprio : V.prio v = 0 := edgeToVertexGame_prio_orig hwf hv
    let l1 := (G.edges.zipIdx.filter fun p ↦ p.1.src == v.1).map fun p ↦
      liftVal h b 0 (μ.getD (G.owner.length + p.2) none)
    let l2 := (V.arena.edges v).toList.map fun u ↦ liftVal h b 0 (μ.getD u.1 none)
    have hmem : ∀ x, x ∈ l1 ↔ x ∈ l2 := by
      intro x
      simp only [l1, l2, List.mem_map, List.mem_filter, beq_iff_eq, Finset.mem_toList]
      constructor
      · rintro ⟨⟨e, i⟩, ⟨hzi, hsrc⟩, rfl⟩
        obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hzi
        have hj' : j < G.edges.length := by simpa using hj
        have hgetz := List.getElem_zipIdx (l := G.edges) (i := j) (j := 0) hj
        rw [hgetz] at heq
        injection heq with he1 he2
        simp only [Nat.zero_add] at he2
        subst he2
        refine ⟨⟨G.owner.length + j, by omega⟩, ?_, rfl⟩
        rw [edgeToVertexGame_mem_edges_orig hwf hv]
        exact ⟨Nat.le_add_right _ _, by simpa [Nat.add_sub_cancel_left, he1] using hsrc⟩
      · rintro ⟨u, hu, rfl⟩
        rw [edgeToVertexGame_mem_edges_orig hwf hv] at hu
        obtain ⟨hge, hsrc⟩ := hu
        have hi : u.1 - G.owner.length < G.edges.length := by omega
        refine ⟨(G.edges[u.1 - G.owner.length]'hi, u.1 - G.owner.length), ⟨?_, hsrc⟩, ?_⟩
        · have hzi := List.getElem_mem (l := G.edges.zipIdx) (n := u.1 - G.owner.length)
            (by simpa using hi)
          rwa [List.getElem_zipIdx, Nat.zero_add] at hzi
        · congr 2; omega
    have hne2 : l2 ≠ [] := by
      obtain ⟨u, hu⟩ := V.arena.nonempty_edges v
      exact List.ne_nil_of_mem (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩)
    have hne1 : l1 ≠ [] := by
      intro h0
      rcases List.exists_mem_of_ne_nil l2 hne2 with ⟨x, hx⟩
      have := (hmem x).mpr hx
      rw [h0] at this; simp at this
    have hv2 : ∀ x ∈ l2, IsUTreeOpt h b x := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      exact liftVal_valid (hvalid u)
    have hv1 : ∀ x ∈ l1, IsUTreeOpt h b x := fun x hx ↦ hv2 x ((hmem x).mp hx)
    by_cases ho : G.owner.getD v.1 false = true
    · rw [ite_eq_left ho, VParityGame.vLiftVert_of_isEve (hisEve.trans ho), hprio]
      exact utOptMinList_eq_of_mem_iff hne1 hne2 hmem
    · have hof : G.owner.getD v.1 false = false := Bool.eq_false_iff.mpr ho
      rw [ite_eq_right ho, VParityGame.vLiftVert_of_not_isEve (hisEve.trans hof), hprio]
      exact utOptMaxList_eq_of_mem_iff hv1 hv2 hmem
  · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hi : v.1 - G.owner.length < G.edges.length := by omega
    have he : G.edges.getD (v.1 - G.owner.length) default = G.edges[v.1 - G.owner.length]'hi :=
      list_getD_eq_getElem _ _ hi
    have hisEve : V.arena.isEve v = true := edgeToVertexGame_isEve_edge hwf hv
    have hprio : V.prio v = (G.edges[v.1 - G.owner.length]'hi).prio :=
      edgeToVertexGame_prio_edge hwf hv
    have hedges : (V.arena.edges v).toList =
        [⟨(G.edges[v.1 - G.owner.length]'hi).dst, by
          have := (hwf.2.2.1 _ (List.getElem_mem hi)).2.1; omega⟩] := by
      rw [edgeToVertexGame_edges_edge hwf hv]; simp
    rw [VParityGame.vLiftVert_of_isEve hisEve, he, hprio, hedges]
    simp only [List.map_cons, List.map_nil, utOptMinList_cons, utOptMinList_nil,
      utOptMin_none_right]

private theorem listLiftAll_iter_spec (G : ParityGame) (hwf : G.WellFormed) (h b : ℕ) (k : ℕ) :
    let μ₀ := List.replicate (G.owner.length + G.edges.length) (some (minUTree h b))
    ((listLiftAll G h b)^[k] μ₀).length = G.owner.length + G.edges.length ∧
    (∀ v : Fin (G.owner.length + G.edges.length),
      ((listLiftAll G h b)^[k] μ₀).getD v.1 none =
        ((edgeToVertexGame G hwf).vLiftAll h b)^[k] (fun _ ↦ some (minUTree h b)) v) := by
  intro μ₀
  have hval := ((edgeToVertexGame G hwf).vLiftAll_iter_converges h b).1
  induction k with
  | zero =>
    refine ⟨by simp [μ₀], fun v ↦ ?_⟩
    rw [Function.iterate_zero, id_eq, Function.iterate_zero, id_eq,
      list_getD_eq_getElem _ _ (by simp [μ₀, v.2])]
    simp [μ₀]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨listLiftAll_length _ _ _ _, fun v ↦ ?_⟩
    have hvk : ∀ u : Fin (G.owner.length + G.edges.length),
        IsUTreeOpt h b (((listLiftAll G h b)^[k] μ₀).getD u.1 none) := fun u ↦ by
      rw [ih.2 u]; exact hval k u
    rw [listLiftAll_getD_eq_vLiftAll G hwf h b _ hvk v]
    have hfun : (fun u : Fin (G.owner.length + G.edges.length) ↦
        ((listLiftAll G h b)^[k] μ₀).getD u.1 none) =
        ((edgeToVertexGame G hwf).vLiftAll h b)^[k] (fun _ ↦ some (minUTree h b)) :=
      funext ih.2
    rw [hfun]

/-! ### Compiled Multi-Tape Turing Machine Solver via `iterateWhile` -/

private abbrev SolverState : Type :=
  Option ((ParityGame × (ℕ × ℕ)) × List (Option (List (List Bool))))

private abbrev encSolverState : SolverState ↪ List Bool :=
  encOption (encPair (encPair encParityGame (encPair encUnary encUnary)) (encList encUTOpt))

private def solverInit (G : ParityGame) : SolverState :=
  if G.isWellFormed then
    let G' := compressParityGame G
    let n := G'.owner.length
    let m := G'.edges.length
    let h := min (m + 1) ((G'.maxPrio + 1) >>> 1)
    let b := (n + m).size - 1
    some ((G', (h, b)), List.replicate (n + m) (some (minUTree h b)))
  else
    some ((G, (0, 0)), [])

private def solverStep : SolverState → SolverState
  | none => none
  | some ((G', (h, b)), μ) =>
      if μ.isEmpty then none
      else
        let μ' := listLiftAll G' h b μ
        if decide (μ' = μ) then none else some ((G', (h, b)), μ')

private def solverFin : SolverState → Bool
  | none => false
  | some ((G', _), μ) => if μ.isEmpty then false else (μ.getD G'.init none).isSome

private theorem nat_size_sub_one_eq_log2 (N : ℕ) : N.size - 1 = Nat.log 2 N := by
  by_cases h0 : N = 0
  · subst h0; simp
  · have hpos : 0 < N := Nat.pos_of_ne_zero h0
    have h1 := Nat.size_le.mp (le_refl N.size)
    have h2 : 2 ^ (N.size - 1) ≤ N :=
      Nat.lt_size.mp (show N.size - 1 < N.size by
        have : 0 < N.size := Nat.size_pos.mpr hpos; omega)
    have hle : N.size - 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) h2
    have hlt : Nat.log 2 N < N.size := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr h1
    omega

private theorem poly_solverInit :
    ComputableInPolyTime solverInit encParityGame encSolverState := by
  have hG' := computableInPolyTime_compressParityGame
  have hn := ComputableInPolyTime.length_bits_comp (computableInPolyTime_parityGame_owner hG')
  have hm := (ComputableInPolyTime.length_list encParityEdge).comp
    (computableInPolyTime_parityGame_edges hG')
  have hh : ComputableInPolyTime
      (fun G : ParityGame ↦
        min ((compressParityGame G).edges.length + 1)
          (((compressParityGame G).maxPrio + 1) >>> 1))
      encParityGame encUnary :=
    ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.binary_shiftRight'
        (ComputableInPolyTime.binary_add' (computableInPolyTime_parityGame_maxPrio hG')
          (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const 1))
  have hnm := ComputableInPolyTime.unary_add' hn hm
  have hb : ComputableInPolyTime
      (fun G : ParityGame ↦
        ((compressParityGame G).owner.length + (compressParityGame G).edges.length).size - 1)
      encParityGame encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hnm))
      (ComputableInPolyTime.const 1)
  have hmu0 := ComputableInPolyTime.replicate hnm
    ((ComputableInPolyTime.optionSome (encList encBits)).comp (poly_minUTree.comp (hh.prod hb)))
  have hbr1 := (ComputableInPolyTime.optionSome
    (encPair (encPair encParityGame (encPair encUnary encUnary)) (encList encUTOpt))).comp
    ((hG'.prod (hh.prod hb)).prod hmu0)
  have hbr2 : ComputableInPolyTime
      (fun G : ParityGame ↦ some ((G, (0, 0)), ([] : List (Option (List (List Bool))))))
      encParityGame encSolverState :=
    (ComputableInPolyTime.optionSome _).comp
      ((ComputableInPolyTime.id'.prod
        ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const 0))).prod
        (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.ite' computableInPolyTime_parityGame_isWellFormed hbr1 hbr2

private theorem poly_solverStep :
    ComputableInPolyTime solverStep encSolverState encSolverState := by
  have h1 : ComputableInPolyTime
      (fun s : SolverState ↦
        s.elim none fun q ↦
          if q.2.isEmpty then none
          else
            let μ' := listLiftAll q.1.1 q.1.2.1 q.1.2.2 q.2
            if decide (μ' = q.2) then none else some (q.1, μ'))
      encSolverState encSolverState := by
    refine ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const none) ?_
    have hq := ComputableInPolyTime.snd encSolverState
      (encPair (encPair encParityGame (encPair encUnary encUnary)) (encList encUTOpt))
    have hlift := poly_listLiftAll.comp hq
    exact ComputableInPolyTime.ite'
      ((ComputableInPolyTime.listIsEmpty' encUTOpt).comp hq.snd')
      (ComputableInPolyTime.const none)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.decide_eq' hlift hq.snd')
        (ComputableInPolyTime.const none)
        ((ComputableInPolyTime.optionSome _).comp (hq.fst'.prod hlift)))
  exact h1.of_enc_eq fun s ↦ by
    rcases s with _ | ⟨⟨G', ⟨h, b⟩⟩, μ⟩ <;> rfl

private theorem poly_solverFin :
    ComputableInPolyTime solverFin encSolverState encBool := by
  have h1 : ComputableInPolyTime
      (fun s : SolverState ↦
        s.elim false fun q ↦
          if q.2.isEmpty then false else (q.2.getD q.1.1.init none).isSome)
      encSolverState encBool := by
    refine ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const false) ?_
    have hq := ComputableInPolyTime.snd encSolverState
      (encPair (encPair encParityGame (encPair encUnary encUnary)) (encList encUTOpt))
    exact ComputableInPolyTime.ite'
      ((ComputableInPolyTime.listIsEmpty' encUTOpt).comp hq.snd')
      (ComputableInPolyTime.const false)
      (ComputableInPolyTime.optionIsSome
        (ComputableInPolyTime.listGetDWithInput hq.snd'
          (computableInPolyTime_parityGame_init hq.fst'.fst') none))
  exact h1.of_enc_eq fun s ↦ by
    rcases s with _ | ⟨⟨G', ⟨h, b⟩⟩, μ⟩ <;> rfl

/-! ### Round Count, Space Bound, and Correctness of the `iterateWhile` Trajectory -/

private theorem encParityGame_owner_le (G : ParityGame) :
    G.owner.length ≤ (encParityGame G).length :=
  owner_length_le_length_encParityGame G

private theorem encParityGame_edges_le (G : ParityGame) :
    G.edges.length ≤ (encParityGame G).length :=
  edges_length_le_length_encParityGame G

private theorem encUTOpt_length_le_of_isUTreeOpt {h b : ℕ} {x : Option (List (List Bool))}
    (hx : IsUTreeOpt h b x) :
    (encUTOpt x).length ≤ 1 + h * (2 * b + 1) := by
  cases x with
  | none => simp [encOption_none]
  | some t =>
    simp only [encOption_some, List.length_cons]
    have hmem : ∀ s ∈ t, (encBits s).length ≤ b := by
      intro s hs
      have hle : s.length ≤ bitsSum t := by
        have : ∀ l : List (List Bool), s ∈ l → s.length ≤ bitsSum l := by
          intro l; induction l with
          | nil => intro h0; simp at h0
          | cons a as ih =>
            intro hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp [bitsSum_cons]
            · have := ih hm'; simp only [bitsSum_cons]; omega
        exact this t hs
      have := hx.2
      simp only [encBits_apply]; omega
    have hlist := length_encList_le encBits t hmem
    rw [hx.1] at hlist
    omega

private theorem exists_solver_fixpoint (G : ParityGame) (hwf : G.WellFormed) :
    let G' := compressParityGame G
    let h := (G'.maxPrio + 1) / 2
    let b := Nat.log 2 (G'.owner.length + G'.edges.length)
    let μ₀ := List.replicate (G'.owner.length + G'.edges.length) (some (minUTree h b))
    ∃ k, listLiftAll G' h b ((listLiftAll G' h b)^[k] μ₀) = (listLiftAll G' h b)^[k] μ₀ := by
  intro G' h b μ₀
  have hwf' := (compressParityGame_spec G hwf).1
  let V := edgeToVertexGame G' hwf'
  set R := (G'.owner.length + G'.edges.length) * (utList h b).length
  have hR_card : R =
      Fintype.card (Fin (G'.owner.length + G'.edges.length)) * (utList h b).length := by
    simp [R]
  have hfixV := (V.vLiftAll_iter_converges h b).2.2.2
  rw [← hR_card] at hfixV
  refine ⟨R, ?_⟩
  have hspR := listLiftAll_iter_spec G' hwf' h b R
  have hspR1 := listLiftAll_iter_spec G' hwf' h b (R + 1)
  dsimp only at hspR hspR1
  rw [Function.iterate_succ_apply'] at hspR1
  refine List.ext_getElem (by rw [hspR1.1, hspR.1]) fun i hi1 hi2 ↦ ?_
  have hi_lt : i < G'.owner.length + G'.edges.length := hspR.1 ▸ hi2
  have h1 := hspR1.2 ⟨i, hi_lt⟩
  have h2 := hspR.2 ⟨i, hi_lt⟩
  rw [list_getD_eq_getElem _ _ hi1] at h1
  rw [list_getD_eq_getElem _ _ hi2] at h2
  rw [h1, h2, Function.iterate_succ_apply']
  exact congrFun hfixV ⟨i, hi_lt⟩

private noncomputable def solverRounds (G : ParityGame) : ℕ :=
  if hwf : G.isWellFormed = true then
    Nat.find (exists_solver_fixpoint G ((ParityGame.isWellFormed_eq_true_iff G).mp hwf))
  else 0

private theorem solverRounds_le (G : ParityGame) (hwf : G.WellFormed) :
    let G' := compressParityGame G
    let h := (G'.maxPrio + 1) / 2
    let b := Nat.log 2 (G'.owner.length + G'.edges.length)
    solverRounds G ≤ (G'.owner.length + G'.edges.length) * (utList h b).length := by
  intro G' h b
  have hwf_b : G.isWellFormed = true := (ParityGame.isWellFormed_eq_true_iff G).mpr hwf
  simp only [solverRounds, dite_eq_left hwf_b]
  apply Nat.find_min'
  have hwf' := (compressParityGame_spec G hwf).1
  let V := edgeToVertexGame G' hwf'
  set R := (G'.owner.length + G'.edges.length) * (utList h b).length
  have hR_card : R =
      Fintype.card (Fin (G'.owner.length + G'.edges.length)) * (utList h b).length := by
    simp [R]
  have hfixV := (V.vLiftAll_iter_converges h b).2.2.2
  rw [← hR_card] at hfixV
  have hspR := listLiftAll_iter_spec G' hwf' h b R
  have hspR1 := listLiftAll_iter_spec G' hwf' h b (R + 1)
  dsimp only at hspR hspR1
  rw [Function.iterate_succ_apply'] at hspR1
  refine List.ext_getElem (by rw [hspR1.1, hspR.1]) fun i hi1 hi2 ↦ ?_
  have hi_lt : i < G'.owner.length + G'.edges.length := hspR.1 ▸ hi2
  have h1 := hspR1.2 ⟨i, hi_lt⟩
  have h2 := hspR.2 ⟨i, hi_lt⟩
  rw [list_getD_eq_getElem _ _ hi1] at h1
  rw [list_getD_eq_getElem _ _ hi2] at h2
  rw [h1, h2, Function.iterate_succ_apply']
  exact congrFun hfixV ⟨i, hi_lt⟩

private theorem solver_trajectory (G : ParityGame) :
    (∀ k < solverRounds G, encSolverState (solverStep^[k + 1] (solverInit G)) ≠ []) ∧
    encSolverState (solverStep^[solverRounds G + 1] (solverInit G)) = [] ∧
    (solverFin (solverStep^[solverRounds G] (solverInit G)) = true ↔ G ∈ ParityGameWin) ∧
    (∀ k ≤ solverRounds G,
      (encSolverState (solverStep^[k] (solverInit G))).length ≤
        4 * (encParityGame (compressParityGame G)).length + 8 * (encParityGame G).length +
          16 * ((encParityGame G).length + 1) ^ 3 + 30) := by
  by_cases hwf : G.WellFormed
  · have hwf_b : G.isWellFormed = true := (ParityGame.isWellFormed_eq_true_iff G).mpr hwf
    set G' := compressParityGame G
    have hwf' : G'.WellFormed := (compressParityGame_spec G hwf).1
    have hmax' : G'.maxPrio ≤ min G.maxPrio (2 * G.edges.length) := compressParityGame_maxPrio_le G
    have hlen_o : G'.owner.length = G.owner.length := by rw [compressParityGame_owner]
    have hlen_e : G'.edges.length = G.edges.length := compressParityGame_edges_length G
    set h := (G'.maxPrio + 1) / 2
    set b := Nat.log 2 (G'.owner.length + G'.edges.length)
    set μ₀ := List.replicate (G'.owner.length + G'.edges.length) (some (minUTree h b))
    have hh_eq : min (G'.edges.length + 1) ((G'.maxPrio + 1) >>> 1) = h := by
      have : (G'.maxPrio + 1) >>> 1 = (G'.maxPrio + 1) / 2 := by
        simp [Nat.shiftRight_eq_div_pow]
      rw [this]
      have hle : G'.maxPrio ≤ 2 * G'.edges.length := by
        rw [hlen_e]; exact hmax'.trans (min_le_right _ _)
      exact min_eq_right (by omega)
    have hb_eq : (G'.owner.length + G'.edges.length).size - 1 = b := nat_size_sub_one_eq_log2 _
    have hinit_eq : solverInit G = some ((G', (h, b)), μ₀) := by
      unfold solverInit
      rw [ite_eq_left hwf_b]
      simp only [G', hh_eq, hb_eq, μ₀]
    set r := solverRounds G
    have hr_def : r = Nat.find (exists_solver_fixpoint G hwf) := by
      simp [r, solverRounds, dite_eq_left hwf_b]
    have hr_fix : listLiftAll G' h b ((listLiftAll G' h b)^[r] μ₀) =
        (listLiftAll G' h b)^[r] μ₀ := by
      rw [hr_def]; exact Nat.find_spec (exists_solver_fixpoint G hwf)
    have hr_min : ∀ k < r,
        listLiftAll G' h b ((listLiftAll G' h b)^[k] μ₀) ≠ (listLiftAll G' h b)^[k] μ₀ := by
      intro k hk
      rw [hr_def] at hk
      exact Nat.find_min (exists_solver_fixpoint G hwf) hk
    have hnm_pos : 0 < G'.owner.length + G'.edges.length := by
      have hinit_lt : G'.init < G'.owner.length := hwf'.1; omega
    have hstate_k : ∀ k ≤ r,
        solverStep^[k] (solverInit G) = some ((G', (h, b)), (listLiftAll G' h b)^[k] μ₀) := by
      intro k
      induction k with
      | zero => intro _; exact hinit_eq
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (by omega)]
        simp only [solverStep]
        have hlen_k : ((listLiftAll G' h b)^[k] μ₀).length = G'.owner.length + G'.edges.length :=
          (listLiftAll_iter_spec G' hwf' h b k).1
        have hne_emp : ((listLiftAll G' h b)^[k] μ₀).isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (by omega))
        have hne_fix : decide (listLiftAll G' h b ((listLiftAll G' h b)^[k] μ₀) =
            (listLiftAll G' h b)^[k] μ₀) = false :=
          decide_eq_false (hr_min k (by omega))
        rw [hne_emp, hne_fix]
        simp only [Bool.false_eq_true, ↓reduceIte, Function.iterate_succ_apply']
    have hstep_nil : solverStep^[r + 1] (solverInit G) = none := by
      rw [Function.iterate_succ_apply', hstate_k r le_rfl]
      simp only [solverStep]
      have hlen_r : ((listLiftAll G' h b)^[r] μ₀).length = G'.owner.length + G'.edges.length :=
        (listLiftAll_iter_spec G' hwf' h b r).1
      have hne_emp : ((listLiftAll G' h b)^[r] μ₀).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (by omega))
      rw [hne_emp, decide_eq_true hr_fix]
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hstate_k (k + 1) (by omega)]
      simp [encSolverState]
    · rw [hstep_nil]; rfl
    · rw [hstate_k r le_rfl]
      have hlen_r : ((listLiftAll G' h b)^[r] μ₀).length = G'.owner.length + G'.edges.length :=
        (listLiftAll_iter_spec G' hwf' h b r).1
      have hne_emp : ((listLiftAll G' h b)^[r] μ₀).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (by omega))
      simp only [solverFin, hne_emp, Bool.false_eq_true, ↓reduceIte, Option.isSome_iff_ne_none]
      set R := (G'.owner.length + G'.edges.length) * (utList h b).length
      have hr_le_R : r ≤ R := solverRounds_le G hwf
      have hstay : ∀ j, (listLiftAll G' h b)^[r + j] μ₀ = (listLiftAll G' h b)^[r] μ₀ := by
        intro j; induction j with
        | zero => simp
        | succ j ihj =>
          rw [show r + (j + 1) = (r + j) + 1 by omega, Function.iterate_succ_apply', ihj, hr_fix]
      have hR_eq : (listLiftAll G' h b)^[r] μ₀ = (listLiftAll G' h b)^[R] μ₀ := by
        have := hstay (R - r)
        rw [Nat.add_sub_of_le hr_le_R] at this
        exact this.symm
      rw [hR_eq]
      have hsp := (listLiftAll_iter_spec G' hwf' h b R).2
        ⟨G'.init, by have hinit_lt : G'.init < G'.owner.length := hwf'.1; omega⟩
      dsimp only at hsp
      rw [hsp]
      have hR_card : R =
          Fintype.card (Fin (G'.owner.length + G'.edges.length)) * (utList h b).length := by
        simp [R]
      rw [hR_card]
      have hiff1 := (edgeToVertexGame G' hwf').vLiftAll_iter_ne_none_iff_eveWinsFrom
        ⟨G'.init, by have hinit_lt : G'.init < G'.owner.length := hwf'.1; omega⟩
      have hiff2 := edgeToVertexGame_eveWinsFrom_iff G' hwf'
      have hiff3 := (compressParityGame_spec G hwf).2
      dsimp only at hiff1
      have hcard_fin : Fintype.card (Fin (G'.owner.length + G'.edges.length)) =
          G'.owner.length + G'.edges.length := Fintype.card_fin _
      have hmp_eq : (edgeToVertexGame G' hwf').maxPrio = G'.maxPrio := rfl
      rw [hcard_fin, hmp_eq] at hiff1
      rw [hcard_fin]
      exact (hiff1.trans (hiff2.trans hiff3)).trans (by simp [mem_parityGameWin_iff, hwf])
    · intro k hk
      rw [hstate_k k hk]
      set N := (encParityGame G).length
      have hn_le : G'.owner.length ≤ N := by rw [hlen_o]; exact encParityGame_owner_le G
      have hm_le : G'.edges.length ≤ N := by rw [hlen_e]; exact encParityGame_edges_le G
      have hh_le : h ≤ N := by
        have hle : G'.maxPrio ≤ 2 * G'.edges.length := by
          rw [hlen_e]; exact hmax'.trans (min_le_right _ _)
        omega
      have hb_le : b ≤ 2 * N := by
        have h1 : b ≤ G'.owner.length + G'.edges.length := Nat.log_le_self 2 _
        omega
      have hsp := listLiftAll_iter_spec G' hwf' h b k
      dsimp only at hsp
      have hvalV := ((edgeToVertexGame G' hwf').vLiftAll_iter_converges h b).1 k
      have hmem_le : ∀ x ∈ (listLiftAll G' h b)^[k] μ₀,
          (encUTOpt x).length ≤ 1 + h * (2 * b + 1) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hi_lt : i < G'.owner.length + G'.edges.length := hsp.1 ▸ hi
        have hx_val : IsUTreeOpt h b (((listLiftAll G' h b)^[k] μ₀)[i]'hi) := by
          have hget := hsp.2 ⟨i, hi_lt⟩
          rw [list_getD_eq_getElem _ _ hi] at hget
          rw [hget]
          exact hvalV ⟨i, hi_lt⟩
        exact encUTOpt_length_le_of_isUTreeOpt hx_val
      have hlist_le : (encList encUTOpt ((listLiftAll G' h b)^[k] μ₀)).length ≤
          (G'.owner.length + G'.edges.length) * (2 * (1 + h * (2 * b + 1)) + 1) := by
        have h1 := length_encList_le encUTOpt ((listLiftAll G' h b)^[k] μ₀) hmem_le
        rwa [hsp.1] at h1
      have hcub : (G'.owner.length + G'.edges.length) * (2 * (1 + h * (2 * b + 1)) + 1) ≤
          16 * (N + 1) ^ 3 := by
        have h1 : G'.owner.length + G'.edges.length ≤ 2 * N := by omega
        have h2 : 2 * (1 + h * (2 * b + 1)) + 1 ≤ 8 * (N + 1) ^ 2 := by
          have : h * (2 * b + 1) ≤ N * (4 * N + 1) := Nat.mul_le_mul hh_le (by omega)
          nlinarith
        calc (G'.owner.length + G'.edges.length) * (2 * (1 + h * (2 * b + 1)) + 1)
            ≤ (2 * N) * (8 * (N + 1) ^ 2) := Nat.mul_le_mul h1 h2
          _ ≤ (2 * (N + 1)) * (8 * (N + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
          _ = 16 * (N + 1) ^ 3 := by ring
      have hN_cub : N ≤ (N + 1) ^ 3 := by
        have : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (N + 1)
        omega
      simp only [encSolverState, encOption_some, List.length_cons, length_encPair,
        encUnary_apply, List.length_replicate]
      omega
  · have hwf_false : G.isWellFormed = false :=
      Bool.eq_false_iff.mpr fun h ↦ hwf ((ParityGame.isWellFormed_eq_true_iff G).mp h)
    have hinit_eq : solverInit G = some ((G, (0, 0)), []) := by
      simp [solverInit, hwf_false]
    have hr0 : solverRounds G = 0 := by simp [solverRounds, hwf_false]
    refine ⟨fun k hk ↦ by omega, ?_, ?_, ?_⟩
    · rw [hr0, Nat.zero_add, Function.iterate_one, hinit_eq]; rfl
    · rw [hr0, Function.iterate_zero, id_eq, hinit_eq]
      simp [solverFin, mem_parityGameWin_iff, hwf]
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [Function.iterate_zero, id_eq, hinit_eq]
      simp only [encSolverState, encOption_some, List.length_cons, length_encPair,
        encUnary_apply, List.length_replicate, encList_nil, List.length_nil]
      omega

/-! ### Main Quasi-Polynomial and Fixed-Index Polynomial Complexity Theorems -/

private theorem solver_machine_core :
    ∃ c d D₀ L₀ : ℕ, 1 ≤ c ∧ 1 ≤ L₀ ∧ 1 ≤ D₀ ∧
      DecidableInTimeAndSpace ParityGameWin encParityGame
        (fun G ↦ c * (solverRounds G + 1) * (L₀ * ((encParityGame G).length + 1) ^ D₀) ^ d)
        (fun G ↦ c * (L₀ * ((encParityGame G).length + 1) ^ D₀) ^ d) := by
  obtain ⟨cc, dc, hcomp_len⟩ := computableInPolyTime_compressParityGame.polyBounded_length.exists_le
  let l : ParityGame → ℕ := fun G ↦
    4 * (cc * ((encParityGame G).length + 1) ^ dc) + 8 * (encParityGame G).length +
      16 * ((encParityGame G).length + 1) ^ 3 + 30
  have hl : ∀ G, ∀ k ≤ solverRounds G,
      (encSolverState (solverStep^[k] (solverInit G))).length ≤ l G := by
    intro G k hk
    have h1 := (solver_trajectory G).2.2.2 k hk
    have h2 := hcomp_len G
    dsimp only [l]; omega
  obtain ⟨c, d, htm⟩ := exists_computableInTimeAndSpace_iterateWhile
    poly_solverInit poly_solverStep poly_solverFin
    hl (fun G ↦ (solver_trajectory G).1) (fun G ↦ (solver_trajectory G).2.1)
  have hdec : DecidableInTimeAndSpace ParityGameWin encParityGame
      (fun G ↦ c * (solverRounds G + 1) * (l G + (encParityGame G).length + 1) ^ d)
      (fun G ↦ c * (l G + (encParityGame G).length + 1) ^ d) :=
    decidableInTimeAndSpace_iff.mpr
      ⟨fun G ↦ solverFin (solverStep^[solverRounds G] (solverInit G)), htm,
        fun G ↦ ((solver_trajectory G).2.2.1).symm⟩
  let D₀ := max dc 3
  let L₀ := 4 * cc + 56
  have hl_poly : ∀ G, l G + (encParityGame G).length + 1 ≤
      L₀ * ((encParityGame G).length + 1) ^ D₀ := by
    intro G
    set N := (encParityGame G).length
    have hp1 : (N + 1) ^ dc ≤ (N + 1) ^ D₀ :=
      Nat.pow_le_pow_right (Nat.succ_pos N) (le_max_left _ _)
    have hp3 : (N + 1) ^ 3 ≤ (N + 1) ^ D₀ :=
      Nat.pow_le_pow_right (Nat.succ_pos N) (le_max_right _ _)
    have hp1' : N + 1 ≤ (N + 1) ^ D₀ :=
      Nat.le_self_pow (show D₀ ≠ 0 by have : 3 ≤ D₀ := le_max_right _ _; omega) (N + 1)
    have h1 : 1 ≤ (N + 1) ^ D₀ := Nat.one_le_pow _ _ (Nat.succ_pos N)
    dsimp only [l, L₀]
    nlinarith
  refine ⟨max c 1, d, D₀, L₀, le_max_right _ _, by dsimp only [L₀]; omega,
    le_trans (by decide : 1 ≤ 3) (le_max_right _ _), ?_⟩
  refine hdec.mono (fun G ↦ ?_) (fun G ↦ ?_)
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_max_left _ _))
      (Nat.pow_le_pow_left (hl_poly G) d)
  · exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (hl_poly G) d)

/-- **Quasi-polynomial time and polynomial space parity game solver (Jurdziński–Lazić 2017):**
There exist absolute constants `C, K ≥ 1` and a multi-tape Turing machine deciding `ParityGameWin`
on every parity game `G` (of encoding length `N = (encParityGame G).length`) within time
`C * (N + 1) ^ (K * (Nat.log 2 (min G.maxPrio (2 * G.edges.length) + 2) + 1))` and polynomial space
`C * (N + 1) ^ K`. -/
theorem parityGameWin_decidableIn_qpoly_time_and_poly_space :
    ∃ C K : ℕ, 1 ≤ C ∧ 1 ≤ K ∧
      DecidableInTimeAndSpace ParityGameWin encParityGame
        (fun G ↦ C * ((encParityGame G).length + 1) ^
          (K * (Nat.log 2 (min G.maxPrio (2 * G.edges.length) + 2) + 1)))
        (fun G ↦ C * ((encParityGame G).length + 1) ^ K) := by
  obtain ⟨c, d, D₀, L₀, hc1, hL1, hD1, hdec⟩ := solver_machine_core
  have hr_qpoly : ∀ G, solverRounds G + 1 ≤
      3 * ((encParityGame G).length + 1) ^
        (2 * (Nat.log 2 (min G.maxPrio (2 * G.edges.length) + 2) + 4) + 1) := by
    intro G
    set N := (encParityGame G).length
    set d_eff := min G.maxPrio (2 * G.edges.length)
    set E := 2 * (Nat.log 2 (d_eff + 2) + 4)
    by_cases hwf : G.WellFormed
    · set G' := compressParityGame G
      set h := (G'.maxPrio + 1) / 2
      set b := Nat.log 2 (G'.owner.length + G'.edges.length)
      have hr := solverRounds_le G hwf
      have hlen_o : G'.owner.length = G.owner.length := by rw [compressParityGame_owner]
      have hlen_e : G'.edges.length = G.edges.length := compressParityGame_edges_length G
      have hnm_le : G'.owner.length + G'.edges.length ≤ 2 * N := by
        have h1 := encParityGame_owner_le G
        have h2 := encParityGame_edges_le G
        omega
      have hnm_pos : G'.owner.length + G'.edges.length ≠ 0 := by
        have hinit_lt : G'.init < G'.owner.length := (compressParityGame_spec G hwf).1.1; omega
      have h2b_le : 2 ^ b ≤ G'.owner.length + G'.edges.length :=
        Nat.pow_log_le_self 2 hnm_pos
      have hbase : 2 ^ b + 1 ≤ (N + 1) ^ 2 := by
        have : 2 * N + 1 ≤ (N + 1) ^ 2 := by nlinarith
        omega
      have hh_le : h + 1 ≤ d_eff + 2 := by
        have := compressParityGame_maxPrio_le G
        dsimp only [h, d_eff, G']; omega
      have hlog_le : Nat.log 2 (h + 1) ≤ Nat.log 2 (d_eff + 2) := Nat.log_mono_right hh_le
      have hut : (utList h b).length ≤ ((N + 1) ^ 2) ^ (Nat.log 2 (d_eff + 2) + 4) :=
        (utList_length_le_qpoly h b).trans
          ((Nat.pow_le_pow_left hbase _).trans
            (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (Nat.succ_pos N)) (by omega)))
      have hut' : (utList h b).length ≤ (N + 1) ^ E := by
        simpa only [E, ← pow_mul] using hut
      have h1_le : 1 ≤ (N + 1) ^ (E + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
      have hmul : (G'.owner.length + G'.edges.length) * (utList h b).length ≤
          2 * (N + 1) ^ (E + 1) := by
        calc (G'.owner.length + G'.edges.length) * (utList h b).length
            ≤ (2 * (N + 1)) * (N + 1) ^ E := Nat.mul_le_mul (by omega) hut'
          _ = 2 * ((N + 1) * (N + 1) ^ E) := Nat.mul_assoc 2 (N + 1) _
          _ = 2 * (N + 1) ^ (E + 1) := by rw [← pow_succ']
      have hr' : solverRounds G ≤ (G'.owner.length + G'.edges.length) * (utList h b).length := hr
      omega
    · have hwf_f : G.isWellFormed = false :=
        Bool.eq_false_iff.mpr fun h ↦ hwf ((ParityGame.isWellFormed_eq_true_iff G).mp h)
      have hr0 : solverRounds G = 0 := by simp [solverRounds, hwf_f]
      rw [hr0]
      have : 1 ≤ (N + 1) ^ (E + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
      omega
  set C := 3 * c * L₀ ^ d
  set K := D₀ * d + 9
  have hLd1 : 1 ≤ L₀ ^ d := Nat.one_le_pow _ _ hL1
  have hC1 : 1 ≤ C := by dsimp only [C]; nlinarith
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  refine ⟨C, K, hC1, hK1, hdec.mono (fun G ↦ ?_) (fun G ↦ ?_)⟩
  · set N := (encParityGame G).length
    set lg := Nat.log 2 (min G.maxPrio (2 * G.edges.length) + 2)
    have hpow_split : (L₀ * (N + 1) ^ D₀) ^ d = L₀ ^ d * (N + 1) ^ (D₀ * d) := by
      rw [mul_pow, ← pow_mul]
    rw [hpow_split]
    have hstep1 : c * (solverRounds G + 1) * (L₀ ^ d * (N + 1) ^ (D₀ * d)) ≤
        C * (N + 1) ^ (2 * (lg + 4) + 1 + D₀ * d) := by
      have h1 := hr_qpoly G
      calc c * (solverRounds G + 1) * (L₀ ^ d * (N + 1) ^ (D₀ * d))
          ≤ c * (3 * (N + 1) ^ (2 * (lg + 4) + 1)) * (L₀ ^ d * (N + 1) ^ (D₀ * d)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
        _ = (3 * c * L₀ ^ d) * ((N + 1) ^ (2 * (lg + 4) + 1) * (N + 1) ^ (D₀ * d)) := by ring
        _ = C * (N + 1) ^ (2 * (lg + 4) + 1 + D₀ * d) := by rw [← pow_add]
    have hexp : 2 * (lg + 4) + 1 + D₀ * d ≤ K * (lg + 1) := by
      have hK_eq : K * (lg + 1) = D₀ * d * lg + D₀ * d + 9 * lg + 9 := by dsimp only [K]; ring
      omega
    exact hstep1.trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos N) hexp))
  · set N := (encParityGame G).length
    have hpow_split : (L₀ * (N + 1) ^ D₀) ^ d = L₀ ^ d * (N + 1) ^ (D₀ * d) := by
      rw [mul_pow, ← pow_mul]
    rw [hpow_split]
    have h1 : c * (L₀ ^ d * (N + 1) ^ (D₀ * d)) ≤ C * (N + 1) ^ (D₀ * d) := by
      have hc : c * L₀ ^ d ≤ C := by
        have hCeq : C = 3 * (c * L₀ ^ d) := by dsimp only [C]; ring
        omega
      calc c * (L₀ ^ d * (N + 1) ^ (D₀ * d))
          = (c * L₀ ^ d) * (N + 1) ^ (D₀ * d) := (Nat.mul_assoc _ _ _).symm
        _ ≤ C * (N + 1) ^ (D₀ * d) := Nat.mul_le_mul_right _ hc
    exact h1.trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos N) (by dsimp only [K]; omega)))

/-- **Quasi-polynomial `DTIME` membership for parity games:**
`ParityGameWin ∈ DTIME encParityGame (fun n ↦ (n + 1) ^ (K * (Nat.log 2 (n + 2) + 1)))`. -/
theorem parityGameWin_mem_DTIME_qpoly :
    ∃ K : ℕ, 1 ≤ K ∧
      ParityGameWin ∈ DTIME encParityGame
        (fun n ↦ (n + 1) ^ (K * (Nat.log 2 (n + 2) + 1))) := by
  obtain ⟨C, K, _, hK1, hdec⟩ := parityGameWin_decidableIn_qpoly_time_and_poly_space
  refine ⟨2 * K, by omega, C, 0, fun n ↦ C * (n + 1) ^ K, ?_⟩
  refine hdec.mono (fun G ↦ ?_) (fun _ ↦ le_rfl)
  set N := (encParityGame G).length
  have hm_le : G.edges.length ≤ N := encParityGame_edges_le G
  have hdeff : min G.maxPrio (2 * G.edges.length) + 2 ≤ (N + 2) * 2 := by omega
  have hlog : Nat.log 2 (min G.maxPrio (2 * G.edges.length) + 2) ≤ Nat.log 2 (N + 2) + 1 := by
    have h1 : Nat.log 2 (min G.maxPrio (2 * G.edges.length) + 2) ≤ Nat.log 2 ((N + 2) * 2) :=
      Nat.log_mono_right hdeff
    have h2 : Nat.log 2 ((N + 2) * 2) = Nat.log 2 (N + 2) + 1 :=
      Nat.log_mul_base (by decide) (by omega)
    omega
  have hexp : K * (Nat.log 2 (min G.maxPrio (2 * G.edges.length) + 2) + 1) ≤
      (2 * K) * (Nat.log 2 (N + 2) + 1) := by nlinarith
  rw [Nat.add_zero]
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos N) hexp)

/-- Fixed-priority-index parity games: well-formed or arbitrary parity games with `maxPrio ≤ d`. -/
abbrev FixedPriorityParityGame (d : ℕ) : Type :=
  { G : ParityGame // G.maxPrio ≤ d }

/-- Binary/unary encoding of `FixedPriorityParityGame d` inherited from `encParityGame`. -/
@[expose] def encFixedPriorityParityGame (d : ℕ) : FixedPriorityParityGame d ↪ List Bool :=
  (Function.Embedding.subtype _).trans encParityGame

/-- Decision problem for parity games with priority index bounded by `d`. -/
@[expose] def FixedPriorityParityGameWin (d : ℕ) : Set (FixedPriorityParityGame d) :=
  { G | G.1 ∈ ParityGameWin }

/-- Membership characterization for `FixedPriorityParityGameWin`. -/
@[simp] theorem mem_fixedPriorityParityGameWin_iff {d : ℕ} {G : FixedPriorityParityGame d} :
    G ∈ FixedPriorityParityGameWin d ↔ G.1 ∈ ParityGameWin := Iff.rfl

/-- **Fixed-priority parity games are in `P`:** for every fixed priority bound `d`, deciding
`FixedPriorityParityGameWin d` belongs to `Cslib.Complexity.P`. -/
theorem fixedPriorityParityGameWin_mem_P (d : ℕ) :
    FixedPriorityParityGameWin d ∈ P (encFixedPriorityParityGame d) := by
  obtain ⟨c, df, D₀, L₀, _, _, _, hdec⟩ := solver_machine_core
  obtain ⟨f, hf, hiff⟩ := decidableInTimeAndSpace_iff.mp hdec
  set hmax := (d + 1) / 2
  let tPoly : ℕ → ℕ := fun N ↦
    c * (4 * (N + 1) ^ 2 * (3 * N + d + 2) ^ hmax + 1) * (L₀ * (N + 1) ^ D₀) ^ df
  have ht_poly : Cslib.PolynomiallyBounded tPoly := by
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨c * (4 * (d + 3) ^ hmax + 1) * L₀ ^ df, 2 + hmax + D₀ * df, fun N ↦ ?_⟩
    dsimp only [tPoly]
    have hbase : 3 * N + d + 2 ≤ (d + 3) * (N + 1) := by nlinarith
    have hpow1 : (3 * N + d + 2) ^ hmax ≤ (d + 3) ^ hmax * (N + 1) ^ hmax := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hbase hmax
    have hpow2 : (L₀ * (N + 1) ^ D₀) ^ df = L₀ ^ df * (N + 1) ^ (D₀ * df) := by
      rw [mul_pow, ← pow_mul]
    have h1 : 1 ≤ (N + 1) ^ (2 + hmax) := Nat.one_le_pow _ _ (Nat.succ_pos N)
    have hmid : 4 * (N + 1) ^ 2 * (3 * N + d + 2) ^ hmax + 1 ≤
        (4 * (d + 3) ^ hmax + 1) * (N + 1) ^ (2 + hmax) := by
      have ha : 4 * (N + 1) ^ 2 * (3 * N + d + 2) ^ hmax ≤
          4 * (d + 3) ^ hmax * (N + 1) ^ (2 + hmax) := by
        calc 4 * (N + 1) ^ 2 * (3 * N + d + 2) ^ hmax
            ≤ 4 * (N + 1) ^ 2 * ((d + 3) ^ hmax * (N + 1) ^ hmax) :=
              Nat.mul_le_mul_left _ hpow1
          _ = 4 * (d + 3) ^ hmax * ((N + 1) ^ 2 * (N + 1) ^ hmax) := by ring
          _ = 4 * (d + 3) ^ hmax * (N + 1) ^ (2 + hmax) := by rw [← pow_add]
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hpow2]
    calc c * (4 * (N + 1) ^ 2 * (3 * N + d + 2) ^ hmax + 1) * (L₀ ^ df * (N + 1) ^ (D₀ * df))
        ≤ c * ((4 * (d + 3) ^ hmax + 1) * (N + 1) ^ (2 + hmax)) *
            (L₀ ^ df * (N + 1) ^ (D₀ * df)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmid)
      _ = (c * (4 * (d + 3) ^ hmax + 1) * L₀ ^ df) *
            ((N + 1) ^ (2 + hmax) * (N + 1) ^ (D₀ * df)) := by ring
      _ = c * (4 * (d + 3) ^ hmax + 1) * L₀ ^ df * (N + 1) ^ (2 + hmax + D₀ * df) := by
          rw [← pow_add]
  have hdec_sub : DecidableInTimeAndSpace (FixedPriorityParityGameWin d)
      (encFixedPriorityParityGame d)
      (fun G ↦ tPoly (encFixedPriorityParityGame d G).length)
      (fun G ↦ c * (L₀ * ((encParityGame G.1).length + 1) ^ D₀) ^ df) := by
    rw [decidableInTimeAndSpace_iff]
    refine ⟨fun G ↦ f G.1, ?_, fun G ↦ hiff G.1⟩
    have hcomp : ComputableInTimeAndSpace (fun G : FixedPriorityParityGame d ↦ f G.1)
        (encFixedPriorityParityGame d) encBool
        (fun G ↦ c * (solverRounds G.1 + 1) * (L₀ * ((encParityGame G.1).length + 1) ^ D₀) ^ df)
        (fun G ↦ c * (L₀ * ((encParityGame G.1).length + 1) ^ D₀) ^ df) := by
      rcases hf with ⟨k, S, hfin, tm, htm⟩
      exact ⟨k, S, hfin, tm, fun G ↦ htm G.1⟩
    refine hcomp.mono (fun G ↦ ?_) (fun _ ↦ le_rfl)
    set N := (encParityGame G.1).length
    have hlen_eq : (encFixedPriorityParityGame d G).length = N := rfl
    rw [hlen_eq]
    dsimp only [tPoly]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c ?_)
    by_cases hwf : G.1.WellFormed
    · set G' := compressParityGame G.1
      set h := (G'.maxPrio + 1) / 2
      set b := Nat.log 2 (G'.owner.length + G'.edges.length)
      have hr : solverRounds G.1 ≤ (G'.owner.length + G'.edges.length) * (utList h b).length :=
        solverRounds_le G.1 hwf
      have hlen_o : G'.owner.length = G.1.owner.length := by rw [compressParityGame_owner]
      have hlen_e : G'.edges.length = G.1.edges.length := compressParityGame_edges_length G.1
      have hnm_le : G'.owner.length + G'.edges.length ≤ 2 * N := by
        have h1 := encParityGame_owner_le G.1
        have h2 := encParityGame_edges_le G.1
        omega
      have hnm_pos : G'.owner.length + G'.edges.length ≠ 0 := by
        have hinit_lt : G'.init < G'.owner.length := (compressParityGame_spec G.1 hwf).1.1; omega
      have h2b_le : 2 ^ b ≤ G'.owner.length + G'.edges.length := Nat.pow_log_le_self 2 hnm_pos
      have hb_le : b ≤ 2 * N := (Nat.log_le_self 2 _).trans hnm_le
      have hh_le : h ≤ hmax := by
        have hmax' : G'.maxPrio ≤ d :=
          (compressParityGame_maxPrio_le G.1).trans ((min_le_left _ _).trans G.2)
        dsimp only [h, hmax]; omega
      have hbase : b + h + 1 ≤ 3 * N + d + 2 := by
        have : h ≤ d + 1 := by dsimp only [hmax] at hh_le; omega
        omega
      have hut : (utList h b).length ≤ (2 * (N + 1)) * (3 * N + d + 2) ^ hmax := by
        calc (utList h b).length
            ≤ 2 ^ b * (b + h + 1) ^ h := utList_length_le_poly h b
          _ ≤ (2 * (N + 1)) * (3 * N + d + 2) ^ h :=
              Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hbase h)
          _ ≤ (2 * (N + 1)) * (3 * N + d + 2) ^ hmax :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hh_le)
      have hprod : (G'.owner.length + G'.edges.length) * (utList h b).length ≤
          4 * (N + 1) ^ 2 * (3 * N + d + 2) ^ hmax := by
        calc (G'.owner.length + G'.edges.length) * (utList h b).length
            ≤ (2 * (N + 1)) * ((2 * (N + 1)) * (3 * N + d + 2) ^ hmax) :=
              Nat.mul_le_mul (by omega) hut
          _ = 4 * (N + 1) ^ 2 * (3 * N + d + 2) ^ hmax := by ring
      omega
    · have hwf_f : G.1.isWellFormed = false :=
        Bool.eq_false_iff.mpr fun h ↦ hwf ((ParityGame.isWellFormed_eq_true_iff G.1).mp h)
      have hr0 : solverRounds G.1 = 0 := by simp [solverRounds, hwf_f]
      rw [hr0]; omega
  exact mem_P_of_decidableInTimeAndSpace ht_poly hdec_sub

end Papers.arxiv_2310_13498
