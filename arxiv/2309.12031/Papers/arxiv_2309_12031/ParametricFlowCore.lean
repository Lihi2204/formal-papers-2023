module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12031.ParametricFlowPrimitives
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Skew-Symmetric Rational Parametric Relabel-to-Front Core

Reusable `TimeM ℕ` implementation of the parametric Relabel-to-Front push–relabel method
of Gallo, Grigoriadis, and Tarjan (1989) over `ℚ` on `Fin N`, supporting monotone capacity
increases on source-incident arcs `(s, v)` without resetting vertex heights `h`, current-arc
pointers `cur`, or the topological vertex list `L`.

## Main definitions

* `QPRState`, `QCurrentArcInv`, `QTopoOrder`, `QPRInv`: state and global invariants.
* `qPRInit`, `qDischarge`, `qRTFPhase`, `qParamUpdate`: executable `TimeM ℕ` operations.

## Main results

* `qPRInit_inv`, `qDischarge_spec`, `qRTFPhase_spec`, `qParamUpdate_inv`: exact preservation
  of all global `O(N³)` amortized invariants and common-denominator bounds across phases.
* `qRTFPhase_minCut`: minimum `s`-`t` cut extraction at the end of any phase (`todo = []`).
* `qPRInv_counters_cubic`: global `O(N³)` counter upper bound across `≤ N` parametric phases.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset Cslib.Algorithms.Lean

section QPRCore

/-! ### Executable `TimeM ℕ` parametric Relabel-to-Front state and invariant -/

/-- State of the rational parametric Relabel-to-Front algorithm on `Fin N`. -/
structure QPRState (N : ℕ) where
  /-- Current skew-symmetric rational preflow. -/
  f : Fin N → Fin N → ℚ
  /-- Current distance/height labeling. -/
  h : Fin N → ℕ
  /-- Current-arc scan list (suffix of `List.finRange N`) at each vertex. -/
  cur : Fin N → List (Fin N)
  /-- Prefix of non-terminal vertices already inactive in the current phase. -/
  done : List (Fin N)
  /-- Remaining non-terminal vertices to inspect in the current phase. -/
  todo : List (Fin N)
  /-- Cumulative relabel operations across all phases. -/
  relabels : ℕ
  /-- Cumulative saturating pushes across all phases. -/
  satPushes : ℕ
  /-- Cumulative nonsaturating pushes across all phases. -/
  nonsatPushes : ℕ
  /-- Cumulative current-arc advances across all phases. -/
  advances : ℕ
  /-- Cumulative discharge calls across all phases. -/
  discharges : ℕ
  /-- Trace of intermediate rational numbers produced during execution. -/
  traceRats : List ℚ

/-- Current-arc invariant: no vertex before `cur u` in `List.finRange N` is admissible from `u`. -/
def QCurrentArcInv {N : ℕ} (cap f : Fin N → Fin N → ℚ) (h : Fin N → ℕ)
    (s t : Fin N) (cur : Fin N → List (Fin N)) : Prop :=
  ∀ u : Fin N, u ≠ s → u ≠ t →
    ∃ pre : List (Fin N), pre ++ cur u = List.finRange N ∧
      ∀ v ∈ pre, ¬(0 < qResCap cap f u v ∧ h u = h v + 1)

/-- Topological-order invariant on the non-terminal vertex list `L`. -/
def QTopoOrder {N : ℕ} (cap f : Fin N → Fin N → ℚ) (h : Fin N → ℕ) (L : List (Fin N)) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, 0 < qResCap cap f u v → h u = h v + 1 → QBefore u v L

/-- Global invariant for parametric Relabel-to-Front after `phases` parametric updates with
common denominator `D` and magnitude bound `B_cap` on capacities. -/
structure QPRInv {N : ℕ} (s t : Fin N) (cap : Fin N → Fin N → ℚ)
    (phases D : ℕ) (B_cap : ℚ) (st : QPRState N) : Prop where
  /-- Skew-symmetry `f u v = -f v u`. -/
  skew : ∀ u v, st.f u v = -st.f v u
  /-- Capacity constraint `f u v ≤ cap u v`. -/
  cap_le : ∀ u v, st.f u v ≤ cap u v
  /-- Non-negative excess at every non-source vertex. -/
  exc_nn : ∀ v, v ≠ s → 0 ≤ qExcess st.f v
  /-- Height of source is `N`. -/
  hs : st.h s = N
  /-- Height of sink is `0`. -/
  ht : st.h t = 0
  /-- Height upper bound `h v ≤ 2 * N`. -/
  h_le : ∀ v, st.h v ≤ 2 * N
  /-- Valid residual labeling `0 < resCap u v → h u ≤ h v + 1`. -/
  valid : ∀ u v, 0 < qResCap cap st.f u v → st.h u ≤ st.h v + 1
  /-- Current-arc invariant for all non-terminal vertices. -/
  curInv : QCurrentArcInv cap st.f st.h s t st.cur
  /-- The full list `done ++ todo` has no duplicates. -/
  nodup : (st.done ++ st.todo).Nodup
  /-- The full list `done ++ todo` contains exactly all non-terminal vertices. -/
  mem_iff : ∀ v, v ∈ st.done ++ st.todo ↔ v ≠ s ∧ v ≠ t
  /-- Topological order on `done ++ todo`. -/
  topo : QTopoOrder cap st.f st.h (st.done ++ st.todo)
  /-- All vertices in `done` are inactive. -/
  done_inactive : ∀ v ∈ st.done, qExcess st.f v = 0
  /-- Relabels bounded by total height sum. -/
  relabels_le : st.relabels ≤ ∑ v : Fin N, st.h v
  /-- Saturating pushes bounded by `qSatPot`. -/
  sat_le : st.satPushes ≤ qSatPot cap st.f st.h s
  /-- Current-arc advance potential bound. -/
  adv_le : st.advances + ∑ v : Fin N, (st.cur v).length ≤ N * N + N * st.relabels
  /-- Discharge count potential bound across all phases. -/
  disch_le : st.discharges + st.todo.length ≤ N * (phases + 1) + (N + 1) * st.relabels
  /-- At most one nonsaturating push per discharge. -/
  nonsat_le : st.nonsatPushes ≤ st.discharges
  /-- Every flow entry is an integer multiple of `1 / D` with `|f u v| ≤ B_cap`. -/
  f_bound : ∀ u v, RatDvdBound D B_cap (st.f u v)
  /-- Every traced rational is an integer multiple of `1 / D` with `|q| ≤ (N + 2) * B_cap`. -/
  trace_bound : ∀ q ∈ st.traceRats, RatDvdBound D ((N + 2 : ℚ) * B_cap) q

/-- Initial state saturating all source-incident arcs `(s, v)` (`v ≠ s`). -/
@[expose] def qPRInit {N : ℕ} (s t : Fin N) (cap : Fin N → Fin N → ℚ) : QPRState N where
  f := fun u v =>
    if u = s ∧ v ≠ s then cap s v
    else if v = s ∧ u ≠ s then -cap s u
    else 0
  h := fun v => if v = s then N else 0
  cur := fun _ => List.finRange N
  done := []
  todo := qNonTermList N s t
  relabels := 0
  satPushes := 0
  nonsatPushes := 0
  advances := 0
  discharges := 0
  traceRats := []

theorem qPRInit_inv {N : ℕ} {s t : Fin N} (hst : s ≠ t) {cap : Fin N → Fin N → ℚ}
    (hCapNN : ∀ u v, 0 ≤ cap u v) (hCapDiag : ∀ u, cap u u = 0)
    {D : ℕ} {B_cap : ℚ} (hB : 0 ≤ B_cap) (hCapB : ∀ u v, RatDvdBound D B_cap (cap u v)) :
    QPRInv s t cap 0 D B_cap (qPRInit s t cap) := by
  refine
    { skew := fun u v => by
        dsimp only [qPRInit]
        by_cases h1 : u = s ∧ v ≠ s
        · rcases h1 with ⟨rfl, hvs⟩; simp [hvs]
        · by_cases h2 : v = s ∧ u ≠ s
          · rcases h2 with ⟨rfl, hus⟩; simp [hus]
          · simp [h1, h2]
      cap_le := fun u v => by
        dsimp only [qPRInit]
        split_ifs with h1 h2
        · rcases h1 with ⟨rfl, _⟩; exact le_rfl
        · rcases h2 with ⟨rfl, _⟩; linarith [hCapNN v u, hCapNN u v]
        · exact hCapNN u v
      exc_nn := fun v hvs => by
        rw [qExcess_eq]
        dsimp only [qPRInit]
        rw [Finset.sum_eq_single s]
        · simp [hvs, hCapNN s v]
        · intro u _ hus; simp [hus, hvs]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      hs := by simp [qPRInit]
      ht := by simp [qPRInit, hst.symm]
      h_le := fun v => by dsimp only [qPRInit]; split_ifs <;> omega
      valid := fun u v hrc => by
        rw [qResCap_eq] at hrc
        dsimp only [qPRInit] at hrc ⊢
        by_cases hus : u = s
        · subst hus
          by_cases hvs : v = u
          · subst hvs; simp [hCapDiag v] at hrc
          · simp [hvs] at hrc
        · simp [hus]
      curInv := fun u _ _ => ⟨[], by simp [qPRInit], fun _ hv => by simp at hv⟩
      nodup := by simpa [qPRInit] using qNonTermList_nodup N s t
      mem_iff := fun v => by simpa [qPRInit] using mem_qNonTermList N s t v
      topo := fun u hu v hv _ hh => by
        have hus : u ≠ s := ((mem_qNonTermList N s t u).mp (by simpa [qPRInit] using hu)).1
        have hvs : v ≠ s := ((mem_qNonTermList N s t v).mp (by simpa [qPRInit] using hv)).1
        simp [qPRInit, hus, hvs] at hh
      done_inactive := fun _ hv => by simp [qPRInit] at hv
      relabels_le := Nat.zero_le _
      sat_le := Nat.zero_le _
      adv_le := by simp [qPRInit, List.length_finRange]
      disch_le := by simpa [qPRInit] using length_qNonTermList_le N s t
      nonsat_le := le_rfl
      f_bound := fun u v => by
        dsimp only [qPRInit]
        split_ifs with h1 h2
        · exact hCapB s v
        · exact ratDvdBound_neg (hCapB s u)
        · exact ratDvdBound_zero D hB
      trace_bound := fun _ hq => by simp [qPRInit] at hq }

/-- Relabel height of vertex `u`: `1 + min {h v | 0 < qResCap cap f u v}`. -/
def qRelabelHeight {N : ℕ} (cap f : Fin N → Fin N → ℚ) (h : Fin N → ℕ) (u : Fin N) : ℕ :=
  let nbrs := Finset.univ.filter fun v : Fin N => 0 < qResCap cap f u v
  if hne : nbrs.Nonempty then 1 + (nbrs.image h).min' (hne.image h) else h u + 1

/-- Discharge fuel sufficient for a single `qDischarge` call on `Fin N`. -/
@[expose] def qDischargeFuel (N : ℕ) : ℕ :=
  2 * N * (N + 1) + N + 2

/-- Inner discharge loop for a single vertex `u` with current-arc pointer `st.cur u`, returning
the updated `(st, relabeled)` pair in `TimeM ℕ`. -/
def qDischargeAux {N : ℕ} (cap : Fin N → Fin N → ℚ) (u : Fin N) :
    ℕ → QPRState N → Bool → TimeM ℕ (QPRState N × Bool)
  | 0, st, rel => pure (st, rel)
  | fuel + 1, st, rel => do
    let ex := qExcess st.f u
    if ex ≤ 0 then
      pure (st, rel)
    else
      match st.cur u with
      | [] =>
        TimeM.tick (N + 1)
        let hnew := qRelabelHeight cap st.f st.h u
        let st' : QPRState N :=
          { st with
            h := Function.update st.h u hnew
            cur := Function.update st.cur u (List.finRange N)
            relabels := st.relabels + 1 }
        qDischargeAux cap u fuel st' true
      | v :: vs =>
        TimeM.tick 1
        let rc := qResCap cap st.f u v
        if 0 < rc ∧ st.h u = st.h v + 1 then
          let δ := min ex rc
          let f' := qPushFlow st.f u v δ
          let isSat := decide (δ = rc)
          let st' : QPRState N :=
            { st with
              f := f'
              cur := if isSat then Function.update st.cur u vs else st.cur
              satPushes := st.satPushes + if isSat then 1 else 0
              nonsatPushes := st.nonsatPushes + if isSat then 0 else 1
              advances := st.advances + if isSat then 1 else 0
              traceRats := δ :: ex :: rc :: (st.f u v + δ) :: (st.f v u - δ) :: st.traceRats }
          qDischargeAux cap u fuel st' rel
        else
          let st' : QPRState N :=
            { st with
              cur := Function.update st.cur u vs
              advances := st.advances + 1 }
          qDischargeAux cap u fuel st' rel

/-- Discharge vertex `u` at the front of `st.todo` and update `done`/`todo` per Relabel-to-Front. -/
def qDischarge {N : ℕ} (cap : Fin N → Fin N → ℚ) (u : Fin N) (rest : List (Fin N))
    (st : QPRState N) : TimeM ℕ (QPRState N) := do
  TimeM.tick 1
  let (st', rel) ← qDischargeAux cap u (qDischargeFuel N) st false
  if rel then
    pure { st' with done := [u], todo := st.done ++ rest, discharges := st'.discharges + 1 }
  else
    pure { st' with done := st.done ++ [u], todo := rest, discharges := st'.discharges + 1 }

/-- Helper invariant maintained during `qDischargeAux` for a single vertex `u` with
`done ++ u :: rest` as the current Relabel-to-Front vertex ordering. -/
private structure QDischLoopInv {N : ℕ} (s t u : Fin N) (done rest : List (Fin N))
    (cap : Fin N → Fin N → ℚ) (D : ℕ) (B_cap : ℚ) (st : QPRState N) (rel : Bool) : Prop where
  skew : ∀ a b, st.f a b = -st.f b a
  cap_le : ∀ a b, st.f a b ≤ cap a b
  exc_nn : ∀ v, v ≠ s → 0 ≤ qExcess st.f v
  hs : st.h s = N
  ht : st.h t = 0
  h_le : ∀ v, st.h v ≤ 2 * N
  valid : ∀ a b, 0 < qResCap cap st.f a b → st.h a ≤ st.h b + 1
  curInv : QCurrentArcInv cap st.f st.h s t st.cur
  topo : QTopoOrder cap st.f st.h (if rel then u :: (done ++ rest) else done ++ u :: rest)
  done_inactive : rel = false → ∀ v ∈ done, qExcess st.f v = 0
  relabels_le : st.relabels ≤ ∑ v : Fin N, st.h v
  sat_le : st.satPushes ≤ qSatPot cap st.f st.h s
  adv_le : st.advances + ∑ v : Fin N, (st.cur v).length ≤ N * N + N * st.relabels
  f_bound : ∀ a b, RatDvdBound D B_cap (st.f a b)
  trace_bound : ∀ q ∈ st.traceRats, RatDvdBound D ((N + 2 : ℚ) * B_cap) q

private theorem qDischargeAux_mono {N : ℕ} (cap : Fin N → Fin N → ℚ) (u : Fin N) (k : ℕ) :
    ∀ (s0 : QPRState N) (r0 : Bool),
      s0.advances ≤ (qDischargeAux cap u k s0 r0).ret.1.advances ∧
      s0.nonsatPushes ≤ (qDischargeAux cap u k s0 r0).ret.1.nonsatPushes := by
  induction k with
  | zero => intro _ _; exact ⟨le_rfl, le_rfl⟩
  | succ k ihk =>
    intro s0 r0
    dsimp only [qDischargeAux]
    by_cases hex : qExcess s0.f u ≤ 0
    · simp only [hex, ↓reduceIte, TimeM.ret_pure]
      exact ⟨le_rfl, le_rfl⟩
    · simp only [hex, ↓reduceIte]
      cases s0.cur u with
      | nil =>
        simp only [TimeM.ret_bind]
        exact ihk { s0 with
          h := Function.update s0.h u (qRelabelHeight cap s0.f s0.h u)
          cur := Function.update s0.cur u (List.finRange N)
          relabels := s0.relabels + 1 } true
      | cons v vs =>
        simp only [TimeM.ret_bind]
        by_cases hadm : 0 < qResCap cap s0.f u v ∧ s0.h u = s0.h v + 1
        · simp only [hadm, and_self, ↓reduceIte]
          let ex := qExcess s0.f u
          let rc := qResCap cap s0.f u v
          let δ := min ex rc
          let sat := decide (δ = rc)
          let s1 : QPRState N :=
            { s0 with
              f := qPushFlow s0.f u v δ
              cur := if sat then Function.update s0.cur u vs else s0.cur
              satPushes := s0.satPushes + if sat then 1 else 0
              nonsatPushes := s0.nonsatPushes + if sat then 0 else 1
              advances := s0.advances + if sat then 1 else 0
              traceRats :=
                δ :: ex :: rc :: (s0.f u v + δ) :: (s0.f v u - δ) :: s0.traceRats }
          have h1 := ihk s1 r0
          exact ⟨(Nat.le_add_right _ _).trans h1.1, (Nat.le_add_right _ _).trans h1.2⟩
        · simp only [hadm, ↓reduceIte]
          let s1 : QPRState N :=
            { s0 with
              cur := Function.update s0.cur u vs
              advances := s0.advances + 1 }
          have h1 := ihk s1 r0
          exact ⟨(Nat.le_add_right _ _).trans h1.1, h1.2⟩

private theorem qDischargeAux_spec {N : ℕ} {s t u : Fin N} {done rest : List (Fin N)}
    {cap : Fin N → Fin N → ℚ} {D : ℕ} {B_cap : ℚ}
    (hCapNN : ∀ a b, 0 ≤ cap a b)
    (hCapB : ∀ a b, RatDvdBound D B_cap (cap a b))
    (hB : 0 ≤ B_cap)
    (hnd : (done ++ u :: rest).Nodup)
    (hmem : ∀ v, v ∈ done ++ u :: rest ↔ v ≠ s ∧ v ≠ t)
    (fuel : ℕ) (st : QPRState N) (rel : Bool)
    (hinv : QDischLoopInv s t u done rest cap D B_cap st rel)
    (hfuel : (2 * N - st.h u) * (N + 1) + (st.cur u).length + 1 ≤ fuel) :
    let out := qDischargeAux cap u fuel st rel
    let st' := out.ret.1
    let rel' := out.ret.2
    QDischLoopInv s t u done rest cap D B_cap st' rel' ∧
    qExcess st'.f u = 0 ∧
    st'.done = st.done ∧
    st'.todo = st.todo ∧
    st'.discharges = st.discharges ∧
    st.relabels ≤ st'.relabels ∧
    (rel = true → rel' = true) ∧
    (rel = false → rel' = true → st.relabels + 1 ≤ st'.relabels) ∧
    st'.nonsatPushes ≤ st.nonsatPushes + 1 ∧
    out.time ≤ (N + 1) * (st'.relabels - st.relabels) +
      (st'.advances - st.advances) + (st'.nonsatPushes - st.nonsatPushes) := by
  have hus : u ≠ s := (hmem u).mp (List.mem_append_right done List.mem_cons_self) |>.1
  have hut : u ≠ t := (hmem u).mp (List.mem_append_right done List.mem_cons_self) |>.2
  induction fuel generalizing st rel with
  | zero => omega
  | succ fuel ih =>
    dsimp only [qDischargeAux]
    by_cases hex : qExcess st.f u ≤ 0
    · simp only [hex, ↓reduceIte]
      rw [TimeM.ret_pure, TimeM.time_pure]
      have hex0 : qExcess st.f u = 0 := le_antisymm hex (hinv.exc_nn u hus)
      exact ⟨hinv, hex0, rfl, rfl, rfl, le_rfl, id,
        (fun h1 h2 => by rw [h1] at h2; cases h2), Nat.le_succ _, Nat.zero_le _⟩
    · simp only [hex, ↓reduceIte]
      have hpos : 0 < qExcess st.f u := lt_of_not_ge hex
      cases hcu : st.cur u with
      | nil =>
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
        let nbrs := Finset.univ.filter fun v : Fin N => 0 < qResCap cap st.f u v
        have hnbrs_ne : nbrs.Nonempty := by
          have hreach := exists_res_path_to_source hCapNN hinv.skew hinv.exc_nn hus hpos
          cases hreach using Relation.ReflTransGen.head_induction_on with
          | refl => exact absurd rfl hus
          | head hstep _ => exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩⟩
        let hnew := qRelabelHeight cap st.f st.h u
        have hhnew_eq : hnew = 1 + (nbrs.image st.h).min' (hnbrs_ne.image st.h) := by
          dsimp only [hnew, qRelabelHeight]
          rw [dite_eq_left hnbrs_ne]
        have hno_adm : ∀ v : Fin N, 0 < qResCap cap st.f u v → st.h u ≤ st.h v := by
          intro v hv
          obtain ⟨pre, hpre, hno⟩ := hinv.curInv u hus hut
          rw [hcu, List.append_nil] at hpre
          have hvpre : v ∈ pre := by rw [hpre]; exact List.mem_finRange v
          have h1 := hinv.valid u v hv
          have h2 : st.h u ≠ st.h v + 1 := fun heq => hno v hvpre ⟨hv, heq⟩
          omega
        have hh_lt : st.h u < hnew := by
          rw [hhnew_eq]
          obtain ⟨v, hv, hmin⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (nbrs.image st.h) (hnbrs_ne.image st.h))
          have hle := hno_adm v (Finset.mem_filter.mp hv).2
          omega
        have hhnew_valid_out : ∀ v : Fin N, 0 < qResCap cap st.f u v → hnew ≤ st.h v + 1 := by
          intro v hv
          rw [hhnew_eq]
          have hmem_img : st.h v ∈ nbrs.image st.h :=
            Finset.mem_image_of_mem st.h (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
          have hmin_le := Finset.min'_le (nbrs.image st.h) (st.h v) hmem_img
          omega
        let h' := Function.update st.h u hnew
        have hh'_valid : ∀ a b, 0 < qResCap cap st.f a b → h' a ≤ h' b + 1 := by
          intro a b hab
          dsimp only [h']
          by_cases hau : a = u <;> by_cases hbu : b = u
          · subst a; subst b; simp
          · subst a; simp only [Function.update_self, Function.update_of_ne hbu]
            exact hhnew_valid_out b hab
          · subst b; simp only [Function.update_self, Function.update_of_ne hau]
            have := hinv.valid a u hab; omega
          · simp only [Function.update_of_ne hau, Function.update_of_ne hbu]
            exact hinv.valid a b hab
        have hh'_le : ∀ v, h' v ≤ 2 * N := by
          intro v
          dsimp only [h']
          by_cases hvu : v = u
          · subst v
            simp only [Function.update_self]
            have hbound := height_le_of_excess_pos hCapNN hinv.skew hinv.exc_nn
              (by simp [h', hus.symm, hinv.hs]) hh'_valid hus hpos
            simp only [h', Function.update_self] at hbound
            omega
          · simp [hvu, hinv.h_le v]
        have hh'_u_lt : hnew < 2 * N := by
          have hbound := height_le_of_excess_pos hCapNN hinv.skew hinv.exc_nn
            (by simp [h', hus.symm, hinv.hs]) hh'_valid hus hpos
          simp only [h', Function.update_self] at hbound
          have hNpos : 0 < N := Fin.pos u
          omega
        let st' : QPRState N :=
          { st with
            h := h'
            cur := Function.update st.cur u (List.finRange N)
            relabels := st.relabels + 1 }
        have hsum_h : ∑ v : Fin N, st.h v + 1 ≤ ∑ v : Fin N, h' v := by
          rw [← Finset.add_sum_erase Finset.univ st.h (Finset.mem_univ u),
            ← Finset.add_sum_erase Finset.univ h' (Finset.mem_univ u)]
          have hrest : ∑ v ∈ Finset.univ.erase u, h' v = ∑ v ∈ Finset.univ.erase u, st.h v :=
            Finset.sum_congr rfl fun v hv => by
              simp [h', Function.update_of_ne (Finset.mem_erase.mp hv).1]
          rw [hrest]
          simp only [h', Function.update_self]
          omega
        have hsum_cur : ∑ v : Fin N, (st'.cur v).length = ∑ v : Fin N, (st.cur v).length + N := by
          dsimp only [st']
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase Finset.univ (fun v => (st.cur v).length) (Finset.mem_univ u)]
          have hrest : ∑ v ∈ Finset.univ.erase u,
              (Function.update st.cur u (List.finRange N) v).length =
              ∑ v ∈ Finset.univ.erase u, (st.cur v).length :=
            Finset.sum_congr rfl fun v hv => by
              simp [Function.update_of_ne (Finset.mem_erase.mp hv).1]
          rw [hrest, hcu]
          simp [List.length_finRange, add_comm]
        have hinv' : QDischLoopInv s t u done rest cap D B_cap st' true :=
          { skew := hinv.skew
            cap_le := hinv.cap_le
            exc_nn := hinv.exc_nn
            hs := by simp [st', h', hus.symm, hinv.hs]
            ht := by simp [st', h', hut.symm, hinv.ht]
            h_le := hh'_le
            valid := hh'_valid
            curInv := fun w hws hwt => by
              dsimp only [st']
              by_cases hwu : w = u
              · subst w; exact ⟨[], by simp, fun _ hv => by simp at hv⟩
              · obtain ⟨pre, hpre, hno⟩ := hinv.curInv w hws hwt
                refine ⟨pre, by simpa [hwu] using hpre, fun v hv ⟨hrc, hheq⟩ => ?_⟩
                by_cases hvu : v = u
                · subst v
                  simp only [h', Function.update_of_ne hwu, Function.update_self] at hheq
                  have hv0 := hinv.valid w u hrc
                  omega
                · simp only [h', Function.update_of_ne hwu, Function.update_of_ne hvu] at hheq
                  exact hno v hv ⟨hrc, hheq⟩
            topo := by
              simp only [↓reduceIte]
              intro a ha b hb hrc hheq
              have ha_mem : a ∈ done ++ u :: rest := by
                rcases List.mem_cons.mp ha with rfl | ha'
                · exact List.mem_append_right done List.mem_cons_self
                · rcases List.mem_append.mp ha' with h1 | h2
                  · exact List.mem_append_left _ h1
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
              have hb_mem : b ∈ done ++ u :: rest := by
                rcases List.mem_cons.mp hb with rfl | hb'
                · exact List.mem_append_right done List.mem_cons_self
                · rcases List.mem_append.mp hb' with h1 | h2
                  · exact List.mem_append_left _ h1
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
              by_cases hbu : b = u
              · subst b
                by_cases hau : a = u
                · subst a; omega
                · simp only [st', h', Function.update_of_ne hau, Function.update_self] at hheq
                  have hv0 := hinv.valid a u hrc
                  omega
              · by_cases hau : a = u
                · subst a
                  rcases List.mem_cons.mp hb with rfl | hb'
                  · exact absurd rfl hbu
                  · exact .head hb'
                · simp only [st', h', Function.update_of_ne hau, Function.update_of_ne hbu] at hheq
                  have hb_old := hinv.topo a (by
                      cases hrel : rel
                      · simpa [hrel] using ha_mem
                      · simpa [hrel] using ha)
                    b (by
                      cases hrel : rel
                      · simpa [hrel] using hb_mem
                      · simpa [hrel] using hb) hrc hheq
                  cases hrel : rel
                  · rw [hrel] at hb_old; simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
                    exact .tail (qBefore_erase_middle hau hbu hb_old)
                  · rw [hrel] at hb_old; simpa using hb_old
            done_inactive := fun h => by cases h
            relabels_le := by dsimp only [st']; have := hinv.relabels_le; omega
            sat_le := hinv.sat_le.trans (qSatPot_relabel_mono cap st.f (fun v => by
              dsimp only [st', h']
              by_cases hvu : v = u
              · subst v; simp; omega
              · simp [hvu]) s)
            adv_le := by
              have h1 := hinv.adv_le
              dsimp only [st'] at hsum_cur ⊢
              rw [hsum_cur]
              have hmul : N * (st.relabels + 1) = N * st.relabels + N := by ring
              omega
            f_bound := hinv.f_bound
            trace_bound := hinv.trace_bound }
        have hfuel' : (2 * N - st'.h u) * (N + 1) + (st'.cur u).length + 1 ≤ fuel := by
          have h1 : st'.h u = hnew := by simp [st', h']
          have h2 : (st'.cur u).length = N := by simp [st', List.length_finRange]
          have h3 : (2 * N - st.h u) * (N + 1) =
              (2 * N - (st.h u + 1)) * (N + 1) + (N + 1) := by
            have : 2 * N - st.h u = (2 * N - (st.h u + 1)) + 1 := by omega
            rw [this]; ring
          have h4 : (2 * N - hnew) * (N + 1) ≤ (2 * N - (st.h u + 1)) * (N + 1) :=
            Nat.mul_le_mul_right (N + 1) (by omega)
          rw [h1, h2]
          omega
        have hrec := ih st' true hinv' hfuel'
        have hst_fold :
            ({ st with
                h := Function.update st.h u (qRelabelHeight cap st.f st.h u)
                cur := Function.update st.cur u (List.finRange N)
                relabels := st.relabels + 1 } : QPRState N) = st' := rfl
        rw [hst_fold]
        have hst'_rel : st'.relabels = st.relabels + 1 := rfl
        have hst'_adv : st'.advances = st.advances := rfl
        have hst'_ns : st'.nonsatPushes = st.nonsatPushes := rfl
        have hrel_le : st.relabels + 1 ≤ (qDischargeAux cap u fuel st' true).ret.1.relabels := by
          have := hrec.2.2.2.2.2.1; rw [hst'_rel] at this; exact this
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          by omega,
          fun _ => hrec.2.2.2.2.2.2.1 rfl,
          fun _ _ => hrel_le,
          hrec.2.2.2.2.2.2.2.2.1, ?_⟩
        have ht := hrec.2.2.2.2.2.2.2.2.2
        rw [hst'_rel, hst'_adv, hst'_ns] at ht
        have hsub : (N + 1) * ((qDischargeAux cap u fuel st' true).ret.1.relabels - st.relabels) =
            (N + 1) + (N + 1) *
              ((qDischargeAux cap u fuel st' true).ret.1.relabels - (st.relabels + 1)) := by
          have : (qDischargeAux cap u fuel st' true).ret.1.relabels - st.relabels =
              1 + ((qDischargeAux cap u fuel st' true).ret.1.relabels - (st.relabels + 1)) := by
            omega
          rw [this]; ring
        omega
      | cons v vs =>
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
        by_cases hadm : 0 < qResCap cap st.f u v ∧ st.h u = st.h v + 1
        · simp only [hadm, and_self, ↓reduceIte]
          have huv : u ≠ v := fun h => by subst h; omega
          let ex := qExcess st.f u
          let rc := qResCap cap st.f u v
          let δ := min ex rc
          have hδpos : 0 < δ := lt_min hpos hadm.1
          have hδle_ex : δ ≤ ex := min_le_left _ _
          have hδle_rc : δ ≤ rc := min_le_right _ _
          let f' := qPushFlow st.f u v δ
          have hex_B : RatDvdBound D ((N : ℚ) * B_cap) ex := by
            have h1 := ratDvdBound_sum (Finset.univ : Finset (Fin N)) fun a _ =>
              hinv.f_bound a u
            simpa [ex, qExcess_eq, Finset.card_univ, Fintype.card_fin] using h1
          have hrc_B : RatDvdBound D (2 * B_cap) rc := by
            have h1 := ratDvdBound_sub (hCapB u v) (hinv.f_bound u v)
            simpa [rc, qResCap_eq, two_mul] using h1
          have hN2 : (N : ℚ) * B_cap ≤ (N + 2 : ℚ) * B_cap := by nlinarith
          have h2N2 : 2 * B_cap ≤ (N + 2 : ℚ) * B_cap := by
            have : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
            nlinarith
          have hex_B' := ratDvdBound_mono dvd_rfl hN2 hex_B
          have hrc_B' := ratDvdBound_mono dvd_rfl h2N2 hrc_B
          have hδ_B' := ratDvdBound_min hex_B' hrc_B'
          have hf'_bound : ∀ a b, RatDvdBound D B_cap (f' a b) := by
            intro a b
            have hcap' := qPushFlow_le_cap hinv.cap_le huv hδpos.le hδle_rc
            have hskew' := qPushFlow_skew hinv.skew huv δ
            have hab_abs : |f' a b| ≤ B_cap := by
              rw [abs_le]
              have h1 := (hCapB a b).2
              have h2 := (hCapB b a).2
              rw [abs_le] at h1 h2
              constructor
              · have := hcap' b a; rw [hskew' b a] at this; linarith
              · exact (hcap' a b).trans h1.2
            refine ⟨?_, hab_abs⟩
            dsimp only [f']
            rw [qPushFlow_eq]
            split_ifs with h1 h2
            · exact (ratDvdBound_add (hinv.f_bound u v) hδ_B').1
            · exact (ratDvdBound_sub (hinv.f_bound v u) hδ_B').1
            · exact (hinv.f_bound a b).1
          have hpush_valid : ∀ a b, 0 < qResCap cap f' a b → st.h a ≤ st.h b + 1 := by
            intro a b hab
            by_cases h1 : a = u ∧ b = v
            · rcases h1 with ⟨rfl, rfl⟩; omega
            · by_cases h2 : a = v ∧ b = u
              · rcases h2 with ⟨rfl, rfl⟩; omega
              · rw [qResCap_qPushFlow_other cap st.f h1 h2 δ] at hab
                exact hinv.valid a b hab
          have hpush_topo : QTopoOrder cap f' st.h
              (if rel then u :: (done ++ rest) else done ++ u :: rest) := by
            intro a ha b hb hab hheq
            by_cases h1 : a = u ∧ b = v
            · rcases h1 with ⟨rfl, rfl⟩
              exact hinv.topo a ha b hb hadm.1 hadm.2
            · by_cases h2 : a = v ∧ b = u
              · rcases h2 with ⟨rfl, rfl⟩; omega
              · rw [qResCap_qPushFlow_other cap st.f h1 h2 δ] at hab
                exact hinv.topo a ha b hb hab hheq
          have hpush_done : rel = false → ∀ w ∈ done, qExcess f' w = 0 := by
            intro hrel w hw
            rw [qExcess_qPushFlow st.f huv δ w]
            have hwu : w ≠ u := by
              intro h; subst w
              exact (List.nodup_append.mp hnd).2.2 u hw u List.mem_cons_self rfl
            have hwv : w ≠ v := by
              intro h; subst w
              have htopo := hinv.topo u
                (by simp [hrel]) v (by simp [hrel, hw]) hadm.1 hadm.2
              simp only [hrel, Bool.false_eq_true, ↓reduceIte] at htopo
              have hv_rest := qBefore_snd_mem_of_nodup_split hnd htopo
              exact (List.nodup_append.mp hnd).2.2 v hw v (List.mem_cons_of_mem u hv_rest) rfl
            simp [hwu, hwv, hinv.done_inactive hrel w hw]
          have htrace' : ∀ q ∈ δ :: ex :: rc :: (st.f u v + δ) :: (st.f v u - δ) :: st.traceRats,
              RatDvdBound D ((N + 2 : ℚ) * B_cap) q := by
            intro q hq
            have h1N2 : B_cap ≤ (N + 2 : ℚ) * B_cap := by
              have : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
              nlinarith
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hδ_B'
            · rcases List.mem_cons.mp hq with rfl | hq
              · exact hex_B'
              · rcases List.mem_cons.mp hq with rfl | hq
                · exact hrc_B'
                · rcases List.mem_cons.mp hq with rfl | hq
                  · have hfuv : f' u v = st.f u v + δ := by simp [f', qPushFlow_eq]
                    rw [← hfuv]
                    exact ratDvdBound_mono dvd_rfl h1N2 (hf'_bound u v)
                  · rcases List.mem_cons.mp hq with rfl | hq
                    · have hfvu : f' v u = st.f v u - δ := by
                        simp [f', qPushFlow_eq, huv.symm]
                      rw [← hfvu]
                      exact ratDvdBound_mono dvd_rfl h1N2 (hf'_bound v u)
                    · exact hinv.trace_bound q hq
          by_cases hsat : δ = rc
          · -- Saturating push: advance `cur u` from `v :: vs` to `vs`.
            let st' : QPRState N :=
              { st with
                f := f'
                cur := Function.update st.cur u vs
                satPushes := st.satPushes + 1
                advances := st.advances + 1
                traceRats := δ :: ex :: rc :: (st.f u v + δ) :: (st.f v u - δ) :: st.traceRats }
            have hcur_sum :
                ∑ w : Fin N, (st'.cur w).length + 1 = ∑ w : Fin N, (st.cur w).length := by
              dsimp only [st']
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
                ← Finset.add_sum_erase Finset.univ (fun w => (st.cur w).length) (Finset.mem_univ u)]
              have hrest : ∑ w ∈ Finset.univ.erase u, (Function.update st.cur u vs w).length =
                  ∑ w ∈ Finset.univ.erase u, (st.cur w).length :=
                Finset.sum_congr rfl fun w hw => by
                  simp [Function.update_of_ne (Finset.mem_erase.mp hw).1]
              rw [hrest, hcu]
              simp only [Function.update_self, List.length_cons]
              omega
            have hinv' : QDischLoopInv s t u done rest cap D B_cap st' rel :=
              { skew := qPushFlow_skew hinv.skew huv δ
                cap_le := qPushFlow_le_cap hinv.cap_le huv hδpos.le hδle_rc
                exc_nn := fun w hws => by
                  rw [qExcess_qPushFlow st.f huv δ w]
                  by_cases hwu : w = u
                  · subst hwu; simp [huv]; linarith
                  · by_cases hwv : w = v
                    · subst hwv; simp [hwu]; linarith [hinv.exc_nn w hws]
                    · simp [hwu, hwv, hinv.exc_nn w hws]
                hs := hinv.hs
                ht := hinv.ht
                h_le := hinv.h_le
                valid := hpush_valid
                curInv := fun w hws hwt => by
                  dsimp only [st']
                  by_cases hwu : w = u
                  · subst w
                    obtain ⟨pre, hpre, hno⟩ := hinv.curInv u hus hut
                    refine ⟨pre ++ [v], by simpa [hcu, List.append_assoc] using hpre, ?_⟩
                    intro b hb ⟨hrc_b, hhb⟩
                    rcases List.mem_append.mp hb with hb1 | hb2
                    · by_cases hbv : b = v
                      · subst b
                        rw [qResCap_qPushFlow_self] at hrc_b; linarith
                      · rw [qResCap_qPushFlow_other cap st.f (fun h => hbv h.2)
                          (fun h => huv h.1) δ] at hrc_b
                        exact hno b hb1 ⟨hrc_b, hhb⟩
                    · simp only [List.mem_singleton] at hb2
                      subst b
                      rw [qResCap_qPushFlow_self] at hrc_b; linarith
                  · obtain ⟨pre, hpre, hno⟩ := hinv.curInv w hws hwt
                    refine ⟨pre, by simpa [hwu] using hpre, fun b hb ⟨hrc_b, hhb⟩ => ?_⟩
                    by_cases h2 : w = v ∧ b = u
                    · rcases h2 with ⟨rfl, rfl⟩; omega
                    · rw [qResCap_qPushFlow_other cap st.f (fun h => hwu h.1) h2 δ] at hrc_b
                      exact hno b hb ⟨hrc_b, hhb⟩
                topo := hpush_topo
                done_inactive := hpush_done
                relabels_le := hinv.relabels_le
                sat_le := by
                  have hp := qSatPot_push_mono hus huv hadm.1 hadm.2 hδpos.le hδle_rc
                  change qSatPot cap st.f st.h s + (if δ = rc then 1 else 0) ≤
                    qSatPot cap f' st.h s at hp
                  simp only [hsat, ↓reduceIte] at hp
                  have := hinv.sat_le
                  dsimp only [st']; omega
                adv_le := by have := hinv.adv_le; dsimp only [st'] at hcur_sum ⊢; omega
                f_bound := hf'_bound
                trace_bound := htrace' }
            have hfuel' : (2 * N - st'.h u) * (N + 1) + (st'.cur u).length + 1 ≤ fuel := by
              have h1 : st'.h u = st.h u := rfl
              have h2 : (st'.cur u).length = vs.length := by simp [st']
              rw [hcu, List.length_cons] at hfuel
              rw [h1, h2]; omega
            have hrec := ih st' rel hinv' hfuel'
            have hst_eq :
                ({ st with
                    f := f'
                    cur := if decide (δ = rc) then Function.update st.cur u vs else st.cur
                    satPushes := st.satPushes + if decide (δ = rc) then 1 else 0
                    nonsatPushes := st.nonsatPushes + if decide (δ = rc) then 0 else 1
                    advances := st.advances + if decide (δ = rc) then 1 else 0
                    traceRats :=
                      δ :: ex :: rc :: (st.f u v + δ) :: (st.f v u - δ) :: st.traceRats } :
                  QPRState N) = st' := by
              simp [st', hsat]
            have hst'_rel : st'.relabels = st.relabels := rfl
            have hst'_adv : st'.advances = st.advances + 1 := rfl
            have hst'_ns : st'.nonsatPushes = st.nonsatPushes := rfl
            have hadv_ge : st.advances + 1 ≤ (qDischargeAux cap u fuel st' rel).ret.1.advances := by
              have := (qDischargeAux_mono cap u fuel st' rel).1
              rw [hst'_adv] at this; exact this
            rw [hst_eq]
            refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
              hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1,
              hrec.2.2.2.2.2.2.2.2.1, ?_⟩
            have ht := hrec.2.2.2.2.2.2.2.2.2
            rw [hst'_rel, hst'_adv, hst'_ns] at ht
            omega
          · -- Nonsaturating push: `δ = ex`, so `qExcess f' u = 0` and the next step halts!
            have hδeq_ex : δ = ex := by
              dsimp only [δ]
              rcases le_total ex rc with h | h
              · exact min_eq_left h
              · exact absurd (min_eq_right h) hsat
            have hex'_zero : qExcess f' u = 0 := by
              rw [qExcess_qPushFlow st.f huv δ u]
              simp [huv, hδeq_ex, ex]
            let st' : QPRState N :=
              { st with
                f := f'
                nonsatPushes := st.nonsatPushes + 1
                traceRats := δ :: ex :: rc :: (st.f u v + δ) :: (st.f v u - δ) :: st.traceRats }
            have hinv' : QDischLoopInv s t u done rest cap D B_cap st' rel :=
              { skew := qPushFlow_skew hinv.skew huv δ
                cap_le := qPushFlow_le_cap hinv.cap_le huv hδpos.le hδle_rc
                exc_nn := fun w hws => by
                  rw [qExcess_qPushFlow st.f huv δ w]
                  by_cases hwu : w = u
                  · subst w; simp [huv]; linarith
                  · by_cases hwv : w = v
                    · subst w; simp [hwu]; linarith [hinv.exc_nn v hws]
                    · simp [hwu, hwv, hinv.exc_nn w hws]
                hs := hinv.hs
                ht := hinv.ht
                h_le := hinv.h_le
                valid := hpush_valid
                curInv := fun w hws hwt => by
                  obtain ⟨pre, hpre, hno⟩ := hinv.curInv w hws hwt
                  refine ⟨pre, hpre, fun b hb ⟨hrc_b, hhb⟩ => ?_⟩
                  by_cases h1 : w = u ∧ b = v
                  · rcases h1 with ⟨rfl, rfl⟩
                    exact hno b hb ⟨hadm.1, hadm.2⟩
                  · by_cases h2 : w = v ∧ b = u
                    · rcases h2 with ⟨rfl, rfl⟩; dsimp only [st'] at hhb; omega
                    · rw [qResCap_qPushFlow_other cap st.f h1 h2 δ] at hrc_b
                      exact hno b hb ⟨hrc_b, hhb⟩
                topo := hpush_topo
                done_inactive := hpush_done
                relabels_le := hinv.relabels_le
                sat_le := by
                  have hp := qSatPot_push_mono hus huv hadm.1 hadm.2 hδpos.le hδle_rc
                  change qSatPot cap st.f st.h s + (if δ = rc then 1 else 0) ≤
                    qSatPot cap f' st.h s at hp
                  simp only [hsat, ↓reduceIte, add_zero] at hp
                  exact hinv.sat_le.trans hp
                adv_le := hinv.adv_le
                f_bound := hf'_bound
                trace_bound := htrace' }
            have hst_eq :
                ({ st with
                    f := f'
                    cur := if decide (δ = rc) then Function.update st.cur u vs else st.cur
                    satPushes := st.satPushes + if decide (δ = rc) then 1 else 0
                    nonsatPushes := st.nonsatPushes + if decide (δ = rc) then 0 else 1
                    advances := st.advances + if decide (δ = rc) then 1 else 0
                    traceRats :=
                      δ :: ex :: rc :: (st.f u v + δ) :: (st.f v u - δ) :: st.traceRats } :
                  QPRState N) = st' := by
              simp [st', hsat]
            rw [hst_eq]
            have hhalt : qDischargeAux cap u fuel st' rel = pure (st', rel) := by
              cases fuel with
              | zero => rfl
              | succ fuel' => simp [qDischargeAux, st', hex'_zero]
            rw [hhalt, TimeM.ret_pure, TimeM.time_pure]
            refine ⟨hinv', hex'_zero, rfl, rfl, rfl, le_rfl, id,
              (fun h1 h2 => by rw [h1] at h2; cases h2), le_rfl, ?_⟩
            dsimp only [st']; omega
        · -- Advance `cur u` from `v :: vs` to `vs`.
          simp only [hadm, ↓reduceIte]
          let st' : QPRState N :=
            { st with
              cur := Function.update st.cur u vs
              advances := st.advances + 1 }
          have hcur_sum :
              ∑ w : Fin N, (st'.cur w).length + 1 = ∑ w : Fin N, (st.cur w).length := by
            dsimp only [st']
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase Finset.univ (fun w => (st.cur w).length) (Finset.mem_univ u)]
            have hrest : ∑ w ∈ Finset.univ.erase u, (Function.update st.cur u vs w).length =
                ∑ w ∈ Finset.univ.erase u, (st.cur w).length :=
              Finset.sum_congr rfl fun w hw => by
                simp [Function.update_of_ne (Finset.mem_erase.mp hw).1]
            rw [hrest, hcu]
            simp only [Function.update_self, List.length_cons]
            omega
          have hinv' : QDischLoopInv s t u done rest cap D B_cap st' rel :=
            { skew := hinv.skew
              cap_le := hinv.cap_le
              exc_nn := hinv.exc_nn
              hs := hinv.hs
              ht := hinv.ht
              h_le := hinv.h_le
              valid := hinv.valid
              curInv := fun w hws hwt => by
                dsimp only [st']
                by_cases hwu : w = u
                · subst w
                  obtain ⟨pre, hpre, hno⟩ := hinv.curInv u hus hut
                  refine ⟨pre ++ [v], by simpa [hcu, List.append_assoc] using hpre, ?_⟩
                  intro b hb
                  rcases List.mem_append.mp hb with hb1 | hb2
                  · exact hno b hb1
                  · simp only [List.mem_singleton] at hb2; subst b; exact hadm
                · obtain ⟨pre, hpre, hno⟩ := hinv.curInv w hws hwt
                  exact ⟨pre, by simpa [hwu] using hpre, hno⟩
              topo := hinv.topo
              done_inactive := hinv.done_inactive
              relabels_le := hinv.relabels_le
              sat_le := hinv.sat_le
              adv_le := by have := hinv.adv_le; dsimp only [st'] at hcur_sum ⊢; omega
              f_bound := hinv.f_bound
              trace_bound := hinv.trace_bound }
          have hfuel' : (2 * N - st'.h u) * (N + 1) + (st'.cur u).length + 1 ≤ fuel := by
            have h1 : st'.h u = st.h u := rfl
            have h2 : (st'.cur u).length = vs.length := by simp [st']
            rw [hcu, List.length_cons] at hfuel
            rw [h1, h2]; omega
          have hrec := ih st' rel hinv' hfuel'
          have hst_fold :
              ({ st with
                  cur := Function.update st.cur u vs
                  advances := st.advances + 1 } : QPRState N) = st' := rfl
          rw [hst_fold]
          have hst'_rel : st'.relabels = st.relabels := rfl
          have hst'_adv : st'.advances = st.advances + 1 := rfl
          have hst'_ns : st'.nonsatPushes = st.nonsatPushes := rfl
          have hadv_ge : st.advances + 1 ≤ (qDischargeAux cap u fuel st' rel).ret.1.advances := by
            have := (qDischargeAux_mono cap u fuel st' rel).1
            rw [hst'_adv] at this; exact this
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
            hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1,
            hrec.2.2.2.2.2.2.2.2.1, ?_⟩
          have ht := hrec.2.2.2.2.2.2.2.2.2
          rw [hst'_rel, hst'_adv, hst'_ns] at ht
          omega

theorem qDischarge_spec {N : ℕ} {s t u : Fin N} {rest : List (Fin N)}
    {cap : Fin N → Fin N → ℚ} {phases D : ℕ} {B_cap : ℚ}
    (hCapNN : ∀ a b, 0 ≤ cap a b)
    (hCapB : ∀ a b, RatDvdBound D B_cap (cap a b))
    (hB : 0 ≤ B_cap)
    {st : QPRState N} (hinv : QPRInv s t cap phases D B_cap st) (htodo : st.todo = u :: rest) :
    let out := qDischarge cap u rest st
    QPRInv s t cap phases D B_cap out.ret ∧
    st.relabels ≤ out.ret.relabels ∧
    st.advances ≤ out.ret.advances ∧
    st.nonsatPushes ≤ out.ret.nonsatPushes ∧
    st.discharges + 1 = out.ret.discharges ∧
    out.time ≤ 1 + (N + 1) * (out.ret.relabels - st.relabels) +
      (out.ret.advances - st.advances) + (out.ret.nonsatPushes - st.nonsatPushes) := by
  have hnd : (st.done ++ u :: rest).Nodup := htodo ▸ hinv.nodup
  have hmem : ∀ v, v ∈ st.done ++ u :: rest ↔ v ≠ s ∧ v ≠ t := fun v => htodo ▸ hinv.mem_iff v
  have hus : u ≠ s := ((hmem u).mp (List.mem_append_right _ List.mem_cons_self)).1
  have hut : u ≠ t := ((hmem u).mp (List.mem_append_right _ List.mem_cons_self)).2
  have hcur_le : (st.cur u).length ≤ N := by
    obtain ⟨pre, hpre, _⟩ := hinv.curInv u hus hut
    have h1 := congrArg List.length hpre
    rw [List.length_append, List.length_finRange] at h1
    omega
  have hfuel : (2 * N - st.h u) * (N + 1) + (st.cur u).length + 1 ≤ qDischargeFuel N := by
    dsimp only [qDischargeFuel]
    have h1 : (2 * N - st.h u) * (N + 1) ≤ (2 * N) * (N + 1) :=
      Nat.mul_le_mul_right (N + 1) (Nat.sub_le _ _)
    omega
  have hloopInv : QDischLoopInv s t u st.done rest cap D B_cap st false :=
    { skew := hinv.skew
      cap_le := hinv.cap_le
      exc_nn := hinv.exc_nn
      hs := hinv.hs
      ht := hinv.ht
      h_le := hinv.h_le
      valid := hinv.valid
      curInv := hinv.curInv
      topo := by simpa [htodo] using hinv.topo
      done_inactive := fun _ => hinv.done_inactive
      relabels_le := hinv.relabels_le
      sat_le := hinv.sat_le
      adv_le := hinv.adv_le
      f_bound := hinv.f_bound
      trace_bound := hinv.trace_bound }
  have haux :=
    qDischargeAux_spec hCapNN hCapB hB hnd hmem (qDischargeFuel N) st false hloopInv hfuel
  have hm := qDischargeAux_mono cap u (qDischargeFuel N) st false
  dsimp only [qDischarge]
  simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
  set outAux := qDischargeAux cap u (qDischargeFuel N) st false
  set st' := outAux.ret.1
  set rel' := outAux.ret.2
  have hlen_all : (st.done ++ rest).length ≤ N := by
    have hnd2 : (st.done ++ rest).Nodup := by
      rw [List.nodup_append] at hnd ⊢
      refine ⟨hnd.1, (List.nodup_cons.mp hnd.2.1).2, fun a ha b hb =>
        hnd.2.2 a ha b (List.mem_cons_of_mem u hb)⟩
    simpa [Fintype.card_fin] using hnd2.length_le_card
  have hdisch_st := hinv.disch_le
  rw [htodo, List.length_cons] at hdisch_st
  cases hrel : rel'
  · simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    have hrel_aux : outAux.ret.2 = false := hrel
    have hinv_out : QPRInv s t cap phases D B_cap
        { st' with done := st.done ++ [u], todo := rest, discharges := st'.discharges + 1 } :=
      { skew := haux.1.skew
        cap_le := haux.1.cap_le
        exc_nn := haux.1.exc_nn
        hs := haux.1.hs
        ht := haux.1.ht
        h_le := haux.1.h_le
        valid := haux.1.valid
        curInv := haux.1.curInv
        nodup := by simpa [List.append_assoc] using hnd
        mem_iff := fun v => by simpa [List.append_assoc] using hmem v
        topo := by
          have ht0 := haux.1.topo
          rw [hrel_aux] at ht0
          simpa [List.append_assoc] using ht0
        done_inactive := fun v hv => by
          rcases List.mem_append.mp hv with h1 | h2
          · exact haux.1.done_inactive hrel_aux v h1
          · simp only [List.mem_singleton] at h2; subst v; exact haux.2.1
        relabels_le := haux.1.relabels_le
        sat_le := haux.1.sat_le
        adv_le := haux.1.adv_le
        disch_le := by
          dsimp only
          have h1 : st'.discharges = st.discharges := haux.2.2.2.2.1
          have h2 : st.relabels ≤ st'.relabels := haux.2.2.2.2.2.1
          have hmul : (N + 1) * st.relabels ≤ (N + 1) * st'.relabels :=
            Nat.mul_le_mul_left (N + 1) h2
          omega
        nonsat_le := by
          dsimp only
          have h1 : st'.discharges = st.discharges := haux.2.2.2.2.1
          have h2 : st'.nonsatPushes ≤ st.nonsatPushes + 1 := haux.2.2.2.2.2.2.2.2.1
          have h3 := hinv.nonsat_le
          omega
        f_bound := haux.1.f_bound
        trace_bound := haux.1.trace_bound }
    refine ⟨hinv_out, haux.2.2.2.2.2.1, hm.1, hm.2,
      by have : st'.discharges = st.discharges := haux.2.2.2.2.1; omega, ?_⟩
    have ht : outAux.time ≤ (N + 1) * (st'.relabels - st.relabels) +
        (st'.advances - st.advances) + (st'.nonsatPushes - st.nonsatPushes) :=
      haux.2.2.2.2.2.2.2.2.2
    omega
  · simp only [↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    have hrel_aux : outAux.ret.2 = true := hrel
    have hrel_inc : st.relabels + 1 ≤ st'.relabels := haux.2.2.2.2.2.2.2.1 rfl hrel_aux
    have hnd' : ([u] ++ (st.done ++ rest)).Nodup := by
      rw [List.singleton_append, List.nodup_cons]
      refine ⟨fun hu => ?_, ?_⟩
      · rcases List.mem_append.mp hu with h1 | h2
        · exact (List.nodup_append.mp hnd).2.2 u h1 u List.mem_cons_self rfl
        · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h2
      · rw [List.nodup_append] at hnd ⊢
        exact ⟨hnd.1, (List.nodup_cons.mp hnd.2.1).2, fun a ha b hb =>
          hnd.2.2 a ha b (List.mem_cons_of_mem u hb)⟩
    have hmem' : ∀ v, v ∈ [u] ++ (st.done ++ rest) ↔ v ≠ s ∧ v ≠ t := by
      intro v
      rw [← hmem v]
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hinv_out : QPRInv s t cap phases D B_cap
        { st' with done := [u], todo := st.done ++ rest, discharges := st'.discharges + 1 } :=
      { skew := haux.1.skew
        cap_le := haux.1.cap_le
        exc_nn := haux.1.exc_nn
        hs := haux.1.hs
        ht := haux.1.ht
        h_le := haux.1.h_le
        valid := haux.1.valid
        curInv := haux.1.curInv
        nodup := hnd'
        mem_iff := hmem'
        topo := by
          have ht0 := haux.1.topo
          rw [hrel_aux] at ht0
          simpa using ht0
        done_inactive := fun v hv => by
          simp only [List.mem_singleton] at hv; subst v; exact haux.2.1
        relabels_le := haux.1.relabels_le
        sat_le := haux.1.sat_le
        adv_le := haux.1.adv_le
        disch_le := by
          dsimp only
          have h1 : st'.discharges = st.discharges := haux.2.2.2.2.1
          have hmul : (N + 1) * (st.relabels + 1) ≤ (N + 1) * st'.relabels :=
            Nat.mul_le_mul_left (N + 1) hrel_inc
          have hmul2 : (N + 1) * (st.relabels + 1) = (N + 1) * st.relabels + (N + 1) := by ring
          omega
        nonsat_le := by
          dsimp only
          have h1 : st'.discharges = st.discharges := haux.2.2.2.2.1
          have h2 : st'.nonsatPushes ≤ st.nonsatPushes + 1 := haux.2.2.2.2.2.2.2.2.1
          have h3 := hinv.nonsat_le
          omega
        f_bound := haux.1.f_bound
        trace_bound := haux.1.trace_bound }
    refine ⟨hinv_out, haux.2.2.2.2.2.1, hm.1, hm.2,
      by have : st'.discharges = st.discharges := haux.2.2.2.2.1; omega, ?_⟩
    have ht : outAux.time ≤ (N + 1) * (st'.relabels - st.relabels) +
        (st'.advances - st.advances) + (st'.nonsatPushes - st.nonsatPushes) :=
      haux.2.2.2.2.2.2.2.2.2
    omega

/-- Phase loop running `qDischarge` until `st.todo = []`. -/
def qRTFPhaseAux {N : ℕ} (cap : Fin N → Fin N → ℚ) : ℕ → QPRState N → TimeM ℕ (QPRState N)
  | 0, st => pure st
  | fuel + 1, st =>
    match st.todo with
    | [] => pure st
    | u :: rest => do
      let st' ← qDischarge cap u rest st
      qRTFPhaseAux cap fuel st'

/-- Sufficient phase fuel for `phases ≤ N` on `Fin N`. -/
@[expose] def qPhaseFuel (N : ℕ) : ℕ :=
  (N + 1) * (N + 1) + (N + 1) * (2 * N * N) + 2

/-- Complete Relabel-to-Front phase starting from `st` and returning a maximum flow (`todo = []`).
-/
def qRTFPhase {N : ℕ} (cap : Fin N → Fin N → ℚ) (st : QPRState N) : TimeM ℕ (QPRState N) :=
  qRTFPhaseAux cap (qPhaseFuel N) st

theorem qPRInv_relabels_le_two_sq {N : ℕ} {s t : Fin N} {cap : Fin N → Fin N → ℚ}
    {phases D : ℕ} {B_cap : ℚ} {st : QPRState N}
    (hinv : QPRInv s t cap phases D B_cap st) :
    st.relabels ≤ 2 * N * N := by
  calc st.relabels ≤ ∑ v : Fin N, st.h v := hinv.relabels_le
    _ ≤ ∑ _ : Fin N, (2 * N) := Finset.sum_le_sum fun v _ => hinv.h_le v
    _ = 2 * N * N := by simp; ring

theorem qPRInv_discharges_le {N : ℕ} {s t : Fin N} {cap : Fin N → Fin N → ℚ}
    {phases D : ℕ} {B_cap : ℚ} {st : QPRState N}
    (hinv : QPRInv s t cap phases D B_cap st) (hph : phases ≤ N) :
    st.discharges + st.todo.length ≤ (N + 1) * (N + 1) + (N + 1) * (2 * N * N) := by
  have h1 := hinv.disch_le
  have h2 := qPRInv_relabels_le_two_sq hinv
  have h3 : N * (phases + 1) ≤ (N + 1) * (N + 1) :=
    Nat.mul_le_mul (Nat.le_succ N) (Nat.succ_le_succ hph)
  have h4 : (N + 1) * st.relabels ≤ (N + 1) * (2 * N * N) :=
    Nat.mul_le_mul_left (N + 1) h2
  omega

theorem qRTFPhase_spec {N : ℕ} {s t : Fin N} {cap : Fin N → Fin N → ℚ}
    {phases D : ℕ} {B_cap : ℚ}
    (hCapNN : ∀ a b, 0 ≤ cap a b)
    (hCapB : ∀ a b, RatDvdBound D B_cap (cap a b))
    (hB : 0 ≤ B_cap)
    (hph : phases ≤ N)
    {st : QPRState N} (hinv : QPRInv s t cap phases D B_cap st) :
    let out := qRTFPhase cap st
    QPRInv s t cap phases D B_cap out.ret ∧
    out.ret.todo = [] ∧
    st.relabels ≤ out.ret.relabels ∧
    st.advances ≤ out.ret.advances ∧
    st.nonsatPushes ≤ out.ret.nonsatPushes ∧
    st.discharges ≤ out.ret.discharges ∧
    out.time ≤ (out.ret.discharges - st.discharges) +
      (N + 1) * (out.ret.relabels - st.relabels) +
      (out.ret.advances - st.advances) + (out.ret.nonsatPushes - st.nonsatPushes) := by
  have haux : ∀ (fuel : ℕ) (s0 : QPRState N),
      QPRInv s t cap phases D B_cap s0 →
      (N + 1) * (N + 1) + (N + 1) * (2 * N * N) + 1 ≤ s0.discharges + fuel →
      let out := qRTFPhaseAux cap fuel s0
      QPRInv s t cap phases D B_cap out.ret ∧
      out.ret.todo = [] ∧
      s0.relabels ≤ out.ret.relabels ∧
      s0.advances ≤ out.ret.advances ∧
      s0.nonsatPushes ≤ out.ret.nonsatPushes ∧
      s0.discharges ≤ out.ret.discharges ∧
      out.time ≤ (out.ret.discharges - s0.discharges) +
        (N + 1) * (out.ret.relabels - s0.relabels) +
        (out.ret.advances - s0.advances) + (out.ret.nonsatPushes - s0.nonsatPushes) := by
    intro fuel
    induction fuel with
    | zero =>
      intro s0 h0 hf
      have hdisch := qPRInv_discharges_le h0 hph
      omega
    | succ fuel ih =>
      intro s0 h0 hf
      dsimp only [qRTFPhaseAux]
      cases htd : s0.todo with
      | nil =>
        simp only [TimeM.ret_pure, TimeM.time_pure]
        exact ⟨h0, htd, le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le _⟩
      | cons u rest =>
        simp only [TimeM.time_bind, TimeM.ret_bind]
        have hd := qDischarge_spec hCapNN hCapB hB h0 htd
        set s1 := (qDischarge cap u rest s0).ret
        have hr1 : s0.relabels ≤ s1.relabels := hd.2.1
        have ha1 : s0.advances ≤ s1.advances := hd.2.2.1
        have hn1 : s0.nonsatPushes ≤ s1.nonsatPushes := hd.2.2.2.1
        have hd1 : s0.discharges + 1 = s1.discharges := hd.2.2.2.2.1
        have ht1 : (qDischarge cap u rest s0).time ≤ 1 + (N + 1) * (s1.relabels - s0.relabels) +
            (s1.advances - s0.advances) + (s1.nonsatPushes - s0.nonsatPushes) := hd.2.2.2.2.2
        have hf1 : (N + 1) * (N + 1) + (N + 1) * (2 * N * N) + 1 ≤ s1.discharges + fuel := by
          omega
        have hrec := ih s1 hd.1 hf1
        refine ⟨hrec.1, hrec.2.1,
          hr1.trans hrec.2.2.1,
          ha1.trans hrec.2.2.2.1,
          hn1.trans hrec.2.2.2.2.1,
          by have := hrec.2.2.2.2.2.1; omega, ?_⟩
        have ht2 := hrec.2.2.2.2.2.2
        have hr2 := hrec.2.2.1
        have ha2 := hrec.2.2.2.1
        have hn2 := hrec.2.2.2.2.1
        have hd2 := hrec.2.2.2.2.2.1
        have hmul : (N + 1) * ((qRTFPhaseAux cap fuel s1).ret.relabels - s0.relabels) =
            (N + 1) * (s1.relabels - s0.relabels) +
              (N + 1) * ((qRTFPhaseAux cap fuel s1).ret.relabels - s1.relabels) := by
          rw [← Nat.mul_add]
          congr 1; omega
        omega
  exact haux (qPhaseFuel N) st hinv (by dsimp only [qPhaseFuel]; omega)

/-! ### Parametric source-arc capacity update (`qParamUpdate`) -/

/-- Monotone source-arc capacity update (`cap' s v ≥ cap s v`, all other capacities unchanged):
saturates `(s, v)` for every `v ≠ s` with `st.h v < N` without resetting heights `h` or
current-arc pointers `cur`, and resets `done := []`, `todo := st.done`. -/
def qParamUpdate {N : ℕ} (s : Fin N) (cap' : Fin N → Fin N → ℚ) (st : QPRState N) :
    TimeM ℕ (QPRState N) := do
  TimeM.tick (N + 1)
  let f' : Fin N → Fin N → ℚ := fun u v =>
    if u = s ∧ v ≠ s ∧ st.h v < N then cap' s v
    else if v = s ∧ u ≠ s ∧ st.h u < N then -cap' s u
    else st.f u v
  let newRats : List ℚ := (List.finRange N).map fun v => cap' s v
  pure { st with f := f', done := [], todo := st.done, traceRats := newRats ++ st.traceRats }

theorem qParamUpdate_inv {N : ℕ} {s t : Fin N} {cap cap' : Fin N → Fin N → ℚ}
    {phases D D' : ℕ} {B_cap B_cap' : ℚ}
    (hCapNN' : ∀ a b, 0 ≤ cap' a b) (hCapDiag' : ∀ a, cap' a a = 0)
    (hMonoSrc : ∀ v, cap s v ≤ cap' s v)
    (hEqOther : ∀ u v, u ≠ s → cap' u v = cap u v)
    (hD : D ∣ D') (hB : B_cap ≤ B_cap') (hB'0 : 0 ≤ B_cap')
    (hCapB' : ∀ u v, RatDvdBound D' B_cap' (cap' u v))
    {st : QPRState N} (hinv : QPRInv s t cap phases D B_cap st) (htodo : st.todo = []) :
    let out := qParamUpdate s cap' st
    QPRInv s t cap' (phases + 1) D' B_cap' out.ret ∧
    out.ret.relabels = st.relabels ∧
    out.ret.advances = st.advances ∧
    out.ret.nonsatPushes = st.nonsatPushes ∧
    out.ret.discharges = st.discharges ∧
    out.time = N + 1 := by
  dsimp only [qParamUpdate]
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure,
    add_zero]
  let f' : Fin N → Fin N → ℚ := fun u v =>
    if u = s ∧ v ≠ s ∧ st.h v < N then cap' s v
    else if v = s ∧ u ≠ s ∧ st.h u < N then -cap' s u
    else st.f u v
  have hrc_nonSrc : ∀ u v, u ≠ s → (v ≠ s ∨ N ≤ st.h u) →
      qResCap cap' f' u v = qResCap cap st.f u v := by
    intro u v hus hor
    rw [qResCap_eq, qResCap_eq]
    dsimp only [f']
    rw [hEqOther u v hus]
    rcases hor with hvs | hge
    · simp [hus, hvs]
    · have hnot : ¬st.h u < N := not_lt.mpr hge
      simp [hus, hnot]
  have hpot_eq : qSatPot cap' f' st.h s = qSatPot cap st.f st.h s := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_
    have hus : u ≠ s := (Finset.mem_erase.mp hu).1
    rw [qSatPotTerm_eq, qSatPotTerm_eq]
    by_cases hvs : v = s
    · subst hvs
      by_cases hlt : st.h u < N
      · have hnot : ¬st.h v < st.h u := by rw [hinv.hs]; omega
        simp [hnot]
      · rw [hrc_nonSrc u v hus (Or.inr (not_lt.mp hlt))]
    · rw [hrc_nonSrc u v hus (Or.inl hvs)]
  have hinv' : QPRInv s t cap' (phases + 1) D' B_cap'
      { st with
        f := f'
        done := []
        todo := st.done
        traceRats := ((List.finRange N).map fun v => cap' s v) ++ st.traceRats } :=
    { skew := fun u v => by
        dsimp only [f']
        by_cases h1 : u = s ∧ v ≠ s ∧ st.h v < N
        · rcases h1 with ⟨rfl, hvs, hlt⟩; simp [hvs, hlt]
        · by_cases h2 : v = s ∧ u ≠ s ∧ st.h u < N
          · rcases h2 with ⟨rfl, hus, hlt⟩; simp [hus, hlt]
          · simp [h1, h2, hinv.skew u v]
      cap_le := fun u v => by
        dsimp only [f']
        split_ifs with h1 h2
        · rcases h1 with ⟨rfl, _, _⟩; exact le_rfl
        · rcases h2 with ⟨rfl, _, _⟩; linarith [hCapNN' v u, hCapNN' u v]
        · by_cases hus : u = s
          · subst u; exact (hinv.cap_le s v).trans (hMonoSrc v)
          · rw [hEqOther u v hus]; exact hinv.cap_le u v
      exc_nn := fun v hvs => by
        rw [qExcess_eq]
        by_cases hlt : st.h v < N
        · rw [← Finset.add_sum_erase Finset.univ (fun u => f' u v) (Finset.mem_univ s)]
          have hself : f' s v = cap' s v := by simp [f', hvs, hlt]
          have hrest : ∑ u ∈ Finset.univ.erase s, f' u v =
              ∑ u ∈ Finset.univ.erase s, st.f u v :=
            Finset.sum_congr rfl fun u hu => by
              simp [f', (Finset.mem_erase.mp hu).1, hvs]
          have h1 := hinv.cap_le s v
          have h2 := hMonoSrc v
          have h3 := hinv.exc_nn v hvs
          rw [qExcess_eq] at h3
          rw [← Finset.add_sum_erase Finset.univ (fun u => st.f u v) (Finset.mem_univ s)] at h3
          rw [hself, hrest]; linarith
        · have heq : ∀ u, f' u v = st.f u v := fun u => by simp [f', hvs, hlt]
          simp only [heq]
          rw [← qExcess_eq]
          exact hinv.exc_nn v hvs
      hs := hinv.hs
      ht := hinv.ht
      h_le := hinv.h_le
      valid := fun u v hrc => by
        by_cases hus : u = s
        · subst u
          by_cases hvs : v = s
          · subst v
            rw [qResCap_eq] at hrc
            dsimp only [f'] at hrc
            have hfss : st.f s s = 0 := by have := hinv.skew s s; linarith
            simp [hCapDiag' s, hfss] at hrc
          · by_cases hlt : st.h v < N
            · rw [qResCap_eq] at hrc
              dsimp only [f'] at hrc
              simp [hvs, hlt] at hrc
            · dsimp only; rw [hinv.hs]; omega
        · by_cases hor : v ≠ s ∨ N ≤ st.h u
          · rw [hrc_nonSrc u v hus hor] at hrc
            exact hinv.valid u v hrc
          · push Not at hor
            dsimp only; rw [hor.1, hinv.hs]; omega
      curInv := fun u hus hut => by
        obtain ⟨pre, hpre, hno⟩ := hinv.curInv u hus hut
        refine ⟨pre, hpre, fun v hv ⟨hrc, hheq⟩ => ?_⟩
        by_cases hor : v ≠ s ∨ N ≤ st.h u
        · rw [hrc_nonSrc u v hus hor] at hrc
          exact hno v hv ⟨hrc, hheq⟩
        · push Not at hor
          dsimp only at hheq; rw [hor.1, hinv.hs] at hheq; omega
      nodup := by simpa [htodo] using hinv.nodup
      mem_iff := fun v => by simpa [htodo] using hinv.mem_iff v
      topo := fun u hu v hv hrc hheq => by
        have hu' : u ∈ st.done ++ st.todo := by simpa [htodo] using hu
        have hv' : v ∈ st.done ++ st.todo := by simpa [htodo] using hv
        have hus : u ≠ s := ((hinv.mem_iff u).mp hu').1
        have hvs : v ≠ s := ((hinv.mem_iff v).mp hv').1
        rw [hrc_nonSrc u v hus (Or.inl hvs)] at hrc
        have hb := hinv.topo u hu' v hv' hrc hheq
        simpa [htodo] using hb
      done_inactive := fun _ hv => by simp at hv
      relabels_le := hinv.relabels_le
      sat_le := by rw [hpot_eq]; exact hinv.sat_le
      adv_le := hinv.adv_le
      disch_le := by
        dsimp only
        have hlen : st.done.length ≤ N := by
          have hnd : st.done.Nodup := by simpa [htodo] using hinv.nodup
          simpa [Fintype.card_fin] using hnd.length_le_card
        have h1 := hinv.disch_le
        rw [htodo, List.length_nil, add_zero] at h1
        have hmul : N * (phases + 1 + 1) = N * (phases + 1) + N := by ring
        omega
      nonsat_le := hinv.nonsat_le
      f_bound := fun u v => by
        dsimp only [f']
        split_ifs with h1 h2
        · exact hCapB' s v
        · exact ratDvdBound_neg (hCapB' s u)
        · exact ratDvdBound_mono hD hB (hinv.f_bound u v)
      trace_bound := fun q hq => by
        rcases List.mem_append.mp hq with h1 | h2
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
          have h1N2 : B_cap' ≤ (N + 2 : ℚ) * B_cap' := by
            have : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
            nlinarith
          exact ratDvdBound_mono dvd_rfl h1N2 (hCapB' s v)
        · have hBmul : (N + 2 : ℚ) * B_cap ≤ (N + 2 : ℚ) * B_cap' :=
            mul_le_mul_of_nonneg_left hB (by positivity)
          exact ratDvdBound_mono hD hBmul (hinv.trace_bound q h2) }
  exact ⟨hinv', trivial, trivial, trivial, trivial, trivial⟩


/-- At the end of a phase (`todo = []`), `R = (qReachableCut cap st.f s).ret` is a minimum `s`-`t`
cut with `s ∈ R`, `t ∉ R`, zero residual capacity leaving `R`, and net source outflow equal to
the forward cut capacity `∑ u ∈ R, ∑ v ∈ univ \ R, cap u v`. -/
theorem qRTFPhase_minCut {N : ℕ} {s t : Fin N} {cap : Fin N → Fin N → ℚ}
    {phases D : ℕ} {B_cap : ℚ} {st : QPRState N}
    (hinv : QPRInv s t cap phases D B_cap st) (htodo : st.todo = []) :
    let R := (qReachableCut cap st.f s).ret
    s ∈ R ∧ t ∉ R ∧
    (∀ u ∈ R, ∀ v ∉ R, st.f u v = cap u v) ∧
    (∑ v : Fin N, st.f s v) = ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, cap u v ∧
    ∀ X : Finset (Fin N), s ∈ X → t ∉ X →
      (∑ u ∈ R, ∑ v ∈ Finset.univ \ R, cap u v) ≤ ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, cap u v := by
  set R := (qReachableCut cap st.f s).ret
  have hsR : s ∈ R := (mem_qReachableCut_iff cap st.f s s).mpr .refl
  have htR : t ∉ R := fun ht =>
    not_res_reachable_of_valid hinv.hs hinv.ht hinv.valid
      ((mem_qReachableCut_iff cap st.f s t).mp ht)
  have hcons : ∀ v : Fin N, v ≠ s → v ≠ t → qExcess st.f v = 0 := by
    intro v hvs hvt
    have hv : v ∈ st.done := by
      have h1 := (hinv.mem_iff v).mpr ⟨hvs, hvt⟩
      simpa [htodo] using h1
    exact hinv.done_inactive v hv
  have hnet_cut : ∀ X : Finset (Fin N), s ∈ X → t ∉ X →
      (∑ v : Fin N, st.f s v) = ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, st.f u v := by
    intro X hsX htX
    have hsum_exc : ∑ v ∈ X, qExcess st.f v = qExcess st.f s := by
      rw [Finset.sum_eq_single s]
      · intro v hv hvs
        have hvt : v ≠ t := fun h => htX (h ▸ hv)
        exact hcons v hvs hvt
      · intro hs; exact absurd hsX hs
    have hsplit : ∑ v ∈ X, qExcess st.f v =
        (∑ v ∈ X, ∑ u ∈ X, st.f u v) + ∑ v ∈ X, ∑ u ∈ Finset.univ \ X, st.f u v := by
      simp only [qExcess_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ X)]
    have hinner : ∑ v ∈ X, ∑ u ∈ X, st.f u v = 0 := by
      have hneg : ∑ v ∈ X, ∑ u ∈ X, st.f u v = -(∑ v ∈ X, ∑ u ∈ X, st.f u v) := by
        calc ∑ v ∈ X, ∑ u ∈ X, st.f u v
            = ∑ u ∈ X, ∑ v ∈ X, st.f u v := Finset.sum_comm
          _ = ∑ u ∈ X, ∑ v ∈ X, (-st.f v u) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hinv.skew u v
          _ = -(∑ u ∈ X, ∑ v ∈ X, st.f v u) := by simp [Finset.sum_neg_distrib]
      linarith
    have hsrc : qExcess st.f s = -(∑ v : Fin N, st.f s v) := by
      rw [qExcess_eq]
      calc ∑ u : Fin N, st.f u s
          = ∑ u : Fin N, (-st.f s u) := Finset.sum_congr rfl fun u _ => hinv.skew u s
        _ = -(∑ u : Fin N, st.f s u) := by simp [Finset.sum_neg_distrib]
    have hcross : ∑ v ∈ X, ∑ u ∈ Finset.univ \ X, st.f u v =
        -(∑ v ∈ X, ∑ u ∈ Finset.univ \ X, st.f v u) := by
      calc ∑ v ∈ X, ∑ u ∈ Finset.univ \ X, st.f u v
          = ∑ v ∈ X, ∑ u ∈ Finset.univ \ X, (-st.f v u) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hinv.skew u v
        _ = -(∑ v ∈ X, ∑ u ∈ Finset.univ \ X, st.f v u) := by simp [Finset.sum_neg_distrib]
    linarith
  have hsat : ∀ u ∈ R, ∀ v ∉ R, st.f u v = cap u v := by
    intro u hu v hv
    have hle := hinv.cap_le u v
    have hge : cap u v ≤ st.f u v := by
      by_contra hlt
      have hpos : 0 < qResCap cap st.f u v := by rw [qResCap_eq]; linarith
      have hu' := (mem_qReachableCut_iff cap st.f s u).mp hu
      exact hv ((mem_qReachableCut_iff cap st.f s v).mpr (hu'.tail hpos))
    exact le_antisymm hle hge
  have hval : (∑ v : Fin N, st.f s v) = ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, cap u v := by
    rw [hnet_cut R hsR htR]
    exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
      hsat u hu v (Finset.mem_sdiff.mp hv).2
  refine ⟨hsR, htR, hsat, hval, fun X hsX htX => ?_⟩
  rw [← hval, hnet_cut X hsX htX]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hinv.cap_le u v

/-- Global `O(N³)` counter upper bound from `QPRInv` across `phases ≤ N` parametric phases. -/
theorem qPRInv_counters_cubic {N : ℕ} {s t : Fin N} {cap : Fin N → Fin N → ℚ}
    {phases D : ℕ} {B_cap : ℚ} {st : QPRState N}
    (hinv : QPRInv s t cap phases D B_cap st) (hph : phases ≤ N) :
    st.discharges + (N + 1) * st.relabels + st.advances + st.nonsatPushes ≤
      9 * (N + 1) ^ 3 := by
  have hrel := qPRInv_relabels_le_two_sq hinv
  have hdisch := qPRInv_discharges_le hinv hph
  have hadv := hinv.adv_le
  have hnonsat := hinv.nonsat_le
  have h1 : st.discharges ≤ (N + 1) * (N + 1) + (N + 1) * (2 * N * N) := by omega
  have h2 : st.advances ≤ N * N + N * (2 * N * N) := by
    have : N * st.relabels ≤ N * (2 * N * N) := Nat.mul_le_mul_left N hrel
    omega
  have h3 : (N + 1) * st.relabels ≤ (N + 1) * (2 * N * N) := Nat.mul_le_mul_left (N + 1) hrel
  have hexp : 9 * (N + 1) ^ 3 = 9 * (N * (N * N)) + 27 * (N * N) + 27 * N + 9 := by ring
  have h2NN : (N + 1) * (2 * N * N) = 2 * (N * (N * N)) + 2 * (N * N) := by ring
  have hNN : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by ring
  have hN2N : N * (2 * N * N) = 2 * (N * (N * N)) := by ring
  omega

end QPRCore

end Papers.arxiv_2309_12031
