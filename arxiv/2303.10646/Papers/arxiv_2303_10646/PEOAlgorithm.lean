module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, "Metric dimension parameterized by treewidth in chordal graphs", arXiv:2303.10646,
   https://arxiv.org/abs/2303.10646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10646.CliqueTreeConstruction
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.ENat.Basic

import Mathlib.Tactic.Ring

/-!
# Timed Combinators, `O(n^3)` PEO Construction, and `O(n^2)` Nice Clique Tree Construction
(`arXiv:2303.10646`, Sections 2.1 & 4)

This module provides:
- Universe-polymorphic `Cslib.Algorithms.Lean.TimeM ℕ` combinators (`addTime`, `mapMTime`,
  `buildTableM`, `lookupTable`, `minOverListM`, `minNatListM`) and computable `minENat`.
- `buildPEOM`: an executable `O(n^3)` simplicial-elimination algorithm computing a perfect
  elimination ordering `Fin n ≃ V` on any finite chordal graph (`buildPEOM_spec`).
- `precomputePEOTreeM` (`O(n^2)` once) and `buildNiceCliqueTreeAtM` (`O(n^2)` per root, matching
  `niceCliqueTreeOfPEO` identically on `.ret`).
-/

public section

namespace Papers.arxiv_2303_10646

open SimpleGraph Cslib.Algorithms.Lean

/-! ### Computable `minENat` and universe-polymorphic `TimeM ℕ` combinators -/

section TimeMHelpers

variable {α β : Type*}

/-- Universe-polymorphic time charge on a `TimeM ℕ` computation. -/
@[expose, nolint defsWithUnderscore]
def addTime (c : ℕ) (m : TimeM ℕ α) : TimeM ℕ α :=
  ⟨m.ret, c + m.time⟩

@[simp] theorem addTime_ret (c : ℕ) (m : TimeM ℕ α) : (addTime c m).ret = m.ret := rfl
@[simp] theorem addTime_time (c : ℕ) (m : TimeM ℕ α) : (addTime c m).time = c + m.time := rfl

@[simp] theorem timeM_bind_ret (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (TimeM.bind m f).ret = (f m.ret).ret := rfl

@[simp] theorem timeM_bind_time (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (TimeM.bind m f).time = m.time + (f m.ret).time := rfl

@[simp] theorem timeM_pure_ret (a : α) : (TimeM.pure a : TimeM ℕ α).ret = a := rfl
@[simp] theorem timeM_pure_time (a : α) : (TimeM.pure a : TimeM ℕ α).time = 0 := rfl

/-- Computable minimum on `ℕ∞` (avoids the noncomputable `CompleteLinearOrder.toMin` instance). -/
@[expose, nolint defsWithUnderscore]
def minENat (a b : ℕ∞) : ℕ∞ :=
  if a ≤ b then a else b

theorem minENat_eq_min (a b : ℕ∞) : minENat a b = min a b :=
  (min_def a b).symm

/-- Map a `TimeM ℕ`-valued function over a list, charging `1` tick per element plus each call. -/
@[expose, nolint defsWithUnderscore]
def mapMTime : List α → (α → TimeM ℕ β) → TimeM ℕ (List β)
  | [], _ => TimeM.pure []
  | a :: as, f =>
    TimeM.bind (f a) fun b ↦
      TimeM.bind (mapMTime as f) fun bs ↦
        addTime 1 (TimeM.pure (b :: bs))

theorem mapM_time_ret (l : List α) (f : α → TimeM ℕ β) :
    (mapMTime l f).ret = l.map (fun a ↦ (f a).ret) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [mapMTime, ih]

theorem mapM_time_time (l : List α) (f : α → TimeM ℕ β) :
    (mapMTime l f).time = (l.map fun a ↦ (f a).time + 1).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [mapMTime, timeM_bind_time, addTime_time, timeM_pure_time, ih,
      List.map_cons, List.sum_cons]
    omega

/-- Materialize a DP table `List (α × ℕ∞)` by evaluating `step` on each key in `xs`. -/
@[expose, nolint defsWithUnderscore]
def buildTableM (xs : List α) (step : α → TimeM ℕ ℕ∞) : TimeM ℕ (List (α × ℕ∞)) :=
  match xs with
  | [] => TimeM.pure []
  | x :: rest =>
    TimeM.bind (step x) fun v ↦
      TimeM.bind (buildTableM rest step) fun tbl ↦
        addTime 1 (TimeM.pure ((x, v) :: tbl))

theorem mem_buildTableM_ret {xs : List α} {step : α → TimeM ℕ ℕ∞} {x : α} {v : ℕ∞} :
    (x, v) ∈ (buildTableM xs step).ret ↔ x ∈ xs ∧ v = (step x).ret := by
  induction xs with
  | nil => simp [buildTableM]
  | cons a as ih =>
    simp only [buildTableM, timeM_bind_ret, addTime_ret, timeM_pure_ret, List.mem_cons,
      Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hmem, rfl⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr hmem, rfl⟩
    · rintro ⟨rfl | hmem, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hmem, rfl⟩

theorem buildTableM_time_le {xs : List α} {step : α → TimeM ℕ ℕ∞} {B : ℕ}
    (hB : ∀ x ∈ xs, (step x).time ≤ B) :
    (buildTableM xs step).time ≤ xs.length * (B + 1) := by
  induction xs with
  | nil => simp [buildTableM]
  | cons a as ih =>
    simp only [buildTableM, timeM_bind_time, addTime_time, timeM_pure_time, List.length_cons]
    have ha := hB a (List.mem_cons_self ..)
    have hrest := ih (fun x hx ↦ hB x (List.mem_cons_of_mem _ hx))
    have hmul : (as.length + 1) * (B + 1) = as.length * (B + 1) + (B + 1) :=
      Nat.succ_mul as.length (B + 1)
    omega

/-- Linear-scan lookup in a materialized `List (α × ℕ∞)` DP table, defaulting to `⊤`. -/
@[expose, nolint defsWithUnderscore]
def lookupTable [DecidableEq α] : List (α × ℕ∞) → α → ℕ∞
  | [], _ => ⊤
  | (k, v) :: rest, x => if x = k then v else lookupTable rest x

theorem lookupTable_eq_of_mem [DecidableEq α] {tbl : List (α × ℕ∞)} {f : α → ℕ∞}
    (hagree : ∀ p ∈ tbl, p.2 = f p.1) {x : α} (hmem : ∃ v, (x, v) ∈ tbl) :
    lookupTable tbl x = f x := by
  induction tbl with
  | nil => rcases hmem with ⟨_, h⟩; cases h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [lookupTable]
    by_cases hxk : x = k
    · subst hxk; simp only [↓reduceIte]; exact hagree (x, v) (List.mem_cons_self ..)
    · simp only [hxk, ↓reduceIte]
      refine ih (fun p hp ↦ hagree p (List.mem_cons_of_mem _ hp)) ?_
      rcases hmem with ⟨w, hw⟩
      rcases List.mem_cons.mp hw with heq | hrest
      · exact (hxk (Prod.mk.inj heq).1).elim
      · exact ⟨w, hrest⟩

/-- Computable minimum of a `TimeM ℕ ℕ∞` function over a list, charging `1` tick per step. -/
@[expose, nolint defsWithUnderscore]
def minOverListM (xs : List α) (step : α → TimeM ℕ ℕ∞) : TimeM ℕ ℕ∞ :=
  match xs with
  | [] => TimeM.pure ⊤
  | x :: rest =>
    TimeM.bind (step x) fun v ↦
      TimeM.bind (minOverListM rest step) fun r ↦
        addTime 1 (TimeM.pure (minENat v r))

theorem minOverListM_ret (xs : List α) (step : α → TimeM ℕ ℕ∞) :
    (minOverListM xs step).ret = ⨅ (x : α) (_ : x ∈ xs), (step x).ret := by
  induction xs with
  | nil => simp [minOverListM]
  | cons a as ih =>
    simp only [minOverListM, timeM_bind_ret, addTime_ret, timeM_pure_ret, minENat_eq_min, ih]
    apply le_antisymm
    · refine le_iInf₂ fun x hx ↦ ?_
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (iInf₂_le x hmem)
    · refine le_min (iInf₂_le a (List.mem_cons_self ..)) ?_
      exact le_iInf₂ fun x hx ↦ iInf₂_le x (List.mem_cons_of_mem _ hx)

theorem minOverListM_time_le {xs : List α} {step : α → TimeM ℕ ℕ∞} {B : ℕ}
    (hB : ∀ x ∈ xs, (step x).time ≤ B) :
    (minOverListM xs step).time ≤ xs.length * (B + 1) := by
  induction xs with
  | nil => simp [minOverListM]
  | cons a as ih =>
    simp only [minOverListM, timeM_bind_time, addTime_time, timeM_pure_time, List.length_cons]
    have ha := hB a (List.mem_cons_self ..)
    have hrest := ih (fun x hx ↦ hB x (List.mem_cons_of_mem _ hx))
    have hmul : (as.length + 1) * (B + 1) = as.length * (B + 1) + (B + 1) :=
      Nat.succ_mul as.length (B + 1)
    omega

/-- Computable minimum of a `TimeM ℕ ℕ` function over a nonempty list. -/
@[expose, nolint defsWithUnderscore]
def minNatListM (step : α → TimeM ℕ ℕ) : List α → TimeM ℕ ℕ
  | [] => TimeM.pure 0
  | [x] => step x
  | x :: y :: rest =>
    TimeM.bind (step x) fun v ↦
      TimeM.bind (minNatListM step (y :: rest)) fun r ↦
        addTime 1 (TimeM.pure (min v r))

theorem minNatListM_ret_le {step : α → TimeM ℕ ℕ} :
    ∀ {xs : List α} {x : α}, x ∈ xs → (minNatListM step xs).ret ≤ (step x).ret
  | [], _, h => (List.not_mem_nil h).elim
  | [a], x, hx => by rw [List.mem_singleton.mp hx]; exact le_rfl
  | a :: b :: rest, x, hx => by
    simp only [minNatListM, timeM_bind_ret, addTime_ret, timeM_pure_ret]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (minNatListM_ret_le hrest)

theorem exists_minNatListM_ret_eq {step : α → TimeM ℕ ℕ} :
    ∀ {xs : List α}, xs ≠ [] → ∃ x ∈ xs, (minNatListM step xs).ret = (step x).ret
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_singleton_self a, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨x, hx, hxe⟩ := exists_minNatListM_ret_eq (step := step) (xs := b :: rest) (by simp)
    simp only [minNatListM, timeM_bind_ret, addTime_ret, timeM_pure_ret, hxe]
    rcases le_total (step a).ret (step x).ret with hle | hle
    · exact ⟨a, List.mem_cons_self .., min_eq_left hle⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, min_eq_right hle⟩

theorem minNatListM_time_le {step : α → TimeM ℕ ℕ} {B : ℕ} :
    ∀ {xs : List α}, (∀ x ∈ xs, (step x).time ≤ B) →
      (minNatListM step xs).time ≤ xs.length * (B + 1)
  | [], _ => by simp [minNatListM]
  | [a], hB => by
    have := hB a (List.mem_cons_self ..)
    simp only [minNatListM, List.length_singleton, one_mul]; omega
  | a :: b :: rest, hB => by
    simp only [minNatListM, timeM_bind_time, addTime_time, timeM_pure_time, List.length_cons]
    have ha := hB a (List.mem_cons_self ..)
    have hrest := minNatListM_time_le (xs := b :: rest)
      (fun x hx ↦ hB x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons] at hrest
    have hmul : (rest.length + 1 + 1) * (B + 1) = (rest.length + 1) * (B + 1) + (B + 1) :=
      Nat.succ_mul (rest.length + 1) (B + 1)
    omega

end TimeMHelpers

/-! ### `O(n^3)` executable PEO construction (`buildPEOM`) -/

section NonEdgesCount

variable {V : Type*}

/-- Number of ordered non-adjacent pairs among active neighbors of `u` in `G`. -/
@[expose, nolint defsWithUnderscore]
def nonEdgesCount (G : SimpleGraph V) [DecidableRel G.Adj] (active : Finset V) (u : V) : ℕ :=
  ((active.filter (G.Adj u)).offDiag.filter fun p ↦ ¬ G.Adj p.1 p.2).card

theorem nonEdgesCount_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {active : Finset V} {u : V} :
    nonEdgesCount G active u = 0 ↔
      G.IsClique ((active.filter (G.Adj u) : Finset V) : Set V) := by
  unfold nonEdgesCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_not]
  constructor
  · intro h a ha b hb hne
    exact h (x := (a, b)) (Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩)
  · rintro h ⟨a, b⟩ hab
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
    exact h ha hb hne

theorem nonEdgesCount_erase [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {active : Finset V} {v u : V} (hv : v ∈ active) :
    nonEdgesCount G (active.erase v) u =
      if G.Adj u v then
        nonEdgesCount G active u -
          2 * ((active.erase v).filter fun w ↦ G.Adj u w ∧ ¬ G.Adj v w).card
      else
        nonEdgesCount G active u := by
  let N := active.filter (G.Adj u)
  let N' := (active.erase v).filter (G.Adj u)
  have hN'_eq : N' = N.erase v := by
    ext w; simp only [N, N', Finset.mem_filter, Finset.mem_erase]; tauto
  by_cases huv : G.Adj u v
  · simp only [huv, ↓reduceIte, nonEdgesCount]
    have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, huv⟩
    let P := N.offDiag.filter fun p ↦ ¬ G.Adj p.1 p.2
    let P' := N'.offDiag.filter fun p ↦ ¬ G.Adj p.1 p.2
    let Q := N'.filter fun w ↦ ¬ G.Adj v w
    let L := Q.image fun w ↦ (v, w)
    let R := Q.image fun w ↦ (w, v)
    have hQ_eq : Q = (active.erase v).filter fun w ↦ G.Adj u w ∧ ¬ G.Adj v w := by
      ext w; simp only [Q, N', Finset.mem_filter]; tauto
    have hP_sub : P = P' ∪ (L ∪ R) := by
      ext ⟨a, b⟩
      simp only [P, P', L, R, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_image, Prod.mk.injEq, hN'_eq, Finset.mem_erase]
      constructor
      · rintro ⟨⟨haN, hbN, hab⟩, hnadj⟩
        by_cases hav : a = v
        · subst hav; right; left
          exact ⟨b, ⟨⟨hab.symm, hbN⟩, hnadj⟩, rfl, rfl⟩
        · by_cases hbv : b = v
          · subst hbv; right; right
            exact ⟨a, ⟨⟨hab, haN⟩, fun h ↦ hnadj h.symm⟩, rfl, rfl⟩
          · left; exact ⟨⟨⟨hav, haN⟩, ⟨hbv, hbN⟩, hab⟩, hnadj⟩
      · rintro (⟨⟨⟨_, haN⟩, ⟨_, hbN⟩, hab⟩, hnadj⟩ |
            ⟨w, ⟨⟨hwne, hwN⟩, hnadj⟩, rfl, rfl⟩ |
            ⟨w, ⟨⟨hwne, hwN⟩, hnadj⟩, rfl, rfl⟩)
        · exact ⟨⟨haN, hbN, hab⟩, hnadj⟩
        · exact ⟨⟨hvN, hwN, hwne.symm⟩, hnadj⟩
        · exact ⟨⟨hwN, hvN, hwne⟩, fun h ↦ hnadj h.symm⟩
    have hdisj_LR : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro p hpL hpR
      rcases Finset.mem_image.mp hpL with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp hpR with ⟨w₂, hw₂, hEq⟩
      have hv_eq : w₂ = v := (Prod.mk.inj hEq).1
      have hw₂_ne : w₂ ≠ v := (Finset.mem_erase.mp (hN'_eq ▸ (Finset.mem_filter.mp hw₂).1)).1
      exact hw₂_ne hv_eq
    have hdisj_P' : Disjoint P' (L ∪ R) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ hP' hLR
      have ha_ne : a ≠ v :=
        (Finset.mem_erase.mp (hN'_eq ▸ (Finset.mem_offDiag.mp (Finset.mem_filter.mp hP').1).1)).1
      have hb_ne : b ≠ v :=
        (Finset.mem_erase.mp (hN'_eq ▸ (Finset.mem_offDiag.mp (Finset.mem_filter.mp hP').1).2.1)).1
      rcases Finset.mem_union.mp hLR with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨_, _, hEq⟩
        exact ha_ne (Prod.mk.inj hEq).1.symm
      · rcases Finset.mem_image.mp hR with ⟨_, _, hEq⟩
        exact hb_ne (Prod.mk.inj hEq).2.symm
    have hL_card : L.card = Q.card :=
      Finset.card_image_of_injective Q fun _ _ h ↦ (Prod.mk.inj h).2
    have hR_card : R.card = Q.card :=
      Finset.card_image_of_injective Q fun _ _ h ↦ (Prod.mk.inj h).1
    have hP_card : P.card = P'.card + 2 * Q.card := by
      rw [hP_sub, Finset.card_union_of_disjoint hdisj_P', Finset.card_union_of_disjoint hdisj_LR,
        hL_card, hR_card]
      omega
    change P'.card = P.card - 2 * ((active.erase v).filter fun w ↦ G.Adj u w ∧ ¬ G.Adj v w).card
    rw [← hQ_eq, hP_card]
    omega
  · simp only [huv, ↓reduceIte, nonEdgesCount]
    have hv_not : v ∉ N := fun h ↦ huv (Finset.mem_filter.mp h).2
    have hEq : N' = N := by rw [hN'_eq, Finset.erase_eq_of_notMem hv_not]
    change (N'.offDiag.filter fun p ↦ ¬ G.Adj p.1 p.2).card =
      (N.offDiag.filter fun p ↦ ¬ G.Adj p.1 p.2).card
    rw [hEq]

end NonEdgesCount

section BuildPEO

variable {V : Type*} [LinearOrder V]

/-- Incremental simplicial elimination loop in `TimeM ℕ`: picks a vertex with `nonEdges v = 0` at
each step and updates `nonEdges` for active neighbors of `v` in `O(k^2)` per step (`O(k^3)`
total). -/
@[expose, nolint defsWithUnderscore]
def peoLoopM (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → Finset V → (V → ℕ) → TimeM ℕ (List V)
  | 0, _, _ => TimeM.pure []
  | k + 1, active, nonEdges =>
    if hne : active.Nonempty then
      let cands := active.filter fun u ↦ nonEdges u = 0
      let v : V := if hc : cands.Nonempty then cands.min' hc else active.min' hne
      let active' := active.erase v
      let degV := (active'.filter (G.Adj v)).card
      let nonEdges' : V → ℕ := fun u ↦
        if G.Adj u v then
          nonEdges u - 2 * (active'.filter fun w ↦ G.Adj u w ∧ ¬ G.Adj v w).card
        else
          nonEdges u
      addTime (active.card + 1 + (active'.card + degV * active'.card + 1))
        (TimeM.bind (peoLoopM G k active' nonEdges') fun rest ↦ TimeM.pure (v :: rest))
    else
      addTime 1 (TimeM.pure [])

/-- Structural invariants and `O(k^3)` time bound of `peoLoopM` on any graph (chordal or not). -/
theorem peoLoopM_list_props (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (active : Finset V) (nonEdges : V → ℕ),
      active.card = k →
      (peoLoopM G k active nonEdges).ret.length = k ∧
      (peoLoopM G k active nonEdges).ret.Nodup ∧
      (∀ x, x ∈ (peoLoopM G k active nonEdges).ret ↔ x ∈ active) ∧
      (peoLoopM G k active nonEdges).time ≤ k * (k * k + 2 * k + 2)
  | 0, active, nonEdges, hcard => by
    have hemp : active = ∅ := Finset.card_eq_zero.mp hcard
    subst hemp
    simp [peoLoopM]
  | k + 1, active, nonEdges, hcard => by
    have hne : active.Nonempty := Finset.card_pos.mp (by omega)
    let cands := active.filter fun u ↦ nonEdges u = 0
    let v : V := if hc : cands.Nonempty then cands.min' hc else active.min' hne
    have hv_mem : v ∈ active := by
      dsimp only [v]
      split_ifs with hc
      · exact (Finset.mem_filter.mp (Finset.min'_mem cands hc)).1
      · exact Finset.min'_mem active hne
    let active' := active.erase v
    have hcard' : active'.card = k := by
      have := Finset.card_erase_add_one hv_mem
      change (active.erase v).card = k; omega
    let nonEdges' : V → ℕ := fun u ↦
      if G.Adj u v then
        nonEdges u - 2 * (active'.filter fun w ↦ G.Adj u w ∧ ¬ G.Adj v w).card
      else
        nonEdges u
    obtain ⟨hlen, hnod, hmem, htime⟩ := peoLoopM_list_props G k active' nonEdges' hcard'
    have hret : (peoLoopM G (k + 1) active nonEdges).ret =
        v :: (peoLoopM G k active' nonEdges').ret := by
      simp [peoLoopM, hne, cands, v, active', nonEdges']
    have hv_not_rest : v ∉ (peoLoopM G k active' nonEdges').ret := by
      rw [hmem]; exact Finset.notMem_erase v active
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hret, List.length_cons, hlen]
    · rw [hret, List.nodup_cons]; exact ⟨hv_not_rest, hnod⟩
    · intro x
      rw [hret, List.mem_cons, hmem]
      simp only [active', Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun hxv ↦ hxv ▸ hv_mem) (fun h' ↦ h'.2),
        fun hx ↦ if hxv : x = v then Or.inl hxv else Or.inr ⟨hxv, hx⟩⟩
    · simp only [peoLoopM, hne, ↓reduceDIte, addTime_time, timeM_bind_time, timeM_pure_time]
      have hdeg_le : (active'.filter (G.Adj v)).card ≤ k := by
        calc (active'.filter (G.Adj v)).card ≤ active'.card := Finset.card_filter_le _ _
          _ = k := hcard'
      have hmul_le : (active'.filter (G.Adj v)).card * active'.card ≤ (k + 1) * (k + 1) := by
        rw [hcard']
        exact Nat.mul_le_mul (hdeg_le.trans (Nat.le_succ k)) (Nat.le_succ k)
      have htime_mono : k * (k * k + 2 * k + 2) ≤ k * ((k + 1) * (k + 1) + 2 * (k + 1) + 2) := by
        refine Nat.mul_le_mul_left k ?_
        have : k * k ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ k)
        omega
      have hstep : (k + 1) * ((k + 1) * (k + 1) + 2 * (k + 1) + 2) =
          k * ((k + 1) * (k + 1) + 2 * (k + 1) + 2) +
            ((k + 1) * (k + 1) + 2 * (k + 1) + 2) :=
        Nat.succ_mul k _
      change active.card + 1 + (active'.card + (active'.filter (G.Adj v)).card * active'.card + 1) +
          ((peoLoopM G k active' nonEdges').time + 0) ≤ _
      omega

private lemma peoLoopM_simplicial {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchord : G.IsChordal) :
    ∀ (k : ℕ) (active : Finset V) (nonEdges : V → ℕ),
      active.card = k →
      (∀ u ∈ active, nonEdges u = nonEdgesCount G active u) →
      ∀ (i j l : Fin (peoLoopM G k active nonEdges).ret.length), i < j → i < l → j ≠ l →
        G.Adj ((peoLoopM G k active nonEdges).ret.get i)
          ((peoLoopM G k active nonEdges).ret.get j) →
        G.Adj ((peoLoopM G k active nonEdges).ret.get i)
          ((peoLoopM G k active nonEdges).ret.get l) →
        G.Adj ((peoLoopM G k active nonEdges).ret.get j)
          ((peoLoopM G k active nonEdges).ret.get l)
  | 0, active, nonEdges, hcard, _ => by
    intro i _ _ _ _ _ _ _
    have hlen := (peoLoopM_list_props G 0 active nonEdges hcard).1
    have hi := i.2
    omega
  | k + 1, active, nonEdges, hcard, hinv => by
    have hne : active.Nonempty := Finset.card_pos.mp (by omega)
    let cands := active.filter fun u ↦ nonEdges u = 0
    have hcands_ne : cands.Nonempty := by
      have hsub_chord : (G.induce (active : Set V)).IsChordal := hchord.induce _
      have : Nonempty (active : Set V) := ⟨⟨hne.choose, Finset.mem_coe.mpr hne.choose_spec⟩⟩
      obtain ⟨⟨s, hs⟩, hs_simp⟩ := hsub_chord.exists_isSimplicial
      have hs_mem : s ∈ active := Finset.mem_coe.mp hs
      refine ⟨s, Finset.mem_filter.mpr ⟨hs_mem, ?_⟩⟩
      rw [hinv s hs_mem, nonEdgesCount_eq_zero_iff]
      intro a ha b hb hne_ab
      obtain ⟨ha_act, ha_adj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      obtain ⟨hb_act, hb_adj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have hcl := SimpleGraph.isSimplicial_iff.mp hs_simp
      exact hcl (x := ⟨a, Finset.mem_coe.mpr ha_act⟩) ha_adj
        (y := ⟨b, Finset.mem_coe.mpr hb_act⟩) hb_adj (fun h ↦ hne_ab (congrArg Subtype.val h))
    let v : V := cands.min' hcands_ne
    have hv_cand : v ∈ cands := Finset.min'_mem cands hcands_ne
    have hv_mem : v ∈ active := (Finset.mem_filter.mp hv_cand).1
    have hv_zero : nonEdgesCount G active v = 0 := by
      rw [← hinv v hv_mem]; exact (Finset.mem_filter.mp hv_cand).2
    have hv_clique : G.IsClique ((active.filter (G.Adj v) : Finset V) : Set V) :=
      nonEdgesCount_eq_zero_iff.mp hv_zero
    let active' := active.erase v
    have hcard' : active'.card = k := by
      have := Finset.card_erase_add_one hv_mem
      change (active.erase v).card = k; omega
    let nonEdges' : V → ℕ := fun u ↦
      if G.Adj u v then
        nonEdges u - 2 * (active'.filter fun w ↦ G.Adj u w ∧ ¬ G.Adj v w).card
      else
        nonEdges u
    have hinv' : ∀ u ∈ active', nonEdges' u = nonEdgesCount G active' u := by
      intro u hu
      have hu_act : u ∈ active := Finset.erase_subset v active hu
      dsimp only [nonEdges', active']
      rw [nonEdgesCount_erase hv_mem, hinv u hu_act]
    have hih := peoLoopM_simplicial hchord k active' nonEdges' hcard' hinv'
    have hprops' := peoLoopM_list_props G k active' nonEdges' hcard'
    have hret : (peoLoopM G (k + 1) active nonEdges).ret =
        v :: (peoLoopM G k active' nonEdges').ret := by
      simp [peoLoopM, hne, cands, hcands_ne, v, active', nonEdges']
    intro i j l hij hil hjl hadj_ij hadj_il
    let rest := (peoLoopM G k active' nonEdges').ret
    have hget : ∀ (m : Fin (peoLoopM G (k + 1) active nonEdges).ret.length),
        (peoLoopM G (k + 1) active nonEdges).ret.get m =
          (v :: rest).get ⟨m.1, hret ▸ m.2⟩ := by
      intro m
      simp only [List.get_eq_getElem]
      congr 1
    rw [hget i, hget j] at hadj_ij
    rw [hget i, hget l] at hadj_il
    rw [hget j, hget l]
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    rcases l with ⟨l, hl⟩
    have hj_pos : 0 < j := Nat.lt_of_le_of_lt (Nat.zero_le i) hij
    have hl_pos : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le i) hil
    have hj_rest : j - 1 < rest.length := by
      have : j < (v :: rest).length := hret ▸ hj
      simp only [List.length_cons] at this; omega
    have hl_rest : l - 1 < rest.length := by
      have : l < (v :: rest).length := hret ▸ hl
      simp only [List.length_cons] at this; omega
    have hget_j : (v :: rest).get ⟨j, hret ▸ hj⟩ = rest.get ⟨j - 1, hj_rest⟩ := by
      cases j with
      | zero => omega
      | succ j' => rfl
    have hget_l : (v :: rest).get ⟨l, hret ▸ hl⟩ = rest.get ⟨l - 1, hl_rest⟩ := by
      cases l with
      | zero => omega
      | succ l' => rfl
    rw [hget_j] at hadj_ij ⊢
    rw [hget_l] at hadj_il ⊢
    cases i with
    | zero =>
      have hget_0 : (v :: rest).get ⟨0, hret ▸ hi⟩ = v := rfl
      rw [hget_0] at hadj_ij hadj_il
      have hmem_j : rest.get ⟨j - 1, hj_rest⟩ ∈ active :=
        Finset.erase_subset v active ((hprops'.2.2.1 _).mp (List.get_mem ..))
      have hmem_l : rest.get ⟨l - 1, hl_rest⟩ ∈ active :=
        Finset.erase_subset v active ((hprops'.2.2.1 _).mp (List.get_mem ..))
      have hne_jl : rest.get ⟨j - 1, hj_rest⟩ ≠ rest.get ⟨l - 1, hl_rest⟩ := by
        intro hEq
        have hidx := (List.nodup_iff_injective_get.mp hprops'.2.1) hEq
        have : j - 1 = l - 1 := congrArg Fin.val hidx
        exact hjl (Fin.ext (by change j = l; omega))
      exact hv_clique (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem_j, hadj_ij⟩))
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem_l, hadj_il⟩)) hne_jl
    | succ i' =>
      have hi_rest : i' < rest.length := by
        have : i' + 1 < (v :: rest).length := hret ▸ hi
        simp only [List.length_cons] at this; omega
      have hget_i : (v :: rest).get ⟨i' + 1, hret ▸ hi⟩ = rest.get ⟨i', hi_rest⟩ := rfl
      rw [hget_i] at hadj_ij hadj_il
      have hij' : (⟨i', hi_rest⟩ : Fin rest.length) < ⟨j - 1, hj_rest⟩ := by
        change i' < j - 1; have : i' + 1 < j := hij; omega
      have hil' : (⟨i', hi_rest⟩ : Fin rest.length) < ⟨l - 1, hl_rest⟩ := by
        change i' < l - 1; have : i' + 1 < l := hil; omega
      have hjl' : (⟨j - 1, hj_rest⟩ : Fin rest.length) ≠ ⟨l - 1, hl_rest⟩ := by
        intro hEq
        have : j - 1 = l - 1 := congrArg Fin.val hEq
        exact hjl (Fin.ext (by change j = l; omega))
      exact hih ⟨i', hi_rest⟩ ⟨j - 1, hj_rest⟩ ⟨l - 1, hl_rest⟩ hij' hil' hjl' hadj_ij hadj_il

/-- Computable bijection `Fin (Fintype.card V) ≃ V` from a duplicate-free list covering `V`. -/
@[expose, nolint defsWithUnderscore]
def equivOfNodupList [Fintype V] (L : List V) (hlen : L.length = Fintype.card V)
    (hnod : L.Nodup) (hmem : ∀ x : V, x ∈ L) : Fin (Fintype.card V) ≃ V where
  toFun i := L.get ⟨i.1, hlen.symm ▸ i.2⟩
  invFun x := ⟨L.idxOf x, hlen ▸ List.idxOf_lt_length_of_mem (hmem x)⟩
  left_inv i := by
    ext
    dsimp only
    let j : Fin L.length := ⟨i.1, hlen.symm ▸ i.2⟩
    let k : Fin L.length := ⟨L.idxOf (L.get j), List.idxOf_lt_length_of_mem (List.get_mem L j)⟩
    have hget : L.get k = L.get j := by
      simp [k, List.get_eq_getElem]
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hnod) hget)
  right_inv x := by
    dsimp only
    simp [List.get_eq_getElem]

/-- `O(n^3)` executable PEO construction in `TimeM ℕ`: computes a vertex ordering `Fin n ≃ V`
which is a valid perfect elimination ordering whenever `G.IsChordal`. -/
@[expose, nolint defsWithUnderscore]
def buildPEOM [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    TimeM ℕ (Fin (Fintype.card V) ≃ V) :=
  let n := Fintype.card V
  let nonEdges0 : V → ℕ := nonEdgesCount G Finset.univ
  let m := peoLoopM G n Finset.univ nonEdges0
  have hprops := peoLoopM_list_props G n Finset.univ nonEdges0 Finset.card_univ
  addTime (n * n * n + 1 + (n + 1))
    ⟨equivOfNodupList m.ret hprops.1 hprops.2.1 (fun x ↦ (hprops.2.2.1 x).mpr (Finset.mem_univ x)),
      m.time⟩

theorem buildPEOM_spec [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hchord : G.IsChordal) :
    G.IsPerfectElimination (buildPEOM G).ret ∧
      (buildPEOM G).time ≤ 8 * (Fintype.card V ^ 3 + 1) := by
  let n := Fintype.card V
  let nonEdges0 : V → ℕ := nonEdgesCount G Finset.univ
  have hprops := peoLoopM_list_props G n Finset.univ nonEdges0 Finset.card_univ
  have hsimp := peoLoopM_simplicial hchord n Finset.univ nonEdges0 Finset.card_univ
    (fun _ _ ↦ rfl)
  constructor
  · intro i j l hij hil hjl hadj_ij hadj_il
    let L := (peoLoopM G n Finset.univ nonEdges0).ret
    have hret : ∀ m : Fin n, (buildPEOM G).ret m = L.get ⟨m.1, hprops.1.symm ▸ m.2⟩ := fun _ ↦ rfl
    rw [hret i, hret j] at hadj_ij
    rw [hret i, hret l] at hadj_il
    rw [hret j, hret l]
    exact hsimp ⟨i.1, hprops.1.symm ▸ i.2⟩ ⟨j.1, hprops.1.symm ▸ j.2⟩
      ⟨l.1, hprops.1.symm ▸ l.2⟩ hij hil
      (fun h ↦ hjl (Fin.ext (by simpa using congrArg Fin.val h)))
      hadj_ij hadj_il
  · have ht := hprops.2.2.2
    have hpow : n * n * n = n ^ 3 := by ring
    have hsq : n * n ≤ n ^ 3 := by
      rcases Nat.eq_zero_or_pos n with hn0 | hpos
      · simp [hn0]
      · calc n * n = n * n * 1 := by ring
          _ ≤ n * n * n := Nat.mul_le_mul_left _ hpos
          _ = n ^ 3 := by ring
    have hlin : n ≤ n ^ 3 := by
      rcases Nat.eq_zero_or_pos n with hn0 | hpos
      · simp [hn0]
      · calc n = n * 1 := by ring
          _ ≤ n * n := Nat.mul_le_mul_left _ hpos
          _ ≤ n ^ 3 := hsq
    have hmul_le : n * (n * n + 2 * n + 2) ≤ 5 * n ^ 3 := by
      calc n * (n * n + 2 * n + 2) = n ^ 3 + 2 * (n * n) + 2 * n := by ring
        _ ≤ n ^ 3 + 2 * n ^ 3 + 2 * n ^ 3 := by omega
        _ = 5 * n ^ 3 := by ring
    change n * n * n + 1 + (n + 1) + (peoLoopM G n Finset.univ nonEdges0).time ≤ 8 * (n ^ 3 + 1)
    omega

end BuildPEO

/-! ### `O(n^2)` executable nice clique tree construction per root (`buildNiceCliqueTreeAtM`) -/

section BuildNiceTreeM

variable {V : Type*} [DecidableEq V]

/-- Precompute the PEO clique tree adjacency lists and bags once in `O(n^2)` ticks. -/
@[expose, nolint defsWithUnderscore]
def precomputePEOTreeM [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) :
    TimeM ℕ ((Fin n → List (Fin n)) × (Fin n → Finset V)) :=
  addTime (3 * n * n + 1) (TimeM.pure (peoAdj G σ, peoBag G σ))

theorem precomputePEOTreeM_ret [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) :
    (precomputePEOTreeM G σ).ret = (peoAdj G σ, peoBag G σ) := rfl

theorem precomputePEOTreeM_time [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) :
    (precomputePEOTreeM G σ).time = 3 * n * n + 1 := rfl

/-- Timed recursive conversion of a rooted clique tree into a `NiceCliqueTree V`, matching
`buildNiceSubtree` identically on `.ret`. -/
@[expose, nolint defsWithUnderscore]
def buildNiceSubtreeM {n : ℕ} (σ : Fin n ≃ V) (adj : Fin n → List (Fin n))
    (bag : Fin n → Finset V) : ℕ → Fin n → Option (Fin n) → TimeM ℕ (NiceCliqueTree V)
  | 0, u, _ => addTime 1 (TimeM.pure (.leaf (σ u)))
  | fuel + 1, u, parent =>
    let cs := (adj u).filter fun w ↦ some w ≠ parent
    addTime ((adj u).length + 1) <|
      match cs with
      | [] =>
        addTime (n + 1) <|
          match finsetToList σ (bag u) with
          | [] => TimeM.pure (.leaf (σ u))
          | x :: rest => TimeM.pure (introduceList rest (.leaf x))
      | c :: rest =>
        let mkChildM (w : Fin n) : TimeM ℕ (NiceCliqueTree V) :=
          TimeM.bind (buildNiceSubtreeM σ adj bag fuel w (some u)) fun sub ↦
            addTime (2 * n + 2) (TimeM.pure (transitionBag σ (bag w) (bag u) sub))
        TimeM.bind (mkChildM c) fun t0 ↦
          TimeM.bind (mapMTime rest mkChildM) fun ts ↦
            TimeM.pure (joinList t0 ts)

theorem buildNiceSubtreeM_ret {n : ℕ} (σ : Fin n ≃ V) (adj : Fin n → List (Fin n))
    (bag : Fin n → Finset V) :
    ∀ (fuel : ℕ) (u : Fin n) (parent : Option (Fin n)),
      (buildNiceSubtreeM σ adj bag fuel u parent).ret =
        buildNiceSubtree σ adj bag fuel u parent
  | 0, _, _ => rfl
  | fuel + 1, u, parent => by
    simp only [buildNiceSubtreeM, buildNiceSubtree, addTime_ret]
    cases (adj u).filter fun w ↦ some w ≠ parent with
    | nil =>
      simp only [addTime_ret]
      cases finsetToList σ (bag u) <;> rfl
    | cons c rest =>
      simp only [timeM_bind_ret, addTime_ret, timeM_pure_ret, mapM_time_ret]
      congr 1
      · rw [buildNiceSubtreeM_ret]
      · apply List.map_congr_left
        intro w _; rw [buildNiceSubtreeM_ret]

private lemma buildNiceSubtreeM_time_le {n : ℕ} (σ : Fin n ≃ V)
    {T₀ : SimpleGraph (Fin n)} (hT₀ : T₀.IsTree)
    {adj : Fin n → List (Fin n)} {bag : Fin n → Finset V}
    (hadj_nodup : ∀ u, (adj u).Nodup)
    (hadj_mem : ∀ u w, w ∈ adj u ↔ T₀.Adj u w)
    (root₀ : Fin n) [DecidableRel (hT₀.IsAncestor root₀)] :
    ∀ (fuel : ℕ) (u : Fin n) (parent : Option (Fin n)),
      (∀ w, parent = some w ↔ hT₀.IsChild root₀ w u) →
      (Finset.univ.filter fun j ↦ hT₀.IsAncestor root₀ u j).card ≤ fuel →
      (buildNiceSubtreeM σ adj bag fuel u parent).time + (2 * n + 3) ≤
        (4 * n + 5) * (Finset.univ.filter fun j ↦ hT₀.IsAncestor root₀ u j).card
  | 0, u, _, _, hfuel => by
    have hpos : 0 < (Finset.univ.filter fun j ↦ hT₀.IsAncestor root₀ u j).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hT₀.isAncestor_refl ..⟩⟩
    omega
  | fuel + 1, u, parent, hpar, hfuel => by
    let sec (x : Fin n) : Finset (Fin n) := Finset.univ.filter fun j ↦ hT₀.IsAncestor root₀ x j
    let cs := (adj u).filter fun w ↦ some w ≠ parent
    have hcs_nodup : cs.Nodup := (hadj_nodup u).filter _
    have hcs_mem : ∀ w, w ∈ cs ↔ hT₀.IsChild root₀ u w := by
      intro w
      simp only [cs, List.mem_filter, decide_eq_true_eq, hadj_mem]
      constructor
      · rintro ⟨hadj, hne⟩
        rcases hT₀.adj_iff_isChild_or_isChild.mp hadj with hc | hc
        · exact hc
        · exact (hne ((hpar w).mpr hc).symm).elim
      · intro hc
        refine ⟨hc.adj, fun hEq ↦ ?_⟩
        have hwu : hT₀.IsChild root₀ w u := (hpar w).mp hEq.symm
        exact hc.ne (hT₀.isAncestor_antisymm hc.isAncestor hwu.isAncestor)
    have hsec_eq : sec u = insert u (cs.toFinset.biUnion sec) := by
      ext j
      simp only [sec, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_biUnion, List.mem_toFinset, hcs_mem]
      constructor
      · intro huj
        by_cases hju : j = u
        · exact Or.inl hju
        · right
          let p := hT₀.uniquePath u j
          have hp_nnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hju)
          let c := p.snd
          have hadj_uc : T₀.Adj u c := p.adj_snd hp_nnil
          have hc_child : hT₀.IsChild root₀ u c := by
            rcases hT₀.adj_iff_isChild_or_isChild.mp hadj_uc with hch | hpa
            · exact hch
            · exfalso
              have h1 : (hT₀.uniquePath root₀ u).append (hT₀.uniquePath u j) =
                  hT₀.uniquePath root₀ j := hT₀.uniquePath_append_of_mem_support huj
              have hnod := (hT₀.uniquePath_isPath root₀ j).support_nodup
              rw [← h1, Walk.support_append] at hnod
              have hc_mem_ru : c ∈ (hT₀.uniquePath root₀ u).support := hpa.isAncestor
              have hc_mem_tail : c ∈ (hT₀.uniquePath u j).support.tail := by
                cases hp' : hT₀.uniquePath u j with
                | nil => exact (hp_nnil (by simp [p])).elim
                | @cons _ v' _ h' q =>
                  have hc_eq : c = v' := by simp [c, p, hp']
                  rw [hc_eq, Walk.support_cons, List.tail_cons]
                  exact Walk.start_mem_support q
              exact (List.nodup_append.mp hnod).2.2 c hc_mem_ru c hc_mem_tail rfl
          refine ⟨c, hc_child, ?_⟩
          have h1 : (hT₀.uniquePath root₀ u).append (hT₀.uniquePath u j) =
              hT₀.uniquePath root₀ j := hT₀.uniquePath_append_of_mem_support huj
          rw [IsTree.isAncestor_def, ← h1, Walk.mem_support_append_iff]
          exact Or.inr (p.getVert_mem_support 1)
      · rintro (rfl | ⟨c, hc, hcj⟩)
        · exact hT₀.isAncestor_refl root₀ j
        · exact hT₀.isAncestor_trans hc.isAncestor hcj
    have hsec_card : (sec u).card = 1 + ∑ w ∈ cs.toFinset, (sec w).card := by
      have hu_not : u ∉ cs.toFinset.biUnion sec := by
        simp only [Finset.mem_biUnion, List.mem_toFinset, hcs_mem, sec, Finset.mem_filter,
          Finset.mem_univ, true_and, not_exists]
        rintro w ⟨hc, hanc⟩
        exact hc.ne (hT₀.isAncestor_antisymm hc.isAncestor hanc)
      have hdisj : Set.PairwiseDisjoint (cs.toFinset : Set (Fin n)) sec := by
        intro w₁ hw₁ w₂ hw₂ hne
        have hc₁ : hT₀.IsChild root₀ u w₁ := (hcs_mem w₁).mp (List.mem_toFinset.mp hw₁)
        have hc₂ : hT₀.IsChild root₀ u w₂ := (hcs_mem w₂).mp (List.mem_toFinset.mp hw₂)
        change Disjoint (sec w₁) (sec w₂)
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        have hd := hT₀.disjoint_sector_of_isChild_ne hc₁ hc₂ hne
        exact Set.disjoint_left.mp hd
          ((Finset.mem_filter.mp hj₁).2) ((Finset.mem_filter.mp hj₂).2)
      rw [hsec_eq, Finset.card_insert_of_notMem hu_not, Finset.card_biUnion hdisj]
      omega
    have hadj_len : (adj u).length ≤ n := by
      have hcard : (adj u).toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup (hadj_nodup u), Fintype.card_fin] at hcard
      exact hcard
    have hcs_def : (adj u).filter (fun w ↦ some w ≠ parent) = cs := rfl
    simp only [buildNiceSubtreeM, hcs_def, addTime_time]
    cases hcs_eq : cs with
    | nil =>
      change (adj u).length + 1 + (n + 1 + _) + (2 * n + 3) ≤ (4 * n + 5) * (sec u).card
      have hsec1 : (sec u).card = 1 := by simp [hsec_card, hcs_eq]
      rw [hsec1, mul_one]
      cases finsetToList σ (bag u) <;> simp only [timeM_pure_time] <;> omega
    | cons c rest =>
      have hchild_time : ∀ w ∈ cs,
          (buildNiceSubtreeM σ adj bag fuel w (some u)).time + (2 * n + 3) ≤
            (4 * n + 5) * (sec w).card := by
        intro w hw
        have hcw : hT₀.IsChild root₀ u w := (hcs_mem w).mp hw
        have hw_card_lt : (sec w).card < (sec u).card := by
          have hle : (sec w).card ≤ ∑ x ∈ cs.toFinset, (sec x).card :=
            Finset.single_le_sum (f := fun x ↦ (sec x).card) (fun _ _ ↦ Nat.zero_le _)
              (List.mem_toFinset.mpr hw)
          omega
        have hsec_le : (sec u).card ≤ fuel + 1 := hfuel
        refine buildNiceSubtreeM_time_le σ hT₀ hadj_nodup hadj_mem root₀ fuel w (some u)
          (fun p ↦ ?_) (by change (sec w).card ≤ fuel; omega)
        rw [Option.some.injEq]
        exact ⟨fun h ↦ h ▸ hcw, fun hpw ↦ hcw.unique_parent hpw⟩
      have hsum_list : ∀ l : List (Fin n), l.Nodup → (∀ w ∈ l, w ∈ cs) →
          (l.map fun w ↦ (buildNiceSubtreeM σ adj bag fuel w (some u)).time + (2 * n + 2) + 1).sum
            ≤ ∑ w ∈ l.toFinset, (4 * n + 5) * (sec w).card := by
        intro l hnod hsub
        induction l with
        | nil => simp
        | cons a as ihl =>
          obtain ⟨ha_not, hnod'⟩ := List.nodup_cons.mp hnod
          have ha := hchild_time a (hsub a (List.mem_cons_self ..))
          have hrest := ihl hnod' (fun w hw ↦ hsub w (List.mem_cons_of_mem _ hw))
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha_not)]
          simp only [List.map_cons, List.sum_cons]
          omega
      have hnod_cr : (c :: rest).Nodup := hcs_eq ▸ hcs_nodup
      have hsum_all := hsum_list (c :: rest) hnod_cr (fun _ hw ↦ hcs_eq ▸ hw)
      have hsum_eq : ∑ w ∈ (c :: rest).toFinset, (4 * n + 5) * (sec w).card =
          (4 * n + 5) * ∑ w ∈ cs.toFinset, (sec w).card := by
        rw [hcs_eq, ← Finset.mul_sum]
      simp only [List.map_cons, List.sum_cons, hsum_eq] at hsum_all
      have hmap : (mapMTime rest (fun w ↦
            TimeM.bind (buildNiceSubtreeM σ adj bag fuel w (some u)) fun sub ↦
              addTime (2 * n + 2) (TimeM.pure (transitionBag σ (bag w) (bag u) sub)))).time =
          (rest.map fun w ↦
            (buildNiceSubtreeM σ adj bag fuel w (some u)).time + (2 * n + 2) + 1).sum := by
        simp [mapM_time_time]
      change (adj u).length + 1 +
          (((buildNiceSubtreeM σ adj bag fuel c (some u)).time + (2 * n + 2 + 0)) +
            ((mapMTime rest _).time + 0)) + (2 * n + 3) ≤ (4 * n + 5) * (sec u).card
      rw [hmap, hsec_card, mul_add, mul_one]
      omega

/-- Build a nice clique tree rooted at `{r}` from precomputed `(peoAdj, peoBag)` in `O(n^2)`
ticks. -/
@[expose, nolint defsWithUnderscore]
def buildNiceCliqueTreeAtM {n : ℕ} (σ : Fin n ≃ V) (adj : Fin n → List (Fin n))
    (bag : Fin n → Finset V) (r : V) : TimeM ℕ (NiceCliqueTree V) :=
  let root₀ := σ.symm r
  TimeM.bind (buildNiceSubtreeM σ adj bag n root₀ none) fun t0 ↦
    addTime (n + 1) (TimeM.pure (forgetList (finsetToList σ ((bag root₀).erase r)) t0))

theorem buildNiceCliqueTreeAtM_spec [Fintype V] {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {σ : Fin n ≃ V} (hpeo : G.IsPerfectElimination σ) (r : V) :
    (buildNiceCliqueTreeAtM σ (peoAdj G σ) (peoBag G σ) r).ret = niceCliqueTreeOfPEO G σ r ∧
      (buildNiceCliqueTreeAtM σ (peoAdj G σ) (peoBag G σ) r).time ≤ 11 * (n ^ 2 + 1) := by
  constructor
  · simp [buildNiceCliqueTreeAtM, niceCliqueTreeOfPEO_eq, buildNiceSubtreeM_ret]
  · have hn : 0 < n := Fin.pos (σ.symm r)
    have hT₀ := peoTree_isTree hconn hpeo hn
    let root₀ := σ.symm r
    have hadj_mem : ∀ u w, w ∈ peoAdj G σ u ↔ (peoTree G σ).Adj u w :=
      mem_peoAdj_iff G σ
    classical
    have hsec_root : (Finset.univ.filter fun j : Fin n ↦ hT₀.IsAncestor root₀ root₀ j) =
        Finset.univ := by ext j; simp
    have hsub := buildNiceSubtreeM_time_le σ hT₀ (adj := peoAdj G σ) (bag := peoBag G σ)
      (fun _ ↦ (List.nodup_finRange n).filter _) hadj_mem root₀ n root₀ none
      (fun w ↦ ⟨fun h ↦ (Option.some_ne_none w h.symm).elim,
        fun h ↦ (IsTree.IsChild.ne_root h rfl).elim⟩)
      (by rw [hsec_root, Finset.card_univ, Fintype.card_fin])
    rw [hsec_root, Finset.card_univ, Fintype.card_fin] at hsub
    dsimp only [root₀] at hsub
    simp only [buildNiceCliqueTreeAtM, timeM_bind_time, addTime_time, timeM_pure_time]
    have hsq : n ≤ n ^ 2 := by
      calc n = n * 1 := by ring
        _ ≤ n * n := Nat.mul_le_mul_left n hn
        _ = n ^ 2 := by ring
    have hmul : (4 * n + 5) * n = 4 * n ^ 2 + 5 * n := by ring
    omega

end BuildNiceTreeM

end Papers.arxiv_2303_10646
