module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Ioan Todinca,
   "On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model",
   arXiv:2304.02360, https://arxiv.org/abs/2304.02360. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02360.LowerBoundUnique
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Congestion Lower Bound and `color-BFS` Detection Upper Bound on `baseLowerGraph`

This module proves the deterministic 1-Lipschitz distance-potential congestion bound at `u_{k - 3}`
(`baseLowerGraph_receivedIds_ge`) and derives the unconditional upper bound on the probability that
thresholded `color-BFS` detects any `2k`-cycle from `s^p` (`baseLowerGraph_detect_prob_le_s`) or
`w_{k - 4}^q` (`baseLowerGraph_detect_prob_le_wLast`).

## Main definitions

* `Papers.arxiv_2304_02360.distPot`: 1-Lipschitz distance potential from `W` in `baseLowerGraph`.

## Main results

* `Papers.arxiv_2304_02360.baseLowerGraph_receivedIds_ge`: deterministic congestion lower bound.
* `Papers.arxiv_2304_02360.baseLowerGraph_detect_prob_le_s`: detection upper bound from `s^p`.
* `Papers.arxiv_2304_02360.baseLowerGraph_detect_prob_le_wLast`: symmetric bound from `w_{k-4}^q`.
-/

namespace Papers.arxiv_2304_02360

open Cslib.Probability

public section

section CongestionBound

/-- 1-Lipschitz distance-potential from `W = {u_0} ∪ {w_0^{p,q} | E p q}` in `baseLowerGraph`:
every vertex `wMid e j` with `e.1.1 ≠ p` has potential `j + 2 > j`, so no identifier from `W`
can reach it by layer `j`. -/
def distPot (k : ℕ) {Idx : Type} [DecidableEq Idx] {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (p : Idx) : LowerV k Idx E L → ℕ
  | .u j => min j.val (2 * k - j.val)
  | .s _ => 1
  | .wLast q => if E p q then k - 4 else k - 2
  | .wMid e j => if e.1.1 = p then j.val else j.val + 2
  | .v0 e _ => if e.1.1 = p then 1 else 3
  | .vLast e _ => if e.1.1 = p then k - 4 else k - 2

private lemma distPot_lip {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [DecidableEq Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ} (p : Idx)
    {x y : LowerV k Idx E L} (h : (baseLowerGraph k hk Idx E L).Adj x y) :
    distPot k p y ≤ distPot k p x + 1 := by
  have hhalf : ∀ a b : LowerV k Idx E L, baseLowerAdjHalf k hk a b →
      distPot k p b ≤ distPot k p a + 1 ∧ distPot k p a ≤ distPot k p b + 1 := by
    intro a b hab
    match a, b, hab with
    | .u j₁, .u j₂, hab =>
      have h1 := j₁.isLt; have h2 := j₂.isLt
      rw [baseLowerAdjHalf_u_u, SimpleGraph.cycleGraph_adj'] at hab
      rcases hab with hsub | hsub
      · rw [Fin.val_sub] at hsub
        dsimp only [distPot]
        by_cases hle : j₂.val ≤ j₁.val
        · rw [show 2 * k - j₂.val + j₁.val = 2 * k + (j₁.val - j₂.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hsub
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hsub
          omega
      · rw [Fin.val_sub] at hsub
        dsimp only [distPot]
        by_cases hle : j₁.val ≤ j₂.val
        · rw [show 2 * k - j₁.val + j₂.val = 2 * k + (j₂.val - j₁.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hsub
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hsub
          omega
    | .u j, .s _, hj0 =>
      rw [baseLowerAdjHalf_u_s] at hj0
      dsimp only [distPot]; omega
    | .u j, .wLast _, hj3 =>
      rw [baseLowerAdjHalf_u_wLast] at hj3
      dsimp only [distPot]; split_ifs <;> omega
    | .s p', .wMid e j, ⟨hp', hj0⟩ =>
      dsimp only [distPot]; split_ifs <;> omega
    | .wMid e₁ j₁, .wMid e₂ j₂, ⟨he, hstep⟩ =>
      subst he
      dsimp only [distPot]; split_ifs <;> omega
    | .wMid e j, .wLast q, ⟨hq, hj5⟩ =>
      subst hq
      dsimp only [distPot]
      by_cases hep : e.1.1 = p
      · have hEpq : E p e.1.2 := hep ▸ e.2
        simp only [hep, hEpq, ↓reduceIte]; omega
      · simp only [hep, ↓reduceIte]; split_ifs <;> omega
    | .wMid e₁ j, .v0 e₂ r, ⟨he, hj0⟩ =>
      subst he
      dsimp only [distPot]; split_ifs <;> omega
    | .wMid e₁ j, .vLast e₂ r, ⟨he, hj5⟩ =>
      subst he
      dsimp only [distPot]; split_ifs <;> omega
  rcases (baseLowerGraph_adj_iff).mp h with h | h
  · exact (hhalf x y h).1
  · exact (hhalf y x h).2

private lemma distPot_le_of_mem_receivedIdsLayer {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Fintype Idx]
    [DecidableEq Idx] {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    [DecidableRel (baseLowerGraph k hk Idx E L).Adj]
    {p : Idx} {W : Finset (LowerV k Idx E L)}
    (hW0 : ∀ w ∈ W, distPot k p w = 0)
    (layer : LowerV k Idx E L → Option ℕ) (T : ℕ → ℕ)
    {m : ℕ} {x w : LowerV k Idx E L}
    (hw : w ∈ receivedIdsLayer (baseLowerGraph k hk Idx E L) W layer T m x) :
    distPot k p x ≤ m := by
  obtain ⟨c, hc0, hcm, hwW, _, hstep, _⟩ := exists_nonAborted_chain_of_mem_receivedIdsLayer hw
  have hind : ∀ (r : ℕ) (hr : r ≤ m), distPot k p (c ⟨r, by omega⟩) ≤ r := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : c ⟨0, by omega⟩ = w := hc0
      rw [h0, hW0 w hwW]
    | succ r ih =>
      intro hr
      exact (distPot_lip p (hstep r (by omega))).trans (Nat.add_le_add_right (ih (by omega)) 1)
  have := hind m le_rfl
  rwa [hcm] at this

/-- Deterministic congestion lower bound at `u_{k - 3}` in `baseLowerGraph`:
if `W` is a subset of neighbors of `s^p` containing every `wMid e 0` (`e.1.1 = p`), `1 ≤ T j` for
all `j < k - 3`, `layer` is any layer map (either `leftLayer k` or `rightLayer k`) assigning
`some (k - 3)` to `u_{k - 3}`, then every outgoing edge `e = (p, q)` whose path
`(wMid e 0, …, wMid e (k - 5), wLast q)` has `layer`-values `(0, …, k - 4)` contributes its
distinct identifier `wMid e 0` to `receivedIdsLayer G W layer T (k - 3) (u_{k - 3})`. -/
theorem baseLowerGraph_receivedIds_ge {k : ℕ} (hk : 6 ≤ k) {Idx : Type} [Fintype Idx]
    [DecidableEq Idx] {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    [DecidableRel (baseLowerGraph k hk Idx E L).Adj]
    {p : Idx} {W : Finset (LowerV k Idx E L)}
    (hWs : W ⊆ (baseLowerGraph k hk Idx E L).neighborFinset (.s p))
    (hW_wMid : ∀ e : {pq : Idx × Idx // E pq.1 pq.2}, e.1.1 = p → LowerV.wMid e ⟨0, by omega⟩ ∈ W)
    {layer : LowerV k Idx E L → Option ℕ} {T : ℕ → ℕ}
    (hT : ∀ j < k - 3, 1 ≤ T j)
    (hu3 : layer (.u ⟨k - 3, by omega⟩) = some (k - 3)) :
    ((Finset.univ.filter fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦
        e.1.1 = p ∧
        (∀ j : Fin (k - 4), layer (.wMid e j) = some j.val) ∧
        layer (.wLast e.1.2) = some (k - 4)).card) ≤
      (receivedIdsLayer (baseLowerGraph k hk Idx E L) W layer T (k - 3)
        (.u ⟨k - 3, by omega⟩)).card := by
  classical
  let G := baseLowerGraph k hk Idx E L
  have hW0 : ∀ w ∈ W, distPot k p w = 0 := fun w hw ↦ by
    have hadj := (baseLowerGraph_adj_iff).mp ((G.mem_neighborFinset _ _).mp (hWs hw))
    cases w with
    | u j =>
      rcases hadj with h | h
      · exact h.elim
      · have hj0 : j.val = 0 := h; simp [distPot, hj0]
    | wMid e j =>
      rcases hadj with ⟨rfl, hj0⟩ | h
      · simp [distPot, hj0]
      · exact h.elim
    | _ => rcases hadj with h | h <;> exact h.elim
  let GoodE := Finset.univ.filter fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦
    e.1.1 = p ∧
    (∀ j : Fin (k - 4), layer (.wMid e j) = some j.val) ∧
    layer (.wLast e.1.2) = some (k - 4)
  have hmem : ∀ e ∈ GoodE, LowerV.wMid e ⟨0, by omega⟩ ∈
      receivedIdsLayer G W layer T (k - 3) (.u ⟨k - 3, by omega⟩) := by
    intro e he
    obtain ⟨hep, hcolMid, hcolLast⟩ := (Finset.mem_filter.mp he).2
    -- Prove by induction on `j < k - 4` that `receivedIdsLayer ... j (wMid e j) ⊆ {wMid e 0}`
    -- and contains `wMid e 0`.
    have hmid_sub : ∀ (j : ℕ) (hj : j < k - 4),
        receivedIdsLayer G W layer T j (.wMid e ⟨j, hj⟩) ⊆ {.wMid e ⟨0, by omega⟩} := by
      intro j
      induction j with
      | zero =>
        intro _ w hw
        rw [receivedIdsLayer_zero] at hw
        split_ifs at hw
        · exact hw
        · exact absurd hw (Finset.notMem_empty _)
      | succ j ih =>
        intro hj w hw
        rw [receivedIdsLayer_succ] at hw
        split_ifs at hw with hlay
        · obtain ⟨u, hu_mem, hu_fwd⟩ := Finset.mem_biUnion.mp hw
          obtain ⟨hadj, hu_col⟩ := Finset.mem_filter.mp hu_mem
          have hu_rec : w ∈ receivedIdsLayer G W layer T j u :=
            forwardedIdsLayer_subset_receivedIdsLayer G W layer T j u hu_fwd
          have hadj' := (baseLowerGraph_adj_iff).mp ((G.mem_neighborFinset _ _).mp hadj)
          cases u with
          | wMid e' j' =>
            rcases hadj' with ⟨rfl, hstep⟩ | ⟨rfl, hstep⟩
            · have hcol' := hcolMid j'
              rw [hcol'] at hu_col
              have := Option.some.inj hu_col
              dsimp only at hstep; omega
            · have hj' : j' = ⟨j, by omega⟩ := Fin.ext (by dsimp only at hstep ⊢; omega)
              rw [hj'] at hu_rec
              exact ih (by omega) hu_rec
          | wLast q =>
            rcases hadj' with ⟨rfl, _⟩ | h
            · rw [hcolLast] at hu_col
              have := Option.some.inj hu_col; omega
            · exact h.elim
          | vLast e' r =>
            have hpot := distPot_le_of_mem_receivedIdsLayer hW0 layer T hu_rec
            dsimp only [distPot] at hpot
            split_ifs at hpot <;> omega
          | v0 e' r =>
            rcases hadj' with ⟨_, h0⟩ | h
            · dsimp only at h0; omega
            · exact h.elim
          | s _ =>
            rcases hadj' with h | ⟨_, h0⟩
            · exact h.elim
            · dsimp only at h0; omega
          | u _ => rcases hadj' with h | h <;> exact h.elim
        · simp at hw
    -- Similarly `receivedIdsLayer ... (k - 4) (wLast e.1.2) ⊆ {wMid e 0}`.
    have hlast_sub :
        receivedIdsLayer G W layer T (k - 4) (.wLast e.1.2) ⊆ {.wMid e ⟨0, by omega⟩} := by
      intro w hw
      have hk4 : k - 4 = (k - 5) + 1 := by omega
      rw [hk4, receivedIdsLayer_succ] at hw
      split_ifs at hw with hlay
      · obtain ⟨u, hu_mem, hu_fwd⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨hadj, hu_col⟩ := Finset.mem_filter.mp hu_mem
        have hu_rec : w ∈ receivedIdsLayer G W layer T (k - 5) u :=
          forwardedIdsLayer_subset_receivedIdsLayer G W layer T (k - 5) u hu_fwd
        have hadj' := (baseLowerGraph_adj_iff).mp ((G.mem_neighborFinset _ _).mp hadj)
        cases u with
        | wMid e' j' =>
          rcases hadj' with h | ⟨hq, hj5⟩
          · exact h.elim
          · by_cases hep' : e'.1.1 = p
            · have he_eq : e' = e := Subtype.ext (Prod.ext (hep'.trans hep.symm) hq)
              have hj' : j' = ⟨k - 5, by omega⟩ := Fin.ext hj5
              rw [he_eq, hj'] at hu_rec
              exact hmid_sub (k - 5) (by omega) hu_rec
            · have hpot := distPot_le_of_mem_receivedIdsLayer hW0 layer T hu_rec
              dsimp only [distPot] at hpot
              simp only [hep', ↓reduceIte] at hpot
              omega
        | u j =>
          rcases hadj' with h | hj3
          · exact h.elim
          · have hj : j = ⟨k - 3, by omega⟩ := Fin.ext hj3
            rw [hj] at hu_col
            rw [hu3] at hu_col
            have := Option.some.inj hu_col; omega
        | _ => rcases hadj' with h | h <;> exact h.elim
      · simp at hw
    -- Build the non-aborted chain `c : Fin ((k - 3) + 1) → LowerV` from `wMid e 0` to `u (k - 3)`.
    let c : Fin ((k - 3) + 1) → LowerV k Idx E L := fun j ↦
      if hj : j.val < k - 4 then .wMid e ⟨j.val, hj⟩
      else if j.val = k - 4 then .wLast e.1.2
      else .u ⟨k - 3, by omega⟩
    have hc0 : c 0 = .wMid e ⟨0, by omega⟩ := by
      dsimp only [c]; simp [show (0 : ℕ) < k - 4 by omega]
    have hclast : c ⟨k - 3, by omega⟩ = .u ⟨k - 3, by omega⟩ := by
      dsimp only [c]; split_ifs <;> first | rfl | omega
    rw [← hc0, ← hclast]
    refine mem_receivedIdsLayer_of_nonAborted_chain c (by rw [hc0]; exact hW_wMid e hep) ?_ ?_ ?_
    · intro j
      dsimp only [c]
      split_ifs with h1 h2
      · exact hcolMid ⟨j.val, h1⟩
      · rw [h2]; exact hcolLast
      · have hj3 : j.val = k - 3 := by omega
        rw [hj3]; exact hu3
    · intro j hj
      dsimp only [c]
      split_ifs <;> first
        | omega
        | exact (baseLowerGraph_adj_iff).mpr (Or.inl ⟨rfl, rfl⟩)
        | exact (baseLowerGraph_adj_iff).mpr (Or.inl ⟨rfl, by dsimp only; omega⟩)
        | exact (baseLowerGraph_adj_iff).mpr (Or.inr rfl)
    · intro j hj
      dsimp only [c]
      split_ifs with h1 h2
      · exact ((Finset.card_le_card (hmid_sub j h1)).trans (by simp)).trans (hT j hj)
      · rw [h2]
        exact ((Finset.card_le_card hlast_sub).trans (by simp)).trans (hT (k - 4) (by omega))
      · omega
  have hsub : GoodE.image (fun e ↦ LowerV.wMid e ⟨0, by omega⟩) ⊆
      receivedIdsLayer G W layer T (k - 3) (.u ⟨k - 3, by omega⟩) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact hmem e he
  have hinj : Function.Injective (fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦
      LowerV.wMid (k := k) (Idx := Idx) (E := E) (L := L) e ⟨0, by omega⟩) := fun _ _ h ↦ by
    injection h
  calc GoodE.card = (GoodE.image (fun e ↦ LowerV.wMid e ⟨0, by omega⟩)).card :=
        (Finset.card_image_of_injective GoodE hinj).symm
    _ ≤ (receivedIdsLayer G W layer T (k - 3) (.u ⟨k - 3, by omega⟩)).card :=
        Finset.card_le_card hsub

/-- **Unconditional `color-BFS` detection upper bound from `s^p`** in `baseLowerGraph`:
for any threshold schedule `T : ℕ → ℕ`, if `s^p` has `D ≥ 1` outgoing edges in `E` and
`thresh < L + 2`, then under a uniform `2k`-coloring, the probability that
`color-BFS(k, heavyNeighbors s^p)` with thresholds `T` detects any `2k`-cycle is at most
`2 * (T (k - 3) + 1) * D ^ (T (k - 3)) * (1 - (2k)^{-(k - 3)}) ^ D`. -/
theorem baseLowerGraph_detect_prob_le_s {k : ℕ} {hk : 6 ≤ k} [NeZero (2 * k)]
    {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (hC4 : k = 6 → ∀ p₁ p₂ q₁ q₂ : Idx, p₁ ≠ p₂ → q₁ ≠ q₂ →
      E p₁ q₁ → E p₁ q₂ → E p₂ q₁ → ¬ E p₂ q₂)
    [DecidableRel (baseLowerGraph k hk Idx E L).Adj]
    {p : Idx} {D : ℕ} (hD : 1 ≤ D)
    (hdeg : (Finset.univ.filter fun q : Idx ↦ E p q).card = D)
    {thresh : ℝ} (hthresh : thresh < (L + 2 : ℝ)) (T : ℕ → ℕ) :
    ((PMF.uniformOfFintype (LowerV k Idx E L → Fin (2 * k))).toOuterMeasure
        {col | colorBFSDetects (baseLowerGraph k hk Idx E L) k
          (heavyNeighbors (baseLowerGraph k hk Idx E L) thresh (.s p))
          (liftColor col) T}).toReal ≤
      2 * ((T (k - 3) + 1 : ℝ) * (D : ℝ) ^ (T (k - 3)) *
        (1 - ((2 * k : ℝ)⁻¹) ^ (k - 3)) ^ D) := by
  classical
  have h1val : (1 : Fin (2 * k)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hfin_add1 : ∀ (a : ℕ) (ha : a + 1 < 2 * k),
      (⟨a, by omega⟩ : Fin (2 * k)) + 1 = ⟨a + 1, ha⟩ := by
    intro a ha; ext; rw [Fin.val_add, h1val]; exact Nat.mod_eq_of_lt ha
  have hfin_sub1 : ∀ (a : ℕ) (ha1 : 1 ≤ a) (ha : a < 2 * k),
      (⟨a, ha⟩ : Fin (2 * k)) - 1 = ⟨a - 1, by omega⟩ := by
    intro a ha1 ha; ext; rw [Fin.val_sub, h1val]; dsimp only
    rw [show 2 * k - 1 + a = 2 * k + (a - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  let G := baseLowerGraph k hk Idx E L
  let W := heavyNeighbors G thresh (.s p)
  have hWs : W ⊆ G.neighborFinset (.s p) := fun x hx ↦
    (G.mem_neighborFinset _ _).mpr ((mem_heavyNeighbors_iff).mp hx).1
  have hW_wMid : ∀ e : {pq : Idx × Idx // E pq.1 pq.2}, e.1.1 = p →
      LowerV.wMid e ⟨0, by omega⟩ ∈ W := by
    intro e hep
    refine (mem_heavyNeighbors_iff).mpr ⟨(baseLowerGraph_adj_iff).mpr (Or.inl ⟨hep, rfl⟩), ?_⟩
    rw [isHeavy_iff, baseLowerGraph_deg_wMid_zero]
    exact_mod_cast hthresh
  -- Enumerate the `D` outgoing edges from `p`.
  let Qp : Finset Idx := Finset.univ.filter fun q ↦ E p q
  have hQp_card : Qp.card = D := hdeg
  let eqQ : Fin D ≃ {q : Idx // q ∈ Qp} :=
    (Fintype.equivFinOfCardEq (by simp [hQp_card])).symm
  let edgeOf (a : Fin D) : {pq : Idx × Idx // E pq.1 pq.2} :=
    ⟨(p, (eqQ a).1), (Finset.mem_filter.mp (eqQ a).2).2⟩
  let P (a : Fin D) : Finset (LowerV k Idx E L) :=
    insert (.wLast (eqQ a).1) (Finset.univ.image fun j : Fin (k - 4) ↦ LowerV.wMid (edgeOf a) j)
  have hP_disj : Pairwise fun a b ↦ Disjoint (P a) (P b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have hqne : (eqQ a).1 ≠ (eqQ b).1 := fun h ↦ hab (eqQ.injective (Subtype.ext h))
    simp only [P, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hxa hxb
    rcases hxa with rfl | ⟨j₁, rfl⟩ <;> rcases hxb with h | ⟨j₂, h⟩
    · injection h with h'; exact hqne h'
    · cases h
    · cases h
    · injection h with he _
      have := congrArg (fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦ e.1.2) he
      exact hqne this.symm
  have hP_card : ∀ a : Fin D, (P a).card = k - 3 := fun a ↦ by
    dsimp only [P]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
      Finset.card_univ, Fintype.card_fin]
    omega
  let targetL : LowerV k Idx E L → Fin (2 * k)
    | .wMid _ j => ⟨j.val, by omega⟩
    | .wLast _ => ⟨k - 4, by omega⟩
    | _ => ⟨0, by omega⟩
  let targetR : LowerV k Idx E L → Fin (2 * k)
    | .wMid _ j =>
        if h : j.val = 0 then ⟨0, by omega⟩ else ⟨2 * k - j.val, by have := j.isLt; omega⟩
    | .wLast _ => ⟨2 * k - (k - 4), by omega⟩
    | _ => ⟨0, by omega⟩
  -- Key inclusion: if `colorBFSDetects G k W (liftColor col) T`, then either
  -- `hitCount P targetL col ≤ T (k - 3)` or `hitCount P targetR col ≤ T (k - 3)`.
  have hsub_event : ∀ col : LowerV k Idx E L → Fin (2 * k),
      colorBFSDetects G k W (liftColor col) T →
      hitCount P targetL col ≤ T (k - 3) ∨ hitCount P targetR col ≤ T (k - 3) := by
    intro col hdet
    obtain ⟨vk, w₀, hmem⟩ := hdet
    obtain ⟨hL, hR⟩ := Finset.mem_inter.mp hmem
    obtain ⟨cL, hcL0, hcLk, hw₀W, hcL_col, hcL_adj, hcL_no⟩ :=
      exists_nonAborted_chain_of_mem_receivedIdsLayer hL
    obtain ⟨cR, hcR0, hcRk, _, hcR_col, hcR_adj, hcR_no⟩ :=
      exists_nonAborted_chain_of_mem_receivedIdsLayer hR
    -- Construct the `2k`-cycle detected by `(cL, cR)`.
    have hT_ge1 : ∀ j < k - 3, 1 ≤ T j := fun j hj ↦ by
      have hno := (hcL_no j (by omega)).1
      have hpos : 0 < (receivedIdsLayer G W (leftLayer k (liftColor col)) T j
          (cL ⟨j, by omega⟩)).card := by
        have hmem_j := forwardedIdsLayer_subset_receivedIdsLayer G W (leftLayer k (liftColor col))
          T j (cL ⟨j, by omega⟩) (hcL_no j (by omega)).2
        exact Finset.card_pos.mpr ⟨w₀, hmem_j⟩
      omega
    -- Glue `cL` and `cR` into a `2k`-cycle `f` with `f 0 = w₀` and `f i = cL i` (`i ≤ k`).
    let fv : Fin (2 * k) → LowerV k Idx E L := fun i ↦
      if h : i.val ≤ k then cL ⟨i.val, by omega⟩ else cR ⟨2 * k - i.val, by omega⟩
    have hfv_col : ∀ i : Fin (2 * k), col (fv i) = i := fun i ↦ by
      dsimp only [fv]
      split_ifs with h
      · have hl := hcL_col ⟨i.val, by omega⟩
        obtain ⟨j, hj, hval⟩ := (leftLayer_eq_some_iff (by omega)).mp hl
        rw [liftColor_apply] at hj
        exact Option.some.inj hj |>.trans (Fin.ext hval)
      · have hr := hcR_col ⟨2 * k - i.val, by omega⟩
        have hpos : 0 < 2 * k - i.val := by omega
        have hle : 2 * k - i.val ≤ k := by omega
        have hj := (rightLayer_eq_some_of_pos hpos hle).mp hr
        rw [liftColor_apply] at hj
        have hval : 2 * k - (2 * k - i.val) = i.val := by omega
        exact Option.some.inj hj |>.trans (Fin.ext hval)
    have hfv_inj : Function.Injective fv := fun a b hab ↦ by
      have := congrArg col hab; rwa [hfv_col a, hfv_col b] at this
    have hfv_adj : ∀ r : Fin (2 * k),
        G.Adj (fv r) (fv ⟨(r.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
      intro r
      have hrlt := r.isLt
      by_cases hrk : r.val < k
      · have hmod : (r.val + 1) % (2 * k) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [fv]
        simp only [show r.val ≤ k by omega, hmod, show r.val + 1 ≤ k by omega, ↓reduceDIte]
        exact hcL_adj r.val hrk
      · by_cases hreq : r.val = k
        · have hmod : (r.val + 1) % (2 * k) = k + 1 := by
            rw [hreq]; exact Nat.mod_eq_of_lt (by omega)
          dsimp only [fv]
          simp only [show r.val ≤ k by omega, hmod, show ¬ (k + 1 ≤ k) by omega, ↓reduceDIte]
          have h1 : cL ⟨r.val, by omega⟩ = cR ⟨k, by omega⟩ := by
            have : (⟨r.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hreq
            rw [this, hcLk, hcRk]
          rw [h1]
          have hstep := hcR_adj (k - 1) (by omega)
          have ha : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hb : (⟨2 * k - (k + 1), by omega⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [ha] at hstep; rw [hb]; exact hstep.symm
        · by_cases hlast : r.val = 2 * k - 1
          · have hmod : (r.val + 1) % (2 * k) = 0 := by
              have : r.val + 1 = 2 * k := by omega
              rw [this, Nat.mod_self]
            dsimp only [fv]
            simp only [show ¬ (r.val ≤ k) by omega, hmod, show (0 : ℕ) ≤ k by omega, ↓reduceDIte]
            have h1 : cL ⟨0, by omega⟩ = cR ⟨0, by omega⟩ := by
              have : cL 0 = w₀ := hcL0
              have : cR 0 = w₀ := hcR0
              exact hcL0.trans hcR0.symm
            rw [h1]
            have hstep := hcR_adj 0 (by omega)
            have ha : (⟨2 * k - r.val, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [ha]; exact hstep.symm
          · have hmod : (r.val + 1) % (2 * k) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
            dsimp only [fv]
            simp only [show ¬ (r.val ≤ k) by omega, hmod, show ¬ (r.val + 1 ≤ k) by omega,
              ↓reduceDIte]
            have hstep := hcR_adj (2 * k - (r.val + 1)) (by omega)
            have ha : (⟨2 * k - (r.val + 1) + 1, by omega⟩ : Fin (k + 1)) =
                ⟨2 * k - r.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [ha] at hstep; exact hstep.symm
    let fc := cycleCopyOfFn (by omega) fv hfv_inj hfv_adj
    have hrange := baseLowerGraph_unique_cycle hC4 fc
    -- Since `fv 0 = w₀ ∈ W ⊆ N(s^p)` and `w₀ ∈ Set.range fc = Set.range baseLowerCycle`,
    -- we MUST have `w₀ = u 0`!
    have hw0_in : w₀ ∈ Set.range (baseLowerCycle k hk Idx E L) := by
      rw [← hrange]
      exact ⟨⟨0, by omega⟩, by simp [fc, cycleCopyOfFn_apply, fv, hcL0]⟩
    obtain ⟨j0, hj0⟩ := hw0_in
    rw [baseLowerCycle_apply] at hj0
    have hadj_sw0 := (baseLowerGraph_adj_iff).mp (hj0 ▸ (G.mem_neighborFinset _ _).mp (hWs hw₀W))
    have hj0_eq : j0 = ⟨0, by omega⟩ := by
      rcases hadj_sw0 with h | h
      · exact h.elim
      · exact Fin.ext h
    have hw0_u0 : fv ⟨0, by omega⟩ = .u ⟨0, by omega⟩ := by
      have : fv ⟨0, by omega⟩ = w₀ := by simp [fv, hcL0]
      rw [this, ← hj0, hj0_eq]
    -- Since `fc` is a `2k`-cycle with `range fc = range u` and `fc 0 = u 0`, either
    -- `fc 1 = u 1` (`fc (k - 3) = u (k - 3)`) or `fc 1 = u (2k - 1)` (`fc (k + 3) = u (k - 3)`).
    have hfv_u : ∀ i : Fin (2 * k), ∃ j : Fin (2 * k), fv i = .u j := fun i ↦ by
      have hm : fv i ∈ Set.range (baseLowerCycle k hk Idx E L) := by
        rw [← hrange]; exact ⟨i, by simp [fc, cycleCopyOfFn_apply]⟩
      obtain ⟨j, hj⟩ := hm
      exact ⟨j, by rw [← hj, baseLowerCycle_apply]⟩
    -- Extract the permutation `π : Fin (2 * k) → Fin (2 * k)` with `fv i = .u (π i)`.
    let π : Fin (2 * k) → Fin (2 * k) := fun i ↦ Classical.choose (hfv_u i)
    have hπ_eq : ∀ i, fv i = .u (π i) := fun i ↦ Classical.choose_spec (hfv_u i)
    have hπ_inj : Function.Injective π := fun a b hab ↦ hfv_inj (by rw [hπ_eq a, hπ_eq b, hab])
    have hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      have := (hπ_eq ⟨0, by omega⟩).symm.trans hw0_u0; injection this
    have hπ_step : ∀ i : Fin (2 * k),
        π (i + 1) = π i + 1 ∨ π (i + 1) = π i - 1 := fun i ↦ by
      have hadj : G.Adj (fc i) (fc (i + 1)) := fc.toHom.map_rel (by
        rw [SimpleGraph.cycleGraph_adj']; right; rw [add_sub_cancel_left, h1val] :
          (SimpleGraph.cycleGraph (2 * k)).Adj i (i + 1))
      dsimp only [fc] at hadj
      rw [cycleCopyOfFn_apply, cycleCopyOfFn_apply, hπ_eq i, hπ_eq (i + 1)] at hadj
      have hc : (SimpleGraph.cycleGraph (2 * k)).Adj (π i) (π (i + 1)) := by
        rcases (baseLowerGraph_adj_iff).mp hadj with h | h
        · exact h
        · exact h.symm
      rw [SimpleGraph.cycleGraph_adj'] at hc
      rcases hc with h | h
      · right
        have h1 : π i - π (i + 1) = 1 := Fin.ext (by rw [h1val]; exact h)
        calc π (i + 1) = π i - (π i - π (i + 1)) := by abel
          _ = π i - 1 := by rw [h1]
      · left
        have h1 : π (i + 1) - π i = 1 := Fin.ext (by rw [h1val]; exact h)
        calc π (i + 1) = π i + (π (i + 1) - π i) := by abel
          _ = π i + 1 := by rw [h1]
    rcases hπ_step ⟨0, by omega⟩ with hplus | hminus
    · -- Orientation 1: `π i = i` for all `i`, so `cL (k - 3) = u (k - 3)`.
      have hπ_id : ∀ (m : ℕ) (hm : m < 2 * k), π ⟨m, hm⟩ = ⟨m, hm⟩ := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
          intro hm
          cases m with
          | zero => exact hπ0
          | succ m' =>
            cases m' with
            | zero =>
              have h01 := hfin_add1 0 (by omega)
              rw [h01, hπ0, h01] at hplus; exact hplus
            | succ m'' =>
              have hprev : π ⟨m'' + 1, by omega⟩ = ⟨m'' + 1, by omega⟩ :=
                ih (m'' + 1) (by omega) (by omega)
              have hpp : π ⟨m'', by omega⟩ = ⟨m'', by omega⟩ := ih m'' (by omega) (by omega)
              have hstep := hπ_step ⟨m'' + 1, by omega⟩
              have hadd := hfin_add1 (m'' + 1) hm
              have hsub := hfin_sub1 (m'' + 1) (by omega) (by omega)
              rw [hadd, hprev, hadd, hsub] at hstep
              rcases hstep with h1 | h2
              · exact h1
              · exfalso
                have hinj := hπ_inj (h2.trans hpp.symm)
                have := congrArg Fin.val hinj; dsimp at this; omega
      have hcLk3 : cL ⟨k - 3, by omega⟩ = .u ⟨k - 3, by omega⟩ := by
        have hfv : fv ⟨k - 3, by omega⟩ = cL ⟨k - 3, by omega⟩ := by
          dsimp only [fv]; simp [show k - 3 ≤ k by omega]
        rw [← hfv, hπ_eq, hπ_id (k - 3) (by omega)]
      have hno_u3 : (receivedIdsLayer G W (leftLayer k (liftColor col)) T (k - 3)
          (.u ⟨k - 3, by omega⟩)).card ≤ T (k - 3) := by
        rw [← hcLk3]; exact (hcL_no (k - 3) (by omega)).1
      have hu3_lay : leftLayer k (liftColor col) (.u ⟨k - 3, by omega⟩) = some (k - 3) := by
        rw [← hcLk3]; exact hcL_col ⟨k - 3, by omega⟩
      have hload := baseLowerGraph_receivedIds_ge hk hWs hW_wMid hT_ge1 hu3_lay
      left
      have hhit_le : hitCount P targetL col ≤
          (Finset.univ.filter fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦
            e.1.1 = p ∧
            (∀ j : Fin (k - 4), leftLayer k (liftColor col) (.wMid e j) = some j.val) ∧
            leftLayer k (liftColor col) (.wLast e.1.2) = some (k - 4)).card := by
        rw [hitCount_eq]
        refine Finset.card_le_card_of_injOn edgeOf ?_ ?_
        · intro a ha
          have hall := (Finset.mem_filter.mp ha).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j ↦ ?_, ?_⟩
          · have hmem : LowerV.wMid (edgeOf a) j ∈ P a :=
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
            have hcolj := hall _ hmem
            exact (leftLayer_eq_some_iff (by omega)).mpr
              ⟨⟨j.val, by omega⟩, by rw [liftColor_apply, hcolj], rfl⟩
          · have hmem : LowerV.wLast (edgeOf a).1.2 ∈ P a := Finset.mem_insert_self _ _
            have hcolL := hall _ hmem
            exact (leftLayer_eq_some_iff (by omega)).mpr
              ⟨⟨k - 4, by omega⟩, by rw [liftColor_apply, hcolL], rfl⟩
        · intro a _ b _ hab
          have := congrArg (fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦ e.1.2) hab
          exact eqQ.injective (Subtype.ext this)
      exact hhit_le.trans (hload.trans hno_u3)
    · -- Orientation 2: `π i = -i` for all `i`, so `cR (k - 3) = u (k - 3)`.
      have hπ_neg : ∀ (m : ℕ) (hm : m < 2 * k), π ⟨m, hm⟩ = -⟨m, hm⟩ := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
          intro hm
          cases m with
          | zero =>
            rw [hπ0]; ext; simp
          | succ m' =>
            cases m' with
            | zero =>
              have h01 := hfin_add1 0 (by omega)
              have h0eq : (⟨0, by omega⟩ : Fin (2 * k)) = 0 := rfl
              have h1eq : (1 : Fin (2 * k)) = ⟨1, by omega⟩ := Fin.ext h1val
              rw [h01, hπ0, h0eq, zero_sub, h1eq] at hminus
              exact hminus
            | succ m'' =>
              have hprev : π ⟨m'' + 1, by omega⟩ = -⟨m'' + 1, by omega⟩ :=
                ih (m'' + 1) (by omega) (by omega)
              have hpp : π ⟨m'', by omega⟩ = -⟨m'', by omega⟩ := ih m'' (by omega) (by omega)
              have hstep := hπ_step ⟨m'' + 1, by omega⟩
              have hadd := hfin_add1 (m'' + 1) hm
              have h1eq : (-⟨m'' + 1, by omega⟩ : Fin (2 * k)) - 1 = -⟨m'' + 2, hm⟩ := by
                rw [← hadd]; abel
              have h2eq : (-⟨m'' + 1, by omega⟩ : Fin (2 * k)) + 1 = -⟨m'', by omega⟩ := by
                have hadd' := hfin_add1 m'' (by omega)
                rw [← hadd']; abel
              rw [hadd, hprev, h1eq, h2eq] at hstep
              rcases hstep with h1 | h2
              · exfalso
                have hinj := hπ_inj (h1.trans hpp.symm)
                have := congrArg Fin.val hinj; dsimp at this; omega
              · exact h2
      have hcRk3 : cR ⟨k - 3, by omega⟩ = .u ⟨k - 3, by omega⟩ := by
        have hfv : fv ⟨k + 3, by omega⟩ = cR ⟨k - 3, by omega⟩ := by
          dsimp only [fv]
          have hnot : ¬ (k + 3 ≤ k) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        rw [← hfv, hπ_eq, hπ_neg (k + 3) (by omega)]
        congr 1; ext
        rw [Fin.val_neg]
        have hne : (⟨k + 3, by omega⟩ : Fin (2 * k)) ≠ 0 := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        simp only [hne, ↓reduceIte]
        omega
      have hno_u3 : (receivedIdsLayer G W (rightLayer k (liftColor col)) T (k - 3)
          (.u ⟨k - 3, by omega⟩)).card ≤ T (k - 3) := by
        rw [← hcRk3]; exact (hcR_no (k - 3) (by omega)).1
      have hu3_lay : rightLayer k (liftColor col) (.u ⟨k - 3, by omega⟩) = some (k - 3) := by
        rw [← hcRk3]; exact hcR_col ⟨k - 3, by omega⟩
      have hload := baseLowerGraph_receivedIds_ge hk hWs hW_wMid hT_ge1 hu3_lay
      right
      have hhit_le : hitCount P targetR col ≤
          (Finset.univ.filter fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦
            e.1.1 = p ∧
            (∀ j : Fin (k - 4), rightLayer k (liftColor col) (.wMid e j) = some j.val) ∧
            rightLayer k (liftColor col) (.wLast e.1.2) = some (k - 4)).card := by
        rw [hitCount_eq]
        refine Finset.card_le_card_of_injOn edgeOf ?_ ?_
        · intro a ha
          have hall := (Finset.mem_filter.mp ha).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j ↦ ?_, ?_⟩
          · have hmem : LowerV.wMid (edgeOf a) j ∈ P a :=
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
            have hcolj := hall _ hmem
            by_cases hj0 : j.val = 0
            · rw [hj0]
              refine (rightLayer_eq_some_zero_iff (by omega)).mpr ?_
              rw [liftColor_apply, hcolj]
              simp [targetR, hj0]
            · refine (rightLayer_eq_some_of_pos (by omega) (by omega)).mpr ?_
              rw [liftColor_apply, hcolj]
              simp [targetR, hj0]
          · have hmem : LowerV.wLast (edgeOf a).1.2 ∈ P a := Finset.mem_insert_self _ _
            have hcolL := hall _ hmem
            refine (rightLayer_eq_some_of_pos (by omega) (by omega)).mpr ?_
            rw [liftColor_apply, hcolL]
        · intro a _ b _ hab
          have := congrArg (fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦ e.1.2) hab
          exact eqQ.injective (Subtype.ext this)
      exact hhit_le.trans (hload.trans hno_u3)
  have hL_bound := uniform_binomial_tail_le (V := LowerV k Idx E L) (q := 2 * k) (D := D)
    (L := k - 3) (by omega) (by omega) hD P hP_disj hP_card targetL (T (k - 3))
  have hR_bound := uniform_binomial_tail_le (V := LowerV k Idx E L) (q := 2 * k) (D := D)
    (L := k - 3) (by omega) (by omega) hD P hP_disj hP_card targetR (T (k - 3))
  have hunion :
      ((PMF.uniformOfFintype (LowerV k Idx E L → Fin (2 * k))).toOuterMeasure
        {col | colorBFSDetects G k W (liftColor col) T}).toReal ≤
      ((PMF.uniformOfFintype (LowerV k Idx E L → Fin (2 * k))).toOuterMeasure
        {col | hitCount P targetL col ≤ T (k - 3)}).toReal +
      ((PMF.uniformOfFintype (LowerV k Idx E L → Fin (2 * k))).toOuterMeasure
        {col | hitCount P targetR col ≤ T (k - 3)}).toReal := by
    simp only [PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun col _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    have hnn : 0 ≤ ((PMF.uniformOfFintype (LowerV k Idx E L → Fin (2 * k))) col).toReal :=
      ENNReal.toReal_nonneg
    by_cases hdet : colorBFSDetects G k W (liftColor col) T
    · rcases hsub_event col hdet with h1 | h2
      · by_cases hR : hitCount P targetR col ≤ T (k - 3) <;>
          simp only [hdet, h1, hR, ↓reduceIte] <;> linarith
      · by_cases hL : hitCount P targetL col ≤ T (k - 3) <;>
          simp only [hdet, h2, hL, ↓reduceIte] <;> linarith
    · by_cases hL : hitCount P targetL col ≤ T (k - 3) <;>
        by_cases hR : hitCount P targetR col ≤ T (k - 3) <;>
        simp only [hdet, hL, hR, ↓reduceIte] <;> linarith
  have hcast : ((2 * k : ℕ) : ℝ) = (2 * k : ℝ) := by push_cast; rfl
  rw [hcast] at hL_bound hR_bound
  linarith

/-- Symmetric `color-BFS` detection upper bound from `w_{k - 4}^q` via `baseLowerGraphSwap`. -/
theorem baseLowerGraph_detect_prob_le_wLast {k : ℕ} {hk : 6 ≤ k} [NeZero (2 * k)]
    {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (σ : Idx ≃ Idx) [DecidableRel (baseLowerGraph k hk Idx E L).Adj]
    (hσ_inv : Function.Involutive σ)
    (hσ_E : ∀ p q : Idx, E p q ↔ E (σ q) (σ p))
    (hC4 : k = 6 → ∀ p₁ p₂ q₁ q₂ : Idx, p₁ ≠ p₂ → q₁ ≠ q₂ →
      E p₁ q₁ → E p₁ q₂ → E p₂ q₁ → ¬ E p₂ q₂)
    {q : Idx} {D : ℕ} (hD : 1 ≤ D)
    (hdeg : (Finset.univ.filter fun q' : Idx ↦ E (σ q) q').card = D)
    {thresh : ℝ} (hthresh : thresh < (L + 2 : ℝ)) (T : ℕ → ℕ) :
    ((PMF.uniformOfFintype (LowerV k Idx E L → Fin (2 * k))).toOuterMeasure
        {col | colorBFSDetects (baseLowerGraph k hk Idx E L) k
          (heavyNeighbors (baseLowerGraph k hk Idx E L) thresh (.wLast q))
          (liftColor col) T}).toReal ≤
      2 * ((T (k - 3) + 1 : ℝ) * (D : ℝ) ^ (T (k - 3)) *
        (1 - ((2 * k : ℝ)⁻¹) ^ (k - 3)) ^ D) := by
  classical
  let G := baseLowerGraph k hk Idx E L
  let φ : G ≃g G := baseLowerGraphSwap σ hσ_inv hσ_E
  have hφ_wLast : φ (.wLast q) = .s (σ q) := baseLowerGraphSwap_wLast σ hσ_inv hσ_E q
  have hφ_deg : ∀ v, G.degree (φ v) = G.degree v := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ φ.symm x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      have := (φ.symm.map_rel_iff).mpr hx
      simpa using this
    · intro x₁ _ x₂ _ h; exact φ.symm.injective h
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact ⟨φ y, (G.mem_neighborFinset _ _).mpr ((φ.map_rel_iff).mpr hy), by simp⟩
  have hφ_W : ∀ x, x ∈ heavyNeighbors G thresh (.wLast q) ↔
      φ x ∈ heavyNeighbors G thresh (.s (σ q)) := fun x ↦ by
    rw [mem_heavyNeighbors_iff, mem_heavyNeighbors_iff, isHeavy_iff, isHeavy_iff, hφ_deg x,
      ← hφ_wLast, φ.map_rel_iff]
  have hlift_comp : ∀ (col : LowerV k Idx E L → Fin (2 * k)),
      liftColor (col ∘ φ) = fun y ↦ liftColor col (φ y) := fun col ↦ by
    funext y; simp [liftColor_apply]
  have hleft_comp : ∀ (c : LowerV k Idx E L → Option (Fin (2 * k))) (x : LowerV k Idx E L)
      (i : ℕ), i ≤ k → (leftLayer k (fun y ↦ c (φ y)) x = some i ↔ leftLayer k c (φ x) = some i) :=
    fun c x i hi ↦ by rw [leftLayer_eq_some_iff hi, leftLayer_eq_some_iff hi]
  have hright_comp : ∀ (c : LowerV k Idx E L → Option (Fin (2 * k))) (x : LowerV k Idx E L)
      (i : ℕ), i ≤ k →
      (rightLayer k (fun y ↦ c (φ y)) x = some i ↔ rightLayer k c (φ x) = some i) := by
    intro c x i hi
    by_cases h0 : i = 0
    · subst h0
      rw [rightLayer_eq_some_zero_iff (by omega), rightLayer_eq_some_zero_iff (by omega)]
    · rw [rightLayer_eq_some_of_pos (by omega) hi, rightLayer_eq_some_of_pos (by omega) hi]
  have hφ_layer : ∀ (col : LowerV k Idx E L → Fin (2 * k)) (m : ℕ), m ≤ k →
      ∀ (v : LowerV k Idx E L)
        (layerOf : (LowerV k Idx E L → Option (Fin (2 * k))) → LowerV k Idx E L → Option ℕ)
        (_ : ∀ c x i, i ≤ k → (layerOf (fun y ↦ c (φ y)) x = some i ↔ layerOf c (φ x) = some i)),
      ∀ w, w ∈ receivedIdsLayer G (heavyNeighbors G thresh (.wLast q))
          (layerOf (liftColor (col ∘ φ))) T m v ↔
        φ w ∈ receivedIdsLayer G (heavyNeighbors G thresh (.s (σ q)))
          (layerOf (liftColor col)) T m (φ v) := by
    intro col m
    induction m with
    | zero =>
      intro _ v layerOf hlay w
      rw [receivedIdsLayer_zero, receivedIdsLayer_zero, hlift_comp col]
      have h0iff : layerOf (fun y ↦ liftColor col (φ y)) v = some 0 ↔
          layerOf (liftColor col) (φ v) = some 0 := hlay (liftColor col) v 0 (Nat.zero_le k)
      split_ifs with h1 h2 h3
      · simp only [Finset.mem_singleton]
        exact ⟨fun h ↦ h ▸ rfl, fun h ↦ φ.injective h⟩
      · exact absurd ⟨h0iff.mp h1.1, (hφ_W v).mp h1.2⟩ h2
      · exact absurd ⟨h0iff.mpr h3.1, (hφ_W v).mpr h3.2⟩ h1
      · simp
    | succ m ih =>
      intro hm v layerOf hlay w
      rw [receivedIdsLayer_succ, receivedIdsLayer_succ, hlift_comp col]
      have hmiff : layerOf (fun y ↦ liftColor col (φ y)) v = some (m + 1) ↔
          layerOf (liftColor col) (φ v) = some (m + 1) := hlay (liftColor col) v (m + 1) hm
      split_ifs with h1 h2 h3
      · simp only [Finset.mem_biUnion, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        have hfwd : ∀ u, w ∈ forwardedIdsLayer G (heavyNeighbors G thresh (.wLast q))
            (layerOf (fun y ↦ liftColor col (φ y))) T m u ↔
            φ w ∈ forwardedIdsLayer G (heavyNeighbors G thresh (.s (σ q)))
              (layerOf (liftColor col)) T m (φ u) := fun u ↦ by
          rw [forwardedIdsLayer_eq_ite, forwardedIdsLayer_eq_ite]
          have hih : ∀ x, x ∈ receivedIdsLayer G (heavyNeighbors G thresh (.wLast q))
              (layerOf (fun y ↦ liftColor col (φ y))) T m u ↔
              φ x ∈ receivedIdsLayer G (heavyNeighbors G thresh (.s (σ q)))
                (layerOf (liftColor col)) T m (φ u) := fun x ↦ by
            rw [← hlift_comp col]; exact ih (by omega) u layerOf hlay x
          have hcard_eq :
              (receivedIdsLayer G (heavyNeighbors G thresh (.wLast q))
                (layerOf (fun y ↦ liftColor col (φ y))) T m u).card =
              (receivedIdsLayer G (heavyNeighbors G thresh (.s (σ q)))
                (layerOf (liftColor col)) T m (φ u)).card := by
            refine Finset.card_bij (fun x _ ↦ φ x) ?_ ?_ ?_
            · intro x hx; exact (hih x).mp hx
            · intro x₁ _ x₂ _ h; exact φ.injective h
            · intro y hy; exact ⟨φ.symm y, (hih (φ.symm y)).mpr (by simpa using hy), by simp⟩
          rw [hcard_eq]
          split_ifs
          · exact hih w
          · simp
        constructor
        · rintro ⟨u, ⟨hadj, hulay⟩, hufwd⟩
          exact ⟨φ u, ⟨(φ.map_rel_iff).mpr hadj, (hlay (liftColor col) u m (by omega)).mp hulay⟩,
            (hfwd u).mp hufwd⟩
        · rintro ⟨u', ⟨hadj, hulay⟩, hufwd⟩
          refine ⟨φ.symm u', ⟨?_, ?_⟩, ?_⟩
          · have := (φ.symm.map_rel_iff).mpr hadj; simpa using this
          · exact (hlay (liftColor col) (φ.symm u') m (by omega)).mpr (by simpa using hulay)
          · exact (hfwd (φ.symm u')).mpr (by simpa using hufwd)
      · exact absurd (hmiff.mp h1) h2
      · exact absurd (hmiff.mpr h3) h1
      · simp
  have hφ_det : ∀ col : LowerV k Idx E L → Fin (2 * k),
      colorBFSDetects G k (heavyNeighbors G thresh (.wLast q)) (liftColor (col ∘ φ)) T ↔
      colorBFSDetects G k (heavyNeighbors G thresh (.s (σ q))) (liftColor col) T := fun col ↦ by
    constructor
    · rintro ⟨v, w, hmem⟩
      obtain ⟨hL, hR⟩ := Finset.mem_inter.mp hmem
      refine ⟨φ v, φ w, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (hφ_layer col k le_rfl v (leftLayer k) hleft_comp w).mp hL
      · exact (hφ_layer col k le_rfl v (rightLayer k) hright_comp w).mp hR
    · rintro ⟨v', w', hmem⟩
      obtain ⟨hL, hR⟩ := Finset.mem_inter.mp hmem
      refine ⟨φ.symm v', φ.symm w', Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (hφ_layer col k le_rfl (φ.symm v') (leftLayer k) hleft_comp (φ.symm w')).mpr
          (by simpa using hL)
      · exact (hφ_layer col k le_rfl (φ.symm v') (rightLayer k) hright_comp (φ.symm w')).mpr
          (by simpa using hR)
  have hprob_eq :
      ((PMF.uniformOfFintype (LowerV k Idx E L → Fin (2 * k))).toOuterMeasure
        {col | colorBFSDetects G k (heavyNeighbors G thresh (.wLast q)) (liftColor col) T}).toReal =
      ((PMF.uniformOfFintype (LowerV k Idx E L → Fin (2 * k))).toOuterMeasure
        {col | colorBFSDetects G k (heavyNeighbors G thresh (.s (σ q)))
          (liftColor col) T}).toReal := by
    simp only [PMF.toOuterMeasure_apply_toReal]
    let eCol : (LowerV k Idx E L → Fin (2 * k)) ≃ (LowerV k Idx E L → Fin (2 * k)) :=
      { toFun := fun col ↦ col ∘ φ
        invFun := fun col ↦ col ∘ φ.symm
        left_inv := fun col ↦ by funext x; simp
        right_inv := fun col ↦ by funext x; simp }
    rw [← Equiv.sum_comp eCol]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    simp only [eCol, Equiv.coe_fn_mk, Set.mem_ofPred_eq, hφ_det col, PMF.uniformOfFintype_apply]
  rw [hprob_eq]
  exact baseLowerGraph_detect_prob_le_s hC4 hD hdeg hthresh T

end CongestionBound

end

end Papers.arxiv_2304_02360
