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

public import Papers.arxiv_2304_02360.LowerBoundBase
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the Planted `2k`-Cycle in `baseLowerGraph` (Appendices A & B)

This module proves `baseLowerGraph_unique_cycle`: for every `k ≥ 6`, in `baseLowerGraph k hk Idx E`
(assuming `E` is `C_4`-free when `k = 6`), every `2k`-cycle has the same vertex set as the planted
cycle `C* = baseLowerCycle k hk Idx E L`.

## Main results

* `Papers.arxiv_2304_02360.baseLowerGraph_unique_cycle`: uniqueness of `C*`.
* `Papers.arxiv_2304_02360.baseLowerGraph_not_inCycle_of_not_u`: no vertex outside `C*` lies in
  any `2k`-cycle.
-/

namespace Papers.arxiv_2304_02360

public section

section UniqueCycle

private lemma solve_lower_eqs {k c0 c3 c1 c2 sS wS eS dS dW : ℕ}
    (hk : 6 ≤ k) (hc0 : c0 ≤ 1) (hc3 : c3 ≤ 1) (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (hdS : dS ≤ sS) (hdW : dW ≤ wS)
    (heq1 : 2 * k = c0 + c3 + c1 * (k - 4) + c2 * (k + 2) + sS + wS + eS * (k - 4))
    (heq2 : dS + c1 + c2 = 2 * c0)
    (heq3 : dW + c1 + c2 = 2 * c3)
    (heq4 : 2 * sS = dS + eS)
    (heq5 : 2 * wS = dW + eS)
    (hnot : ¬ (c1 = 1 ∧ c2 = 1)) :
    c0 = 0 ∧ c3 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ 2 * k = eS * (k - 3) := by
  have hmaster : 2 * k = 2 * c0 + 2 * c3 + c1 * (k - 5) + c2 * (k + 1) + eS * (k - 3) := by
    have hsm : 2 * (sS + wS) = dS + dW + 2 * eS := by omega
    have hdd : dS + dW + 2 * c1 + 2 * c2 = 2 * c0 + 2 * c3 := by omega
    have hSW : sS + wS + c1 + c2 = c0 + c3 + eS := by omega
    have hmul1 : c1 * (k - 4) = c1 * (k - 5) + c1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with rfl | rfl <;> omega
    have hmul2 : c2 * (k + 2) = c2 * (k + 1) + c2 := by ring
    have hmulE : eS * (k - 3) = eS * (k - 4) + eS := by
      have : k - 3 = (k - 4) + 1 := by omega
      rw [this, mul_add, mul_one]
    omega
  interval_cases c1 <;> interval_cases c2 <;> interval_cases c0 <;> interval_cases c3
  all_goals first
    | (refine ⟨rfl, rfl, rfl, rfl, ?_⟩; simpa using hmaster)
    | omega
    | (have h1 : eS = 1 ∨ 3 ≤ eS := by omega
       rcases h1 with hE | hE
       · rw [hE] at hmaster; omega
       · have hmul : 3 * (k - 3) ≤ eS * (k - 3) := Nat.mul_le_mul_right _ hE; omega)
    | (have h2 : eS = 2 ∨ 4 ≤ eS := by omega
       rcases h2 with hE | hE
       · rw [hE] at hmaster; omega
       · have hmul : 4 * (k - 3) ≤ eS * (k - 3) := Nat.mul_le_mul_right _ hE; omega)

private noncomputable def lowerCycS {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [DecidableEq Idx]
    {E : Idx → Idx → Prop} {L : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (baseLowerGraph k hk Idx E L)) :
    Finset (LowerV k Idx E L) :=
  Finset.univ.image f

private noncomputable def lowerCycN {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Fintype Idx]
    [DecidableEq Idx] {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (baseLowerGraph k hk Idx E L))
    (v : LowerV k Idx E L) : Finset (LowerV k Idx E L) :=
  have : NeZero (2 * k) := ⟨by omega⟩
  Finset.univ.filter fun w ↦ ∃ i : Fin (2 * k), f i = v ∧ (w = f (i + 1) ∨ w = f (i - 1))

private lemma lowerCyc_basic {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (baseLowerGraph k hk Idx E L)) :
    (lowerCycS f).card = 2 * k ∧
    (∀ {v w}, w ∈ lowerCycN f v ↔ v ∈ lowerCycN f w) ∧
    (∀ {v w}, w ∈ lowerCycN f v → (baseLowerGraph k hk Idx E L).Adj v w) ∧
    (∀ {v w}, w ∈ lowerCycN f v → v ∈ lowerCycS f ∧ w ∈ lowerCycS f) ∧
    (∀ {v}, v ∈ lowerCycS f → (lowerCycN f v).card = 2) := by
  classical
  have : NeZero (2 * k) := ⟨by omega⟩
  have h1val : (1 : Fin (2 * k)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hScard : (lowerCycS f).card = 2 * k := by
    dsimp only [lowerCycS]
    have hfinj : Function.Injective f := fun _ _ h ↦ f.injective h
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hsymm : ∀ {v w}, w ∈ lowerCycN f v ↔ v ∈ lowerCycN f w := by
    intro v w
    simp only [lowerCycN, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨i, rfl, rfl | rfl⟩
    · exact ⟨i + 1, rfl, Or.inr (by simp)⟩
    · exact ⟨i - 1, rfl, Or.inl (by simp)⟩
    · exact ⟨i + 1, rfl, Or.inr (by simp)⟩
    · exact ⟨i - 1, rfl, Or.inl (by simp)⟩
  have hadj : ∀ {v w}, w ∈ lowerCycN f v → (baseLowerGraph k hk Idx E L).Adj v w := by
    intro v w hw
    obtain ⟨i, rfl, rfl | rfl⟩ := (Finset.mem_filter.mp hw).2
    · exact f.toHom.map_rel (by
        rw [SimpleGraph.cycleGraph_adj']; right; rw [add_sub_cancel_left, h1val])
    · exact f.toHom.map_rel (by
        rw [SimpleGraph.cycleGraph_adj']; left; rw [sub_sub_cancel, h1val])
  have hmemS : ∀ {v w}, w ∈ lowerCycN f v → v ∈ lowerCycS f ∧ w ∈ lowerCycS f := by
    intro v w hw
    obtain ⟨i, rfl, rfl | rfl⟩ := (Finset.mem_filter.mp hw).2
    · exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨i + 1, Finset.mem_univ _, rfl⟩⟩
    · exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨i - 1, Finset.mem_univ _, rfl⟩⟩
  have hcard2 : ∀ {v}, v ∈ lowerCycS f → (lowerCycN f v).card = 2 := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have heq : lowerCycN f (f i) = {f (i + 1), f (i - 1)} := by
      ext w
      simp only [lowerCycN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨j, hj, h⟩
        have hji : j = i := f.injective hj
        subst hji; exact h
      · intro h; exact ⟨i, rfl, h⟩
    rw [heq, Finset.card_pair]
    intro h
    have hidx := f.injective h
    have h2 : (1 : Fin (2 * k)) + 1 = 0 := by
      calc (1 : Fin (2 * k)) + 1 = (i + 1) - (i - 1) := by abel
        _ = 0 := sub_eq_zero.mpr hidx
    have hv2 := congrArg Fin.val h2
    simp only [Fin.val_add, h1val, Fin.val_zero] at hv2
    rw [Nat.mod_eq_of_lt (by omega)] at hv2
    omega
  exact ⟨hScard, hsymm, hadj, hmemS, hcard2⟩

private lemma lowerCyc_propagation {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Fintype Idx]
    [DecidableEq Idx] {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (baseLowerGraph k hk Idx E L)) :
    (∀ e r, LowerV.v0 (k := k) (Idx := Idx) (E := E) (L := L) e r ∉ lowerCycS f) ∧
    (∀ e r, LowerV.vLast (k := k) (Idx := Idx) (E := E) (L := L) e r ∉ lowerCycS f) ∧
    (∀ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ k - 4),
      LowerV.u ⟨j, by omega⟩ ∈ lowerCycS f ↔ LowerV.u ⟨1, by omega⟩ ∈ lowerCycS f) ∧
    (LowerV.u ⟨1, by omega⟩ ∈ lowerCycS f →
      LowerV.u ⟨1, by omega⟩ ∈ lowerCycN f (.u ⟨0, by omega⟩) ∧
      LowerV.u ⟨k - 4, by omega⟩ ∈ lowerCycN f (.u ⟨k - 3, by omega⟩)) ∧
    (∀ (j : ℕ) (_ : k - 2 ≤ j) (_ : j < 2 * k),
      LowerV.u ⟨j, by omega⟩ ∈ lowerCycS f ↔ LowerV.u ⟨k - 2, by omega⟩ ∈ lowerCycS f) ∧
    (LowerV.u ⟨k - 2, by omega⟩ ∈ lowerCycS f →
      LowerV.u ⟨2 * k - 1, by omega⟩ ∈ lowerCycN f (.u ⟨0, by omega⟩) ∧
      LowerV.u ⟨k - 2, by omega⟩ ∈ lowerCycN f (.u ⟨k - 3, by omega⟩)) ∧
    (∀ (e : {pq : Idx × Idx // E pq.1 pq.2}) (j : Fin (k - 4)),
      LowerV.wMid e j ∈ lowerCycS f ↔ LowerV.wMid e ⟨0, by omega⟩ ∈ lowerCycS f) ∧
    (∀ e : {pq : Idx × Idx // E pq.1 pq.2},
      LowerV.wMid e ⟨0, by omega⟩ ∈ lowerCycS f →
      LowerV.wMid e ⟨0, by omega⟩ ∈ lowerCycN f (.s e.1.1) ∧
      LowerV.wMid e ⟨k - 5, by omega⟩ ∈ lowerCycN f (.wLast e.1.2)) := by
  classical
  have : NeZero (2 * k) := ⟨by omega⟩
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
  obtain ⟨_, hcycN_symm, hcycN_adj, hcycN_memS, hcycN_card⟩ := lowerCyc_basic f
  have hv0_notS : ∀ e r,
      LowerV.v0 (k := k) (Idx := Idx) (E := E) (L := L) e r ∉ lowerCycS f := fun e r h ↦ by
    have hsub : lowerCycN f (.v0 e r) ⊆
        (baseLowerGraph k hk Idx E L).neighborFinset (.v0 e r) :=
      fun w hw ↦ ((baseLowerGraph k hk Idx E L).mem_neighborFinset _ _).mpr (hcycN_adj hw)
    have h2 := hcycN_card h
    have h1 := baseLowerGraph_deg_v0 (k := k) (hk := hk) e r
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    have := Finset.card_le_card hsub
    omega
  have hvLast_notS : ∀ e r,
      LowerV.vLast (k := k) (Idx := Idx) (E := E) (L := L) e r ∉ lowerCycS f := fun e r h ↦ by
    have hsub : lowerCycN f (.vLast e r) ⊆
        (baseLowerGraph k hk Idx E L).neighborFinset (.vLast e r) :=
      fun w hw ↦ ((baseLowerGraph k hk Idx E L).mem_neighborFinset _ _).mpr (hcycN_adj hw)
    have h2 := hcycN_card h
    have h1 := baseLowerGraph_deg_vLast (k := k) (hk := hk) e r
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    have := Finset.card_le_card hsub
    omega
  have hdeg2_force : ∀ {v a b : LowerV k Idx E L}, v ∈ lowerCycS f →
      (∀ w ∈ lowerCycN f v, w = a ∨ w = b) → a ∈ lowerCycN f v ∧ b ∈ lowerCycN f v := by
    intro v a b hv hsub
    have hsub' : lowerCycN f v ⊆ {a, b} := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hsub w hw
    have h2 := hcycN_card hv
    have hle := Finset.card_le_two (a := a) (b := b)
    have hEq : lowerCycN f v = {a, b} := Finset.eq_of_subset_of_card_le hsub' (by omega)
    rw [hEq]
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hu_mid_force : ∀ {j : Fin (2 * k)}, j.val ≠ 0 → j.val ≠ k - 3 →
      LowerV.u j ∈ lowerCycS f →
      LowerV.u (j - 1) ∈ lowerCycN f (.u j) ∧ LowerV.u (j + 1) ∈ lowerCycN f (.u j) := by
    intro j hj0 hjk3 hjS
    refine hdeg2_force hjS fun w hw ↦ ?_
    have hadj := (baseLowerGraph_adj_iff).mp (hcycN_adj hw)
    cases w with
    | u j' =>
      have hc : (SimpleGraph.cycleGraph (2 * k)).Adj j j' := by
        rcases hadj with h | h
        · exact h
        · exact h.symm
      rw [SimpleGraph.cycleGraph_adj'] at hc
      rcases hc with h | h
      · left
        have h1 : j - j' = 1 := Fin.ext (by rw [h1val]; exact h)
        congr 1; calc j' = j - (j - j') := by abel
          _ = j - 1 := by rw [h1]
      · right
        have h1 : j' - j = 1 := Fin.ext (by rw [h1val]; exact h)
        congr 1; calc j' = j + (j' - j) := by abel
          _ = j + 1 := by rw [h1]
    | s _ =>
      rcases hadj with h | h
      · exact absurd h hj0
      · exact h.elim
    | wLast _ =>
      rcases hadj with h | h
      · exact absurd h hjk3
      · exact h.elim
    | wMid _ _ => rcases hadj with h | h <;> exact h.elim
    | v0 _ _ => rcases hadj with h | h <;> exact h.elim
    | vLast _ _ => rcases hadj with h | h <;> exact h.elim
  have harc1_all : ∀ (j : ℕ) (_hj1 : 1 ≤ j) (_hjk4 : j ≤ k - 4),
      (LowerV.u ⟨j, by omega⟩ ∈ lowerCycS f ↔ LowerV.u ⟨1, by omega⟩ ∈ lowerCycS f) := by
    intro j hj1 hjk4
    have hfwd : ∀ (t : ℕ) (_ht : t ≤ k - 5),
        LowerV.u ⟨t + 1, by omega⟩ ∈ lowerCycS f → LowerV.u ⟨t + 2, by omega⟩ ∈ lowerCycS f := by
      intro t ht h
      have hstep :=
        (hu_mid_force (j := ⟨t + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega) h).2
      rw [hfin_add1 (t + 1) (by omega)] at hstep
      exact (hcycN_memS hstep).2
    suffices ∀ (d : ℕ) (_hd : d ≤ k - 5),
        (LowerV.u ⟨d + 1, by omega⟩ ∈ lowerCycS f ↔ LowerV.u ⟨1, by omega⟩ ∈ lowerCycS f) by
      simpa [Nat.sub_add_cancel hj1] using this (j - 1) (by omega)
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have h1 := hfwd d (by omega)
      have h2 := hu_mid_force (j := ⟨d + 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      have hback : LowerV.u ⟨d + 2, by omega⟩ ∈ lowerCycS f →
          LowerV.u ⟨d + 1, by omega⟩ ∈ lowerCycS f := by
        intro h
        have hstep := (h2 h).1
        rw [hfin_sub1 (d + 2) (by omega) (by omega)] at hstep
        exact (hcycN_memS hstep).2
      exact ⟨fun h ↦ (ih (by omega)).mp (hback h), fun h ↦ h1 ((ih (by omega)).mpr h)⟩
  have harc1_ends : LowerV.u ⟨1, by omega⟩ ∈ lowerCycS f →
      LowerV.u ⟨1, by omega⟩ ∈ lowerCycN f (.u ⟨0, by omega⟩) ∧
      LowerV.u ⟨k - 4, by omega⟩ ∈ lowerCycN f (.u ⟨k - 3, by omega⟩) := by
    intro h1
    have hleft := (hu_mid_force (j := ⟨1, by omega⟩) (by dsimp; omega) (by dsimp; omega) h1).1
    rw [hfin_sub1 1 (by omega) (by omega)] at hleft
    have hk4 : LowerV.u ⟨k - 4, by omega⟩ ∈ lowerCycS f :=
      (harc1_all (k - 4) (by omega) le_rfl).mpr h1
    have hright :=
      (hu_mid_force (j := ⟨k - 4, by omega⟩) (by dsimp; omega) (by dsimp; omega) hk4).2
    have hadd3 : (⟨k - 4, by omega⟩ : Fin (2 * k)) + 1 = ⟨k - 3, by omega⟩ := by
      rw [hfin_add1 (k - 4) (by omega)]; exact Fin.ext (by dsimp; omega)
    rw [hadd3] at hright
    exact ⟨hcycN_symm.mp hleft, hcycN_symm.mp hright⟩
  have harc2_all : ∀ (j : ℕ) (_hj1 : k - 2 ≤ j) (_hj2 : j < 2 * k),
      (LowerV.u ⟨j, by omega⟩ ∈ lowerCycS f ↔ LowerV.u ⟨k - 2, by omega⟩ ∈ lowerCycS f) := by
    intro j hj1 hj2
    suffices ∀ (d : ℕ) (_hd : d ≤ k + 1),
        (LowerV.u ⟨k - 2 + d, by omega⟩ ∈ lowerCycS f ↔
          LowerV.u ⟨k - 2, by omega⟩ ∈ lowerCycS f) by
      have hidx : (⟨k - 2 + (j - (k - 2)), by omega⟩ : Fin (2 * k)) = ⟨j, by omega⟩ := by
        ext; dsimp; omega
      simpa [hidx] using this (j - (k - 2)) (by omega)
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      constructor
      · intro h
        have hstep := (hu_mid_force (j := ⟨k - 2 + (d + 1), by omega⟩)
          (by dsimp; omega) (by dsimp; omega) h).1
        have hsub : (⟨k - 2 + (d + 1), by omega⟩ : Fin (2 * k)) - 1 = ⟨k - 2 + d, by omega⟩ := by
          rw [hfin_sub1 (k - 2 + (d + 1)) (by omega) (by omega)]; rfl
        rw [hsub] at hstep
        exact (ih (by omega)).mp (hcycN_memS hstep).2
      · intro h
        have hd_in : LowerV.u ⟨k - 2 + d, by omega⟩ ∈ lowerCycS f := (ih (by omega)).mpr h
        have hstep := (hu_mid_force (j := ⟨k - 2 + d, by omega⟩)
          (by dsimp; omega) (by dsimp; omega) hd_in).2
        have hadd : (⟨k - 2 + d, by omega⟩ : Fin (2 * k)) + 1 = ⟨k - 2 + (d + 1), by omega⟩ := by
          rw [hfin_add1 (k - 2 + d) (by omega)]; exact Fin.ext (by dsimp; omega)
        rw [hadd] at hstep
        exact (hcycN_memS hstep).2
  have harc2_ends : LowerV.u ⟨k - 2, by omega⟩ ∈ lowerCycS f →
      LowerV.u ⟨2 * k - 1, by omega⟩ ∈ lowerCycN f (.u ⟨0, by omega⟩) ∧
      LowerV.u ⟨k - 2, by omega⟩ ∈ lowerCycN f (.u ⟨k - 3, by omega⟩) := by
    intro h2
    have hleft := (hu_mid_force (j := ⟨k - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega) h2).1
    have hsub3 : (⟨k - 2, by omega⟩ : Fin (2 * k)) - 1 = ⟨k - 3, by omega⟩ := by
      rw [hfin_sub1 (k - 2) (by omega) (by omega)]; exact Fin.ext (by dsimp; omega)
    rw [hsub3] at hleft
    have hlast : LowerV.u ⟨2 * k - 1, by omega⟩ ∈ lowerCycS f :=
      (harc2_all (2 * k - 1) (by omega) (by omega)).mpr h2
    have hright :=
      (hu_mid_force (j := ⟨2 * k - 1, by omega⟩) (by dsimp; omega) (by dsimp; omega) hlast).2
    have hadd0 : (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) + 1 = ⟨0, by omega⟩ := by
      ext; rw [Fin.val_add, h1val]; dsimp only
      rw [show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
    rw [hadd0] at hright
    exact ⟨hcycN_symm.mp hright, hcycN_symm.mp hleft⟩
  have hwMid_force : ∀ (e : {pq : Idx × Idx // E pq.1 pq.2}) (j : Fin (k - 4)),
      LowerV.wMid e j ∈ lowerCycS f →
      (if h0 : j.val = 0 then LowerV.s e.1.1 else LowerV.wMid e ⟨j.val - 1, by omega⟩) ∈
        lowerCycN f (.wMid e j) ∧
      (if h5 : j.val = k - 5 then LowerV.wLast e.1.2 else LowerV.wMid e ⟨j.val + 1, by omega⟩) ∈
        lowerCycN f (.wMid e j) := by
    intro e j hjS
    refine hdeg2_force hjS fun w hw ↦ ?_
    have hadj := (baseLowerGraph_adj_iff).mp (hcycN_adj hw)
    have hwS := (hcycN_memS hw).2
    cases w with
    | s p =>
      rcases hadj with h | ⟨rfl, hj0⟩
      · exact h.elim
      · left; simp [hj0]
    | wLast q =>
      rcases hadj with ⟨rfl, hj5⟩ | h
      · right; simp [hj5]
      · exact h.elim
    | wMid e' j' =>
      have hj := j.isLt
      have hj' := j'.isLt
      rcases hadj with ⟨rfl, hstep⟩ | ⟨rfl, hstep⟩
      · right
        have hne : j.val ≠ k - 5 := by omega
        simp only [hne, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      · left
        have hne : j.val ≠ 0 := by omega
        simp only [hne, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
    | v0 e' r => exact absurd hwS (hv0_notS e' r)
    | vLast e' r => exact absurd hwS (hvLast_notS e' r)
    | u _ => rcases hadj with h | h <;> exact h.elim
  have hwMid_all : ∀ (e : {pq : Idx × Idx // E pq.1 pq.2}) (j : Fin (k - 4)),
      LowerV.wMid e j ∈ lowerCycS f ↔ LowerV.wMid e ⟨0, by omega⟩ ∈ lowerCycS f := by
    intro e ⟨jv, hjlt⟩
    induction jv with
    | zero => rfl
    | succ d ih =>
      constructor
      · intro h
        have hstep := (hwMid_force e ⟨d + 1, hjlt⟩ h).1
        have hne : d + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceDIte, Nat.add_sub_cancel] at hstep
        exact (ih (by omega)).mp (hcycN_memS hstep).2
      · intro h
        have hd_in : LowerV.wMid e ⟨d, by omega⟩ ∈ lowerCycS f := (ih (by omega)).mpr h
        have hstep := (hwMid_force e ⟨d, by omega⟩ hd_in).2
        have hne : d ≠ k - 5 := by omega
        simp only [hne, ↓reduceDIte] at hstep
        exact (hcycN_memS hstep).2
  have hwMid_ends : ∀ (e : {pq : Idx × Idx // E pq.1 pq.2}),
      LowerV.wMid e ⟨0, by omega⟩ ∈ lowerCycS f →
      LowerV.wMid e ⟨0, by omega⟩ ∈ lowerCycN f (.s e.1.1) ∧
      LowerV.wMid e ⟨k - 5, by omega⟩ ∈ lowerCycN f (.wLast e.1.2) := by
    intro e h0
    have hL := (hwMid_force e ⟨0, by omega⟩ h0).1
    simp only [↓reduceDIte] at hL
    have h5 : LowerV.wMid e ⟨k - 5, by omega⟩ ∈ lowerCycS f :=
      (hwMid_all e ⟨k - 5, by omega⟩).mpr h0
    have hR := (hwMid_force e ⟨k - 5, by omega⟩ h5).2
    simp only [↓reduceDIte] at hR
    exact ⟨hcycN_symm.mp hL, hcycN_symm.mp hR⟩
  exact ⟨hv0_notS, hvLast_notS, harc1_all, harc1_ends, harc2_all, harc2_ends, hwMid_all, hwMid_ends⟩

private lemma lowerCyc_eq1 {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (baseLowerGraph k hk Idx E L)) :
    2 * k =
      (if LowerV.u ⟨0, by omega⟩ ∈ lowerCycS f then 1 else 0) +
      (if LowerV.u ⟨k - 3, by omega⟩ ∈ lowerCycS f then 1 else 0) +
      (if LowerV.u ⟨1, by omega⟩ ∈ lowerCycS f then 1 else 0) * (k - 4) +
      (if LowerV.u ⟨k - 2, by omega⟩ ∈ lowerCycS f then 1 else 0) * (k + 2) +
      (Finset.univ.filter fun p : Idx ↦ LowerV.s p ∈ lowerCycS f).card +
      (Finset.univ.filter fun q : Idx ↦ LowerV.wLast q ∈ lowerCycS f).card +
      (Finset.univ.filter fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦
        LowerV.wMid e ⟨0, by omega⟩ ∈ lowerCycS f).card * (k - 4) := by
  classical
  obtain ⟨hScard, _, _, _, _⟩ := lowerCyc_basic f
  obtain ⟨hv0_notS, hvLast_notS, harc1_all, _, harc2_all, _, hwMid_all, _⟩ := lowerCyc_propagation f
  set S := lowerCycS f
  trans S.card
  · exact hScard.symm
  let fPart : LowerV k Idx E L → Fin 7
    | .u j =>
        if j.val = 0 then 0
        else if j.val = k - 3 then 1
        else if j.val ≤ k - 4 then 2
        else 3
    | .s _ => 4
    | .wLast _ => 5
    | .wMid _ _ => 6
    | .v0 _ _ => 6
    | .vLast _ _ => 6
  have hsplit : S.card = ∑ b : Fin 7, (S.filter fun x ↦ fPart x = b).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x h1 h2
      exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hsplit, Fin.sum_univ_seven]
  have hP0 : (S.filter fun x ↦ fPart x = 0).card =
      if LowerV.u ⟨0, by omega⟩ ∈ S then 1 else 0 := by
    by_cases h : LowerV.u ⟨0, by omega⟩ ∈ S
    · have heq : (S.filter fun x ↦ fPart x = 0) = {.u ⟨0, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        cases x with
        | u j =>
          simp only [fPart, LowerV.u.injEq, Fin.ext_iff]
          constructor
          · rintro ⟨_, hp⟩
            by_cases h0 : j.val = 0
            · exact h0
            · split_ifs at hp <;> exact absurd hp (by decide)
          · intro h0
            have hj : j = ⟨0, by omega⟩ := Fin.ext h0
            rw [hj]; exact ⟨h, by simp⟩
        | _ =>
          simp only [fPart, reduceCtorEq, iff_false, not_and]
          intro _; decide
      rw [heq, Finset.card_singleton]; simp [h]
    · have heq : (S.filter fun x ↦ fPart x = 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx; obtain ⟨hxS, hp⟩ := Finset.mem_filter.mp hx
        cases x with
        | u j =>
          simp only [fPart] at hp
          by_cases h0 : j.val = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
            rw [hj] at hxS; exact h hxS
          · split_ifs at hp <;> exact absurd hp (by decide)
        | _ => simp only [fPart] at hp; exact absurd hp (by decide)
      rw [heq, Finset.card_empty]; simp [h]
  have hP1 : (S.filter fun x ↦ fPart x = 1).card =
      if LowerV.u ⟨k - 3, by omega⟩ ∈ S then 1 else 0 := by
    by_cases h : LowerV.u ⟨k - 3, by omega⟩ ∈ S
    · have heq : (S.filter fun x ↦ fPart x = 1) = {.u ⟨k - 3, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        cases x with
        | u j =>
          simp only [fPart, LowerV.u.injEq, Fin.ext_iff]
          constructor
          · rintro ⟨_, hp⟩
            by_cases h0 : j.val = 0
            · simp [h0] at hp
            · by_cases h3 : j.val = k - 3
              · exact h3
              · split_ifs at hp <;> exact absurd hp (by decide)
          · intro h3
            have hj : j = ⟨k - 3, by omega⟩ := Fin.ext h3
            have hne0 : k - 3 ≠ 0 := by omega
            rw [hj]; exact ⟨h, by simp [hne0]⟩
        | _ =>
          simp only [fPart, reduceCtorEq, iff_false, not_and]
          intro _; decide
      rw [heq, Finset.card_singleton]; simp [h]
    · have heq : (S.filter fun x ↦ fPart x = 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx; obtain ⟨hxS, hp⟩ := Finset.mem_filter.mp hx
        cases x with
        | u j =>
          simp only [fPart] at hp
          by_cases h0 : j.val = 0
          · simp [h0] at hp
          · by_cases h3 : j.val = k - 3
            · have hj : j = ⟨k - 3, by omega⟩ := Fin.ext h3
              rw [hj] at hxS; exact h hxS
            · split_ifs at hp <;> exact absurd hp (by decide)
        | _ => simp only [fPart] at hp; exact absurd hp (by decide)
      rw [heq, Finset.card_empty]; simp [h]
  have hP2 : (S.filter fun x ↦ fPart x = 2).card =
      (if LowerV.u ⟨1, by omega⟩ ∈ S then 1 else 0) * (k - 4) := by
    by_cases h : LowerV.u ⟨1, by omega⟩ ∈ S
    · have heq : (S.filter fun x ↦ fPart x = 2) =
          (Finset.Icc 1 (k - 4)).image fun j ↦
            if hj : j < 2 * k then LowerV.u ⟨j, hj⟩ else LowerV.u ⟨0, by omega⟩ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
        cases x with
        | u j =>
          simp only [fPart]
          constructor
          · rintro ⟨_, hp⟩
            have hj1 : 1 ≤ j.val ∧ j.val ≤ k - 4 := by
              by_cases h0 : j.val = 0
              · simp [h0] at hp
              · by_cases h3 : j.val = k - 3
                · have hk3 : k - 3 ≠ 0 := by omega
                  simp [h3, hk3] at hp
                · by_cases h4 : j.val ≤ k - 4
                  · omega
                  · simp [h0, h3, h4] at hp
            exact ⟨j.val, hj1, by simp [j.isLt]⟩
          · rintro ⟨jv, ⟨hj1, hj4⟩, hxv⟩
            have hjlt : jv < 2 * k := by omega
            simp only [hjlt, ↓reduceDIte, LowerV.u.injEq] at hxv
            subst hxv
            exact ⟨(harc1_all jv hj1 hj4).mpr h, by
              have h0 : jv ≠ 0 := by omega
              have h3 : jv ≠ k - 3 := by omega
              simp [h0, h3, hj4]⟩
        | _ =>
          simp only [fPart]
          constructor
          · rintro ⟨_, hp⟩; exact absurd hp (by decide)
          · rintro ⟨_, _, hxv⟩; split_ifs at hxv
      have hinj : Set.InjOn
          (fun j : ℕ ↦ if hj : j < 2 * k then LowerV.u (Idx := Idx) (E := E) (L := L) ⟨j, hj⟩
            else LowerV.u ⟨0, by omega⟩) (Finset.Icc 1 (k - 4)) := by
        intro a ha b hb hab
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        have halt : a < 2 * k := by omega
        have hblt : b < 2 * k := by omega
        simp only [halt, hblt, ↓reduceDIte, LowerV.u.injEq, Fin.mk.injEq] at hab
        exact hab
      rw [heq, Finset.card_image_of_injOn hinj, Nat.card_Icc]
      simp [h]
    · have heq : (S.filter fun x ↦ fPart x = 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx; obtain ⟨hxS, hp⟩ := Finset.mem_filter.mp hx
        cases x with
        | u j =>
          simp only [fPart] at hp
          by_cases h0 : j.val = 0
          · simp [h0] at hp
          · by_cases h3 : j.val = k - 3
            · have hk3 : k - 3 ≠ 0 := by omega
              simp [h3, hk3] at hp
            · by_cases h4 : j.val ≤ k - 4
              · exact h ((harc1_all j.val (by omega) h4).mp hxS)
              · simp [h0, h3, h4] at hp
        | _ => simp only [fPart] at hp; exact absurd hp (by decide)
      rw [heq, Finset.card_empty]; simp [h]
  have hP3 : (S.filter fun x ↦ fPart x = 3).card =
      (if LowerV.u ⟨k - 2, by omega⟩ ∈ S then 1 else 0) * (k + 2) := by
    by_cases h : LowerV.u ⟨k - 2, by omega⟩ ∈ S
    · have heq : (S.filter fun x ↦ fPart x = 3) =
          (Finset.Ico (k - 2) (2 * k)).image fun j ↦
            if hj : j < 2 * k then LowerV.u ⟨j, hj⟩ else LowerV.u ⟨0, by omega⟩ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
        cases x with
        | u j =>
          simp only [fPart]
          constructor
          · rintro ⟨_, hp⟩
            have hjge : k - 2 ≤ j.val := by
              by_cases h0 : j.val = 0
              · simp [h0] at hp
              · by_cases h3 : j.val = k - 3
                · have hk3 : k - 3 ≠ 0 := by omega
                  simp [h3, hk3] at hp
                · by_cases h4 : j.val ≤ k - 4
                  · simp [h0, h3, h4] at hp
                  · omega
            exact ⟨j.val, ⟨hjge, j.isLt⟩, by simp [j.isLt]⟩
          · rintro ⟨jv, ⟨hj1, hj2⟩, hxv⟩
            simp only [hj2, ↓reduceDIte, LowerV.u.injEq] at hxv
            subst hxv
            exact ⟨(harc2_all jv hj1 hj2).mpr h, by
              have h0 : jv ≠ 0 := by omega
              have h3 : jv ≠ k - 3 := by omega
              have h4 : ¬ (jv ≤ k - 4) := by omega
              simp [h0, h3, h4]⟩
        | _ =>
          simp only [fPart]
          constructor
          · rintro ⟨_, hp⟩; exact absurd hp (by decide)
          · rintro ⟨_, _, hxv⟩; split_ifs at hxv
      have hinj : Set.InjOn
          (fun j : ℕ ↦ if hj : j < 2 * k then LowerV.u (Idx := Idx) (E := E) (L := L) ⟨j, hj⟩
            else LowerV.u ⟨0, by omega⟩) (Finset.Ico (k - 2) (2 * k)) := by
        intro a ha b hb hab
        have ha' := Finset.mem_Ico.mp ha
        have hb' := Finset.mem_Ico.mp hb
        simp only [ha'.2, hb'.2, ↓reduceDIte, LowerV.u.injEq, Fin.mk.injEq] at hab
        exact hab
      rw [heq, Finset.card_image_of_injOn hinj, Nat.card_Ico]
      simp only [h, ↓reduceIte, one_mul]; omega
    · have heq : (S.filter fun x ↦ fPart x = 3) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx; obtain ⟨hxS, hp⟩ := Finset.mem_filter.mp hx
        cases x with
        | u j =>
          simp only [fPart] at hp
          by_cases h0 : j.val = 0
          · simp [h0] at hp
          · by_cases h3 : j.val = k - 3
            · have hk3 : k - 3 ≠ 0 := by omega
              simp [h3, hk3] at hp
            · by_cases h4 : j.val ≤ k - 4
              · simp [h0, h3, h4] at hp
              · exact h ((harc2_all j.val (by omega) j.isLt).mp hxS)
        | _ => simp only [fPart] at hp; exact absurd hp (by decide)
      rw [heq, Finset.card_empty]; simp [h]
  have hP4 : (S.filter fun x ↦ fPart x = 4).card =
      (Finset.univ.filter fun p : Idx ↦ LowerV.s p ∈ S).card := by
    have heq : (S.filter fun x ↦ fPart x = 4) =
        (Finset.univ.filter fun p : Idx ↦ LowerV.s p ∈ S).image LowerV.s := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      cases x with
      | s p => simp [fPart]
      | u j =>
        simp only [fPart]
        exact ⟨fun ⟨_, hp⟩ ↦ by split_ifs at hp <;> exact absurd hp (by decide),
          fun ⟨_, _, h⟩ ↦ by cases h⟩
      | _ => simp [fPart]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]
  have hP5 : (S.filter fun x ↦ fPart x = 5).card =
      (Finset.univ.filter fun q : Idx ↦ LowerV.wLast q ∈ S).card := by
    have heq : (S.filter fun x ↦ fPart x = 5) =
        (Finset.univ.filter fun q : Idx ↦ LowerV.wLast q ∈ S).image LowerV.wLast := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      cases x with
      | wLast q => simp [fPart]
      | u j =>
        simp only [fPart]
        exact ⟨fun ⟨_, hp⟩ ↦ by split_ifs at hp <;> exact absurd hp (by decide),
          fun ⟨_, _, h⟩ ↦ by cases h⟩
      | _ => simp [fPart]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]
  have hP6 : (S.filter fun x ↦ fPart x = 6).card =
      (Finset.univ.filter fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦
        LowerV.wMid e ⟨0, by omega⟩ ∈ S).card * (k - 4) := by
    let E_S := Finset.univ.filter fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦
      LowerV.wMid e ⟨0, by omega⟩ ∈ S
    have heq : (S.filter fun x ↦ fPart x = 6) =
        (E_S ×ˢ (Finset.univ : Finset (Fin (k - 4)))).image fun ej ↦ LowerV.wMid ej.1 ej.2 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, E_S, Finset.mem_univ,
        true_and, and_true]
      cases x with
      | wMid e j =>
        simp only [fPart, and_true, LowerV.wMid.injEq, Prod.exists]
        constructor
        · intro h; exact ⟨e, j, (hwMid_all e j).mp h, rfl, rfl⟩
        · rintro ⟨e', j', he', rfl, rfl⟩; exact (hwMid_all e' j').mpr he'
      | v0 e r => exact ⟨fun h ↦ absurd h.1 (hv0_notS e r), fun ⟨_, _, h⟩ ↦ by cases h⟩
      | vLast e r => exact ⟨fun h ↦ absurd h.1 (hvLast_notS e r), fun ⟨_, _, h⟩ ↦ by cases h⟩
      | u j =>
        simp only [fPart]
        exact ⟨fun ⟨_, hp⟩ ↦ by split_ifs at hp <;> exact absurd hp (by decide),
          fun ⟨_, _, h⟩ ↦ by cases h⟩
      | _ => simp [fPart]
    rw [heq, Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      injection h with h1 h2; exact Prod.ext h1 h2), Finset.card_product, Finset.card_univ,
      Fintype.card_fin]
  rw [hP0, hP1, hP2, hP3, hP4, hP5, hP6]

private lemma lowerCyc_eq23 {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (baseLowerGraph k hk Idx E L)) :
    let S := lowerCycS f
    let S_S := Finset.univ.filter fun p : Idx ↦ LowerV.s p ∈ S
    let W_S := Finset.univ.filter fun q : Idx ↦ LowerV.wLast q ∈ S
    let c0 := if LowerV.u ⟨0, by omega⟩ ∈ S then 1 else 0
    let c3 := if LowerV.u ⟨k - 3, by omega⟩ ∈ S then 1 else 0
    let c1 := if LowerV.u ⟨1, by omega⟩ ∈ S then 1 else 0
    let c2 := if LowerV.u ⟨k - 2, by omega⟩ ∈ S then 1 else 0
    (S_S.filter fun p ↦ LowerV.s p ∈ lowerCycN f (.u ⟨0, by omega⟩)).card + c1 + c2 = 2 * c0 ∧
    (W_S.filter fun q ↦ LowerV.wLast q ∈ lowerCycN f (.u ⟨k - 3, by omega⟩)).card + c1 + c2 =
      2 * c3 := by
  classical
  obtain ⟨_, _, hcycN_adj, hcycN_memS, hcycN_card⟩ := lowerCyc_basic f
  obtain ⟨_, _, harc1_all, harc1_ends, harc2_all, harc2_ends, _, _⟩ := lowerCyc_propagation f
  set S := lowerCycS f
  set cycN := lowerCycN f
  let S_S : Finset Idx := Finset.univ.filter fun p ↦ LowerV.s p ∈ S
  let W_S : Finset Idx := Finset.univ.filter fun q ↦ LowerV.wLast q ∈ S
  let c0 := if LowerV.u ⟨0, by omega⟩ ∈ S then 1 else 0
  let c3 := if LowerV.u ⟨k - 3, by omega⟩ ∈ S then 1 else 0
  let c1 := if LowerV.u ⟨1, by omega⟩ ∈ S then 1 else 0
  let c2 := if LowerV.u ⟨k - 2, by omega⟩ ∈ S then 1 else 0
  dsimp only
  constructor
  · by_cases h0 : LowerV.u ⟨0, by omega⟩ ∈ S
    · have hcard2 := hcycN_card h0
      let A : Finset (LowerV k Idx E L) :=
        (S_S.filter fun p ↦ LowerV.s p ∈ cycN (.u ⟨0, by omega⟩)).image LowerV.s
      let B : Finset (LowerV k Idx E L) :=
        (if LowerV.u ⟨1, by omega⟩ ∈ S then {.u ⟨1, by omega⟩} else ∅) ∪
        (if LowerV.u ⟨k - 2, by omega⟩ ∈ S then {.u ⟨2 * k - 1, by omega⟩} else ∅)
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxA
        simp only [B, Finset.mem_union] at hxB
        rcases hxB with h | h <;> split_ifs at h <;> simp at h
      have hcyc_eq : cycN (.u ⟨0, by omega⟩) = A ∪ B := by
        ext x
        simp only [Finset.mem_union, A, B, Finset.mem_image, Finset.mem_filter, S_S,
          Finset.mem_univ, true_and]
        constructor
        · intro hx
          have hadj := (baseLowerGraph_adj_iff).mp (hcycN_adj hx)
          have hxS := (hcycN_memS hx).2
          cases x with
          | s p => exact Or.inl ⟨p, ⟨hxS, hx⟩, rfl⟩
          | u j =>
            right
            have hc : (SimpleGraph.cycleGraph (2 * k)).Adj ⟨0, by omega⟩ j := by
              rcases hadj with h | h
              · exact h
              · exact h.symm
            rw [SimpleGraph.cycleGraph_adj'] at hc
            rcases hc with h | h
            · right
              have hj : j = ⟨2 * k - 1, by omega⟩ := by
                ext; rw [Fin.val_sub] at h; dsimp only at h ⊢
                have := j.isLt
                by_cases hj0 : j.val = 0
                · rw [hj0] at h; simp at h
                · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at h; omega
              rw [hj] at hxS ⊢
              have h2in : LowerV.u ⟨k - 2, by omega⟩ ∈ S :=
                (harc2_all (2 * k - 1) (by omega) (by omega)).mp hxS
              simp [h2in]
            · left
              have hj : j = ⟨1, by omega⟩ := by
                ext; rw [Fin.val_sub] at h; dsimp only at h ⊢
                have := j.isLt
                rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt this] at h; exact h
              rw [hj] at hxS ⊢; simp [hxS]
          | wLast _ =>
            rcases hadj with h | h
            · rw [baseLowerAdjHalf_u_wLast] at h; dsimp only at h; omega
            · exact h.elim
          | wMid _ _ => rcases hadj with h | h <;> exact h.elim
          | v0 _ _ => rcases hadj with h | h <;> exact h.elim
          | vLast _ _ => rcases hadj with h | h <;> exact h.elim
        · rintro (⟨p, ⟨_, hp⟩, rfl⟩ | (h1 | h2))
          · exact hp
          · split_ifs at h1 with h1S
            · rw [Finset.mem_singleton.mp h1]; exact (harc1_ends h1S).1
            · simp at h1
          · split_ifs at h2 with h2S
            · rw [Finset.mem_singleton.mp h2]; exact (harc2_ends h2S).1
            · simp at h2
      have hA : A.card = (S_S.filter fun p ↦ LowerV.s p ∈ cycN (.u ⟨0, by omega⟩)).card :=
        Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)
      have hB : B.card = c1 + c2 := by
        dsimp only [B, c1, c2]
        split_ifs with h1 h2
        · rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_singleton, ne_eq, LowerV.u.injEq, Fin.mk.injEq]; omega)]
          simp
        · simp
        · simp
        · simp
      rw [hcyc_eq, Finset.card_union_of_disjoint hAB, hA, hB] at hcard2
      change (S_S.filter fun p ↦ LowerV.s p ∈ cycN (.u ⟨0, by omega⟩)).card + c1 + c2 = 2 * c0
      simp only [c0, h0, ↓reduceIte]; omega
    · have h1_not : LowerV.u ⟨1, by omega⟩ ∉ S := fun h1 ↦ h0 (hcycN_memS (harc1_ends h1).1).1
      have h2_not : LowerV.u ⟨k - 2, by omega⟩ ∉ S := fun h2 ↦ h0 (hcycN_memS (harc2_ends h2).1).1
      have hd0 : (S_S.filter fun p ↦ LowerV.s p ∈ cycN (.u ⟨0, by omega⟩)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ hmem; exact h0 (hcycN_memS hmem).1
      rw [hd0]; simp [h0, h1_not, h2_not]
  · by_cases h3 : LowerV.u ⟨k - 3, by omega⟩ ∈ S
    · have hcard2 := hcycN_card h3
      let A : Finset (LowerV k Idx E L) :=
        (W_S.filter fun q ↦ LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩)).image LowerV.wLast
      let B : Finset (LowerV k Idx E L) :=
        (if LowerV.u ⟨1, by omega⟩ ∈ S then {.u ⟨k - 4, by omega⟩} else ∅) ∪
        (if LowerV.u ⟨k - 2, by omega⟩ ∈ S then {.u ⟨k - 2, by omega⟩} else ∅)
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hxA
        simp only [B, Finset.mem_union] at hxB
        rcases hxB with h | h <;> split_ifs at h <;> simp at h
      have hcyc_eq : cycN (.u ⟨k - 3, by omega⟩) = A ∪ B := by
        ext x
        simp only [Finset.mem_union, A, B, Finset.mem_image, Finset.mem_filter, W_S,
          Finset.mem_univ, true_and]
        constructor
        · intro hx
          have hadj := (baseLowerGraph_adj_iff).mp (hcycN_adj hx)
          have hxS := (hcycN_memS hx).2
          cases x with
          | wLast q => exact Or.inl ⟨q, ⟨hxS, hx⟩, rfl⟩
          | u j =>
            right
            have hc : (SimpleGraph.cycleGraph (2 * k)).Adj ⟨k - 3, by omega⟩ j := by
              rcases hadj with h | h
              · exact h
              · exact h.symm
            rw [SimpleGraph.cycleGraph_adj'] at hc
            rcases hc with h | h
            · left
              have hj : j = ⟨k - 4, by omega⟩ := by
                ext; rw [Fin.val_sub] at h; dsimp only at h ⊢
                have := j.isLt
                by_cases hle : j.val ≤ k - 3
                · rw [show 2 * k - j.val + (k - 3) = 2 * k + (k - 3 - j.val) by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
              rw [hj] at hxS ⊢
              have h1in : LowerV.u ⟨1, by omega⟩ ∈ S :=
                (harc1_all (k - 4) (by omega) le_rfl).mp hxS
              simp [h1in]
            · right
              have hj : j = ⟨k - 2, by omega⟩ := by
                ext; rw [Fin.val_sub] at h; dsimp only at h ⊢
                have := j.isLt
                by_cases hle : k - 3 ≤ j.val
                · rw [show 2 * k - (k - 3) + j.val = 2 * k + (j.val - (k - 3)) by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
              rw [hj] at hxS ⊢; simp [hxS]
          | s _ =>
            rcases hadj with h | h
            · rw [baseLowerAdjHalf_u_s] at h; dsimp only at h; omega
            · exact h.elim
          | wMid _ _ => rcases hadj with h | h <;> exact h.elim
          | v0 _ _ => rcases hadj with h | h <;> exact h.elim
          | vLast _ _ => rcases hadj with h | h <;> exact h.elim
        · rintro (⟨q, ⟨_, hq⟩, rfl⟩ | (h1 | h2))
          · exact hq
          · split_ifs at h1 with h1S
            · rw [Finset.mem_singleton.mp h1]; exact (harc1_ends h1S).2
            · simp at h1
          · split_ifs at h2 with h2S
            · rw [Finset.mem_singleton.mp h2]; exact (harc2_ends h2S).2
            · simp at h2
      have hA : A.card = (W_S.filter fun q ↦ LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩)).card :=
        Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)
      have hB : B.card = c1 + c2 := by
        dsimp only [B, c1, c2]
        split_ifs with h1 h2
        · rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_singleton, ne_eq, LowerV.u.injEq, Fin.mk.injEq]; omega)]
          simp
        · simp
        · simp
        · simp
      rw [hcyc_eq, Finset.card_union_of_disjoint hAB, hA, hB] at hcard2
      change (W_S.filter fun q ↦ LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩)).card + c1 + c2 =
        2 * c3
      simp only [c3, h3, ↓reduceIte]; omega
    · have h1_not : LowerV.u ⟨1, by omega⟩ ∉ S := fun h1 ↦ h3 (hcycN_memS (harc1_ends h1).2).1
      have h2_not : LowerV.u ⟨k - 2, by omega⟩ ∉ S := fun h2 ↦ h3 (hcycN_memS (harc2_ends h2).2).1
      have hd0 : (W_S.filter fun q ↦ LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro q _ hmem; exact h3 (hcycN_memS hmem).1
      rw [hd0]; simp [h3, h1_not, h2_not]

private lemma lowerCyc_eq45 {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (baseLowerGraph k hk Idx E L)) :
    let S := lowerCycS f
    let S_S := Finset.univ.filter fun p : Idx ↦ LowerV.s p ∈ S
    let W_S := Finset.univ.filter fun q : Idx ↦ LowerV.wLast q ∈ S
    let E_S := Finset.univ.filter fun e : {pq : Idx × Idx // E pq.1 pq.2} ↦
      LowerV.wMid e ⟨0, by omega⟩ ∈ S
    2 * S_S.card =
      (S_S.filter fun p ↦ LowerV.s p ∈ lowerCycN f (.u ⟨0, by omega⟩)).card + E_S.card ∧
    2 * W_S.card =
      (W_S.filter fun q ↦ LowerV.wLast q ∈ lowerCycN f (.u ⟨k - 3, by omega⟩)).card + E_S.card := by
  classical
  obtain ⟨_, hcycN_symm, hcycN_adj, hcycN_memS, hcycN_card⟩ := lowerCyc_basic f
  obtain ⟨_, _, _, _, _, _, hwMid_all, hwMid_ends⟩ := lowerCyc_propagation f
  set S := lowerCycS f
  set cycN := lowerCycN f
  let S_S : Finset Idx := Finset.univ.filter fun p ↦ LowerV.s p ∈ S
  let W_S : Finset Idx := Finset.univ.filter fun q ↦ LowerV.wLast q ∈ S
  let E_S : Finset {pq : Idx × Idx // E pq.1 pq.2} :=
    Finset.univ.filter fun e ↦ LowerV.wMid e ⟨0, by omega⟩ ∈ S
  dsimp only
  constructor
  · have hsp : ∀ p ∈ S_S,
        (if LowerV.s p ∈ cycN (.u ⟨0, by omega⟩) then 1 else 0) +
          (E_S.filter fun e ↦ e.1.1 = p).card = 2 := by
      intro p hp
      have hpS : LowerV.s p ∈ S := (Finset.mem_filter.mp hp).2
      have h2 := hcycN_card hpS
      let A : Finset (LowerV k Idx E L) :=
        if LowerV.s p ∈ cycN (.u ⟨0, by omega⟩) then {.u ⟨0, by omega⟩} else ∅
      let B : Finset (LowerV k Idx E L) :=
        (E_S.filter fun e ↦ e.1.1 = p).image fun e ↦ LowerV.wMid e ⟨0, by omega⟩
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hxB
        dsimp only [A] at hxA; split_ifs at hxA <;> simp at hxA
      have hcyc_eq : cycN (.s p) = A ∪ B := by
        ext x
        simp only [Finset.mem_union, A, B, Finset.mem_image, Finset.mem_filter, E_S,
          Finset.mem_univ, true_and]
        constructor
        · intro hx
          have hadj := (baseLowerGraph_adj_iff).mp (hcycN_adj hx)
          have hxS := (hcycN_memS hx).2
          cases x with
          | u j =>
            rcases hadj with h | h
            · exact h.elim
            · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h
              rw [hj0] at hx ⊢
              left
              have hsym : LowerV.s p ∈ cycN (.u ⟨0, by omega⟩) := hcycN_symm.mp hx
              simp [hsym]
          | wMid e j =>
            rcases hadj with ⟨hep, hj0⟩ | h
            · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hj] at hxS ⊢
              exact Or.inr ⟨e, ⟨hxS, hep⟩, rfl⟩
            · exact h.elim
          | _ => rcases hadj with h | h <;> exact h.elim
        · rintro (hA | ⟨e, ⟨heS, rfl⟩, rfl⟩)
          · split_ifs at hA with hsym
            · rw [Finset.mem_singleton.mp hA]; exact hcycN_symm.mp hsym
            · simp at hA
          · exact (hwMid_ends e heS).1
      have hAcard : A.card = if LowerV.s p ∈ cycN (.u ⟨0, by omega⟩) then 1 else 0 := by
        dsimp only [A]; split_ifs <;> simp
      have hBcard : B.card = (E_S.filter fun e ↦ e.1.1 = p).card :=
        Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)
      rw [hcyc_eq, Finset.card_union_of_disjoint hAB, hAcard, hBcard] at h2
      exact h2
    have hsum := Finset.sum_congr rfl hsp
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hboole :
        (∑ p ∈ S_S, if LowerV.s p ∈ cycN (.u ⟨0, by omega⟩) then 1 else 0) =
          (S_S.filter fun p ↦ LowerV.s p ∈ cycN (.u ⟨0, by omega⟩)).card := by
      rw [Finset.card_filter]
    have hEsum : ∑ p ∈ S_S, (E_S.filter fun e ↦ e.1.1 = p).card = E_S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter, S_S, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨p, _, he, _⟩; exact he
        · intro he
          have heS : LowerV.wMid e ⟨0, by omega⟩ ∈ S := (Finset.mem_filter.mp he).2
          exact ⟨e.1.1, (hcycN_memS (hwMid_ends e heS).1).1, he, rfl⟩
      · intro p₁ _ p₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    change 2 * S_S.card = (S_S.filter fun p ↦ LowerV.s p ∈ cycN (.u ⟨0, by omega⟩)).card + E_S.card
    omega
  · have hwq : ∀ q ∈ W_S,
        (if LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩) then 1 else 0) +
          (E_S.filter fun e ↦ e.1.2 = q).card = 2 := by
      intro q hq
      have hqS : LowerV.wLast q ∈ S := (Finset.mem_filter.mp hq).2
      have h2 := hcycN_card hqS
      let A : Finset (LowerV k Idx E L) :=
        if LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩) then {.u ⟨k - 3, by omega⟩} else ∅
      let B : Finset (LowerV k Idx E L) :=
        (E_S.filter fun e ↦ e.1.2 = q).image fun e ↦ LowerV.wMid e ⟨k - 5, by omega⟩
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hxB
        dsimp only [A] at hxA; split_ifs at hxA <;> simp at hxA
      have hcyc_eq : cycN (.wLast q) = A ∪ B := by
        ext x
        simp only [Finset.mem_union, A, B, Finset.mem_image, Finset.mem_filter, E_S,
          Finset.mem_univ, true_and]
        constructor
        · intro hx
          have hadj := (baseLowerGraph_adj_iff).mp (hcycN_adj hx)
          have hxS := (hcycN_memS hx).2
          cases x with
          | u j =>
            rcases hadj with h | h
            · exact h.elim
            · have hj3 : j = ⟨k - 3, by omega⟩ := Fin.ext h
              rw [hj3] at hx ⊢
              left
              have hsym : LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩) := hcycN_symm.mp hx
              simp [hsym]
          | wMid e j =>
            rcases hadj with h | ⟨heq, hj5⟩
            · exact h.elim
            · have hj : j = ⟨k - 5, by omega⟩ := Fin.ext hj5
              rw [hj] at hxS ⊢
              exact Or.inr ⟨e, ⟨(hwMid_all e ⟨k - 5, by omega⟩).mp hxS, heq⟩, rfl⟩
          | _ => rcases hadj with h | h <;> exact h.elim
        · rintro (hA | ⟨e, ⟨heS, rfl⟩, rfl⟩)
          · split_ifs at hA with hsym
            · rw [Finset.mem_singleton.mp hA]; exact hcycN_symm.mp hsym
            · simp at hA
          · exact (hwMid_ends e heS).2
      have hAcard : A.card = if LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩) then 1 else 0 := by
        dsimp only [A]; split_ifs <;> simp
      have hBcard : B.card = (E_S.filter fun e ↦ e.1.2 = q).card :=
        Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)
      rw [hcyc_eq, Finset.card_union_of_disjoint hAB, hAcard, hBcard] at h2
      exact h2
    have hsum := Finset.sum_congr rfl hwq
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hboole :
        (∑ q ∈ W_S, if LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩) then 1 else 0) =
          (W_S.filter fun q ↦ LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩)).card := by
      rw [Finset.card_filter]
    have hEsum : ∑ q ∈ W_S, (E_S.filter fun e ↦ e.1.2 = q).card = E_S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter, W_S, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, _, he, _⟩; exact he
        · intro he
          have heS : LowerV.wMid e ⟨0, by omega⟩ ∈ S := (Finset.mem_filter.mp he).2
          exact ⟨e.1.2, (hcycN_memS (hwMid_ends e heS).2).1, he, rfl⟩
      · intro q₁ _ q₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    change 2 * W_S.card =
      (W_S.filter fun q ↦ LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩)).card + E_S.card
    omega

/-- **Uniqueness of `C*`** (Lemma 2 / Appendix A for `k ≥ 7`, Appendix B for `k = 6`):
In `baseLowerGraph k hk Idx E L` (`k ≥ 6`), assuming `E` has no `4`-cycle when `k = 6`, every
`2k`-cycle `f` has the same vertex set as the planted cycle `C* = baseLowerCycle k hk Idx E L`. -/
theorem baseLowerGraph_unique_cycle {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Finite Idx]
    {E : Idx → Idx → Prop} {L : ℕ}
    (hC4 : k = 6 → ∀ p₁ p₂ q₁ q₂ : Idx, p₁ ≠ p₂ → q₁ ≠ q₂ →
      E p₁ q₁ → E p₁ q₂ → E p₂ q₁ → ¬ E p₂ q₂)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (baseLowerGraph k hk Idx E L)) :
    Set.range f = Set.range (baseLowerCycle k hk Idx E L) := by
  classical
  have : Fintype Idx := Fintype.ofFinite Idx
  obtain ⟨hScard, _, hcycN_adj, hcycN_memS, hcycN_card⟩ := lowerCyc_basic f
  obtain ⟨_, _, harc1_all, _, harc2_all, _, _, hwMid_ends⟩ := lowerCyc_propagation f
  have heq1 := lowerCyc_eq1 f
  obtain ⟨heq2, heq3⟩ := lowerCyc_eq23 f
  obtain ⟨heq4, heq5⟩ := lowerCyc_eq45 f
  set S := lowerCycS f
  set cycN := lowerCycN f
  set c0 : ℕ := if LowerV.u ⟨0, by omega⟩ ∈ S then 1 else 0
  set c3 : ℕ := if LowerV.u ⟨k - 3, by omega⟩ ∈ S then 1 else 0
  set c1 : ℕ := if LowerV.u ⟨1, by omega⟩ ∈ S then 1 else 0
  set c2 : ℕ := if LowerV.u ⟨k - 2, by omega⟩ ∈ S then 1 else 0
  set S_S : Finset Idx := Finset.univ.filter fun p ↦ LowerV.s p ∈ S
  set W_S : Finset Idx := Finset.univ.filter fun q ↦ LowerV.wLast q ∈ S
  set E_S : Finset {pq : Idx × Idx // E pq.1 pq.2} :=
    Finset.univ.filter fun e ↦ LowerV.wMid e ⟨0, by omega⟩ ∈ S
  set dS_u0 : ℕ := (S_S.filter fun p ↦ LowerV.s p ∈ cycN (.u ⟨0, by omega⟩)).card
  set dW_u3 : ℕ := (W_S.filter fun q ↦ LowerV.wLast q ∈ cycN (.u ⟨k - 3, by omega⟩)).card
  have hdS_le : dS_u0 ≤ S_S.card := Finset.card_filter_le _ _
  have hdW_le : dW_u3 ≤ W_S.card := Finset.card_filter_le _ _
  have hc0_le : c0 ≤ 1 := by dsimp only [c0]; split_ifs <;> omega
  have hc3_le : c3 ≤ 1 := by dsimp only [c3]; split_ifs <;> omega
  have hc1_le : c1 ≤ 1 := by dsimp only [c1]; split_ifs <;> omega
  have hc2_le : c2 ≤ 1 := by dsimp only [c2]; split_ifs <;> omega
  by_cases hboth : c1 = 1 ∧ c2 = 1
  · have hc1_1 : c1 = 1 := hboth.1
    have hc2_1 : c2 = 1 := hboth.2
    have hc0_1 : c0 = 1 := by omega
    have hc3_1 : c3 = 1 := by omega
    have h1in : LowerV.u ⟨1, by omega⟩ ∈ S := by
      dsimp only [c1] at hc1_1; split_ifs at hc1_1 with h; exact h
    have h2in : LowerV.u ⟨k - 2, by omega⟩ ∈ S := by
      dsimp only [c2] at hc2_1; split_ifs at hc2_1 with h; exact h
    have h0in : LowerV.u ⟨0, by omega⟩ ∈ S := by
      dsimp only [c0] at hc0_1; split_ifs at hc0_1 with h; exact h
    have h3in : LowerV.u ⟨k - 3, by omega⟩ ∈ S := by
      dsimp only [c3] at hc3_1; split_ifs at hc3_1 with h; exact h
    have hUsub : Finset.univ.image (baseLowerCycle k hk Idx E L) ⊆ S := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [baseLowerCycle_apply]
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]; exact h0in
      · by_cases hj3 : j.val = k - 3
        · have hj : j = ⟨k - 3, by omega⟩ := Fin.ext hj3; rw [hj]; exact h3in
        · by_cases hj4 : j.val ≤ k - 4
          · exact (harc1_all j.val (by omega) hj4).mpr h1in
          · exact (harc2_all j.val (by omega) j.isLt).mpr h2in
    have hUcard : (Finset.univ.image (baseLowerCycle k hk Idx E L)).card = 2 * k := by
      have hcinj : Function.Injective (baseLowerCycle k hk Idx E L) :=
        fun _ _ h ↦ (baseLowerCycle k hk Idx E L).injective h
      rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_fin]
    have hSeq : Finset.univ.image (baseLowerCycle k hk Idx E L) = S :=
      Finset.eq_of_subset_of_card_le hUsub (by omega)
    ext x
    simp only [Set.mem_range]
    have hmem : x ∈ S ↔ x ∈ Finset.univ.image (baseLowerCycle k hk Idx E L) := by rw [hSeq]
    simpa [S, lowerCycS, Finset.mem_image] using hmem
  · exfalso
    obtain ⟨hc0_0, hc3_0, hc1_0, hc2_0, hE_eq⟩ :=
      solve_lower_eqs hk hc0_le hc3_le hc1_le hc2_le hdS_le hdW_le heq1 heq2 heq3 heq4 heq5 hboth
    have hE_pos : 0 < E_S.card := by
      by_contra h0; push Not at h0
      have : E_S.card = 0 := by omega
      rw [this] at hE_eq; omega
    have hS_pos : 0 < S_S.card := by omega
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hS_pos
    have hp₀_deg2 : (E_S.filter fun e ↦ e.1.1 = p₀).card = 2 := by
      have hp₀S : LowerV.s p₀ ∈ S := (Finset.mem_filter.mp hp₀).2
      have h2 := hcycN_card hp₀S
      have hnotu0 : LowerV.u ⟨0, by omega⟩ ∉ S := by
        dsimp only [c0] at hc0_0; split_ifs at hc0_0 with h; exact h
      have hsub : cycN (.s p₀) ⊆
          (E_S.filter fun e ↦ e.1.1 = p₀).image fun e ↦ LowerV.wMid e ⟨0, by omega⟩ := by
        intro x hx
        have hadj := (baseLowerGraph_adj_iff).mp (hcycN_adj hx)
        have hxS := (hcycN_memS hx).2
        cases x with
        | u j =>
          rcases hadj with h | h
          · exact h.elim
          · have hj : j = ⟨0, by omega⟩ := Fin.ext h; rw [hj] at hxS; exact absurd hxS hnotu0
        | wMid e j =>
          rcases hadj with ⟨rfl, hj0⟩ | h
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hj] at hxS ⊢
            exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, rfl⟩, rfl⟩
          · exact h.elim
        | _ => rcases hadj with h | h <;> exact h.elim
      have hle : 2 ≤ (E_S.filter fun e ↦ e.1.1 = p₀).card := by
        have := (Finset.card_le_card hsub).trans Finset.card_image_le
        omega
      have hge : (E_S.filter fun e ↦ e.1.1 = p₀).card ≤ 2 := by
        have hsub2 :
            ((E_S.filter fun e ↦ e.1.1 = p₀).image fun e ↦ LowerV.wMid e ⟨0, by omega⟩) ⊆
              cycN (.s p₀) := by
          intro x hx
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨heE, rfl⟩ := Finset.mem_filter.mp he
          exact (hwMid_ends e (Finset.mem_filter.mp heE).2).1
        have := Finset.card_le_card hsub2
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)] at this
        omega
      omega
    obtain ⟨e₁, he₁, e₂, he₂, hene⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (E_S.filter fun e ↦ e.1.1 = p₀).card)
    obtain ⟨he₁E, hep₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂E, hep₂⟩ := Finset.mem_filter.mp he₂
    have hqne : e₁.1.2 ≠ e₂.1.2 := fun hq ↦ hene (Subtype.ext (Prod.ext (hep₁.trans hep₂.symm) hq))
    have hq₁W : e₁.1.2 ∈ W_S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hcycN_memS (hwMid_ends e₁ (Finset.mem_filter.mp he₁E).2).2).1⟩
    have hq₂W : e₂.1.2 ∈ W_S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hcycN_memS (hwMid_ends e₂ (Finset.mem_filter.mp he₂E).2).2).1⟩
    have hW_ge2 : 2 ≤ W_S.card := Finset.one_lt_card.mpr ⟨_, hq₁W, _, hq₂W, hqne⟩
    have hE_ge4 : 4 ≤ E_S.card := by omega
    by_cases hk6 : k = 6
    · have hE4 : E_S.card = 4 := by rw [hk6] at hE_eq; omega
      have hS2 : S_S.card = 2 := by omega
      have hW2 : W_S.card = 2 := by omega
      obtain ⟨p₁, p₂, hpne, hSeq⟩ := Finset.card_eq_two.mp hS2
      obtain ⟨q₁, q₂, hqne', hWeq⟩ := Finset.card_eq_two.mp hW2
      let pairs : Finset (Idx × Idx) := E_S.image Subtype.val
      have hpair_sub : pairs ⊆ S_S ×ˢ W_S := by
        intro pq hpq
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpq
        have heS : LowerV.wMid e ⟨0, by omega⟩ ∈ S := (Finset.mem_filter.mp he).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcycN_memS (hwMid_ends e heS).1).1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcycN_memS (hwMid_ends e heS).2).1⟩⟩
      have hpair_card : pairs.card = 4 := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hE4]
      have hprod_card : (S_S ×ˢ W_S).card = 4 := by rw [Finset.card_product, hS2, hW2]
      have hpair_eq : pairs = S_S ×ˢ W_S := Finset.eq_of_subset_of_card_le hpair_sub (by omega)
      have hE_of_mem : ∀ p q, p ∈ S_S → q ∈ W_S → E p q := fun p q hp hq ↦ by
        have hmem : (p, q) ∈ pairs := by rw [hpair_eq]; exact Finset.mem_product.mpr ⟨hp, hq⟩
        obtain ⟨⟨⟨p', q'⟩, hE⟩, _, heq⟩ := Finset.mem_image.mp hmem
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hE
      have hp₁ : p₁ ∈ S_S := by rw [hSeq]; simp
      have hp₂ : p₂ ∈ S_S := by rw [hSeq]; simp
      have hq₁ : q₁ ∈ W_S := by rw [hWeq]; simp
      have hq₂ : q₂ ∈ W_S := by rw [hWeq]; simp
      exact hC4 hk6 p₁ p₂ q₁ q₂ hpne hqne'
        (hE_of_mem p₁ q₁ hp₁ hq₁) (hE_of_mem p₁ q₂ hp₁ hq₂)
        (hE_of_mem p₂ q₁ hp₂ hq₁) (hE_of_mem p₂ q₂ hp₂ hq₂)
    · have hmul4 : 4 * (k - 3) ≤ E_S.card * (k - 3) := Nat.mul_le_mul_right _ hE_ge4
      omega

/-- No vertex in `S` or `W` or internal path/leaf layers lies in any `2k`-cycle of
`baseLowerGraph`. -/
lemma baseLowerGraph_not_inCycle_of_not_u {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Finite Idx]
    {E : Idx → Idx → Prop} {L : ℕ}
    (hC4 : k = 6 → ∀ p₁ p₂ q₁ q₂ : Idx, p₁ ≠ p₂ → q₁ ≠ q₂ →
      E p₁ q₁ → E p₁ q₂ → E p₂ q₁ → ¬ E p₂ q₂)
    {v : LowerV k Idx E L} (hv : ∀ j : Fin (2 * k), v ≠ .u j) :
    ¬ InCycle (baseLowerGraph k hk Idx E L) (2 * k) v := by
  intro hin
  obtain ⟨f, hf⟩ := (inCycle_iff _ _ _).mp hin
  rw [baseLowerGraph_unique_cycle hC4 f] at hf
  obtain ⟨j, hj⟩ := hf
  rw [baseLowerCycle_apply] at hj
  exact hv j hj.symm

end UniqueCycle

end

end Papers.arxiv_2304_02360
