module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Josef Lauri, Xandru Mifsud,
   Raphael Yuster, Christina Zarb, "Flip colouring of graphs", arXiv:2312.08777 (v1),
   https://arxiv.org/abs/2312.08777v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08777.Defs
public import Mathlib.Combinatorics.SimpleGraph.Cayley

import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 (Foundations): Cayley Graph Geometry for $t$-Neighbourhood Flip Colourings

This module develops the binary vector space `ℤ₂^(2^s + s)`, the Cayley graph
`cayleyFlipGraph s = Cay(ℤ₂^(2^s + s), R ∪ B)` of Caro, Lauri, Mifsud, Yuster, and Zarb
(`arXiv:2312.08777v1`, Section 6.1), its exact graph distance formula from `0`, and the
translation-invariance of its colour degrees and closed `r`-neighbourhood colour counts.

## Main declarations

- `Papers.arxiv_2312_08777.BinVec`: Ambient vector space `Fin (2 ^ s + s) → ZMod 2`.
- `Papers.arxiv_2312_08777.cayleyFlipGraph`: The Cayley graph `Cay(ℤ₂^(2^s + s), R ∪ B)`.
- `Papers.arxiv_2312_08777.cayleyFlipColoring`: The 2-edge-colouring of `cayleyFlipGraph s`.
- `Papers.arxiv_2312_08777.edist_zero_cayleyFlipGraph`: Exact `edist` from `0` in
  `cayleyFlipGraph s`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2312_08777

/-- Ambient vector space `ℤ₂^(2^s + s)` used in Theorem 6.1. -/
abbrev BinVec (s : ℕ) := Fin (2 ^ s + s) → ZMod 2

/-- Predicate stating that the first `s` coordinates of `v` are zero. -/
def headZero {s : ℕ} (v : BinVec s) : Prop :=
  ∀ i : Fin (2 ^ s + s), i.val < s → v i = 0

instance instDecidableHeadZero {s : ℕ} (v : BinVec s) : Decidable (headZero v) :=
  inferInstanceAs (Decidable (∀ i : Fin (2 ^ s + s), i.val < s → v i = 0))

/-- Support of `v` on the last `2^s` coordinates `{s, ..., 2^s + s - 1}`. -/
def tailSupp {s : ℕ} (v : BinVec s) : Finset (Fin (2 ^ s)) :=
  Finset.univ.filter fun j : Fin (2 ^ s) ↦ v ⟨s + j.val, by omega⟩ ≠ 0

/-- Membership characterization for `tailSupp`. -/
@[simp]
lemma mem_tailSupp_iff {s : ℕ} {v : BinVec s} {j : Fin (2 ^ s)} :
    j ∈ tailSupp v ↔ v ⟨s + j.val, by omega⟩ ≠ 0 := by
  simp [tailSupp]

/-- Hamming weight of `v` on the last `2^s` coordinates. -/
def tailWeight {s : ℕ} (v : BinVec s) : ℕ :=
  #(tailSupp v)

/-- Definitional unfolding of `tailWeight`. -/
lemma tailWeight_def {s : ℕ} (v : BinVec s) : tailWeight v = #(tailSupp v) := rfl

lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

lemma add_self_binVec {s : ℕ} (v : BinVec s) : v + v = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (v i)

lemma neg_eq_self_binVec {s : ℕ} (v : BinVec s) : -v = v := by
  have h := add_self_binVec v
  exact neg_eq_iff_add_eq_zero.mpr h

lemma sub_eq_add_binVec {s : ℕ} (u v : BinVec s) : u - v = u + v := by
  rw [sub_eq_add_neg, neg_eq_self_binVec]

/-- Blue connecting set `B = span{e_0, ..., e_{s-1}} \ {0}` in `ℤ₂^(2^s + s)`. -/
def blueSet (s : ℕ) : Set (BinVec s) :=
  {v : BinVec s | ¬ headZero v ∧ tailWeight v = 0}

/-- Red connecting set `R = {e_s, ..., e_{2^s + s - 1}}` in `ℤ₂^(2^s + s)`. -/
def redSet (s : ℕ) : Set (BinVec s) :=
  {v : BinVec s | headZero v ∧ tailWeight v = 1}

/-- The Cayley graph `Cay(ℤ₂^(2^s + s), R ∪ B)` of Theorem 6.1. -/
def cayleyFlipGraph (s : ℕ) : SimpleGraph (BinVec s) :=
  SimpleGraph.addCayley (redSet s ∪ blueSet s)

/-- The 2-edge-colouring of `cayleyFlipGraph s` assigning colour `1` (red) when `headZero (u + v)`
and colour `0` (blue) otherwise. -/
def cayleyFlipColoring (s : ℕ) : (cayleyFlipGraph s).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk (fun u v _ ↦ if headZero (u + v) then 1 else 0) (fun u v _ ↦ by
    simp [add_comm u v])

lemma cayleyFlipGraph_adj_iff {s : ℕ} (u v : BinVec s) :
    (cayleyFlipGraph s).Adj u v ↔
      (headZero (u + v) ∧ tailWeight (u + v) = 1) ∨
      (¬ headZero (u + v) ∧ tailWeight (u + v) = 0) := by
  rw [cayleyFlipGraph, addCayley_adj]
  · simp only [Set.mem_union, redSet, blueSet, Set.mem_ofPred_eq, neg_eq_self_binVec,
      add_comm v u, or_self, and_iff_right_iff_imp]
    rintro (⟨h0, hw⟩ | ⟨h0, _⟩) rfl
    · simp [tailWeight, tailSupp, CharTwo.add_self_eq_zero] at hw
    · exact h0 fun i _ ↦ CharTwo.add_self_eq_zero (u i)

lemma headZero_add_iff {s : ℕ} {u d : BinVec s} (hd : headZero d) :
    headZero (u + d) ↔ headZero u := by
  constructor
  · intro hud i hi
    have h1 := hud i hi
    have h2 := hd i hi
    simp only [Pi.add_apply, h2, add_zero] at h1
    exact h1
  · intro hu i hi
    simp [Pi.add_apply, hu i hi, hd i hi]

lemma tailSupp_add_of_zero {s : ℕ} {u d : BinVec s} (hd : tailWeight d = 0) :
    tailSupp (u + d) = tailSupp u := by
  ext j
  simp only [tailWeight, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    tailSupp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Decidable.not_not] at hd ⊢
  simp [Pi.add_apply, hd j]

lemma tailSupp_add_of_one {s : ℕ} {u d : BinVec s} (hd : tailWeight d = 1) :
    ∃ j₀ : Fin (2 ^ s),
      (j₀ ∈ tailSupp u ∧ tailSupp (u + d) = (tailSupp u).erase j₀) ∨
      (j₀ ∉ tailSupp u ∧ tailSupp (u + d) = insert j₀ (tailSupp u)) := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hd
  refine ⟨j₀, ?_⟩
  have hd_at : ∀ j : Fin (2 ^ s), d ⟨s + j.val, by omega⟩ = if j = j₀ then 1 else 0 := by
    intro j
    have hmem : j ∈ tailSupp d ↔ j = j₀ := by rw [hj₀, Finset.mem_singleton]
    simp only [tailSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    split_ifs with h
    · exact zmod2_eq_one_of_ne_zero (hmem.mpr h)
    · by_contra hne
      exact h (hmem.mp hne)
  by_cases hu0 : j₀ ∈ tailSupp u
  · left
    refine ⟨hu0, ?_⟩
    ext j
    simp only [tailSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Pi.add_apply, hd_at] at hu0 ⊢
    split_ifs with h
    · subst h
      have hu1 : u ⟨s + j.val, by omega⟩ = 1 := zmod2_eq_one_of_ne_zero hu0
      simp only [hu1, ne_eq, not_true_eq_false, false_and, iff_false, Decidable.not_not]
      decide
    · simp [h]
  · right
    refine ⟨hu0, ?_⟩
    ext j
    simp only [tailSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Pi.add_apply, hd_at] at hu0 ⊢
    push Not at hu0
    split_ifs with h
    · subst h
      simp [hu0]
    · simp [h]

private lemma walk_lower_bound {s : ℕ} {x : BinVec s} (p : (cayleyFlipGraph s).Walk 0 x) :
    tailWeight x ≤ p.length ∧ (¬ headZero x → tailWeight x + 1 ≤ p.length) := by
  have hgen : ∀ {u v : BinVec s} (q : (cayleyFlipGraph s).Walk u v),
      tailWeight v ≤ tailWeight u + q.length ∧
      (¬ headZero v → headZero u → tailWeight v + 1 ≤ tailWeight u + q.length) := by
    intro u v q
    induction q with
    | nil =>
      simp only [Walk.length_nil, Nat.add_zero]
      exact ⟨le_rfl, fun h1 h2 ↦ False.elim (h1 h2)⟩
    | @cons a b c hab r ih =>
      simp only [Walk.length_cons]
      rcases ih with ⟨ih1, ih2⟩
      rw [cayleyFlipGraph_adj_iff] at hab
      have hb_eq : b = a + (a + b) := by
        rw [← add_assoc, add_self_binVec, zero_add]
      rcases hab with ⟨hd0, hdw⟩ | ⟨hd0, hdw⟩
      · have hhead : headZero b ↔ headZero a := by
          rw [hb_eq]
          exact headZero_add_iff hd0
        obtain ⟨j₀, ⟨_, her⟩ | ⟨hnot, hins⟩⟩ := tailSupp_add_of_one (u := a) hdw
        · have hwb : tailWeight b ≤ tailWeight a := by
            rw [hb_eq, tailWeight, her]
            exact Finset.card_erase_le
          refine ⟨by omega, fun hnc ha ↦ ?_⟩
          have := ih2 hnc (hhead.mpr ha)
          omega
        · have hwb : tailWeight b ≤ tailWeight a + 1 := by
            rw [hb_eq, tailWeight, hins, Finset.card_insert_of_notMem hnot]
            rfl
          refine ⟨by omega, fun hnc ha ↦ ?_⟩
          have := ih2 hnc (hhead.mpr ha)
          omega
      · have hwb : tailWeight b = tailWeight a := by
          rw [hb_eq, tailWeight, tailSupp_add_of_zero hdw]
          rfl
        refine ⟨by omega, fun hnc _ ↦ ?_⟩
        omega
  rcases hgen p with ⟨h1, h2⟩
  simp only [tailWeight, tailSupp, Pi.zero_apply, ne_eq, not_true_eq_false, Finset.filter_false,
    Finset.card_empty, Nat.zero_add] at h1 h2
  exact ⟨h1, fun hn ↦ h2 hn fun _ _ ↦ rfl⟩

/-- Head projection of `x : BinVec s` (retaining coordinates `< s`, zeroing coordinates `≥ s`). -/
private def headProj {s : ℕ} (x : BinVec s) : BinVec s :=
  fun i ↦ if i.val < s then x i else 0

private lemma walk_upper_bound_of_headZero {s : ℕ} {x : BinVec s} (hx : headZero x) :
    ∃ p : (cayleyFlipGraph s).Walk 0 x, p.length ≤ tailWeight x := by
  suffices h : ∀ (w : ℕ) (y : BinVec s), headZero y → tailWeight y = w →
      ∃ p : (cayleyFlipGraph s).Walk 0 y, p.length ≤ w from h (tailWeight x) x hx rfl
  intro w
  induction w with
  | zero =>
    intro y hy hw
    have hy0 : y = 0 := by
      ext i
      by_cases hi : i.val < s
      · exact hy i hi
      · have hmem : (⟨i.val - s, by omega⟩ : Fin (2 ^ s)) ∉ tailSupp y := by
          simp [tailWeight, Finset.card_eq_zero] at hw
          simp [hw]
        simp only [tailSupp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Decidable.not_not] at hmem
        convert hmem using 2
        ext; simp; omega
    subst hy0
    exact ⟨.nil, le_rfl⟩
  | succ w ih =>
    intro y hy hw
    have hpos : 0 < #(tailSupp y) := by
      change #(tailSupp y) = w + 1 at hw
      omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
    let d : BinVec s := Pi.single ⟨s + j₀.val, by omega⟩ 1
    let y' : BinVec s := y + d
    have hd_head : headZero d := by
      intro i hi
      have hne : (⟨s + j₀.val, by omega⟩ : Fin (2 ^ s + s)) ≠ i :=
        Fin.ne_of_val_ne (by simp; omega)
      simp [d, Pi.single_eq_of_ne' hne]
    have hd_wt : tailWeight d = 1 := by
      have heq : tailSupp d = {j₀} := by
        ext j
        simp only [tailSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          d, Pi.single_apply, Fin.mk.injEq, Nat.add_left_cancel_iff]
        split_ifs with h
        · simp [Fin.ext h]
        · simp [show j ≠ j₀ from fun h' ↦ h (congr_arg Fin.val h')]
      simp [tailWeight, heq]
    have hy'_head : headZero y' := (headZero_add_iff hd_head).mpr hy
    have hy'_wt : tailWeight y' = w := by
      have heq : tailSupp y' = (tailSupp y).erase j₀ := by
        ext j
        simp only [y', tailSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Pi.add_apply, d, Pi.single_apply, Fin.mk.injEq, Nat.add_left_cancel_iff] at hj₀ ⊢
        split_ifs with h
        · have hjeq : j = j₀ := Fin.ext h
          subst hjeq
          have hy1 : y ⟨s + j.val, by omega⟩ = 1 := zmod2_eq_one_of_ne_zero hj₀
          simp only [hy1, ne_eq, not_true_eq_false, false_and, iff_false, Decidable.not_not]
          decide
        · simp [show j ≠ j₀ from fun h' ↦ h (congr_arg Fin.val h')]
      rw [tailWeight, heq, Finset.card_erase_of_mem hj₀]
      simp [tailWeight] at hw
      omega
    obtain ⟨p', hp'⟩ := ih y' hy'_head hy'_wt
    have hadj : (cayleyFlipGraph s).Adj y' y := by
      rw [cayleyFlipGraph_adj_iff]
      left
      have hsum : y' + y = d := by
        simp only [y']
        rw [add_comm y d, add_assoc, add_self_binVec, add_zero]
      rw [hsum]
      exact ⟨hd_head, hd_wt⟩
    exact ⟨p'.append (Walk.cons hadj Walk.nil), by simp; omega⟩

/-- Exact extended distance from `0` to `x` in `cayleyFlipGraph s`. -/
lemma edist_zero_cayleyFlipGraph {s : ℕ} (x : BinVec s) :
    (cayleyFlipGraph s).edist 0 x =
      if headZero x then (tailWeight x : ℕ∞) else ((tailWeight x + 1 : ℕ) : ℕ∞) := by
  split_ifs with hx
  · refine le_antisymm ?_ ?_
    · obtain ⟨p, hp⟩ := walk_upper_bound_of_headZero hx
      exact le_trans p.edist_le (Nat.cast_le.mpr hp)
    · rw [edist_eq_sInf, le_sInf_iff]
      rintro _ ⟨p, rfl⟩
      exact Nat.cast_le.mpr (walk_lower_bound p).1
  · refine le_antisymm ?_ ?_
    · let h : BinVec s := headProj x
      have hh0 : (cayleyFlipGraph s).Adj 0 h := by
        rw [cayleyFlipGraph_adj_iff, zero_add]
        right
        refine ⟨fun hh ↦ hx fun i hi ↦ by simpa [h, headProj, hi] using hh i hi, ?_⟩
        simp [tailWeight, tailSupp, h, headProj]
      let t : BinVec s := x + h
      have ht_head : headZero t := by
        intro i hi
        simp [t, h, headProj, hi, CharTwo.add_self_eq_zero]
      have ht_wt : tailWeight t = tailWeight x := by
        have heq : tailSupp t = tailSupp x := by
          ext j
          simp [t, h, headProj, tailSupp]
        simp [tailWeight, heq]
      obtain ⟨p, hp⟩ := walk_upper_bound_of_headZero ht_head
      have hx_eq : x = h + t := by
        simp only [t]
        rw [add_comm x h, ← add_assoc, add_self_binVec, zero_add]
      have hadj_all : ∀ {a b : BinVec s}, (cayleyFlipGraph s).Adj a b →
          (cayleyFlipGraph s).Adj (h + a) (h + b) := by
        intro a b hab
        rw [cayleyFlipGraph_adj_iff] at hab ⊢
        have hsum : (h + a) + (h + b) = a + b := by
          calc (h + a) + (h + b) = (h + h) + (a + b) := by abel
            _ = a + b := by rw [add_self_binVec, zero_add]
        rwa [hsum]
      let p' : (cayleyFlipGraph s).Walk h x :=
        (Walk.map { toFun := fun v ↦ h + v, map_rel' := fun hab ↦ hadj_all hab } p).copy
          (add_zero h) hx_eq.symm
      let full : (cayleyFlipGraph s).Walk 0 x := Walk.cons hh0 p'
      have hlen : full.length ≤ tailWeight x + 1 := by
        simp only [full, p', Walk.length_cons, Walk.length_copy, Walk.length_map]
        omega
      exact le_trans full.edist_le (Nat.cast_le.mpr hlen)
    · rw [edist_eq_sInf, le_sInf_iff]
      rintro _ ⟨p, rfl⟩
      exact Nat.cast_le.mpr ((walk_lower_bound p).2 hx)

/-- Left translation `x ↦ v + x` is an automorphism of `cayleyFlipGraph s`. -/
def cayleyFlipTrans {s : ℕ} (v : BinVec s) : cayleyFlipGraph s ≃g cayleyFlipGraph s where
  toEquiv := Equiv.addLeft v
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_addLeft]
    rw [cayleyFlipGraph_adj_iff, cayleyFlipGraph_adj_iff]
    have hsum : (v + a) + (v + b) = a + b := by
      calc (v + a) + (v + b) = (v + v) + (a + b) := by abel
        _ = a + b := by rw [add_self_binVec, zero_add]
    rw [hsum]

lemma cayleyFlipColoring_trans {s : ℕ} (v a b : BinVec s)
    (hab : (cayleyFlipGraph s).Adj a b) :
    (cayleyFlipColoring s).get (v + a) (v + b) ((cayleyFlipTrans v).map_rel_iff.mpr hab) =
      (cayleyFlipColoring s).get a b hab := by
  change (if headZero ((v + a) + (v + b)) then (1 : Fin 2) else 0) =
    if headZero (a + b) then 1 else 0
  have hsum : (v + a) + (v + b) = a + b := by
    calc (v + a) + (v + b) = (v + v) + (a + b) := by abel
      _ = a + b := by rw [add_self_binVec, zero_add]
  rw [hsum]

lemma cayleyFlipGraph_mem_closedTNeigh_zero_iff {s : ℕ} (r : ℕ) (x : BinVec s) :
    x ∈ closedTNeigh (cayleyFlipGraph s) r 0 ↔
      tailWeight x < r ∨ (tailWeight x = r ∧ headZero x) := by
  rw [mem_closedTNeigh_iff, edist_zero_cayleyFlipGraph]
  split_ifs with hx
  · norm_cast; simp only [hx, and_true]; omega
  · simp only [hx, and_false, or_false]; exact Nat.cast_le

lemma cayleyFlipGraph_colorDeg_zero {s : ℕ} :
    colorDeg (cayleyFlipColoring s) 0 0 = 2 ^ s - 1 := by
  classical
  have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  rw [colorDeg_eq_degree, ← card_neighborFinset_eq_degree]
  let f : (Fin s → ZMod 2) → BinVec s := fun h i ↦ if hi : i.val < s then h ⟨i.val, hi⟩ else 0
  have hinj : Function.Injective f := by
    intro h₁ h₂ heq
    ext i
    have hi := i.isLt
    have h := congr_fun heq ⟨i.val, by omega⟩
    simp only [f, hi, ↓reduceDIte] at h
    exact h
  have heq_set : ((cayleyFlipColoring s).labelGraph 0).neighborFinset 0 =
      (Finset.univ.erase 0).image f := by
    ext x
    rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj]
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hadj, hcol⟩
      have hadj' := (cayleyFlipGraph_adj_iff 0 x).mp hadj
      rw [zero_add] at hadj'
      change (cayleyFlipColoring s).get 0 x hadj = 0 at hcol
      dsimp only [cayleyFlipColoring] at hcol
      rw [EdgeLabeling.get_mk, zero_add] at hcol
      rcases hadj' with ⟨h0, _⟩ | ⟨h0, hw⟩
      · simp [h0] at hcol
      · refine ⟨fun i ↦ x ⟨i.val, by have := i.isLt; omega⟩, ?_, ?_⟩
        · intro hzero
          apply h0
          intro i hi
          have := congr_fun hzero ⟨i.val, hi⟩
          simpa using this
        · ext i
          simp only [f]
          split_ifs with hi
          · rfl
          · simp only [tailWeight, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
              tailSupp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
              Decidable.not_not] at hw
            have h1 := hw ⟨i.val - s, by omega⟩
            convert h1.symm using 2
            ext; simp; omega
    · rintro ⟨h, hne, rfl⟩
      have hnot0 : ¬ headZero (f h) := by
        intro hh
        apply hne
        ext i
        have hi := i.isLt
        have := hh ⟨i.val, by omega⟩ hi
        simpa [f, hi] using this
      have hwt0 : tailWeight (f h) = 0 := by
        simp only [tailWeight, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
          tailSupp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Decidable.not_not, f]
        intro j
        simp
      have hadj : (cayleyFlipGraph s).Adj 0 (f h) := by
        rw [cayleyFlipGraph_adj_iff, zero_add]
        exact Or.inr ⟨hnot0, hwt0⟩
      refine ⟨hadj, ?_⟩
      change (cayleyFlipColoring s).get 0 (f h) hadj = 0
      dsimp only [cayleyFlipColoring]
      rw [EdgeLabeling.get_mk, zero_add]
      simp [hnot0]
  rw [heq_set, Finset.card_image_of_injective _ hinj,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

lemma cayleyFlipGraph_colorDeg_one {s : ℕ} :
    colorDeg (cayleyFlipColoring s) 1 0 = 2 ^ s := by
  classical
  rw [colorDeg_eq_degree, ← card_neighborFinset_eq_degree]
  let g : Fin (2 ^ s) → BinVec s := fun j ↦ Pi.single ⟨s + j.val, by omega⟩ 1
  have hinj : Function.Injective g := by
    intro j₁ j₂ heq
    have h := congr_fun heq ⟨s + j₂.val, by omega⟩
    simp only [g, Pi.single_apply, Fin.mk.injEq, Nat.add_left_cancel_iff] at h
    split_ifs at h with heq'
    · exact Fin.ext heq'.symm
    · simp at h
  have heq_set : ((cayleyFlipColoring s).labelGraph 1).neighborFinset 0 = Finset.univ.image g := by
    ext x
    rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hcol⟩
      have hadj' := (cayleyFlipGraph_adj_iff 0 x).mp hadj
      rw [zero_add] at hadj'
      change (cayleyFlipColoring s).get 0 x hadj = 1 at hcol
      dsimp only [cayleyFlipColoring] at hcol
      rw [EdgeLabeling.get_mk, zero_add] at hcol
      rcases hadj' with ⟨h0, hw⟩ | ⟨h0, _⟩
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hw
        refine ⟨j₀, ?_⟩
        ext i
        by_cases hi : i.val < s
        · have hne : (⟨s + j₀.val, by omega⟩ : Fin (2 ^ s + s)) ≠ i :=
            Fin.ne_of_val_ne (by simp; omega)
          simp [g, h0 i hi, Pi.single_eq_of_ne' hne]
        · let j : Fin (2 ^ s) := ⟨i.val - s, by omega⟩
          have hi_eq : i = ⟨s + j.val, by omega⟩ := by ext; simp [j]; omega
          rw [hi_eq]
          simp only [g, Pi.single_apply, Fin.mk.injEq, Nat.add_left_cancel_iff]
          split_ifs with hjj
          · have hmem : j ∈ tailSupp x := by rw [hj₀, Finset.mem_singleton]; exact Fin.ext hjj
            simp only [tailSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact (zmod2_eq_one_of_ne_zero hmem).symm
          · by_contra hne
            have hmem : j ∈ tailSupp x := by
              simp [tailSupp, Ne.symm hne]
            rw [hj₀, Finset.mem_singleton] at hmem
            exact hjj (congr_arg Fin.val hmem)
      · simp [h0] at hcol
    · rintro ⟨j₀, rfl⟩
      have h0 : headZero (g j₀) := by
        intro i hi
        have hne : (⟨s + j₀.val, by omega⟩ : Fin (2 ^ s + s)) ≠ i :=
          Fin.ne_of_val_ne (by simp; omega)
        simp [g, Pi.single_eq_of_ne' hne]
      have hw : tailWeight (g j₀) = 1 := by
        have heq : tailSupp (g j₀) = {j₀} := by
          ext j
          simp only [tailSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            g, Pi.single_apply, Fin.mk.injEq, Nat.add_left_cancel_iff]
          split_ifs with h
          · simp [Fin.ext h]
          · simp [show j ≠ j₀ from fun h' ↦ h (congr_arg Fin.val h')]
        simp [tailWeight, heq]
      have hadj : (cayleyFlipGraph s).Adj 0 (g j₀) := by
        rw [cayleyFlipGraph_adj_iff, zero_add]
        exact Or.inl ⟨h0, hw⟩
      refine ⟨hadj, ?_⟩
      change (cayleyFlipColoring s).get 0 (g j₀) hadj = 1
      dsimp only [cayleyFlipColoring]
      rw [EdgeLabeling.get_mk, zero_add]
      simp [h0]
  rw [heq_set, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma cayleyFlipGraph_colorDeg_all {s : ℕ} (v : BinVec s) (j : Fin 2) :
    colorDeg (cayleyFlipColoring s) j v = colorDeg (cayleyFlipColoring s) j 0 := by
  classical
  rw [colorDeg_eq_degree, colorDeg_eq_degree]
  let iso : (cayleyFlipColoring s).labelGraph j ≃g (cayleyFlipColoring s).labelGraph j :=
    { toEquiv := Equiv.addLeft v
      map_rel_iff' := by
        intro a b
        simp only [Equiv.coe_addLeft]
        rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]
        constructor
        · rintro ⟨hadj, hcol⟩
          have hadj' : (cayleyFlipGraph s).Adj a b := (cayleyFlipTrans v).map_rel_iff.mp hadj
          refine ⟨hadj', ?_⟩
          change (cayleyFlipColoring s).get a b hadj' = j
          rw [← cayleyFlipColoring_trans v a b hadj']
          exact hcol
        · rintro ⟨hadj, hcol⟩
          refine ⟨(cayleyFlipTrans v).map_rel_iff.mpr hadj, ?_⟩
          change (cayleyFlipColoring s).get (v + a) (v + b)
            ((cayleyFlipTrans v).map_rel_iff.mpr hadj) = j
          rw [cayleyFlipColoring_trans v a b hadj]
          exact hcol }
  have hd := iso.degree_eq 0
  have h0 : iso 0 = v := by
    change v + 0 = v
    exact add_zero v
  rw [h0] at hd
  exact hd

lemma cayleyFlipGraph_colorClosedTNeighEdges_trans {s : ℕ} (v : BinVec s) (j : Fin 2) (r : ℕ) :
    colorClosedTNeighEdges (cayleyFlipColoring s) j r v =
      colorClosedTNeighEdges (cayleyFlipColoring s) j r 0 := by
  classical
  rw [colorClosedTNeighEdges_eq_card_filter, colorClosedTNeighEdges_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.map (Equiv.addLeft (-v))) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_edgeFinset] at he ⊢
    induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.map_mk, Equiv.coe_addLeft, Sym2.mem_iff, forall_eq_or_imp,
        forall_eq, mem_closedTNeigh_iff] at he ⊢
      rw [mem_edgeSet, EdgeLabeling.labelGraph_adj] at he ⊢
      have hadj' : (cayleyFlipGraph s).Adj (-v + a) (-v + b) :=
        (cayleyFlipTrans (-v)).map_rel_iff.mpr he.1.1
      refine ⟨⟨hadj', (cayleyFlipColoring_trans (-v) a b he.1.1).trans he.1.2⟩, ?_, ?_⟩
      · have hd := (cayleyFlipTrans (-v)).edist_eq v a
        simpa [cayleyFlipTrans] using hd.trans_le he.2.1
      · have hd := (cayleyFlipTrans (-v)).edist_eq v b
        simpa [cayleyFlipTrans] using hd.trans_le he.2.2
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective (Equiv.addLeft (-v)).injective h
  · intro e he
    simp only [mem_filter, mem_edgeFinset] at he ⊢
    induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_closedTNeigh_iff] at he
      rw [mem_edgeSet, EdgeLabeling.labelGraph_adj] at he
      have hadj' : (cayleyFlipGraph s).Adj (v + a) (v + b) :=
        (cayleyFlipTrans v).map_rel_iff.mpr he.1.1
      refine ⟨s(v + a, v + b), ?_, ?_⟩
      · simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_closedTNeigh_iff]
        rw [mem_edgeSet, EdgeLabeling.labelGraph_adj]
        refine ⟨⟨hadj', (cayleyFlipColoring_trans v a b he.1.1).trans he.1.2⟩, ?_, ?_⟩
        · have hd := (cayleyFlipTrans v).edist_eq 0 a
          simpa [cayleyFlipTrans] using hd.trans_le he.2.1
        · have hd := (cayleyFlipTrans v).edist_eq 0 b
          simpa [cayleyFlipTrans] using hd.trans_le he.2.2
      · simp [Sym2.map_mk]

end Papers.arxiv_2312_08777
