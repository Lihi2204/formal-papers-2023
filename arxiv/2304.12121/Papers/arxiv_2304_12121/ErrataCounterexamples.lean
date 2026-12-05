module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Došlić, Luka Podrug, "Sweet
   division problems: from chocolate bars to honeycomb strips and back", arXiv:2304.12121,
   https://arxiv.org/abs/2304.12121. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2304_12121.Defs
public import Papers.arxiv_2304_12121.HoneycombStrips

import Mathlib.Order.Partition.Finpartition
import TauCeti.Order.Partition.Finpartition

/-!
# Small-Length Honeycomb Strip Evaluations and Boundary Counterexamples

This module establishes exact small-length evaluations for honeycomb strip divisions and records
concrete counterexamples on `chocolateGraph`, `chocolateLinearGraph`, `honeycombGraph`, and
`(SimpleGraph.pathGraph n).square` witnessing the boundary and typographical discrepancies in the
compiled source text under standard Lean axioms.

## Main declarations

- **Small-length strip evaluations and strict subgraph witness**: `dHex_three_two`,
  `sHex_two_two`, `dHex_four_values`, `fig5_valid_hex_invalid_rect`.
- **Chocolate bar column binomial recurrence boundary witness**:
  `errata_rRect_binom_recurrence_k1_n1`, `errata_rRect_binom_recurrence_not_forall`.
- **Honeycomb separated-end recurrence boundary witness**:
  `errata_sHex_recurrence_n1_k2`, `errata_sHex_recurrence_not_forall`.
- **Honeycomb column binomial recurrence boundary witness**:
  `errata_dHex_binom_recurrence_n2_k2`, `errata_dHex_binom_recurrence_not_forall`.
- **Honeycomb gluing cross-term typographical witness**:
  `errata_dHexTotal_gluing_asymmetric_n2_m3`.
- **Square-of-path composition count typographical witnesses**:
  `errata_pathGraph_square_compositions_n3_k3`, `errata_pathGraph_square_compositions_n4_k3`,
  `errata_pathGraph_square_compositions_not_forall`.

## Source correspondence

Corresponds to the small-$n$ examples in Section 2 (`main.tex:350–361`, `\label{fig:grid n=4}`,
and `main.tex:528–560`, `\label{fig:valid and not valid division n=4}`) and the boundary/index
verifications for `\label{tm:binom recursion r_k(n)}` (`main.tex:618–623`),
`\label{tm:recursive s(n+1,k)}` (`main.tex:826–831`), `\label{tm:binom recursion d_k(n)}`
(`main.tex:1100–1105`), the gluing formula (`main.tex:1357`), and the final theorem of
Section 4 (`main.tex:1379–1383`) in `arXiv:2304.12121v1`.

## Formalization notes

See `README.md#formalization-notes` for full details on each discrepancy and its sharp
repair.
-/

public section

namespace Papers.arxiv_2304_12121

open Finset SimpleGraph

/-! ### 1. Small-Length Honeycomb Strip Evaluations and Strict Inclusion Witness -/

private theorem honeycombGraph_three_eq_top :
    honeycombGraph 3 = (⊤ : SimpleGraph (Fin 3)) := by
  ext u v
  rw [honeycombGraph_adj, top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  have hu := u.2
  have hv := v.2
  have hval : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
  omega

/-- A honeycomb strip of length `3` has exactly `3` divisions into `2` connected parts. -/
theorem dHex_three_two : dHex 3 2 = 3 := by
  have htot : dHexTotal 3 = 5 := by
    rw [dHexTotal_def, honeycombGraph_three_eq_top]
    exact card_compositions_top_fin_three
  have hsum := dHexTotal_eq_sum (n := 3) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hsum
  norm_num at hsum
  have h0 : dHex 3 0 = 0 := dHex_of_pos_zero (by omega)
  have h1 : dHex 3 1 = 1 := dHex_of_pos_one (by omega)
  have h3 : dHex 3 3 = 1 := dHex_self (by omega)
  omega

/-- A honeycomb strip of length `2` has exactly `1` division into `2` connected parts with the
two hexagons separated. -/
theorem sHex_two_two : sHex 2 2 = 1 := by
  have hle : sHex 2 2 ≤ dHex 2 2 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, sHex_ofNat, dHex_ofNat (by omega)]
    exact @Finset.card_filter_le _ ((honeycombGraph 2).compositionsExact Finset.univ 2)
      (LastTwoHexSeparated 2) (Classical.decPred _)
  let Pbot : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
  have hmem : Pbot ∈ @Finset.filter _ (LastTwoHexSeparated 2) (Classical.decPred _)
      ((honeycombGraph 2).compositionsExact Finset.univ 2) := by
    rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact]
    refine ⟨⟨isComposition_bot _ _, by rw [Finpartition.card_bot]; decide⟩, ⟨le_rfl, ?_⟩⟩
    have hp0 : Pbot.part (0 : Fin 2) = {0} := Finpartition.part_bot (Finset.mem_univ _)
    have hp1 : Pbot.part (1 : Fin 2) = {1} := Finpartition.part_bot (Finset.mem_univ _)
    change Pbot.part (0 : Fin 2) ≠ Pbot.part (1 : Fin 2)
    rw [hp0, hp1]
    decide
  have hpos : 1 ≤ sHex 2 2 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, sHex_ofNat]
    exact Finset.card_pos.mpr ⟨Pbot, hmem⟩
  have hd2 : dHex 2 2 = 1 := dHex_self (by omega)
  omega

private theorem connected_induce_honeycombGraph_four_iff {B : Finset (Fin 4)}
    (hB : B.Nonempty) :
    ((honeycombGraph 4).induce (B : Set (Fin 4))).Connected ↔ B ≠ {0, 3} := by
  refine ⟨fun hConn hEq ↦ ?_, fun hne ↦ ?_⟩
  · subst hEq
    have h0 : (0 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) := by decide
    have h3 : (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) := by decide
    rcases hConn ⟨0, h0⟩ ⟨3, h3⟩ with ⟨w⟩
    cases w with
    | @cons _ c _ hadj _ =>
      have hc : c.1 ∈ ({0, 3} : Finset (Fin 4)) := c.2
      have hadj' : (honeycombGraph 4).Adj 0 c.1 := hadj
      rw [honeycombGraph_adj] at hadj'
      have hdec : ∀ z : Fin 4, z ∈ ({0, 3} : Finset (Fin 4)) →
          ¬((0 : Fin 4) ≠ z ∧ ((0 : Fin 4).1 + 1 = z.1 ∨ z.1 + 1 = (0 : Fin 4).1 ∨
            (0 : Fin 4).1 + 2 = z.1 ∨ z.1 + 2 = (0 : Fin 4).1)) := by decide
      exact hdec c.1 hc hadj'
  · rcases hB with ⟨x₀, hx₀⟩
    refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨⟨x₀, hx₀⟩⟩⟩
    by_cases huv : u = v
    · subst huv; rfl
    · by_cases hadj : (honeycombGraph 4).Adj u.1 v.1
      · have hadj' : ((honeycombGraph 4).induce (B : Set (Fin 4))).Adj u v := hadj
        exact hadj'.reachable
      · have huve : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
        rw [honeycombGraph_adj] at hadj
        have hor : (u.1 = 0 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 0) := by
          have hdec : ∀ a b : Fin 4, a ≠ b →
              ¬(a ≠ b ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 ∨ a.1 + 2 = b.1 ∨ b.1 + 2 = a.1)) →
              (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by decide
          exact hdec u.1 v.1 huve hadj
        have hsub03 : ({0, 3} : Finset (Fin 4)) ⊆ B := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hor with ⟨hu0, hv3⟩ | ⟨hu3, hv0⟩ <;> rcases hz with rfl | rfl
          · exact hu0 ▸ u.2
          · exact hv3 ▸ v.2
          · exact hv0 ▸ v.2
          · exact hu3 ▸ u.2
        have hnotSub : ¬B ⊆ ({0, 3} : Finset (Fin 4)) :=
          fun hsub ↦ hne (Finset.Subset.antisymm hsub hsub03)
        rcases Finset.not_subset.mp hnotSub with ⟨w, hwB, hwnot⟩
        have hdec_adj : ∀ a b w : Fin 4, ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) →
            w ∉ ({0, 3} : Finset (Fin 4)) →
            (a ≠ w ∧ (a.1 + 1 = w.1 ∨ w.1 + 1 = a.1 ∨ a.1 + 2 = w.1 ∨ w.1 + 2 = a.1)) ∧
              (w ≠ b ∧ (w.1 + 1 = b.1 ∨ b.1 + 1 = w.1 ∨ w.1 + 2 = b.1 ∨ b.1 + 2 = w.1)) := by
          decide
        rcases hdec_adj u.1 v.1 w hor hwnot with ⟨huw, hwv⟩
        have h1 : ((honeycombGraph 4).induce (B : Set (Fin 4))).Adj u ⟨w, hwB⟩ :=
          (honeycombGraph_adj u.1 w).mpr huw
        have h2 : ((honeycombGraph 4).induce (B : Set (Fin 4))).Adj ⟨w, hwB⟩ v :=
          (honeycombGraph_adj w v.1).mpr hwv
        exact h1.reachable.trans h2.reachable

private theorem isComposition_honeycombGraph_four_iff
    {P : Finpartition (Finset.univ : Finset (Fin 4))} :
    (honeycombGraph 4).IsComposition P ↔ ∀ B ∈ P.parts, B ≠ {0, 3} := by
  rw [isComposition_iff]
  refine ⟨fun h B hB ↦ (connected_induce_honeycombGraph_four_iff
    (P.nonempty_of_mem_parts hB)).mp (h B hB),
    fun h B hB ↦ (connected_induce_honeycombGraph_four_iff
      (P.nonempty_of_mem_parts hB)).mpr (h B hB)⟩

private def minRep4 (P : Finpartition (Finset.univ : Finset (Fin 4))) (i : Fin 4) : Fin 4 :=
  (P.part i).min' ⟨i, P.mem_part_self.mpr (Finset.mem_univ i)⟩

private abbrev IsValidHex4Rep (k : ℕ) (f : Fin 4 → Fin 4) : Prop :=
  (∀ i, f (f i) = f i ∧ f i ≤ i) ∧
    #(Finset.univ.filter fun i ↦ f i = i) = k ∧
    ¬(f 3 = f 0 ∧ f 1 ≠ f 0 ∧ f 2 ≠ f 0)

private theorem part_eq_filter_minRep4 (P : Finpartition (Finset.univ : Finset (Fin 4)))
    (i : Fin 4) :
    P.part i = Finset.univ.filter (fun j ↦ minRep4 P j = minRep4 P i) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hj ↦ ?_, fun heq ↦ ?_⟩
  · have hpeq : P.part j = P.part i :=
      P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ j))
        (P.part_mem.mpr (Finset.mem_univ i)) (P.mem_part_self.mpr (Finset.mem_univ j)) hj
    simp [minRep4, hpeq]
  · have hmem_j : minRep4 P j ∈ P.part j :=
      Finset.min'_mem (P.part j) ⟨j, P.mem_part_self.mpr (Finset.mem_univ j)⟩
    have hmem_i : minRep4 P i ∈ P.part i :=
      Finset.min'_mem (P.part i) ⟨i, P.mem_part_self.mpr (Finset.mem_univ i)⟩
    rw [heq] at hmem_j
    have hpeq : P.part j = P.part i :=
      P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ j))
        (P.part_mem.mpr (Finset.mem_univ i)) hmem_j hmem_i
    rw [← hpeq]
    exact P.mem_part_self.mpr (Finset.mem_univ j)

private theorem filter_eq_pair03_iff (f : Fin 4 → Fin 4) (i : Fin 4) :
    Finset.univ.filter (fun j ↦ f j = f i) = {0, 3} ↔
      f 0 = f i ∧ f 3 = f 0 ∧ f 1 ≠ f 0 ∧ f 2 ≠ f 0 := by
  refine ⟨fun heq ↦ ?_, fun ⟨h0i, h30, h10, h20⟩ ↦ ?_⟩
  · have hm (x : Fin 4) : f x = f i ↔ x ∈ ({0, 3} : Finset (Fin 4)) := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
        Finset.ext_iff.mp heq x
    have h0 : f 0 = f i := (hm 0).mpr (by decide)
    have h3 : f 3 = f i := (hm 3).mpr (by decide)
    have h1 : f 1 ≠ f i := fun h ↦ absurd ((hm 1).mp h) (by decide)
    have h2 : f 2 ≠ f i := fun h ↦ absurd ((hm 2).mp h) (by decide)
    exact ⟨h0, h3.trans h0.symm, fun h ↦ h1 (h.trans h0), fun h ↦ h2 (h.trans h0)⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← h0i]
    fin_cases x <;> simp_all

private theorem card_compositionsExact_honeycombGraph_four (k : ℕ) :
    #((honeycombGraph 4).compositionsExact Finset.univ k) =
      #(Finset.univ.filter (IsValidHex4Rep k)) := by
  refine Finset.card_bij (fun P _ ↦ minRep4 P) ?_ ?_ ?_
  · intro P hP
    rw [mem_compositionsExact, isComposition_honeycombGraph_four_iff] at hP
    rcases hP with ⟨hcomp, hcard⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨fun i ↦ ?_, ?_, ?_⟩⟩
    · have hmem : minRep4 P i ∈ P.part i :=
        Finset.min'_mem (P.part i) ⟨i, P.mem_part_self.mpr (Finset.mem_univ i)⟩
      have hmem' : minRep4 P i ∈ Finset.univ.filter (fun j ↦ minRep4 P j = minRep4 P i) :=
        part_eq_filter_minRep4 P i ▸ hmem
      refine ⟨(Finset.mem_filter.mp hmem').2,
        Finset.min'_le (P.part i) i (P.mem_part_self.mpr (Finset.mem_univ i))⟩
    · rw [← hcard, ← Finpartition.card_filter_forall_mem_part_ge]
      refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hx y hy ↦ hx ▸ Finset.min'_le (P.part x) y hy, fun hx ↦ le_antisymm
        (Finset.min'_le (P.part x) x (P.mem_part_self.mpr (Finset.mem_univ x)))
        (hx _ (Finset.min'_mem (P.part x) ⟨x, P.mem_part_self.mpr (Finset.mem_univ x)⟩))⟩
    · intro hbad
      apply hcomp (P.part 0) (P.part_mem.mpr (Finset.mem_univ 0))
      rw [part_eq_filter_minRep4 P 0, filter_eq_pair03_iff]
      exact ⟨rfl, hbad⟩
  · intro P₁ _ P₂ _ heq
    exact Finpartition.ext_of_part fun i _ ↦ by
      rw [part_eq_filter_minRep4 P₁ i, part_eq_filter_minRep4 P₂ i, heq]
  · intro f hf
    rw [Finset.mem_filter] at hf
    rcases hf with ⟨_, hf_idem, hf_card, hf_comp⟩
    obtain ⟨Q, hQpart⟩ : ∃ Q : Finpartition (Finset.univ : Finset (Fin 4)),
        ∀ i : Fin 4, Q.part i = Finset.univ.filter (fun j ↦ f j = f i) := by
      let s : Setoid (Fin 4) := Setoid.ker f
      let _ : DecidableRel s.r := fun a b ↦ decEq (f a) (f b)
      refine ⟨Finpartition.ofSetoid s, fun i ↦ Finset.ext fun j ↦ ?_⟩
      rw [Finset.mem_filter]
      exact ⟨fun hj ↦ ⟨Finset.mem_univ _,
        ((Finpartition.mem_part_ofSetoid_iff_rel (s := s)).mp hj).symm⟩,
        fun ⟨_, hj⟩ ↦ (Finpartition.mem_part_ofSetoid_iff_rel (s := s)).mpr hj.symm⟩
    have hminQ : minRep4 Q = f := funext fun i ↦ by
      have hfi_mem : f i ∈ Q.part i := by
        rw [hQpart i, Finset.mem_filter]; exact ⟨Finset.mem_univ _, (hf_idem i).1⟩
      refine le_antisymm (Finset.min'_le (Q.part i) (f i) hfi_mem) ?_
      have hmin_mem : minRep4 Q i ∈ Q.part i :=
        Finset.min'_mem (Q.part i) ⟨i, Q.mem_part_self.mpr (Finset.mem_univ i)⟩
      rw [hQpart i, Finset.mem_filter] at hmin_mem
      exact hmin_mem.2.symm.trans_le (hf_idem (minRep4 Q i)).2
    refine ⟨Q, ?_, hminQ⟩
    rw [mem_compositionsExact, isComposition_honeycombGraph_four_iff]
    refine ⟨fun B hB ↦ ?_, ?_⟩
    · rcases Q.nonempty_of_mem_parts hB with ⟨i, hi⟩
      have hBeq : B = Q.part i :=
        Q.eq_of_mem_parts hB (Q.part_mem.mpr (Finset.mem_univ i)) hi
          (Q.mem_part_self.mpr (Finset.mem_univ i))
      rw [hBeq, hQpart i]
      exact fun heq03 ↦ hf_comp ((filter_eq_pair03_iff f i).mp heq03).2
    · rw [← hf_card, ← Finpartition.card_filter_forall_mem_part_ge]
      refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
      · have hfx_mem : f x ∈ Q.part x := by
          rw [hQpart x, Finset.mem_filter]; exact ⟨Finset.mem_univ _, (hf_idem x).1⟩
        exact le_antisymm (hf_idem x).2 (hx (f x) hfx_mem)
      · rw [hQpart x, Finset.mem_filter] at hy
        exact (hx.symm.trans hy.2.symm).trans_le (hf_idem y).2

private def repFn4 (t : Fin 2 × Fin 3 × Fin 4) : Fin 4 → Fin 4
  | 0 => 0
  | 1 => Fin.castLE (by decide) t.1
  | 2 => Fin.castLE (by decide) t.2.1
  | 3 => t.2.2

private theorem card_filter_repFn4_eq (k : ℕ) :
    #(Finset.univ.filter (fun t : Fin 2 × Fin 3 × Fin 4 ↦ IsValidHex4Rep k (repFn4 t))) =
      #(Finset.univ.filter (IsValidHex4Rep k)) := by
  refine Finset.card_bij (fun t _ ↦ repFn4 t)
    (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩) ?_ ?_
  · intro t₁ _ t₂ _ heq
    have h1 : (repFn4 t₁ 1).1 = (repFn4 t₂ 1).1 := congrArg Fin.val (congrFun heq 1)
    have h2 : (repFn4 t₁ 2).1 = (repFn4 t₂ 2).1 := congrArg Fin.val (congrFun heq 2)
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (congrFun heq 3))
  · intro f hf
    rw [Finset.mem_filter] at hf
    have hle : ∀ i : Fin 4, (f i).1 ≤ i.1 := fun i ↦ (hf.2.1 i).2
    let t : Fin 2 × Fin 3 × Fin 4 :=
      (⟨(f 1).1, by have := hle 1; omega⟩, ⟨(f 2).1, by have := hle 2; omega⟩, f 3)
    have hrep : repFn4 t = f := funext fun i ↦ by
      fin_cases i
      · exact Fin.ext (by have := hle 0; dsimp [repFn4]; omega)
      · rfl
      · rfl
      · rfl
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep.symm ▸ hf.2⟩, hrep⟩

/-- Exact division counts of a length-`4` honeycomb strip into `1`, `2`, `3`, and `4` connected
pieces: `dHex 4 1 = 1`, `dHex 4 2 = 6`, `dHex 4 3 = 5`, and `dHex 4 4 = 1`. -/
theorem dHex_four_values :
    dHex 4 1 = 1 ∧ dHex 4 2 = 6 ∧ dHex 4 3 = 5 ∧ dHex 4 4 = 1 := by
  have hk (k : ℕ) : dHex 4 (k : ℤ) =
      #(Finset.univ.filter (fun t : Fin 2 × Fin 3 × Fin 4 ↦ IsValidHex4Rep k (repFn4 t))) :=
    (dHex_ofNat (by omega) k).trans
      ((card_compositionsExact_honeycombGraph_four k).trans (card_filter_repFn4_eq k).symm)
  exact ⟨(hk 1).trans (by decide), (hk 2).trans (by decide),
    (hk 3).trans (by decide), (hk 4).trans (by decide)⟩

/-- The `3`-part partition `{{0}, {1, 2}, {3}}` of `Fin 4` is a valid composition of the length-`4`
honeycomb strip `honeycombGraph 4`, but not a valid composition of the linearly labeled `2 × 2`
chocolate bar `chocolateLinearGraph 2` because squares `1` and `2` lie on opposite diagonals. -/
theorem fig5_valid_hex_invalid_rect :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 4)),
      (honeycombGraph 4).IsComposition P ∧
        ¬(chocolateLinearGraph 2).IsComposition P ∧
        #P.parts = 3 := by
  let P : Finpartition (Finset.univ : Finset (Fin 4)) :=
    Finpartition.pairPartition Finset.univ 1 2 (Finset.subset_univ _)
  have hparts : P.parts = {{0}, {1, 2}, {3}} := by
    ext B
    rw [Finpartition.mem_parts_pairPartition]
    revert B
    decide
  refine ⟨P, ?_, ?_, by rw [hparts]; decide⟩
  · rw [isComposition_honeycombGraph_four_iff, hparts]
    decide
  · intro hrect
    have hmem12 : ({1, 2} : Finset (Fin 4)) ∈ P.parts := by
      rw [hparts]
      decide
    have hConn := hrect.connected_mem_parts hmem12
    have h1 : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
    have h2 : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
    rcases hConn ⟨1, h1⟩ ⟨2, h2⟩ with ⟨w⟩
    cases w with
    | @cons _ c _ hadj _ =>
      have hc : c.1 ∈ ({1, 2} : Finset (Fin 4)) := c.2
      have hadj' : (chocolateLinearGraph 2).Adj 1 c.1 := hadj
      rcases hadj' with ⟨_, u, v, huv, hu1, hvc⟩
      rw [chocolateGraph_adj] at huv
      have hu1' : chocolateVertexEquiv 2 u = 1 := hu1
      have hvc' : chocolateVertexEquiv 2 v = c.1 := hvc
      have hdec : ∀ (u v : Fin 2 × Fin 2) (z : Fin 4),
          z ∈ ({1, 2} : Finset (Fin 4)) →
          (((u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1) ∧ u.2 = v.2) ∨
            (u.1 = v.1 ∧ u.2 ≠ v.2)) →
          chocolateVertexEquiv 2 u = 1 → chocolateVertexEquiv 2 v = z → False := by decide
      exact hdec u v c.1 hc huv hu1' hvc'

/-! ### 2. Boundary and Typographical Counterexamples -/

/-- At `k = 1, n = 1`, the alternating binomial sum for `rRect` evaluates to `1` rather than `0`,
because `rRect 1 1 = 1` while `rRect 0 1 = 0`. -/
theorem errata_rRect_binom_recurrence_k1_n1 :
    ∑ j ∈ Finset.range (2 * 1),
      (-1 : ℤ) ^ j * ((2 * 1 - 1).choose j : ℤ) * (rRect (1 - j) 1 : ℤ) = 1 := by
  rw [show 2 * 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  have hr1 : rRect 1 1 = 1 := rRect_of_pos_one le_rfl
  have hr0 : rRect 0 1 = 0 := rRect_zero_of_ne (by omega)
  norm_num [hr1, hr0]

/-- The unguarded universal alternating binomial recurrence for `rRect` over all `n ≥ 1` and
`k ≥ 1` is refuted at `n = 1, k = 1`. -/
theorem errata_rRect_binom_recurrence_not_forall :
    ¬∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∑ j ∈ Finset.range (2 * k),
        (-1 : ℤ) ^ j * ((2 * k - 1).choose j : ℤ) * (rRect (n - j) k : ℤ) = 0 := by
  intro hall
  have h11 := hall 1 1 le_rfl le_rfl
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl, errata_rRect_binom_recurrence_k1_n1] at h11
  omega

/-- At `n = 1, k = 2`, the separated-end honeycomb count satisfies `sHex 2 2 = 1` whereas
`sHex 1 1 + 2 * sHex 1 2 - sHex 0 2 = 0`, showing that the homogeneous recurrence for `sHex`
requires `n ≥ 2`. -/
theorem errata_sHex_recurrence_n1_k2 :
    sHex (1 + 1) 2 = 1 ∧
      (sHex 1 (2 - 1) : ℤ) + 2 * sHex 1 2 - sHex (1 - 1) 2 = 0 := by
  refine ⟨sHex_two_two, ?_⟩
  simp [sHex_one, sHex_zero]

/-- The homogeneous recurrence for `sHex (n + 1) k` cannot hold universally for all `n ≥ 1`. -/
theorem errata_sHex_recurrence_not_forall :
    ¬∀ (n : ℕ) (k : ℤ), 1 ≤ n →
      (sHex (n + 1) k : ℤ) = sHex n (k - 1) + 2 * sHex n k - sHex (n - 1) k := by
  intro hall
  have h := hall 1 2 le_rfl
  rcases errata_sHex_recurrence_n1_k2 with ⟨hlhs, hrhs⟩
  rw [hlhs, hrhs] at h
  omega

/-- At `n = 2, m = 3`, `dHexTotal (2 + 3) = 34`, whereas the asymmetric printed cross-term
`2 * sHexTotal 2 * tHexTotal 3 + 2 * sHexTotal 2 * tHexTotal 3` (`main.tex:1357`) evaluates to
`32` instead of the symmetric `2 * sHexTotal 2 * tHexTotal 3 + 2 * tHexTotal 2 * sHexTotal 3`
(`34`). -/
theorem errata_dHexTotal_gluing_asymmetric_n2_m3 :
    dHexTotal (2 + 3) = 34 ∧
      dHexTotal 2 * dHexTotal 3 + 4 * sHexTotal 2 * sHexTotal 3 + tHexTotal 2 * tHexTotal 3 +
        2 * sHexTotal 2 * tHexTotal 3 + 2 * sHexTotal 2 * tHexTotal 3 = 32 := by
  have hd2 : dHexTotal 2 = 2 := dHexTotal_eq_fib (by omega)
  have hd3 : dHexTotal 3 = 5 := dHexTotal_eq_fib (by omega)
  have hd5 : dHexTotal 5 = 34 := dHexTotal_eq_fib (by omega)
  have hs2 : sHexTotal 2 = 1 := sHexTotal_eq_fib (by omega)
  have hs3 : sHexTotal 3 = 3 := sHexTotal_eq_fib (by omega)
  have ht2 : tHexTotal 2 = 1 := (tHexTotal_eq_dHexTotal_pred le_rfl).trans dHexTotal_one
  have ht3 : tHexTotal 3 = 2 := (tHexTotal_eq_dHexTotal_pred (by omega)).trans dHexTotal_two
  norm_num [hd2, hd3, hd5, hs2, hs3, ht2, ht3]

/-- For `n = 3, k = 3`, `(pathGraph 3).square` has `1` composition into `3` components whereas
`(3 + 3 - 2).choose (3 - 2) = 4`. -/
theorem errata_pathGraph_square_compositions_n3_k3 :
    #(((SimpleGraph.pathGraph 3).square).compositionsExact Finset.univ 3) = 1 ∧
      (3 + 3 - 2).choose (3 - 2) = 4 := by
  refine ⟨?_, by decide⟩
  rw [← honeycombGraph_def, ← dHex_ofNat (by omega)]
  exact dHex_self (by omega)

/-- For `n = 4, k = 3`, `(pathGraph 4).square` has `5` compositions into `3` components whereas
`(4 + 3 - 2).choose (4 - 2) = 10`. -/
theorem errata_pathGraph_square_compositions_n4_k3 :
    #(((SimpleGraph.pathGraph 4).square).compositionsExact Finset.univ 3) = 5 ∧
      (4 + 3 - 2).choose (4 - 2) = 10 := by
  refine ⟨?_, by decide⟩
  rw [← honeycombGraph_def, ← dHex_ofNat (by omega)]
  exact dHex_four_values.2.2.1

/-- The lower binomial parameter `n - 2` (in place of `n - k`) does not count `k`-component
compositions of `(pathGraph n).square`. -/
theorem errata_pathGraph_square_compositions_not_forall :
    ¬∀ n k : ℕ, 1 ≤ k → k ≤ n →
      #(((SimpleGraph.pathGraph n).square).compositionsExact Finset.univ k) =
        (n + k - 2).choose (n - 2) := by
  intro hall
  have h43 := hall 4 3 (by omega) (by omega)
  rcases errata_pathGraph_square_compositions_n4_k3 with ⟨hlhs, hrhs⟩
  rw [hlhs, hrhs] at h43
  omega

/-- At `n = 2, k = 2`, the alternating binomial sum for `dHex` evaluates to `1` rather than `0`,
because `dHex 2 2 = 1` while `dHex 1 2 = dHex 0 2 = 0`. -/
theorem errata_dHex_binom_recurrence_n2_k2 :
    ∑ j ∈ Finset.range (2 * 2),
      (-1 : ℤ) ^ j * ((2 * 2 - 1).choose j : ℤ) * (dHex (2 - j) 2 : ℤ) = 1 := by
  rw [show 2 * 2 = 4 from rfl, show 2 * 2 - 1 = 3 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hd22 : dHex 2 2 = 1 := dHex_self (by omega)
  have hd12 : dHex 1 2 = 0 := dHex_eq_zero_of_lt_of_pos le_rfl (by omega)
  have hd02 : dHex 0 2 = 0 := dHex_zero_of_ne_one (by omega)
  have hc1 : (Nat.choose 3 1 : ℤ) = 3 := by decide
  have hc2 : (Nat.choose 3 2 : ℤ) = 3 := by decide
  have hc3 : (Nat.choose 3 3 : ℤ) = 1 := by decide
  norm_num [hd22, hd12, hd02, hc1, hc2, hc3]

/-- The unguarded universal alternating binomial recurrence for `dHex` over all `n ≥ 1` and
`k ≥ 1` is refuted at `n = 2, k = 2`. -/
theorem errata_dHex_binom_recurrence_not_forall :
    ¬∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∑ j ∈ Finset.range (2 * k),
        (-1 : ℤ) ^ j * ((2 * k - 1).choose j : ℤ) * (dHex (n - j) k : ℤ) = 0 := by
  intro hall
  have h22 := hall 2 2 (by omega) (by omega)
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl, errata_dHex_binom_recurrence_n2_k2] at h22
  omega

end Papers.arxiv_2304_12121
