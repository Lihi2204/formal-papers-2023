module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan E S, Soumen Maity, Abhishek
   Sahu, Saket Saurabh, "An Improved Exact Algorithm for Knot-Free Vertex Deletion",
   arXiv:2303.10866, https://arxiv.org/abs/2303.10866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10866.Auxiliary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Section 4 Subroutine Correctness and Neighborhood Lemmas (`arXiv:2303.10866`)

This module proves the correctness lemmas and structural bounds of Section 4 of
`arXiv:2303.10866` (`main.tex`), together with the sharp repairs
documented in `Papers/arxiv_2303_10866/README.md` (`## Formalization Notes`):

* `lemma_subroutine1`, `subroutine1_plainMinimal`: Lemma 1 (`lem:subroutine1`).
* `card_nbrs_inter_U_le_two`, `card_candSinkSet_le_two_of_three_le_card_reachSet`,
  `card_candSinkSet_le_two_of_undecided_nbr`, `card_candSinkSet_le_three_and_structure`:
  sharp classification repairing Lemma 2 (`lem:neighbourhood`) for solitary semi-decided 2-cycles.
* `exists_sink_mem_insert_candSinkSet`, `lemma_subroutine2`: Lemma 3 (`lem:subroutine2`).
* `pruneDominated`, `subroutine3_plainMinimal`, `lemma_subroutine3_kfvdOpt_of_mem_U`:
  sequential dominance pruning matching Algorithm 2 lines 264–266 and sharp repair of Lemma 4
  (`lem:subroutine3`).
* `subroutine4_forced_sink`, `lemma_subroutine4`, `subroutine4_empty_plainMinimal`:
  Lemma 5 (`lem:subroutine4`).
-/

public section

namespace Papers.arxiv_2303_10866

variable {V : Type*}

/-! ### Subroutine preconditions -/

/-- `D[W]` has no sources and no sinks (Subroutine 0 / Reduction Rules 2 and 3 are exhausted). -/
structure NoSourceSink (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) : Prop where
  /-- Every vertex in `W` has at least one in-neighbor in `W`. -/
  in_nonempty : ∀ v ∈ W, (inNbrs D W v).Nonempty
  /-- Every vertex in `W` has at least one out-neighbor in `W`. -/
  out_nonempty : ∀ v ∈ W, (outNbrs D W v).Nonempty

/-- Subroutine 1 is no longer applicable: every undecided vertex `v ∈ U` has `ψ(v) < 3.75`
(equivalently `4 * ψ(v) < 15`). -/
@[expose] def Sub1Done [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W U : Finset V) : Prop :=
  ∀ v ∈ U, drop4 D W U v < 15

/-! ### Lemma 1 (`lem:subroutine1`): Correctness of Subroutine 1 -/

/-- `Lemma 1` (`lem:subroutine1`): for any undecided vertex `x ∈ U ⊆ W`,
`KFVD(D[W], φ) = min (KFVD(D₁, φ₁) + |N⁺(x)|) (KFVD(D₂, φ₂))`
where `(D₁, φ₁) = update(D, φ, x, -)` and `(D₂, φ₂) = update(D, φ, -, {x})`. -/
theorem lemma_subroutine1 [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    {W U : Finset V} {x : V} (hU : U ⊆ W) (hxU : x ∈ U) :
    kfvdOpt D W U =
      min (kfvdOpt D (updateSink D W U x).1 (updateSink D W U x).2 + (outNbrs D W x).card)
        (kfvdOpt D W (U.erase x)) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · obtain ⟨S₁, hS₁, hcard₁⟩ :=
        exists_isOptimalFeasible D (updateSink D W U x).1 (updateSink D W U x).2
      have hfeas := prop2_backward_feasible hU hxU hS₁.feasible
      have hkf' : IsKFVDIn D (W \ reachSet D W x) S₁ := by
        rw [← updateSink_fst D W U x]
        exact hS₁.feasible.kfvd
      have hdisj := (prop2_backward_isKFVDIn (hU hxU) hkf').2.1
      calc kfvdOpt D W U ≤ (outNbrs D W x ∪ S₁).card := kfvdOpt_le_card hfeas
        _ = (outNbrs D W x).card + S₁.card := Finset.card_union_of_disjoint hdisj
        _ = kfvdOpt D (updateSink D W U x).1 (updateSink D W U x).2 + (outNbrs D W x).card := by
          rw [hcard₁, add_comm]
    · obtain ⟨S₂, hS₂, hcard₂⟩ := exists_isOptimalFeasible D W (U.erase x)
      rw [← hcard₂]
      exact kfvdOpt_le_card (isFeasible_mono_undecided (Finset.erase_subset x U) hS₂.feasible)
  · obtain ⟨S, hS, hcard⟩ := exists_isOptimalFeasible D W U
    by_cases hx_sink : IsSinkIn D (W \ S) x
    · have hcor := cor2_kfvdOpt_eq hU hS hx_sink
      rw [← hcard, hcor, add_comm]
      exact min_le_left _ _
    · have hfeas2 : IsFeasible D W (U.erase x) S :=
        ⟨hS.feasible.kfvd, fun s hs ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hx_sink (h ▸ hs), hS.feasible.sinks_mem s hs⟩⟩
      calc min (kfvdOpt D (updateSink D W U x).1 (updateSink D W U x).2 + (outNbrs D W x).card)
            (kfvdOpt D W (U.erase x))
          ≤ kfvdOpt D W (U.erase x) := min_le_right _ _
        _ ≤ S.card := kfvdOpt_le_card hfeas2
        _ = kfvdOpt D W U := hcard

/-- Plain-minimal branching soundness for Subroutine 1. -/
theorem subroutine1_plainMinimal [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {x : V}
    (hpm : IsPlainMinimalWithSinksIn D W U S) :
    (IsSinkIn D (W \ S) x ∧
      S = outNbrs D W x ∪ (S \ outNbrs D W x) ∧
      IsPlainMinimalWithSinksIn D (updateSink D W U x).1 (updateSink D W U x).2
        (S \ outNbrs D W x)) ∨
    IsPlainMinimalWithSinksIn D W (U.erase x) S := by
  by_cases hx : IsSinkIn D (W \ S) x
  · obtain ⟨hS_eq, _, hpm'⟩ := prop2_plainMinimal_forward hpm hx
    exact Or.inl ⟨hx, hS_eq, hpm'⟩
  · exact Or.inr ⟨hpm.minimalKFVD, fun s hs ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hx (h ▸ hs), hpm.sinks_mem s hs⟩⟩

/-! ### Lemma 2 (`lem:neighbourhood`): Sharp repair and 2-cycle classification -/

/-- Helper relating `phi4 (reachSet D W x) U` to counts of undecided and semi-decided vertices. -/
theorem phi4_reachSet_eq [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    {W U : Finset V} {x : V} (hxU : x ∈ U) (hxW : x ∈ W) :
    phi4 (reachSet D W x) U =
      4 + 4 * ((reachSet D W x ∩ U).erase x).card + (reachSet D W x \ U).card := by
  have hxR : x ∈ reachSet D W x := self_mem_reachSet hxW
  have hxRU : x ∈ reachSet D W x ∩ U := Finset.mem_inter.mpr ⟨hxR, hxU⟩
  have h1 : phi4 (reachSet D W x) U =
      3 * (U ∩ reachSet D W x).card + (reachSet D W x).card := by
    rw [phi4_congr_inter, phi4_eq_three_mul_card_add Finset.inter_subset_right]
  have h2 : (reachSet D W x \ U).card + (reachSet D W x ∩ U).card = (reachSet D W x).card :=
    Finset.card_sdiff_add_card_inter (reachSet D W x) U
  have h3 : ((reachSet D W x ∩ U).erase x).card + 1 = (reachSet D W x ∩ U).card := by
    rw [Finset.card_erase_of_mem hxRU]
    have hpos : 0 < (reachSet D W x ∩ U).card := Finset.card_pos.mpr ⟨x, hxRU⟩
    omega
  rw [Finset.inter_comm U (reachSet D W x)] at h1
  omega

/-- Every undecided vertex `x ∈ U` has at most `2` undecided neighbors when `Sub1Done` holds. -/
theorem card_nbrs_inter_U_le_two [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x : V}
    (hU : U ⊆ W) (hsub1 : Sub1Done D W U) (hxU : x ∈ U) :
    (nbrs D W x ∩ U).card ≤ 2 := by
  have hxW : x ∈ W := hU hxU
  have hsub : nbrs D W x ∩ U ⊆ (reachSet D W x ∩ U).erase x := by
    intro v hv
    rw [Finset.mem_inter] at hv
    have hv_ne : v ≠ x := by
      intro h
      subst h
      rcases (mem_nbrs_iff.mp hv.1).2 with h1 | h1 <;> exact irrefl v h1
    refine Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_inter.mpr ⟨?_, hv.2⟩⟩
    exact closedNbrs_subset_reachSet hxW (mem_closedNbrs_iff.mpr (Or.inr hv.1))
  have hcard : (nbrs D W x ∩ U).card ≤ ((reachSet D W x ∩ U).erase x).card :=
    Finset.card_le_card hsub
  have hdrop : drop4 D W U x < 15 := hsub1 x hxU
  rw [drop4_eq, phi4_reachSet_eq hxU hxW] at hdrop
  omega

/-- `𝒞ₓ` is contained in `((R(x) ∩ U) \ {x}) ∪ (R⁺(x) \ R(x))`. -/
theorem candSinkSet_subset_split [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x : V} (hxW : x ∈ W) :
    candSinkSet D W U x ⊆
      ((reachSet D W x ∩ U).erase x) ∪ (outReach D W U x \ reachSet D W x) := by
  intro s hs
  have hsU : s ∈ U := candSinkSet_subset_U D W U x hs
  have hs_ne : s ≠ x := fun h ↦ not_mem_candSinkSet_self W U x (h ▸ hs)
  have hmem := candSinkSet_subset_inNbrs_union_outReach hxW hs
  by_cases hsR : s ∈ reachSet D W x
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hs_ne, Finset.mem_inter.mpr ⟨hsR, hsU⟩⟩)
  · rcases Finset.mem_union.mp hmem with h_in | h_or
    · exact (hsR (inNbrs_subset_reachSet hxW h_in)).elim
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h_or, hsR⟩)

/-- Sharp repair of `Lemma 2` (`lem:neighbourhood`), Case `|R(x)| ≥ 3`:
if `ψ(x) < 3.75` and `|R(x)| ≥ 3`, then `|𝒞ₓ| ≤ 2`. -/
theorem card_candSinkSet_le_two_of_three_le_card_reachSet [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W U : Finset V} {x : V}
    (hU : U ⊆ W) (hsub1 : Sub1Done D W U) (hxU : x ∈ U)
    (hR3 : 3 ≤ (reachSet D W x).card) :
    (candSinkSet D W U x).card ≤ 2 := by
  have hxW : x ∈ W := hU hxU
  have hxR : x ∈ reachSet D W x := self_mem_reachSet hxW
  have hxRU : x ∈ reachSet D W x ∩ U := Finset.mem_inter.mpr ⟨hxR, hxU⟩
  let a := ((reachSet D W x ∩ U).erase x).card
  let b := (outReach D W U x \ reachSet D W x).card
  let c := (reachSet D W x \ U).card
  have hR_card : (reachSet D W x).card = 1 + a + c := by
    have h2 : c + (reachSet D W x ∩ U).card = (reachSet D W x).card :=
      Finset.card_sdiff_add_card_inter (reachSet D W x) U
    have h3 : a + 1 = (reachSet D W x ∩ U).card := by
      change ((reachSet D W x ∩ U).erase x).card + 1 = _
      rw [Finset.card_erase_of_mem hxRU]
      have hpos : 0 < (reachSet D W x ∩ U).card := Finset.card_pos.mpr ⟨x, hxRU⟩
      omega
    omega
  have hdrop : 4 + 4 * a + c + 3 * b < 15 := by
    have h := hsub1 x hxU
    rw [drop4_eq, phi4_reachSet_eq hxU hxW] at h
    exact h
  have hC_le : (candSinkSet D W U x).card ≤ a + b := by
    calc (candSinkSet D W U x).card
        ≤ (((reachSet D W x ∩ U).erase x) ∪ (outReach D W U x \ reachSet D W x)).card :=
          Finset.card_le_card (candSinkSet_subset_split hxW)
      _ ≤ a + b := Finset.card_union_le _ _
  omega

/-- Helper: when `reachSet D W x = {x, y}` with `y ∈ U` and `Sub1Done` holds,
`outReach D W U x \ reachSet D W x` has cardinality at most `1`. -/
private theorem card_outReach_sdiff_le_one_of_two_cycle_U [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W U : Finset V} {x y : V}
    (hU : U ⊆ W) (hsub1 : Sub1Done D W U) (hxU : x ∈ U) (hyU : y ∈ U) (hxy : y ≠ x)
    (hR_eq : reachSet D W x = {x, y}) (hxy_out : y ∈ outNbrs D W x)
    (hyx_out : x ∈ outNbrs D W y) :
    (outReach D W U x \ reachSet D W x).card ≤ 1 := by
  by_contra hge
  push Not at hge
  obtain ⟨s₁, hs₁, s₂, hs₂, hs_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < _)
  have hs₁_or : s₁ ∈ outReach D W U x := (Finset.mem_sdiff.mp hs₁).1
  have hs₁_notR : s₁ ∉ reachSet D W x := (Finset.mem_sdiff.mp hs₁).2
  have hs₂_or : s₂ ∈ outReach D W U x := (Finset.mem_sdiff.mp hs₂).1
  have hs₂_notR : s₂ ∉ reachSet D W x := (Finset.mem_sdiff.mp hs₂).2
  have hs₁U : s₁ ∈ U := (mem_outReach_iff.mp hs₁_or).1
  have hs₂U : s₂ ∈ U := (mem_outReach_iff.mp hs₂_or).1
  have hreach_y : ∀ s ∈ outReach D W U x \ reachSet D W x, s ∈ outReach D W U y := by
    intro s hs
    have hs_or := (Finset.mem_sdiff.mp hs).1
    have hs_notR := (Finset.mem_sdiff.mp hs).2
    have hsU := (mem_outReach_iff.mp hs_or).1
    have hx_in := (mem_outReach_iff.mp hs_or).2
    have ⟨hsW, hpath⟩ := mem_inReach_iff.mp hx_in
    have hx_ne_s : x ≠ s := fun h ↦ hs_notR (h ▸ self_mem_reachSet (hU hxU))
    obtain ⟨w, hw_mem, hadj_xw, hrest⟩ := exists_step_of_reachesIn_ne hpath hx_ne_s
    have hwW : w ∈ W := (Finset.mem_sdiff.mp hw_mem).1
    have hw_out : w ∈ outNbrs D W x := mem_outNbrs_iff.mpr ⟨hwW, hadj_xw⟩
    have hwR : w ∈ reachSet D W x := outNbrs_subset_reachSet D W x hw_out
    rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hwR
    have hwy : w = y := by
      rcases hwR with rfl | rfl
      · exact (irrefl w hadj_xw).elim
      · rfl
    subst hwy
    exact mem_outReach_iff.mpr ⟨hsU, mem_inReach_iff.mpr ⟨hsW, hrest⟩⟩
  have hs₁_ry : s₁ ∈ outReach D W U y := hreach_y s₁ hs₁
  have hs₂_ry : s₂ ∈ outReach D W U y := hreach_y s₂ hs₂
  -- `y` reaches `s₁ ∉ {x, y}` in `W \ N⁺(s₁)`, so `y` has an out-neighbor `w₀ ∉ {x, y}`.
  have ⟨_, hy_path₁⟩ := mem_inReach_iff.mp (mem_outReach_iff.mp hs₁_ry).2
  have hex_out_y : ∃ w₀ ∈ outNbrs D W y, w₀ ≠ x ∧ w₀ ≠ y := by
    have hkey : ∀ a, ReachesIn D (W \ outNbrs D W s₁) a s₁ → a ∈ ({x, y} : Finset V) →
        ∃ w₀ ∈ outNbrs D W y, w₀ ≠ x ∧ w₀ ≠ y := by
      intro a hpath
      induction hpath using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro hs₁_xy
        exact (hs₁_notR (hR_eq ▸ hs₁_xy)).elim
      | @head u v hstep _ ih =>
        intro hu_xy
        have hvW : v ∈ W := (Finset.mem_sdiff.mp hstep.2.1).1
        by_cases hv_xy : v ∈ ({x, y} : Finset V)
        · exact ih hv_xy
        · rcases Finset.mem_insert.mp hu_xy with rfl | hu_y
          · have hv_out : v ∈ outNbrs D W u := mem_outNbrs_iff.mpr ⟨hvW, hstep.2.2⟩
            have hvR : v ∈ reachSet D W u := outNbrs_subset_reachSet D W u hv_out
            exact (hv_xy (hR_eq ▸ hvR)).elim
          · rw [Finset.mem_singleton.mp hu_y] at hstep
            refine ⟨v, mem_outNbrs_iff.mpr ⟨hvW, hstep.2.2⟩, ?_, ?_⟩
            · intro h; exact hv_xy (by simp [h])
            · intro h; exact hv_xy (by simp [h])
    exact hkey y hy_path₁ (by simp)
  obtain ⟨w₀, hw₀_out, hw₀_ne_x, hw₀_ne_y⟩ := hex_out_y
  have hw₀R : w₀ ∈ reachSet D W y := outNbrs_subset_reachSet D W y hw₀_out
  have hyR : y ∈ reachSet D W y := self_mem_reachSet (hU hyU)
  have hxRy : x ∈ reachSet D W y := outNbrs_subset_reachSet D W y hyx_out
  have hs₁_ne_x : s₁ ≠ x := fun h ↦ hs₁_notR (by rw [hR_eq, h]; simp)
  have hs₁_ne_y : s₁ ≠ y := fun h ↦ hs₁_notR (by rw [hR_eq, h]; simp)
  have hs₂_ne_x : s₂ ≠ x := fun h ↦ hs₂_notR (by rw [hR_eq, h]; simp)
  have hs₂_ne_y : s₂ ≠ y := fun h ↦ hs₂_notR (by rw [hR_eq, h]; simp)
  -- Now bound `drop4 D W U y ≥ 15`, contradicting `hsub1 y hyU`!
  have hdrop_y : drop4 D W U y < 15 := hsub1 y hyU
  rw [drop4_eq, phi4_reachSet_eq hyU (hU hyU)] at hdrop_y
  have hx_er : x ∈ (reachSet D W y ∩ U).erase y :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_inter.mpr ⟨hxRy, hxU⟩⟩
  by_cases hs₁R : s₁ ∈ reachSet D W y
  · have hs₁_er : s₁ ∈ (reachSet D W y ∩ U).erase y :=
      Finset.mem_erase.mpr ⟨hs₁_ne_y, Finset.mem_inter.mpr ⟨hs₁R, hs₁U⟩⟩
    have h2 : 2 ≤ ((reachSet D W y ∩ U).erase y).card := by
      have hsub : ({x, s₁} : Finset V) ⊆ (reachSet D W y ∩ U).erase y := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hx_er
        · rw [Finset.mem_singleton.mp hv]; exact hs₁_er
      calc 2 = ({x, s₁} : Finset V).card := (Finset.card_pair hs₁_ne_x.symm).symm
        _ ≤ _ := Finset.card_le_card hsub
    by_cases hs₂R : s₂ ∈ reachSet D W y
    · have hs₂_er : s₂ ∈ (reachSet D W y ∩ U).erase y :=
        Finset.mem_erase.mpr ⟨hs₂_ne_y, Finset.mem_inter.mpr ⟨hs₂R, hs₂U⟩⟩
      have h3 : 3 ≤ ((reachSet D W y ∩ U).erase y).card := by
        have hsub : ({x, s₁, s₂} : Finset V) ⊆ (reachSet D W y ∩ U).erase y := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hx_er
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hs₁_er
            · rw [Finset.mem_singleton.mp hv]; exact hs₂_er
        have hcard3 : ({x, s₁, s₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hs_ne]
          simp [hs₁_ne_x.symm, hs₂_ne_x.symm]
        exact hcard3 ▸ Finset.card_le_card hsub
      omega
    · have hs₂_diff : 1 ≤ (outReach D W U y \ reachSet D W y).card :=
        Finset.card_pos.mpr ⟨s₂, Finset.mem_sdiff.mpr ⟨hs₂_ry, hs₂R⟩⟩
      omega
  · by_cases hs₂R : s₂ ∈ reachSet D W y
    · have hs₂_er : s₂ ∈ (reachSet D W y ∩ U).erase y :=
        Finset.mem_erase.mpr ⟨hs₂_ne_y, Finset.mem_inter.mpr ⟨hs₂R, hs₂U⟩⟩
      have h2 : 2 ≤ ((reachSet D W y ∩ U).erase y).card := by
        have hsub : ({x, s₂} : Finset V) ⊆ (reachSet D W y ∩ U).erase y := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hx_er
          · rw [Finset.mem_singleton.mp hv]; exact hs₂_er
        calc 2 = ({x, s₂} : Finset V).card := (Finset.card_pair hs₂_ne_x.symm).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hs₁_diff : 1 ≤ (outReach D W U y \ reachSet D W y).card :=
        Finset.card_pos.mpr ⟨s₁, Finset.mem_sdiff.mpr ⟨hs₁_ry, hs₁R⟩⟩
      omega
    · have h2b : 2 ≤ (outReach D W U y \ reachSet D W y).card := by
        have hsub : ({s₁, s₂} : Finset V) ⊆ outReach D W U y \ reachSet D W y := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Finset.mem_sdiff.mpr ⟨hs₁_ry, hs₁R⟩
          · rw [Finset.mem_singleton.mp hv]; exact Finset.mem_sdiff.mpr ⟨hs₂_ry, hs₂R⟩
        calc 2 = ({s₁, s₂} : Finset V).card := (Finset.card_pair hs_ne).symm
          _ ≤ _ := Finset.card_le_card hsub
      by_cases hw₀U : w₀ ∈ U
      · have hw₀_er : w₀ ∈ (reachSet D W y ∩ U).erase y :=
          Finset.mem_erase.mpr ⟨hw₀_ne_y, Finset.mem_inter.mpr ⟨hw₀R, hw₀U⟩⟩
        have h2a : 2 ≤ ((reachSet D W y ∩ U).erase y).card := by
          have hsub : ({x, w₀} : Finset V) ⊆ (reachSet D W y ∩ U).erase y := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hx_er
            · rw [Finset.mem_singleton.mp hv]; exact hw₀_er
          calc 2 = ({x, w₀} : Finset V).card := (Finset.card_pair hw₀_ne_x.symm).symm
            _ ≤ _ := Finset.card_le_card hsub
        omega
      · have h1a : 1 ≤ ((reachSet D W y ∩ U).erase y).card := Finset.card_pos.mpr ⟨x, hx_er⟩
        have h1c : 1 ≤ (reachSet D W y \ U).card :=
          Finset.card_pos.mpr ⟨w₀, Finset.mem_sdiff.mpr ⟨hw₀R, hw₀U⟩⟩
        omega

/-- Sharp repair of `Lemma 2` (`lem:neighbourhood`) when `x` has an undecided neighbor
(in particular, throughout Subroutine 3): `|𝒞ₓ| ≤ 2`. -/
theorem card_candSinkSet_le_two_of_undecided_nbr [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W U : Finset V} {x : V}
    (hU : U ⊆ W) (hnss : NoSourceSink D W) (hsub1 : Sub1Done D W U) (hxU : x ∈ U)
    (hdeg : 1 ≤ (nbrs D W x ∩ U).card) :
    (candSinkSet D W U x).card ≤ 2 := by
  by_cases hR3 : 3 ≤ (reachSet D W x).card
  · exact card_candSinkSet_le_two_of_three_le_card_reachSet hU hsub1 hxU hR3
  · have hxW : x ∈ W := hU hxU
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (nbrs D W x ∩ U).card)
    have hy_nbr : y ∈ nbrs D W x := (Finset.mem_inter.mp hy).1
    have hyU : y ∈ U := (Finset.mem_inter.mp hy).2
    have hy_ne_x : y ≠ x := by
      intro h
      subst h
      rcases (mem_nbrs_iff.mp hy_nbr).2 with h1 | h1 <;> exact irrefl y h1
    have hpair_sub : ({x, y} : Finset V) ⊆ reachSet D W x := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact self_mem_reachSet hxW
      · rw [Finset.mem_singleton.mp hv]
        exact closedNbrs_subset_reachSet hxW (mem_closedNbrs_iff.mpr (Or.inr hy_nbr))
    have hR_eq : reachSet D W x = {x, y} :=
      (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hy_ne_x.symm]; omega)).symm
    obtain ⟨z_out, hz_out⟩ := hnss.out_nonempty x hxW
    have hz_out_R : z_out ∈ reachSet D W x := outNbrs_subset_reachSet D W x hz_out
    rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hz_out_R
    have hxy_out : y ∈ outNbrs D W x := by
      rcases hz_out_R with rfl | rfl
      · exact (not_mem_outNbrs_self W z_out hz_out).elim
      · exact hz_out
    obtain ⟨z_in, hz_in⟩ := hnss.in_nonempty x hxW
    have hz_in_R : z_in ∈ reachSet D W x := inNbrs_subset_reachSet hxW hz_in
    rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hz_in_R
    have hyx_out : x ∈ outNbrs D W y := by
      rcases hz_in_R with rfl | rfl
      · exact (not_mem_inNbrs_self W z_in hz_in).elim
      · exact mem_outNbrs_iff.mpr ⟨hxW, (mem_inNbrs_iff.mp hz_in).2⟩
    have hb_le :=
      card_outReach_sdiff_le_one_of_two_cycle_U hU hsub1 hxU hyU hy_ne_x hR_eq hxy_out hyx_out
    have ha_eq : ((reachSet D W x ∩ U).erase x).card = 1 := by
      have heq : (reachSet D W x ∩ U).erase x = {y} := by
        ext v
        rw [hR_eq]
        simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hv_ne, rfl | rfl, _⟩
          · exact (hv_ne rfl).elim
          · rfl
        · rintro rfl
          exact ⟨hy_ne_x, Or.inr rfl, hyU⟩
      rw [heq, Finset.card_singleton]
    calc (candSinkSet D W U x).card
        ≤ (((reachSet D W x ∩ U).erase x) ∪ (outReach D W U x \ reachSet D W x)).card :=
          Finset.card_le_card (candSinkSet_subset_split hxW)
      _ ≤ ((reachSet D W x ∩ U).erase x).card + (outReach D W U x \ reachSet D W x).card :=
          Finset.card_union_le _ _
      _ ≤ 2 := by omega

/-- Complete sharp classification repairing `Lemma 2` (`lem:neighbourhood`) for arbitrary
`(D[W], U)` without sources or sinks and with `Sub1Done`: `|𝒞ₓ| ≤ 3`, and `|𝒞ₓ| = 3` occurs if
and only if `x` lies in a solitary semi-decided 2-cycle `N⁺(x) = N⁻(x) = {y}` (`y ∈ W \ U`) with
`R(x) = {x, y}` and `4 * ψ(x) = 14`. -/
theorem card_candSinkSet_le_three_and_structure [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W U : Finset V} {x : V}
    (hU : U ⊆ W) (hnss : NoSourceSink D W) (hsub1 : Sub1Done D W U) (hxU : x ∈ U) :
    (candSinkSet D W U x).card ≤ 3 ∧
      ((candSinkSet D W U x).card = 3 →
        ∃ y ∈ W \ U, outNbrs D W x = {y} ∧ inNbrs D W x = {y} ∧
          reachSet D W x = {x, y} ∧
          candSinkSet D W U x = outReach D W U x \ reachSet D W x ∧
          drop4 D W U x = 14) := by
  have hxW : x ∈ W := hU hxU
  by_cases hR3 : 3 ≤ (reachSet D W x).card
  · have h2 := card_candSinkSet_le_two_of_three_le_card_reachSet hU hsub1 hxU hR3
    exact ⟨by omega, fun h ↦ by omega⟩
  · by_cases hdeg : 1 ≤ (nbrs D W x ∩ U).card
    · have h2 := card_candSinkSet_le_two_of_undecided_nbr hU hnss hsub1 hxU hdeg
      exact ⟨by omega, fun h ↦ by omega⟩
    · obtain ⟨y, hy_out⟩ := hnss.out_nonempty x hxW
      have hyW : y ∈ W := (mem_outNbrs_iff.mp hy_out).1
      have hy_ne_x : y ≠ x := fun h ↦ not_mem_outNbrs_self W x (h ▸ hy_out)
      have hy_notU : y ∉ U := by
        intro hyU
        have : y ∈ nbrs D W x ∩ U :=
          Finset.mem_inter.mpr ⟨mem_nbrs_iff.mpr ⟨hyW, Or.inl (mem_outNbrs_iff.mp hy_out).2⟩, hyU⟩
        have hpos : 0 < (nbrs D W x ∩ U).card := Finset.card_pos.mpr ⟨y, this⟩
        omega
      have hpair_sub : ({x, y} : Finset V) ⊆ reachSet D W x := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact self_mem_reachSet hxW
        · rw [Finset.mem_singleton.mp hv]; exact outNbrs_subset_reachSet D W x hy_out
      have hR_eq : reachSet D W x = {x, y} :=
        (Finset.eq_of_subset_of_card_le hpair_sub
          (by rw [Finset.card_pair hy_ne_x.symm]; omega)).symm
      have hout_eq : outNbrs D W x = {y} := by
        apply Finset.Subset.antisymm
        · intro v hv
          have hvR : v ∈ reachSet D W x := outNbrs_subset_reachSet D W x hv
          rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hvR
          rcases hvR with rfl | rfl
          · exact (not_mem_outNbrs_self W v hv).elim
          · exact Finset.mem_singleton_self v
        · exact Finset.singleton_subset_iff.mpr hy_out
      obtain ⟨z_in, hz_in⟩ := hnss.in_nonempty x hxW
      have hin_eq : inNbrs D W x = {y} := by
        have hsub : inNbrs D W x ⊆ {y} := by
          intro v hv
          have hvR : v ∈ reachSet D W x := inNbrs_subset_reachSet hxW hv
          rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hvR
          rcases hvR with rfl | rfl
          · exact (not_mem_inNbrs_self W v hv).elim
          · exact Finset.mem_singleton_self v
        have hy_in : y ∈ inNbrs D W x := by
          have hz_eq : z_in = y := Finset.mem_singleton.mp (hsub hz_in)
          exact hz_eq ▸ hz_in
        exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hy_in)
      have ha_zero : ((reachSet D W x ∩ U).erase x) = ∅ := by
        ext v
        rw [hR_eq]
        simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨hv_ne, rfl | rfl, hvU⟩
        · exact hv_ne rfl
        · exact hy_notU hvU
      have hc_eq : (reachSet D W x \ U).card = 1 := by
        have heq : reachSet D W x \ U = {y} := by
          ext v
          rw [hR_eq]
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hvU⟩
            · exact (hvU hxU).elim
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hy_notU⟩
        rw [heq, Finset.card_singleton]
      have hdrop_eq : drop4 D W U x = 5 + 3 * (outReach D W U x \ reachSet D W x).card := by
        rw [drop4_eq, phi4_reachSet_eq hxU hxW, ha_zero, Finset.card_empty, hc_eq]
      have hdrop_lt : drop4 D W U x < 15 := hsub1 x hxU
      have hb_le3 : (outReach D W U x \ reachSet D W x).card ≤ 3 := by omega
      have hC_sub : candSinkSet D W U x ⊆ outReach D W U x \ reachSet D W x := by
        have h := candSinkSet_subset_split (D := D) (U := U) hxW
        rwa [ha_zero, Finset.empty_union] at h
      have hC_le3 : (candSinkSet D W U x).card ≤ 3 := (Finset.card_le_card hC_sub).trans hb_le3
      refine ⟨hC_le3, fun hC_eq3 ↦ ?_⟩
      have hb_eq3 : (outReach D W U x \ reachSet D W x).card = 3 := by
        have := Finset.card_le_card hC_sub
        omega
      have hC_eq : candSinkSet D W U x = outReach D W U x \ reachSet D W x :=
        Finset.eq_of_subset_of_card_le hC_sub (by omega)
      exact ⟨y, Finset.mem_sdiff.mpr ⟨hyW, hy_notU⟩, hout_eq, hin_eq, hR_eq, hC_eq, by omega⟩

/-! ### Lemma 3 (`lem:subroutine2`): Correctness of Subroutine 2 -/

/-- Core branching soundness for Subroutine 2 (holds for all `(D[W], U)` and any `x ∈ U`):
every minimal feasible solution `S` has either `x` or some `s ∈ 𝒞ₓ` as a sink in `D[W \ S]`. -/
theorem exists_sink_mem_insert_candSinkSet [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {x : V}
    (hU : U ⊆ W) (hxU : x ∈ U) (hmin : IsMinimalFeasible D W U S) :
    IsSinkIn D (W \ S) x ∨ ∃ s ∈ candSinkSet D W U x, IsSinkIn D (W \ S) s := by
  by_cases hx : IsSinkIn D (W \ S) x
  · exact Or.inl hx
  · right
    have hex_y : ∃ y ∈ outNbrs D W x, y ∉ S := by
      by_contra hno
      push Not at hno
      exact hx (isSinkIn_of_mem_undecided_of_outNbrs_subset hU hmin hxU hno)
    obtain ⟨y, hy_out, hyS⟩ := hex_y
    have hy_rem : y ∈ W \ S := Finset.mem_sdiff.mpr ⟨(mem_outNbrs_iff.mp hy_out).1, hyS⟩
    obtain ⟨s, hs_sink, hys⟩ :=
      isKnotFreeIn_iff_forall_reaches_sink.mp hmin.feasible.kfvd.knotFree y hy_rem
    have hsU : s ∈ U := hmin.feasible.sinks_mem s hs_sink
    have hsW : s ∈ W := hU hsU
    have hout_s : outNbrs D W s ⊆ S := outNbrs_subset_of_isSinkIn_sdiff hs_sink
    have hsub : W \ S ⊆ W \ outNbrs D W s :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl W) hout_s
    have hy_in_s : y ∈ inReach D W s :=
      mem_inReach_iff.mpr ⟨hsW, reachesIn_mono hsub hys⟩
    refine ⟨s, mem_candSinkSet_iff.mpr ⟨y, hy_out, mem_outReach_iff.mpr ⟨hsU, hy_in_s⟩⟩, hs_sink⟩

/-- `Lemma 3` (`lem:subroutine2`): for any `x ∈ U ⊆ W`, `KFVD(D[W], φ)` equals the minimum over
`s ∈ {x} ∪ 𝒞ₓ` of `KFVD(update(D, φ, s, -)) + |N⁺(s)|`. -/
theorem lemma_subroutine2 [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    {W U : Finset V} {x : V} (hU : U ⊆ W) (hxU : x ∈ U) :
    (∀ s ∈ insert x (candSinkSet D W U x),
      kfvdOpt D W U ≤
        kfvdOpt D (updateSink D W U s).1 (updateSink D W U s).2 + (outNbrs D W s).card) ∧
    (∃ s ∈ insert x (candSinkSet D W U x),
      kfvdOpt D W U =
        kfvdOpt D (updateSink D W U s).1 (updateSink D W U s).2 + (outNbrs D W s).card) := by
  constructor
  · intro s hs
    have hsU : s ∈ U := by
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hxU
      · exact candSinkSet_subset_U D W U x hs'
    obtain ⟨S', hS', hcard'⟩ :=
      exists_isOptimalFeasible D (updateSink D W U s).1 (updateSink D W U s).2
    have hfeas := prop2_backward_feasible hU hsU hS'.feasible
    have hkf' : IsKFVDIn D (W \ reachSet D W s) S' := by
      rw [← updateSink_fst D W U s]
      exact hS'.feasible.kfvd
    have hdisj := (prop2_backward_isKFVDIn (hU hsU) hkf').2.1
    calc kfvdOpt D W U ≤ (outNbrs D W s ∪ S').card := kfvdOpt_le_card hfeas
      _ = (outNbrs D W s).card + S'.card := Finset.card_union_of_disjoint hdisj
      _ = kfvdOpt D (updateSink D W U s).1 (updateSink D W U s).2 + (outNbrs D W s).card := by
        rw [hcard', add_comm]
  · obtain ⟨S, hS, hcard⟩ := exists_isOptimalFeasible D W U
    have hmin := isMinimalFeasible_of_isOptimalFeasible hS
    rcases exists_sink_mem_insert_candSinkSet hU hxU hmin with hx_sink | ⟨s, hs_C, hs_sink⟩
    · refine ⟨x, Finset.mem_insert_self x _, ?_⟩
      rw [← hcard, cor2_kfvdOpt_eq hU hS hx_sink, add_comm]
    · refine ⟨s, Finset.mem_insert_of_mem hs_C, ?_⟩
      rw [← hcard, cor2_kfvdOpt_eq hU hS hs_sink, add_comm]

/-! ### Lemma 4 (`lem:subroutine3`): Sequential dominance pruning and sharp repair -/

/-- Sequential dominance pruning matching `Algorithm 2` lines 264–266: keeps one minimal element
per `N⁺`-inclusion equivalence class so that no two retained vertices have comparable
out-neighborhoods, yet every input vertex is `N⁺`-dominated by some retained vertex. -/
def pruneDominated [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) :
    List V → List V
  | [] => []
  | a :: as =>
    if ∃ b ∈ as, outNbrs D W b ⊆ outNbrs D W a then
      pruneDominated D W as
    else
      a :: pruneDominated D W (as.filter fun b ↦ ¬ outNbrs D W a ⊆ outNbrs D W b)
termination_by L => L.length
decreasing_by
  · simp
  · simp only [List.length_cons, List.length_unattach]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ as.attach).trans (by simp))

theorem pruneDominated_subset [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) :
    ∀ L : List V, ∀ v ∈ pruneDominated D W L, v ∈ L
  | [] => by simp [pruneDominated]
  | a :: as => by
    intro v hv
    rw [pruneDominated] at hv
    split_ifs at hv with h
    · exact List.mem_cons_of_mem a (pruneDominated_subset D W as v hv)
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact List.mem_cons_self
      · have hmem := pruneDominated_subset D W _ v hv'
        exact List.mem_cons_of_mem a (List.mem_filter.mp hmem).1
termination_by L => L.length
decreasing_by
  · simp
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem pruneDominated_nodup [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) :
    ∀ L : List V, L.Nodup → (pruneDominated D W L).Nodup
  | [] => by simp [pruneDominated]
  | a :: as => by
    intro hnd
    rw [List.nodup_cons] at hnd
    rw [pruneDominated]
    split_ifs with h
    · exact pruneDominated_nodup D W as hnd.2
    · rw [List.nodup_cons]
      refine ⟨fun ha ↦ hnd.1 (List.mem_filter.mp (pruneDominated_subset D W _ a ha)).1,
        pruneDominated_nodup D W _ (hnd.2.filter _)⟩
termination_by L => L.length
decreasing_by
  · simp
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem pruneDominated_incomparable [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W : Finset V) :
    ∀ L : List V, L.Nodup →
      ∀ u ∈ pruneDominated D W L, ∀ v ∈ pruneDominated D W L, u ≠ v →
        ¬ outNbrs D W u ⊆ outNbrs D W v
  | [] => by simp [pruneDominated]
  | a :: as => by
    intro hnd u hu v hv huv
    rw [List.nodup_cons] at hnd
    rw [pruneDominated] at hu hv
    split_ifs at hu hv with h
    · exact pruneDominated_incomparable D W as hnd.2 u hu v hv huv
    · rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
      · exact (huv rfl).elim
      · have hflt := List.mem_filter.mp (pruneDominated_subset D W _ v hv')
        simpa using hflt.2
      · have hflt := List.mem_filter.mp (pruneDominated_subset D W _ u hu')
        intro hsub
        exact h ⟨u, hflt.1, hsub⟩
      · exact pruneDominated_incomparable D W _ (hnd.2.filter _) u hu' v hv' huv
termination_by L => L.length
decreasing_by
  · simp
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem pruneDominated_dominates [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W : Finset V) :
    ∀ L : List V, ∀ u ∈ L, ∃ v ∈ pruneDominated D W L, outNbrs D W v ⊆ outNbrs D W u
  | [] => by simp [pruneDominated]
  | a :: as => by
    intro u hu
    rw [pruneDominated]
    split_ifs with h
    · rcases List.mem_cons.mp hu with rfl | hu'
      · obtain ⟨b, hb, hba⟩ := h
        obtain ⟨v, hv, hvb⟩ := pruneDominated_dominates D W as b hb
        exact ⟨v, hv, hvb.trans hba⟩
      · exact pruneDominated_dominates D W as u hu'
    · rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨u, List.mem_cons_self, Finset.Subset.refl _⟩
      · by_cases hau : outNbrs D W a ⊆ outNbrs D W u
        · exact ⟨a, List.mem_cons_self, hau⟩
        · have hu_flt : u ∈ as.filter (fun b ↦ ¬ outNbrs D W a ⊆ outNbrs D W b) :=
            List.mem_filter.mpr ⟨hu', by simpa using hau⟩
          obtain ⟨v, hv, hvu⟩ := pruneDominated_dominates D W _ u hu_flt
          exact ⟨v, List.mem_cons_of_mem a hv, hvu⟩
termination_by L => L.length
decreasing_by
  · simp
  · simp
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Helper: given a list `B` containing some element satisfying `P`, pick the earliest index
satisfying `P`. -/
theorem exists_first_index_of_exists_mem {α : Type*} {P : α → Prop}
    {L : List α} (h : ∃ a ∈ L, P a) :
    ∃ i : Fin L.length, P L[i] ∧ ∀ j : Fin L.length, j.val < i.val → ¬ P L[j] := by
  classical
  induction L with
  | nil => simp at h
  | cons a as ih =>
    by_cases ha : P a
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, ha, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩
    · have h' : ∃ b ∈ as, P b := by
        obtain ⟨b, hb, hPb⟩ := h
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact (ha hPb).elim
        · exact ⟨b, hb', hPb⟩
      obtain ⟨i, hiP, hmin⟩ := ih h'
      refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hiP, fun j hj ↦ ?_⟩
      cases j with
      | mk jv hjlt =>
        cases jv with
        | zero => exact ha
        | succ k =>
          exact hmin ⟨k, Nat.lt_of_succ_lt_succ hjlt⟩ (Nat.lt_of_succ_lt_succ hj)

/-- Sharp repair of `Lemma 4` (`lem:subroutine3`) for the plain-minimal algorithm invariant
`IsPlainMinimalWithSinksIn` (using sequential dominance pruning `pruneDominated`):
for any `y ∈ 𝒮ₓ` and any list `L` enumerating `R⁺(y)`, every `S` in `IsPlainMinimalWithSinksIn`
either has `x` as a sink, or has some first `sᵢ ∈ Bₓ = pruneDominated D W L` as a sink with all
preceding `sⱼ` (`j < i`) non-sinks. -/
theorem subroutine3_plainMinimal [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {x y : V} {L : List V}
    (hU : U ⊆ W) (hyS : y ∈ survivingSet D W U x)
    (hL : ∀ v, v ∈ L ↔ v ∈ outReach D W U y)
    (hpm : IsPlainMinimalWithSinksIn D W U S) :
    let B := pruneDominated D W L
    (IsSinkIn D (W \ S) x ∧
      S = outNbrs D W x ∪ (S \ outNbrs D W x) ∧
      IsPlainMinimalWithSinksIn D (updateSink D W U x).1 (updateSink D W U x).2
        (S \ outNbrs D W x)) ∨
    (∃ i : Fin B.length,
      IsSinkIn D (W \ S) B[i] ∧
      S = outNbrs D W B[i] ∪ (S \ outNbrs D W B[i]) ∧
      IsPlainMinimalWithSinksIn D
        (updateInstance D W U (some B[i]) (B.take i.val).toFinset).1
        (updateInstance D W U (some B[i]) (B.take i.val).toFinset).2
        (S \ outNbrs D W B[i])) := by
  intro B
  by_cases hx : IsSinkIn D (W \ S) x
  · obtain ⟨hS_eq, _, hpm'⟩ := prop2_plainMinimal_forward hpm hx
    exact Or.inl ⟨hx, hS_eq, hpm'⟩
  · right
    have hy_notS : y ∉ S := by
      intro hy_inS
      have hcor := outNbrsSet_sinksIn_eq_of_isMinimalKFVDIn hpm.minimalKFVD
      rw [← hcor, mem_outNbrsSet_iff] at hy_inS
      obtain ⟨_, z, hz, hadj⟩ := hy_inS
      have hz_sink : IsSinkIn D (W \ S) z := mem_sinksIn_iff.mp hz
      have hzU : z ∈ U := hpm.sinks_mem z hz_sink
      have hzW : z ∈ W := hU hzU
      have hz_inter : z ∈ inNbrs D W y ∩ U :=
        Finset.mem_inter.mpr ⟨mem_inNbrs_iff.mpr ⟨hzW, hadj⟩, hzU⟩
      rw [(mem_survivingSet_iff.mp hyS).2, Finset.mem_singleton] at hz_inter
      exact hx (hz_inter ▸ hz_sink)
    have hyW : y ∈ W := (mem_outNbrs_iff.mp (mem_survivingSet_iff.mp hyS).1).1
    have hy_rem : y ∈ W \ S := Finset.mem_sdiff.mpr ⟨hyW, hy_notS⟩
    obtain ⟨u, hu_sink, hyu⟩ :=
      isKnotFreeIn_iff_forall_reaches_sink.mp hpm.minimalKFVD.kfvd.knotFree y hy_rem
    have huU : u ∈ U := hpm.sinks_mem u hu_sink
    have huW : u ∈ W := hU huU
    have hout_u : outNbrs D W u ⊆ S := outNbrs_subset_of_isSinkIn_sdiff hu_sink
    have hy_in_u : y ∈ inReach D W u :=
      mem_inReach_iff.mpr ⟨huW, reachesIn_mono
        (Finset.sdiff_subset_sdiff (Finset.Subset.refl W) hout_u) hyu⟩
    have hu_L : u ∈ L := (hL u).mpr (mem_outReach_iff.mpr ⟨huU, hy_in_u⟩)
    obtain ⟨v, hvB, hvu⟩ := pruneDominated_dominates D W L u hu_L
    have hvU : v ∈ U := (mem_outReach_iff.mp ((hL v).mp (pruneDominated_subset D W L v hvB))).1
    have hmin := isMinimalFeasible_of_isPlainMinimalWithSinksIn hpm
    have hv_sink : IsSinkIn D (W \ S) v :=
      isSinkIn_of_mem_undecided_of_outNbrs_subset hU hmin hvU (hvu.trans hout_u)
    classical
    obtain ⟨i, hi_sink, hi_first⟩ :=
      exists_first_index_of_exists_mem (P := fun s ↦ IsSinkIn D (W \ S) s) ⟨v, hvB, hv_sink⟩
    obtain ⟨hS_eq, _, hpm'⟩ := prop2_plainMinimal_forward hpm hi_sink
    refine ⟨i, hi_sink, hS_eq, ?_⟩
    rw [updateInstance_some_fst, updateInstance_some_snd]
    refine ⟨hpm'.minimalKFVD, fun s hs ↦ Finset.mem_sdiff.mpr ⟨hpm'.sinks_mem s hs, ?_⟩⟩
    intro hs_take
    rw [List.mem_toFinset] at hs_take
    obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hs_take
    have hj_lt_i : j < i.val := by
      have := List.length_take_le i.val B
      omega
    have hj_lt_B : j < B.length := lt_trans hj_lt_i i.isLt
    have hs_eq_B : (B.take i.val)[j]'hj_lt = B[j]'hj_lt_B := List.getElem_take
    rw [hs_eq_B] at hs
    have hs_old : IsSinkIn D (W \ S) B[j] := by
      have hsub_rem : (updateSink D W U B[i]).1 \ (S \ outNbrs D W B[i]) ⊆ W \ S := by
        intro w hw
        rw [updateSink_fst, Finset.mem_sdiff, Finset.mem_sdiff] at hw
        refine Finset.mem_sdiff.mpr ⟨hw.1.1, fun hwS ↦ ?_⟩
        by_cases hw_out : w ∈ outNbrs D W B[i]
        · exact hw.1.2 (outNbrs_subset_reachSet D W B[i] hw_out)
        · exact hw.2 (Finset.mem_sdiff.mpr ⟨hwS, hw_out⟩)
      have hs_mem_old : B[j] ∈ W \ S := hsub_rem hs.mem
      refine ⟨hs_mem_old, fun w hw hadj ↦ ?_⟩
      have hw_WS := Finset.mem_sdiff.mp hw
      have hBi_out : outNbrs D W B[i] ⊆ S := outNbrs_subset_of_isSinkIn_sdiff hi_sink
      have hs_notR : B[j] ∉ reachSet D W B[i] := by
        have := hs.mem
        rw [updateSink_fst, Finset.mem_sdiff, Finset.mem_sdiff] at this
        exact this.1.2
      by_cases hwR : w ∈ reachSet D W B[i]
      · rcases mem_reachSet_iff.mp hwR with hw_out | hw_in
        · exact hw_WS.2 (hBi_out hw_out)
        · have hs_not_out : B[j] ∉ outNbrs D W B[i] :=
            fun h ↦ hs_notR (outNbrs_subset_reachSet D W B[i] h)
          have hBi_W : B[i] ∈ W := (Finset.mem_sdiff.mp hi_sink.mem).1
          have hw_mem : w ∈ W \ outNbrs D W B[i] :=
            reachesIn_mem_left
              (Finset.mem_sdiff.mpr ⟨hBi_W, not_mem_outNbrs_self W B[i]⟩)
              (mem_inReach_iff.mp hw_in).2
          have hs_in : B[j] ∈ inReach D W B[i] := mem_inReach_iff.mpr ⟨hBi_W,
            reachesIn_trans (reachesIn_single
              (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs_mem_old).1, hs_not_out⟩)
              hw_mem hadj) (mem_inReach_iff.mp hw_in).2⟩
          exact hs_notR (inReach_subset_reachSet D W B[i] hs_in)
      · have hw_rem : w ∈ (updateSink D W U B[i]).1 \ (S \ outNbrs D W B[i]) := by
          rw [updateSink_fst]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hw_WS.1, hwR⟩,
            fun h ↦ hw_WS.2 (Finset.sdiff_subset h)⟩
        exact hs.no_out w hw_rem hadj
    exact hi_first ⟨j, hj_lt_B⟩ hj_lt_i hs_old

/-- Sharp repair of `Lemma 4` (`lem:subroutine3`) for `kfvdOpt`: holds whenever `y ∈ U` (so `y`
cannot be deleted unless an undecided in-neighbor is a sink). -/
theorem lemma_subroutine3_kfvdOpt_of_mem_U [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x y : V} {L : List V}
    (hU : U ⊆ W) (hxU : x ∈ U) (hyS : y ∈ survivingSet D W U x) (hyU : y ∈ U)
    (hL : ∀ v, v ∈ L ↔ v ∈ outReach D W U y) :
    let B := pruneDominated D W L
    kfvdOpt D W U ≤
      kfvdOpt D (updateSink D W U x).1 (updateSink D W U x).2 + (outNbrs D W x).card ∧
    (∀ i : Fin B.length,
      kfvdOpt D W U ≤
        kfvdOpt D (updateInstance D W U (some B[i]) (B.take i.val).toFinset).1
          (updateInstance D W U (some B[i]) (B.take i.val).toFinset).2 +
          (outNbrs D W B[i]).card) ∧
    (kfvdOpt D W U =
        kfvdOpt D (updateSink D W U x).1 (updateSink D W U x).2 + (outNbrs D W x).card ∨
      ∃ i : Fin B.length,
        kfvdOpt D W U =
          kfvdOpt D (updateInstance D W U (some B[i]) (B.take i.val).toFinset).1
            (updateInstance D W U (some B[i]) (B.take i.val).toFinset).2 +
            (outNbrs D W B[i]).card) := by
  intro B
  have hle_branch : ∀ (s : V) (NS : Finset V), s ∈ U →
      kfvdOpt D W U ≤
        kfvdOpt D (updateInstance D W U (some s) NS).1
          (updateInstance D W U (some s) NS).2 + (outNbrs D W s).card := by
    intro s NS hsU
    obtain ⟨S', hS', hcard'⟩ := exists_isOptimalFeasible D
      (updateInstance D W U (some s) NS).1 (updateInstance D W U (some s) NS).2
    have hfeas' : IsFeasible D (updateSink D W U s).1 (updateSink D W U s).2 S' := by
      have h := isFeasible_mono_undecided (U₂ := (updateSink D W U s).2)
        (by rw [updateInstance_some_snd]; exact Finset.sdiff_subset) hS'.feasible
      rwa [updateInstance_some_fst] at h
    have hfeas := prop2_backward_feasible hU hsU hfeas'
    have hkf' : IsKFVDIn D (W \ reachSet D W s) S' := by
      rw [← updateSink_fst D W U s]
      exact hfeas'.kfvd
    have hdisj := (prop2_backward_isKFVDIn (hU hsU) hkf').2.1
    calc kfvdOpt D W U ≤ (outNbrs D W s ∪ S').card := kfvdOpt_le_card hfeas
      _ = (outNbrs D W s).card + S'.card := Finset.card_union_of_disjoint hdisj
      _ = _ := by rw [hcard', add_comm]
  refine ⟨?_, ?_, ?_⟩
  · simpa [updateInstance_some_fst, updateInstance_some_snd] using hle_branch x ∅ hxU
  · intro i
    have hiU : B[i] ∈ U :=
      (mem_outReach_iff.mp ((hL B[i]).mp (pruneDominated_subset D W L B[i] (List.getElem_mem _)))).1
    exact hle_branch B[i] (B.take i.val).toFinset hiU
  · obtain ⟨S, hS, hcard⟩ := exists_isOptimalFeasible D W U
    have hmin := isMinimalFeasible_of_isOptimalFeasible hS
    by_cases hx : IsSinkIn D (W \ S) x
    · left
      rw [← hcard, cor2_kfvdOpt_eq hU hS hx, add_comm]
    · right
      have hy_notS : y ∉ S := by
        intro hy_inS
        have hmem := mem_outNbrsSet_sinksIn_of_mem_of_mem_undecided hmin hy_inS hyU
        rw [mem_outNbrsSet_iff] at hmem
        obtain ⟨_, z, hz, hadj⟩ := hmem
        have hz_sink : IsSinkIn D (W \ S) z := mem_sinksIn_iff.mp hz
        have hzU : z ∈ U := hS.feasible.sinks_mem z hz_sink
        have hz_inter : z ∈ inNbrs D W y ∩ U :=
          Finset.mem_inter.mpr ⟨mem_inNbrs_iff.mpr ⟨hU hzU, hadj⟩, hzU⟩
        rw [(mem_survivingSet_iff.mp hyS).2, Finset.mem_singleton] at hz_inter
        exact hx (hz_inter ▸ hz_sink)
      have hy_rem : y ∈ W \ S := Finset.mem_sdiff.mpr ⟨hU hyU, hy_notS⟩
      obtain ⟨u, hu_sink, hyu⟩ :=
        isKnotFreeIn_iff_forall_reaches_sink.mp hS.feasible.kfvd.knotFree y hy_rem
      have huU : u ∈ U := hS.feasible.sinks_mem u hu_sink
      have hout_u : outNbrs D W u ⊆ S := outNbrs_subset_of_isSinkIn_sdiff hu_sink
      have hy_in_u : y ∈ inReach D W u :=
        mem_inReach_iff.mpr ⟨hU huU, reachesIn_mono
          (Finset.sdiff_subset_sdiff (Finset.Subset.refl W) hout_u) hyu⟩
      have hu_L : u ∈ L := (hL u).mpr (mem_outReach_iff.mpr ⟨huU, hy_in_u⟩)
      obtain ⟨v, hvB, hvu⟩ := pruneDominated_dominates D W L u hu_L
      have hvU : v ∈ U := (mem_outReach_iff.mp ((hL v).mp (pruneDominated_subset D W L v hvB))).1
      have hv_sink : IsSinkIn D (W \ S) v :=
        isSinkIn_of_mem_undecided_of_outNbrs_subset hU hmin hvU (hvu.trans hout_u)
      classical
      obtain ⟨i, hi_sink, hi_first⟩ :=
        exists_first_index_of_exists_mem (P := fun s ↦ IsSinkIn D (W \ S) s) ⟨v, hvB, hv_sink⟩
      have hiU : B[i] ∈ U := hS.feasible.sinks_mem B[i] hi_sink
      refine ⟨i, le_antisymm (hle_branch B[i] (B.take i.val).toFinset hiU) ?_⟩
      obtain ⟨hS_eq, hmin'⟩ := prop2_forward_minimalFeasible hU hmin hi_sink
      have hfeas_ns : IsFeasible D
          (updateInstance D W U (some B[i]) (B.take i.val).toFinset).1
          (updateInstance D W U (some B[i]) (B.take i.val).toFinset).2
          (S \ outNbrs D W B[i]) := by
        rw [updateInstance_some_fst, updateInstance_some_snd]
        refine ⟨hmin'.feasible.kfvd, fun s hs ↦
          Finset.mem_sdiff.mpr ⟨hmin'.feasible.sinks_mem s hs, ?_⟩⟩
        intro hs_take
        rw [List.mem_toFinset] at hs_take
        obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hs_take
        have hj_lt_i : j < i.val := lt_of_lt_of_le hj_lt (List.length_take_le i.val B)
        have hj_lt_B : j < B.length := lt_trans hj_lt_i i.isLt
        have hs_eq_B : (B.take i.val)[j]'hj_lt = B[j]'hj_lt_B := List.getElem_take
        rw [hs_eq_B] at hs
        have hBi_out : outNbrs D W B[i] ⊆ S := outNbrs_subset_of_isSinkIn_sdiff hi_sink
        have hsub_rem : (updateSink D W U B[i]).1 \ (S \ outNbrs D W B[i]) ⊆ W \ S := by
          intro w hw
          rw [updateSink_fst, Finset.mem_sdiff, Finset.mem_sdiff] at hw
          refine Finset.mem_sdiff.mpr ⟨hw.1.1, fun hwS ↦ ?_⟩
          by_cases hw_out : w ∈ outNbrs D W B[i]
          · exact hw.1.2 (outNbrs_subset_reachSet D W B[i] hw_out)
          · exact hw.2 (Finset.mem_sdiff.mpr ⟨hwS, hw_out⟩)
        have hs_old : IsSinkIn D (W \ S) B[j] := by
          refine ⟨hsub_rem hs.mem, fun w hw hadj ↦ ?_⟩
          have hw_WS := Finset.mem_sdiff.mp hw
          have hs_notR : B[j] ∉ reachSet D W B[i] := by
            have := hs.mem
            rw [updateSink_fst, Finset.mem_sdiff, Finset.mem_sdiff] at this
            exact this.1.2
          by_cases hwR : w ∈ reachSet D W B[i]
          · rcases mem_reachSet_iff.mp hwR with hw_out | hw_in
            · exact hw_WS.2 (hBi_out hw_out)
            · have hs_not_out : B[j] ∉ outNbrs D W B[i] :=
                fun h ↦ hs_notR (outNbrs_subset_reachSet D W B[i] h)
              have hBi_W : B[i] ∈ W := (Finset.mem_sdiff.mp hi_sink.mem).1
              have hw_mem : w ∈ W \ outNbrs D W B[i] :=
                reachesIn_mem_left
                  (Finset.mem_sdiff.mpr ⟨hBi_W, not_mem_outNbrs_self W B[i]⟩)
                  (mem_inReach_iff.mp hw_in).2
              have hs_in : B[j] ∈ inReach D W B[i] := mem_inReach_iff.mpr ⟨hBi_W,
                reachesIn_trans (reachesIn_single
                  (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hsub_rem hs.mem)).1, hs_not_out⟩)
                  hw_mem hadj) (mem_inReach_iff.mp hw_in).2⟩
              exact hs_notR (inReach_subset_reachSet D W B[i] hs_in)
          · have hw_rem : w ∈ (updateSink D W U B[i]).1 \ (S \ outNbrs D W B[i]) := by
              rw [updateSink_fst]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hw_WS.1, hwR⟩,
                fun h ↦ hw_WS.2 (Finset.sdiff_subset h)⟩
            exact hs.no_out w hw_rem hadj
        exact hi_first ⟨j, hj_lt_B⟩ hj_lt_i hs_old
      have hcard_split : S.card = (S \ outNbrs D W B[i]).card + (outNbrs D W B[i]).card := by
        rw [add_comm]
        conv_lhs => rw [hS_eq]
        exact Finset.card_union_of_disjoint Finset.disjoint_sdiff
      rw [← hcard, hcard_split]
      exact Nat.add_le_add_right (kfvdOpt_le_card hfeas_ns) _

/-! ### Lemma 5 (`lem:subroutine4`): Correctness of Subroutine 4 -/

/-- Path-splitting helper: if `a` reaches `b ∉ S` in `D[A]`, then either `a` reaches `b` in
`D[A \ S]`, or there is a last vertex `w₁ ∈ A ∩ S` on the path with an arc to `w₁' ∈ A \ S`
reaching `b` in `D[A \ S]`. -/
private theorem reachesIn_sdiff_or_last_mem [DecidableEq V] {D : Digraph V} {A S : Finset V}
    {a b : V} (hbS : b ∉ S) (hreach : ReachesIn D A a b) :
    ReachesIn D (A \ S) a b ∨
      ∃ w₁ ∈ A ∩ S, ∃ w₁' ∈ A \ S, D.Adj w₁ w₁' ∧ ReachesIn D (A \ S) w₁' b := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl (reachesIn_refl D _ b)
  | head hstep hrest ih =>
    rename_i u v
    rcases ih with h_clean | h_hit
    · have hvS : v ∉ S := by
        by_cases hvb : v = b
        · exact hvb ▸ hbS
        · exact (Finset.mem_sdiff.mp (reachesIn_mem_left
            (Finset.mem_sdiff.mpr ⟨reachesIn_mem_right hstep.2.1 hrest, hbS⟩) h_clean)).2
      have hv_sdiff : v ∈ A \ S := Finset.mem_sdiff.mpr ⟨hstep.2.1, hvS⟩
      by_cases huS : u ∈ S
      · exact Or.inr ⟨u, Finset.mem_inter.mpr ⟨hstep.1, huS⟩, v, hv_sdiff, hstep.2.2, h_clean⟩
      · exact Or.inl (reachesIn_trans
          (reachesIn_single (Finset.mem_sdiff.mpr ⟨hstep.1, huS⟩) hv_sdiff hstep.2.2) h_clean)
    · exact Or.inr h_hit

/-- Lower bound helper for `drop4`: 6 distinct vertices in `R(v)` with at least 3 in `U` give
`4 * ψ(v) ≥ 15`. -/
private theorem fifteen_le_drop4_of_six_mem_reachSet [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] {W U : Finset V} {v u₁ u₂ u₃ w₁ w₂ w₃ : V}
    (hu₁ : u₁ ∈ reachSet D W v) (hu₂ : u₂ ∈ reachSet D W v) (hu₃ : u₃ ∈ reachSet D W v)
    (hw₁ : w₁ ∈ reachSet D W v) (hw₂ : w₂ ∈ reachSet D W v) (hw₃ : w₃ ∈ reachSet D W v)
    (hU₁ : u₁ ∈ U) (hU₂ : u₂ ∈ U) (hU₃ : u₃ ∈ U)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hw₁_notU : w₁ ∉ U) (hw₂_notU : w₂ ∉ U) (hw₃_notU : w₃ ∉ U)
    (hw12 : w₁ ≠ w₂) (hw13 : w₁ ≠ w₃) (hw23 : w₂ ≠ w₃) :
    15 ≤ drop4 D W U v := by
  let A : Finset V := {u₁, u₂, u₃}
  let B : Finset V := {w₁, w₂, w₃}
  have hA_sub : A ⊆ reachSet D W v := by
    intro z hz
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hB_sub : B ⊆ reachSet D W v := by
    intro z hz
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hzA
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hzB
    rcases hzA with rfl | rfl | rfl <;> rcases hzB with h | h | h <;>
      first | exact hw₁_notU (h ▸ ‹_ ∈ U›) | exact hw₂_notU (h ▸ ‹_ ∈ U›)
            | exact hw₃_notU (h ▸ ‹_ ∈ U›)
  have hA_card : A.card = 3 := by
    simp only [A]
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have hB_card : B.card = 3 := by
    simp only [B]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hw23]
    simp [hw12, hw13]
  have hsum_A : ∑ z ∈ A, phi4Val U z = 12 := by
    calc ∑ z ∈ A, phi4Val U z = ∑ _z ∈ A, 4 := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp [phi4Val_of_mem, hU₁, hU₂, hU₃]
      _ = 12 := by simp [hA_card]
  have hsum_B : ∑ z ∈ B, phi4Val U z = 3 := by
    calc ∑ z ∈ B, phi4Val U z = ∑ _z ∈ B, 1 := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;>
            simp [phi4Val_of_not_mem, hw₁_notU, hw₂_notU, hw₃_notU]
      _ = 3 := by simp [hB_card]
  have hphi : 15 ≤ phi4 (reachSet D W v) U := by
    rw [phi4_eq_sum]
    calc 15 = ∑ z ∈ A ∪ B, phi4Val U z := by rw [Finset.sum_union hdisj, hsum_A, hsum_B]
      _ ≤ ∑ z ∈ reachSet D W v, phi4Val U z :=
          Finset.sum_le_sum_of_subset (Finset.union_subset hA_sub hB_sub)
  rw [drop4_eq]
  omega

/-- Core proof of `Lemma 5` (`lem:subroutine4`): under no sinks, `Sub1Done`, no undecided edges
(`∀ v ∈ U, Disjoint (nbrs D W v) U`), `x ∈ U`, `y ∈ 𝒮ₓ`, and `s ∈ R⁺(y)`, every minimal feasible
solution `S` has either `x` or `s` as a sink in `D[W \ S]`. -/
theorem subroutine4_forced_sink [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {x y s : V}
    (hU : U ⊆ W) (hno_sink : ∀ v ∈ W, (outNbrs D W v).Nonempty)
    (hsub1 : Sub1Done D W U) (hind : ∀ v ∈ U, Disjoint (nbrs D W v) U)
    (hxU : x ∈ U) (hyS : y ∈ survivingSet D W U x) (hs_or : s ∈ outReach D W U y)
    (hmin : IsMinimalFeasible D W U S) :
    IsSinkIn D (W \ S) x ∨ IsSinkIn D (W \ S) s := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hx_not_sink, hs_not_sink⟩ := hboth
  have hxW : x ∈ W := hU hxU
  have hy_out : y ∈ outNbrs D W x := (mem_survivingSet_iff.mp hyS).1
  have hyW : y ∈ W := (mem_outNbrs_iff.mp hy_out).1
  have hadj_xy : D.Adj x y := (mem_outNbrs_iff.mp hy_out).2
  have hsU : s ∈ U := (mem_outReach_iff.mp hs_or).1
  have hsW : s ∈ W := hU hsU
  have hy_in_s : y ∈ inReach D W s := (mem_outReach_iff.mp hs_or).2
  have hy_notU : y ∉ U := by
    intro hyU
    exact Finset.disjoint_left.mp (hind x hxU)
      (mem_nbrs_iff.mpr ⟨hyW, Or.inl hadj_xy⟩) hyU
  have hnot_adj_U : ∀ u ∈ U, ∀ v ∈ U, ¬ D.Adj u v := by
    intro u hu v hv hadj
    exact Finset.disjoint_left.mp (hind u hu) (mem_nbrs_iff.mpr ⟨hU hv, Or.inl hadj⟩) hv
  have hs_ne_x : s ≠ x := by
    intro h
    subst h
    exact Finset.disjoint_left.mp (inReach_disjoint_outNbrs W s) hy_in_s hy_out
  -- Step 1: `s ∉ S`, since `s ∈ U` has no undecided in-neighbor.
  have hs_notS : s ∉ S := by
    intro hsS
    have hmem := mem_outNbrsSet_sinksIn_of_mem_of_mem_undecided hmin hsS hsU
    rw [mem_outNbrsSet_iff] at hmem
    obtain ⟨_, z, hz, hadj⟩ := hmem
    exact hnot_adj_U z (hmin.feasible.sinks_mem z (mem_sinksIn_iff.mp hz)) s hsU hadj
  -- Step 2: `s` reaches some sink `z` in `D[W \ S]`.
  have hs_rem : s ∈ W \ S := Finset.mem_sdiff.mpr ⟨hsW, hs_notS⟩
  obtain ⟨z, hz_sink, hsz⟩ :=
    isKnotFreeIn_iff_forall_reaches_sink.mp hmin.feasible.kfvd.knotFree s hs_rem
  have hzU : z ∈ U := hmin.feasible.sinks_mem z hz_sink
  have hzW : z ∈ W := hU hzU
  have hz_ne_s : z ≠ s := fun h ↦ hs_not_sink (h ▸ hz_sink)
  have hz_ne_x : z ≠ x := fun h ↦ hx_not_sink (h ▸ hz_sink)
  -- Step 3: Split on whether the path `y ~> s` in `W \ N⁺(s)` hits `S`.
  have hpath_ys : ReachesIn D (W \ outNbrs D W s) y s := (mem_inReach_iff.mp hy_in_s).2
  rcases reachesIn_sdiff_or_last_mem hs_notS hpath_ys with
    hclean | ⟨w₁, hw₁_mem, w₁', hw₁'_mem, hadj_w₁, hrest⟩
  · -- Case 2 of paper (`N⁺(z) ∩ P_{(y, s)} = ∅`, in fact `S ∩ P_{(y, s)} = ∅`):
    -- `x, s, z, y, w₁, w₂ ∈ R(z)` gives `drop4 D W U z ≥ 15`, contradiction!
    have hy_notS : y ∉ S := by
      have hy_sdiff : y ∈ (W \ outNbrs D W s) \ S :=
        reachesIn_mem_left
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hsW, not_mem_outNbrs_self W s⟩, hs_notS⟩)
          hclean
      exact (Finset.mem_sdiff.mp hy_sdiff).2
    have hys_WS : ReachesIn D (W \ S) y s :=
      reachesIn_mono (fun u hu ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1, (Finset.mem_sdiff.mp hu).2⟩) hclean
    obtain ⟨w₁, hw₁_WS, hadj_sw₁, hw₁z⟩ := exists_step_of_reachesIn_ne hsz hz_ne_s.symm
    have hw₁W : w₁ ∈ W := (Finset.mem_sdiff.mp hw₁_WS).1
    have hw₁_notS : w₁ ∉ S := (Finset.mem_sdiff.mp hw₁_WS).2
    have hw₁_out_s : w₁ ∈ outNbrs D W s := mem_outNbrs_iff.mpr ⟨hw₁W, hadj_sw₁⟩
    have hw₁_notU : w₁ ∉ U := fun hw₁U ↦ hnot_adj_U s hsU w₁ hw₁U hadj_sw₁
    have hw₁_ne_y : w₁ ≠ y := fun h ↦
      Finset.disjoint_left.mp (inReach_disjoint_outNbrs W s) hy_in_s (h ▸ hw₁_out_s)
    obtain ⟨w₂, hw₂_out⟩ := hno_sink z hzW
    have hw₂W : w₂ ∈ W := (mem_outNbrs_iff.mp hw₂_out).1
    have hw₂_notU : w₂ ∉ U := fun hw₂U ↦ hnot_adj_U z hzU w₂ hw₂U (mem_outNbrs_iff.mp hw₂_out).2
    have hw₂_inS : w₂ ∈ S := outNbrs_subset_of_isSinkIn_sdiff hz_sink hw₂_out
    have hw₂_ne_y : w₂ ≠ y := fun h ↦ hy_notS (h ▸ hw₂_inS)
    have hw₂_ne_w₁ : w₂ ≠ w₁ := fun h ↦ hw₁_notS (h ▸ hw₂_inS)
    have hsub_z : W \ S ⊆ W \ outNbrs D W z :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl W) (outNbrs_subset_of_isSinkIn_sdiff hz_sink)
    have hy_in_z : y ∈ inReach D W z :=
      mem_inReach_iff.mpr ⟨hzW, reachesIn_mono hsub_z (reachesIn_trans hys_WS hsz)⟩
    have hs_in_z : s ∈ inReach D W z :=
      mem_inReach_iff.mpr ⟨hzW, reachesIn_mono hsub_z hsz⟩
    have hw₁_in_z : w₁ ∈ inReach D W z :=
      mem_inReach_iff.mpr ⟨hzW, reachesIn_mono hsub_z hw₁z⟩
    have hx_not_out_z : x ∉ outNbrs D W z := fun h ↦
      hnot_adj_U z hzU x hxU (mem_outNbrs_iff.mp h).2
    have hx_in_z : x ∈ inReach D W z := mem_inReach_iff.mpr ⟨hzW,
      reachesIn_trans (reachesIn_single (Finset.mem_sdiff.mpr ⟨hxW, hx_not_out_z⟩)
        (hsub_z (Finset.mem_sdiff.mpr ⟨hyW, hy_notS⟩)) hadj_xy)
        (reachesIn_mono hsub_z (reachesIn_trans hys_WS hsz))⟩
    have h15 : 15 ≤ drop4 D W U z :=
      fifteen_le_drop4_of_six_mem_reachSet
        (inReach_subset_reachSet D W z hx_in_z)
        (inReach_subset_reachSet D W z hs_in_z)
        (self_mem_reachSet hzW)
        (inReach_subset_reachSet D W z hy_in_z)
        (inReach_subset_reachSet D W z hw₁_in_z)
        (outNbrs_subset_reachSet D W z hw₂_out)
        hxU hsU hzU hs_ne_x.symm hz_ne_x.symm hz_ne_s.symm
        hy_notU hw₁_notU hw₂_notU hw₁_ne_y.symm hw₂_ne_y.symm hw₂_ne_w₁.symm
    have hlt := hsub1 z hzU
    omega
  · -- Case 1 of paper (`w₁ ∈ N⁺(z') ∩ P_{(y, s)}`):
    -- `x, z', s, y, w₁, w₂ ∈ R(s)` gives `drop4 D W U s ≥ 15`, contradiction!
    have hw₁_A : w₁ ∈ W \ outNbrs D W s := (Finset.mem_inter.mp hw₁_mem).1
    have hw₁W : w₁ ∈ W := (Finset.mem_sdiff.mp hw₁_A).1
    have hw₁_inS : w₁ ∈ S := (Finset.mem_inter.mp hw₁_mem).2
    have hw₁'_WS : w₁' ∈ W \ S := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw₁'_mem).1).1, (Finset.mem_sdiff.mp hw₁'_mem).2⟩
    have hw₁_outZ : w₁ ∈ outNbrsSet D W (sinksIn D (W \ S)) := by
      by_contra hnot
      exact hmin.minimal (S.erase w₁) (Finset.erase_ssubset hw₁_inS)
        (isFeasible_erase_of_not_mem_outNbrsSet hmin.feasible hw₁_inS hnot
          (Or.inr ⟨w₁', hw₁'_WS, hadj_w₁⟩))
    rw [mem_outNbrsSet_iff] at hw₁_outZ
    obtain ⟨_, z', hz', hadj_z'w₁⟩ := hw₁_outZ
    have hz'_sink : IsSinkIn D (W \ S) z' := mem_sinksIn_iff.mp hz'
    have hz'U : z' ∈ U := hmin.feasible.sinks_mem z' hz'_sink
    have hz'W : z' ∈ W := hU hz'U
    have hz'_ne_x : z' ≠ x := fun h ↦ hx_not_sink (h ▸ hz'_sink)
    have hz'_ne_s : z' ≠ s := fun h ↦ hs_not_sink (h ▸ hz'_sink)
    have hw₁_notU : w₁ ∉ U := fun hw₁U ↦ hnot_adj_U z' hz'U w₁ hw₁U hadj_z'w₁
    have hw₁_ne_y : w₁ ≠ y := by
      intro h
      subst h
      have hz'_inter : z' ∈ inNbrs D W w₁ ∩ U :=
        Finset.mem_inter.mpr ⟨mem_inNbrs_iff.mpr ⟨hz'W, hadj_z'w₁⟩, hz'U⟩
      rw [(mem_survivingSet_iff.mp hyS).2, Finset.mem_singleton] at hz'_inter
      exact hz'_ne_x hz'_inter
    have hw₁_in_s : w₁ ∈ inReach D W s := mem_inReach_iff.mpr ⟨hsW,
      reachesIn_trans (reachesIn_single hw₁_A (Finset.mem_sdiff.mp hw₁'_mem).1 hadj_w₁)
        (reachesIn_mono Finset.sdiff_subset hrest)⟩
    have hz'_not_out_s : z' ∉ outNbrs D W s := fun h ↦
      hnot_adj_U s hsU z' hz'U (mem_outNbrs_iff.mp h).2
    have hz'_in_s : z' ∈ inReach D W s := mem_inReach_iff.mpr ⟨hsW,
      reachesIn_trans
        (reachesIn_single (Finset.mem_sdiff.mpr ⟨hz'W, hz'_not_out_s⟩) hw₁_A hadj_z'w₁)
        (mem_inReach_iff.mp hw₁_in_s).2⟩
    have hx_not_out_s : x ∉ outNbrs D W s := fun h ↦
      hnot_adj_U s hsU x hxU (mem_outNbrs_iff.mp h).2
    have hy_A : y ∈ W \ outNbrs D W s :=
      reachesIn_mem_left (Finset.mem_sdiff.mpr ⟨hsW, not_mem_outNbrs_self W s⟩) hpath_ys
    have hx_in_s : x ∈ inReach D W s := mem_inReach_iff.mpr ⟨hsW,
      reachesIn_trans (reachesIn_single (Finset.mem_sdiff.mpr ⟨hxW, hx_not_out_s⟩) hy_A hadj_xy)
        hpath_ys⟩
    obtain ⟨w₂, hw₂_out⟩ := hno_sink s hsW
    have hw₂_notU : w₂ ∉ U := fun hw₂U ↦ hnot_adj_U s hsU w₂ hw₂U (mem_outNbrs_iff.mp hw₂_out).2
    have hw₂_ne_y : w₂ ≠ y := fun h ↦
      Finset.disjoint_left.mp (inReach_disjoint_outNbrs W s) hy_in_s (h ▸ hw₂_out)
    have hw₂_ne_w₁ : w₂ ≠ w₁ := fun h ↦
      Finset.disjoint_left.mp (inReach_disjoint_outNbrs W s) hw₁_in_s (h ▸ hw₂_out)
    have h15 : 15 ≤ drop4 D W U s :=
      fifteen_le_drop4_of_six_mem_reachSet
        (inReach_subset_reachSet D W s hx_in_s)
        (inReach_subset_reachSet D W s hz'_in_s)
        (self_mem_reachSet hsW)
        (inReach_subset_reachSet D W s hy_in_s)
        (inReach_subset_reachSet D W s hw₁_in_s)
        (outNbrs_subset_reachSet D W s hw₂_out)
        hxU hz'U hsU hz'_ne_x.symm hs_ne_x.symm hz'_ne_s
        hy_notU hw₁_notU hw₂_notU hw₁_ne_y.symm hw₂_ne_y.symm hw₂_ne_w₁.symm
    have hlt := hsub1 s hsU
    omega

/-- `Lemma 5` (`lem:subroutine4`): under no sinks, `Sub1Done`, no undecided edges, `x ∈ U`,
`y ∈ 𝒮ₓ`, and `s ∈ R⁺(y)`,
`KFVD(D[W], φ) = min (KFVD(Dₓ, φₓ) + |N⁺(x)|) (KFVD(Dₛ, φₛ) + |N⁺(s)|)`. -/
theorem lemma_subroutine4 [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    {W U : Finset V} {x y s : V}
    (hU : U ⊆ W) (hno_sink : ∀ v ∈ W, (outNbrs D W v).Nonempty)
    (hsub1 : Sub1Done D W U) (hind : ∀ v ∈ U, Disjoint (nbrs D W v) U)
    (hxU : x ∈ U) (hyS : y ∈ survivingSet D W U x) (hs_or : s ∈ outReach D W U y) :
    kfvdOpt D W U =
      min (kfvdOpt D (updateSink D W U x).1 (updateSink D W U x).2 + (outNbrs D W x).card)
        (kfvdOpt D (updateSink D W U s).1 (updateSink D W U s).2 + (outNbrs D W s).card) := by
  have hsU : s ∈ U := (mem_outReach_iff.mp hs_or).1
  have hle_side : ∀ v ∈ U, kfvdOpt D W U ≤
      kfvdOpt D (updateSink D W U v).1 (updateSink D W U v).2 + (outNbrs D W v).card := by
    intro v hvU
    obtain ⟨S', hS', hcard'⟩ :=
      exists_isOptimalFeasible D (updateSink D W U v).1 (updateSink D W U v).2
    have hfeas := prop2_backward_feasible hU hvU hS'.feasible
    have hkf' : IsKFVDIn D (W \ reachSet D W v) S' := by
      rw [← updateSink_fst D W U v]
      exact hS'.feasible.kfvd
    have hdisj := (prop2_backward_isKFVDIn (hU hvU) hkf').2.1
    calc kfvdOpt D W U ≤ (outNbrs D W v ∪ S').card := kfvdOpt_le_card hfeas
      _ = (outNbrs D W v).card + S'.card := Finset.card_union_of_disjoint hdisj
      _ = _ := by rw [hcard', add_comm]
  apply Nat.le_antisymm
  · exact le_min (hle_side x hxU) (hle_side s hsU)
  · obtain ⟨S, hS, hcard⟩ := exists_isOptimalFeasible D W U
    have hmin := isMinimalFeasible_of_isOptimalFeasible hS
    rcases subroutine4_forced_sink hU hno_sink hsub1 hind hxU hyS hs_or hmin with hx | hs
    · have hcor := cor2_kfvdOpt_eq hU hS hx
      rw [add_comm] at hcor
      rw [← hcard, hcor]
      exact min_le_left _ _
    · have hcor := cor2_kfvdOpt_eq hU hS hs
      rw [add_comm] at hcor
      rw [← hcard, hcor]
      exact min_le_right _ _

/-- When `y ∈ 𝒮ₓ` has `R⁺(y) = ∅`, every plain-minimal solution `S` with sinks in `U` must have
`x` as a sink (used in Subroutine 4 when `R⁺(y) = ∅`, line 520 of `main.tex`). -/
theorem subroutine4_empty_plainMinimal [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {x y : V}
    (hU : U ⊆ W) (hyS : y ∈ survivingSet D W U x) (hempty : outReach D W U y = ∅)
    (hpm : IsPlainMinimalWithSinksIn D W U S) :
    IsSinkIn D (W \ S) x := by
  by_contra hx
  have hy_notS : y ∉ S := by
    intro hy_inS
    have hcor := outNbrsSet_sinksIn_eq_of_isMinimalKFVDIn hpm.minimalKFVD
    rw [← hcor, mem_outNbrsSet_iff] at hy_inS
    obtain ⟨_, z, hz, hadj⟩ := hy_inS
    have hz_sink : IsSinkIn D (W \ S) z := mem_sinksIn_iff.mp hz
    have hzU : z ∈ U := hpm.sinks_mem z hz_sink
    have hz_inter : z ∈ inNbrs D W y ∩ U :=
      Finset.mem_inter.mpr ⟨mem_inNbrs_iff.mpr ⟨hU hzU, hadj⟩, hzU⟩
    rw [(mem_survivingSet_iff.mp hyS).2, Finset.mem_singleton] at hz_inter
    exact hx (hz_inter ▸ hz_sink)
  have hyW : y ∈ W := (mem_outNbrs_iff.mp (mem_survivingSet_iff.mp hyS).1).1
  obtain ⟨u, hu_sink, hyu⟩ :=
    isKnotFreeIn_iff_forall_reaches_sink.mp hpm.minimalKFVD.kfvd.knotFree y
      (Finset.mem_sdiff.mpr ⟨hyW, hy_notS⟩)
  have huU : u ∈ U := hpm.sinks_mem u hu_sink
  have hout_u : outNbrs D W u ⊆ S := outNbrs_subset_of_isSinkIn_sdiff hu_sink
  have hy_in_u : y ∈ inReach D W u :=
    mem_inReach_iff.mpr ⟨hU huU, reachesIn_mono
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl W) hout_u) hyu⟩
  exact Finset.notMem_empty u (hempty ▸ mem_outReach_iff.mpr ⟨huU, hy_in_u⟩)

end Papers.arxiv_2303_10866
