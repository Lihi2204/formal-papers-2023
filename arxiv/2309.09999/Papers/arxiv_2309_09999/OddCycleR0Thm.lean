module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.OddCycleCondition
public import Papers.arxiv_2309_09999.EDiamond
public import Papers.arxiv_2309_09999.TilingCollections

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
import Papers.arxiv_2309_09999.SecondFundamentalV2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Odd-Cycle Characterization (`thm:R0_OneOddCycle`), Erratum 2, and `EP + v` (`sec:oddcycle`)

Formalizes Corollary 12.15 (`thm:R0_OneOddCycle`, `RGB2_nolineno.tex:737-748`), both Erratum 2
counterexamples disproving the naive sufficiency direction of `thm:R0_OneOddCycle`(b), and the
face-subdivision construction `EP + v` of Section 14 (`RGB2_nolineno.tex:867-869`) from
`arXiv:2309.09999v1`:

1. **Corollary 12.15 `thm:R0_OneOddCycle` (a), (c), and Repaired (b)**:
   - `not_colorable_four_iff_forall_mpgRTiling_odd_cycle` (`(a)`): an MPG `M` is non-`4`-colorable
     iff every MPG R-tiling `T_r` on `M` contains at least one odd simple cycle.
   - `exists_mpgRTiling_oddCycleNumber_one_through_edge` (`(c)`): for any `EP ∈ eMPGN4` and any
     edge `e = d₀`, there is an MPG R-tiling `T_r` on `EP` with `oddCycleNumber G T_r = 1` whose
     every odd simple cycle passes through `e`.
   - `not_colorable_four_and_exists_oc_one_of_ep` (repaired `(b)`): every `EP ∈ eMPGN4` is
     non-`4`-colorable and admits an MPG R-tiling with `oddCycleNumber = 1`.
2. **Erratum 2 Counterexample 1 (`K₅ - {e}`)**:
   - Constructs `k5MinusEdgePlanarMap` (`IsMPG`, `4`-colorable, `¬ IsExtremumNon4ColorableMPG`)
     with explicit R-tiling `{s(0, 1), s(1, 2), s(0, 2)}` having `oddCycleNumber = 1`, disproving
     the unconditional sufficiency claim in `thm:R0_OneOddCycle`(b) (`not_thmR0_oneOddCycle_b`).
3. **Section 14 `EP + v` and Erratum 2 Counterexample 2**:
   - Constructs `subdivideFaceGraph` and `subdivideFacePlanarMap` (`EP + v`) via `PlanarMap.addLeaf`
     and two `PlanarMap.addChord` steps across an arbitrary face triangle `w-x-y-w` of `EP`.
   - Proves `isMPG_subdivideFacePlanarMap`, `degree_none_subdivideFaceGraph` (`deg(v) = 3`),
     `separating_triangle_subdivideFacePlanarMap` (`w-x-y-w` becomes nontrivial),
     `subdivideFaceGraph_not_colorable_four`, `subdivideFacePlanarMap_not_ep`, failure of
     `thm:R0G2B4` on `(EP + v) - {vw}` (`subdivideFace_delete_vw_collections_empty`), and an
     explicit MPG R-tiling on `EP + v` with `oddCycleNumber = 1`
     (`subdivideFace_exists_mpgRTiling_oddCycleNumber_one`), refuting the backward implication of
     `thm:R0_OneOddCycle`(b) even among non-`4`-colorable MPGs (`not_thmR0_oneOddCycle_b_non4col`).

## Formalization Notes

* In `arXiv:2309.09999v1`, Corollary 12.15 `thm:R0_OneOddCycle`(b) (`RGB2_nolineno.tex:742`) claims
  `$M \in e\mathcal{MPGN}4$ if and only if there is an R-tiling on $M$ with $oc(T_{r}) = 1$`. Both
  the `4`-colorable triangular bipyramid `K₅ - {e}` (`k5MinusEdge_rtiling_oddCycleNumber_one`) and
  the non-`4`-colorable face subdivision `EP + v`
  (`subdivideFace_exists_mpgRTiling_oddCycleNumber_one`)
  are MPGs admitting `oc(T_r) = 1` R-tilings without belonging to `eMPGN4`.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Corollary `thm:R0_OneOddCycle` (`RGB2_nolineno.tex:737-748`) -/

section CorollaryR0OddCycle

variable {V : Type*}

/-- **Corollary `thm:R0_OneOddCycle`(a) (`RGB2_nolineno.tex:741`)**: a finite MPG `M` is
non-`4`-colorable if and only if every MPG R-tiling `T_r` on `M` contains at least one odd
simple cycle. -/
theorem not_colorable_four_iff_forall_mpgRTiling_odd_cycle [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) :
    ¬ G.Colorable 4 ↔
      ∀ T_r : Set (Sym2 V), IsMPGRTiling M T_r →
        ∃ (u : V) (p : (edgeSubgraph G T_r).Walk u u), p.IsCycle ∧ Odd p.length := by
  rw [hM.colorable_four_iff_exists_mpgRTilingStar, not_exists]
  constructor
  · intro hno T_r hT
    have hnbip : ¬ (edgeSubgraph G T_r).Colorable 2 :=
      fun hb ↦ hno T_r ((isMPGRTilingStar_iff M T_r).mpr ⟨hT, hb⟩)
    rw [colorable_two_iff_no_odd_cycle] at hnbip
    push Not at hnbip
    obtain ⟨u, p, hp, hne⟩ := hnbip
    exact ⟨u, p, hp, hne⟩
  · intro hall T_r hT_star
    obtain ⟨hT, hbip⟩ := (isMPGRTilingStar_iff M T_r).mp hT_star
    obtain ⟨u, p, hp, hodd⟩ := hall T_r hT
    exact (Nat.not_even_iff_odd.mpr hodd)
      ((colorable_two_iff_no_odd_cycle.mp hbip) u p hp)

/-- Equivalent `oddCycleNumber` form of Corollary `thm:R0_OneOddCycle`(a): `M` is
non-`4`-colorable iff every MPG R-tiling `T_r` has `0 < oddCycleNumber G T_r`. -/
theorem not_colorable_four_iff_forall_mpgRTiling_oddCycleNumber_pos [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) :
    ¬ G.Colorable 4 ↔
      ∀ T_r : Set (Sym2 V), IsMPGRTiling M T_r → 0 < oddCycleNumber G T_r := by
  rw [hM.colorable_four_iff_exists_mpgRTilingStar, not_exists]
  constructor
  · intro hno T_r hT
    rw [Nat.pos_iff_ne_zero, ne_eq, oddCycleNumber_eq_zero_iff]
    exact fun hb ↦ hno T_r ((isMPGRTilingStar_iff M T_r).mpr ⟨hT, hb⟩)
  · intro hall T_r hT_star
    obtain ⟨hT, hbip⟩ := (isMPGRTilingStar_iff M T_r).mp hT_star
    have hpos := hall T_r hT
    rw [Nat.pos_iff_ne_zero, ne_eq, oddCycleNumber_eq_zero_iff] at hpos
    exact hpos hbip

/-- **Corollary `thm:R0_OneOddCycle`(c) (`RGB2_nolineno.tex:743`)**: for any extremum
non-`4`-colorable MPG `EP` and any edge `e = d₀`, there exists an MPG R-tiling `T_r` on `EP` with
`oc(T_r) = 1` containing `e`, and every odd simple cycle of `T_r` passes through `e`. -/
theorem exists_mpgRTiling_oddCycleNumber_one_through_edge [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    ∃ T_r : Set (Sym2 V),
      IsMPGRTiling M T_r ∧ oddCycleNumber G T_r = 1 ∧
      s(d₀.fst, d₀.snd) ∈ T_r ∧
      (∃ (u : V) (p : (edgeSubgraph G T_r).Walk u u), p.IsCycle ∧ Odd p.length) ∧
      ∀ (u : V) (p : (edgeSubgraph G T_r).Walk u u),
        p.IsCycle → Odd p.length → s(d₀.fst, d₀.snd) ∈ p.edges := by
  have hM := hEP.isMPG
  have hcard4 : 4 ≤ Nat.card V :=
    le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)
  obtain ⟨⟨⟨T_rQ, hTrQ⟩, _⟩, _⟩ := second_fundamental_v2 hEP d₀
  rw [mem_rt0r_iff, isRTilingStar_iff] at hTrQ
  obtain ⟨⟨hR_Q, hbip_Q⟩, h_outer⟩ := hTrQ
  let T_r : Set (Sym2 V) := insert s(d₀.fst, d₀.snd) T_rQ
  have hT_r : IsMPGRTiling M T_r := mpgRTiling_insert_deleteEdge hM hcard4 d₀ hR_Q h_outer
  have hsub_eq : edgeSubgraph G T_rQ =
      edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) T_rQ := by
    ext u v
    simp only [edgeSubgraph_adj, deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨fun ⟨huv, hm⟩ ↦ ⟨⟨huv, fun heq ↦ ?_⟩, hm⟩, fun ⟨⟨huv, _⟩, hm⟩ ↦ ⟨huv, hm⟩⟩
    have hmem := hR_Q.subset_edgeSet hm
    rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at hmem
    exact hmem.2 heq
  have hbip_T_rQ : (edgeSubgraph G T_rQ).Colorable 2 := hsub_eq ▸ hbip_Q
  have hnot_bip : ¬ (edgeSubgraph G T_r).Colorable 2 := fun hb ↦
    hEP.not_colorable_four
      ((hM.colorable_four_iff_exists_mpgRTilingStar).mpr
        ⟨T_r, (isMPGRTilingStar_iff M T_r).mpr ⟨hT_r, hb⟩⟩)
  have hoc : oddCycleNumber G T_r = 1 :=
    oddCycleNumber_insert_eq_one G T_rQ s(d₀.fst, d₀.snd) hbip_T_rQ hnot_bip
  have hex_odd : ∃ (u : V) (p : (edgeSubgraph G T_r).Walk u u), p.IsCycle ∧ Odd p.length := by
    rw [colorable_two_iff_no_odd_cycle] at hnot_bip
    push Not at hnot_bip
    obtain ⟨u, p, hp, hne⟩ := hnot_bip
    exact ⟨u, p, hp, hne⟩
  refine ⟨T_r, hT_r, hoc, Set.mem_insert _ _, hex_odd, fun u p hp hodd ↦ ?_⟩
  exact mem_edges_of_odd_isCycle_insert hbip_T_rQ hp hodd

/-- **Repaired Forward Implication of `thm:R0_OneOddCycle`(b) (`RGB2_nolineno.tex:742`)**: every
extremum non-`4`-colorable MPG `EP` is non-`4`-colorable and admits an MPG R-tiling `T_r` with
`oddCycleNumber G T_r = 1`. -/
theorem not_colorable_four_and_exists_oc_one_of_ep [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) :
    ¬ G.Colorable 4 ∧
      ∃ T_r : Set (Sym2 V), IsMPGRTiling M T_r ∧ oddCycleNumber G T_r = 1 := by
  let _ := Fintype.ofFinite V
  have hM := hEP.isMPG
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    have := hM.1; rw [Nat.card_eq_fintype_card] at this; omega)
  have hconn := hM.2.1.connected (by decide)
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨w₀, hw₀⟩ := no_isolated_of_connected hconn v₀
  let d₀ : G.Dart := ⟨(v₀, w₀), hw₀⟩
  obtain ⟨T_r, hT_r, hoc, _⟩ := exists_mpgRTiling_oddCycleNumber_one_through_edge hEP d₀
  exact ⟨hEP.not_colorable_four, T_r, hT_r, hoc⟩

end CorollaryR0OddCycle

/-! ### 2. Erratum 2 Counterexample 1: `K₅ - {e}` (`Fin 5`) -/

section CounterexampleK5MinusEdge

/-- The `5`-vertex triangular bipyramid `K₅ - {s(3, 4)}`: equator `0-1-2` and poles `3, 4`. -/
def k5MinusEdge : SimpleGraph (Fin 5) where
  Adj x y := x ≠ y ∧ s(x, y) ≠ s(3, 4)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun heq ↦ h (Sym2.eq_swap.trans heq)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelK5MinusEdgeAdj : DecidableRel k5MinusEdge.Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ s(x, y) ≠ s(3, 4)))

private def k5RotFun (u v : Fin 5) : Fin 5 :=
  match u.val, v.val with
  | 0, 1 => 4 | 0, 4 => 2 | 0, 2 => 3 | 0, 3 => 1
  | 1, 0 => 3 | 1, 3 => 2 | 1, 2 => 4 | 1, 4 => 0
  | 2, 0 => 4 | 2, 4 => 1 | 2, 1 => 3 | 2, 3 => 0
  | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 0
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0
  | _, _ => v

private def k5RotInvFun (u v : Fin 5) : Fin 5 :=
  match u.val, v.val with
  | 0, 4 => 1 | 0, 2 => 4 | 0, 3 => 2 | 0, 1 => 3
  | 1, 3 => 0 | 1, 2 => 3 | 1, 4 => 2 | 1, 0 => 4
  | 2, 4 => 0 | 2, 1 => 4 | 2, 3 => 1 | 2, 0 => 3
  | 3, 2 => 0 | 3, 1 => 2 | 3, 0 => 1
  | 4, 1 => 0 | 4, 2 => 1 | 4, 0 => 2
  | _, _ => v

private def k5FaceId (u v : Fin 5) : Fin 6 :=
  match u.val, v.val with
  | 0, 1 => 0 | 1, 3 => 0 | 3, 0 => 0
  | 1, 2 => 1 | 2, 3 => 1 | 3, 1 => 1
  | 2, 0 => 2 | 0, 3 => 2 | 3, 2 => 2
  | 1, 0 => 3 | 0, 4 => 3 | 4, 1 => 3
  | 2, 1 => 4 | 1, 4 => 4 | 4, 2 => 4
  | 0, 2 => 5 | 2, 4 => 5 | 4, 0 => 5
  | _, _ => 0

private def k5RotPerm : Perm k5MinusEdge.Dart where
  toFun d := ⟨(d.fst, k5RotFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩
    revert h; fin_cases u <;> fin_cases v <;> decide⟩
  invFun d := ⟨(d.fst, k5RotInvFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩
    revert h; fin_cases u <;> fin_cases v <;> decide⟩
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    apply Dart.ext; revert h; fin_cases u <;> fin_cases v <;> decide
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    apply Dart.ext; revert h; fin_cases u <;> fin_cases v <;> decide

private lemma k5RotPerm_sameCycle (d₁ d₂ : k5MinusEdge.Dart) (hfst : d₁.fst = d₂.fst) :
    k5RotPerm.SameCycle d₁ d₂ := by
  have h4 : ∀ a b : k5MinusEdge.Dart, a.fst = b.fst →
      b = a ∨ b = k5RotPerm a ∨ b = (k5RotPerm ^ 2) a ∨ b = (k5RotPerm ^ 3) a := by decide
  rcases h4 d₁ d₂ hfst with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, by rw [zpow_one]⟩
  · exact ⟨(2 : ℕ), by rw [zpow_natCast]⟩
  · exact ⟨(3 : ℕ), by rw [zpow_natCast]⟩

/-- Combinatorial planar map structure on `k5MinusEdge` with `6` triangular faces. -/
def k5MinusEdgePlanarMap : PlanarMap k5MinusEdge where
  rot := k5RotPerm
  rot_fst _ := rfl
  sameCycle_of_fst_eq := k5RotPerm_sameCycle
  euler_eq_two := by
    have hcard : Fintype.card k5MinusEdge.Dart = 18 := by decide
    have hD : Nat.card k5MinusEdge.Dart = 18 := by rw [Nat.card_eq_fintype_card, hcard]
    have hE : TauCeti.orbitCount k5MinusEdge.dartSymmPerm = 9 := by
      have hpm := (k5MinusEdge.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
      rw [hD] at hpm; omega
    have hV : TauCeti.orbitCount k5RotPerm = 5 := by
      have hz : ∀ (m : ℤ) (d : k5MinusEdge.Dart), ((k5RotPerm ^ m) d).fst = d.fst := fun m ↦
        Int.induction_on m (fun _ ↦ rfl)
          (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih]; rfl)
          (fun n ih d ↦ by
            rw [zpow_sub_one, Perm.mul_apply, ih]
            change (k5RotPerm⁻¹ d).fst = d.fst; rfl)
      let φV : Quotient (SameCycle.setoid k5RotPerm) → Fin 5 :=
        Quotient.lift (fun d : k5MinusEdge.Dart ↦ d.fst) fun _ _ ⟨k, hk⟩ ↦ by rw [← hk, hz]
      have hinj : Function.Injective φV := fun q₁ q₂ h ↦ by
        induction q₁ using Quotient.inductionOn with | _ a =>
        induction q₂ using Quotient.inductionOn with | _ b =>
        exact Quotient.sound (k5RotPerm_sameCycle a b h)
      have hsurj : Function.Surjective φV := fun u ↦ by
        fin_cases u
        · exact ⟨Quotient.mk _ ⟨(0, 1), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(1, 0), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(2, 0), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(3, 0), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(4, 0), by decide⟩, rfl⟩
      rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φV ⟨hinj, hsurj⟩), Nat.card_fin]
    have hF : TauCeti.orbitCount (k5MinusEdge.dartSymmPerm * k5RotPerm) = 6 := by
      rw [TauCeti.orbitCount_mul_comm]
      let fp := k5RotPerm * k5MinusEdge.dartSymmPerm
      have hid_step : ∀ d : k5MinusEdge.Dart,
          k5FaceId (fp d).fst (fp d).snd = k5FaceId d.fst d.snd := by
        rintro ⟨⟨u, v⟩, h⟩; revert h; fin_cases u <;> fin_cases v <;> decide
      have hid_inv : ∀ d : k5MinusEdge.Dart,
          k5FaceId (fp⁻¹ d).fst (fp⁻¹ d).snd = k5FaceId d.fst d.snd := fun d ↦ by
        have h := hid_step (fp⁻¹ d); simpa [fp] using h.symm
      have hid_zpow : ∀ (m : ℤ) (d : k5MinusEdge.Dart),
          k5FaceId ((fp ^ m) d).fst ((fp ^ m) d).snd = k5FaceId d.fst d.snd := fun m ↦
        Int.induction_on m (fun _ ↦ rfl)
          (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hid_step])
          (fun n ih d ↦ by rw [zpow_sub_one, Perm.mul_apply, ih, hid_inv])
      let φF : Quotient (SameCycle.setoid fp) → Fin 6 :=
        Quotient.lift (fun d : k5MinusEdge.Dart ↦ k5FaceId d.fst d.snd)
          fun _ _ ⟨k, hk⟩ ↦ by rw [← hk, hid_zpow]
      have hcyc3 : ∀ a b : k5MinusEdge.Dart, k5FaceId a.fst a.snd = k5FaceId b.fst b.snd →
          b = a ∨ b = fp a ∨ b = (fp ^ 2) a := by decide
      have hinj : Function.Injective φF := fun q₁ q₂ h ↦ by
        induction q₁ using Quotient.inductionOn with | _ a =>
        induction q₂ using Quotient.inductionOn with | _ b =>
        apply Quotient.sound
        rcases hcyc3 a b h with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, by rw [zpow_one]⟩
        · exact ⟨(2 : ℕ), by rw [zpow_natCast]⟩
      have hsurj : Function.Surjective φF := fun f ↦ by
        fin_cases f
        · exact ⟨Quotient.mk _ ⟨(0, 1), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(1, 2), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(2, 0), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(1, 0), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(2, 1), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(0, 2), by decide⟩, rfl⟩
      rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φF ⟨hinj, hsurj⟩), Nat.card_fin]
    rw [hV, hE, hF, hD]; rfl

/-- `k5MinusEdgePlanarMap` is a maximal planar graph (`IsMPG`). -/
theorem isMPG_k5MinusEdgePlanarMap : IsMPG k5MinusEdgePlanarMap := by
  have hcard : 3 ≤ Nat.card (Fin 5) := by rw [Nat.card_fin]; decide
  have h2 : k5MinusEdge.IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff_card]
    refine ⟨by decide, fun w ↦ ?_⟩
    by_cases hw0 : w = 0
    · subst hw0
      let r₀ : ({(0 : Fin 5)}ᶜ : Set (Fin 5)) := ⟨1, by decide⟩
      have h1 : ∀ x : ({(0 : Fin 5)}ᶜ : Set (Fin 5)),
          (k5MinusEdge.induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))).Reachable r₀ x := by
        rintro ⟨x, hx⟩
        fin_cases x
        · exact (hx rfl).elim
        · exact .refl _
        · exact SimpleGraph.Adj.reachable (show k5MinusEdge.Adj 1 2 by decide)
        · exact SimpleGraph.Adj.reachable (show k5MinusEdge.Adj 1 3 by decide)
        · exact SimpleGraph.Adj.reachable (show k5MinusEdge.Adj 1 4 by decide)
      exact (connected_iff _).mpr ⟨fun x y ↦ (h1 x).symm.trans (h1 y), ⟨r₀⟩⟩
    · let r₀ : ({w}ᶜ : Set (Fin 5)) := ⟨0, Ne.symm hw0⟩
      have h0 : ∀ x : ({w}ᶜ : Set (Fin 5)),
          (k5MinusEdge.induce ({w}ᶜ : Set (Fin 5))).Reachable r₀ x := by
        rintro ⟨x, _⟩
        by_cases hx0 : x = 0
        · subst hx0; exact .refl _
        · have hadj : k5MinusEdge.Adj 0 x := by revert hx0; fin_cases x <;> decide
          exact SimpleGraph.Adj.reachable hadj
      exact (connected_iff _).mpr ⟨fun x y ↦ (h0 x).symm.trans (h0 y), ⟨r₀⟩⟩
  have hpow3 : ∀ d : k5MinusEdge.Dart, (k5MinusEdgePlanarMap.facePerm ^ 3) d = d := by decide
  refine ⟨hcard, h2, fun d ↦ ?_⟩
  have hge3 := three_le_minimalPeriod_facePerm h2 k5MinusEdgePlanarMap d
  have hp3 : Function.IsPeriodicPt k5MinusEdgePlanarMap.facePerm 3 d := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hpow3 d
  have hle3 := hp3.minimalPeriod_le (by decide)
  omega

/-- `k5MinusEdge` is `4`-colorable (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 3, 4 ↦ 3`). -/
theorem colorable_four_k5MinusEdge : k5MinusEdge.Colorable 4 := by
  let f : Fin 5 → Fin 4
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3
  refine ⟨Coloring.mk f fun {x y} hxy ↦ ?_⟩
  revert hxy; fin_cases x <;> fin_cases y <;> decide

/-- `k5MinusEdgePlanarMap` is NOT in `eMPGN4`. -/
theorem k5MinusEdge_not_ep : ¬ IsExtremumNon4ColorableMPG k5MinusEdgePlanarMap :=
  fun hEP ↦ hEP.not_colorable_four colorable_four_k5MinusEdge

/-- **Erratum 2 Counterexample 1 (`K₅ - {e}`)**: `T_r := {s(0, 1), s(1, 2), s(0, 2)}` is an
MPG R-tiling on `k5MinusEdgePlanarMap` with `oddCycleNumber k5MinusEdge T_r = 1`. -/
theorem k5MinusEdge_rtiling_oddCycleNumber_one :
    let T_r : Set (Sym2 (Fin 5)) := {s(0, 1), s(1, 2), s(0, 2)}
    IsMPGRTiling k5MinusEdgePlanarMap T_r ∧ oddCycleNumber k5MinusEdge T_r = 1 := by
  intro T_r
  have hT : IsMPGRTiling k5MinusEdgePlanarMap T_r := by
    refine ⟨fun e he ↦ ?_, fun d ↦ ?_⟩
    · simp only [T_r, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> decide
    · revert d; decide
  let T_base : Set (Sym2 (Fin 5)) := {s(1, 2), s(0, 2)}
  have hsub : T_r = insert s(0, 1) T_base := rfl
  have hbip : (edgeSubgraph k5MinusEdge T_base).Colorable 2 := by
    let f : Fin 5 → Fin 2
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0
    refine ⟨Coloring.mk f fun {x y} hxy ↦ ?_⟩
    rw [edgeSubgraph_adj] at hxy
    rcases hxy with ⟨hK, hm⟩
    simp only [T_base, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with heq | heq <;> rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  have hnot : ¬ (edgeSubgraph k5MinusEdge T_r).Colorable 2 := by
    intro hb
    have h01 : (edgeSubgraph k5MinusEdge T_r).Adj 0 1 :=
      edgeSubgraph_adj.mpr ⟨by decide, by simp [T_r]⟩
    have h12 : (edgeSubgraph k5MinusEdge T_r).Adj 1 2 :=
      edgeSubgraph_adj.mpr ⟨by decide, by simp [T_r]⟩
    have h20 : (edgeSubgraph k5MinusEdge T_r).Adj 2 0 :=
      edgeSubgraph_adj.mpr ⟨by decide, by simp [T_r, Sym2.eq_swap]⟩
    let c3 : (edgeSubgraph k5MinusEdge T_r).Walk (0 : Fin 5) 0 :=
      .cons h01 (.cons h12 (.cons h20 .nil))
    have hev := even_length_of_colorable_two hb c3
    change Even (3 : ℕ) at hev
    exact absurd hev (by decide)
  exact ⟨hT, hsub ▸ oddCycleNumber_insert_eq_one k5MinusEdge T_base s(0, 1) hbip hnot⟩

/-- **Disproof of Unconditional `thm:R0_OneOddCycle`(b) (`RGB2_nolineno.tex:742`)**: an MPG `M`
admitting an MPG R-tiling with `oc(T_r) = 1` need NOT belong to `eMPGN4`. -/
theorem not_thmR0_oneOddCycle_b.{u} :
    ¬ (∀ (W : Type u) [Finite W] (G : SimpleGraph W) (M : PlanarMap G),
        IsMPG M → (∃ T_r : Set (Sym2 W), IsMPGRTiling M T_r ∧ oddCycleNumber G T_r = 1) →
        IsExtremumNon4ColorableMPG M) := by
  intro hall
  let G' : SimpleGraph (ULift.{u} (Fin 5)) := k5MinusEdge.comap Equiv.ulift
  let iso : k5MinusEdge ≃g G' := { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
  let M' : PlanarMap G' := k5MinusEdgePlanarMap.ofIso iso
  let T_r' : Set (Sym2 (ULift.{u} (Fin 5))) := {s(⟨0⟩, ⟨1⟩), s(⟨1⟩, ⟨2⟩), s(⟨0⟩, ⟨2⟩)}
  let T_base' : Set (Sym2 (ULift.{u} (Fin 5))) := {s(⟨1⟩, ⟨2⟩), s(⟨0⟩, ⟨2⟩)}
  have hT_orig := k5MinusEdge_rtiling_oddCycleNumber_one.1
  have hmem_iff : ∀ a b : Fin 5, s((⟨a⟩ : ULift.{u} (Fin 5)), ⟨b⟩) ∈ T_r' ↔
      s(a, b) ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Set (Sym2 (Fin 5))) := fun a b ↦ by
    simp [T_r']
  have hT' : IsMPGRTiling M' T_r' := by
    refine ⟨fun e he ↦ ?_, fun d ↦ ?_⟩
    · simp only [T_r', Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> decide
    · obtain ⟨d₀, rfl⟩ := (PlanarMap.dartEquivOfIso iso).surjective d
      have h1 := PlanarMap.ofIso_facePerm iso k5MinusEdgePlanarMap d₀
      have h2 :=
        PlanarMap.ofIso_facePerm iso k5MinusEdgePlanarMap (k5MinusEdgePlanarMap.facePerm d₀)
      change (k5MinusEdgePlanarMap.ofIso iso).facePerm (PlanarMap.dartEquivOfIso iso d₀) =
        PlanarMap.dartEquivOfIso iso (k5MinusEdgePlanarMap.facePerm d₀) at h1
      change (k5MinusEdgePlanarMap.ofIso iso).facePerm
        (PlanarMap.dartEquivOfIso iso (k5MinusEdgePlanarMap.facePerm d₀)) =
        PlanarMap.dartEquivOfIso iso ((k5MinusEdgePlanarMap.facePerm ^ 2) d₀) at h2
      have hpow2 : ((M'.facePerm ^ 2) (PlanarMap.dartEquivOfIso iso d₀)) =
          PlanarMap.dartEquivOfIso iso ((k5MinusEdgePlanarMap.facePerm ^ 2) d₀) := by
        rw [pow_two, Perm.mul_apply, h1, h2]
      have hfst : ∀ z : k5MinusEdge.Dart, (PlanarMap.dartEquivOfIso iso z).fst = ⟨z.fst⟩ :=
        fun z ↦ PlanarMap.dartEquivOfIso_fst iso z
      have hsnd : ∀ z : k5MinusEdge.Dart, (PlanarMap.dartEquivOfIso iso z).snd = ⟨z.snd⟩ :=
        fun z ↦ PlanarMap.dartEquivOfIso_snd iso z
      have h0 := hT_orig.face_unique d₀
      dsimp only [M']; rw [h1, hpow2]
      simpa only [hfst, hsnd, hmem_iff] using h0
  have hbip' : (edgeSubgraph G' T_base').Colorable 2 := by
    let f : ULift.{u} (Fin 5) → Fin 2 := fun x ↦ match x.down with
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0
    refine ⟨Coloring.mk f fun {x y} hxy ↦ ?_⟩
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    obtain ⟨hK, hm⟩ := edgeSubgraph_adj.mp hxy
    change k5MinusEdge.Adj x y at hK
    simp only [T_base', Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff,
      ULift.up_inj] at hm
    rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have hnot' : ¬ (edgeSubgraph G' T_r').Colorable 2 := by
    rintro ⟨C'⟩
    have h01 : (edgeSubgraph G' T_r').Adj ⟨0⟩ ⟨1⟩ :=
      edgeSubgraph_adj.mpr ⟨by decide, by simp [T_r']⟩
    have h12 : (edgeSubgraph G' T_r').Adj ⟨1⟩ ⟨2⟩ :=
      edgeSubgraph_adj.mpr ⟨by decide, by simp [T_r']⟩
    have h20 : (edgeSubgraph G' T_r').Adj ⟨2⟩ ⟨0⟩ :=
      edgeSubgraph_adj.mpr ⟨by decide, by simp [T_r', Sym2.eq_swap]⟩
    have hev := even_length_of_colorable_two ⟨C'⟩
      (.cons h01 (.cons h12 (.cons h20 .nil)) : (edgeSubgraph G' T_r').Walk ⟨0⟩ ⟨0⟩)
    change Even (3 : ℕ) at hev; exact absurd hev (by decide)
  have hEP' := hall (ULift.{u} (Fin 5)) G' M' (isMPG_k5MinusEdgePlanarMap.ofIso iso)
    ⟨T_r', hT', oddCycleNumber_insert_eq_one G' T_base' s(⟨0⟩, ⟨1⟩) hbip' hnot'⟩
  exact hEP'.not_colorable_four ⟨colorable_four_k5MinusEdge.some.comap iso.symm.toHom⟩

end CounterexampleK5MinusEdge

/-! ### 3. Face Subdivision `EP + v` (Section 14 Remark & Erratum 2 Counterexample 2) -/

section SubdivideFace

variable {V : Type*}

/-- Subdividing the triangular face of `d₀` (`w → x → y → w`) in `M` by inserting a new vertex
`none` adjacent to `{w, x, y}` (`EP + v`, `RGB2_nolineno.tex:867`). -/
def subdivideFaceGraph {G : SimpleGraph V} (M : PlanarMap G) (d₀ : G.Dart) :
    SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some u, some v => G.Adj u v
    | none, some z => z = d₀.fst ∨ z = d₀.snd ∨ z = (M.facePerm d₀).snd
    | some z, none => z = d₀.fst ∨ z = d₀.snd ∨ z = (M.facePerm d₀).snd
    | none, none => False
  symm := ⟨fun a b h ↦ match a, b with
    | some _, some _ => h.symm
    | none, some _ => h
    | some _, none => h
    | none, none => h⟩
  loopless := ⟨fun a h ↦ match a with
    | some _ => G.loopless.irrefl _ h
    | none => h⟩

@[simp]
theorem subdivideFaceGraph_adj_some {G : SimpleGraph V} (M : PlanarMap G) (d₀ : G.Dart)
    (u v : V) :
    (subdivideFaceGraph M d₀).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

@[simp]
theorem subdivideFaceGraph_adj_none_some {G : SimpleGraph V} (M : PlanarMap G) (d₀ : G.Dart)
    (z : V) :
    (subdivideFaceGraph M d₀).Adj none (some z) ↔
      z = d₀.fst ∨ z = d₀.snd ∨ z = (M.facePerm d₀).snd := Iff.rfl

@[simp]
theorem subdivideFaceGraph_adj_some_none {G : SimpleGraph V} (M : PlanarMap G) (d₀ : G.Dart)
    (z : V) :
    (subdivideFaceGraph M d₀).Adj (some z) none ↔
      z = d₀.fst ∨ z = d₀.snd ∨ z = (M.facePerm d₀).snd := Iff.rfl

theorem subdivideFaceGraph_adj_none_none {G : SimpleGraph V} (M : PlanarMap G) (d₀ : G.Dart) :
    ¬ (subdivideFaceGraph M d₀).Adj none none := id

private lemma triangle_face_vertices_ne {G : SimpleGraph V} {M : PlanarMap G} (hM : IsMPG M)
    (d₀ : G.Dart) :
    let w := d₀.fst
    let x := d₀.snd
    let y := (M.facePerm d₀).snd
    w ≠ x ∧ x ≠ y ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y w := by
  intro w x y
  have h1 : x = (M.facePerm d₀).fst := (M.facePerm_fst d₀).symm
  have hxy : G.Adj x y := h1 ▸ (M.facePerm d₀).adj
  have h3 : (M.facePerm ^ 3) d₀ = d₀ := by
    have h := facePerm_pow_minimalPeriod M d₀; rwa [hM.2.2 d₀] at h
  have hf2 : ((M.facePerm ^ 2) d₀).fst = y := by
    rw [pow_two, Perm.mul_apply, M.facePerm_fst]
  have hs2 : ((M.facePerm ^ 2) d₀).snd = w := by
    have h := M.facePerm_fst ((M.facePerm ^ 2) d₀)
    rw [← Perm.mul_apply, ← pow_succ', h3] at h
    exact h.symm
  have hyw : G.Adj y w := by rw [← hf2, ← hs2]; exact ((M.facePerm ^ 2) d₀).adj
  exact ⟨d₀.fst_ne_snd, hxy.ne, hyw.ne, hxy, hyw⟩

/-- Degree of the inserted subdivision vertex `none` in `EP + v` is `3`
(`RGB2_nolineno.tex:867`). -/
theorem degree_none_subdivideFaceGraph [Fintype V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₀ : G.Dart) [DecidableRel (subdivideFaceGraph M d₀).Adj] :
    (subdivideFaceGraph M d₀).degree none = 3 := by
  classical
  let w := d₀.fst; let x := d₀.snd; let y := (M.facePerm d₀).snd
  obtain ⟨hwx, hxy, hyw, _⟩ := triangle_face_vertices_ne hM d₀
  have hnb : (subdivideFaceGraph M d₀).neighborFinset none = {some w, some x, some y} := by
    ext z
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases z with _ | z
    · simp only [subdivideFaceGraph_adj_none_none, reduceCtorEq, false_or]
    · simp only [subdivideFaceGraph_adj_none_some, Option.some.injEq, w, x, y]
  rw [← card_neighborFinset_eq_degree, hnb,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton, Option.some.injEq]
    exact hxy
  · simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, not_or]
    exact ⟨hwx, hyw.symm⟩

private lemma addChord_facePerm_inl_of_ne [Finite V] {G : SimpleGraph V} (M : PlanarMap G)
    {d₁ d₂ : G.Dart} (hface : M.SameFace d₁ d₂) (hne : d₁.fst ≠ d₂.fst)
    (hnadj : ¬ G.Adj d₁.fst d₂.fst) {d : G.Dart}
    (h1 : M.facePerm d ≠ d₁) (h2 : M.facePerm d ≠ d₂) :
    (M.addChord hface hne hnadj).facePerm (dartEquivAddEdge G hne hnadj (Sum.inl d)) =
      dartEquivAddEdge G hne hnadj (Sum.inl (M.facePerm d)) := by
  let _ := Classical.decEq G.Dart
  let e := dartEquivAddEdge G hne hnadj
  have hrot : (M.addChord hface hne hnadj).rot = e.permCongr (addChordSumRot M d₁ d₂) := rfl
  have hfp : (M.addChord hface hne hnadj).facePerm =
      e.permCongr (addChordSumRot M d₁ d₂ * addEdgeSumSymm G) := by
    rw [PlanarMap.facePerm_def, hrot, ← addEdgeSumSymm_permCongr (G := G) hne hnadj,
      ← Equiv.permCongr_mul]
  rw [hfp, Equiv.permCongr_apply, Equiv.symm_apply_apply, addChordSumFace_inl_of_ne M h1 h2]

private lemma addChord_facePerm_prev_eq_true [Finite V] {G : SimpleGraph V} (M : PlanarMap G)
    {d₁ d₂ : G.Dart} (hface : M.SameFace d₁ d₂) (hne : d₁.fst ≠ d₂.fst)
    (hnadj : ¬ G.Adj d₁.fst d₂.fst) {d : G.Dart} (hprev : M.facePerm d = d₂) :
    (M.addChord hface hne hnadj).facePerm (dartEquivAddEdge G hne hnadj (Sum.inl d)) =
      dartEquivAddEdge G hne hnadj (Sum.inr true) := by
  let _ := Classical.decEq G.Dart
  let e := dartEquivAddEdge G hne hnadj
  have hrot : (M.addChord hface hne hnadj).rot = e.permCongr (addChordSumRot M d₁ d₂) := rfl
  have hfp : (M.addChord hface hne hnadj).facePerm =
      e.permCongr (addChordSumRot M d₁ d₂ * addEdgeSumSymm G) := by
    rw [PlanarMap.facePerm_def, hrot, ← addEdgeSumSymm_permCongr (G := G) hne hnadj,
      ← Equiv.permCongr_mul]
  rw [hfp, Equiv.permCongr_apply, Equiv.symm_apply_apply, addChordSumFace_inl_eq_second M hprev]

private lemma isVertexConnected_two_subdivideFace [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) (d₀ : G.Dart) :
    (subdivideFaceGraph M d₀).IsVertexConnected 2 := by
  classical
  let _ := Fintype.ofFinite V
  let G' := subdivideFaceGraph M d₀
  have hcard3 : 3 ≤ Fintype.card (Option V) := by
    have := hM.1; rw [Nat.card_eq_fintype_card] at this
    rw [Fintype.card_option]; omega
  rw [isVertexConnected_two_iff_card]
  refine ⟨hcard3, fun u ↦ ?_⟩
  rcases u with _ | u
  · obtain ⟨v₀⟩ := (hM.2.1.connected (by decide)).nonempty
    let r₀ : ({(none : Option V)}ᶜ : Set (Option V)) := ⟨some v₀, by simp⟩
    have hto : ∀ z : ({(none : Option V)}ᶜ : Set (Option V)),
        (G'.induce ({(none : Option V)}ᶜ : Set (Option V))).Reachable r₀ z := by
      rintro ⟨_ | z, hz⟩
      · exact (hz rfl).elim
      · obtain ⟨p⟩ := (hM.2.1.connected (by decide)).preconnected v₀ z
        let hom : G →g G'.induce ({(none : Option V)}ᶜ : Set (Option V)) :=
          ⟨fun a ↦ ⟨some a, by simp⟩, fun h ↦ h⟩
        exact ⟨p.map hom⟩
    exact (connected_iff _).mpr ⟨fun x y ↦ (hto x).symm.trans (hto y), ⟨r₀⟩⟩
  · have hu_conn := ((isVertexConnected_two_iff_card G).mp hM.2.1).2 u
    obtain ⟨hwx, hxy, hyw, _⟩ := triangle_face_vertices_ne hM d₀
    have hex_nbr : ∃ z : V, z ≠ u ∧ G'.Adj none (some z) := by
      by_cases hwu : d₀.fst = u
      · exact ⟨d₀.snd, hwu ▸ hwx.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨d₀.fst, hwu, Or.inl rfl⟩
    obtain ⟨z₀, hz₀_ne, hz₀_adj⟩ := hex_nbr
    let r_none : ({some u}ᶜ : Set (Option V)) := ⟨none, by simp⟩
    let rz : ({some u}ᶜ : Set (Option V)) := ⟨some z₀, by simp [hz₀_ne]⟩
    have hnone_z : (G'.induce ({some u}ᶜ : Set (Option V))).Reachable r_none rz :=
      Adj.reachable hz₀_adj
    have hto : ∀ x : ({some u}ᶜ : Set (Option V)),
        (G'.induce ({some u}ᶜ : Set (Option V))).Reachable x rz := by
      rintro ⟨_ | x, hx⟩
      · exact hnone_z
      · have hx_ne : x ∈ ({u}ᶜ : Set V) := by simp_all
        obtain ⟨p⟩ := hu_conn.preconnected ⟨x, hx_ne⟩ ⟨z₀, hz₀_ne⟩
        let hom : G.induce ({u}ᶜ : Set V) →g G'.induce ({some u}ᶜ : Set (Option V)) :=
          ⟨fun a ↦ ⟨some a.1, by simp [show a.1 ≠ u from a.2]⟩, fun h ↦ h⟩
        exact ⟨p.map hom⟩
    exact (connected_iff _).mpr ⟨fun x y ↦ (hto x).trans (hto y).symm, ⟨r_none⟩⟩

private lemma addLeafGraph_adj_some {V : Type*} (G : SimpleGraph V) (u a b : V) :
    (addLeafGraph G u).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

private lemma addLeafGraph_adj_none_some {V : Type*} (G : SimpleGraph V) (u b : V) :
    (addLeafGraph G u).Adj none (some b) ↔ b = u := Iff.rfl

private lemma addLeafGraph_adj_some_none {V : Type*} (G : SimpleGraph V) (u a : V) :
    (addLeafGraph G u).Adj (some a) none ↔ a = u := Iff.rfl

private lemma addLeafGraph_adj_none_none {V : Type*} (G : SimpleGraph V) (u : V) :
    ¬ (addLeafGraph G u).Adj none none := id

private structure SubdividePlanarAux {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₀ : G.Dart) where
  pm : PlanarMap (subdivideFaceGraph M d₀)
  face_nw : pm.facePerm ⟨(none, some d₀.fst), Or.inl rfl⟩ =
    ⟨(some d₀.fst, some d₀.snd), d₀.adj⟩
  face_wx : pm.facePerm ⟨(some d₀.fst, some d₀.snd), d₀.adj⟩ =
    ⟨(some d₀.snd, none), Or.inr (Or.inl rfl)⟩
  face_xn : pm.facePerm ⟨(some d₀.snd, none), Or.inr (Or.inl rfl)⟩ =
    ⟨(none, some d₀.fst), Or.inl rfl⟩
  face_nx : pm.facePerm ⟨(none, some d₀.snd), Or.inr (Or.inl rfl)⟩ =
    ⟨(some d₀.snd, some (M.facePerm d₀).snd), (M.facePerm_fst d₀ ▸ (M.facePerm d₀).adj)⟩
  face_xy : pm.facePerm ⟨(some d₀.snd, some (M.facePerm d₀).snd),
      (M.facePerm_fst d₀ ▸ (M.facePerm d₀).adj)⟩ =
    ⟨(some (M.facePerm d₀).snd, none), Or.inr (Or.inr rfl)⟩
  face_yn : pm.facePerm ⟨(some (M.facePerm d₀).snd, none), Or.inr (Or.inr rfl)⟩ =
    ⟨(none, some d₀.snd), Or.inr (Or.inl rfl)⟩
  face_ny : pm.facePerm ⟨(none, some (M.facePerm d₀).snd), Or.inr (Or.inr rfl)⟩ =
    ⟨(some (M.facePerm d₀).snd, some d₀.fst), (triangle_face_vertices_ne hM d₀).2.2.2.2⟩
  face_other : ∀ d : G.Dart, ¬ M.SameFace d d₀ →
    pm.facePerm ⟨(some d.fst, some d.snd), d.adj⟩ =
      ⟨(some (M.facePerm d).fst, some (M.facePerm d).snd), (M.facePerm d).adj⟩

private noncomputable def buildSubdividePlanarAux [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₀ : G.Dart) : SubdividePlanarAux hM d₀ := by
  classical
  let w := d₀.fst; let x := d₀.snd; let y := (M.facePerm d₀).snd
  obtain ⟨hwx, hxy, hyw, hadj_xy, hadj_yw⟩ := triangle_face_vertices_ne hM d₀
  have htri : (M.facePerm ^ 3) d₀ = d₀ := by
    have h := facePerm_pow_minimalPeriod M d₀; rwa [hM.2.2 d₀] at h
  let d₁ := M.facePerm d₀
  let d₂ := (M.facePerm ^ 2) d₀
  have hd₁_fst : d₁.fst = x := M.facePerm_fst d₀
  have hd₁_snd : d₁.snd = y := rfl
  have hd₂_fst : d₂.fst = y := by rw [show d₂ = M.facePerm d₁ from rfl, M.facePerm_fst]
  have hd₂_snd : d₂.snd = w := by
    have h := M.facePerm_fst d₂
    rw [show M.facePerm d₂ = (M.facePerm ^ 3) d₀ from by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Perm.mul_apply], htri] at h
    exact h.symm
  have hd₀_ne_d₁ : d₁ ≠ d₀ := fun h ↦
    hwx ((congrArg (fun d : G.Dart ↦ d.fst) h).symm.trans hd₁_fst)
  have hd₂_ne_d₀ : d₂ ≠ d₀ := fun h ↦ hyw (hd₂_fst.symm.trans (congrArg (fun d ↦ d.fst) h))
  have hd₁_ne_d₂ : d₁ ≠ d₂ := fun h ↦
    hxy (hd₁_fst.symm.trans (congrArg (fun d ↦ d.fst) h) |>.trans hd₂_fst)
  have hstep_d₂ : M.facePerm d₂ = d₀ := by
    change M.facePerm ((M.facePerm ^ 2) d₀) = d₀
    rw [← Perm.mul_apply, ← pow_succ', htri]
  -- Step 1: add leaf none adjacent to w
  let G₁ := addLeafGraph G w
  let M₁ := M.addLeaf d₀
  let e₁ := dartEquivAddLeaf G w
  let l_true : G₁.Dart := e₁ (Sum.inr true)
  let l_false : G₁.Dart := e₁ (Sum.inr false)
  let l_d₀ : G₁.Dart := e₁ (Sum.inl d₀)
  let l_d₁ : G₁.Dart := e₁ (Sum.inl d₁)
  let l_d₂ : G₁.Dart := e₁ (Sum.inl d₂)
  have hl_t_fst : l_true.fst = none :=
    congrArg (fun d : G₁.Dart ↦ d.fst) (dartEquivAddLeaf_true G w)
  have hl_t_snd : l_true.snd = some w :=
    congrArg (fun d : G₁.Dart ↦ d.snd) (dartEquivAddLeaf_true G w)
  have hl_f_fst : l_false.fst = some w :=
    congrArg (fun d : G₁.Dart ↦ d.fst) (dartEquivAddLeaf_false G w)
  have hl_f_snd : l_false.snd = none :=
    congrArg (fun d : G₁.Dart ↦ d.snd) (dartEquivAddLeaf_false G w)
  have hl_inl_fst : ∀ z : G.Dart, (e₁ (Sum.inl z)).fst = some z.fst := fun z ↦
    congrArg (fun d : G₁.Dart ↦ d.fst) (dartEquivAddLeaf_inl G w z)
  have hl_inl_snd : ∀ z : G.Dart, (e₁ (Sum.inl z)).snd = some z.snd := fun z ↦
    congrArg (fun d : G₁.Dart ↦ d.snd) (dartEquivAddLeaf_inl G w z)
  have hl_d₁_fst : l_d₁.fst = some x := (hl_inl_fst d₁).trans (congrArg some hd₁_fst)
  have hl_d₂_fst : l_d₂.fst = some y := (hl_inl_fst d₂).trans (congrArg some hd₂_fst)
  have hl_true_fp : M₁.facePerm l_true = l_d₀ := M.addLeaf_facePerm_true d₀
  have hl_d₀_fp : M₁.facePerm l_d₀ = l_d₁ := M.addLeaf_facePerm_inl_of_ne hd₀_ne_d₁
  have hl_d₁_fp : M₁.facePerm l_d₁ = l_d₂ :=
    M.addLeaf_facePerm_inl_of_ne (by change d₂ ≠ d₀; exact hd₂_ne_d₀)
  have hl_d₂_fp : M₁.facePerm l_d₂ = l_false := M.addLeaf_facePerm_prev_eq_false hstep_d₂
  have hl_false_fp : M₁.facePerm l_false = l_true := M.addLeaf_facePerm_false d₀
  -- Step 2: add chord none ↔ some x
  have hsf₁ : M₁.SameFace l_true l_d₁ :=
    ⟨(2 : ℕ), by rw [zpow_natCast, pow_two, Perm.mul_apply, hl_true_fp, hl_d₀_fp]⟩
  have hne₁ : l_true.fst ≠ l_d₁.fst := by rw [hl_t_fst, hl_d₁_fst]; simp
  have hnadj₁ : ¬ G₁.Adj l_true.fst l_d₁.fst := by
    rw [hl_t_fst, hl_d₁_fst]; exact fun h ↦ hwx (show x = w from h).symm
  let G₂ := addEdgeGraph G₁ l_true.fst l_d₁.fst
  let M₂ := M₁.addChord hsf₁ hne₁ hnadj₁
  let e₂ := dartEquivAddEdge G₁ hne₁ hnadj₁
  let c₁_f : G₂.Dart := e₂ (Sum.inr false); let c₁_t : G₂.Dart := e₂ (Sum.inr true)
  have he₂_inl_fst : ∀ z : G₁.Dart, (e₂ (Sum.inl z)).fst = z.fst := fun z ↦
    congrArg (fun d : G₂.Dart ↦ d.fst) (dartEquivAddEdge_inl G₁ hne₁ hnadj₁ z)
  have he₂_inl_snd : ∀ z : G₁.Dart, (e₂ (Sum.inl z)).snd = z.snd := fun z ↦
    congrArg (fun d : G₂.Dart ↦ d.snd) (dartEquivAddEdge_inl G₁ hne₁ hnadj₁ z)
  have hc₁_f_fst : c₁_f.fst = none :=
    (congrArg (fun d : G₂.Dart ↦ d.fst) (dartEquivAddEdge_false G₁ hne₁ hnadj₁)).trans hl_t_fst
  have hc₁_f_snd : c₁_f.snd = some x :=
    (congrArg (fun d : G₂.Dart ↦ d.snd) (dartEquivAddEdge_false G₁ hne₁ hnadj₁)).trans hl_d₁_fst
  have hc₁_t_fst : c₁_t.fst = some x :=
    (congrArg (fun d : G₂.Dart ↦ d.fst) (dartEquivAddEdge_true G₁ hne₁ hnadj₁)).trans hl_d₁_fst
  have hc₁_t_snd : c₁_t.snd = none :=
    (congrArg (fun d : G₂.Dart ↦ d.snd) (dartEquivAddEdge_true G₁ hne₁ hnadj₁)).trans hl_t_fst
  have hl_d₁_ne_true : l_d₁ ≠ l_true := fun h ↦ by cases e₁.injective h
  have hl_d₂_ne_true : l_d₂ ≠ l_true := fun h ↦ by cases e₁.injective h
  have hl_false_ne_true : l_false ≠ l_true := fun h ↦ by cases e₁.injective h
  have hl_false_ne_d₁ : l_false ≠ l_d₁ := fun h ↦ by cases e₁.injective h
  have hc₁_f_fp : M₂.facePerm c₁_f = e₂ (Sum.inl l_d₁) :=
    M₁.addChord_facePerm_false hsf₁ hne₁ hnadj₁
  have hc₁_t_fp : M₂.facePerm c₁_t = e₂ (Sum.inl l_true) :=
    M₁.addChord_facePerm_true hsf₁ hne₁ hnadj₁
  have hm₂_true : M₂.facePerm (e₂ (Sum.inl l_true)) = e₂ (Sum.inl l_d₀) := by
    rw [← hl_true_fp]; exact addChord_facePerm_inl_of_ne M₁ hsf₁ hne₁ hnadj₁
      (hl_true_fp ▸ fun h ↦ by cases e₁.injective h)
      (hl_true_fp ▸ fun h ↦ hd₀_ne_d₁ (Sum.inl.inj (e₁.injective h)).symm)
  have hm₂_d₀ : M₂.facePerm (e₂ (Sum.inl l_d₀)) = c₁_t :=
    addChord_facePerm_prev_eq_true M₁ hsf₁ hne₁ hnadj₁ hl_d₀_fp
  have hm₂_d₁ : M₂.facePerm (e₂ (Sum.inl l_d₁)) = e₂ (Sum.inl l_d₂) := by
    rw [← hl_d₁_fp]; exact addChord_facePerm_inl_of_ne M₁ hsf₁ hne₁ hnadj₁
      (hl_d₁_fp ▸ hl_d₂_ne_true)
      (hl_d₁_fp ▸ fun h ↦ hd₁_ne_d₂ (Sum.inl.inj (e₁.injective h)).symm)
  have hm₂_d₂ : M₂.facePerm (e₂ (Sum.inl l_d₂)) = e₂ (Sum.inl l_false) := by
    rw [← hl_d₂_fp]; exact addChord_facePerm_inl_of_ne M₁ hsf₁ hne₁ hnadj₁
      (hl_d₂_fp ▸ hl_false_ne_true) (hl_d₂_fp ▸ hl_false_ne_d₁)
  have hm₂_false : M₂.facePerm (e₂ (Sum.inl l_false)) = c₁_f :=
    M₁.addChord_facePerm_prev_eq_false hsf₁ hne₁ hnadj₁ hl_false_fp
  -- Step 3: add chord none ↔ some y
  have hsf₂ : M₂.SameFace c₁_f (e₂ (Sum.inl l_d₂)) :=
    ⟨(2 : ℕ), by rw [zpow_natCast, pow_two, Perm.mul_apply, hc₁_f_fp, hm₂_d₁]⟩
  have he₂_ld₂_fst : (e₂ (Sum.inl l_d₂)).fst = some y := (he₂_inl_fst l_d₂).trans hl_d₂_fst
  have hne₂ : c₁_f.fst ≠ (e₂ (Sum.inl l_d₂)).fst := by rw [hc₁_f_fst, he₂_ld₂_fst]; simp
  have hnadj₂ : ¬ G₂.Adj c₁_f.fst (e₂ (Sum.inl l_d₂)).fst := by
    rw [hc₁_f_fst, he₂_ld₂_fst, addEdgeGraph_adj, hl_t_fst, hl_d₁_fst]
    rintro (hG₁ | ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩)
    · exact hyw (show y = w from hG₁)
    · exact hxy (Option.some.inj h2).symm
    · cases h1
  let G₃ := addEdgeGraph G₂ c₁_f.fst (e₂ (Sum.inl l_d₂)).fst
  let M₃ := M₂.addChord hsf₂ hne₂ hnadj₂; let e₃ := dartEquivAddEdge G₂ hne₂ hnadj₂
  have hG₃_iff : ∀ a b : Option V, G₃.Adj a b ↔ (subdivideFaceGraph M d₀).Adj a b := by
    intro a b; dsimp only [G₃, G₂, G₁]
    rw [addEdgeGraph_adj, addEdgeGraph_adj, hc₁_f_fst, he₂_ld₂_fst, hl_t_fst, hl_d₁_fst]
    rcases a with _ | u <;> rcases b with _ | v
    · rw [eq_false (subdivideFaceGraph_adj_none_none M d₀), iff_false]
      rintro ((h | ⟨hne, _⟩) | ⟨hne, _⟩)
      · exact addLeafGraph_adj_none_none G w h
      · exact hne rfl
      · exact hne rfl
    · rw [addLeafGraph_adj_none_some, subdivideFaceGraph_adj_none_some]
      refine ⟨?_, ?_⟩
      · rintro ((h | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩) | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl (Option.some.inj h))
        · cases h
        · exact Or.inr (Or.inr (Option.some.inj h))
        · cases h
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩)
        · exact Or.inr ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
    · rw [addLeafGraph_adj_some_none, subdivideFaceGraph_adj_some_none]
      refine ⟨?_, ?_⟩
      · rintro ((h | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩)
        · exact Or.inl h
        · cases h
        · exact Or.inr (Or.inl (Option.some.inj h))
        · cases h
        · exact Or.inr (Or.inr (Option.some.inj h))
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩)
        · exact Or.inr ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩
    · rw [addLeafGraph_adj_some, subdivideFaceGraph_adj_some]
      refine ⟨?_, fun h ↦ Or.inl (Or.inl h)⟩
      rintro ((h | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩)
      · exact h
      · cases h
      · cases h
      · cases h
      · cases h
  let iso : G₃ ≃g subdivideFaceGraph M d₀ :=
    { toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ (hG₃_iff a b).symm }
  let pm := M₃.ofIso iso
  let ι : G₃.Dart → (subdivideFaceGraph M d₀).Dart := PlanarMap.dartEquivOfIso iso
  have hι_fst : ∀ d : G₃.Dart, (ι d).fst = iso d.fst := PlanarMap.dartEquivOfIso_fst iso
  have hι_snd : ∀ d : G₃.Dart, (ι d).snd = iso d.snd := PlanarMap.dartEquivOfIso_snd iso
  have hι_fp : ∀ d : G₃.Dart, pm.facePerm (ι d) = ι (M₃.facePerm d) := M₃.ofIso_facePerm iso
  have he₃_inl_fst : ∀ z : G₂.Dart, (e₃ (Sum.inl z)).fst = z.fst := fun z ↦
    congrArg (fun d : G₃.Dart ↦ d.fst) (dartEquivAddEdge_inl G₂ hne₂ hnadj₂ z)
  have he₃_inl_snd : ∀ z : G₂.Dart, (e₃ (Sum.inl z)).snd = z.snd := fun z ↦
    congrArg (fun d : G₃.Dart ↦ d.snd) (dartEquivAddEdge_inl G₂ hne₂ hnadj₂ z)
  have hc₂_f_fst : (e₃ (Sum.inr false)).fst = none :=
    (congrArg (fun d : G₃.Dart ↦ d.fst) (dartEquivAddEdge_false G₂ hne₂ hnadj₂)).trans hc₁_f_fst
  have hc₂_f_snd : (e₃ (Sum.inr false)).snd = some y :=
    (congrArg (fun d : G₃.Dart ↦ d.snd) (dartEquivAddEdge_false G₂ hne₂ hnadj₂)).trans he₂_ld₂_fst
  have hc₂_t_fst : (e₃ (Sum.inr true)).fst = some y :=
    (congrArg (fun d : G₃.Dart ↦ d.fst) (dartEquivAddEdge_true G₂ hne₂ hnadj₂)).trans he₂_ld₂_fst
  have hc₂_t_snd : (e₃ (Sum.inr true)).snd = none :=
    (congrArg (fun d : G₃.Dart ↦ d.snd) (dartEquivAddEdge_true G₂ hne₂ hnadj₂)).trans hc₁_f_fst
  have hm₃_c₁_f := M₂.addChord_facePerm_false hsf₂ hne₂ hnadj₂
  have hm₃_c₁_t := M₂.addChord_facePerm_true hsf₂ hne₂ hnadj₂
  have hm₃_c₁_f' : M₃.facePerm (e₃ (Sum.inl c₁_f)) = e₃ (Sum.inl (e₂ (Sum.inl l_d₁))) := by
    rw [← hc₁_f_fp]; exact addChord_facePerm_inl_of_ne M₂ hsf₂ hne₂ hnadj₂
      (hc₁_f_fp ▸ fun h ↦ by cases e₂.injective h)
      (hc₁_f_fp ▸ fun h ↦ hd₁_ne_d₂ (Sum.inl.inj (e₁.injective (Sum.inl.inj (e₂.injective h)))))
  have hm₃_d₁ := addChord_facePerm_prev_eq_true M₂ hsf₂ hne₂ hnadj₂ hm₂_d₁
  have hm₃_d₂ : M₃.facePerm (e₃ (Sum.inl (e₂ (Sum.inl l_d₂)))) =
      e₃ (Sum.inl (e₂ (Sum.inl l_false))) := by
    rw [← hm₂_d₂]; exact addChord_facePerm_inl_of_ne M₂ hsf₂ hne₂ hnadj₂
      (hm₂_d₂ ▸ fun h ↦ by cases e₂.injective h)
      (hm₂_d₂ ▸ fun h ↦ by cases e₁.injective (Sum.inl.inj (e₂.injective h)))
  have hm₃_false := M₂.addChord_facePerm_prev_eq_false hsf₂ hne₂ hnadj₂ hm₂_false
  have hm₃_c₁_t' : M₃.facePerm (e₃ (Sum.inl c₁_t)) = e₃ (Sum.inl (e₂ (Sum.inl l_true))) := by
    rw [← hc₁_t_fp]; exact addChord_facePerm_inl_of_ne M₂ hsf₂ hne₂ hnadj₂
      (hc₁_t_fp ▸ fun h ↦ by cases e₂.injective h)
      (hc₁_t_fp ▸ fun h ↦ by cases e₁.injective (Sum.inl.inj (e₂.injective h)))
  have hm₃_true : M₃.facePerm (e₃ (Sum.inl (e₂ (Sum.inl l_true)))) =
      e₃ (Sum.inl (e₂ (Sum.inl l_d₀))) := by
    rw [← hm₂_true]; exact addChord_facePerm_inl_of_ne M₂ hsf₂ hne₂ hnadj₂
      (hm₂_true ▸ fun h ↦ by cases e₂.injective h)
      (hm₂_true ▸ fun h ↦
        hd₂_ne_d₀ (Sum.inl.inj (e₁.injective (Sum.inl.inj (e₂.injective h)))).symm)
  have hm₃_d₀ : M₃.facePerm (e₃ (Sum.inl (e₂ (Sum.inl l_d₀)))) = e₃ (Sum.inl c₁_t) := by
    rw [← hm₂_d₀]; exact addChord_facePerm_inl_of_ne M₂ hsf₂ hne₂ hnadj₂
      (hm₂_d₀ ▸ fun h ↦ by cases e₂.injective h) (hm₂_d₀ ▸ fun h ↦ by cases e₂.injective h)
  have hm_other : ∀ d : G.Dart, ¬ M.SameFace d d₀ →
      M₃.facePerm (e₃ (Sum.inl (e₂ (Sum.inl (e₁ (Sum.inl d)))))) =
        e₃ (Sum.inl (e₂ (Sum.inl (e₁ (Sum.inl (M.facePerm d)))))) := by
    intro d hnot
    have hm₁ := M.addLeaf_facePerm_inl_of_ne (fun h ↦ hnot ⟨1, by rw [zpow_one]; exact h⟩)
    have hsf_d : ¬ M.SameFace (M.facePerm d) d₀ := fun h ↦
      hnot (M.sameFace_trans ⟨1, by rw [zpow_one]⟩ h)
    have hm_d₁ : M.facePerm d ≠ d₁ := fun h ↦ hsf_d (h ▸ M.sameFace_symm ⟨1, by rw [zpow_one]⟩)
    have hm_d₂ : M.facePerm d ≠ d₂ := fun h ↦
      hsf_d (h ▸ M.sameFace_symm ⟨(2 : ℕ), by rw [zpow_natCast]⟩)
    have hm₂ : M₂.facePerm (e₂ (Sum.inl (e₁ (Sum.inl d)))) =
        e₂ (Sum.inl (e₁ (Sum.inl (M.facePerm d)))) := by
      rw [← hm₁]; exact addChord_facePerm_inl_of_ne M₁ hsf₁ hne₁ hnadj₁
        (hm₁ ▸ fun h ↦ by cases e₁.injective h) (hm₁ ▸ fun h ↦ hm_d₁ (Sum.inl.inj (e₁.injective h)))
    rw [← hm₂]; exact addChord_facePerm_inl_of_ne M₂ hsf₂ hne₂ hnadj₂
      (hm₂ ▸ fun h ↦ by cases e₂.injective h)
      (hm₂ ▸ fun h ↦ hm_d₂ (Sum.inl.inj (e₁.injective (Sum.inl.inj (e₂.injective h)))))
  have heq_nw : (⟨(none, some d₀.fst), Or.inl rfl⟩ : (subdivideFaceGraph M d₀).Dart) =
      ι (e₃ (Sum.inl (e₂ (Sum.inl l_true)))) := Dart.ext _ _ (Prod.ext
    ((hι_fst _).trans ((he₃_inl_fst _).trans ((he₂_inl_fst _).trans hl_t_fst))).symm
    ((hι_snd _).trans ((he₃_inl_snd _).trans ((he₂_inl_snd _).trans hl_t_snd))).symm)
  have heq_wx : (⟨(some d₀.fst, some d₀.snd), d₀.adj⟩ : (subdivideFaceGraph M d₀).Dart) =
      ι (e₃ (Sum.inl (e₂ (Sum.inl l_d₀)))) := Dart.ext _ _ (Prod.ext
    ((hι_fst _).trans ((he₃_inl_fst _).trans ((he₂_inl_fst _).trans (hl_inl_fst d₀)))).symm
    ((hι_snd _).trans ((he₃_inl_snd _).trans ((he₂_inl_snd _).trans (hl_inl_snd d₀)))).symm)
  have heq_xn : (⟨(some d₀.snd, none), Or.inr (Or.inl rfl)⟩ : (subdivideFaceGraph M d₀).Dart) =
      ι (e₃ (Sum.inl c₁_t)) := Dart.ext _ _ (Prod.ext
    ((hι_fst _).trans ((he₃_inl_fst _).trans hc₁_t_fst)).symm
    ((hι_snd _).trans ((he₃_inl_snd _).trans hc₁_t_snd)).symm)
  have heq_nx : (⟨(none, some d₀.snd), Or.inr (Or.inl rfl)⟩ : (subdivideFaceGraph M d₀).Dart) =
      ι (e₃ (Sum.inl c₁_f)) := Dart.ext _ _ (Prod.ext
    ((hι_fst _).trans ((he₃_inl_fst _).trans hc₁_f_fst)).symm
    ((hι_snd _).trans ((he₃_inl_snd _).trans hc₁_f_snd)).symm)
  have heq_xy : (⟨(some d₀.snd, some (M.facePerm d₀).snd),
        (M.facePerm_fst d₀ ▸ (M.facePerm d₀).adj)⟩ : (subdivideFaceGraph M d₀).Dart) =
      ι (e₃ (Sum.inl (e₂ (Sum.inl l_d₁)))) := Dart.ext _ _ (Prod.ext
    ((hι_fst _).trans ((he₃_inl_fst _).trans ((he₂_inl_fst _).trans hl_d₁_fst))).symm
    ((hι_snd _).trans ((he₃_inl_snd _).trans ((he₂_inl_snd _).trans (hl_inl_snd d₁)))).symm)
  have heq_yn : (⟨(some (M.facePerm d₀).snd, none), Or.inr (Or.inr rfl)⟩ :
        (subdivideFaceGraph M d₀).Dart) = ι (e₃ (Sum.inr true)) := Dart.ext _ _ (Prod.ext
    ((hι_fst (e₃ (Sum.inr true))).trans hc₂_t_fst).symm
    ((hι_snd (e₃ (Sum.inr true))).trans hc₂_t_snd).symm)
  have heq_ny : (⟨(none, some (M.facePerm d₀).snd), Or.inr (Or.inr rfl)⟩ :
        (subdivideFaceGraph M d₀).Dart) = ι (e₃ (Sum.inr false)) := Dart.ext _ _ (Prod.ext
    ((hι_fst (e₃ (Sum.inr false))).trans hc₂_f_fst).symm
    ((hι_snd (e₃ (Sum.inr false))).trans hc₂_f_snd).symm)
  have heq_yw : (⟨(some (M.facePerm d₀).snd, some d₀.fst),
        (triangle_face_vertices_ne hM d₀).2.2.2.2⟩ : (subdivideFaceGraph M d₀).Dart) =
      ι (e₃ (Sum.inl (e₂ (Sum.inl l_d₂)))) := Dart.ext _ _ (Prod.ext
    ((hι_fst _).trans ((he₃_inl_fst _).trans ((he₂_inl_fst _).trans hl_d₂_fst))).symm
    ((hι_snd _).trans ((he₃_inl_snd _).trans
      ((he₂_inl_snd _).trans ((hl_inl_snd d₂).trans (congrArg some hd₂_snd))))).symm)
  refine ⟨pm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq_nw, hι_fp, hm₃_true, ← heq_wx]
  · rw [heq_wx, hι_fp, hm₃_d₀, ← heq_xn]
  · rw [heq_xn, hι_fp, hm₃_c₁_t', ← heq_nw]
  · rw [heq_nx, hι_fp, hm₃_c₁_f', ← heq_xy]
  · rw [heq_xy, hι_fp, hm₃_d₁, ← heq_yn]
  · rw [heq_yn, hι_fp, hm₃_c₁_t, ← heq_nx]
  · rw [heq_ny, hι_fp, hm₃_c₁_f, ← heq_yw]
  · intro d hnot
    have hl : (⟨(some d.fst, some d.snd), d.adj⟩ : (subdivideFaceGraph M d₀).Dart) =
        ι (e₃ (Sum.inl (e₂ (Sum.inl (e₁ (Sum.inl d)))))) := Dart.ext _ _ (Prod.ext
      ((hι_fst _).trans ((he₃_inl_fst _).trans ((he₂_inl_fst _).trans (hl_inl_fst d)))).symm
      ((hι_snd _).trans ((he₃_inl_snd _).trans ((he₂_inl_snd _).trans (hl_inl_snd d)))).symm)
    have hr : ι (e₃ (Sum.inl (e₂ (Sum.inl (e₁ (Sum.inl (M.facePerm d))))))) =
        ⟨(some (M.facePerm d).fst, some (M.facePerm d).snd), (M.facePerm d).adj⟩ :=
      Dart.ext _ _ (Prod.ext
        ((hι_fst _).trans ((he₃_inl_fst _).trans
          ((he₂_inl_fst _).trans (hl_inl_fst (M.facePerm d)))))
        ((hι_snd _).trans ((he₃_inl_snd _).trans
          ((he₂_inl_snd _).trans (hl_inl_snd (M.facePerm d))))))
    rw [hl, hι_fp, hm_other d hnot, hr]

/-- Combinatorial planar map structure on `subdivideFaceGraph M d₀` (`EP + v`). -/
noncomputable def subdivideFacePlanarMap [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₀ : G.Dart) : PlanarMap (subdivideFaceGraph M d₀) :=
  (buildSubdividePlanarAux hM d₀).pm

/-- `subdivideFacePlanarMap hM d₀` (`EP + v`) is a maximal planar graph (`IsMPG`). -/
theorem isMPG_subdivideFacePlanarMap [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₀ : G.Dart) : IsMPG (subdivideFacePlanarMap hM d₀) := by
  classical
  let _ := Fintype.ofFinite V
  let G' := subdivideFaceGraph M d₀
  have h2 := isVertexConnected_two_subdivideFace hM d₀
  have hcard3 : 3 ≤ Nat.card (Option V) := by
    have := hM.1; rw [Nat.card_eq_fintype_card] at this ⊢; rw [Fintype.card_option]; omega
  let w := d₀.fst; let x := d₀.snd; let y := (M.facePerm d₀).snd
  obtain ⟨hwx, hxy, hyw, _⟩ := triangle_face_vertices_ne hM d₀
  have hnew_edges : ({s(none, some w), s(none, some x), s(none, some y)} :
      Finset (Sym2 (Option V))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Sym2.eq_iff, reduceCtorEq, Option.some.injEq,
        and_false, or_false, true_and]
      exact hxy
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, reduceCtorEq,
        Option.some.injEq, and_false, or_false, true_and, not_or]
      exact ⟨hwx, hyw.symm⟩
  have hedge : G'.edgeFinset = G.edgeFinset.image (Sym2.map some) ∪
      {s(none, some w), s(none, some x), s(none, some y)} := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    rcases a with _ | u <;> rcases b with _ | v
    · rw [mem_edgeSet, eq_false (subdivideFaceGraph_adj_none_none M d₀), false_iff]
      rintro (⟨e', _, heq⟩ | heq | heq | heq)
      · induction e' using Sym2.ind with | _ p q =>
        change s(some p, some q) = s(none, none) at heq
        rcases Sym2.eq_iff.mp heq with ⟨hp, _⟩ | ⟨hp, _⟩ <;> simp at hp
      · rcases Sym2.eq_iff.mp heq with ⟨_, h1⟩ | ⟨h1, _⟩ <;> simp at h1
      · rcases Sym2.eq_iff.mp heq with ⟨_, h1⟩ | ⟨h1, _⟩ <;> simp at h1
      · rcases Sym2.eq_iff.mp heq with ⟨_, h1⟩ | ⟨h1, _⟩ <;> simp at h1
    · rw [mem_edgeSet, subdivideFaceGraph_adj_none_some]
      constructor
      · rintro (rfl | rfl | rfl) <;> simp [w, x, y]
      · rintro (⟨e', _, heq⟩ | heq | heq | heq)
        · induction e' using Sym2.ind with | _ p q =>
          change s(some p, some q) = s(none, some v) at heq
          rcases Sym2.eq_iff.mp heq with ⟨hp, _⟩ | ⟨_, hq⟩
          · simp at hp
          · simp at hq
        · rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨h', _⟩
          · exact Or.inl (Option.some.inj hv)
          · simp at h'
        · rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨h', _⟩
          · exact Or.inr (Or.inl (Option.some.inj hv))
          · simp at h'
        · rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨h', _⟩
          · exact Or.inr (Or.inr (Option.some.inj hv))
          · simp at h'
    · rw [mem_edgeSet, subdivideFaceGraph_adj_some_none]
      constructor
      · rintro (rfl | rfl | rfl) <;> simp [w, x, y, Sym2.eq_swap]
      · rintro (⟨e', _, heq⟩ | heq | heq | heq)
        · induction e' using Sym2.ind with | _ p q =>
          change s(some p, some q) = s(some u, none) at heq
          rcases Sym2.eq_iff.mp heq with ⟨_, hq⟩ | ⟨hp, _⟩
          · simp at hq
          · simp at hp
        · rcases Sym2.eq_iff.mp heq with ⟨h', _⟩ | ⟨hu, _⟩
          · simp at h'
          · exact Or.inl (Option.some.inj hu)
        · rcases Sym2.eq_iff.mp heq with ⟨h', _⟩ | ⟨hu, _⟩
          · simp at h'
          · exact Or.inr (Or.inl (Option.some.inj hu))
        · rcases Sym2.eq_iff.mp heq with ⟨h', _⟩ | ⟨hu, _⟩
          · simp at h'
          · exact Or.inr (Or.inr (Option.some.inj hu))
    · rw [mem_edgeSet, subdivideFaceGraph_adj_some]
      constructor
      · intro huv
        exact Or.inl ⟨s(u, v), huv, rfl⟩
      · rintro (⟨e', he', heq⟩ | heq | heq | heq)
        · induction e' using Sym2.ind with | _ p q =>
          change s(some p, some q) = s(some u, some v) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · rw [← Option.some.inj hp, ← Option.some.inj hq]; exact he'
          · rw [← Option.some.inj hp, ← Option.some.inj hq]; exact he'.symm
        · rcases Sym2.eq_iff.mp heq with ⟨h', _⟩ | ⟨_, h'⟩ <;> simp at h'
        · rcases Sym2.eq_iff.mp heq with ⟨h', _⟩ | ⟨_, h'⟩ <;> simp at h'
        · rcases Sym2.eq_iff.mp heq with ⟨h', _⟩ | ⟨_, h'⟩ <;> simp at h'
  have hdisj : Disjoint (G.edgeFinset.image (Sym2.map some))
      {s(none, some w), s(none, some x), s(none, some y)} := by
    rw [Finset.disjoint_left]
    rintro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨e', _, rfl⟩
    induction e' using Sym2.ind with | _ p q =>
    change s(some p, some q) ∈
      ({s(none, some w), s(none, some x), s(none, some y)} : Finset (Sym2 (Option V))) at he₂
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at he₂
    rcases he₂ with (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩) <;> simp at h
  have hcardE : G'.edgeSet.ncard = G.edgeSet.ncard + 3 := by
    rw [← G'.coe_edgeFinset, ← G.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset,
      hedge, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Sym2.map.injective (Option.some_injective (α := V))),
      hnew_edges]
  have hMG := hM.ncard_edgeSet_eq
  have hcardV : Nat.card (Option V) = Nat.card V + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
  have hM3 := hM.1
  have hE' : G'.edgeSet.ncard = 3 * Nat.card (Option V) - 6 := by
    rw [hcardE, hMG, hcardV]; omega
  exact isMPG_of_ncard_edgeSet_eq (subdivideFacePlanarMap hM d₀) hcard3 h2 hE'

/-- In `EP + v`, the original face triangle `w-x-y-w` of `EP` becomes a nontrivial separating
`3`-cycle: neither face of `s(some w, some x)` in `subdivideFacePlanarMap` has third vertex
`some y` (`RGB2_nolineno.tex:867`). -/
theorem separating_triangle_subdivideFacePlanarMap [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    let G' := subdivideFaceGraph M d₀
    let M' := subdivideFacePlanarMap hEP.isMPG d₀
    let w := some d₀.fst
    let x := some d₀.snd
    let y := some (M.facePerm d₀).snd
    G'.Adj w x ∧ G'.Adj x y ∧ G'.Adj y w ∧
    (M'.facePerm ⟨(w, x), (subdivideFaceGraph_adj_some M d₀ _ _).mpr d₀.adj⟩).snd ≠ y ∧
    (M'.facePerm ⟨(x, w), (subdivideFaceGraph_adj_some M d₀ _ _).mpr d₀.adj.symm⟩).snd ≠ y := by
  let aux := buildSubdividePlanarAux hEP.isMPG d₀
  obtain ⟨_, _, _, hxy, hyw⟩ := triangle_face_vertices_ne hEP.isMPG d₀
  have hcard4 : 4 ≤ Nat.card V := le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)
  have hnot_sf : ¬ M.SameFace d₀.symm d₀ := fun h ↦
    not_sameFace_symm hEP.isMPG.2.1 M d₀ h.symm
  have h1 : (aux.pm.facePerm ⟨(some d₀.fst, some d₀.snd), d₀.adj⟩).snd = none := by
    rw [aux.face_wx]
  have h2 : (aux.pm.facePerm ⟨(some d₀.snd, some d₀.fst), d₀.adj.symm⟩).snd =
      some (M.facePerm d₀.symm).snd := by
    change (aux.pm.facePerm ⟨(some d₀.symm.fst, some d₀.symm.snd), d₀.symm.adj⟩).snd = _
    rw [aux.face_other d₀.symm hnot_sf]
  have hNS := ediamond_north_ne_south hEP.isMPG hcard4 d₀
  refine ⟨(subdivideFaceGraph_adj_some M d₀ _ _).mpr d₀.adj,
    (subdivideFaceGraph_adj_some M d₀ _ _).mpr hxy,
    (subdivideFaceGraph_adj_some M d₀ _ _).mpr hyw, ?_, ?_⟩
  · change (aux.pm.facePerm ⟨(some d₀.fst, some d₀.snd), d₀.adj⟩).snd ≠ some (M.facePerm d₀).snd
    rw [h1]; simp
  · change (aux.pm.facePerm ⟨(some d₀.snd, some d₀.fst), d₀.adj.symm⟩).snd ≠
      some (M.facePerm d₀).snd
    rw [h2]; exact fun h ↦ hNS (Option.some.inj h).symm

/-- `subdivideFaceGraph M d₀` (`EP + v`) is non-`4`-colorable whenever `G` is non-`4`-colorable.
-/
theorem subdivideFaceGraph_not_colorable_four {G : SimpleGraph V} (M : PlanarMap G)
    (d₀ : G.Dart) (hnot4 : ¬ G.Colorable 4) : ¬ (subdivideFaceGraph M d₀).Colorable 4 := by
  rintro ⟨C⟩
  exact hnot4 ⟨C.comap ⟨some, fun h ↦ h⟩⟩

/-- `subdivideFacePlanarMap hM d₀` (`EP + v`) is NOT in `eMPGN4` (because `M` has strictly fewer
vertices and is non-`4`-colorable). -/
theorem subdivideFacePlanarMap_not_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₀ : G.Dart) (hnot4 : ¬ G.Colorable 4) :
    ¬ IsExtremumNon4ColorableMPG (subdivideFacePlanarMap hM d₀) := by
  let _ := Fintype.ofFinite V
  intro hEP'
  have hlt : Nat.card V < Nat.card (Option V) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]; omega
  exact hnot4 (hEP'.colorable_four_of_lt M hM hlt)

/-- Deleting edge `vw` from `EP + v` still leaves a non-`4`-colorable `4`-semi-MPG, so all four
collections `RT0r`, `GT2g`, `GT2gDir .north`, `GT2gDir .south`, and `BT4b` are empty
(`RGB2_nolineno.tex:867-868`: `thm:R0G2B4` fails on `(EP + v) - {vw}`). -/
theorem subdivideFace_delete_vw_collections_empty [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    let G' := subdivideFaceGraph M d₀
    let hM' := isMPG_subdivideFacePlanarMap hEP.isMPG d₀
    let hcard4' : 4 ≤ Nat.card (Option V) := by
      let _ := Fintype.ofFinite V
      have := six_le_card_of_ep hEP
      rw [Nat.card_eq_fintype_card, Fintype.card_option] at *; omega
    let d_vw : G'.Dart :=
      ⟨(none, some d₀.fst), (subdivideFaceGraph_adj_none_some M d₀ d₀.fst).mpr (Or.inl rfl)⟩
    let Q := mpgDeleteEdge hM' hcard4' d_vw
    let d_out := deleteEdgeOuterDart hM' d_vw
    ¬ (G'.deleteEdges {s(none, some d₀.fst)}).Colorable 4 ∧
    RT0r Q d_out = ∅ ∧ GT2g Q d_out = ∅ ∧ GT2gDir Q d_out .north = ∅ ∧
    GT2gDir Q d_out .south = ∅ ∧ BT4b Q d_out = ∅ := by
  intro G' hM' hcard4' d_vw Q d_out
  have hnot4 : ¬ (G'.deleteEdges {s(none, some d₀.fst)}).Colorable 4 := by
    rintro ⟨C⟩
    refine hEP.not_colorable_four ⟨C.comap ⟨some, fun {u v} huv ↦ ?_⟩⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨huv, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
  have hsemi := isSemiMPG_mpgDeleteEdge hM' hcard4' d_vw
  have hno_rgb : IsEmpty (RGBTiling Q d_out) := by
    rw [← not_nonempty_iff, ← hsemi.colorable_four_iff_nonempty_rgbTiling]
    exact hnot4
  have hno_star : ∀ T : Set (Sym2 (Option V)), ¬ IsRTilingStar Q d_out T := fun T hT ↦
    hnot4 (hsemi.colorable_four_iff_exists_rTilingStar.mpr ⟨T, hT⟩)
  refine ⟨hnot4, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Set.eq_empty_iff_forall_notMem] <;> intro T hmem
  · exact hno_star T (mem_rt0r_iff.mp hmem).1
  · exact hno_star T (mem_gt2g_iff.mp hmem).1
  · exact hno_star T (mem_gt2gDir_iff.mp hmem).1
  · exact hno_star T (mem_gt2gDir_iff.mp hmem).1
  · exact hno_star T (mem_bt4b_iff.mp hmem).1

private lemma two_step_facePerm_other [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₀ : G.Dart) :
    let aux := buildSubdividePlanarAux hM d₀
    let w := d₀.fst; let y := (M.facePerm d₀).snd
    aux.pm.facePerm ⟨(some y, some w), (triangle_face_vertices_ne hM d₀).2.2.2.2⟩ =
      ⟨(some w, none), Or.inl rfl⟩ ∧
    aux.pm.facePerm ⟨(some w, none), Or.inl rfl⟩ =
      ⟨(none, some y), Or.inr (Or.inr rfl)⟩ := by
  intro aux w y
  obtain ⟨_, _, _, _, hyw_adj⟩ := triangle_face_vertices_ne hM d₀
  have hfp_ny := aux.face_ny
  have hM' : IsMPG aux.pm := isMPG_subdivideFacePlanarMap hM d₀
  have htri3 : ∀ d, (aux.pm.facePerm ^ 3) d = d := fun d ↦ by
    have h := facePerm_pow_minimalPeriod aux.pm d; rwa [hM'.2.2 d] at h
  let d_ny : (subdivideFaceGraph M d₀).Dart := ⟨(none, some y), Or.inr (Or.inr rfl)⟩
  let d_yw : (subdivideFaceGraph M d₀).Dart := ⟨(some y, some w), hyw_adj⟩
  have hstep1 : aux.pm.facePerm d_ny = d_yw := hfp_ny
  let d_wn := aux.pm.facePerm d_yw
  have hd_wn_fst : d_wn.fst = some w := by
    have h := aux.pm.facePerm_fst d_yw
    rwa [show d_yw.snd = some w from rfl] at h
  have hp : aux.pm.facePerm d_wn = d_ny := by
    have h' : aux.pm.facePerm (aux.pm.facePerm (aux.pm.facePerm d_ny)) = d_ny := by
      simpa [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Perm.mul_apply] using htri3 d_ny
    rwa [hstep1] at h'
  have hd_wn_snd : d_wn.snd = none := by
    have h := aux.pm.facePerm_fst d_wn
    rw [hp] at h
    exact h.symm
  have hd_wn_eq : d_wn = ⟨(some w, none), Or.inl rfl⟩ :=
    Dart.ext _ _ (Prod.ext hd_wn_fst hd_wn_snd)
  refine ⟨hd_wn_eq, ?_⟩
  rwa [hd_wn_eq] at hp

/-- **Erratum 2 Counterexample 2 (`EP + v`)**: for any `EP ∈ eMPGN4` and any dart `d₀`, the
non-`4`-colorable, non-extremal MPG `EP + v = subdivideFacePlanarMap hEP.isMPG d₀` STILL admits an
MPG R-tiling `T_r'` with `oddCycleNumber _ T_r' = 1`! -/
theorem subdivideFace_exists_mpgRTiling_oddCycleNumber_one [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    ∃ T_r' : Set (Sym2 (Option V)),
      IsMPGRTiling (subdivideFacePlanarMap hEP.isMPG d₀) T_r' ∧
      oddCycleNumber (subdivideFaceGraph M d₀) T_r' = 1 := by
  classical
  have hM := hEP.isMPG
  have hcard4 : 4 ≤ Nat.card V := le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)
  obtain ⟨⟨⟨T_rQ, hTrQ⟩, _⟩, _⟩ := second_fundamental_v2 hEP d₀
  rw [mem_rt0r_iff, isRTilingStar_iff] at hTrQ
  obtain ⟨⟨hR_Q, hbip_Q⟩, h_outer⟩ := hTrQ
  let w := d₀.fst; let x := d₀.snd; let y := (M.facePerm d₀).snd
  obtain ⟨hwx, hxy, hyw, hadj_xy, hadj_yw⟩ := triangle_face_vertices_ne hM d₀
  let T_r : Set (Sym2 V) := insert s(w, x) T_rQ
  have hT_r : IsMPGRTiling M T_r := mpgRTiling_insert_deleteEdge hM hcard4 d₀ hR_Q h_outer
  have hQ_sub : edgeSubgraph G T_rQ = edgeSubgraph (G.deleteEdges {s(w, x)}) T_rQ := by
    ext u v
    simp only [edgeSubgraph_adj, deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨fun ⟨huv, hm⟩ ↦ ⟨⟨huv, fun heq ↦ ?_⟩, hm⟩, fun ⟨⟨huv, _⟩, hm⟩ ↦ ⟨huv, hm⟩⟩
    have hmem := hR_Q.subset_edgeSet hm
    rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at hmem
    exact hmem.2 heq
  have hbip_Q_G : (edgeSubgraph G T_rQ).Colorable 2 := hQ_sub ▸ hbip_Q
  let G' := subdivideFaceGraph M d₀
  let aux := buildSubdividePlanarAux hM d₀
  let M' := aux.pm
  let T_base : Set (Sym2 (Option V)) := insert s(none, some y) (Sym2.map some '' T_rQ)
  let T_r' : Set (Sym2 (Option V)) := insert s(some w, some x) T_base
  have hTr'_eq : T_r' = insert s(none, some y) (Sym2.map some '' T_r) := by
    change insert s(some w, some x) (insert s(none, some y) (Sym2.map some '' T_rQ)) =
      insert s(none, some y) (Sym2.map some '' insert s(w, x) T_rQ)
    rw [Set.image_insert_eq]
    change insert s(some w, some x) (insert s(none, some y) (Sym2.map some '' T_rQ)) =
      insert s(none, some y) (insert s(some w, some x) (Sym2.map some '' T_rQ))
    exact Set.insert_comm _ _ _
  have hxy_not_Tr : s(x, y) ∉ T_r := by
    have h := hT_r.face_unique d₀
    have hmem : s(w, x) ∈ T_r := Set.mem_insert _ _
    rcases h with ⟨_, h1, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · rwa [M.facePerm_fst d₀] at h1
    · exact (h0 hmem).elim
    · exact (h0 hmem).elim
  have hyw_not_Tr : s(y, w) ∉ T_r := by
    have h := hT_r.face_unique d₀
    have hmem : s(w, x) ∈ T_r := Set.mem_insert _ _
    have hf2 : ((M.facePerm ^ 2) d₀).fst = y := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    have hs2 : ((M.facePerm ^ 2) d₀).snd = w := by
      have h3 : (M.facePerm ^ 3) d₀ = d₀ := by
        have hp := facePerm_pow_minimalPeriod M d₀; rwa [hM.2.2 d₀] at hp
      have hm := M.facePerm_fst ((M.facePerm ^ 2) d₀)
      rw [← Perm.mul_apply, ← pow_succ', h3] at hm
      exact hm.symm
    rcases h with ⟨_, _, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · rwa [hf2, hs2] at h2
    · exact (h0 hmem).elim
    · exact (h0 hmem).elim
  have hM'_face : IsMPGRTiling M' T_r' := by
    refine ⟨fun e he ↦ ?_, fun d ↦ ?_⟩
    · rw [hTr'_eq] at he
      rcases Set.mem_insert_iff.mp he with rfl | ⟨e₀, he₀, rfl⟩
      · exact Or.inr (Or.inr rfl)
      · induction e₀ using Sym2.ind with | _ u v =>
        exact hT_r.subset_edgeSet he₀
    · have hM'_mpg : IsMPG M' := isMPG_subdivideFacePlanarMap hM d₀
      have hrot3 : ∀ d₁ : G'.Dart, (M'.facePerm ^ 3) d₁ = d₁ := fun d₁ ↦ by
        have h := facePerm_pow_minimalPeriod M' d₁
        rwa [hM'_mpg.2.2 d₁] at h
      have hrot_tri : ∀ {x₀ d₁ : G'.Dart}, M'.SameFace d₁ x₀ →
          s(x₀.fst, x₀.snd) ∈ T_r' →
          s((M'.facePerm x₀).fst, (M'.facePerm x₀).snd) ∉ T_r' →
          s(((M'.facePerm ^ 2) x₀).fst, ((M'.facePerm ^ 2) x₀).snd) ∉ T_r' →
          (s(d₁.fst, d₁.snd) ∈ T_r' ∧
            s((M'.facePerm d₁).fst, (M'.facePerm d₁).snd) ∉ T_r' ∧
            s(((M'.facePerm ^ 2) d₁).fst, ((M'.facePerm ^ 2) d₁).snd) ∉ T_r') ∨
          (s(d₁.fst, d₁.snd) ∉ T_r' ∧
            s((M'.facePerm d₁).fst, (M'.facePerm d₁).snd) ∈ T_r' ∧
            s(((M'.facePerm ^ 2) d₁).fst, ((M'.facePerm ^ 2) d₁).snd) ∉ T_r') ∨
          (s(d₁.fst, d₁.snd) ∉ T_r' ∧
            s((M'.facePerm d₁).fst, (M'.facePerm d₁).snd) ∉ T_r' ∧
            s(((M'.facePerm ^ 2) d₁).fst, ((M'.facePerm ^ 2) d₁).snd) ∈ T_r') := by
        intro x₀ d₁ hsf h0 h1 h2
        obtain ⟨i, hi3, rfl⟩ := (sameFace_iff_exists_lt_minimalPeriod M' x₀ d₁).mp hsf.symm
        rw [hM'_mpg.2.2 x₀] at hi3
        have h3x : M'.facePerm (M'.facePerm (M'.facePerm x₀)) = x₀ := by
          simpa [pow_succ', pow_two, Perm.mul_apply] using hrot3 x₀
        rcases i with _ | _ | _ | _
        · simp only [pow_zero, Perm.one_apply]; exact Or.inl ⟨h0, h1, h2⟩
        · have hp1 : M'.facePerm ((M'.facePerm ^ 1) x₀) = (M'.facePerm ^ 2) x₀ := by
            rw [pow_one, pow_two, Perm.mul_apply]
          have hp2 : (M'.facePerm ^ 2) ((M'.facePerm ^ 1) x₀) = x₀ := by
            rw [pow_one, pow_two, Perm.mul_apply, h3x]
          rw [hp1, hp2]; exact Or.inr (Or.inr ⟨by rwa [pow_one], h2, h0⟩)
        · have hp1 : M'.facePerm ((M'.facePerm ^ 2) x₀) = x₀ := by
            rw [pow_two, Perm.mul_apply, h3x]
          have hp2 : (M'.facePerm ^ 2) ((M'.facePerm ^ 2) x₀) = M'.facePerm x₀ := by
            rw [pow_two, Perm.mul_apply, ← pow_two M'.facePerm, hp1]
          rw [hp1, hp2]; exact Or.inr (Or.inl ⟨h2, h0, h1⟩)
        · omega
      let d_wx : G'.Dart := ⟨(some w, some x), d₀.adj⟩
      let d_yn : G'.Dart := ⟨(some y, none), Or.inr (Or.inr rfl)⟩
      let d_wn : G'.Dart := ⟨(some w, none), Or.inl rfl⟩
      have hsome_mem_iff : ∀ u v : V, s(some u, some v) ∈ T_r' ↔ s(u, v) ∈ T_r := fun u v ↦ by
        rw [hTr'_eq, Set.mem_insert_iff]
        refine ⟨fun h ↦ h.elim (fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h1⟩ <;> simp at h1)
          (fun ⟨e₀, he₀, heq⟩ ↦ ?_), fun h ↦ Or.inr ⟨s(u, v), h, rfl⟩⟩
        induction e₀ using Sym2.ind with | _ a b =>
        change s(some a, some b) = s(some u, some v) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rwa [← Option.some.inj ha, ← Option.some.inj hb]
        · rwa [← Option.some.inj ha, ← Option.some.inj hb, Sym2.eq_swap]
      have hnone_mem_iff : ∀ z : V, s(none, some z) ∈ T_r' ↔ z = y := fun z ↦ by
        rw [hTr'_eq, Set.mem_insert_iff]
        refine ⟨fun h ↦ h.elim (fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h2, _⟩
            · exact Option.some.inj h2
            · simp at h2)
          (fun ⟨e₀, _, heq⟩ ↦ by
            induction e₀ using Sym2.ind with | _ a b =>
            change s(some a, some b) = s(none, some z) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h', _⟩ | ⟨_, h'⟩ <;> simp at h'),
          fun h ↦ Or.inl (h ▸ rfl)⟩
      by_cases hsf1 : M'.SameFace d d_wx
      · have hm0 : s(d_wx.fst, d_wx.snd) ∈ T_r' := (hsome_mem_iff w x).mpr (Set.mem_insert _ _)
        have hm1 : s((M'.facePerm d_wx).fst, (M'.facePerm d_wx).snd) ∉ T_r' := by
          change s((aux.pm.facePerm d_wx).fst, (aux.pm.facePerm d_wx).snd) ∉ T_r'
          rw [aux.face_wx, show s(some x, (none : Option V)) = s(none, some x) from Sym2.eq_swap,
            hnone_mem_iff]; exact hxy
        have hm2 : s(((M'.facePerm ^ 2) d_wx).fst, ((M'.facePerm ^ 2) d_wx).snd) ∉ T_r' := by
          change s((aux.pm.facePerm (aux.pm.facePerm d_wx)).fst,
            (aux.pm.facePerm (aux.pm.facePerm d_wx)).snd) ∉ T_r'
          rw [aux.face_wx, aux.face_xn, hnone_mem_iff]; exact hyw.symm
        exact hrot_tri hsf1 hm0 hm1 hm2
      · by_cases hsf2 : M'.SameFace d d_yn
        · have hm0 : s(d_yn.fst, d_yn.snd) ∈ T_r' := by
            rw [show s(d_yn.fst, d_yn.snd) = s(none, some y) from Sym2.eq_swap, hnone_mem_iff]
          have hm1 : s((M'.facePerm d_yn).fst, (M'.facePerm d_yn).snd) ∉ T_r' := by
            change s((aux.pm.facePerm d_yn).fst, (aux.pm.facePerm d_yn).snd) ∉ T_r'
            rw [aux.face_yn, hnone_mem_iff]; exact hxy
          have hm2 : s(((M'.facePerm ^ 2) d_yn).fst, ((M'.facePerm ^ 2) d_yn).snd) ∉ T_r' := by
            change s((aux.pm.facePerm (aux.pm.facePerm d_yn)).fst,
              (aux.pm.facePerm (aux.pm.facePerm d_yn)).snd) ∉ T_r'
            rw [aux.face_yn, aux.face_nx, hsome_mem_iff]; exact hxy_not_Tr
          exact hrot_tri hsf2 hm0 hm1 hm2
        · by_cases hsf3 : M'.SameFace d d_wn
          · obtain ⟨h_yw_wn, h_wn_ny⟩ := two_step_facePerm_other hM d₀
            let x₀ := M'.facePerm d_wn
            have hsf3' : M'.SameFace d x₀ :=
              hsf3.trans ⟨1, by rw [zpow_one]⟩
            have hfp_x₀ : M'.facePerm x₀ = ⟨(some y, some w), hadj_yw⟩ := by
              have hstep : M'.facePerm (M'.facePerm (M'.facePerm d_wn)) = d_wn := by
                simpa [pow_succ', pow_two, Perm.mul_apply] using hrot3 d_wn
              apply M'.facePerm.injective
              exact hstep.trans h_yw_wn.symm
            have hfp2_x₀ : (M'.facePerm ^ 2) x₀ = d_wn := by
              change aux.pm.facePerm (M'.facePerm x₀) = d_wn
              rw [hfp_x₀]
              exact h_yw_wn
            have hm0 : s(x₀.fst, x₀.snd) ∈ T_r' := by
              change s((aux.pm.facePerm d_wn).fst, (aux.pm.facePerm d_wn).snd) ∈ T_r'
              rw [h_wn_ny, hnone_mem_iff]
            have hm1 : s((M'.facePerm x₀).fst, (M'.facePerm x₀).snd) ∉ T_r' := by
              rw [hfp_x₀, hsome_mem_iff]; exact hyw_not_Tr
            have hm2 : s(((M'.facePerm ^ 2) x₀).fst, ((M'.facePerm ^ 2) x₀).snd) ∉ T_r' := by
              rw [hfp2_x₀, show s(d_wn.fst, d_wn.snd) = s(none, some w) from Sym2.eq_swap,
                hnone_mem_iff]
              exact hyw.symm
            exact hrot_tri hsf3' hm0 hm1 hm2
          · rcases d with ⟨⟨a, b⟩, hab⟩
            have hex_orig :
                ∃ dg : G.Dart, ¬ M.SameFace dg d₀ ∧ a = some dg.fst ∧ b = some dg.snd := by
              rcases a with _ | u <;> rcases b with _ | v
              · exact absurd hab (subdivideFaceGraph_adj_none_none M d₀)
              · rw [subdivideFaceGraph_adj_none_some] at hab
                rcases hab with rfl | rfl | rfl
                · exfalso; exact hsf1 ⟨1, by
                    rw [zpow_one]; change aux.pm.facePerm ⟨(none, some w), Or.inl rfl⟩ = d_wx
                    exact aux.face_nw⟩
                · exfalso; exact hsf2 (M'.sameFace_symm ⟨1, by
                    rw [zpow_one]; change aux.pm.facePerm d_yn = _; exact aux.face_yn⟩)
                · exfalso; exact hsf3 (M'.sameFace_symm ⟨1, by
                    rw [zpow_one]; change aux.pm.facePerm d_wn = _
                    exact (two_step_facePerm_other hM d₀).2⟩)
              · rw [subdivideFaceGraph_adj_some_none] at hab
                rcases hab with rfl | rfl | rfl
                · exfalso; exact hsf3 (M'.sameFace_refl d_wn)
                · exfalso; exact hsf1 (M'.sameFace_symm ⟨1, by
                    rw [zpow_one]; change aux.pm.facePerm d_wx = _; exact aux.face_wx⟩)
                · exfalso; exact hsf2 (M'.sameFace_refl d_yn)
              · rw [subdivideFaceGraph_adj_some] at hab
                let dg : G.Dart := ⟨(u, v), hab⟩
                by_cases hsf0 : M.SameFace dg d₀
                · exfalso
                  obtain ⟨i, hi3, hdi⟩ :=
                    (sameFace_iff_exists_lt_minimalPeriod M d₀ dg).mp hsf0.symm
                  rw [hM.2.2 d₀] at hi3
                  rcases i with _ | _ | _ | _
                  · simp only [pow_zero, Perm.one_apply] at hdi
                    exact hsf1 (by
                      have heq : (⟨(some u, some v), hab⟩ : G'.Dart) = d_wx := by
                        apply Dart.ext; exact Prod.ext (congrArg (fun z ↦ some z.fst) hdi.symm)
                          (congrArg (fun z ↦ some z.snd) hdi.symm)
                      rw [heq]; exact M'.sameFace_refl _)
                  · rw [pow_one] at hdi
                    exact hsf2 (by
                      have heq : (⟨(some u, some v), hab⟩ : G'.Dart) =
                          ⟨(some x, some y), hadj_xy⟩ := by
                        apply Dart.ext; refine Prod.ext ?_ ?_
                        · exact (congrArg (fun z ↦ some z.fst) hdi.symm).trans
                            (congrArg some (M.facePerm_fst d₀))
                        · exact congrArg (fun z ↦ some z.snd) hdi.symm
                      rw [heq]; exact ⟨1, by rw [zpow_one]; exact aux.face_xy⟩)
                  · exact hsf3 (by
                      have h3 : (M.facePerm ^ 3) d₀ = d₀ := by
                        have hp := facePerm_pow_minimalPeriod M d₀; rwa [hM.2.2 d₀] at hp
                      have hf2 : ((M.facePerm ^ 2) d₀).fst = y := by
                        rw [pow_two, Perm.mul_apply, M.facePerm_fst]
                      have hs2 : ((M.facePerm ^ 2) d₀).snd = w := by
                        have hm := M.facePerm_fst ((M.facePerm ^ 2) d₀)
                        rw [← Perm.mul_apply, ← pow_succ', h3] at hm
                        exact hm.symm
                      have heq : (⟨(some u, some v), hab⟩ : G'.Dart) =
                          ⟨(some y, some w), hadj_yw⟩ := by
                        apply Dart.ext; refine Prod.ext ?_ ?_
                        · exact congrArg (fun z ↦ some z.fst) hdi.symm |>.trans (congrArg some hf2)
                        · exact congrArg (fun z ↦ some z.snd) hdi.symm |>.trans (congrArg some hs2)
                      rw [heq]; exact ⟨1, by
                        rw [zpow_one]; exact (two_step_facePerm_other hM d₀).1⟩)
                  · omega
                · exact ⟨dg, hsf0, rfl, rfl⟩
            obtain ⟨dg, hnot_dg, rfl, rfl⟩ := hex_orig
            have hnot_fp : ¬ M.SameFace (M.facePerm dg) d₀ := fun h ↦
              hnot_dg ((M.sameFace_symm ⟨1, by rw [zpow_one]⟩).symm.trans h)
            have hstep1 : M'.facePerm ⟨(some dg.fst, some dg.snd), dg.adj⟩ =
                ⟨(some (M.facePerm dg).fst, some (M.facePerm dg).snd), (M.facePerm dg).adj⟩ :=
              aux.face_other dg hnot_dg
            have hstep2 : (M'.facePerm ^ 2) ⟨(some dg.fst, some dg.snd), dg.adj⟩ =
                ⟨(some ((M.facePerm ^ 2) dg).fst, some ((M.facePerm ^ 2) dg).snd),
                  ((M.facePerm ^ 2) dg).adj⟩ := by
              rw [pow_two, Perm.mul_apply, hstep1]
              exact aux.face_other (M.facePerm dg) hnot_fp
            have huniq := hT_r.face_unique dg
            change (s(some dg.fst, some dg.snd) ∈ T_r' ∧
                s((M'.facePerm ⟨(some dg.fst, some dg.snd), dg.adj⟩).fst,
                  (M'.facePerm ⟨(some dg.fst, some dg.snd), dg.adj⟩).snd) ∉ T_r' ∧
                s(((M'.facePerm ^ 2) ⟨(some dg.fst, some dg.snd), dg.adj⟩).fst,
                  ((M'.facePerm ^ 2) ⟨(some dg.fst, some dg.snd), dg.adj⟩).snd) ∉ T_r') ∨ _
            rw [hstep1, hstep2]
            simpa only [hsome_mem_iff] using huniq
  -- Now prove T_base is 2-colorable and T_r' is not
  have hbip_base : (edgeSubgraph G' T_base).Colorable 2 := by
    obtain ⟨C₂⟩ := hbip_Q_G
    let f : Option V → Fin 2
      | some v => C₂ v
      | none => 1 - C₂ y
    refine ⟨Coloring.mk f fun {a b} hab ↦ ?_⟩
    rw [edgeSubgraph_adj] at hab
    rcases hab with ⟨_, hm⟩
    rcases Set.mem_insert_iff.mp hm with heq | ⟨e₀, he₀, heq⟩
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only [f]
      · have hne : ∀ c : Fin 2, 1 - c ≠ c := by decide
        exact hne (C₂ y)
      · have hne : ∀ c : Fin 2, c ≠ 1 - c := by decide
        exact hne (C₂ y)
    · induction e₀ using Sym2.ind with | _ u v =>
      change s(some u, some v) = s(a, b) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact C₂.valid
          (edgeSubgraph_adj.mpr ⟨(deleteEdges_adj.mp (hR_Q.subset_edgeSet he₀)).1, he₀⟩)
      · exact (C₂.valid (edgeSubgraph_adj.mpr
          ⟨(deleteEdges_adj.mp (hR_Q.subset_edgeSet he₀)).1, he₀⟩)).symm
  have hnot_bip' : ¬ (edgeSubgraph G' T_r').Colorable 2 := by
    rintro ⟨C'⟩
    have hbip_Tr : (edgeSubgraph G T_r).Colorable 2 := by
      refine ⟨C'.comap ⟨some, fun {u v} huv ↦ ?_⟩⟩
      rw [edgeSubgraph_adj] at huv ⊢
      refine ⟨huv.1, ?_⟩
      rw [hTr'_eq]
      exact Or.inr ⟨s(u, v), huv.2, rfl⟩
    exact hEP.not_colorable_four
      ((hM.colorable_four_iff_exists_mpgRTilingStar).mpr
        ⟨T_r, (isMPGRTilingStar_iff M T_r).mpr ⟨hT_r, hbip_Tr⟩⟩)
  exact ⟨T_r', hM'_face,
    oddCycleNumber_insert_eq_one G' T_base s(some w, some x) hbip_base hnot_bip'⟩

/-- **Disproof of `thm:R0_OneOddCycle`(b) Even Among Non-`4`-Colorable MPGs
(`RGB2_nolineno.tex:742, 867`)**: given any `EP ∈ eMPGN4`, `EP + v` is a non-`4`-colorable MPG
admitting an MPG R-tiling with `oc(T_r') = 1` that does NOT belong to `eMPGN4`. -/
theorem not_thmR0_oneOddCycle_b_non4col [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    let G' := subdivideFaceGraph M d₀
    let M' := subdivideFacePlanarMap hEP.isMPG d₀
    IsMPG M' ∧ ¬ G'.Colorable 4 ∧
      (∃ T_r' : Set (Sym2 (Option V)), IsMPGRTiling M' T_r' ∧ oddCycleNumber G' T_r' = 1) ∧
      ¬ IsExtremumNon4ColorableMPG M' :=
  ⟨isMPG_subdivideFacePlanarMap hEP.isMPG d₀,
   subdivideFaceGraph_not_colorable_four M d₀ hEP.not_colorable_four,
   subdivideFace_exists_mpgRTiling_oddCycleNumber_one hEP d₀,
   subdivideFacePlanarMap_not_ep hEP.isMPG d₀ hEP.not_colorable_four⟩

end SubdivideFace

end Papers.arxiv_2309_09999
