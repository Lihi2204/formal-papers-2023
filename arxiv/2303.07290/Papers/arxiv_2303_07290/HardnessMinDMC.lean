module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.HardnessMinDMCGadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Section 5.2 (Part 2b): NP-Hardness of `Min-3-DMC` and `Min-k-DMC` (Theorem 5.4, Theorem 1.3)

Self-contained polynomial-time reductions under standard Lean axioms establishing **Theorem 5.4**
(`theorem_5_4_min3DMC_npHard`) and **Theorem 1.3** (`theorem_1_3_minKDMC_npHard`), building on the
Theorem 5.4 gadget analysis in `HardnessMinDMCGadget.lean`.

## Main definitions

* `balancedToMin3DMC`: polynomial-time reduction from `CanonicalMatchedBalancedMinVCMB` to
  `Min3DMC`.
* `min3ToMinK`: polynomial-time embedding of `Min3DMC` into `MinKDMC` (`k = 3`).

## Main results

* `buildMin3DMC_mem_iff`: exact equivalence between `buildMin3DMC (2 * h) h E0 ∈ Min3DMC` (`h ≥ 2`)
  and balanced minimum vertex cover existence on `(Fin (2 * h), E0)`.
* `theorem_5_4_min3DMC_npHard`: **Theorem 5.4** (`main.tex:1141`), NP-hardness of `Min-3-DMC`.
* `theorem_1_3_minKDMC_npHard`: **Theorem 1.3** (`main.tex:111`), NP-hardness of `Min-k-DMC`.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 5.4 Converse Direction (`Min3DMC → Balanced Cover`, `h ≥ 2`) -/

private theorem buildMin3DMC_converse {h : ℕ} {E0 : List (ℕ × ℕ)} (hh : 2 ≤ h)
    (hE0 : ∀ e ∈ E0, e.1 < 2 * h ∧ e.2 < 2 * h) (hdiag : ∀ i < 2 * h, (i, i) ∈ E0)
    (hmem : buildMin3DMC (2 * h) h E0 ∈ Min3DMC) :
    ∃ (CA CB : Finset (Fin (2 * h))),
      (∀ i j : Fin (2 * h), (i.1, j.1) ∈ E0 → i ∈ CA ∨ j ∈ CB) ∧
      CA.card + CB.card = 2 * h ∧ CA.card = CB.card := by
  classical
  set m := 2 * h
  let H := buildMin3DMCDigraph m h E0
  let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
  let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
  let u' : {v // v ∈ H.verts} := ⟨2, mem_min3DMCDigraph_verts (by omega)⟩
  let w' : {v // v ∈ H.verts} := ⟨3, mem_min3DMCDigraph_verts (by omega)⟩
  have hlam : minCutSize H.toDigraph s' t' = m + 1 + h :=
    minCutSize_buildMin3DMCDigraph hh hE0 hdiag
  let MainOf : Finset ({v // v ∈ H.verts} × {v // v ∈ H.verts}) →
      Finset ({v // v ∈ H.verts} × {v // v ∈ H.verts}) := fun X =>
    X.filter fun e => e.1.1 < 4 + 2 * m ∧ e.2.1 < 4 + 2 * m
  let HbOf : Finset ({v // v ∈ H.verts} × {v // v ∈ H.verts}) →
      Finset ({v // v ∈ H.verts} × {v // v ∈ H.verts}) := fun X =>
    X.filter fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1
  rw [mem_Min3DMC] at hmem
  simp only [buildMin3DMC_digraph, buildMin3DMC_ell] at hmem
  rcases hmem with ⟨_, hs', ht', _, C, hhat⟩
  have hpair : ∀ i j : Fin 3, i ≠ j → ((C i).edges ∩ (C j).edges).card ≤ h := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact dMinHat_le_iff.mp hhat i j hlt
    · rw [Finset.inter_comm]; exact dMinHat_le_iff.mp hhat j i hgt
  -- Classify every mincut `X : MinCut H.toDigraph s' t'`.
  have hclassify : ∀ (X : MinCut H.toDigraph s' t'),
      let S := reachSet H.toDigraph X.edges s'
      let SA : Finset (Fin m) := Finset.univ.filter fun i =>
        ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
      let SB : Finset (Fin m) := Finset.univ.filter fun j =>
        ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
      let Bip := (MainOf X.edges).filter fun e =>
        e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3
      (HbOf X.edges = H.liftArcList (min3HbA m h) ∨
        HbOf X.edges = H.liftArcList (min3HbB m h)) ∧
      (MainOf X.edges = insert (s', u') (H.liftArcList (min3EA m)) ∨
        MainOf X.edges = insert (w', t') (H.liftArcList (min3EB m)) ∨
        (MainOf X.edges = insert (u', w') Bip ∧
          (Finset.univ \ SA).card + SB.card +
            ((Finset.univ : Finset (Fin m × Fin m)).filter
              fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB).card = m ∧
          (H.liftArcList (min3EA m) ∩ Bip).card = (Finset.univ \ SA).card ∧
          (H.liftArcList (min3EB m) ∩ Bip).card = SB.card)) := by
    intro X
    dsimp only
    set S := reachSet H.toDigraph X.edges s'
    have hXeq : H.toDigraph.outArcs S = X.edges := outArcs_reachSet_eq X.isMin
    have hsS : s' ∈ S := self_mem_reachSet _ _ _
    have htS : t' ∉ S := not_mem_reachSet_of_isSTCut X.isMin.isSTCut
    have hXcard : (H.toDigraph.outArcs S).card = m + 1 + h := by
      rw [hXeq, X.isMin.card_eq_minCutSize, hlam]
    have htot := buildMin3DMC_card_split (m := m) (h := h) (E0 := E0) (H.toDigraph.outArcs S)
    obtain ⟨hBipC, hMain_ge, hMain_cases, hEA_i, hEB_i⟩ := min3MainArcs_decomp hE0 hdiag hsS htS
    obtain ⟨hHbC, hHbA_eq, hHbB_eq⟩ := min3HbArcs_card hE0 hsS htS
    let SA_b : Finset (Fin h) := Finset.univ.filter fun p =>
      ⟨4 + 2 * m + p.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
    let SB_b : Finset (Fin h) := Finset.univ.filter fun q =>
      ⟨4 + 2 * m + h + q.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
    have hHb_ineq := hb_cut_ineq hh
      ((Finset.card_le_univ SA_b).trans_eq (Fintype.card_fin h))
      ((Finset.card_le_univ SB_b).trans_eq (Fintype.card_fin h))
    have hHb_ge : h ≤ (HbOf (H.toDigraph.outArcs S)).card := by
      change h ≤ ((H.toDigraph.outArcs S).filter
        fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1).card
      rw [hHbC]; exact hHb_ineq.1
    have hMain_ge' : m + 1 ≤ (MainOf (H.toDigraph.outArcs S)).card := hMain_ge
    have htot' : (H.toDigraph.outArcs S).card =
        (MainOf (H.toDigraph.outArcs S)).card + (HbOf (H.toDigraph.outArcs S)).card := htot
    have hMain_eq : (MainOf (H.toDigraph.outArcs S)).card = m + 1 := by omega
    have hHb_eq : (HbOf (H.toDigraph.outArcs S)).card = h := by omega
    constructor
    · rw [← hXeq]
      rcases hHb_ineq.2.mp (hHbC ▸ hHb_eq) with ⟨h0a, h0b⟩ | ⟨hua, hub⟩
      · exact Or.inl (hHbA_eq ⟨Finset.card_eq_zero.mp h0a, Finset.card_eq_zero.mp h0b⟩)
      · exact Or.inr (hHbB_eq ⟨Finset.eq_univ_of_card _ (by rwa [Fintype.card_fin]),
          Finset.eq_univ_of_card _ (by rwa [Fintype.card_fin])⟩)
    · rw [← hXeq]
      rcases hMain_cases hMain_eq with ⟨_, hM, _, _, _⟩ | ⟨_, _, hM, _, _⟩ | ⟨_, _, hM, hBm⟩
      · exact Or.inl hM
      · exact Or.inr (Or.inl hM)
      · exact Or.inr (Or.inr ⟨hM, hBipC ▸ hBm, hEA_i, hEB_i⟩)
  have hdisj_of_sameHb : ∀ (P Q : Finset ({v // v ∈ H.verts} × {v // v ∈ H.verts})),
      (HbOf P = H.liftArcList (min3HbA m h) ∨ HbOf P = H.liftArcList (min3HbB m h)) →
      HbOf P = HbOf Q → (P ∩ Q).card ≤ h → Disjoint (MainOf P) (MainOf Q) := by
    intro P Q hPb hPQ hle
    have hHb_inter : (HbOf P ∩ HbOf Q).card = h := by
      rw [← hPQ, Finset.inter_self]
      rcases hPb with hA | hB
      · rw [hA]; exact card_liftArcList_min3HbA m h E0
      · rw [hB]; exact card_liftArcList_min3HbB m h E0
    have hsp : (P ∩ Q).card = (MainOf P ∩ MainOf Q).card + (HbOf P ∩ HbOf Q).card :=
      buildMin3DMC_inter_split P Q
    have hMain_zero : (MainOf P ∩ MainOf Q).card = 0 := by omega
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hMain_zero)
  -- Helper: Type 1 (`X`), Type 2 (`Y`), any third cut `Z`.
  have hcase_12 : ∀ (X Y Z : MinCut H.toDigraph s' t'),
      MainOf X.edges = insert (s', u') (H.liftArcList (min3EA m)) →
      MainOf Y.edges = insert (w', t') (H.liftArcList (min3EB m)) →
      (X.edges ∩ Z.edges).card ≤ h → (Y.edges ∩ Z.edges).card ≤ h →
      ∃ (CA CB : Finset (Fin m)),
        (∀ i j : Fin m, (i.1, j.1) ∈ E0 → i ∈ CA ∨ j ∈ CB) ∧
        CA.card + CB.card = m ∧ CA.card = CB.card := by
    intro X Y Z hXm hYm hXZ hYZ
    obtain ⟨_, hZm⟩ := hclassify Z
    rcases hZm with hZ1 | hZ2 | ⟨_, hZcard, hZEA, hZEB⟩
    · have h1 : (MainOf X.edges ∩ MainOf Z.edges).card = m + 1 := by
        rw [hXm, hZ1, Finset.inter_self]; exact buildMin3DMC_type1_card
      have hsp : (X.edges ∩ Z.edges).card =
          (MainOf X.edges ∩ MainOf Z.edges).card + (HbOf X.edges ∩ HbOf Z.edges).card :=
        buildMin3DMC_inter_split X.edges Z.edges
      omega
    · have h2 : (MainOf Y.edges ∩ MainOf Z.edges).card = m + 1 := by
        rw [hYm, hZ2, Finset.inter_self]; exact buildMin3DMC_type2_card
      have hsp : (Y.edges ∩ Z.edges).card =
          (MainOf Y.edges ∩ MainOf Z.edges).card + (HbOf Y.edges ∩ HbOf Z.edges).card :=
        buildMin3DMC_inter_split Y.edges Z.edges
      omega
    · have hA_le : (Finset.univ \ (Finset.univ.filter fun i : Fin m =>
          (⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ : {v // v ∈ H.verts}) ∈
            reachSet H.toDigraph Z.edges s')).card ≤ h := by
        rw [← hZEA]
        have hsub : H.liftArcList (min3EA m) ∩
            ((MainOf Z.edges).filter fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3) ⊆
            MainOf X.edges ∩ MainOf Z.edges := fun e he =>
          Finset.mem_inter.mpr ⟨hXm ▸ Finset.mem_insert_of_mem (Finset.mem_inter.mp he).1,
            (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).1⟩
        have hle1 := Finset.card_le_card hsub
        have hsp : (X.edges ∩ Z.edges).card =
            (MainOf X.edges ∩ MainOf Z.edges).card + (HbOf X.edges ∩ HbOf Z.edges).card :=
          buildMin3DMC_inter_split X.edges Z.edges
        omega
      have hB_le : (Finset.univ.filter fun j : Fin m =>
          (⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ : {v // v ∈ H.verts}) ∈
            reachSet H.toDigraph Z.edges s').card ≤ h := by
        rw [← hZEB]
        have hsub : H.liftArcList (min3EB m) ∩
            ((MainOf Z.edges).filter fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3) ⊆
            MainOf Y.edges ∩ MainOf Z.edges := fun e he =>
          Finset.mem_inter.mpr ⟨hYm ▸ Finset.mem_insert_of_mem (Finset.mem_inter.mp he).1,
            (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).1⟩
        have hle1 := Finset.card_le_card hsub
        have hsp : (Y.edges ∩ Z.edges).card =
            (MainOf Y.edges ∩ MainOf Z.edges).card + (HbOf Y.edges ∩ HbOf Z.edges).card :=
          buildMin3DMC_inter_split Y.edges Z.edges
        omega
      exact balanced_cover_of_bipartite_cut_bounds hdiag _ _ hZcard hA_le hB_le
  -- Helper: Type 1 (`X`), Type 3 (`Y`) disjoint on `MainOf`, any third cut `Z`.
  have hcase_13 : ∀ (X Y Z : MinCut H.toDigraph s' t'),
      MainOf X.edges = insert (s', u') (H.liftArcList (min3EA m)) →
      Disjoint (MainOf X.edges) (MainOf Y.edges) →
      (X.edges ∩ Z.edges).card ≤ h → (Y.edges ∩ Z.edges).card ≤ h →
      (let S := reachSet H.toDigraph Y.edges s'
       let SA : Finset (Fin m) := Finset.univ.filter fun i =>
         ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
       let SB : Finset (Fin m) := Finset.univ.filter fun j =>
         ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
       let Bip := (MainOf Y.edges).filter fun e =>
         e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3
       (Finset.univ \ SA).card + SB.card +
         ((Finset.univ : Finset (Fin m × Fin m)).filter
           fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB).card = m ∧
       (H.liftArcList (min3EA m) ∩ Bip).card = (Finset.univ \ SA).card ∧
       (H.liftArcList (min3EB m) ∩ Bip).card = SB.card) →
      ∃ (CA CB : Finset (Fin m)),
        (∀ i j : Fin m, (i.1, j.1) ∈ E0 → i ∈ CA ∨ j ∈ CB) ∧
        CA.card + CB.card = m ∧ CA.card = CB.card := by
    intro X Y Z hXm hXY_disj hXZ hYZ hYdata
    dsimp only at hYdata
    obtain ⟨hYcard, hYEA, hYEB⟩ := hYdata
    set SA_Y : Finset (Fin m) := Finset.univ.filter fun i =>
      ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ reachSet H.toDigraph Y.edges s'
    set SB_Y : Finset (Fin m) := Finset.univ.filter fun j =>
      ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ reachSet H.toDigraph Y.edges s'
    have hY_CA0 : (Finset.univ \ SA_Y).card = 0 := by
      rw [← hYEA]
      have hsub : H.liftArcList (min3EA m) ∩
          ((MainOf Y.edges).filter fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3) ⊆
          MainOf X.edges ∩ MainOf Y.edges := fun e he =>
        Finset.mem_inter.mpr ⟨hXm ▸ Finset.mem_insert_of_mem (Finset.mem_inter.mp he).1,
          (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).1⟩
      have h0 : (MainOf X.edges ∩ MainOf Y.edges).card = 0 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hXY_disj, Finset.card_empty]
      exact Nat.eq_zero_of_le_zero ((Finset.card_le_card hsub).trans_eq h0)
    have hSA_Y_univ : SA_Y = Finset.univ := by
      have he := Finset.card_eq_zero.mp hY_CA0
      ext i; simp only [Finset.mem_univ, iff_true]
      by_contra hi
      exact Finset.notMem_empty i (he ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
    obtain ⟨_, hZm⟩ := hclassify Z
    rcases hZm with hZ1 | hZ2 | ⟨_, hZcard, hZEA, _⟩
    · have h1 : (MainOf X.edges ∩ MainOf Z.edges).card = m + 1 := by
        rw [hXm, hZ1, Finset.inter_self]; exact buildMin3DMC_type1_card
      have hsp : (X.edges ∩ Z.edges).card =
          (MainOf X.edges ∩ MainOf Z.edges).card + (HbOf X.edges ∩ HbOf Z.edges).card :=
        buildMin3DMC_inter_split X.edges Z.edges
      omega
    · have hB_le : SB_Y.card ≤ h := by
        rw [← hYEB]
        have hsub : H.liftArcList (min3EB m) ∩
            ((MainOf Y.edges).filter fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3) ⊆
            MainOf Y.edges ∩ MainOf Z.edges := fun e he =>
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp he).2).1,
            hZ2 ▸ Finset.mem_insert_of_mem (Finset.mem_inter.mp he).1⟩
        have hle1 := Finset.card_le_card hsub
        have hsp : (Y.edges ∩ Z.edges).card =
            (MainOf Y.edges ∩ MainOf Z.edges).card + (HbOf Y.edges ∩ HbOf Z.edges).card :=
          buildMin3DMC_inter_split Y.edges Z.edges
        omega
      exact balanced_cover_of_bipartite_cut_bounds hdiag SA_Y SB_Y hYcard (by omega) hB_le
    · set SA_Z : Finset (Fin m) := Finset.univ.filter fun i =>
        ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ reachSet H.toDigraph Z.edges s'
      set SB_Z : Finset (Fin m) := Finset.univ.filter fun j =>
        ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ reachSet H.toDigraph Z.edges s'
      have hsubm := bipCutSize_union_add_inter E0 SA_Y SB_Y SA_Z SB_Z
      dsimp only at hsubm
      have hgeU := bipartite_cut_card_ge hdiag (SA_Y ∪ SA_Z) (SB_Y ∪ SB_Z)
      have hgeI := bipartite_cut_card_ge hdiag (SA_Y ∩ SA_Z) (SB_Y ∩ SB_Z)
      have hI_card : (Finset.univ \ (SA_Y ∩ SA_Z)).card + (SB_Y ∩ SB_Z).card +
          ((Finset.univ : Finset (Fin m × Fin m)).filter
            fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA_Y ∩ SA_Z ∧ p.2 ∉ SB_Y ∩ SB_Z).card = m := by
        omega
      have hA_I : (Finset.univ \ (SA_Y ∩ SA_Z)).card ≤ h := by
        rw [hSA_Y_univ, Finset.univ_inter, ← hZEA]
        have hsub : H.liftArcList (min3EA m) ∩
            ((MainOf Z.edges).filter fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3) ⊆
            MainOf X.edges ∩ MainOf Z.edges := fun e he =>
          Finset.mem_inter.mpr ⟨hXm ▸ Finset.mem_insert_of_mem (Finset.mem_inter.mp he).1,
            (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).1⟩
        have hle1 := Finset.card_le_card hsub
        have hsp : (X.edges ∩ Z.edges).card =
            (MainOf X.edges ∩ MainOf Z.edges).card + (HbOf X.edges ∩ HbOf Z.edges).card :=
          buildMin3DMC_inter_split X.edges Z.edges
        omega
      have hB_I : (SB_Y ∩ SB_Z).card ≤ h := by
        have h_inj : (SB_Y ∩ SB_Z).card ≤ (MainOf Y.edges ∩ MainOf Z.edges).card := by
          refine Finset.card_le_card_of_injOn
            (fun j : Fin m => (⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩, t'))
            (fun j hj => ?_) (fun j₁ _ j₂ _ heq => ?_)
          · obtain ⟨hjY, hjZ⟩ := Finset.mem_inter.mp hj
            simp only [SB_Y, SB_Z, Finset.mem_filter, Finset.mem_univ, true_and] at hjY hjZ
            have hmem_out : ∀ W : MinCut H.toDigraph s' t',
                ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈
                  reachSet H.toDigraph W.edges s' →
                (⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩, t') ∈ MainOf W.edges := by
              intro W hW
              have htW : t' ∉ reachSet H.toDigraph W.edges s' :=
                not_mem_reachSet_of_isSTCut W.isMin.isSTCut
              rw [← outArcs_reachSet_eq W.isMin]
              refine Finset.mem_filter.mpr ⟨Digraph.mem_outArcs.mpr ⟨hW, htW, ?_⟩,
                by dsimp [t']; omega⟩
              rw [buildMin3DMCDigraph_adj_iff hE0]
              exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, rfl⟩)
            exact Finset.mem_inter.mpr ⟨hmem_out Y hjY, hmem_out Z hjZ⟩
          · have := congrArg (fun p : {x // x ∈ H.verts} × {x // x ∈ H.verts} => p.1.1) heq
            dsimp only at this; exact Fin.ext (by omega)
        have hsp : (Y.edges ∩ Z.edges).card =
            (MainOf Y.edges ∩ MainOf Z.edges).card + (HbOf Y.edges ∩ HbOf Z.edges).card :=
          buildMin3DMC_inter_split Y.edges Z.edges
        omega
      exact balanced_cover_of_bipartite_cut_bounds hdiag _ _ hI_card hA_I hB_I
  -- Dual helper: Type 2 (`X`), Type 3 (`Y`) disjoint on `MainOf`, any third cut `Z`.
  have hcase_23 : ∀ (X Y Z : MinCut H.toDigraph s' t'),
      MainOf X.edges = insert (w', t') (H.liftArcList (min3EB m)) →
      Disjoint (MainOf X.edges) (MainOf Y.edges) →
      (X.edges ∩ Z.edges).card ≤ h → (Y.edges ∩ Z.edges).card ≤ h →
      (let S := reachSet H.toDigraph Y.edges s'
       let SA : Finset (Fin m) := Finset.univ.filter fun i =>
         ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
       let SB : Finset (Fin m) := Finset.univ.filter fun j =>
         ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ S
       let Bip := (MainOf Y.edges).filter fun e =>
         e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3
       (Finset.univ \ SA).card + SB.card +
         ((Finset.univ : Finset (Fin m × Fin m)).filter
           fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA ∧ p.2 ∉ SB).card = m ∧
       (H.liftArcList (min3EA m) ∩ Bip).card = (Finset.univ \ SA).card ∧
       (H.liftArcList (min3EB m) ∩ Bip).card = SB.card) →
      ∃ (CA CB : Finset (Fin m)),
        (∀ i j : Fin m, (i.1, j.1) ∈ E0 → i ∈ CA ∨ j ∈ CB) ∧
        CA.card + CB.card = m ∧ CA.card = CB.card := by
    intro X Y Z hXm hXY_disj hXZ hYZ hYdata
    dsimp only at hYdata
    obtain ⟨hYcard, hYEA, hYEB⟩ := hYdata
    set SA_Y : Finset (Fin m) := Finset.univ.filter fun i =>
      ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ reachSet H.toDigraph Y.edges s'
    set SB_Y : Finset (Fin m) := Finset.univ.filter fun j =>
      ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ reachSet H.toDigraph Y.edges s'
    have hY_SB0 : SB_Y.card = 0 := by
      rw [← hYEB]
      have hsub : H.liftArcList (min3EB m) ∩
          ((MainOf Y.edges).filter fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3) ⊆
          MainOf X.edges ∩ MainOf Y.edges := fun e he =>
        Finset.mem_inter.mpr ⟨hXm ▸ Finset.mem_insert_of_mem (Finset.mem_inter.mp he).1,
          (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).1⟩
      have h0 : (MainOf X.edges ∩ MainOf Y.edges).card = 0 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hXY_disj, Finset.card_empty]
      exact Nat.eq_zero_of_le_zero ((Finset.card_le_card hsub).trans_eq h0)
    have hSB_Y_empty : SB_Y = ∅ := Finset.card_eq_zero.mp hY_SB0
    obtain ⟨_, hZm⟩ := hclassify Z
    rcases hZm with hZ1 | hZ2 | ⟨_, hZcard, _, hZEB⟩
    · have hA_le : (Finset.univ \ SA_Y).card ≤ h := by
        rw [← hYEA]
        have hsub : H.liftArcList (min3EA m) ∩
            ((MainOf Y.edges).filter fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3) ⊆
            MainOf Y.edges ∩ MainOf Z.edges := fun e he =>
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp he).2).1,
            hZ1 ▸ Finset.mem_insert_of_mem (Finset.mem_inter.mp he).1⟩
        have hle1 := Finset.card_le_card hsub
        have hsp : (Y.edges ∩ Z.edges).card =
            (MainOf Y.edges ∩ MainOf Z.edges).card + (HbOf Y.edges ∩ HbOf Z.edges).card :=
          buildMin3DMC_inter_split Y.edges Z.edges
        omega
      exact balanced_cover_of_bipartite_cut_bounds hdiag SA_Y SB_Y hYcard hA_le (by omega)
    · have h2 : (MainOf X.edges ∩ MainOf Z.edges).card = m + 1 := by
        rw [hXm, hZ2, Finset.inter_self]; exact buildMin3DMC_type2_card
      have hsp : (X.edges ∩ Z.edges).card =
          (MainOf X.edges ∩ MainOf Z.edges).card + (HbOf X.edges ∩ HbOf Z.edges).card :=
        buildMin3DMC_inter_split X.edges Z.edges
      omega
    · set SA_Z : Finset (Fin m) := Finset.univ.filter fun i =>
        ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ reachSet H.toDigraph Z.edges s'
      set SB_Z : Finset (Fin m) := Finset.univ.filter fun j =>
        ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ ∈ reachSet H.toDigraph Z.edges s'
      have hsubm := bipCutSize_union_add_inter E0 SA_Y SB_Y SA_Z SB_Z
      dsimp only at hsubm
      have hgeU := bipartite_cut_card_ge hdiag (SA_Y ∪ SA_Z) (SB_Y ∪ SB_Z)
      have hgeI := bipartite_cut_card_ge hdiag (SA_Y ∩ SA_Z) (SB_Y ∩ SB_Z)
      have hU_card : (Finset.univ \ (SA_Y ∪ SA_Z)).card + (SB_Y ∪ SB_Z).card +
          ((Finset.univ : Finset (Fin m × Fin m)).filter
            fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ SA_Y ∪ SA_Z ∧ p.2 ∉ SB_Y ∪ SB_Z).card = m := by
        omega
      have hB_U : (SB_Y ∪ SB_Z).card ≤ h := by
        rw [hSB_Y_empty, Finset.empty_union, ← hZEB]
        have hsub : H.liftArcList (min3EB m) ∩
            ((MainOf Z.edges).filter fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3) ⊆
            MainOf X.edges ∩ MainOf Z.edges := fun e he =>
          Finset.mem_inter.mpr ⟨hXm ▸ Finset.mem_insert_of_mem (Finset.mem_inter.mp he).1,
            (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).1⟩
        have hle1 := Finset.card_le_card hsub
        have hsp : (X.edges ∩ Z.edges).card =
            (MainOf X.edges ∩ MainOf Z.edges).card + (HbOf X.edges ∩ HbOf Z.edges).card :=
          buildMin3DMC_inter_split X.edges Z.edges
        omega
      have hA_U : (Finset.univ \ (SA_Y ∪ SA_Z)).card ≤ h := by
        have h_inj : (Finset.univ \ (SA_Y ∪ SA_Z)).card ≤
            (MainOf Y.edges ∩ MainOf Z.edges).card := by
          refine Finset.card_le_card_of_injOn
            (fun i : Fin m => (s', ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩))
            (fun i hi => ?_) (fun i₁ _ i₂ _ heq => ?_)
          · have hnot : i ∉ SA_Y ∪ SA_Z := (Finset.mem_sdiff.mp hi).2
            have hiY : i ∉ SA_Y := fun h' => hnot (Finset.mem_union_left _ h')
            have hiZ : i ∉ SA_Z := fun h' => hnot (Finset.mem_union_right _ h')
            simp only [SA_Y, SA_Z, Finset.mem_filter, Finset.mem_univ, true_and] at hiY hiZ
            have hmem_out : ∀ W : MinCut H.toDigraph s' t',
                ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ ∉ reachSet H.toDigraph W.edges s' →
                (s', ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩) ∈ MainOf W.edges := by
              intro W hW
              have hsW : s' ∈ reachSet H.toDigraph W.edges s' := self_mem_reachSet _ _ _
              rw [← outArcs_reachSet_eq W.isMin]
              refine Finset.mem_filter.mpr ⟨Digraph.mem_outArcs.mpr ⟨hsW, hW, ?_⟩,
                by dsimp [s']; omega⟩
              rw [buildMin3DMCDigraph_adj_iff hE0]
              exact Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩
            exact Finset.mem_inter.mpr ⟨hmem_out Y hiY, hmem_out Z hiZ⟩
          · have := congrArg (fun p : {x // x ∈ H.verts} × {x // x ∈ H.verts} => p.2.1) heq
            dsimp only at this; exact Fin.ext (by omega)
        have hsp : (Y.edges ∩ Z.edges).card =
            (MainOf Y.edges ∩ MainOf Z.edges).card + (HbOf Y.edges ∩ HbOf Z.edges).card :=
          buildMin3DMC_inter_split Y.edges Z.edges
        omega
      exact balanced_cover_of_bipartite_cut_bounds hdiag _ _ hU_card hA_U hB_U
  have hsolve_triple : ∀ (P Q R : MinCut H.toDigraph s' t'),
      HbOf P.edges = HbOf Q.edges →
      (P.edges ∩ Q.edges).card ≤ h →
      (P.edges ∩ R.edges).card ≤ h →
      (Q.edges ∩ R.edges).card ≤ h →
      ∃ (CA CB : Finset (Fin m)),
        (∀ i j : Fin m, (i.1, j.1) ∈ E0 → i ∈ CA ∨ j ∈ CB) ∧
        CA.card + CB.card = m ∧ CA.card = CB.card := by
    intro P Q R hPQ_hb hPQ_le hPR_le hQR_le
    obtain ⟨hPb, hPm⟩ := hclassify P
    obtain ⟨_, hQm⟩ := hclassify Q
    have hPQ_disj : Disjoint (MainOf P.edges) (MainOf Q.edges) :=
      hdisj_of_sameHb P.edges Q.edges hPb hPQ_hb hPQ_le
    rcases hPm with hP1 | hP2 | ⟨hP3, hPcard, hPEA, hPEB⟩
    · rcases hQm with hQ1 | hQ2 | ⟨_, hQcard, hQEA, hQEB⟩
      · exfalso
        have hmem : (s', u') ∈ MainOf P.edges ∩ MainOf Q.edges := by
          rw [hP1, hQ1, Finset.inter_self]; exact Finset.mem_insert_self _ _
        exact Finset.notMem_empty _ (Finset.disjoint_iff_inter_eq_empty.mp hPQ_disj ▸ hmem)
      · exact hcase_12 P Q R hP1 hQ2 hPR_le hQR_le
      · exact hcase_13 P Q R hP1 hPQ_disj hPR_le hQR_le ⟨hQcard, hQEA, hQEB⟩
    · rcases hQm with hQ1 | hQ2 | ⟨_, hQcard, hQEA, hQEB⟩
      · exact hcase_12 Q P R hQ1 hP2 hQR_le hPR_le
      · exfalso
        have hmem : (w', t') ∈ MainOf P.edges ∩ MainOf Q.edges := by
          rw [hP2, hQ2, Finset.inter_self]; exact Finset.mem_insert_self _ _
        exact Finset.notMem_empty _ (Finset.disjoint_iff_inter_eq_empty.mp hPQ_disj ▸ hmem)
      · exact hcase_23 P Q R hP2 hPQ_disj hPR_le hQR_le ⟨hQcard, hQEA, hQEB⟩
    · rcases hQm with hQ1 | hQ2 | ⟨hQ3, _, _, _⟩
      · exact hcase_13 Q P R hQ1 hPQ_disj.symm hQR_le hPR_le ⟨hPcard, hPEA, hPEB⟩
      · exact hcase_23 Q P R hQ2 hPQ_disj.symm hQR_le hPR_le ⟨hPcard, hPEA, hPEB⟩
      · exfalso
        have hmem : (u', w') ∈ MainOf P.edges ∩ MainOf Q.edges := by
          rw [hP3, hQ3]
          exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
        exact Finset.notMem_empty _ (Finset.disjoint_iff_inter_eq_empty.mp hPQ_disj ▸ hmem)
  have h0 := (hclassify (C 0)).1
  have h1 := (hclassify (C 1)).1
  have h2 := (hclassify (C 2)).1
  rcases h0 with h0A | h0B <;> rcases h1 with h1A | h1B <;> rcases h2 with h2A | h2B
  · exact hsolve_triple (C 0) (C 1) (C 2) (h0A.trans h1A.symm)
      (hpair 0 1 (by decide)) (hpair 0 2 (by decide)) (hpair 1 2 (by decide))
  · exact hsolve_triple (C 0) (C 1) (C 2) (h0A.trans h1A.symm)
      (hpair 0 1 (by decide)) (hpair 0 2 (by decide)) (hpair 1 2 (by decide))
  · exact hsolve_triple (C 0) (C 2) (C 1) (h0A.trans h2A.symm)
      (hpair 0 2 (by decide)) (hpair 0 1 (by decide)) (hpair 2 1 (by decide))
  · exact hsolve_triple (C 1) (C 2) (C 0) (h1B.trans h2B.symm)
      (hpair 1 2 (by decide)) (hpair 1 0 (by decide)) (hpair 2 0 (by decide))
  · exact hsolve_triple (C 1) (C 2) (C 0) (h1A.trans h2A.symm)
      (hpair 1 2 (by decide)) (hpair 1 0 (by decide)) (hpair 2 0 (by decide))
  · exact hsolve_triple (C 0) (C 2) (C 1) (h0B.trans h2B.symm)
      (hpair 0 2 (by decide)) (hpair 0 1 (by decide)) (hpair 2 1 (by decide))
  · exact hsolve_triple (C 0) (C 1) (C 2) (h0B.trans h1B.symm)
      (hpair 0 1 (by decide)) (hpair 0 2 (by decide)) (hpair 1 2 (by decide))
  · exact hsolve_triple (C 0) (C 1) (C 2) (h0B.trans h1B.symm)
      (hpair 0 1 (by decide)) (hpair 0 2 (by decide)) (hpair 1 2 (by decide))

/-! ### Theorem 5.4 Forward Direction (`Balanced Cover → Min3DMC`, `h ≥ 2`) -/

private theorem buildMin3DMC_forward {h : ℕ} {E0 : List (ℕ × ℕ)} (hh : 2 ≤ h)
    (hE0 : ∀ e ∈ E0, e.1 < 2 * h ∧ e.2 < 2 * h) (hdiag : ∀ i < 2 * h, (i, i) ∈ E0)
    (CA CB : Finset (Fin (2 * h)))
    (hcov : ∀ i j : Fin (2 * h), (i.1, j.1) ∈ E0 → i ∈ CA ∨ j ∈ CB)
    (hsum : CA.card + CB.card = 2 * h) (hbal : CA.card = CB.card) :
    buildMin3DMC (2 * h) h E0 ∈ Min3DMC := by
  classical
  let m := 2 * h
  let H := buildMin3DMCDigraph m h E0
  let s' : {v // v ∈ H.verts} := ⟨0, mem_min3DMCDigraph_verts (by omega)⟩
  let t' : {v // v ∈ H.verts} := ⟨1, mem_min3DMCDigraph_verts (by omega)⟩
  let u' : {v // v ∈ H.verts} := ⟨2, mem_min3DMCDigraph_verts (by omega)⟩
  let w' : {v // v ∈ H.verts} := ⟨3, mem_min3DMCDigraph_verts (by omega)⟩
  let MainOf : Finset ({v // v ∈ H.verts} × {v // v ∈ H.verts}) →
      Finset ({v // v ∈ H.verts} × {v // v ∈ H.verts}) := fun X =>
    X.filter fun e => e.1.1 < 4 + 2 * m ∧ e.2.1 < 4 + 2 * m
  let HbOf : Finset ({v // v ∈ H.verts} × {v // v ∈ H.verts}) →
      Finset ({v // v ∈ H.verts} × {v // v ∈ H.verts}) := fun X =>
    X.filter fun e => 4 + 2 * m ≤ e.1.1 ∨ 4 + 2 * m ≤ e.2.1
  have hlam : minCutSize H.toDigraph s' t' = m + 1 + h :=
    minCutSize_buildMin3DMCDigraph hh hE0 hdiag
  rw [mem_Min3DMC]
  simp only [buildMin3DMC_digraph, buildMin3DMC_ell]
  have hsV : H.s ∈ H.verts :=
    mem_min3DMCDigraph_verts (by change (0 : ℕ) < 4 + 2 * m + 2 * h; omega)
  have htV : H.t ∈ H.verts :=
    mem_min3DMCDigraph_verts (by change (1 : ℕ) < 4 + 2 * m + 2 * h; omega)
  refine ⟨by omega, hsV, htV, by change (0 : ℕ) ≠ 1; omega, ?_⟩
  let S0 : Finset {v // v ∈ H.verts} := {s'}
  let S1 : Finset {v // v ∈ H.verts} := Finset.univ.filter fun v => v.1 < 4 + 2 * m ∧ v.1 ≠ 1
  let S2 : Finset {v // v ∈ H.verts} :=
    {s', u'} ∪
    ((Finset.univ \ CA).image fun i : Fin m =>
      ⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩) ∪
    (CB.image fun j : Fin m =>
      ⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩) ∪
    (Finset.univ.filter fun v => 4 + 2 * m ≤ v.1)
  have hS0_st : s' ∈ S0 ∧ t' ∉ S0 := by
    refine ⟨Finset.mem_singleton_self _, fun h' => ?_⟩
    rw [Finset.mem_singleton] at h'
    have := congrArg Subtype.val h'; dsimp [s', t'] at this; omega
  have hS1_st : s' ∈ S1 ∧ t' ∉ S1 := by
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, s', t']; omega
  have hS2_st : s' ∈ S2 ∧ t' ∉ S2 := by
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_self _ _))), ?_⟩
    simp only [S2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
    rintro (((((h' | h') | ⟨i, _, h'⟩) | ⟨j, _, h'⟩) | h')) <;>
      (dsimp [s', t', u'] at h'; omega)
  have hS0_out : MainOf (H.toDigraph.outArcs S0) = insert (s', u') (H.liftArcList (min3EA m)) ∧
      HbOf (H.toDigraph.outArcs S0) = H.liftArcList (min3HbA m h) := by
    have hM : MainOf (H.toDigraph.outArcs S0) = insert (s', u') (H.liftArcList (min3EA m)) := by
      ext ⟨a, b⟩
      simp only [MainOf, S0, Finset.mem_filter, Digraph.mem_outArcs, Finset.mem_singleton,
        Finset.mem_insert, STDigraph.mem_liftArcList, mem_min3EA_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, hb, hadj⟩, hlt1, hlt2⟩
        rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
        rcases hadj with ⟨_, hb1, hb2⟩ | ⟨ha1, _, _⟩ | ⟨ha1, _, _, _, _⟩ | ⟨_, hb2⟩ |
          ⟨ha2, _⟩ | ⟨ha3, _⟩ | ⟨ha1, _, _⟩ | ⟨ha3, _, _⟩ | ⟨_, hb1, _⟩ | ⟨ha1, _, _⟩ |
          ⟨ha1, _, _, _⟩
        · exact Or.inr ⟨rfl, hb1, hb2⟩
        · dsimp [s'] at ha1; omega
        · dsimp [s'] at ha1; omega
        · exact Or.inl ⟨rfl, Subtype.ext (by dsimp [u']; omega)⟩
        · dsimp [s'] at ha2; omega
        · dsimp [s'] at ha3; omega
        · dsimp [s'] at ha1; omega
        · dsimp [s'] at ha3; omega
        · omega
        · dsimp [s'] at ha1; omega
        · dsimp [s'] at ha1; omega
      · rintro (⟨rfl, rfl⟩ | ⟨ha0, hb1, hb2⟩)
        · refine ⟨⟨rfl, fun h' => by have := congrArg Subtype.val h'; dsimp [s', u'] at this; omega,
            ?_⟩, by dsimp [s', u']; omega⟩
          rw [buildMin3DMCDigraph_adj_iff hE0]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · refine ⟨⟨Subtype.ext ha0, fun h' => by
            have := congrArg Subtype.val h'; dsimp [s'] at this; omega, ?_⟩, by omega⟩
          rw [buildMin3DMCDigraph_adj_iff hE0]
          exact Or.inl ⟨ha0, hb1, hb2⟩
    have hHb : HbOf (H.toDigraph.outArcs S0) = H.liftArcList (min3HbA m h) := by
      apply (min3HbArcs_card hE0 hS0_st.1 hS0_st.2).2.1
      constructor
      · ext p
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h'; rw [Finset.mem_singleton] at h'
        have := congrArg Subtype.val h'; dsimp [s'] at this; omega
      · ext q
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h'; rw [Finset.mem_singleton] at h'
        have := congrArg Subtype.val h'; dsimp [s'] at this; omega
    exact ⟨hM, hHb⟩
  have hS1_out : MainOf (H.toDigraph.outArcs S1) = insert (w', t') (H.liftArcList (min3EB m)) ∧
      HbOf (H.toDigraph.outArcs S1) = H.liftArcList (min3HbA m h) := by
    have hM : MainOf (H.toDigraph.outArcs S1) = insert (w', t') (H.liftArcList (min3EB m)) := by
      ext ⟨a, b⟩
      simp only [MainOf, S1, Finset.mem_filter, Digraph.mem_outArcs, Finset.mem_univ, true_and,
        Finset.mem_insert, STDigraph.mem_liftArcList, mem_min3EB_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha1, ha2⟩, hb, hadj⟩, hlt1, hlt2⟩
        have hb1 : b.1 = 1 := by omega
        rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
        rcases hadj with ⟨_, _, _⟩ | ⟨ha3, ha4, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
          ⟨ha3, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩
        · omega
        · exact Or.inr ⟨ha3, ha4, hb1⟩
        · omega
        · omega
        · omega
        · exact Or.inl ⟨Subtype.ext (by dsimp [w']; omega), Subtype.ext (by dsimp [t']; omega)⟩
        · omega
        · omega
        · omega
        · omega
        · omega
      · rintro (⟨rfl, rfl⟩ | ⟨ha1, ha2, hb1⟩)
        · refine ⟨⟨⟨by dsimp [w']; omega, by dsimp [w']; omega⟩,
            fun h' => by dsimp [t'] at h'; omega, ?_⟩, by dsimp [w', t']; omega⟩
          rw [buildMin3DMCDigraph_adj_iff hE0]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        · refine ⟨⟨⟨by omega, by omega⟩, fun h' => by omega, ?_⟩, by omega⟩
          rw [buildMin3DMCDigraph_adj_iff hE0]
          exact Or.inr (Or.inl ⟨ha1, ha2, hb1⟩)
    have hHb : HbOf (H.toDigraph.outArcs S1) = H.liftArcList (min3HbA m h) := by
      apply (min3HbArcs_card hE0 hS1_st.1 hS1_st.2).2.1
      constructor
      · ext p; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      · ext q; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
    exact ⟨hM, hHb⟩
  have hS2_SA : (Finset.univ.filter fun i : Fin m =>
      (⟨4 + i.1, mem_min3DMCDigraph_verts (by omega)⟩ : {v // v ∈ H.verts}) ∈ S2) =
      Finset.univ \ CA := by
    ext i
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Subtype.ext_iff, Finset.mem_sdiff]
    constructor
    · rintro (((((h' | h') | ⟨i', hi', h'⟩) | ⟨j', _, h'⟩) | h'))
      · dsimp [s'] at h'; omega
      · dsimp [u'] at h'; omega
      · have : i' = i := Fin.ext (by omega); exact this ▸ hi'
      · have := j'.2; omega
      · omega
    · intro hi; exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))
  have hS2_SB : (Finset.univ.filter fun j : Fin m =>
      (⟨4 + m + j.1, mem_min3DMCDigraph_verts (by omega)⟩ : {v // v ∈ H.verts}) ∈ S2) = CB := by
    ext j
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Subtype.ext_iff]
    constructor
    · rintro (((((h' | h') | ⟨i', _, h'⟩) | ⟨j', hj', h'⟩) | h'))
      · dsimp [s'] at h'; omega
      · dsimp [u'] at h'; omega
      · have := i'.2; omega
      · have : j' = j := Fin.ext (by omega); exact this ▸ hj'
      · omega
    · intro hj; exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
  have hS2_Hb : HbOf (H.toDigraph.outArcs S2) = H.liftArcList (min3HbB m h) := by
    apply (min3HbArcs_card hE0 hS2_st.1 hS2_st.2).2.2
    constructor
    · ext p
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    · ext q
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
  have hu2 : u' ∈ S2 := Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hw2 : w' ∉ S2 := by
    simp only [S2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
    rintro (((((h' | h') | ⟨i, _, h'⟩) | ⟨j, _, h'⟩) | h')) <;>
      (dsimp [s', u', w'] at h'; omega)
  have hS2_Main_card : (MainOf (H.toDigraph.outArcs S2)).card = m + 1 := by
    have hBipC := (min3MainArcs_decomp hE0 hdiag hS2_st.1 hS2_st.2).1
    rw [hS2_SA, hS2_SB] at hBipC
    have hcompl : Finset.univ \ (Finset.univ \ CA) = CA := by ext x; simp
    rw [hcompl] at hBipC
    have hCross0 : ((Finset.univ : Finset (Fin m × Fin m)).filter
        fun p => (p.1.1, p.2.1) ∈ E0 ∧ p.1 ∈ Finset.univ \ CA ∧ p.2 ∉ CB) = ∅ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.notMem_empty, iff_false]
      rintro ⟨hij, hi, hj⟩; exact (hcov i j hij).elim hi hj
    rw [hCross0, Finset.card_empty, add_zero, hsum] at hBipC
    have hUW_eq : ((MainOf (H.toDigraph.outArcs S2)).filter
        fun e => e.1.1 = 2 ∨ e.1.1 = 3 ∨ e.2.1 = 2 ∨ e.2.1 = 3) = {(u', w')} := by
      ext ⟨a, b⟩
      simp only [MainOf, Finset.mem_filter, Digraph.mem_outArcs, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨haS, hbS, hadj⟩, hlt⟩, h23⟩
        rw [buildMin3DMCDigraph_adj_iff hE0] at hadj
        rcases hadj with _ | _ | _ | ⟨_, hb2⟩ | ⟨ha2, hb3⟩ | ⟨ha3, _⟩ | ⟨_, _, hb2⟩ |
          ⟨ha3, _, _⟩ | _ | _ | _
        · omega
        · omega
        · omega
        · exact absurd ((show b = u' from Subtype.ext hb2) ▸ hu2) hbS
        · exact ⟨Subtype.ext ha2, Subtype.ext hb3⟩
        · exact absurd ((show a = w' from Subtype.ext ha3) ▸ haS) hw2
        · exact absurd ((show b = u' from Subtype.ext hb2) ▸ hu2) hbS
        · exact absurd ((show a = w' from Subtype.ext ha3) ▸ haS) hw2
        · omega
        · omega
        · omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨⟨hu2, hw2, ?_⟩, by dsimp [u', w']; omega⟩, Or.inl rfl⟩
        rw [buildMin3DMCDigraph_adj_iff hE0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hpartM : (MainOf (H.toDigraph.outArcs S2)).card =
        ((MainOf (H.toDigraph.outArcs S2)).filter
          fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3).card +
        ((MainOf (H.toDigraph.outArcs S2)).filter
          fun e => e.1.1 = 2 ∨ e.1.1 = 3 ∨ e.2.1 = 2 ∨ e.2.1 = 3).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro he
          by_cases hc : e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3
          · exact Or.inl ⟨he, hc⟩
          · exact Or.inr ⟨he, by omega⟩
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · rw [Finset.disjoint_left]; intro e h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
    rw [hpartM, hBipC, hUW_eq, Finset.card_singleton]
  have hmkMin : ∀ S : Finset {v // v ∈ H.verts}, s' ∈ S → t' ∉ S →
      (MainOf (H.toDigraph.outArcs S)).card = m + 1 →
      (HbOf (H.toDigraph.outArcs S)).card = h →
      IsMinSTCut H.toDigraph s' t' (H.toDigraph.outArcs S) := by
    intro S hsS htS hMc hHc
    rw [isMinSTCut_iff_card_eq, hlam]
    refine ⟨isSTCut_outArcs _ hsS htS, ?_⟩
    have hsp : (H.toDigraph.outArcs S).card =
        (MainOf (H.toDigraph.outArcs S)).card + (HbOf (H.toDigraph.outArcs S)).card :=
      buildMin3DMC_card_split _
    omega
  let M0 : MinCut H.toDigraph s' t' := ⟨H.toDigraph.outArcs S0,
    hmkMin S0 hS0_st.1 hS0_st.2 (by rw [hS0_out.1]; exact buildMin3DMC_type1_card)
      (by rw [hS0_out.2]; exact card_liftArcList_min3HbA m h E0)⟩
  let M1 : MinCut H.toDigraph s' t' := ⟨H.toDigraph.outArcs S1,
    hmkMin S1 hS1_st.1 hS1_st.2 (by rw [hS1_out.1]; exact buildMin3DMC_type2_card)
      (by rw [hS1_out.2]; exact card_liftArcList_min3HbA m h E0)⟩
  let M2 : MinCut H.toDigraph s' t' := ⟨H.toDigraph.outArcs S2,
    hmkMin S2 hS2_st.1 hS2_st.2 hS2_Main_card
      (by rw [hS2_Hb]; exact card_liftArcList_min3HbB m h E0)⟩
  have h01 : (M0.edges ∩ M1.edges).card ≤ h := by
    have hsp : (M0.edges ∩ M1.edges).card =
        (MainOf M0.edges ∩ MainOf M1.edges).card + (HbOf M0.edges ∩ HbOf M1.edges).card :=
      buildMin3DMC_inter_split M0.edges M1.edges
    have hM01 : MainOf M0.edges ∩ MainOf M1.edges = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp
        (by change Disjoint (MainOf (H.toDigraph.outArcs S0)) (MainOf (H.toDigraph.outArcs S1))
            rw [hS0_out.1, hS1_out.1]; exact buildMin3DMC_type12_disj)
    have hH01 : (HbOf M0.edges ∩ HbOf M1.edges).card = h := by
      change (HbOf (H.toDigraph.outArcs S0) ∩ HbOf (H.toDigraph.outArcs S1)).card = h
      rw [hS0_out.2, hS1_out.2, Finset.inter_self]; exact card_liftArcList_min3HbA m h E0
    rw [hsp, hM01, Finset.card_empty, zero_add, hH01]
  have h02 : (M0.edges ∩ M2.edges).card ≤ h := by
    have hsp : (M0.edges ∩ M2.edges).card =
        (MainOf M0.edges ∩ MainOf M2.edges).card + (HbOf M0.edges ∩ HbOf M2.edges).card :=
      buildMin3DMC_inter_split M0.edges M2.edges
    have hH02 : (HbOf M0.edges ∩ HbOf M2.edges).card = 0 := by
      change (HbOf (H.toDigraph.outArcs S0) ∩ HbOf (H.toDigraph.outArcs S2)).card = 0
      rw [hS0_out.2, hS2_Hb, Finset.disjoint_iff_inter_eq_empty.mp buildMin3DMC_hb_disj,
        Finset.card_empty]
    have hsu_not : (s', u') ∉ MainOf M2.edges := fun hmem =>
      (Digraph.mem_outArcs.mp (Finset.mem_filter.mp hmem).1).2.1 hu2
    have hM02_sub : MainOf M0.edges ∩ MainOf M2.edges ⊆
        H.liftArcList (min3EA m) ∩ ((MainOf (H.toDigraph.outArcs S2)).filter
          fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3) := by
      intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
      change e ∈ MainOf (H.toDigraph.outArcs S0) at h1
      rw [hS0_out.1, Finset.mem_insert] at h1
      rcases h1 with rfl | hEA
      · exact absurd h2 hsu_not
      · refine Finset.mem_inter.mpr ⟨hEA, Finset.mem_filter.mpr ⟨h2, ?_⟩⟩
        rw [STDigraph.mem_liftArcList, mem_min3EA_iff] at hEA; omega
    have hEA_int := (min3MainArcs_decomp hE0 hdiag hS2_st.1 hS2_st.2).2.2.2.1
    rw [hS2_SA] at hEA_int
    have hcompl : Finset.univ \ (Finset.univ \ CA) = CA := by ext x; simp
    rw [hcompl] at hEA_int
    have hle := (Finset.card_le_card hM02_sub).trans_eq hEA_int
    have hCA_h : CA.card = h := by omega
    omega
  have h12 : (M1.edges ∩ M2.edges).card ≤ h := by
    have hsp : (M1.edges ∩ M2.edges).card =
        (MainOf M1.edges ∩ MainOf M2.edges).card + (HbOf M1.edges ∩ HbOf M2.edges).card :=
      buildMin3DMC_inter_split M1.edges M2.edges
    have hH12 : (HbOf M1.edges ∩ HbOf M2.edges).card = 0 := by
      change (HbOf (H.toDigraph.outArcs S1) ∩ HbOf (H.toDigraph.outArcs S2)).card = 0
      rw [hS1_out.2, hS2_Hb, Finset.disjoint_iff_inter_eq_empty.mp buildMin3DMC_hb_disj,
        Finset.card_empty]
    have hwt_not : (w', t') ∉ MainOf M2.edges := fun hmem =>
      hw2 (Digraph.mem_outArcs.mp (Finset.mem_filter.mp hmem).1).1
    have hM12_sub : MainOf M1.edges ∩ MainOf M2.edges ⊆
        H.liftArcList (min3EB m) ∩ ((MainOf (H.toDigraph.outArcs S2)).filter
          fun e => e.1.1 ≠ 2 ∧ e.1.1 ≠ 3 ∧ e.2.1 ≠ 2 ∧ e.2.1 ≠ 3) := by
      intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
      change e ∈ MainOf (H.toDigraph.outArcs S1) at h1
      rw [hS1_out.1, Finset.mem_insert] at h1
      rcases h1 with rfl | hEB
      · exact absurd h2 hwt_not
      · refine Finset.mem_inter.mpr ⟨hEB, Finset.mem_filter.mpr ⟨h2, ?_⟩⟩
        rw [STDigraph.mem_liftArcList, mem_min3EB_iff] at hEB; omega
    have hEB_int := (min3MainArcs_decomp hE0 hdiag hS2_st.1 hS2_st.2).2.2.2.2
    rw [hS2_SB] at hEB_int
    have hle := (Finset.card_le_card hM12_sub).trans_eq hEB_int
    have hCB_h : CB.card = h := by omega
    omega
  refine ⟨![M0, M1, M2], dMinHat_le_iff.mpr fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd hij (by decide)
  · exact h01
  · exact h02
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h12
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

/-- Exact mathematical equivalence of Theorem 5.4 on `buildMin3DMC (2 * h) h E0` (`h ≥ 2`) for any
diagonal-matched normalized edge list `E0 ⊆ [0, 2 * h)^2`. -/
theorem buildMin3DMC_mem_iff {h : ℕ} {E0 : List (ℕ × ℕ)} (hh : 2 ≤ h)
    (hE0 : ∀ e ∈ E0, e.1 < 2 * h ∧ e.2 < 2 * h) (hdiag : ∀ i < 2 * h, (i, i) ∈ E0) :
    buildMin3DMC (2 * h) h E0 ∈ Min3DMC ↔
      ∃ (CA CB : Finset (Fin (2 * h))),
        (∀ i j : Fin (2 * h), (i.1, j.1) ∈ E0 → i ∈ CA ∨ j ∈ CB) ∧
        CA.card + CB.card = 2 * h ∧ CA.card = CB.card :=
  ⟨buildMin3DMC_converse hh hE0 hdiag, fun ⟨CA, CB, hcov, hsum, hbal⟩ =>
    buildMin3DMC_forward hh hE0 hdiag CA CB hcov hsum hbal⟩

/-! ### Fixed YES / NO Instances and Polynomial-Time Reductions (Theorem 5.4 & Theorem 1.3) -/

/-- Fixed YES instance of `Min3DMC`: 3-edge directed path `0 → 1 → 2 → 3` with `ℓ = 1`
(three pairwise disjoint minimum cuts of size `1`, giving `d̂_min = 0 ≤ 1`). -/
private def yesMin3DMC : Min3DMCInstance :=
  ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)], 0, 3⟩, 1⟩

/-- Fixed NO instance of `Min3DMC`: 4-vertex digraph with two paths `0 → 2 → 1`, `0 → 3 → 1` and
symmetric cross-arcs `(2, 3), (3, 2)` (`minCutSize = 2`, only two distinct minimum cuts
`{(0, 2), (0, 3)}` and `{(2, 1), (3, 1)}`, so any triple repeats a cut and has `d̂_min = 2 > 1`). -/
private def noMin3DMC : Min3DMCInstance :=
  ⟨⟨[0, 1, 2, 3], [(0, 2), (0, 3), (2, 1), (3, 1), (2, 3), (3, 2)], 0, 1⟩, 1⟩

private theorem yesMin3DMC_mem : yesMin3DMC ∈ Min3DMC := by
  classical
  rw [mem_Min3DMC]
  dsimp only [yesMin3DMC]
  let D : STDigraph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)], 0, 3⟩
  have hs : D.s ∈ D.verts := by decide
  have ht : D.t ∈ D.verts := by decide
  let v0 : {v // v ∈ D.verts} := ⟨0, by decide⟩
  let v1 : {v // v ∈ D.verts} := ⟨1, by decide⟩
  let v2 : {v // v ∈ D.verts} := ⟨2, by decide⟩
  let v3 : {v // v ∈ D.verts} := ⟨3, by decide⟩
  have hpath : D.toDigraph.IsDipath v0 v3 [v0, v1, v2, v3] := by
    refine ⟨by decide, rfl, rfl, ?_⟩
    refine List.isChain_cons_cons.mpr ⟨by decide, List.isChain_cons_cons.mpr ⟨by decide,
      List.isChain_cons_cons.mpr ⟨by decide, List.isChain_singleton _⟩⟩⟩
  have hlb : ∀ Y, IsSTCut D.toDigraph v0 v3 Y → 1 ≤ Y.card := by
    intro Y hY
    obtain ⟨e, _, heY⟩ := (isSTCut_iff.mp hY).2 [v0, v1, v2, v3] hpath
    exact Finset.card_pos.mpr ⟨e, heY⟩
  have hout0 : D.toDigraph.outArcs {v0} = {(v0, v1)} := by decide
  have hout1 : D.toDigraph.outArcs {v0, v1} = {(v1, v2)} := by decide
  have hout2 : D.toDigraph.outArcs {v0, v1, v2} = {(v2, v3)} := by decide
  let C0 : MinCut D.toDigraph v0 v3 := ⟨{(v0, v1)}, isMinSTCut_iff.mpr
    ⟨hout0 ▸ isSTCut_outArcs _ (by decide) (by decide),
      fun Y hY => by rw [Finset.card_singleton]; exact hlb Y hY⟩⟩
  let C1 : MinCut D.toDigraph v0 v3 := ⟨{(v1, v2)}, isMinSTCut_iff.mpr
    ⟨hout1 ▸ isSTCut_outArcs _ (by decide) (by decide),
      fun Y hY => by rw [Finset.card_singleton]; exact hlb Y hY⟩⟩
  let C2 : MinCut D.toDigraph v0 v3 := ⟨{(v2, v3)}, isMinSTCut_iff.mpr
    ⟨hout2 ▸ isSTCut_outArcs _ (by decide) (by decide),
      fun Y hY => by rw [Finset.card_singleton]; exact hlb Y hY⟩⟩
  refine ⟨by decide, hs, ht, by decide, ![C0, C1, C2], dMinHat_le_iff.mpr fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | (dsimp [C0, C1, C2]; decide)

private theorem noMin3DMC_not_mem : noMin3DMC ∉ Min3DMC := by
  classical
  dsimp only [noMin3DMC]
  rw [mem_Min3DMC]
  dsimp only
  rintro ⟨_, hs, ht, _, C, hhat⟩
  let D : STDigraph := ⟨[0, 1, 2, 3], [(0, 2), (0, 3), (2, 1), (3, 1), (2, 3), (3, 2)], 0, 1⟩
  let v0 : {v // v ∈ D.verts} := ⟨0, by decide⟩
  let v1 : {v // v ∈ D.verts} := ⟨1, by decide⟩
  let v2 : {v // v ∈ D.verts} := ⟨2, by decide⟩
  let v3 : {v // v ∈ D.verts} := ⟨3, by decide⟩
  have hS_cases : ∀ S : Finset {v // v ∈ D.verts}, v0 ∈ S → v1 ∉ S →
      S = {v0} ∨ S = {v0, v2} ∨ S = {v0, v3} ∨ S = {v0, v2, v3} := by
    intro S h0 h1
    by_cases h2 : v2 ∈ S <;> by_cases h3 : v3 ∈ S
    · right; right; right; ext x; rcases x with ⟨n, hn⟩
      simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> simp_all [v0, v1, v2, v3]
    · right; left; ext x; rcases x with ⟨n, hn⟩
      simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> simp_all [v0, v1, v2, v3]
    · right; right; left; ext x; rcases x with ⟨n, hn⟩
      simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> simp_all [v0, v1, v2, v3]
    · left; ext x; rcases x with ⟨n, hn⟩
      simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> simp_all [v0, v1, v2, v3]
  have hc0 : (D.toDigraph.outArcs {v0}).card = 2 := by decide
  have hc2 : (D.toDigraph.outArcs {v0, v2}).card = 3 := by decide
  have hc3 : (D.toDigraph.outArcs {v0, v3}).card = 3 := by decide
  have hc23 : (D.toDigraph.outArcs {v0, v2, v3}).card = 2 := by decide
  have hlb : ∀ Y, IsSTCut D.toDigraph v0 v1 Y → 2 ≤ Y.card := by
    intro Y hY
    have hsub := Finset.card_le_card (outArcs_reachSet_subset D.toDigraph v0 Y)
    rcases hS_cases _ (self_mem_reachSet _ _ _) (not_mem_reachSet_of_isSTCut hY) with
      h | h | h | h <;> rw [h] at hsub <;> omega
  have hlam : minCutSize D.toDigraph v0 v1 = 2 := by
    have hmin : IsMinSTCut D.toDigraph v0 v1 (D.toDigraph.outArcs {v0}) :=
      isMinSTCut_iff.mpr ⟨isSTCut_outArcs _ (by decide) (by decide),
        fun Y hY => hc0.le.trans (hlb Y hY)⟩
    exact hmin.card_eq_minCutSize.symm.trans hc0
  have htwo : ∀ i : Fin 3,
      (C i).edges = D.toDigraph.outArcs {v0} ∨ (C i).edges = D.toDigraph.outArcs {v0, v2, v3} := by
    intro i
    have hCeq := outArcs_reachSet_eq (C i).isMin
    have hcard : (D.toDigraph.outArcs (reachSet D.toDigraph (C i).edges v0)).card = 2 := by
      rw [hCeq, (C i).isMin.card_eq_minCutSize, hlam]
    rcases hS_cases _ (self_mem_reachSet _ _ _) (not_mem_reachSet_of_isSTCut (C i).isMin.isSTCut)
      with h | h | h | h
    · left; rw [← hCeq, h]
    · rw [h, hc2] at hcard; omega
    · rw [h, hc3] at hcard; omega
    · right; rw [← hCeq, h]
  have hcontra : ∀ i j : Fin 3, i < j → (C i).edges = (C j).edges → False := by
    intro i j hij heq
    have hle := dMinHat_le_iff.mp hhat i j hij
    rw [heq, Finset.inter_self, (C j).isMin.card_eq_minCutSize, hlam] at hle
    omega
  rcases htwo 0 with h0 | h0 <;> rcases htwo 1 with h1 | h1 <;> rcases htwo 2 with h2 | h2
  · exact hcontra 0 1 (by decide) (h0.trans h1.symm)
  · exact hcontra 0 1 (by decide) (h0.trans h1.symm)
  · exact hcontra 0 2 (by decide) (h0.trans h2.symm)
  · exact hcontra 1 2 (by decide) (h1.trans h2.symm)
  · exact hcontra 1 2 (by decide) (h1.trans h2.symm)
  · exact hcontra 0 2 (by decide) (h0.trans h2.symm)
  · exact hcontra 0 1 (by decide) (h0.trans h1.symm)
  · exact hcontra 0 1 (by decide) (h0.trans h1.symm)

/-- Polynomial-time reduction from `CanonicalMatchedBalancedMinVCMB` to `Min3DMC` (Theorem 5.4,
`main.tex:1141`). Handles `m = 0` and `m = 2` (`h = 1`) directly in polynomial time and uses the
`H(2 * h, h, E0)` gadget for all `h ≥ 2`. -/
def balancedToMin3DMC (G : BipartiteGraph) : Min3DMCInstance :=
  let mA := (distinctList G.leftVerts).length
  let mB := (distinctList G.rightVerts).length
  let E0 := normBipartiteEdges G
  let h := halfUnary mA
  if mA != mB then noMin3DMC
  else if !hasDiagEdges mA E0 then noMin3DMC
  else if 2 * h != mA then noMin3DMC
  else if mA == 0 then yesMin3DMC
  else if mA == 2 then
    if decide ((0, 1) ∈ E0) && decide ((1, 0) ∈ E0) then noMin3DMC else yesMin3DMC
  else buildMin3DMC mA h E0

theorem balancedToMin3DMC_mem_iff (G : BipartiteGraph) :
    G ∈ CanonicalMatchedBalancedMinVCMB ↔ balancedToMin3DMC G ∈ Min3DMC := by
  unfold balancedToMin3DMC
  dsimp only
  set mA := (distinctList G.leftVerts).length
  set mB := (distinctList G.rightVerts).length
  set E0 := normBipartiteEdges G
  set h := halfUnary mA
  have hh_eq : h = mA / 2 := halfUnary_eq mA
  by_cases hAB : mA ≠ mB
  · have hne : (mA != mB) = true := bne_iff_ne.mpr hAB
    simp only [hne, ↓reduceIte, noMin3DMC_not_mem, iff_false]
    rintro ⟨heq, _⟩; exact hAB heq
  · push Not at hAB
    simp only [hAB, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hdiag : ∀ i < mB, (i, i) ∈ E0
    · have hdT : hasDiagEdges mB E0 = true := (hasDiagEdges_eq_true_iff mB E0).mpr hdiag
      simp only [hdT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases heven : 2 * h ≠ mB
      · have hne : (2 * h != mB) = true := bne_iff_ne.mpr heven
        simp only [hne, ↓reduceIte, noMin3DMC_not_mem, iff_false]
        rintro ⟨_, _, hmG, CA, CB, hmin, hbal⟩
        obtain ⟨_, hcard⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hmG).mp hmin
        rw [← length_distinctList G.leftVerts] at hcard
        have hmA_def : mA = (distinctList G.leftVerts).length := rfl
        omega
      · push Not at heven
        simp only [heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hdiagA : ∀ i < (distinctList G.leftVerts).length,
            (i, i) ∈ normBipartiteEdges G := fun i hi => hdiag i (hAB ▸ hi)
        by_cases hm0 : mB = 0
        · simp only [hm0, beq_self_eq_true, ↓reduceIte, yesMin3DMC_mem, iff_true]
          refine ⟨hAB, hdiagA, ?_⟩
          rw [canonicalBalanced_iff_fin hAB hdiagA]
          exact ⟨∅, ∅, fun i => absurd i.2 (by intro hi; change i.1 < mA at hi; omega),
            by rw [Finset.card_empty, add_zero]; change 0 = mA; omega, rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr hm0, Bool.false_eq_true, ↓reduceIte]
          by_cases hm2 : mB = 2
          · simp only [hm2, beq_self_eq_true, ↓reduceIte]
            have hmA2 : (distinctList G.leftVerts).length = 2 := by change mA = 2; omega
            have hmem_iff : G ∈ CanonicalMatchedBalancedMinVCMB ↔
                ¬((0, 1) ∈ E0 ∧ (1, 0) ∈ E0) := by
              let e := finCongr hmA2
              constructor
              · rintro ⟨_, _, hbalG⟩ ⟨h01, h10⟩
                rw [canonicalBalanced_iff_fin hAB hdiagA] at hbalG
                obtain ⟨CA, CB, hcov, hsum, hbal⟩ := hbalG
                let CA2 : Finset (Fin 2) := CA.map e.toEmbedding
                let CB2 : Finset (Fin 2) := CB.map e.toEmbedding
                have hCA1 : CA2.card = 1 := by simp [CA2]; omega
                have hCB1 : CB2.card = 1 := by simp [CB2]; omega
                obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hCA1
                obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hCB1
                have hcov2 : ∀ i j : Fin 2, (i.1, j.1) ∈ E0 → i ∈ CA2 ∨ j ∈ CB2 := by
                  intro i j hij
                  rcases hcov (e.symm i) (e.symm j) (by simpa [e] using hij) with h1 | h2
                  · exact Or.inl (Finset.mem_map.mpr ⟨e.symm i, h1, by simp⟩)
                  · exact Or.inr (Finset.mem_map.mpr ⟨e.symm j, h2, by simp⟩)
                have h00 : (0, 0) ∈ E0 := hdiag 0 (by omega)
                have h11 : (1, 1) ∈ E0 := hdiag 1 (by omega)
                rw [ha, hb] at hcov2
                fin_cases a <;> fin_cases b
                · have := hcov2 1 1 h11; simp at this
                · have := hcov2 1 0 h10; simp at this
                · have := hcov2 0 1 h01; simp at this
                · have := hcov2 0 0 h00; simp at this
              · intro hnot
                refine ⟨hAB, hdiagA, (canonicalBalanced_iff_fin hAB hdiagA).mpr ?_⟩
                by_cases h01 : (0, 1) ∈ E0
                · have h10 : (1, 0) ∉ E0 := fun h' => hnot ⟨h01, h'⟩
                  refine ⟨{e.symm 0}, {e.symm 1}, fun i j hij => ?_, by simp [hmA2], by simp⟩
                  have hi_lt : i.1 < 2 := hmA2 ▸ i.2
                  have hj_lt : j.1 < 2 := hmA2 ▸ j.2
                  by_cases h0i : i.1 = 0
                  · exact Or.inl (Finset.mem_singleton.mpr (e.injective (Fin.ext (by
                      change i.1 = 0; omega))))
                  · by_cases h1j : j.1 = 1
                    · exact Or.inr (Finset.mem_singleton.mpr (e.injective (Fin.ext (by
                        change j.1 = 1; omega))))
                    · exfalso
                      have hi1 : i.1 = 1 := by omega
                      have hj0 : j.1 = 0 := by omega
                      exact h10 (hi1 ▸ hj0 ▸ hij)
                · refine ⟨{e.symm 1}, {e.symm 0}, fun i j hij => ?_, by simp [hmA2], by simp⟩
                  have hi_lt : i.1 < 2 := hmA2 ▸ i.2
                  have hj_lt : j.1 < 2 := hmA2 ▸ j.2
                  by_cases h1i : i.1 = 1
                  · exact Or.inl (Finset.mem_singleton.mpr (e.injective (Fin.ext (by
                      change i.1 = 1; omega))))
                  · by_cases h0j : j.1 = 0
                    · exact Or.inr (Finset.mem_singleton.mpr (e.injective (Fin.ext (by
                        change j.1 = 0; omega))))
                    · exfalso
                      have hi0 : i.1 = 0 := by omega
                      have hj1 : j.1 = 1 := by omega
                      exact h01 (hi0 ▸ hj1 ▸ hij)
            rw [hmem_iff]
            by_cases hboth : (0, 1) ∈ E0 ∧ (1, 0) ∈ E0
            · simp [hboth.1, hboth.2, noMin3DMC_not_mem]
            · have hf : (decide ((0, 1) ∈ E0) && decide ((1, 0) ∈ E0)) = false := by
                cases h1 : decide ((0, 1) ∈ E0) <;> cases h2 : decide ((1, 0) ∈ E0) <;> simp_all
              simp [hf, hboth, yesMin3DMC_mem]
          · simp only [beq_eq_false_iff_ne.mpr hm2, Bool.false_eq_true, ↓reduceIte]
            have hh2 : 2 ≤ h := by omega
            have hmA_eq : mA = 2 * h := by omega
            have hE0_lt : ∀ e ∈ E0, e.1 < 2 * h ∧ e.2 < 2 * h := by
              intro e he; obtain ⟨h1, h2, _⟩ := mem_normBipartiteEdges.mp he
              have hmA_def : mA = (distinctList G.leftVerts).length := rfl
              have hmB_def : mB = (distinctList G.rightVerts).length := rfl
              omega
            have hdiag2 : ∀ i < 2 * h, (i, i) ∈ E0 := fun i hi => hdiag i (by omega)
            rw [show mB = 2 * h from heven.symm, buildMin3DMC_mem_iff hh2 hE0_lt hdiag2]
            rw [mem_CanonicalMatchedBalancedMinVCMB]
            rw [canonicalBalanced_iff_fin hAB hdiagA]
            have heq_len : (distinctList G.leftVerts).length = 2 * h := hmA_eq
            refine ⟨fun ⟨_, _, CA, CB, hcov, hsum, hbal⟩ => ?_,
              fun ⟨CA, CB, hcov, hsum, hbal⟩ => ?_⟩
            · let e := finCongr heq_len
              refine ⟨CA.map e.toEmbedding, CB.map e.toEmbedding, fun i j hij => ?_, ?_, ?_⟩
              · rcases hcov (e.symm i) (e.symm j) (by simpa [e] using hij) with h1 | h2
                · exact Or.inl (Finset.mem_map.mpr ⟨e.symm i, h1, by simp⟩)
                · exact Or.inr (Finset.mem_map.mpr ⟨e.symm j, h2, by simp⟩)
              · rw [Finset.card_map, Finset.card_map, hsum, heq_len]
              · rw [Finset.card_map, Finset.card_map, hbal]
            · refine ⟨hAB, hdiagA, ?_⟩
              let e := finCongr heq_len.symm
              refine ⟨CA.map e.toEmbedding, CB.map e.toEmbedding, fun i j hij => ?_, ?_, ?_⟩
              · rcases hcov (e.symm i) (e.symm j) (by simpa [e] using hij) with h1 | h2
                · exact Or.inl (Finset.mem_map.mpr ⟨e.symm i, h1, by simp⟩)
                · exact Or.inr (Finset.mem_map.mpr ⟨e.symm j, h2, by simp⟩)
              · rw [Finset.card_map, Finset.card_map, hsum, heq_len]
              · rw [Finset.card_map, Finset.card_map, hbal]
    · have hdF : hasDiagEdges mB E0 = false := by
        cases hc : hasDiagEdges mB E0 with
        | false => rfl
        | true => exact absurd ((hasDiagEdges_eq_true_iff mB E0).mp hc) hdiag
      simp only [hdF, Bool.not_false, ↓reduceIte, noMin3DMC_not_mem, iff_false]
      rintro ⟨_, hd, _⟩
      exact hdiag fun i hi => hd i (by change i < mA; omega)

/-! ### Polynomial-Time Computability of `balancedToMin3DMC` and `min3ToMinK` -/

private theorem computableInPolyTime_constLeftRange (c : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.2).map fun i => (c, p.1 + i))
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  let encP := encPair encUnary encUnary
  let encZ := encPair encP encUnary
  have hb : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ => z.1.1) encZ encUnary := by fun_prop
  have hi : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ => z.2) encZ encUnary := by fun_prop
  have hstep : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ => (c, z.1.1 + z.2))
      encZ (encPair encNat encNat) := by
    have h := (const (encOut := encNat) c).prod (unary_to_binary.comp (unary_add' hb hi))
    convert h using 1; rfl
  have hrng : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.2) encP (encList encUnary) := by
    fun_prop
  have h := mapWithInput (encA := encUnary) (encB := encPair encNat encNat)
    (f := fun p i => (c, p.1 + i)) hrng hstep
  convert h using 1

private theorem computableInPolyTime_constRightRange (c : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.2).map fun i => (p.1 + i, c))
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  -- Swap each pair produced by `constLeftRange c` via `map`.
  have hswap : ComputableInPolyTime (fun l : List (ℕ × ℕ) => l.map fun e => (e.2, e.1))
      (encList (encPair encNat encNat)) (encList (encPair encNat encNat)) := by
    let encZ := encPair (encList (encPair encNat encNat)) (encPair encNat encNat)
    have he1 : ComputableInPolyTime (fun z : List (ℕ × ℕ) × (ℕ × ℕ) => z.2.1) encZ encNat := by
      fun_prop
    have he2 : ComputableInPolyTime (fun z : List (ℕ × ℕ) × (ℕ × ℕ) => z.2.2) encZ encNat := by
      fun_prop
    have hstep : ComputableInPolyTime (fun z : List (ℕ × ℕ) × (ℕ × ℕ) => (z.2.2, z.2.1))
        encZ (encPair encNat encNat) := by
      have h := he2.prod he1; convert h using 1
    have h := mapWithInput (encA := encPair encNat encNat) (encB := encPair encNat encNat)
      (f := fun _ e => (e.2, e.1))
      (id' (encIn := encList (encPair encNat encNat))) hstep
    convert h using 1
  have h := hswap.comp (computableInPolyTime_constLeftRange c)
  convert h using 1
  funext p; simp only [Function.comp_def, List.map_map, Function.comp]

private theorem computableInPolyTime_min3EA :
    ComputableInPolyTime min3EA encUnary (encList (encPair encNat encNat)) := by
  have h := (computableInPolyTime_constLeftRange 0).comp
    ((const (encOut := encUnary) (4 : ℕ)).prod (id' (encIn := encUnary)))
  convert h using 1; rfl

private theorem computableInPolyTime_min3EB :
    ComputableInPolyTime min3EB encUnary (encList (encPair encNat encNat)) := by
  have h := (computableInPolyTime_constRightRange 1).comp
    ((unary_add' (const 4) (id' (encIn := encUnary))).prod (id' (encIn := encUnary)))
  convert h using 1; rfl

private theorem computableInPolyTime_min3AU :
    ComputableInPolyTime min3AU encUnary (encList (encPair encNat encNat)) := by
  have h := (computableInPolyTime_constRightRange 2).comp
    ((const (encOut := encUnary) (4 : ℕ)).prod (id' (encIn := encUnary)))
  convert h using 1; rfl

private theorem computableInPolyTime_min3WB :
    ComputableInPolyTime min3WB encUnary (encList (encPair encNat encNat)) := by
  have h := (computableInPolyTime_constLeftRange 3).comp
    ((unary_add' (const 4) (id' (encIn := encUnary))).prod (id' (encIn := encUnary)))
  convert h using 1; rfl

private theorem computableInPolyTime_min3HbA :
    ComputableInPolyTime (fun p : ℕ × ℕ => min3HbA p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have hh : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have h := (computableInPolyTime_constLeftRange 0).comp
    ((unary_add' (const 4) (unary_mul' (const 2) hm)).prod hh)
  convert h using 1; rfl

private theorem computableInPolyTime_min3HbB :
    ComputableInPolyTime (fun p : ℕ × ℕ => min3HbB p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have hh : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have hbase : ComputableInPolyTime (fun p : ℕ × ℕ => 4 + 2 * p.1 + p.2)
      (encPair encUnary encUnary) encUnary := by
    have h1 := unary_add' (unary_add' (const 4) (unary_mul' (const 2) hm)) hh
    convert h1 using 1
  have h := (computableInPolyTime_constRightRange 1).comp (hbase.prod hh)
  convert h using 1; rfl

private theorem computableInPolyTime_min3Mid :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => min3Mid p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary)))
      (encList (encPair encNat encNat)) := by
  let encP := encPair encUnary (encList (encPair encUnary encUnary))
  let encZ := encPair encP (encPair encUnary encUnary)
  have hm : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.1.1)
      encZ encUnary := by fun_prop
  have he1 : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.2.1)
      encZ encUnary := by fun_prop
  have he2 : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.2.2)
      encZ encUnary := by fun_prop
  have hstep : ComputableInPolyTime
      (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => (4 + z.2.1, 4 + z.1.1 + z.2.2))
      encZ (encPair encNat encNat) := by
    have h := (unary_to_binary.comp (unary_add' (const 4) he1)).prod
      (unary_to_binary.comp (unary_add' (unary_add' (const 4) hm) he2))
    convert h using 1; rfl
  have h := mapWithInput (encA := encPair encUnary encUnary) (encB := encPair encNat encNat)
    (f := fun p e => (4 + e.1, 4 + p.1 + e.2))
    (by fun_prop : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2) encP
      (encList (encPair encUnary encUnary))) hstep
  convert h using 1; rfl

private theorem computableInPolyTime_min3HbMid :
    ComputableInPolyTime (fun p : ℕ × ℕ => min3HbMid p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  -- Step 1: build the `h × h` coordinate grid `[(p, q) | p < h, q < h]` in unary.
  have hgrid : ComputableInPolyTime
      (fun h : ℕ => (List.range h).flatMap fun p => (List.range h).map fun q => (p, q))
      encUnary (encList (encPair encUnary encUnary)) := by
    let encZ := encPair encUnary encUnary
    have hinner : ComputableInPolyTime
        (fun z : ℕ × ℕ => (List.range z.1).map fun q => (z.2, q))
        encZ (encList (encPair encUnary encUnary)) := by
      let encW := encPair encZ encUnary
      have hp : ComputableInPolyTime (fun w : (ℕ × ℕ) × ℕ => w.1.2) encW encUnary := by fun_prop
      have hq : ComputableInPolyTime (fun w : (ℕ × ℕ) × ℕ => w.2) encW encUnary := by fun_prop
      have hstep : ComputableInPolyTime (fun w : (ℕ × ℕ) × ℕ => (w.1.2, w.2))
          encW (encPair encUnary encUnary) := by
        have h := hp.prod hq; convert h using 1
      have hrng : ComputableInPolyTime (fun z : ℕ × ℕ => List.range z.1)
          encZ (encList encUnary) := by fun_prop
      have h := mapWithInput (encA := encUnary) (encB := encPair encUnary encUnary)
        (f := fun z q => (z.2, q)) hrng hstep
      convert h using 1
    have h := flatMapWithInput (encA := encUnary) (encB := encPair encUnary encUnary)
      (f := fun h p => (List.range h).map fun q => (p, q))
      (by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary)) hinner
    convert h using 1
  -- Step 2: flat unary shift on first coordinate, then flat unary-to-binary shift on second.
  have hshift1 : ComputableInPolyTime
      (fun z : ℕ × List (ℕ × ℕ) => z.2.map fun e => (z.1 + e.1, e.2))
      (encPair encUnary (encList (encPair encUnary encUnary)))
      (encList (encPair encUnary encUnary)) := by
    let encP := encPair encUnary (encList (encPair encUnary encUnary))
    let encZ := encPair encP (encPair encUnary encUnary)
    have hb : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.1.1)
        encZ encUnary := by fun_prop
    have he1 : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.2.1)
        encZ encUnary := by fun_prop
    have he2 : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.2.2)
        encZ encUnary := by fun_prop
    have hstep : ComputableInPolyTime
        (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => (z.1.1 + z.2.1, z.2.2))
        encZ (encPair encUnary encUnary) := by
      have h := (unary_add' hb he1).prod he2; convert h using 1
    have h := mapWithInput (encA := encPair encUnary encUnary) (encB := encPair encUnary encUnary)
      (f := fun z e => (z.1 + e.1, e.2))
      (by fun_prop : ComputableInPolyTime (fun z : ℕ × List (ℕ × ℕ) => z.2) encP
        (encList (encPair encUnary encUnary))) hstep
    convert h using 1
  have hshift2 : ComputableInPolyTime
      (fun z : ℕ × List (ℕ × ℕ) => z.2.map fun e => (e.1, z.1 + e.2))
      (encPair encUnary (encList (encPair encUnary encUnary)))
      (encList (encPair encNat encNat)) := by
    let encP := encPair encUnary (encList (encPair encUnary encUnary))
    let encZ := encPair encP (encPair encUnary encUnary)
    have hb : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.1.1)
        encZ encUnary := by fun_prop
    have he1 : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.2.1)
        encZ encUnary := by fun_prop
    have he2 : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => z.2.2)
        encZ encUnary := by fun_prop
    have hstep : ComputableInPolyTime
        (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => (z.2.1, z.1.1 + z.2.2))
        encZ (encPair encNat encNat) := by
      have h := (unary_to_binary.comp he1).prod (unary_to_binary.comp (unary_add' hb he2))
      convert h using 1; rfl
    have h := mapWithInput (encA := encPair encUnary encUnary) (encB := encPair encNat encNat)
      (f := fun z e => (e.1, z.1 + e.2))
      (by fun_prop : ComputableInPolyTime (fun z : ℕ × List (ℕ × ℕ) => z.2) encP
        (encList (encPair encUnary encUnary))) hstep
    convert h using 1
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have hh : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have hbaseA : ComputableInPolyTime (fun p : ℕ × ℕ => 4 + 2 * p.1)
      (encPair encUnary encUnary) encUnary := by
    have h1 := unary_add' (const 4) (unary_mul' (const 2) hm); convert h1 using 1
  have hbaseB : ComputableInPolyTime (fun p : ℕ × ℕ => 4 + 2 * p.1 + p.2)
      (encPair encUnary encUnary) encUnary := by
    have h1 := unary_add' hbaseA hh; convert h1 using 1
  have h1 := hshift1.comp (hbaseA.prod (hgrid.comp hh))
  have h := hshift2.comp (hbaseB.prod h1)
  convert h using 1
  funext p
  exact min3HbMid_eq_shifted_grid p.1 p.2

private theorem computableInPolyTime_buildMin3DMC :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => buildMin3DMC p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary)))
      encMin3DMCInstance := by
  let encP := encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary))
  let encL := encList (encPair encNat encNat)
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.1.1) encP encUnary := by
    fun_prop
  have hh : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.1.2) encP encUnary := by
    fun_prop
  have hmh : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.1)
      encP (encPair encUnary encUnary) := by fun_prop
  have hE : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.2)
      encP (encList (encPair encUnary encUnary)) := by fun_prop
  have hverts := computableInPolyTime_rangeNat.comp
    (unary_add' (unary_add' (const 4) (unary_mul' (const 2) hm)) (unary_mul' (const 2) hh))
  have app {f g : ((ℕ × ℕ) × List (ℕ × ℕ)) → List (ℕ × ℕ)}
      (hf : ComputableInPolyTime f encP encL) (hg : ComputableInPolyTime g encP encL) :
      ComputableInPolyTime (fun p => f p ++ g p) encP encL := by
    have h := (listAppend (encPair encNat encNat)).comp (hf.prod hg)
    convert h using 1; rfl
  have ha1 := computableInPolyTime_min3EA.comp hm
  have ha2 := computableInPolyTime_min3EB.comp hm
  have ha3 := computableInPolyTime_min3Mid.comp (hm.prod hE)
  have ha4 : ComputableInPolyTime
      (fun _ : (ℕ × ℕ) × List (ℕ × ℕ) => ([(0, 2), (2, 3), (3, 1)] : List (ℕ × ℕ)))
      encP encL := const (encOut := encL) [(0, 2), (2, 3), (3, 1)]
  have ha5 := computableInPolyTime_min3AU.comp hm
  have ha6 := computableInPolyTime_min3WB.comp hm
  have ha7 := computableInPolyTime_min3HbA.comp hmh
  have ha8 := computableInPolyTime_min3HbB.comp hmh
  have ha9 := computableInPolyTime_min3HbMid.comp hmh
  have harcs := app (app (app (app (app (app (app (app ha1 ha2) ha3) ha4) ha5) ha6) ha7) ha8) ha9
  have hD := encSTDigraph_mk_polyTime hverts harcs
    (const (encOut := encNat) (0 : ℕ)) (const (encOut := encNat) (1 : ℕ))
  have h := encMin3DMCInstance_mk_polyTime hD (unary_to_binary.comp hh)
  convert h using 1
  rfl

private def min3Post (p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) : Min3DMCInstance :=
  if p.1.1.1 != p.1.1.2 then noMin3DMC
  else if !hasDiagEdges p.1.1.1 p.2 then noMin3DMC
  else if 2 * p.1.2 != p.1.1.1 then noMin3DMC
  else if p.1.1.1 == 0 then yesMin3DMC
  else if p.1.1.1 == 2 then
    if decide ((0, 1) ∈ p.2) && decide ((1, 0) ∈ p.2) then noMin3DMC else yesMin3DMC
  else buildMin3DMC p.1.1.1 p.1.2 p.2

private theorem computableInPolyTime_min3Post :
    ComputableInPolyTime min3Post
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encList (encPair encUnary encUnary)))
      encMin3DMCInstance := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encList (encPair encUnary encUnary))
  have hmA : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.1.1)
      encP encUnary := by fun_prop
  have hmB : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.1.2)
      encP encUnary := by fun_prop
  have hh : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.2)
      encP encUnary := by fun_prop
  have hE : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.2)
      encP (encList (encPair encUnary encUnary)) := by fun_prop
  have hne1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.1.1 != p.1.1.2)
      encP encBool := by
    have h := bool_not.comp (unary_beq hmA hmB)
    convert h using 1; funext p; simp [_root_.bne]
  have hndiag : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => !hasDiagEdges p.1.1.1 p.2) encP encBool :=
    bool_not.comp (computableInPolyTime_hasDiagEdges.comp (hmA.prod hE))
  have hne2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => 2 * p.1.2 != p.1.1.1)
      encP encBool := by
    have h := bool_not.comp (unary_beq (unary_mul' (const 2) hh) hmA)
    convert h using 1; funext p; simp [_root_.bne]
  have hm01 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => decide ((0, 1) ∈ p.2)) encP encBool :=
    decide_mem (encA := encPair encUnary encUnary) hE
      (const (encOut := encPair encUnary encUnary) (0, 1))
  have hm10 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => decide ((1, 0) ∈ p.2)) encP encBool :=
    decide_mem (encA := encPair encUnary encUnary) hE
      (const (encOut := encPair encUnary encUnary) (1, 0))
  have hboth : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => decide ((0, 1) ∈ p.2) && decide ((1, 0) ∈ p.2))
      encP encBool := by
    have h := bool_and.comp (hm01.prod hm10)
    convert h using 1; rfl
  have hbuild := computableInPolyTime_buildMin3DMC.comp ((hmA.prod hh).prod hE)
  have h := ite hne1 (const noMin3DMC)
    (ite hndiag (const noMin3DMC)
      (ite hne2 (const noMin3DMC)
        (ite (unary_beq hmA (const 0)) (const yesMin3DMC)
          (ite (unary_beq hmA (const 2))
            (ite hboth (const noMin3DMC) (const yesMin3DMC))
            hbuild))))
  convert h using 1
  funext p
  simp only [min3Post, Function.comp_def]

theorem computableInPolyTime_balancedToMin3DMC :
    ComputableInPolyTime balancedToMin3DMC encBipartiteGraph encMin3DMCInstance := by
  have hmA : ComputableInPolyTime (fun G : BipartiteGraph => (distinctList G.leftVerts).length)
      encBipartiteGraph encUnary :=
    (length_list encNat).comp (computableInPolyTime_distinctList.comp (by fun_prop))
  have hmB : ComputableInPolyTime (fun G : BipartiteGraph => (distinctList G.rightVerts).length)
      encBipartiteGraph encUnary :=
    (length_list encNat).comp (computableInPolyTime_distinctList.comp (by fun_prop))
  have hh := computableInPolyTime_halfUnary.comp hmA
  have hE := computableInPolyTime_normBipartiteEdges
  have h := computableInPolyTime_min3Post.comp (((hmA.prod hmB).prod hh).prod hE)
  convert h using 1
  funext G
  simp only [balancedToMin3DMC, min3Post, Function.comp_def]

/-- `CanonicalMatchedBalancedMinVCMB` reduces in polynomial time to `Min3DMC` (Theorem 5.4). -/
theorem polyTimeReducible_canonicalBalanced_min3DMC :
    PolyTimeReducible encBipartiteGraph encMin3DMCInstance
      CanonicalMatchedBalancedMinVCMB Min3DMC :=
  ⟨balancedToMin3DMC, computableInPolyTime_balancedToMin3DMC, balancedToMin3DMC_mem_iff⟩

/-- **Theorem 5.4** (`main.tex:1141`): `Min-3-DMC` is NP-hard. -/
theorem theorem_5_4_min3DMC_npHard :
    NPHard encMin3DMCInstance Min3DMC :=
  canonicalMatchedBalancedMinVCMB_npHard.trans polyTimeReducible_canonicalBalanced_min3DMC

/-- Polynomial-time embedding of `Min3DMC` into `MinKDMC` via `k = 3` (Theorem 1.3). -/
def min3ToMinK (x : Min3DMCInstance) : MinKDMCInstance :=
  ⟨x.digraph, 3, x.ell⟩

theorem polyTimeReducible_min3DMC_minKDMC :
    PolyTimeReducible encMin3DMCInstance encMinKDMCInstance Min3DMC MinKDMC := by
  refine ⟨min3ToMinK, ?_, fun x => ?_⟩
  · have h := encMinKDMCInstance_mk_polyTime
      (by fun_prop : ComputableInPolyTime (fun x : Min3DMCInstance => x.digraph)
        encMin3DMCInstance encSTDigraph)
      (const (encOut := encNat) (3 : ℕ))
      (by fun_prop : ComputableInPolyTime (fun x : Min3DMCInstance => x.ell)
        encMin3DMCInstance encNat)
    convert h using 1; rfl
  · rw [mem_Min3DMC, mem_MinKDMC]
    dsimp only [min3ToMinK]
    exact ⟨fun h => ⟨by decide, h⟩, fun h => h.2⟩

/-- **Theorem 1.3** (`main.tex:111`): `Min-k-DMC` is NP-hard (already for `k = 3`). -/
theorem theorem_1_3_minKDMC_npHard :
    NPHard encMinKDMCInstance MinKDMC :=
  theorem_5_4_min3DMC_npHard.trans polyTimeReducible_min3DMC_minKDMC

end Papers.arxiv_2303_07290
