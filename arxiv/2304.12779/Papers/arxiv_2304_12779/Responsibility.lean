module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Zhi-Zhong Chen, Guohui Lin,
   Zhaohui Zhan, "An Approximation Algorithm for Covering Vertices by 4^+-Paths",
   arXiv:2304.12779, https://arxiv.org/abs/2304.12779. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12779.Criticality

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Fact 2, Responsible Components (Definition 11), and Figure-2 Classification

This module formalizes **Fact 2 (`fact02`, `main.tex:1242`)**, **Definition 11 (`def11`,
`main.tex:1300`)**, disjointness of critical and responsible components (`main.tex:1344–1346`),
and the complete Figure-2 structural classification (`RescueState.responsible_structure`,
`main.tex:1348–1351`) used in Fact 3.

## Main definitions

- `RescueState.IsResponsibleAnchor`, `RescueState.IsResponsible`: Definition 11.
- `RescueState.respAnchorCount`: count of responsible `1`-anchors of a center component.

## Main results

- `fact02_delete`, `fact02_move_zero`, `fact02_move_one`: all three parts of **Fact 2**.
- `move_external_to_rawCritical_not_rawCritical`: external move to a raw-critical `1`-anchor.
- `RescueState.not_isCritical_and_isResponsible`: no component is both critical and responsible.
- `RescueState.respAnchorCount_eq_zero_of_two_le`: components with `≥ 2` `2`-anchors have no
  responsible `1`-anchors.
- `RescueState.responsible_structure`: complete Figure-2 classification.
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section Fact02AndDef11

variable {V : Type*}

/-- Helper: `twoAnchorCount` equals `{a | Kc.IsAnchor a ∧ st.anchorDeg Kc a = 2}.ncard` on any
non-triangle component `Kc`. -/
private theorem twoAnchorCount_eq_ncard {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hnt : ¬Kc.isTriangle) :
    st.twoAnchorCount Kc = {a : V | Kc.IsAnchor a ∧ st.anchorDeg Kc a = 2}.ncard := by
  classical
  cases Kc with
  | triangle v w u hnd h1 h2 h3 =>
    exact absurd (HComp.isTriangle_triangle v w u hnd h1 h2 h3) hnt
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    rw [st.twoAnchorCount_star]
    let Kst : HComp G := .star c mSat extraSats hne hcn hmn hcm hextra
    let s : Finset V := {c}
    have heq : {a : V | Kst.IsAnchor a ∧ st.anchorDeg Kst a = 2} =
        ((s.filter fun a => st.anchorDeg Kst a = 2) : Set V) := by
      ext x; simp [s, Kst, HComp.isAnchor_star_iff]
    rw [heq, Set.ncard_coe_finset, Finset.card_filter]
    simp only [s, Kst, Finset.sum_singleton]
  | edge e =>
    rw [st.twoAnchorCount_edge]
    let s : Finset V := {e.v, e.w}
    have heq : {a : V | (HComp.edge e).IsAnchor a ∧ st.anchorDeg (.edge e) a = 2} =
        ((s.filter fun a => st.anchorDeg (.edge e) a = 2) : Set V) := by
      ext x; simp [s, HComp.isAnchor_edge_iff, EdgeComp.verts_eq]
    rw [heq, Set.ncard_coe_finset, Finset.card_filter]
    dsimp only [s]; rw [Finset.sum_pair e.adj.ne]
  | fivePath p =>
    rw [st.twoAnchorCount_fivePath]
    have hnd := p.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    let s : Finset V := {p.v₁, p.v₂, p.v₃, p.v₄, p.v₅}
    have heq : {a : V | (HComp.fivePath p).IsAnchor a ∧ st.anchorDeg (.fivePath p) a = 2} =
        ((s.filter fun a => st.anchorDeg (.fivePath p) a = 2) : Set V) := by
      ext x; simp [s, HComp.isAnchor_fivePath_iff, FivePathComp.verts_eq]
    rw [heq, Set.ncard_coe_finset, Finset.card_filter]
    dsimp only [s]
    rw [Finset.sum_insert (by simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2]),
      Finset.sum_insert (by simp [hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2]),
      Finset.sum_insert (by simp [hnd.2.2.1.1, hnd.2.2.1.2]),
      Finset.sum_pair hnd.2.2.2.1]
    omega

/-- **Fact 2(1) (`fact02`, `main.tex:1250`)**: Removing a raw-critical satellite `S` from a
raw-critical component `Kc` (while keeping all other satellites of `Kc` fixed) makes `Kc` no longer
raw-critical (hence not critical), while `Kc` remains a non-isolated center. -/
theorem fact02_delete [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    {st st' : RescueState res} {Kc S : HComp G} {a w : V}
    (hcrit : st.IsRawCritical Kc) (hsat : st.satMap S = some (Kc, a, w))
    (ha2 : st.anchorDeg Kc a = 2)
    (hKc_none : st'.satMap Kc = none)
    (hS_out : ¬∃ a' w', st'.satMap S = some (Kc, a', w'))
    (hother : ∀ X, X ≠ S → ((∃ a' w', st.satMap X = some (Kc, a', w')) ∨
        (∃ a' w', st'.satMap X = some (Kc, a', w'))) → st'.satMap X = st.satMap X) :
    ¬st'.IsRawCritical Kc ∧ ¬st'.IsCritical Kc ∧ st'.IsCenter Kc ∧ (st'.satsOf Kc).Nonempty := by
  have hKc := (st.isRawCritical_iff.mp hcrit).1
  have hKcp := st.isCenter_iff.mp hKc
  obtain ⟨S₂, w₂, hS₂ne, hsat₂⟩ := st.exists_other_sat_of_twoAnchor S ha2
  have hS₂_in' : st'.satMap S₂ = some (Kc, a, w₂) :=
    (hother S₂ hS₂ne (Or.inl ⟨a, w₂, hsat₂⟩)).trans hsat₂
  have hKc' : st'.IsCenter Kc :=
    st'.isCenter_iff.mpr ⟨hKcp.1, hKc_none, Or.inr ⟨S₂, a, w₂, hS₂_in'⟩⟩
  have hne' : (st'.satsOf Kc).Nonempty := ⟨S₂, st'.mem_satsOf_iff.mpr ⟨a, w₂, hS₂_in'⟩⟩
  -- `anchorDeg` drops by 1 at `a` and stays identical at every `b ≠ a`.
  have hdeg_a : st'.anchorDeg Kc a = 1 := by
    have heq : st.anchorSats Kc a = insert S (st'.anchorSats Kc a) := by
      ext X
      simp only [st.mem_anchorSats_iff, Set.mem_insert_iff, st'.mem_anchorSats_iff]
      by_cases hXS : X = S
      · subst hXS; simp [hsat]
      · constructor
        · rintro ⟨u, hu⟩; exact Or.inr ⟨u, (hother X hXS (Or.inl ⟨a, u, hu⟩)).trans hu⟩
        · rintro (h | ⟨u, hu⟩)
          · exact absurd h hXS
          · exact ⟨u, (hother X hXS (Or.inr ⟨a, u, hu⟩)).symm.trans hu⟩
    have hnot : S ∉ st'.anchorSats Kc a := fun hm => by
      obtain ⟨u, hu⟩ := st'.mem_anchorSats_iff.mp hm; exact hS_out ⟨a, u, hu⟩
    rw [RescueState.anchorDeg_eq] at ha2 ⊢
    rw [heq, Set.ncard_insert_of_notMem hnot (st'.finite_anchorSats Kc a)] at ha2
    omega
  have hdeg_ne : ∀ b, b ≠ a → st'.anchorDeg Kc b = st.anchorDeg Kc b := by
    intro b hba
    rw [RescueState.anchorDeg_eq, RescueState.anchorDeg_eq]
    congr 1; ext X
    simp only [st'.mem_anchorSats_iff, st.mem_anchorSats_iff]
    by_cases hXS : X = S
    · subst hXS
      constructor
      · rintro ⟨u, hu⟩; exact absurd ⟨b, u, hu⟩ hS_out
      · rintro ⟨u, hu⟩
        rw [hsat] at hu; injection hu with hp
        exact absurd (congrArg (fun t => t.2.1) hp).symm hba
    · constructor
      · rintro ⟨u, hu⟩; exact ⟨u, (hother X hXS (Or.inr ⟨b, u, hu⟩)).symm.trans hu⟩
      · rintro ⟨u, hu⟩; exact ⟨u, (hother X hXS (Or.inl ⟨b, u, hu⟩)).trans hu⟩
  have h2drop : st'.twoAnchorCount Kc + 1 = st.twoAnchorCount Kc := by
    have ha_anc : Kc.IsAnchor a := (st.edge_valid S Kc a w hsat).1
    have hset : {b : V | Kc.IsAnchor b ∧ st.anchorDeg Kc b = 2} =
        insert a {b : V | Kc.IsAnchor b ∧ st'.anchorDeg Kc b = 2} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      by_cases hba : b = a
      · subst hba; simp [ha_anc, ha2]
      · simp [hba, hdeg_ne b hba]
    have hnot : a ∉ {b : V | Kc.IsAnchor b ∧ st'.anchorDeg Kc b = 2} := by
      simp [hdeg_a]
    rw [twoAnchorCount_eq_ncard st (st.lemma07.1 Kc hKc),
      twoAnchorCount_eq_ncard st' (st.lemma07.1 Kc hKc), hset,
      Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
  have hsdrop : st'.compS Kc + 2 = st.compS Kc := by
    have heq : st.satsOf Kc = insert S (st'.satsOf Kc) := by
      ext X
      simp only [st.mem_satsOf_iff, Set.mem_insert_iff, st'.mem_satsOf_iff]
      by_cases hXS : X = S
      · subst hXS; simp [hsat]
      · constructor
        · rintro ⟨b, u, hu⟩; exact Or.inr ⟨b, u, (hother X hXS (Or.inl ⟨b, u, hu⟩)).trans hu⟩
        · rintro (h | ⟨b, u, hu⟩)
          · exact absurd h hXS
          · exact ⟨b, u, (hother X hXS (Or.inr ⟨b, u, hu⟩)).symm.trans hu⟩
    have hnot : S ∉ st'.satsOf Kc := fun hm => by
      obtain ⟨b, u, hu⟩ := st'.mem_satsOf_iff.mp hm; exact hS_out ⟨b, u, hu⟩
    rw [RescueState.compS_eq, RescueState.compS_eq, heq,
      Set.ncard_insert_of_notMem hnot (st'.finite_satsOf Kc)]
    omega
  have hnraw : ¬st'.IsRawCritical Kc := by
    rcases (st.rawCritical_structure hcrit).1 with h1 | h2
    · exact (lemma10 st' hKc' (by omega)).2
    · cases Kc with
      | triangle v u z hnd h1 h2' h3 =>
        exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2' h3) (st.lemma07.1 _ hKc)
      | star c mSat extraSats hne hcn hmn hcm hextra =>
        rw [st.twoAnchorCount_star] at h2; split_ifs at h2; omega
      | edge e => exact absurd hcrit (lemma12_edge st hKc h2).2.2
      | fivePath p =>
        have h12 := lemma12_fivePath st hKc h2
        have hs14 : 14 ≤ st.compS (.fivePath p) := by
          have := st.compS_fivePath hKc
          by_contra hlt
          exact (h12.1 (by omega)).2 hcrit
        exact ((lemma13_fivePath st' hKc' (by omega)).1 (by omega)).2
  exact ⟨hnraw, fun h => hnraw (st'.isCritical_iff.mp h).1, hKc', hne'⟩

/-- **Fact 2(2) (`fact02`, `main.tex:1253`)**: Moving a raw-critical satellite `S` of `Kc` to a
`0`-anchor `v` of `Kc` makes `Kc` no longer raw-critical (hence not critical). -/
theorem fact02_move_zero [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    {st st' : RescueState res} {Kc S : HComp G} {a w₀ v w : V}
    (hcrit : st.IsRawCritical Kc) (hsat : st.satMap S = some (Kc, a, w₀))
    (ha2 : st.anchorDeg Kc a = 2) (hv_anc : Kc.IsAnchor v) (hv0 : st.anchorDeg Kc v = 0)
    (hmap : st'.satMap = st.moveSatMap S Kc v w) :
    ¬st'.IsRawCritical Kc ∧ ¬st'.IsCritical Kc := by
  have hKc := (st.isRawCritical_iff.mp hcrit).1
  have hKcp := st.isCenter_iff.mp hKc
  have hva : v ≠ a := fun h => by rw [h, ha2] at hv0; omega
  have hdeg := RescueState.anchorDeg_moveSat hsat hmap Kc
  have hdeg_v : st'.anchorDeg Kc v = 1 := by
    have := (hdeg v).1 ⟨rfl, rfl, fun h => hva h.2⟩; omega
  have hdeg_a : st'.anchorDeg Kc a = 1 := by
    have := (hdeg a).2.1 ⟨rfl, rfl, fun h => hva h.2.symm⟩; omega
  have hdeg_other : ∀ b, b ≠ a → b ≠ v → st'.anchorDeg Kc b = st.anchorDeg Kc b := fun b hba hbv =>
    (hdeg b).2.2 (by simp [hba, hbv])
  have hKc' : st'.IsCenter Kc := by
    have hSneKc : S ≠ Kc := (st.center_valid S Kc a w₀ hsat).2.1
    refine st'.isCenter_iff.mpr ⟨hKcp.1, by rw [hmap,
      st.moveSatMap_ne Kc v w hSneKc.symm]; exact hKcp.2.1,
      Or.inr ⟨S, v, w, by rw [hmap, st.moveSatMap_self]⟩⟩
  have hs_eq : st'.compS Kc = st.compS Kc := by
    have heq : st'.satsOf Kc = st.satsOf Kc := by
      ext X
      simp only [st'.mem_satsOf_iff, st.mem_satsOf_iff, hmap]
      by_cases hXS : X = S
      · subst hXS; simp [st.moveSatMap_self, hsat]
      · simp [st.moveSatMap_ne Kc v w hXS]
    rw [RescueState.compS_eq, RescueState.compS_eq, heq]
  have h2drop : st'.twoAnchorCount Kc + 1 = st.twoAnchorCount Kc := by
    have ha_anc : Kc.IsAnchor a := (st.edge_valid S Kc a w₀ hsat).1
    have hset : {b : V | Kc.IsAnchor b ∧ st.anchorDeg Kc b = 2} =
        insert a {b : V | Kc.IsAnchor b ∧ st'.anchorDeg Kc b = 2} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      by_cases hba : b = a
      · subst hba; simp [ha_anc, ha2]
      · by_cases hbv : b = v
        · subst hbv; simp [hba, hv0, hdeg_v]
        · simp [hba, hdeg_other b hba hbv]
    have hnot : a ∉ {b : V | Kc.IsAnchor b ∧ st'.anchorDeg Kc b = 2} := by simp [hdeg_a]
    rw [twoAnchorCount_eq_ncard st (st.lemma07.1 Kc hKc),
      twoAnchorCount_eq_ncard st' (st.lemma07.1 Kc hKc), hset,
      Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
  have hnraw : ¬st'.IsRawCritical Kc := by
    rcases (st.rawCritical_structure hcrit).1 with h1 | h2
    · exact (lemma10 st' hKc' (by omega)).2
    · cases Kc with
      | triangle v' u z hnd h1 h2' h3 =>
        exact absurd (HComp.isTriangle_triangle v' u z hnd h1 h2' h3) (st.lemma07.1 _ hKc)
      | star c mSat extraSats hne hcn hmn hcm hextra =>
        rw [st.twoAnchorCount_star] at h2; split_ifs at h2; omega
      | edge e => exact absurd hcrit (lemma12_edge st hKc h2).2.2
      | fivePath p =>
        have h12 := lemma12_fivePath st hKc h2
        have hs14 : 14 ≤ st.compS (.fivePath p) := by
          have := st.compS_fivePath hKc
          by_contra hlt; exact (h12.1 (by omega)).2 hcrit
        exact ((lemma13_fivePath st' hKc' (by omega)).1 (by omega)).2
  exact ⟨hnraw, fun h => hnraw (st'.isCritical_iff.mp h).1⟩

/-- **Fact 2(3) (`fact02`, `main.tex:1258`)**: Moving a raw-critical satellite `S` of `Kc` to a
`1`-anchor `v` of `Kc` via a `G`-edge `{v, w}` keeps `Kc` raw-critical ONLY IF `Kc` has a Lemma 14
shortcut (`st.HasLemma14Shortcut Kc`, i.e., structure `#1`, `A`, or `B` of Figure 1). -/
theorem fact02_move_one [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    {st st' : RescueState res} {Kc S : HComp G} {a w₀ v w : V}
    (hcrit : st.IsRawCritical Kc) (hsat : st.satMap S = some (Kc, a, w₀))
    (ha2 : st.anchorDeg Kc a = 2) (hv_anc : Kc.IsAnchor v) (hv1 : st.anchorDeg Kc v = 1)
    (hw : w ∈ S.verts) (hG : G.Adj v w)
    (hmap : st'.satMap = st.moveSatMap S Kc v w)
    (hcrit' : st'.IsRawCritical Kc) :
    st.HasLemma14Shortcut Kc := by
  have hKc := (st.isRawCritical_iff.mp hcrit).1
  have hKc' := (st'.isRawCritical_iff.mp hcrit').1
  have hva : v ≠ a := fun h => by rw [h, ha2] at hv1; omega
  have hdeg := RescueState.anchorDeg_moveSat hsat hmap Kc
  have hdeg_v : st'.anchorDeg Kc v = 2 := by
    have := (hdeg v).1 ⟨rfl, rfl, fun h => hva h.2⟩; omega
  have hdeg_a : st'.anchorDeg Kc a = 1 := by
    have := (hdeg a).2.1 ⟨rfl, rfl, fun h => hva h.2.symm⟩; omega
  have hdeg_other : ∀ b, b ≠ a → b ≠ v → st'.anchorDeg Kc b = st.anchorDeg Kc b := fun b hba hbv =>
    (hdeg b).2.2 (by simp [hba, hbv])
  have hs_eq : st'.compS Kc = st.compS Kc := by
    have heq : st'.satsOf Kc = st.satsOf Kc := by
      ext X
      simp only [st'.mem_satsOf_iff, st.mem_satsOf_iff, hmap]
      by_cases hXS : X = S
      · subst hXS; simp [st.moveSatMap_self, hsat]
      · simp [st.moveSatMap_ne Kc v w hXS]
    rw [RescueState.compS_eq, RescueState.compS_eq, heq]
  have h2eq : st'.twoAnchorCount Kc = st.twoAnchorCount Kc := by
    have ha_anc : Kc.IsAnchor a := (st.edge_valid S Kc a w₀ hsat).1
    have hset1 : {b : V | Kc.IsAnchor b ∧ st.anchorDeg Kc b = 2} =
        insert a ({b : V | Kc.IsAnchor b ∧ st.anchorDeg Kc b = 2} \ {a}) := by
      ext b; by_cases hba : b = a
      · subst hba; simp [ha_anc, ha2]
      · simp [hba]
    have hset2 : {b : V | Kc.IsAnchor b ∧ st'.anchorDeg Kc b = 2} =
        insert v ({b : V | Kc.IsAnchor b ∧ st.anchorDeg Kc b = 2} \ {a}) := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      by_cases hbv : b = v
      · subst hbv; simp [hv_anc, hdeg_v]
      · by_cases hba : b = a
        · subst hba; simp [hbv, hdeg_a]
        · simp [hbv, hba, hdeg_other b hba hbv]
    have hv_not : v ∉ {b : V | Kc.IsAnchor b ∧ st.anchorDeg Kc b = 2} \ {a} := by simp [hv1]
    have ha_not : a ∉ {b : V | Kc.IsAnchor b ∧ st.anchorDeg Kc b = 2} \ {a} := by simp
    rw [twoAnchorCount_eq_ncard st (st.lemma07.1 Kc hKc),
      twoAnchorCount_eq_ncard st' (st.lemma07.1 Kc hKc), hset1, hset2,
      Set.ncard_insert_of_notMem ha_not (Set.toFinite _),
      Set.ncard_insert_of_notMem hv_not (Set.toFinite _)]
  cases Kc with
  | triangle v' u z hnd h1 h2' h3 =>
    exact absurd (HComp.isTriangle_triangle v' u z hnd h1 h2' h3) (st.lemma07.1 _ hKc)
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    have hac : a = c := (HComp.isAnchor_star_iff).mp (st.edge_valid S _ a w₀ hsat).1
    have hvc : v = c := (HComp.isAnchor_star_iff).mp hv_anc
    exact absurd (hvc.trans hac.symm) hva
  | edge e =>
    rcases (st.rawCritical_structure hcrit).1 with h1 | h2
    · obtain ⟨_, _, hdeg_e⟩ := ((lemma13_edge_star st).1 e hKc h1).1 hcrit
      rw [RescueState.hasLemma14Shortcut_edge_iff]
      refine ⟨hcrit, ?_⟩
      have ha_ev : a = e.v ∨ a = e.w := by
        simpa [HComp.isAnchor_edge_iff, EdgeComp.verts_eq] using (st.edge_valid S _ a w₀ hsat).1
      have hv_ev : v = e.v ∨ v = e.w := by
        simpa [HComp.isAnchor_edge_iff, EdgeComp.verts_eq] using hv_anc
      rcases hdeg_e with ⟨h1v, h1w⟩ | ⟨h1v, h1w⟩
      · have ha_eq : a = e.v := ha_ev.resolve_right (fun h => by rw [h, h1w] at ha2; omega)
        have hv_eq : v = e.w := hv_ev.resolve_left (fun h => by rw [h, h1v] at hv1; omega)
        subst ha_eq; subst hv_eq
        exact Or.inl ⟨h1v, h1w, S, w₀, w, hsat, hw, hG⟩
      · have ha_eq : a = e.w := ha_ev.resolve_left (fun h => by rw [h, h1v] at ha2; omega)
        have hv_eq : v = e.v := hv_ev.resolve_right (fun h => by rw [h, h1w] at hv1; omega)
        subst ha_eq; subst hv_eq
        exact Or.inr ⟨h1w, h1v, S, w₀, w, hsat, hw, hG⟩
    · exact absurd hcrit (lemma12_edge st hKc h2).2.2
  | fivePath p =>
    have hnd := p.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have ha_mem : a = p.v₁ ∨ a = p.v₂ ∨ a = p.v₃ ∨ a = p.v₄ ∨ a = p.v₅ := by
      simpa [HComp.isAnchor_fivePath_iff, FivePathComp.verts_eq] using
        (st.edge_valid S _ a w₀ hsat).1
    have hv_mem : v = p.v₁ ∨ v = p.v₂ ∨ v = p.v₃ ∨ v = p.v₄ ∨ v = p.v₅ := by
      simpa [HComp.isAnchor_fivePath_iff, FivePathComp.verts_eq] using hv_anc
    rcases (st.rawCritical_structure hcrit).1 with h1 | h2
    · -- `twoAnchorCount = 1`: `s = 8` has no 1-anchor; `s = 10` is `(1,2,0,0,0)` or `(0,0,0,2,1)`
      -- and moving `v₂→v₁` gives `(2,1,0,0,0)` which is NOT raw-critical by Lemma 13(4)!
      exfalso
      have h13 := lemma13_fivePath st hKc h1
      have h13' := lemma13_fivePath st' hKc' (by omega)
      by_cases hs12 : 12 ≤ st.compS (.fivePath p)
      · exact (h13.1 hs12).2 hcrit
      · by_cases hs10 : st.compS (.fivePath p) = 10
        · obtain ⟨_, htup⟩ := (h13.2.1 hs10).1 hcrit
          obtain ⟨_, htup'⟩ := (h13'.2.1 (by omega)).1 hcrit'
          rcases htup with ⟨d1, d2, d3, d4, d5⟩ | ⟨d1, d2, d3, d4, d5⟩
          · have ha2' : a = p.v₂ := by
              rcases ha_mem with rfl | rfl | rfl | rfl | rfl <;> omega
            have hv1' : v = p.v₁ := by
              rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> omega
            subst ha2'; subst hv1'
            rcases htup' with ⟨_, h2', _⟩ | ⟨h1', _⟩ <;> omega
          · have ha4' : a = p.v₄ := by
              rcases ha_mem with rfl | rfl | rfl | rfl | rfl <;> omega
            have hv5' : v = p.v₅ := by
              rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> omega
            subst ha4'; subst hv5'
            rcases htup' with ⟨_, _, _, _, h5'⟩ | ⟨_, _, _, h4', _⟩ <;> omega
        · have hs8 : st.compS (.fivePath p) = 8 := by
            have := st.compS_fivePath hKc; have := h13.2.2.2; omega
          rcases (h13.2.2.1 hs8).1 hcrit with ⟨_, ⟨d1, d2, d3, d4, d5⟩ | ⟨d1, d2, d3, d4, d5⟩⟩ |
            ⟨_, d1, d2, d3, d4, d5⟩
          · rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> omega
          · rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> omega
          · rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> omega
    · -- `twoAnchorCount = 2`: `s ∈ {14, 16, 18}`.
      have h12 := lemma12_fivePath st hKc h2
      have h12' := lemma12_fivePath st' hKc' (by omega)
      have hs_cases : st.compS (.fivePath p) = 18 ∨ st.compS (.fivePath p) = 16 ∨
          st.compS (.fivePath p) = 14 := by
        have := st.compS_fivePath hKc; have := h12.2.2.2.2
        by_contra h
        exact (h12.1 (by omega)).2 hcrit
      rcases hs_cases with hs18 | hs16 | hs14
      · -- `s = 18`: `v₂, v₄` are the 2-anchors; moving from `a ∈ {v₂, v₄}` leaves `d_a' = 1 ≠ 2`!
        exfalso
        obtain ⟨_, d1, d2, d3, d4, d5⟩ := (h12.2.1 hs18).1 hcrit
        obtain ⟨_, _, d2', _, d4', _⟩ := (h12'.2.1 (by omega)).1 hcrit'
        rcases ha_mem with rfl | rfl | rfl | rfl | rfl <;> omega
      · -- `s = 16`: `v₂, v₄` are the 2-anchors; moving from `a ∈ {v₂, v₄}` leaves `d_a' = 1 ≠ 2`!
        exfalso
        obtain ⟨_, d2, d4⟩ := (h12.2.2.1 hs16).1 hcrit
        obtain ⟨_, d2', d4'⟩ := (h12'.2.2.1 (by omega)).1 hcrit'
        have h2cnt := st.twoAnchorCount_fivePath p; rw [h2] at h2cnt
        have hnot135 : st.anchorDeg (.fivePath p) p.v₁ ≠ 2 ∧
            st.anchorDeg (.fivePath p) p.v₃ ≠ 2 ∧ st.anchorDeg (.fivePath p) p.v₅ ≠ 2 := by
          simp only [d2, d4, ↓reduceIte] at h2cnt
          split_ifs at h2cnt <;> omega
        rcases ha_mem with rfl | rfl | rfl | rfl | rfl <;> omega
      · -- `s = 14`: check all 9 `IsFig1FourteenTuple` cases! Only A & B stay in Fig1!
        obtain ⟨_, hfig⟩ := (h12.2.2.2.1 hs14).1 hcrit
        obtain ⟨_, hfig'⟩ := (h12'.2.2.2.1 (by omega)).1 hcrit'
        rw [RescueState.hasLemma14Shortcut_fivePath_iff]
        refine ⟨hcrit, ?_⟩
        rw [isFig1FourteenTuple_iff] at hfig hfig'
        -- Helper: eliminate impossible `(a, v)` pairs cleanly.
        rcases hfig with ⟨d1, d2, d3, d4, d5⟩ | ⟨d1, d2, d3, d4, d5⟩ |
          ⟨d1, d2, d3, d4, d5⟩ | ⟨d1, d2, d3, d4, d5⟩ |
          ⟨d1, d2, d3, d4, d5⟩ | ⟨d1, d2, d3, d4, d5⟩ |
          ⟨d1, d2, d3, d4, d5⟩ | ⟨d1, d2, d3, d4, d5⟩ |
          ⟨d1, d2, d3, d4, d5⟩
        · -- A: `(2, 1, 2, 0, 0)`. `v = v₂`, `a ∈ {v₁, v₃}`.
          have hv_eq : v = p.v₂ := by
            rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst hv_eq
          rcases ha_mem with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl ⟨d1, d2, d3, d4, d5, S, w₀, w, hsat, hw, hG⟩
          · omega
          · exfalso
            have e1 := hdeg_other p.v₁ hnd.1.2.1 hnd.1.1
            have e4 := hdeg_other p.v₄ (Ne.symm hnd.2.2.1.1) (Ne.symm hnd.2.1.2.1)
            have e5 := hdeg_other p.v₅ (Ne.symm hnd.2.2.1.2) (Ne.symm hnd.2.1.2.2)
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
          · omega
        · -- A mirror: `(0, 0, 2, 1, 2)`. `v = v₄`, `a ∈ {v₃, v₅}`.
          have hv_eq : v = p.v₄ := by
            rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst hv_eq
          rcases ha_mem with rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · exfalso
            have e1 := hdeg_other p.v₁ hnd.1.2.1 hnd.1.2.2.1
            have e2 := hdeg_other p.v₂ hnd.2.1.1 hnd.2.1.2.1
            have e5 := hdeg_other p.v₅ (Ne.symm hnd.2.2.1.2) (Ne.symm hnd.2.2.2.1)
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
          · exact Or.inr (Or.inl ⟨d1, d2, d3, d4, d5, S, w₀, w, hsat, hw, hG⟩)
        · -- B: `(1, 2, 2, 0, 0)`. `v = v₁`, `a ∈ {v₂, v₃}`.
          have hv_eq : v = p.v₁ := by
            rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst hv_eq
          rcases ha_mem with rfl | rfl | rfl | rfl | rfl
          · omega
          · exact Or.inr (Or.inr (Or.inl ⟨d1, d2, d3, d4, d5, S, w₀, w, hsat, hw, hG⟩))
          · exfalso
            have e2 := hdeg_other p.v₂ hnd.2.1.1 (Ne.symm hnd.1.1)
            have e4 := hdeg_other p.v₄ (Ne.symm hnd.2.2.1.1) (Ne.symm hnd.1.2.2.1)
            have e5 := hdeg_other p.v₅ (Ne.symm hnd.2.2.1.2) (Ne.symm hnd.1.2.2.2)
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
          · omega
        · -- B mirror: `(0, 0, 2, 2, 1)`. `v = v₅`, `a ∈ {v₃, v₄}`.
          have hv_eq : v = p.v₅ := by
            rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst hv_eq
          rcases ha_mem with rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · exfalso
            have e1 := hdeg_other p.v₁ hnd.1.2.1 hnd.1.2.2.2
            have e2 := hdeg_other p.v₂ hnd.2.1.1 hnd.2.1.2.2
            have e4 := hdeg_other p.v₄ (Ne.symm hnd.2.2.1.1) hnd.2.2.2.1
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · exact Or.inr (Or.inr (Or.inr ⟨d1, d2, d3, d4, d5, S, w₀, w, hsat, hw, hG⟩))
          · omega
        · -- C: `(1, 2, 0, 2, 0)`. `v = v₁`, `a ∈ {v₂, v₄}` — neither stays in Fig1!
          exfalso
          have hv_eq : v = p.v₁ := by
            rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst hv_eq
          rcases ha_mem with rfl | rfl | rfl | rfl | rfl
          · omega
          · have e3 := hdeg_other p.v₃ (Ne.symm hnd.2.1.1) (Ne.symm hnd.1.2.1)
            have e4 := hdeg_other p.v₄ (Ne.symm hnd.2.1.2.1) (Ne.symm hnd.1.2.2.1)
            have e5 := hdeg_other p.v₅ (Ne.symm hnd.2.1.2.2) (Ne.symm hnd.1.2.2.2)
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
          · have e2 := hdeg_other p.v₂ hnd.2.1.2.1 (Ne.symm hnd.1.1)
            have e3 := hdeg_other p.v₃ hnd.2.2.1.1 (Ne.symm hnd.1.2.1)
            have e5 := hdeg_other p.v₅ (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.1.2.2.2)
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
        · -- C mirror: `(0, 2, 0, 2, 1)`. `v = v₅`, `a ∈ {v₂, v₄}`.
          exfalso
          have hv_eq : v = p.v₅ := by
            rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst hv_eq
          rcases ha_mem with rfl | rfl | rfl | rfl | rfl
          · omega
          · have e1 := hdeg_other p.v₁ hnd.1.1 hnd.1.2.2.2
            have e3 := hdeg_other p.v₃ (Ne.symm hnd.2.1.1) hnd.2.2.1.2
            have e4 := hdeg_other p.v₄ (Ne.symm hnd.2.1.2.1) hnd.2.2.2.1
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
          · have e1 := hdeg_other p.v₁ hnd.1.2.2.1 hnd.1.2.2.2
            have e2 := hdeg_other p.v₂ hnd.2.1.2.1 hnd.2.1.2.2
            have e3 := hdeg_other p.v₃ hnd.2.2.1.1 hnd.2.2.1.2
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
        · -- D: `(0, 2, 1, 2, 0)`. `v = v₃`, `a ∈ {v₂, v₄}`.
          exfalso
          have hv_eq : v = p.v₃ := by
            rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst hv_eq
          rcases ha_mem with rfl | rfl | rfl | rfl | rfl
          · omega
          · have e1 := hdeg_other p.v₁ hnd.1.1 hnd.1.2.1
            have e4 := hdeg_other p.v₄ (Ne.symm hnd.2.1.2.1) (Ne.symm hnd.2.2.1.1)
            have e5 := hdeg_other p.v₅ (Ne.symm hnd.2.1.2.2) (Ne.symm hnd.2.2.1.2)
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
          · have e1 := hdeg_other p.v₁ hnd.1.2.2.1 hnd.1.2.1
            have e2 := hdeg_other p.v₂ hnd.2.1.2.1 hnd.2.1.1
            have e5 := hdeg_other p.v₅ (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
        · -- E: `(2, 0, 0, 2, 1)`. `v = v₅`, `a ∈ {v₁, v₄}`.
          exfalso
          have hv_eq : v = p.v₅ := by
            rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst hv_eq
          rcases ha_mem with rfl | rfl | rfl | rfl | rfl
          · have e2 := hdeg_other p.v₂ (Ne.symm hnd.1.1) hnd.2.1.2.2
            have e3 := hdeg_other p.v₃ (Ne.symm hnd.1.2.1) hnd.2.2.1.2
            have e4 := hdeg_other p.v₄ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
          · omega
          · have e1 := hdeg_other p.v₁ hnd.1.2.2.1 hnd.1.2.2.2
            have e2 := hdeg_other p.v₂ hnd.2.1.2.1 hnd.2.1.2.2
            have e3 := hdeg_other p.v₃ hnd.2.2.1.1 hnd.2.2.1.2
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
        · -- E mirror: `(1, 2, 0, 0, 2)`. `v = v₁`, `a ∈ {v₂, v₅}`.
          exfalso
          have hv_eq : v = p.v₁ := by
            rcases hv_mem with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst hv_eq
          rcases ha_mem with rfl | rfl | rfl | rfl | rfl
          · omega
          · have e3 := hdeg_other p.v₃ (Ne.symm hnd.2.1.1) (Ne.symm hnd.1.2.1)
            have e4 := hdeg_other p.v₄ (Ne.symm hnd.2.1.2.1) (Ne.symm hnd.1.2.2.1)
            have e5 := hdeg_other p.v₅ (Ne.symm hnd.2.1.2.2) (Ne.symm hnd.1.2.2.2)
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
          · omega
          · omega
          · have e2 := hdeg_other p.v₂ hnd.2.1.2.2 (Ne.symm hnd.1.1)
            have e3 := hdeg_other p.v₃ hnd.2.2.1.2 (Ne.symm hnd.1.2.1)
            have e4 := hdeg_other p.v₄ hnd.2.2.2.1 (Ne.symm hnd.1.2.2.1)
            rcases hfig' with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega

/-- Moving an external satellite `S` (from `Kc₀ ≠ Kc`) to a `1`-anchor `v` of a raw-critical
component `Kc` ALWAYS makes `Kc` non-raw-critical. -/
theorem move_external_to_rawCritical_not_rawCritical [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} {st st' : RescueState res} {Kc Kc₀ S : HComp G} {a w₀ v w : V}
    (hcrit : st.IsRawCritical Kc) (hsat : st.satMap S = some (Kc₀, a, w₀)) (hne : Kc ≠ Kc₀)
    (hv_anc : Kc.IsAnchor v) (hv1 : st.anchorDeg Kc v = 1)
    (hmap : st'.satMap = st.moveSatMap S Kc v w) :
    ¬st'.IsRawCritical Kc := by
  intro hcrit'
  have hKc := (st.isRawCritical_iff.mp hcrit).1
  have hKc' := (st'.isRawCritical_iff.mp hcrit').1
  have hdeg := RescueState.anchorDeg_moveSat hsat hmap Kc
  have hdeg_v : st'.anchorDeg Kc v = 2 := by
    have := (hdeg v).1 ⟨rfl, rfl, fun h => hne h.1⟩; omega
  have hdeg_other : ∀ b, b ≠ v → st'.anchorDeg Kc b = st.anchorDeg Kc b := fun b hbv =>
    (hdeg b).2.2 (by simp [hbv, hne])
  have h2inc : st'.twoAnchorCount Kc = st.twoAnchorCount Kc + 1 := by
    have hset : {b : V | Kc.IsAnchor b ∧ st'.anchorDeg Kc b = 2} =
        insert v {b : V | Kc.IsAnchor b ∧ st.anchorDeg Kc b = 2} := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      by_cases hbv : b = v
      · subst hbv; simp [hv_anc, hdeg_v]
      · simp [hbv, hdeg_other b hbv]
    have hnot : v ∉ {b : V | Kc.IsAnchor b ∧ st.anchorDeg Kc b = 2} := by simp [hv1]
    rw [twoAnchorCount_eq_ncard st (st.lemma07.1 Kc hKc),
      twoAnchorCount_eq_ncard st' (st.lemma07.1 Kc hKc), hset,
      Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
  have hsinc : st'.compS Kc = st.compS Kc + 2 := by
    have hnot : S ∉ st.satsOf Kc := fun hm => by
      obtain ⟨b, u, hu⟩ := st.mem_satsOf_iff.mp hm
      rw [hsat] at hu; injection hu with hp; exact hne (congrArg Prod.fst hp).symm
    have heq : st'.satsOf Kc = insert S (st.satsOf Kc) := by
      ext X; simp only [st'.mem_satsOf_iff, Set.mem_insert_iff, st.mem_satsOf_iff, hmap]
      by_cases hXS : X = S
      · subst hXS; simp [st.moveSatMap_self]
      · simp [st.moveSatMap_ne Kc v w hXS, hXS]
    rw [RescueState.compS_eq, RescueState.compS_eq, heq,
      Set.ncard_insert_of_notMem hnot (st.finite_satsOf Kc)]
    omega
  rcases (st.rawCritical_structure hcrit).1 with h1 | h2
  · cases Kc with
    | triangle v' u z hnd h1' h2' h3 =>
      exact absurd (HComp.isTriangle_triangle v' u z hnd h1' h2' h3) (st.lemma07.1 _ hKc)
    | star c mSat extraSats hne' hcn hmn hcm hextra =>
      have hvc : v = c := (HComp.isAnchor_star_iff).mp hv_anc
      rw [st.twoAnchorCount_star] at h1; rw [hvc] at hv1; simp [hv1] at h1
    | edge e => exact (lemma12_edge st' hKc' (by omega)).2.2 hcrit'
    | fivePath p =>
      have h13 := lemma13_fivePath st hKc h1
      have h12' := lemma12_fivePath st' hKc' (by omega)
      by_cases hs12 : 12 ≤ st.compS (.fivePath p)
      · exact (h13.1 hs12).2 hcrit
      · have := st.compS_fivePath hKc
        exact (h12'.1 (by omega)).2 hcrit'
  · exact (lemma11 st' hKc' (by omega)).2.2.2.2.2 hcrit'

/-- **Definition 11 (`def11`, `main.tex:1300, 1345`)**: A `1`-anchor `v` of a center `Kc` is
*responsible* if there is a critical satellite `S` and a `G`-edge `{v, x}` (`x ∈ S.verts`) such
that moving `S` to `v` makes `Kc` critical. -/
def RescueState.IsResponsibleAnchor {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) (v : V) : Prop :=
  st.IsCenter Kc ∧ Kc.IsAnchor v ∧ st.anchorDeg Kc v = 1 ∧
  ∃ (S : HComp G) (x : V), st.IsCriticalSat S ∧ x ∈ S.verts ∧ G.Adj v x ∧
    ∀ st' : RescueState res, st'.satMap = st.moveSatMap S Kc v x → st'.IsCritical Kc

/-- Characterization of `RescueState.IsResponsibleAnchor`. -/
theorem RescueState.isResponsibleAnchor_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc : HComp G} {v : V} :
    st.IsResponsibleAnchor Kc v ↔
      st.IsCenter Kc ∧ Kc.IsAnchor v ∧ st.anchorDeg Kc v = 1 ∧
      ∃ (S : HComp G) (x : V), st.IsCriticalSat S ∧ x ∈ S.verts ∧ G.Adj v x ∧
        ∀ st' : RescueState res, st'.satMap = st.moveSatMap S Kc v x → st'.IsCritical Kc := by rfl

/-- **Definition 11 (`def11`, `main.tex:1305`)**: A component `Kc` is *responsible* if it has a
responsible `1`-anchor. -/
def RescueState.IsResponsible {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : Prop :=
  ∃ v, st.IsResponsibleAnchor Kc v

/-- Characterization of `RescueState.IsResponsible`. -/
theorem RescueState.isResponsible_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc : HComp G} :
    st.IsResponsible Kc ↔ ∃ v, st.IsResponsibleAnchor Kc v := by rfl

/-- **Disjointness of critical and responsible components (`main.tex:1344–1346`)**: No component
can be both critical and responsible. -/
theorem RescueState.not_isCritical_and_isResponsible [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {Kc : HComp G}
    (hcrit : st.IsCritical Kc) : ¬st.IsResponsible Kc := by
  rintro ⟨v, hKc, hv_anc, hv1, S, x, hScrit, hx, hGvx, hmove⟩
  obtain ⟨Kc₀, a, w₀, hsat, hca⟩ := st.isCriticalSat_iff.mp hScrit
  have hca' := st.isCriticalAnchor_iff.mp hca
  have hcrit' := st.isCritical_iff.mp hcrit
  have hkeep : (∃ S', S' ≠ S ∧ S' ∈ st.satsOf Kc₀) ∨ Kc₀.isFivePath :=
    Or.inl ((st.rawCritical_structure (st.isCritical_iff.mp hca'.1).1).2.2 S a w₀ hsat)
  let st' := st.moveSat hsat hkeep hKc hv_anc (Or.inr (by omega)) hx hGvx
  have hmap' : st'.satMap = st.moveSatMap S Kc v x :=
    st.moveSat_satMap hsat hkeep hKc hv_anc (Or.inr (by omega)) hx hGvx
  have hcrit_st' : st'.IsCritical Kc := hmove st' hmap'
  by_cases hEq : Kc = Kc₀
  · subst hEq
    exact hcrit'.2
      (fact02_move_one hcrit'.1 hsat hca'.2.2 hv_anc hv1 hx hGvx hmap'
        (st'.isCritical_iff.mp hcrit_st').1)
  · exact move_external_to_rawCritical_not_rawCritical hcrit'.1 hsat hEq hv_anc hv1 hmap'
      (st'.isCritical_iff.mp hcrit_st').1

end Fact02AndDef11

section Figure2Classification

variable {V : Type*}

/-- Number of responsible `1`-anchors of a center `Kc`. -/
noncomputable def RescueState.respAnchorCount {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) (Kc : HComp G) : ℕ :=
  ({v : V | st.IsResponsibleAnchor Kc v}).ncard

/-- Characterization of `RescueState.respAnchorCount`. -/
theorem RescueState.respAnchorCount_eq {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) :
    st.respAnchorCount Kc = ({v : V | st.IsResponsibleAnchor Kc v}).ncard := by rfl

/-- A responsible `1`-anchor `v` of `Kc` can only exist when `Kc` is not critical, so any witness
critical satellite `S` belongs to a different center `Kc₀ ≠ Kc`, hence moving `S` to `v` strictly
increments `anchorDeg Kc v` from `1` to `2` while preserving all other anchor degrees of `Kc`. -/
private theorem responsible_anchor_increment [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} {v : V} (hr : st.IsResponsibleAnchor Kc v) :
    ∃ st' : RescueState res,
      st'.IsRawCritical Kc ∧
      st'.anchorDeg Kc v = 2 ∧
      (∀ b, b ≠ v → st'.anchorDeg Kc b = st.anchorDeg Kc b) ∧
      st'.compS Kc = st.compS Kc + 2 ∧
      st'.twoAnchorCount Kc = st.twoAnchorCount Kc + 1 := by
  obtain ⟨hKc, hv_anc, hv1, S, x, hScrit, hx, hGvx, hmove⟩ :=
    st.isResponsibleAnchor_iff.mp hr
  have hnc : ¬st.IsCritical Kc := fun hc => st.not_isCritical_and_isResponsible hc ⟨v, hr⟩
  obtain ⟨Kc₀, a, w₀, hsat, hca⟩ := st.isCriticalSat_iff.mp hScrit
  have hca' := st.isCriticalAnchor_iff.mp hca
  have hne : Kc ≠ Kc₀ := fun h => hnc (h ▸ hca'.1)
  have hkeep : (∃ S', S' ≠ S ∧ S' ∈ st.satsOf Kc₀) ∨ Kc₀.isFivePath :=
    Or.inl ((st.rawCritical_structure (st.isCritical_iff.mp hca'.1).1).2.2 S a w₀ hsat)
  let st' := st.moveSat hsat hkeep hKc hv_anc (Or.inr (by omega)) hx hGvx
  have hmap' : st'.satMap = st.moveSatMap S Kc v x :=
    st.moveSat_satMap hsat hkeep hKc hv_anc (Or.inr (by omega)) hx hGvx
  have hcrit' : st'.IsRawCritical Kc := (st'.isCritical_iff.mp (hmove st' hmap')).1
  have hdeg := RescueState.anchorDeg_moveSat hsat hmap' Kc
  have hdeg_v : st'.anchorDeg Kc v = 2 := by
    have := (hdeg v).1 ⟨rfl, rfl, fun h => hne h.1⟩; omega
  have hdeg_other : ∀ b, b ≠ v → st'.anchorDeg Kc b = st.anchorDeg Kc b := fun b hbv =>
    (hdeg b).2.2 (by simp [hbv, hne])
  have hsinc : st'.compS Kc = st.compS Kc + 2 := by
    have hnot : S ∉ st.satsOf Kc := fun hm => by
      obtain ⟨b, u, hu⟩ := st.mem_satsOf_iff.mp hm
      rw [hsat] at hu; injection hu with hp; exact hne (congrArg Prod.fst hp).symm
    have heq : st'.satsOf Kc = insert S (st.satsOf Kc) := by
      ext X; simp only [st'.mem_satsOf_iff, Set.mem_insert_iff, st.mem_satsOf_iff, hmap']
      by_cases hXS : X = S
      · subst hXS; simp [st.moveSatMap_self]
      · simp [st.moveSatMap_ne Kc v x hXS, hXS]
    rw [RescueState.compS_eq, RescueState.compS_eq, heq,
      Set.ncard_insert_of_notMem hnot (st.finite_satsOf Kc)]
    omega
  have h2inc : st'.twoAnchorCount Kc = st.twoAnchorCount Kc + 1 := by
    have hset : {b : V | Kc.IsAnchor b ∧ st'.anchorDeg Kc b = 2} =
        insert v {b : V | Kc.IsAnchor b ∧ st.anchorDeg Kc b = 2} := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      by_cases hbv : b = v
      · subst hbv; simp [hv_anc, hdeg_v]
      · simp [hbv, hdeg_other b hbv]
    have hnot : v ∉ {b : V | Kc.IsAnchor b ∧ st.anchorDeg Kc b = 2} := by simp [hv1]
    rw [twoAnchorCount_eq_ncard st (st.lemma07.1 Kc hKc),
      twoAnchorCount_eq_ncard st' (st.lemma07.1 Kc hKc), hset,
      Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
  exact ⟨st', hcrit', hdeg_v, hdeg_other, hsinc, h2inc⟩

/-- No component with `≥ 2` `2`-anchors can have a responsible `1`-anchor (incrementing a
`1`-anchor would give `≥ 3` `2`-anchors, contradicting Lemma 11). -/
theorem RescueState.respAnchorCount_eq_zero_of_two_le [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {Kc : HComp G}
    (h2 : 2 ≤ st.twoAnchorCount Kc) : st.respAnchorCount Kc = 0 := by
  have hempty : {v : V | st.IsResponsibleAnchor Kc v} = ∅ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hr
    obtain ⟨st', hcrit', _, _, _, h2inc⟩ := responsible_anchor_increment st hr
    have hKc' := (st'.isRawCritical_iff.mp hcrit').1
    exact (lemma11 st' hKc' (by omega)).2.2.2.2.2 hcrit'
  rw [RescueState.respAnchorCount_eq, hempty, Set.ncard_empty]

/-- Exact Figure-2 classification of every responsible component (`main.tex:1348–1351`, used in
Fact 3):
1. A star center is never responsible.
2. Any responsible edge center has degrees `(1, 1)`, `s(K) = 6`, `6 ≤ effCompOpt`,
   `twoAnchorCount = 0`, and `respAnchorCount ∈ {1, 2}`.
3. Any responsible $5$-path center with `twoAnchorCount = 0` has `respAnchorCount = 1` and
   `s(K) ∈ {6, 8}`.
4. Any responsible $5$-path center with `twoAnchorCount = 1` has either:
   - `respAnchorCount = 1` and `s(K) ∈ {12, 14, 16}` (with `10, 12, 13 ≤ effCompOpt` respectively),
     or
   - `respAnchorCount = 2`, `s(K) = 12`, and `11 ≤ effCompOpt` (degree tuple `(1,1,2,0,0)` or
     `(0,0,2,1,1)`). -/
theorem RescueState.responsible_structure [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc) (hresp : st.IsResponsible Kc) :
    ¬st.IsCritical Kc ∧
    st.twoAnchorCount Kc ≤ 1 ∧
    (∀ e : EdgeComp G, Kc = .edge e →
      st.twoAnchorCount Kc = 0 ∧ st.compS Kc = 6 ∧ 6 ≤ st.effCompOpt Kc ∧
      1 ≤ st.respAnchorCount Kc ∧ st.respAnchorCount Kc ≤ 2) ∧
    (∀ p : FivePathComp G, Kc = .fivePath p →
      (st.twoAnchorCount Kc = 0 →
        st.respAnchorCount Kc = 1 ∧ (st.compS Kc = 6 ∨ st.compS Kc = 8)) ∧
      (st.twoAnchorCount Kc = 1 →
        (st.respAnchorCount Kc = 1 ∧
          ((st.compS Kc = 12 ∧ 10 ≤ st.effCompOpt Kc) ∨
           (st.compS Kc = 14 ∧ 12 ≤ st.effCompOpt Kc) ∨
           (st.compS Kc = 16 ∧ 13 ≤ st.effCompOpt Kc))) ∨
        (st.respAnchorCount Kc = 2 ∧ st.compS Kc = 12 ∧ 11 ≤ st.effCompOpt Kc))) ∧
    (∀ c mSat extraSats hne hcn hmn hcm hextra,
      Kc ≠ .star c mSat extraSats hne hcn hmn hcm hextra) := by
  classical
  have hnc : ¬st.IsCritical Kc := fun hc => st.not_isCritical_and_isResponsible hc hresp
  obtain ⟨v₀, hv₀⟩ := st.isResponsible_iff.mp hresp
  obtain ⟨st₀, hcrit₀, _, _, hsinc₀, h2inc₀⟩ := responsible_anchor_increment st hv₀
  have h2le1 : st.twoAnchorCount Kc ≤ 1 := by
    rcases (st₀.rawCritical_structure hcrit₀).1 with h1 | h2 <;> omega
  have hresp_pos : 1 ≤ st.respAnchorCount Kc := by
    rw [RescueState.respAnchorCount_eq]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hv₀⟩
  refine ⟨hnc, h2le1, ?_, ?_, ?_⟩
  · -- Edge case.
    intro e hEq; subst hEq
    have hKc₀ := (st₀.isRawCritical_iff.mp hcrit₀).1
    have h2zero : st.twoAnchorCount (.edge e) = 0 := by
      rcases (st₀.rawCritical_structure hcrit₀).1 with h1 | h2
      · omega
      · exact absurd hcrit₀ (lemma12_edge st₀ hKc₀ h2).2.2
    obtain ⟨hs8, _, _⟩ := ((lemma13_edge_star st₀).1 e hKc₀ (by omega)).1 hcrit₀
    have hs6 : st.compS (.edge e) = 6 := by omega
    have hdeg11 : st.anchorDeg (.edge e) e.v = 1 ∧ st.anchorDeg (.edge e) e.w = 1 := by
      have hs := st.compS_edge hKc
      have h2e := st.twoAnchorCount_edge e; rw [h2zero] at h2e
      have hvle := st.anchorDeg_le_two (.edge e) e.v
      have hwle := st.anchorDeg_le_two (.edge e) e.w
      split_ifs at h2e <;> omega
    have hge6 : 6 ≤ st.effCompOpt (.edge e) :=
      ((st.edge_opt_bounds hKc).2 (by omega)).trans (st.compOpt_le_effCompOpt (.edge e))
    have hle2 : st.respAnchorCount (.edge e) ≤ 2 := by
      rw [RescueState.respAnchorCount_eq]
      have hsub : {v : V | st.IsResponsibleAnchor (.edge e) v} ⊆ ({e.v, e.w} : Set V) := by
        intro v hv
        have := (st.isResponsibleAnchor_iff.mp hv).2.1
        rwa [HComp.isAnchor_edge_iff, EdgeComp.verts_eq] at this
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    exact ⟨h2zero, hs6, hge6, hresp_pos, hle2⟩
  · -- Five-path case.
    intro p hEq; subst hEq
    have hnd := p.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    -- Necessary condition on `(d₁, d₂, d₃, d₄, d₅)` for each `p.vᵢ` to be a responsible `1`-anchor.
    set d₁ := st.anchorDeg (.fivePath p) p.v₁
    set d₂ := st.anchorDeg (.fivePath p) p.v₂
    set d₃ := st.anchorDeg (.fivePath p) p.v₃
    set d₄ := st.anchorDeg (.fivePath p) p.v₄
    set d₅ := st.anchorDeg (.fivePath p) p.v₅
    have hresp_sub : {v : V | st.IsResponsibleAnchor (.fivePath p) v} ⊆
        ({p.v₁, p.v₂, p.v₃, p.v₄, p.v₅} : Set V) := by
      intro v hv
      have := (st.isResponsibleAnchor_iff.mp hv).2.1
      rwa [HComp.isAnchor_fivePath_iff, FivePathComp.verts_eq] at this
    -- Count of responsible anchors via sum of 5 indicators.
    have hresp_count_eq : st.respAnchorCount (.fivePath p) =
        (if st.IsResponsibleAnchor (.fivePath p) p.v₁ then 1 else 0) +
        (if st.IsResponsibleAnchor (.fivePath p) p.v₂ then 1 else 0) +
        (if st.IsResponsibleAnchor (.fivePath p) p.v₃ then 1 else 0) +
        (if st.IsResponsibleAnchor (.fivePath p) p.v₄ then 1 else 0) +
        (if st.IsResponsibleAnchor (.fivePath p) p.v₅ then 1 else 0) := by
      classical
      let s : Finset V := {p.v₁, p.v₂, p.v₃, p.v₄, p.v₅}
      have heq : {v : V | st.IsResponsibleAnchor (.fivePath p) v} =
          ((s.filter fun v => st.IsResponsibleAnchor (.fivePath p) v) : Set V) := by
        ext v; simp only [Set.mem_ofPred_eq, Finset.coe_filter, s, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hv; exact ⟨by simpa using hresp_sub hv, hv⟩
        · exact fun h => h.2
      rw [RescueState.respAnchorCount_eq, heq, Set.ncard_coe_finset, Finset.card_filter]
      dsimp only [s]
      rw [Finset.sum_insert (by simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2]),
        Finset.sum_insert (by simp [hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2]),
        Finset.sum_insert (by simp [hnd.2.2.1.1, hnd.2.2.1.2]),
        Finset.sum_pair hnd.2.2.2.1]
      omega
    constructor
    · -- `twoAnchorCount = 0`: incrementing a responsible `1`-anchor gives a 1-`2`-anchor Figure-1
      -- tuple: `(0,2,0,0,0)`, `(0,0,0,2,0)`, `(0,0,2,0,0)`, `(1,2,0,0,0)`, or `(0,0,0,2,1)`.
      intro h0
      have hchar0 : ∀ v, st.IsResponsibleAnchor (.fivePath p) v →
          (v = p.v₂ ∧ d₁ = 0 ∧ d₂ = 1 ∧ d₃ = 0 ∧ d₄ = 0 ∧ d₅ = 0) ∨
          (v = p.v₄ ∧ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 ∧ d₄ = 1 ∧ d₅ = 0) ∨
          (v = p.v₃ ∧ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 1 ∧ d₄ = 0 ∧ d₅ = 0) ∨
          (v = p.v₂ ∧ d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 0 ∧ d₄ = 0 ∧ d₅ = 0) ∨
          (v = p.v₄ ∧ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 ∧ d₄ = 1 ∧ d₅ = 1) := by
        intro v hv
        obtain ⟨st', hcrit', hdv', hother', hsinc', h2inc'⟩ := responsible_anchor_increment st hv
        have hKc' := (st'.isRawCritical_iff.mp hcrit').1
        have h13' := lemma13_fivePath st' hKc' (by omega)
        have hv1 : st.anchorDeg (.fivePath p) v = 1 := (st.isResponsibleAnchor_iff.mp hv).2.2.1
        have hv_in : v = p.v₁ ∨ v = p.v₂ ∨ v = p.v₃ ∨ v = p.v₄ ∨ v = p.v₅ := by
          simpa using hresp_sub hv
        have hs' : st'.compS (.fivePath p) = 8 ∨ st'.compS (.fivePath p) = 10 := by
          have := st'.compS_fivePath hKc'; have := h13'.2.2.2
          by_contra h
          exact (h13'.1 (by omega)).2 hcrit'
        rcases hs' with hs8' | hs10'
        · rcases (h13'.2.2.1 hs8').1 hcrit' with
            ⟨_, ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩⟩ | ⟨_, a1, a2, a3, a4, a5⟩
          · have hveq : v = p.v₂ := by
              rcases hv_in with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
            subst hveq
            exact Or.inl ⟨rfl, by have := hother' p.v₁ hnd.1.1; omega, hv1,
              by have := hother' p.v₃ (Ne.symm hnd.2.1.1); omega,
              by have := hother' p.v₄ (Ne.symm hnd.2.1.2.1); omega,
              by have := hother' p.v₅ (Ne.symm hnd.2.1.2.2); omega⟩
          · have hveq : v = p.v₄ := by
              rcases hv_in with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
            subst hveq
            exact Or.inr (Or.inl ⟨rfl,
              by have := hother' p.v₁ hnd.1.2.2.1; omega,
              by have := hother' p.v₂ hnd.2.1.2.1; omega,
              by have := hother' p.v₃ hnd.2.2.1.1; omega, hv1,
              by have := hother' p.v₅ (Ne.symm hnd.2.2.2.1); omega⟩)
          · have hveq : v = p.v₃ := by
              rcases hv_in with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
            subst hveq
            exact Or.inr (Or.inr (Or.inl ⟨rfl,
              by have := hother' p.v₁ hnd.1.2.1; omega,
              by have := hother' p.v₂ hnd.2.1.1; omega, hv1,
              by have := hother' p.v₄ (Ne.symm hnd.2.2.1.1); omega,
              by have := hother' p.v₅ (Ne.symm hnd.2.2.1.2); omega⟩))
        · obtain ⟨_, ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩⟩ := (h13'.2.1 hs10').1 hcrit'
          · have hveq : v = p.v₂ := by
              rcases hv_in with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
            subst hveq
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
              by have := hother' p.v₁ hnd.1.1; omega, hv1,
              by have := hother' p.v₃ (Ne.symm hnd.2.1.1); omega,
              by have := hother' p.v₄ (Ne.symm hnd.2.1.2.1); omega,
              by have := hother' p.v₅ (Ne.symm hnd.2.1.2.2); omega⟩)))
          · have hveq : v = p.v₄ := by
              rcases hv_in with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
            subst hveq
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
              by have := hother' p.v₁ hnd.1.2.2.1; omega,
              by have := hother' p.v₂ hnd.2.1.2.1; omega,
              by have := hother' p.v₃ hnd.2.2.1.1; omega, hv1,
              by have := hother' p.v₅ (Ne.symm hnd.2.2.2.1); omega⟩)))
      have huniq : ∀ v, st.IsResponsibleAnchor (.fivePath p) v → v = v₀ := by
        intro v hv
        rcases hchar0 v₀ hv₀ with ⟨rfl, a1, a2, a3, a4, a5⟩ | ⟨rfl, a1, a2, a3, a4, a5⟩ |
          ⟨rfl, a1, a2, a3, a4, a5⟩ | ⟨rfl, a1, a2, a3, a4, a5⟩ | ⟨rfl, a1, a2, a3, a4, a5⟩ <;>
        rcases hchar0 v hv with ⟨rfl, b1, b2, b3, b4, b5⟩ | ⟨rfl, b1, b2, b3, b4, b5⟩ |
          ⟨rfl, b1, b2, b3, b4, b5⟩ | ⟨rfl, b1, b2, b3, b4, b5⟩ | ⟨rfl, b1, b2, b3, b4, b5⟩ <;>
        first | rfl | omega
      have hrc1 : st.respAnchorCount (.fivePath p) = 1 := by
        have hset : {v : V | st.IsResponsibleAnchor (.fivePath p) v} = {v₀} := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨huniq v, fun h => h ▸ hv₀⟩
        rw [RescueState.respAnchorCount_eq, hset, Set.ncard_singleton]
      have hs68 : st.compS (.fivePath p) = 6 ∨ st.compS (.fivePath p) = 8 := by
        have hs := st.compS_fivePath hKc
        rcases hchar0 v₀ hv₀ with ⟨_, a1, a2, a3, a4, a5⟩ | ⟨_, a1, a2, a3, a4, a5⟩ |
          ⟨_, a1, a2, a3, a4, a5⟩ | ⟨_, a1, a2, a3, a4, a5⟩ | ⟨_, a1, a2, a3, a4, a5⟩ <;> omega
      exact ⟨hrc1, hs68⟩
    · -- `twoAnchorCount = 1`: incrementing a responsible `1`-anchor gives a 2-`2`-anchor Figure-1
      -- tuple (`s' ∈ {14, 16, 18}`, so `s ∈ {12, 14, 16}`).
      intro h1
      have h13 := lemma13_fivePath st hKc h1
      have hs_ge12 : 12 ≤ st.compS (.fivePath p) := by
        have hKc₀ := (st₀.isRawCritical_iff.mp hcrit₀).1
        have h12₀ := lemma12_fivePath st₀ hKc₀ (by omega)
        have hs₀14 : 14 ≤ st₀.compS (.fivePath p) := by
          have := st₀.compS_fivePath hKc₀
          by_contra hlt; exact (h12₀.1 (by omega)).2 hcrit₀
        omega
      -- Better: inspect `s ∈ {12, 14, 16}` via `h13.1 hs_ge12`.
      have hs_cases := (h13.1 hs_ge12).1
      -- For `s = 16` or `s = 14`: incrementing ANY responsible `1`-anchor `v` must produce
      -- `d₂' = 2 ∧ d₄' = 2` (by Lemma 12), so `v` is uniquely determined (whichever of `v₂, v₄`
      -- has `d = 1`)!
      rcases hs_cases with ⟨hs12, hopt10⟩ | ⟨hs14, hopt12⟩ | ⟨hs16, hopt13⟩
      · -- `s = 12`: check if `(1,1,2,0,0)` or `(0,0,2,1,1)` vs at most 1 responsible anchor!
        have hchar12 : ∀ v, st.IsResponsibleAnchor (.fivePath p) v →
            let f := fun x : V => if x = v then 1 else 0
            IsFig1FourteenTuple (d₁ + f p.v₁) (d₂ + f p.v₂) (d₃ + f p.v₃)
              (d₄ + f p.v₄) (d₅ + f p.v₅) := by
          intro v hv
          obtain ⟨st', hcrit', hdv', hother', hsinc', h2inc'⟩ :=
            responsible_anchor_increment st hv
          have hKc' := (st'.isRawCritical_iff.mp hcrit').1
          have h12' := lemma12_fivePath st' hKc' (by omega)
          have hfig' := ((h12'.2.2.2.1 (by omega)).1 hcrit').2
          have hv1 : st.anchorDeg (.fivePath p) v = 1 := (st.isResponsibleAnchor_iff.mp hv).2.2.1
          have hupd : ∀ x, st'.anchorDeg (.fivePath p) x =
              st.anchorDeg (.fivePath p) x + (if x = v then 1 else 0) := by
            intro x; by_cases hxv : x = v
            · subst hxv; simp [hdv', hv1]
            · simp [hxv, hother' x hxv]
          simpa only [hupd] using hfig'
        have hd1 := st.anchorDeg_le_two (.fivePath p) p.v₁
        have hd2 := st.anchorDeg_le_two (.fivePath p) p.v₂
        have hd3 := st.anchorDeg_le_two (.fivePath p) p.v₃
        have hd4 := st.anchorDeg_le_two (.fivePath p) p.v₄
        have hd5 := st.anchorDeg_le_two (.fivePath p) p.v₅
        have hsum4 : d₁ + d₂ + d₃ + d₄ + d₅ = 4 := by
          have := st.compS_fivePath hKc; omega
        have h2cnt := st.twoAnchorCount_fivePath p; rw [h1] at h2cnt
        -- Check whether `(d₁,d₂,d₃,d₄,d₅)` is `(1,1,2,0,0)` or `(0,0,2,1,1)`!
        by_cases h112 : (d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 2 ∧ d₄ = 0 ∧ d₅ = 0) ∨
            (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 2 ∧ d₄ = 1 ∧ d₅ = 1)
        · -- Here `11 ≤ opt` (`P_{v₃}` + bridge `[v₁,v₂]` or `[v₄,v₅]`), and `respCount ∈ {1, 2}`!
          have hv₃ : p.v₃ ∈ (HComp.fivePath p).verts := by
            simp [HComp.verts_fivePath, FivePathComp.verts_eq]
          have hopt11 : 11 ≤ st.effCompOpt (.fivePath p) := by
            refine le_trans ?_ (st.compOpt_le_effCompOpt (.fivePath p))
            rcases h112 with ⟨a1, a2, a3, _, _⟩ | ⟨_, _, a3, a4, a5⟩
            · exact fivePath_opt_ge_11_of_P_and_bridge st hKc hv₃ a3 p.toSubgraph_adj₁₂
                ⟨Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1⟩ (by omega) (by omega)
            · exact fivePath_opt_ge_11_of_P_and_bridge st hKc hv₃ a3 p.toSubgraph_adj₄₅
                ⟨hnd.2.2.1.1, hnd.2.2.1.2⟩ (by omega) (by omega)
          have hle2 : st.respAnchorCount (.fivePath p) ≤ 2 := by
            have hnot_deg1 : ∀ v, st.anchorDeg (.fivePath p) v ≠ 1 →
                ¬st.IsResponsibleAnchor (.fivePath p) v := fun v hn hr =>
              hn (st.isResponsibleAnchor_iff.mp hr).2.2.1
            rcases h112 with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩
            · have n3 := hnot_deg1 p.v₃ (by omega)
              have n4 := hnot_deg1 p.v₄ (by omega)
              have n5 := hnot_deg1 p.v₅ (by omega)
              rw [hresp_count_eq]; simp only [n3, n4, n5, ↓reduceIte]; split_ifs <;> omega
            · have n1 := hnot_deg1 p.v₁ (by omega)
              have n2 := hnot_deg1 p.v₂ (by omega)
              have n3 := hnot_deg1 p.v₃ (by omega)
              rw [hresp_count_eq]; simp only [n1, n2, n3, ↓reduceIte]; split_ifs <;> omega
          by_cases hrc2 : st.respAnchorCount (.fivePath p) = 2
          · exact Or.inr ⟨hrc2, hs12, hopt11⟩
          · exact Or.inl ⟨by omega, Or.inl ⟨hs12, by omega⟩⟩
        · -- Not `(1,1,2,0,0)` or `(0,0,2,1,1)`: AT MOST ONE vertex `v` satisfies `hchar12`!
          have hrc1 : st.respAnchorCount (.fivePath p) = 1 := by
            have h1_le := hresp_pos
            -- Show no two distinct `vᵢ, vⱼ` can BOTH satisfy `d = 1` and `hchar12`!
            have hno2 : ∀ (b₁ b₂ b₃ b₄ b₅ : Prop) [Decidable b₁] [Decidable b₂] [Decidable b₃]
                [Decidable b₄] [Decidable b₅],
                (b₁ → d₁ = 1 ∧ IsFig1FourteenTuple (d₁ + 1) d₂ d₃ d₄ d₅) →
                (b₂ → d₂ = 1 ∧ IsFig1FourteenTuple d₁ (d₂ + 1) d₃ d₄ d₅) →
                (b₃ → d₃ = 1 ∧ IsFig1FourteenTuple d₁ d₂ (d₃ + 1) d₄ d₅) →
                (b₄ → d₄ = 1 ∧ IsFig1FourteenTuple d₁ d₂ d₃ (d₄ + 1) d₅) →
                (b₅ → d₅ = 1 ∧ IsFig1FourteenTuple d₁ d₂ d₃ d₄ (d₅ + 1)) →
                (if b₁ then 1 else 0) + (if b₂ then 1 else 0) + (if b₃ then 1 else 0) +
                (if b₄ then 1 else 0) + (if b₅ then 1 else 0) ≤ 1 := by
              intro b₁ b₂ b₃ b₄ b₅ _ _ _ _ _ hb1 hb2 hb3 hb4 hb5
              -- Any pair `(bᵢ, bⱼ)` with `i < j` forces two `IsFig1FourteenTuple`s on `(d₁..d₅)`.
              have hp12 : ¬(b₁ ∧ b₂) := fun ⟨x, y⟩ => by
                have fx := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb1 x).2
                have fy := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb2 y).2
                have hx1 := (hb1 x).1; have hy2 := (hb2 y).1
                rcases fx with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
                rcases fy with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
              have hp13 : ¬(b₁ ∧ b₃) := fun ⟨x, y⟩ => by
                have fx := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb1 x).2
                have fy := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb3 y).2
                have hx1 := (hb1 x).1; have hy3 := (hb3 y).1
                rcases fx with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
                rcases fy with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
              have hp14 : ¬(b₁ ∧ b₄) := fun ⟨x, y⟩ => by
                have fx := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb1 x).2
                have fy := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb4 y).2
                have hx1 := (hb1 x).1; have hy4 := (hb4 y).1
                rcases fx with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
                rcases fy with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
              have hp15 : ¬(b₁ ∧ b₅) := fun ⟨x, y⟩ => by
                have fx := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb1 x).2
                have fy := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb5 y).2
                have hx1 := (hb1 x).1; have hy5 := (hb5 y).1
                rcases fx with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
                rcases fy with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
              have hp23 : ¬(b₂ ∧ b₃) := fun ⟨x, y⟩ => by
                have fx := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb2 x).2
                have fy := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb3 y).2
                have hx2 := (hb2 x).1; have hy3 := (hb3 y).1
                rcases fx with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
                rcases fy with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
              have hp24 : ¬(b₂ ∧ b₄) := fun ⟨x, y⟩ => by
                have fx := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb2 x).2
                have fy := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb4 y).2
                have hx2 := (hb2 x).1; have hy4 := (hb4 y).1
                rcases fx with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
                rcases fy with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
              have hp25 : ¬(b₂ ∧ b₅) := fun ⟨x, y⟩ => by
                have fx := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb2 x).2
                have fy := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb5 y).2
                have hx2 := (hb2 x).1; have hy5 := (hb5 y).1
                rcases fx with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
                rcases fy with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
              have hp34 : ¬(b₃ ∧ b₄) := fun ⟨x, y⟩ => by
                have fx := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb3 x).2
                have fy := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb4 y).2
                have hx3 := (hb3 x).1; have hy4 := (hb4 y).1
                rcases fx with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
                rcases fy with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
              have hp35 : ¬(b₃ ∧ b₅) := fun ⟨x, y⟩ => by
                have fx := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb3 x).2
                have fy := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb5 y).2
                have hx3 := (hb3 x).1; have hy5 := (hb5 y).1
                rcases fx with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
                rcases fy with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
              have hp45 : ¬(b₄ ∧ b₅) := fun ⟨x, y⟩ => by
                have fx := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb4 x).2
                have fy := (isFig1FourteenTuple_iff _ _ _ _ _).mp (hb5 y).2
                have hx4 := (hb4 x).1; have hy5 := (hb5 y).1
                rcases fx with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
                rcases fy with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
              by_cases c1 : b₁ <;> by_cases c2 : b₂ <;> by_cases c3 : b₃ <;>
                by_cases c4 : b₄ <;> by_cases c5 : b₅ <;>
                simp only [c1, c2, c3, c4, c5, ↓reduceIte] <;>
                first | omega | (exfalso; grind)
            have hle1 : st.respAnchorCount (.fivePath p) ≤ 1 := by
              rw [hresp_count_eq]
              refine hno2 _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
              · intro h; refine ⟨(st.isResponsibleAnchor_iff.mp h).2.2.1, ?_⟩
                simpa [Ne.symm hnd.1.1, Ne.symm hnd.1.2.1, Ne.symm hnd.1.2.2.1,
                  Ne.symm hnd.1.2.2.2] using hchar12 p.v₁ h
              · intro h; refine ⟨(st.isResponsibleAnchor_iff.mp h).2.2.1, ?_⟩
                simpa [hnd.1.1, Ne.symm hnd.2.1.1, Ne.symm hnd.2.1.2.1,
                  Ne.symm hnd.2.1.2.2] using hchar12 p.v₂ h
              · intro h; refine ⟨(st.isResponsibleAnchor_iff.mp h).2.2.1, ?_⟩
                simpa [hnd.1.2.1, hnd.2.1.1, Ne.symm hnd.2.2.1.1,
                  Ne.symm hnd.2.2.1.2] using hchar12 p.v₃ h
              · intro h; refine ⟨(st.isResponsibleAnchor_iff.mp h).2.2.1, ?_⟩
                simpa [hnd.1.2.2.1, hnd.2.1.2.1, hnd.2.2.1.1,
                  Ne.symm hnd.2.2.2.1] using hchar12 p.v₄ h
              · intro h; refine ⟨(st.isResponsibleAnchor_iff.mp h).2.2.1, ?_⟩
                simpa [hnd.1.2.2.2, hnd.2.1.2.2, hnd.2.2.1.2,
                  hnd.2.2.2.1] using hchar12 p.v₅ h
            omega
          exact Or.inl ⟨hrc1, Or.inl ⟨hs12, hopt10.trans (st.compOpt_le_effCompOpt _)⟩⟩
      · -- `s = 14`: incrementing `v` gives `s' = 16`, so `d₂' = 2 ∧ d₄' = 2`!
        have huniq : ∀ v, st.IsResponsibleAnchor (.fivePath p) v → v = v₀ := by
          have h24 : ∀ v, st.IsResponsibleAnchor (.fivePath p) v →
              (v = p.v₂ ∧ d₂ = 1 ∧ d₄ = 2) ∨ (v = p.v₄ ∧ d₂ = 2 ∧ d₄ = 1) := by
            intro v hv
            obtain ⟨st', hcrit', hdv', hother', hsinc', h2inc'⟩ :=
              responsible_anchor_increment st hv
            have hKc' := (st'.isRawCritical_iff.mp hcrit').1
            obtain ⟨_, hd2', hd4'⟩ :=
              ((lemma12_fivePath st' hKc' (by omega)).2.2.1 (by omega)).1 hcrit'
            have hv1 := (st.isResponsibleAnchor_iff.mp hv).2.2.1
            by_cases h2 : v = p.v₂
            · subst h2
              exact Or.inl ⟨rfl, hv1, by have := hother' p.v₄ (Ne.symm hnd.2.1.2.1); omega⟩
            · by_cases h4 : v = p.v₄
              · subst h4; exact Or.inr ⟨rfl, by have := hother' p.v₂ hnd.2.1.2.1; omega, hv1⟩
              · exfalso
                have e2 := hother' p.v₂ (Ne.symm h2)
                have e4 := hother' p.v₄ (Ne.symm h4)
                have h2cnt := st.twoAnchorCount_fivePath p; rw [h1] at h2cnt
                have h2e : st.anchorDeg (.fivePath p) p.v₂ = 2 := by omega
                have h4e : st.anchorDeg (.fivePath p) p.v₄ = 2 := by omega
                simp only [h2e, h4e, ↓reduceIte] at h2cnt; omega
          intro v hv
          rcases h24 v₀ hv₀ with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
            rcases h24 v hv with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> first | rfl | omega
        have hrc1 : st.respAnchorCount (.fivePath p) = 1 := by
          have hset : {v : V | st.IsResponsibleAnchor (.fivePath p) v} = {v₀} := by
            ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            exact ⟨huniq v, fun h => h ▸ hv₀⟩
          rw [RescueState.respAnchorCount_eq, hset, Set.ncard_singleton]
        exact Or.inl ⟨hrc1, Or.inr (Or.inl ⟨hs14, hopt12.trans (st.compOpt_le_effCompOpt _)⟩)⟩
      · -- `s = 16`: incrementing `v` gives `s' = 18`, so `d₂' = 2 ∧ d₄' = 2`!
        have huniq : ∀ v, st.IsResponsibleAnchor (.fivePath p) v → v = v₀ := by
          have h24 : ∀ v, st.IsResponsibleAnchor (.fivePath p) v →
              (v = p.v₂ ∧ d₂ = 1 ∧ d₄ = 2) ∨ (v = p.v₄ ∧ d₂ = 2 ∧ d₄ = 1) := by
            intro v hv
            obtain ⟨st', hcrit', hdv', hother', hsinc', h2inc'⟩ :=
              responsible_anchor_increment st hv
            have hKc' := (st'.isRawCritical_iff.mp hcrit').1
            obtain ⟨_, _, hd2', _, hd4', _⟩ :=
              ((lemma12_fivePath st' hKc' (by omega)).2.1 (by omega)).1 hcrit'
            have hv1 := (st.isResponsibleAnchor_iff.mp hv).2.2.1
            by_cases h2 : v = p.v₂
            · subst h2
              exact Or.inl ⟨rfl, hv1, by have := hother' p.v₄ (Ne.symm hnd.2.1.2.1); omega⟩
            · by_cases h4 : v = p.v₄
              · subst h4; exact Or.inr ⟨rfl, by have := hother' p.v₂ hnd.2.1.2.1; omega, hv1⟩
              · exfalso
                have e2 := hother' p.v₂ (Ne.symm h2)
                have e4 := hother' p.v₄ (Ne.symm h4)
                have h2cnt := st.twoAnchorCount_fivePath p; rw [h1] at h2cnt
                have h2e : st.anchorDeg (.fivePath p) p.v₂ = 2 := by omega
                have h4e : st.anchorDeg (.fivePath p) p.v₄ = 2 := by omega
                simp only [h2e, h4e, ↓reduceIte] at h2cnt; omega
          intro v hv
          rcases h24 v₀ hv₀ with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
            rcases h24 v hv with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> first | rfl | omega
        have hrc1 : st.respAnchorCount (.fivePath p) = 1 := by
          have hset : {v : V | st.IsResponsibleAnchor (.fivePath p) v} = {v₀} := by
            ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            exact ⟨huniq v, fun h => h ▸ hv₀⟩
          rw [RescueState.respAnchorCount_eq, hset, Set.ncard_singleton]
        exact Or.inl ⟨hrc1, Or.inr (Or.inr ⟨hs16, hopt13.trans (st.compOpt_le_effCompOpt _)⟩)⟩
  · -- Star case: impossible!
    intro c mSat extraSats hne hcn hmn hcm hextra hEq
    subst hEq
    have hKc₀ := (st₀.isRawCritical_iff.mp hcrit₀).1
    have h1 : st₀.twoAnchorCount (.star c mSat extraSats hne hcn hmn hcm hextra) = 1 := by
      have hle := st₀.twoAnchorCount_star c mSat extraSats hne hcn hmn hcm hextra
      rcases (st₀.rawCritical_structure hcrit₀).1 with h1 | h2
      · exact h1
      · rw [hle] at h2; split_ifs at h2; omega
    exact ((lemma13_edge_star st₀).2 c mSat extraSats hne hcn hmn hcm hextra hKc₀ h1).2.2 hcrit₀

end Figure2Classification

end Papers.arxiv_2304_12779
