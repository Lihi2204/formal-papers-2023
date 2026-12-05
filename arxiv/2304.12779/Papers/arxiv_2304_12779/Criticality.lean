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

public import Papers.arxiv_2304_12779.CriticalClass13

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Criticality, Satellite Moves, and Lemma 14 (Definitions 9–10, Lemma 14)

This module formalizes **Definitions 9–10 (`def09`–`def10`, `main.tex:1227, 1233`)** and
**Lemma 14 (`lemma14`, `main.tex:1312`)** of Gong–Chen–Lin–Zhan (`arXiv:2304.12779`), together with
the `RescueState.ofSatMap` / `RescueState.moveSat` builders, effective criticality
(`RescueState.IsCritical`), and effective component optimum (`RescueState.effCompOpt`). See
`Responsibility.lean` for **Fact 2**, **Definition 11**, and the Figure-2 classification.

## Main definitions

- `RescueState.IsRawCriticalAnchor`, `RescueState.IsRawCriticalSat`: raw-critical `2`-anchors and
  satellites before Lemma 14 reclassification.
- `RescueState.moveSatMap`, `RescueState.moveSat`: moving a satellite element `S` to a `0`- or
  `1`-anchor `v` (Definition 10).
- `RescueState.HasLemma14Shortcut`: the internal-edge shortcut occurring in structures `#1`, `A`,
  and `B` of Figure 1 (Fact 2(3) and Lemma 14).
- `RescueState.IsCritical`, `RescueState.IsCriticalAnchor`, `RescueState.IsCriticalSat`:
  effective criticality after Lemma 14 (`main.tex:1343–1346`, Definition 9).
- `RescueState.effCompOpt`: effective component optimum (`opt (G.induce (compVerts Kc))` under a
  Lemma 14 shortcut, `compOpt Kc` otherwise).

## Main results

- `RescueState.ofSatMap`: general builder of a new `RescueState` preserving `maxPCCWeight`.
- `lemma14`: **Lemma 14** (`s(K) = 8, 7 ≤ opt(G[V(K)])` for `#1`; `s(K) = 14, 12 ≤ opt(G[V(K)])`
  for `A`/`B`).
- `RescueState.non_critical_ratio_lt`: every non-critical center satisfies
  `11 * compS < 14 * effCompOpt`.
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section StateBuilders

variable {V : Type*}

/-- Two `RescueState` values with the same `satMap` are equal. -/
theorem RescueState.eq_of_satMap_eq {G : SimpleGraph V} {res : Phase1Result G}
    {st₁ st₂ : RescueState res} (h : st₁.satMap = st₂.satMap) : st₁ = st₂ := by
  cases st₁; cases st₂
  simp only [RescueState.mk.injEq]
  exact h

/-- Any satellite map satisfying the four structural invariants of `RescueState` defines a valid
path-cycle cover of `res.step21Graph`. -/
theorem rescueGraphOfSatMap_isPathCycleCover [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (f : HComp G → Option (HComp G × V × V))
    (hsat : ∀ S Kc a w, f S = some (Kc, a, w) → S ∈ res.comps ∧ S.isBad)
    (hcen : ∀ S Kc a w, f S = some (Kc, a, w) →
      Kc ∈ res.comps ∧ S ≠ Kc ∧ ¬Kc.isTriangle ∧ f Kc = none)
    (hedge : ∀ S Kc a w, f S = some (Kc, a, w) → Kc.IsAnchor a ∧ w ∈ S.verts ∧ G.Adj a w)
    (hdeg : ∀ Kc a, ({S : HComp G | ∃ w, f S = some (Kc, a, w)}).ncard ≤ 2) :
    IsPathCycleCover res.step21Graph (rescueGraphOfSatMap f) := by
  classical
  refine isPathCycleCover_iff.mpr ⟨?_, ?_⟩
  · intro u v huv
    obtain ⟨_, S, Kc, a, w, hf, huv⟩ := (rescueGraphOfSatMap_adj_iff f u v).mp huv
    have hS := hsat S Kc a w hf
    have hK := hcen S Kc a w hf
    have he := hedge S Kc a w hf
    rw [res.step21Graph_adj_iff]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he.2.2, Kc, hK.1, S, hS.1, hK.2.1.symm, HComp.mem_verts_of_isAnchor he.1, he.2.1,
        Or.inr hS.2⟩
    · exact ⟨he.2.2.symm, S, hS.1, Kc, hK.1, hK.2.1, he.2.1, HComp.mem_verts_of_isAnchor he.1,
        Or.inl hS.2⟩
  · intro x
    by_cases hsat_x : ∃ S Kc a w, f S = some (Kc, a, w) ∧ x ∈ S.verts
    · obtain ⟨S, Kc, a, w, hf, hxS⟩ := hsat_x
      have hS := hsat S Kc a w hf
      have hsub : (rescueGraphOfSatMap f).neighborSet x ⊆ {a} := by
        intro y hy
        obtain ⟨_, S', Kc', a', w', hf', hxy⟩ := (rescueGraphOfSatMap_adj_iff f x y).mp hy
        have hS' := hsat S' Kc' a' w' hf'
        have hK' := hcen S' Kc' a' w' hf'
        have he' := hedge S' Kc' a' w' hf'
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso
          have hne : S ≠ Kc' := fun h => by rw [h, hK'.2.2.2] at hf; cases hf
          exact Set.disjoint_left.mp (res.disjoint_comps hS.1 hK'.1 hne) hxS
            (HComp.mem_verts_of_isAnchor he'.1)
        · have hEq : S = S' := by
            by_contra hne
            exact Set.disjoint_left.mp (res.disjoint_comps hS.1 hS'.1 hne) hxS he'.2.1
          subst hEq
          rw [hf] at hf'
          injection hf' with hp
          exact Set.mem_singleton_iff.mpr (congrArg (fun t => t.2.1) hp).symm
      exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])).trans
        (by omega)
    · by_cases hcen_x : ∃ Kc ∈ res.comps, f Kc = none ∧ x ∈ Kc.verts
      · obtain ⟨Kc, hKc, hfKc, hxKc⟩ := hcen_x
        let Sset : Set (HComp G) := {S : HComp G | ∃ w, f S = some (Kc, x, w)}
        have hfinS : Sset.Finite :=
          (List.finite_toSet res.comps).subset fun S ⟨w, h⟩ => (hsat S Kc x w h).1
        have hsub_img : (rescueGraphOfSatMap f).neighborSet x ⊆
            (fun S : HComp G => match f S with | some t => t.2.2 | none => x) '' Sset := by
          intro y hy
          obtain ⟨_, S', Kc', a', w', hf', hxy⟩ := (rescueGraphOfSatMap_adj_iff f x y).mp hy
          have hS' := hsat S' Kc' a' w' hf'
          have hK' := hcen S' Kc' a' w' hf'
          have he' := hedge S' Kc' a' w' hf'
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hEq : Kc = Kc' := by
              by_contra hne
              exact Set.disjoint_left.mp (res.disjoint_comps hKc hK'.1 hne) hxKc
                (HComp.mem_verts_of_isAnchor he'.1)
            subst hEq
            exact ⟨S', ⟨y, hf'⟩, by simp [hf']⟩
          · exact absurd ⟨S', Kc', y, x, hf', he'.2.1⟩ hsat_x
        exact ((Set.ncard_le_ncard hsub_img (hfinS.image _)).trans
          (Set.ncard_image_le hfinS)).trans (hdeg Kc x)
      · have hempty : (rescueGraphOfSatMap f).neighborSet x = ∅ := by
          ext y
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hy
          obtain ⟨_, S', Kc', a', w', hf', hxy⟩ := (rescueGraphOfSatMap_adj_iff f x y).mp hy
          have hK' := hcen S' Kc' a' w' hf'
          have he' := hedge S' Kc' a' w' hf'
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcen_x ⟨Kc', hK'.1, hK'.2.2.2, HComp.mem_verts_of_isAnchor he'.1⟩
          · exact hsat_x ⟨S', Kc', y, x, hf', he'.2.1⟩
        rw [hempty, Set.ncard_empty]
        omega

/-- General constructor for a new `RescueState` from a satellite map `f` preserving saturation of
every bad component saturated by an existing `st : RescueState res`. -/
def RescueState.ofSatMap [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (f : HComp G → Option (HComp G × V × V))
    (hsat : ∀ S Kc a w, f S = some (Kc, a, w) → S ∈ res.comps ∧ S.isBad)
    (hcen : ∀ S Kc a w, f S = some (Kc, a, w) →
      Kc ∈ res.comps ∧ S ≠ Kc ∧ ¬Kc.isTriangle ∧ f Kc = none)
    (hedge : ∀ S Kc a w, f S = some (Kc, a, w) → Kc.IsAnchor a ∧ w ∈ S.verts ∧ G.Adj a w)
    (hdeg : ∀ Kc a, ({S : HComp G | ∃ w, f S = some (Kc, a, w)}).ncard ≤ 2)
    (hpres : ∀ B ∈ res.comps, B.isBad →
      Saturates st.rescueGraph B → Saturates (rescueGraphOfSatMap f) B) :
    RescueState res where
  satMap := f
  sat_mem_bad := hsat
  center_valid := hcen
  edge_valid := hedge
  anchor_deg_le_two := hdeg
  max_weight := by
    have hpcc := rescueGraphOfSatMap_isPathCycleCover f hsat hcen hedge hdeg
    have hle : pccWeight res (rescueGraphOfSatMap f) ≤ maxPCCWeight res :=
      pccWeight_le_maxPCCWeight res hpcc
    have hge : maxPCCWeight res ≤ pccWeight res (rescueGraphOfSatMap f) := by
      rw [← st.max_weight, pccWeight_eq, pccWeight_eq]
      refine Set.ncard_le_ncard ?_
        ((List.finite_toSet res.comps).subset fun _ h => h.1)
      intro B ⟨hB, hbad, hsatB⟩
      exact ⟨hB, hbad, hpres B hB hbad (st.rescueGraph_eq.symm ▸ hsatB)⟩
    exact le_antisymm hle hge

/-- Every `2`-anchor `a` of a center `Kc` supports a satellite `S' ≠ S` for any `S`. -/
theorem RescueState.exists_other_sat_of_twoAnchor {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (S : HComp G) {Kc : HComp G} {a : V}
    (hdeg : st.anchorDeg Kc a = 2) :
    ∃ S' w', S' ≠ S ∧ st.satMap S' = some (Kc, a, w') := by
  have hgt : 1 < (st.anchorSats Kc a).ncard := by rw [← RescueState.anchorDeg_eq]; omega
  obtain ⟨S₁, h1, S₂, h2, hne⟩ := (Set.one_lt_ncard (st.finite_anchorSats Kc a)).mp hgt
  by_cases hS1 : S₁ = S
  · obtain ⟨w₂, hsat₂⟩ := st.mem_anchorSats_iff.mp h2
    exact ⟨S₂, w₂, fun h => hne (hS1.trans h.symm), hsat₂⟩
  · obtain ⟨w₁, hsat₁⟩ := st.mem_anchorSats_iff.mp h1
    exact ⟨S₁, w₁, hS1, hsat₁⟩

/-- Complete Figure-1 structural summary of any raw-critical component `Kc` (combining Lemmas
10–13). -/
theorem RescueState.rawCritical_structure [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hcrit : st.IsRawCritical Kc) :
    (st.twoAnchorCount Kc = 1 ∨ st.twoAnchorCount Kc = 2) ∧
    (∃ a, Kc.IsAnchor a ∧ st.anchorDeg Kc a = 2) ∧
    (∀ S a w, st.satMap S = some (Kc, a, w) → ∃ S', S' ≠ S ∧ S' ∈ st.satsOf Kc) := by
  have hKc := (st.isRawCritical_iff.mp hcrit).1
  have hcnt : st.twoAnchorCount Kc = 1 ∨ st.twoAnchorCount Kc = 2 := by
    by_contra h
    have h0or3 : st.twoAnchorCount Kc = 0 ∨ 3 ≤ st.twoAnchorCount Kc := by omega
    rcases h0or3 with h0 | h3
    · exact (lemma10 st hKc h0).2 hcrit
    · exact (lemma11 st hKc h3).2.2.2.2.2 hcrit
  have hpos : 0 < st.twoAnchorCount Kc := by omega
  have hex_a : ∃ a, Kc.IsAnchor a ∧ st.anchorDeg Kc a = 2 := by
    cases Kc with
    | triangle v w u hnd h1 h2 h3 =>
      exact absurd (HComp.isTriangle_triangle v w u hnd h1 h2 h3) (st.lemma07.1 _ hKc)
    | star c mSat extraSats hne hcn hmn hcm hextra =>
      rw [st.twoAnchorCount_star] at hpos
      have hd : st.anchorDeg (.star c mSat extraSats hne hcn hmn hcm hextra) c = 2 := by
        split_ifs at hpos with h <;> [exact h; omega]
      exact ⟨c, HComp.isAnchor_star_iff.mpr rfl, hd⟩
    | edge e =>
      rw [st.twoAnchorCount_edge] at hpos
      by_cases hv : st.anchorDeg (.edge e) e.v = 2
      · exact ⟨e.v, HComp.isAnchor_edge_iff.mpr (by simp [EdgeComp.verts_eq]), hv⟩
      · have hw : st.anchorDeg (.edge e) e.w = 2 := by
          simp only [hv, ↓reduceIte, zero_add] at hpos
          split_ifs at hpos with h <;> [exact h; omega]
        exact ⟨e.w, HComp.isAnchor_edge_iff.mpr (by simp [EdgeComp.verts_eq]), hw⟩
    | fivePath p =>
      rw [st.twoAnchorCount_fivePath] at hpos
      by_contra hall
      push Not at hall
      have h1 : st.anchorDeg (.fivePath p) p.v₁ ≠ 2 :=
        hall p.v₁ (HComp.isAnchor_fivePath_iff.mpr (by simp [FivePathComp.verts_eq]))
      have h2 : st.anchorDeg (.fivePath p) p.v₂ ≠ 2 :=
        hall p.v₂ (HComp.isAnchor_fivePath_iff.mpr (by simp [FivePathComp.verts_eq]))
      have h3 : st.anchorDeg (.fivePath p) p.v₃ ≠ 2 :=
        hall p.v₃ (HComp.isAnchor_fivePath_iff.mpr (by simp [FivePathComp.verts_eq]))
      have h4 : st.anchorDeg (.fivePath p) p.v₄ ≠ 2 :=
        hall p.v₄ (HComp.isAnchor_fivePath_iff.mpr (by simp [FivePathComp.verts_eq]))
      have h5 : st.anchorDeg (.fivePath p) p.v₅ ≠ 2 :=
        hall p.v₅ (HComp.isAnchor_fivePath_iff.mpr (by simp [FivePathComp.verts_eq]))
      simp only [h1, h2, h3, h4, h5, ↓reduceIte] at hpos
      omega
  obtain ⟨a, ha_anc, ha_deg⟩ := hex_a
  refine ⟨hcnt, ⟨a, ha_anc, ha_deg⟩, ?_⟩
  intro S a' w hsat
  obtain ⟨S', w', hS'ne, hsat'⟩ := st.exists_other_sat_of_twoAnchor S ha_deg
  exact ⟨S', hS'ne, st.mem_satsOf_iff.mpr ⟨a, w', hsat'⟩⟩

/-- **Definition 9 (raw form, `main.tex:1227`)**: `a` is a raw-critical `2`-anchor of `Kc`. -/
def RescueState.IsRawCriticalAnchor {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) (a : V) : Prop :=
  st.IsRawCritical Kc ∧ Kc.IsAnchor a ∧ st.anchorDeg Kc a = 2

/-- Characterization of `RescueState.IsRawCriticalAnchor`. -/
theorem RescueState.isRawCriticalAnchor_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc : HComp G} {a : V} :
    st.IsRawCriticalAnchor Kc a ↔
      st.IsRawCritical Kc ∧ Kc.IsAnchor a ∧ st.anchorDeg Kc a = 2 := by rfl

/-- **Definition 9 (raw form, `main.tex:1230`)**: `S` is a raw-critical satellite element. -/
def RescueState.IsRawCriticalSat {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (S : HComp G) : Prop :=
  ∃ Kc a w, st.satMap S = some (Kc, a, w) ∧ st.IsRawCriticalAnchor Kc a

/-- Characterization of `RescueState.IsRawCriticalSat`. -/
theorem RescueState.isRawCriticalSat_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {S : HComp G} :
    st.IsRawCriticalSat S ↔
      ∃ Kc a w, st.satMap S = some (Kc, a, w) ∧ st.IsRawCriticalAnchor Kc a := by rfl

/-- **Definition 10 (`def10`, `main.tex:1233`)**: The modified satellite map obtained by moving
satellite `S` to anchor `v` of center `Kc'` via edge `{v, w}`. -/
noncomputable def RescueState.moveSatMap {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (S Kc' : HComp G) (v w : V) :
    HComp G → Option (HComp G × V × V) :=
  fun X => by classical exact if X = S then some (Kc', v, w) else st.satMap X

/-- Value of `moveSatMap` at `S`. -/
theorem RescueState.moveSatMap_self {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (S Kc' : HComp G) (v w : V) :
    st.moveSatMap S Kc' v w S = some (Kc', v, w) := by
  classical simp [RescueState.moveSatMap]

/-- Value of `moveSatMap` away from `S`. -/
theorem RescueState.moveSatMap_ne {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {S X : HComp G} (Kc' : HComp G) (v w : V) (hne : X ≠ S) :
    st.moveSatMap S Kc' v w X = st.satMap X := by
  classical simp [RescueState.moveSatMap, hne]

/-- **Definition 10 (`def10`, `main.tex:1233`)**: Moving a satellite `S` (whose old center `Kc`
retains another satellite or is a $5$-path) to a `0`- or `1`-anchor `v` of a center `Kc'` yields a
valid `RescueState res`. -/
noncomputable def RescueState.moveSat [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {S Kc Kc' : HComp G} {a w₀ v w : V}
    (hsat : st.satMap S = some (Kc, a, w₀))
    (hkeep : (∃ S', S' ≠ S ∧ S' ∈ st.satsOf Kc) ∨ Kc.isFivePath)
    (hKc' : st.IsCenter Kc') (hv_anc : Kc'.IsAnchor v)
    (hv_deg : (Kc' = Kc ∧ v = a) ∨ st.anchorDeg Kc' v ≤ 1)
    (hw : w ∈ S.verts) (hG : G.Adj v w) : RescueState res := by
  classical
  have hKc'p := st.isCenter_iff.mp hKc'
  have hSneKc' : S ≠ Kc' := fun h => by rw [h, hKc'p.2.1] at hsat; cases hsat
  refine st.ofSatMap (st.moveSatMap S Kc' v w) ?_ ?_ ?_ ?_ ?_
  · intro X M b u hf
    by_cases hXS : X = S
    · subst hXS; exact st.sat_mem_bad X Kc a w₀ hsat
    · rw [st.moveSatMap_ne Kc' v w hXS] at hf; exact st.sat_mem_bad X M b u hf
  · intro X M b u hf
    by_cases hXS : X = S
    · subst hXS
      rw [st.moveSatMap_self] at hf
      injection hf with hp
      have hM : M = Kc' := (congrArg Prod.fst hp).symm
      subst M
      exact ⟨hKc'p.1, hSneKc', st.lemma07.1 Kc' hKc',
        by rw [st.moveSatMap_ne Kc' v w hSneKc'.symm]; exact hKc'p.2.1⟩
    · rw [st.moveSatMap_ne Kc' v w hXS] at hf
      have hcv := st.center_valid X M b u hf
      have hMneS : M ≠ S := fun h => by
        have hnone := hcv.2.2.2; rw [h, hsat] at hnone; cases hnone
      exact ⟨hcv.1, hcv.2.1, hcv.2.2.1,
        by rw [st.moveSatMap_ne Kc' v w hMneS]; exact hcv.2.2.2⟩
  · intro X M b u hf
    by_cases hXS : X = S
    · subst hXS
      rw [st.moveSatMap_self] at hf
      injection hf with hp
      have hM : M = Kc' := (congrArg Prod.fst hp).symm
      have hb : b = v := (congrArg (fun t => t.2.1) hp).symm
      have hu : u = w := (congrArg (fun t => t.2.2) hp).symm
      subst hM; subst hb; subst hu
      exact ⟨hv_anc, hw, hG⟩
    · rw [st.moveSatMap_ne Kc' v w hXS] at hf
      exact st.edge_valid X M b u hf
  · intro M b
    by_cases hMb : M = Kc' ∧ b = v
    · rcases hMb with ⟨rfl, rfl⟩
      rcases hv_deg with ⟨rfl, rfl⟩ | hle1
      · have heq : {X : HComp G | ∃ u, st.moveSatMap S M b w X = some (M, b, u)} =
            st.anchorSats M b := by
          ext X
          simp only [Set.mem_ofPred_eq, st.mem_anchorSats_iff]
          by_cases hXS : X = S
          · subst hXS; simp [st.moveSatMap_self, hsat]
          · simp [st.moveSatMap_ne M b w hXS]
        rw [heq, ← RescueState.anchorDeg_eq]
        exact st.anchorDeg_le_two M b
      · have hsub : {X : HComp G | ∃ u, st.moveSatMap S M b w X = some (M, b, u)} ⊆
            insert S (st.anchorSats M b) := by
          intro X ⟨u, hf⟩
          by_cases hXS : X = S
          · exact hXS ▸ Set.mem_insert _ _
          · rw [st.moveSatMap_ne M b w hXS] at hf
            exact Set.mem_insert_of_mem S (st.mem_anchorSats_iff.mpr ⟨u, hf⟩)
        refine (Set.ncard_le_ncard hsub ((st.finite_anchorSats M b).insert S)).trans ?_
        refine (Set.ncard_insert_le S (st.anchorSats M b)).trans ?_
        rw [← RescueState.anchorDeg_eq]
        omega
    · have hsub : {X : HComp G | ∃ u, st.moveSatMap S Kc' v w X = some (M, b, u)} ⊆
          st.anchorSats M b := by
        intro X ⟨u, hf⟩
        by_cases hXS : X = S
        · subst hXS
          rw [st.moveSatMap_self] at hf
          injection hf with hp
          exfalso
          exact hMb ⟨(congrArg Prod.fst hp).symm, (congrArg (fun t => t.2.1) hp).symm⟩
        · rw [st.moveSatMap_ne Kc' v w hXS] at hf
          exact st.mem_anchorSats_iff.mpr ⟨u, hf⟩
      exact (Set.ncard_le_ncard hsub (st.finite_anchorSats M b)).trans
        (by rw [← RescueState.anchorDeg_eq]; exact st.anchorDeg_le_two M b)
  · intro B hB hBbad hsatB
    rcases (st.saturates_rescueGraph_iff hB).mp hsatB with hBsat | ⟨hBnone, S₁, a₁, w₁, hsat₁⟩
    · by_cases hBS : B = S
      · subst hBS
        exact saturates_iff.mpr ⟨w, hw, v, (rescueGraphOfSatMap_adj_iff _ _ _).mpr
          ⟨hG.ne.symm, B, Kc', v, w, st.moveSatMap_self B Kc' v w, Or.inr ⟨rfl, rfl⟩⟩⟩
      · obtain ⟨M, b, u, hBm⟩ := st.isSatellite_iff.mp hBsat
        have he := st.edge_valid B M b u hBm
        exact saturates_iff.mpr ⟨u, he.2.1, b, (rescueGraphOfSatMap_adj_iff _ _ _).mpr
          ⟨he.2.2.ne.symm, B, M, b, u,
            by rw [st.moveSatMap_ne Kc' v w hBS]; exact hBm, Or.inr ⟨rfl, rfl⟩⟩⟩
    · by_cases hBKc : B = Kc
      · subst hBKc
        obtain ⟨S', hS'ne, hS'm⟩ := hkeep.resolve_right (HComp.isBad_iff.mp hBbad)
        obtain ⟨a', w', hsat'⟩ := st.mem_satsOf_iff.mp hS'm
        have he' := st.edge_valid S' B a' w' hsat'
        exact saturates_iff.mpr ⟨a', HComp.mem_verts_of_isAnchor he'.1, w',
          (rescueGraphOfSatMap_adj_iff _ _ _).mpr
            ⟨he'.2.2.ne, S', B, a', w',
              by rw [st.moveSatMap_ne Kc' v w hS'ne]; exact hsat', Or.inl ⟨rfl, rfl⟩⟩⟩
      · have hS1ne : S₁ ≠ S := fun h => by
          rw [h, hsat] at hsat₁
          injection hsat₁ with hp
          exact hBKc (congrArg Prod.fst hp).symm
        have he₁ := st.edge_valid S₁ B a₁ w₁ hsat₁
        exact saturates_iff.mpr ⟨a₁, HComp.mem_verts_of_isAnchor he₁.1, w₁,
          (rescueGraphOfSatMap_adj_iff _ _ _).mpr
            ⟨he₁.2.2.ne, S₁, B, a₁, w₁,
              by rw [st.moveSatMap_ne Kc' v w hS1ne]; exact hsat₁, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- `satMap` equality on `moveSat`. -/
theorem RescueState.moveSat_satMap [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {S Kc Kc' : HComp G} {a w₀ v w : V}
    (hsat : st.satMap S = some (Kc, a, w₀))
    (hkeep : (∃ S', S' ≠ S ∧ S' ∈ st.satsOf Kc) ∨ Kc.isFivePath)
    (hKc' : st.IsCenter Kc') (hv_anc : Kc'.IsAnchor v)
    (hv_deg : (Kc' = Kc ∧ v = a) ∨ st.anchorDeg Kc' v ≤ 1)
    (hw : w ∈ S.verts) (hG : G.Adj v w) :
    (st.moveSat hsat hkeep hKc' hv_anc hv_deg hw hG).satMap = st.moveSatMap S Kc' v w := by rfl

/-- Exact `anchorDeg` formula after `moveSat` (for any `st'` with `st'.satMap = moveSatMap`). -/
theorem RescueState.anchorDeg_moveSat {G : SimpleGraph V} {res : Phase1Result G}
    {st st' : RescueState res} {S Kc Kc' : HComp G} {a w₀ v w : V}
    (hsat : st.satMap S = some (Kc, a, w₀))
    (hmap : st'.satMap = st.moveSatMap S Kc' v w) (M : HComp G) (b : V) :
    (M = Kc' ∧ b = v ∧ ¬(M = Kc ∧ b = a) → st'.anchorDeg M b = st.anchorDeg M b + 1) ∧
    (M = Kc ∧ b = a ∧ ¬(M = Kc' ∧ b = v) → st'.anchorDeg M b + 1 = st.anchorDeg M b) ∧
    (((M = Kc' ∧ b = v) ↔ (M = Kc ∧ b = a)) → st'.anchorDeg M b = st.anchorDeg M b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl, hne⟩
    have hnot : S ∉ st.anchorSats M b := by
      intro hm
      obtain ⟨u, hu⟩ := st.mem_anchorSats_iff.mp hm
      rw [hsat] at hu; injection hu with hp
      exact hne ⟨(congrArg Prod.fst hp).symm, (congrArg (fun t => t.2.1) hp).symm⟩
    have heq : st'.anchorSats M b = insert S (st.anchorSats M b) := by
      ext X
      simp only [st'.mem_anchorSats_iff, Set.mem_insert_iff, st.mem_anchorSats_iff, hmap]
      by_cases hXS : X = S
      · subst hXS; simp [st.moveSatMap_self]
      · simp [st.moveSatMap_ne M b w hXS, hXS]
    rw [RescueState.anchorDeg_eq, RescueState.anchorDeg_eq, heq,
      Set.ncard_insert_of_notMem hnot (st.finite_anchorSats M b)]
  · rintro ⟨rfl, rfl, hne⟩
    have hmem : S ∈ st.anchorSats M b := st.mem_anchorSats_iff.mpr ⟨w₀, hsat⟩
    have heq : st.anchorSats M b = insert S (st'.anchorSats M b) := by
      ext X
      simp only [st.mem_anchorSats_iff, Set.mem_insert_iff, st'.mem_anchorSats_iff, hmap]
      by_cases hXS : X = S
      · subst hXS; simp [hsat]
      · simp [st.moveSatMap_ne Kc' v w hXS, hXS]
    have hnot : S ∉ st'.anchorSats M b := by
      intro hm
      obtain ⟨u, hu⟩ := st'.mem_anchorSats_iff.mp hm
      rw [hmap, st.moveSatMap_self] at hu; injection hu with hp
      exact hne ⟨(congrArg Prod.fst hp).symm, (congrArg (fun t => t.2.1) hp).symm⟩
    rw [RescueState.anchorDeg_eq, RescueState.anchorDeg_eq, heq,
      Set.ncard_insert_of_notMem hnot (st'.finite_anchorSats M b)]
  · intro hiff
    have heq : st'.anchorSats M b = st.anchorSats M b := by
      ext X
      simp only [st'.mem_anchorSats_iff, st.mem_anchorSats_iff, hmap]
      by_cases hXS : X = S
      · subst hXS
        simp only [st.moveSatMap_self, hsat, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨u, h1, h2, _⟩
          have h3 := hiff.mp ⟨h1.symm, h2.symm⟩
          exact ⟨w₀, h3.1.symm, h3.2.symm, rfl⟩
        · rintro ⟨u, h1, h2, _⟩
          have h3 := hiff.mpr ⟨h1.symm, h2.symm⟩
          exact ⟨w, h3.1.symm, h3.2.symm, rfl⟩
      · simp [st.moveSatMap_ne Kc' v w hXS]
    rw [RescueState.anchorDeg_eq, RescueState.anchorDeg_eq, heq]

/-- If two `RescueState`s agree on `Kc` and on all satellites incident to `Kc`, then all local
invariants (`satsOf`, `anchorDeg`, `compVerts`, `compGraph`, `compS`, `compOpt`, `IsCenter`,
`IsRawCritical`) coincide on `Kc`. -/
theorem RescueState.local_eq_of_agree {G : SimpleGraph V} {res : Phase1Result G}
    {st₁ st₂ : RescueState res} {Kc : HComp G}
    (hnone : st₁.satMap Kc = st₂.satMap Kc)
    (hagree : ∀ S, (∃ a w, st₁.satMap S = some (Kc, a, w)) ∨
        (∃ a w, st₂.satMap S = some (Kc, a, w)) → st₁.satMap S = st₂.satMap S) :
    st₁.satsOf Kc = st₂.satsOf Kc ∧
    (∀ a, st₁.anchorDeg Kc a = st₂.anchorDeg Kc a) ∧
    st₁.compVerts Kc = st₂.compVerts Kc ∧
    st₁.compGraph Kc = st₂.compGraph Kc ∧
    st₁.compS Kc = st₂.compS Kc ∧
    st₁.compOpt Kc = st₂.compOpt Kc ∧
    (st₁.IsCenter Kc ↔ st₂.IsCenter Kc) ∧
    (st₁.IsRawCritical Kc ↔ st₂.IsRawCritical Kc) := by
  have hsats : st₁.satsOf Kc = st₂.satsOf Kc := by
    ext S
    simp only [RescueState.mem_satsOf_iff]
    constructor
    · rintro ⟨a, w, h⟩; exact ⟨a, w, (hagree S (Or.inl ⟨a, w, h⟩)).symm.trans h⟩
    · rintro ⟨a, w, h⟩; exact ⟨a, w, (hagree S (Or.inr ⟨a, w, h⟩)).trans h⟩
  have hdeg : ∀ a, st₁.anchorDeg Kc a = st₂.anchorDeg Kc a := by
    intro a
    rw [RescueState.anchorDeg_eq, RescueState.anchorDeg_eq]
    congr 1; ext S
    simp only [RescueState.mem_anchorSats_iff]
    constructor
    · rintro ⟨w, h⟩; exact ⟨w, (hagree S (Or.inl ⟨a, w, h⟩)).symm.trans h⟩
    · rintro ⟨w, h⟩; exact ⟨w, (hagree S (Or.inr ⟨a, w, h⟩)).trans h⟩
  have hverts : st₁.compVerts Kc = st₂.compVerts Kc := by
    ext x; simp only [RescueState.mem_compVerts_iff, hsats]
  have hgraph : st₁.compGraph Kc = st₂.compGraph Kc := by
    ext x y
    simp only [RescueState.compGraph_adj_iff, hsats]
    constructor
    · rintro (h1 | h2 | ⟨S, a, w, hsat, h3⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨S, a, w, (hagree S (Or.inl ⟨a, w, hsat⟩)).symm.trans hsat, h3⟩)
    · rintro (h1 | h2 | ⟨S, a, w, hsat, h3⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨S, a, w, (hagree S (Or.inr ⟨a, w, hsat⟩)).trans hsat, h3⟩)
  have hS : st₁.compS Kc = st₂.compS Kc := by
    rw [RescueState.compS_eq, RescueState.compS_eq, hsats]
  have hopt : st₁.compOpt Kc = st₂.compOpt Kc := by
    rw [RescueState.compOpt_eq, RescueState.compOpt_eq, hgraph]
  have hcen : st₁.IsCenter Kc ↔ st₂.IsCenter Kc := by
    simp only [RescueState.isCenter_iff, hnone]
    constructor
    · rintro ⟨h1, h2, h3 | ⟨S, a, w, hsat⟩⟩
      · exact ⟨h1, h2, Or.inl h3⟩
      · exact ⟨h1, h2, Or.inr ⟨S, a, w, (hagree S (Or.inl ⟨a, w, hsat⟩)).symm.trans hsat⟩⟩
    · rintro ⟨h1, h2, h3 | ⟨S, a, w, hsat⟩⟩
      · exact ⟨h1, h2, Or.inl h3⟩
      · exact ⟨h1, h2, Or.inr ⟨S, a, w, (hagree S (Or.inr ⟨a, w, hsat⟩)).trans hsat⟩⟩
  have hcrit : st₁.IsRawCritical Kc ↔ st₂.IsRawCritical Kc := by
    simp only [RescueState.isRawCritical_iff, hcen, hopt, hS]
  exact ⟨hsats, hdeg, hverts, hgraph, hS, hopt, hcen, hcrit⟩

end StateBuilders

section Lemma14AndEffectiveCriticality

variable {V : Type*}

/-- The exact Figure-1 internal-edge shortcut condition characterizing components that are both
raw-critical and internally responsible (Fact 2(3) and Lemma 14, `main.tex:1258–1337`):
- Structure `#1` (edge `(2, 1)` or `(1, 2)`): `G`-edge between the `1`-anchor and a satellite of
  the `2`-anchor.
- Structure `A` (`(2, 1, 2, 0, 0)` or `(0, 0, 2, 1, 2)`): `G`-edge between `v₂` (resp. `v₄`) and a
  satellite of `v₁` (resp. `v₅`).
- Structure `B` (`(1, 2, 2, 0, 0)` or `(0, 0, 2, 2, 1)`): `G`-edge between `v₁` (resp. `v₅`) and a
  satellite of `v₂` (resp. `v₄`). -/
def RescueState.HasLemma14Shortcut {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : Prop :=
  st.IsRawCritical Kc ∧
  match Kc with
  | .edge e =>
      (st.anchorDeg (.edge e) e.v = 2 ∧ st.anchorDeg (.edge e) e.w = 1 ∧
        ∃ S w x, st.satMap S = some (.edge e, e.v, w) ∧ x ∈ S.verts ∧ G.Adj e.w x) ∨
      (st.anchorDeg (.edge e) e.w = 2 ∧ st.anchorDeg (.edge e) e.v = 1 ∧
        ∃ S w x, st.satMap S = some (.edge e, e.w, w) ∧ x ∈ S.verts ∧ G.Adj e.v x)
  | .fivePath p =>
      let d₁ := st.anchorDeg (.fivePath p) p.v₁
      let d₂ := st.anchorDeg (.fivePath p) p.v₂
      let d₃ := st.anchorDeg (.fivePath p) p.v₃
      let d₄ := st.anchorDeg (.fivePath p) p.v₄
      let d₅ := st.anchorDeg (.fivePath p) p.v₅
      (d₁ = 2 ∧ d₂ = 1 ∧ d₃ = 2 ∧ d₄ = 0 ∧ d₅ = 0 ∧
        ∃ S w x, st.satMap S = some (.fivePath p, p.v₁, w) ∧ x ∈ S.verts ∧ G.Adj p.v₂ x) ∨
      (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 2 ∧ d₄ = 1 ∧ d₅ = 2 ∧
        ∃ S w x, st.satMap S = some (.fivePath p, p.v₅, w) ∧ x ∈ S.verts ∧ G.Adj p.v₄ x) ∨
      (d₁ = 1 ∧ d₂ = 2 ∧ d₃ = 2 ∧ d₄ = 0 ∧ d₅ = 0 ∧
        ∃ S w x, st.satMap S = some (.fivePath p, p.v₂, w) ∧ x ∈ S.verts ∧ G.Adj p.v₁ x) ∨
      (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 2 ∧ d₄ = 2 ∧ d₅ = 1 ∧
        ∃ S w x, st.satMap S = some (.fivePath p, p.v₄, w) ∧ x ∈ S.verts ∧ G.Adj p.v₅ x)
  | .triangle _ _ _ _ _ _ _ => False
  | .star _ _ _ _ _ _ _ _ => False

/-- Characterization of `HasLemma14Shortcut` on an edge center. -/
theorem RescueState.hasLemma14Shortcut_edge_iff {G : SimpleGraph V}
    {res : Phase1Result G} {st : RescueState res} {e : EdgeComp G} :
    st.HasLemma14Shortcut (.edge e) ↔
      st.IsRawCritical (.edge e) ∧
      ((st.anchorDeg (.edge e) e.v = 2 ∧ st.anchorDeg (.edge e) e.w = 1 ∧
        ∃ S w x, st.satMap S = some (.edge e, e.v, w) ∧ x ∈ S.verts ∧ G.Adj e.w x) ∨
       (st.anchorDeg (.edge e) e.w = 2 ∧ st.anchorDeg (.edge e) e.v = 1 ∧
        ∃ S w x, st.satMap S = some (.edge e, e.w, w) ∧ x ∈ S.verts ∧ G.Adj e.v x)) := by rfl

/-- Characterization of `HasLemma14Shortcut` on a $5$-path center. -/
theorem RescueState.hasLemma14Shortcut_fivePath_iff {G : SimpleGraph V}
    {res : Phase1Result G} {st : RescueState res} {p : FivePathComp G} :
    st.HasLemma14Shortcut (.fivePath p) ↔
      st.IsRawCritical (.fivePath p) ∧
      ((st.anchorDeg (.fivePath p) p.v₁ = 2 ∧ st.anchorDeg (.fivePath p) p.v₂ = 1 ∧
        st.anchorDeg (.fivePath p) p.v₃ = 2 ∧ st.anchorDeg (.fivePath p) p.v₄ = 0 ∧
        st.anchorDeg (.fivePath p) p.v₅ = 0 ∧
        ∃ S w x, st.satMap S = some (.fivePath p, p.v₁, w) ∧ x ∈ S.verts ∧ G.Adj p.v₂ x) ∨
       (st.anchorDeg (.fivePath p) p.v₁ = 0 ∧ st.anchorDeg (.fivePath p) p.v₂ = 0 ∧
        st.anchorDeg (.fivePath p) p.v₃ = 2 ∧ st.anchorDeg (.fivePath p) p.v₄ = 1 ∧
        st.anchorDeg (.fivePath p) p.v₅ = 2 ∧
        ∃ S w x, st.satMap S = some (.fivePath p, p.v₅, w) ∧ x ∈ S.verts ∧ G.Adj p.v₄ x) ∨
       (st.anchorDeg (.fivePath p) p.v₁ = 1 ∧ st.anchorDeg (.fivePath p) p.v₂ = 2 ∧
        st.anchorDeg (.fivePath p) p.v₃ = 2 ∧ st.anchorDeg (.fivePath p) p.v₄ = 0 ∧
        st.anchorDeg (.fivePath p) p.v₅ = 0 ∧
        ∃ S w x, st.satMap S = some (.fivePath p, p.v₂, w) ∧ x ∈ S.verts ∧ G.Adj p.v₁ x) ∨
       (st.anchorDeg (.fivePath p) p.v₁ = 0 ∧ st.anchorDeg (.fivePath p) p.v₂ = 0 ∧
        st.anchorDeg (.fivePath p) p.v₃ = 2 ∧ st.anchorDeg (.fivePath p) p.v₄ = 2 ∧
        st.anchorDeg (.fivePath p) p.v₅ = 1 ∧
        ∃ S w x, st.satMap S = some (.fivePath p, p.v₄, w) ∧ x ∈ S.verts ∧ G.Adj p.v₅ x)) := by rfl

/-- `HasLemma14Shortcut` is preserved whenever two `RescueState`s agree on `Kc` and its
satellites. -/
theorem RescueState.hasLemma14Shortcut_iff_of_agree {G : SimpleGraph V}
    {res : Phase1Result G} {st₁ st₂ : RescueState res} {Kc : HComp G}
    (hnone : st₁.satMap Kc = st₂.satMap Kc)
    (hagree : ∀ S, (∃ a w, st₁.satMap S = some (Kc, a, w)) ∨
        (∃ a w, st₂.satMap S = some (Kc, a, w)) → st₁.satMap S = st₂.satMap S) :
    st₁.HasLemma14Shortcut Kc ↔ st₂.HasLemma14Shortcut Kc := by
  have hloc := RescueState.local_eq_of_agree hnone hagree
  have hdeg := hloc.2.1
  have hcrit := hloc.2.2.2.2.2.2.2
  have hex_iff : ∀ (a v : V),
      (∃ S w x, st₁.satMap S = some (Kc, a, w) ∧ x ∈ S.verts ∧ G.Adj v x) ↔
      (∃ S w x, st₂.satMap S = some (Kc, a, w) ∧ x ∈ S.verts ∧ G.Adj v x) := by
    intro a v
    constructor
    · rintro ⟨S, w, x, hs, hx, hg⟩
      exact ⟨S, w, x, (hagree S (Or.inl ⟨a, w, hs⟩)).symm.trans hs, hx, hg⟩
    · rintro ⟨S, w, x, hs, hx, hg⟩
      exact ⟨S, w, x, (hagree S (Or.inr ⟨a, w, hs⟩)).trans hs, hx, hg⟩
  cases Kc with
  | edge e =>
    simp only [RescueState.hasLemma14Shortcut_edge_iff, hcrit, hdeg, hex_iff]
  | fivePath p =>
    simp only [RescueState.hasLemma14Shortcut_fivePath_iff, hcrit, hdeg, hex_iff]
  | triangle _ _ _ _ _ _ _ => simp [RescueState.HasLemma14Shortcut]
  | star _ _ _ _ _ _ _ _ => simp [RescueState.HasLemma14Shortcut]

/-- Monotonicity of `IsVertexPath` under subgraph inclusion. -/
private theorem isVertexPath_map_le {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {l : List V}
    (h : IsVertexPath G₁ l) : IsVertexPath G₂ l := by
  have hp := isVertexPath_iff.mp h
  exact isVertexPath_iff.mpr ⟨hp.1, hp.2.1.imp fun _ _ hadj => hle hadj, hp.2.2⟩

/-- Every bad component `S` of `H` is connected: any two vertices `x, w ∈ S.verts` are joined by a
simple vertex-path inside `S.verts` of length `≥ 1` in `G`. -/
private theorem exists_satPath_between {G : SimpleGraph V} {S : HComp G} (hbad : S.isBad)
    {x w : V} (hx : x ∈ S.verts) (hw : w ∈ S.verts) :
    ∃ p : List V, IsVertexPath G p ∧ p.head? = some x ∧ p.getLast? = some w ∧
      1 ≤ p.length ∧ ∀ z ∈ p, z ∈ S.verts := by
  by_cases hxw : x = w
  · subst hxw
    exact ⟨[x], isVertexPath_iff.mpr ⟨by simp, by simp, by simp⟩, rfl, rfl, by simp,
      fun z hz => by simp only [List.mem_singleton] at hz; rwa [hz]⟩
  · cases S with
    | fivePath q => exact absurd (HComp.isFivePath_fivePath q) (HComp.isBad_iff.mp hbad)
    | edge e =>
      rw [HComp.verts_edge, EdgeComp.verts_eq] at hx hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hw
      have hadj : G.Adj x w := by
        rcases hx with rfl | rfl <;> rcases hw with rfl | rfl
        · exact absurd rfl hxw
        · exact e.adj
        · exact e.adj.symm
        · exact absurd rfl hxw
      refine ⟨[x, w], isVertexPath_iff.mpr ⟨by simp [hxw],
        List.isChain_cons_cons.mpr ⟨hadj, by simp⟩, by simp⟩, rfl, rfl, by simp, ?_⟩
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rw [HComp.verts_edge, EdgeComp.verts_eq]
      rcases hz with rfl | rfl <;> simp [hx, hw]
    | triangle v₁ v₂ v₃ hnd h12 h13 h23 =>
      rw [HComp.verts_triangle] at hx hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hw
      have hadj : G.Adj x w := by
        rcases hx with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · exact absurd rfl hxw
        · exact h12
        · exact h13
        · exact h12.symm
        · exact absurd rfl hxw
        · exact h23
        · exact h13.symm
        · exact h23.symm
        · exact absurd rfl hxw
      refine ⟨[x, w], isVertexPath_iff.mpr ⟨by simp [hxw],
        List.isChain_cons_cons.mpr ⟨hadj, by simp⟩, by simp⟩, rfl, rfl, by simp, ?_⟩
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rw [HComp.verts_triangle]
      rcases hz with rfl | rfl <;> simp [hx, hw]
    | star c mSat extraSats hne hcn hmn hcm hextra =>
      rw [HComp.verts_star] at hx hw
      simp only [Set.mem_insert_iff] at hx hw
      have hsub_c : c ∈ (HComp.star c mSat extraSats hne hcn hmn hcm hextra).verts := by
        rw [HComp.verts_star]; exact Set.mem_insert _ _
      have hsub_x : x ∈ (HComp.star c mSat extraSats hne hcn hmn hcm hextra).verts := by
        rw [HComp.verts_star]; exact hx
      have hsub_w : w ∈ (HComp.star c mSat extraSats hne hcn hmn hcm hextra).verts := by
        rw [HComp.verts_star]; exact hw
      rcases hx with rfl | hx_s
      · have hcw : G.Adj x w := by
          rcases hw with rfl | rfl | hw_e
          · exact absurd rfl hxw
          · exact hcm
          · exact hextra w hw_e
        refine ⟨[x, w], isVertexPath_iff.mpr ⟨by simp [hxw],
          List.isChain_cons_cons.mpr ⟨hcw, by simp⟩, by simp⟩, rfl, rfl, by simp, ?_⟩
        intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hsub_x
        · exact hsub_w
      · have hxc : G.Adj x c := by
          rcases hx_s with rfl | hx_e
          · exact hcm.symm
          · exact (hextra x hx_e).symm
        rcases hw with rfl | hw_s
        · refine ⟨[x, w], isVertexPath_iff.mpr ⟨by simp [hxw],
            List.isChain_cons_cons.mpr ⟨hxc, by simp⟩, by simp⟩, rfl, rfl, by simp, ?_⟩
          intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hsub_x
          · exact hsub_w
        · have hcw : G.Adj c w := by
            rcases hw_s with rfl | hw_e
            · exact hcm
            · exact hextra w hw_e
          refine ⟨[x, c, w], isVertexPath_iff.mpr ⟨by simp [hxc.ne, hxw, hcw.ne],
            List.isChain_cons_cons.mpr ⟨hxc, List.isChain_cons_cons.mpr ⟨hcw, by simp⟩⟩,
            by simp⟩, rfl, rfl, by simp, ?_⟩
          intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact hsub_x
          · exact hsub_c
          · exact hsub_w

/-- Core Lemma 14 path construction: given a `2`-anchor `u` and distinct nonzero anchor `v` of `Kc`
with a `G`-edge `{v, x}` into a satellite `S` of `u`, `G` contains a `7⁺`-path inside
`st.anchorRegion Kc {u, v}`. -/
private theorem exists_lemma14_sevenPath {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc S : HComp G} {u v w x : V}
    (hKc : st.IsCenter Kc) (hu_mem : u ∈ Kc.verts) (hv_mem : v ∈ Kc.verts) (huv : u ≠ v)
    (hu2 : st.anchorDeg Kc u = 2) (hv1 : 1 ≤ st.anchorDeg Kc v)
    (hsat : st.satMap S = some (Kc, u, w)) (hx : x ∈ S.verts) (hGvx : G.Adj v x) :
    ∃ l : List V, IsVertexPath G l ∧ 7 ≤ l.length ∧
      ∀ z ∈ l, z ∈ st.anchorRegion Kc ({u, v} : Set V) := by
  have hKcp := st.isCenter_iff.mp hKc
  have hSbad := (st.sat_mem_bad S Kc u w hsat).2
  have hSmem := (st.sat_mem_bad S Kc u w hsat).1
  have heS := st.edge_valid S Kc u w hsat
  -- 1. `Q_v` reversed: ends at `v`, length ≥ 3, in `anchorRegion {v}`.
  obtain ⟨qv, hqv_vp, hqv_head, hqv_len, hqv_reg⟩ := st.exists_anchorQ hKc hv1
  have hqvG : IsVertexPath G qv.reverse :=
    (isVertexPath_map_le (st.compGraph_le Kc) hqv_vp).reverse
  have hqv_last : qv.reverse.getLast? = some v := by rw [List.getLast?_reverse]; exact hqv_head
  -- 2. Path `pS` inside `S` from `x` to `w`, length ≥ 1.
  obtain ⟨pS, hpS_vp, hpS_head, hpS_last, hpS_len, hpS_verts⟩ :=
    exists_satPath_between hSbad hx heS.2.1
  -- 3. Other satellite `S' ≠ S` at `u` gives `t'` starting at `w'` of length ≥ 2.
  obtain ⟨S', w', hS'ne, hsat'⟩ := st.exists_other_sat_of_twoAnchor S hu2
  have hS'mem := (st.sat_mem_bad S' Kc u w' hsat').1
  have heS' := st.edge_valid S' Kc u w' hsat'
  obtain ⟨t', ht'_vp, ht'_head, ht'_len, _, ht'_verts⟩ := st.exists_satTail hsat'
  have ht'G : IsVertexPath G t' := isVertexPath_map_le (st.compGraph_le Kc) ht'_vp
  -- Disjointness among `anchorRegion {v}`, `S.verts`, `{u}`, `S'.verts`.
  have hdisj_v_u : Disjoint (st.anchorRegion Kc {v}) (st.anchorRegion Kc {u}) :=
    st.disjoint_anchorRegion hKc (Set.singleton_subset_iff.mpr hv_mem)
      (Set.singleton_subset_iff.mpr hu_mem) (Set.disjoint_singleton.mpr huv.symm)
  have hS_in_u : ∀ z ∈ S.verts, z ∈ st.anchorRegion Kc {u} := fun z hz =>
    st.mem_anchorRegion_iff.mpr (Or.inr ⟨u, rfl, S, st.mem_anchorSats_iff.mpr ⟨w, hsat⟩, hz⟩)
  have hS'_in_u : ∀ z ∈ S'.verts, z ∈ st.anchorRegion Kc {u} := fun z hz =>
    st.mem_anchorRegion_iff.mpr (Or.inr ⟨u, rfl, S', st.mem_anchorSats_iff.mpr ⟨w', hsat'⟩, hz⟩)
  have hu_in_u : u ∈ st.anchorRegion Kc {u} := st.mem_anchorRegion_iff.mpr (Or.inl rfl)
  -- Concatenate `qv.reverse ++ pS`.
  have h12 : IsVertexPath G (qv.reverse ++ pS) :=
    hqvG.append hpS_vp
      (fun z hz1 hz2 => Set.disjoint_left.mp hdisj_v_u
        (hqv_reg z (List.mem_reverse.mp hz1)) (hS_in_u z (hpS_verts z hz2)))
      (fun a ha b hb => by
        rw [hqv_last, Option.mem_def, Option.some.injEq] at ha
        rw [hpS_head, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, ← hb]; exact hGvx)
  -- Build `u :: t'`.
  have hu_not_t' : u ∉ t' := fun hu =>
    Set.disjoint_left.mp
      (res.disjoint_comps hKcp.1 hS'mem (st.center_valid S' Kc u w' hsat').2.1.symm)
      hu_mem (ht'_verts u hu)
  have hu_vp : IsVertexPath G [u] := isVertexPath_iff.mpr ⟨by simp, by simp, by simp⟩
  have hut' : IsVertexPath G (u :: t') :=
    hu_vp.append ht'G
      (fun z hz1 hz2 => by simp only [List.mem_singleton] at hz1; exact hu_not_t' (hz1 ▸ hz2))
      (fun a ha b hb => by
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
        rw [ht'_head, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, ← hb]; exact heS'.2.2)
  -- Concatenate `(qv.reverse ++ pS) ++ (u :: t')`.
  have hpS_ne : pS ≠ [] := (isVertexPath_iff.mp hpS_vp).2.2
  have hfull : IsVertexPath G ((qv.reverse ++ pS) ++ (u :: t')) :=
    h12.append hut'
      (fun z hz1 hz2 => by
        rcases List.mem_cons.mp hz2 with hzu | hzt'
        · subst z
          rcases List.mem_append.mp hz1 with hzq | hzp
          · exact Set.disjoint_left.mp hdisj_v_u (hqv_reg u (List.mem_reverse.mp hzq)) hu_in_u
          · exact Set.disjoint_left.mp
              (res.disjoint_comps hKcp.1 hSmem (st.center_valid S Kc u w hsat).2.1.symm)
              hu_mem (hpS_verts u hzp)
        · rcases List.mem_append.mp hz1 with hzq | hzp
          · exact Set.disjoint_left.mp hdisj_v_u
              (hqv_reg z (List.mem_reverse.mp hzq)) (hS'_in_u z (ht'_verts z hzt'))
          · exact Set.disjoint_left.mp
              (res.disjoint_comps hSmem hS'mem hS'ne.symm)
              (hpS_verts z hzp) (ht'_verts z hzt'))
      (fun a ha b hb => by
        rw [List.getLast?_append_of_ne_nil _ hpS_ne, hpS_last, Option.mem_def,
          Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, ← hb]; exact heS.2.2.symm)
  refine ⟨(qv.reverse ++ pS) ++ (u :: t'), hfull, by simp; omega, fun z hz => ?_⟩
  have hsub_uv : ∀ A : Set V, A ⊆ ({u, v} : Set V) →
      st.anchorRegion Kc A ⊆ st.anchorRegion Kc ({u, v} : Set V) := by
    intro A hA y hy
    rw [st.mem_anchorRegion_iff] at hy ⊢
    rcases hy with hyA | ⟨a₀, ha₀, S₀, hS₀, hy₀⟩
    · exact Or.inl (hA hyA)
    · exact Or.inr ⟨a₀, hA ha₀, S₀, hS₀, hy₀⟩
  rcases List.mem_append.mp hz with h1 | h2
  · rcases List.mem_append.mp h1 with hq | hp
    · exact hsub_uv {v} (by intro y hy; simp at hy; simp [hy])
        (hqv_reg z (List.mem_reverse.mp hq))
    · exact hsub_uv {u} (by intro y hy; simp at hy; simp [hy]) (hS_in_u z (hpS_verts z hp))
  · rcases List.mem_cons.mp h2 with rfl | ht
    · exact st.mem_anchorRegion_iff.mpr (Or.inl (Set.mem_insert _ _))
    · exact hsub_uv {u} (by intro y hy; simp at hy; simp [hy]) (hS'_in_u z (ht'_verts z ht))

/-- Helper: lifts a finite list of pairwise disjoint `4⁺`-vertex-paths of `G` inside `compVerts Kc`
to a lower bound on `opt (G.induce (st.compVerts Kc))`. -/
private theorem opt_induce_compVerts_ge [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G}
    (ls : List (List V))
    (hpaths : ∀ l ∈ ls, IsVertexPath G l ∧ 4 ≤ l.length ∧ ∀ x ∈ l, x ∈ st.compVerts Kc)
    (hdisj : ls.Pairwise fun l₁ l₂ => ∀ x ∈ l₁, x ∉ l₂) :
    (ls.map List.length).sum ≤ opt (G.induce (st.compVerts Kc)) := by
  -- Lift each `l` into a vertex-path of `G.induce (st.compVerts Kc)` via `Subtype.mk`.
  let lift : ∀ l : List V, (∀ x ∈ l, x ∈ st.compVerts Kc) → List (st.compVerts Kc) :=
    fun l hl => l.pmap (fun x hx => ⟨x, hx⟩) hl
  have hlift_len : ∀ l (hl : ∀ x ∈ l, x ∈ st.compVerts Kc), (lift l hl).length = l.length :=
    fun l hl => List.length_pmap
  have hlift_vp : ∀ l (hl : ∀ x ∈ l, x ∈ st.compVerts Kc),
      IsVertexPath G l → IsVertexPath (G.induce (st.compVerts Kc)) (lift l hl) := by
    intro l hl hvp
    have hp := isVertexPath_iff.mp hvp
    rw [isVertexPath_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hnd : ((lift l hl).map Subtype.val).Nodup := by
        simpa [lift, List.map_pmap] using hp.1
      exact hnd.of_map Subtype.val
    · rw [List.isChain_iff_getElem]
      intro i hi
      rw [hlift_len] at hi
      simp only [lift, List.getElem_pmap, SimpleGraph.induce_adj]
      exact List.isChain_iff_getElem.mp hp.2.1 i hi
    · intro hnil
      have := congrArg List.length hnil
      rw [hlift_len] at this
      exact hp.2.2 (List.eq_nil_of_length_eq_zero this)
  let lifted : List (List (st.compVerts Kc)) :=
    ls.attach.map fun item => lift item.1 (hpaths item.1 item.2).2.2
  have hge := opt_ge_sum_of_disjoint_vertexPaths (H := G.induce (st.compVerts Kc)) lifted
    (by
      intro q hq
      obtain ⟨item, _, rfl⟩ := List.mem_map.mp hq
      have hi := hpaths item.1 item.2
      exact ⟨hlift_vp item.1 hi.2.2 hi.1, by rw [hlift_len]; exact hi.2.1⟩)
    (by
      rw [List.pairwise_map]
      have hpw_att : ls.attach.Pairwise (fun a b => ∀ x ∈ a.1, x ∉ b.1) :=
        (List.pairwise_map (f := Subtype.val) (R := fun l₁ l₂ => ∀ x ∈ l₁, x ∉ l₂)).mp
          (by simpa using hdisj)
      refine hpw_att.imp fun {a b} h x hx₁ hx₂ => ?_
      have hx₁' : x.1 ∈ a.1 := by
        obtain ⟨y, hy, hyeq⟩ := List.mem_pmap.mp hx₁
        exact (congrArg Subtype.val hyeq) ▸ hy
      have hx₂' : x.1 ∈ b.1 := by
        obtain ⟨y, hy, hyeq⟩ := List.mem_pmap.mp hx₂
        exact (congrArg Subtype.val hyeq) ▸ hy
      exact h x.1 hx₁' hx₂')
  have hsum : (lifted.map List.length).sum = (ls.map List.length).sum := by
    have hmap : lifted.map List.length = ls.attach.map fun item => item.1.length := by
      simp only [lifted, List.map_map, Function.comp_def, hlift_len]
    rw [hmap, List.attach_map_val]
  exact hsum ▸ hge

/-- **Lemma 14 (`lemma14`, `main.tex:1312`)**: Whenever a raw-critical component `K` has a Lemma 14
shortcut (i.e., is both raw-critical and internally responsible), `G[V(K)]` admits a feasible
solution of order `≥ 7` when `K_c` is an edge (`s(K) = 8`, structure `#1`), and of order `≥ 12`
when `K_c` is a $5$-path (`s(K) = 14`, structures `A` and `B`). -/
theorem lemma14 [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hsh : st.HasLemma14Shortcut Kc) :
    ((∃ e, Kc = .edge e) → st.compS Kc = 8 ∧ 7 ≤ opt (G.induce (st.compVerts Kc))) ∧
    ((∃ p, Kc = .fivePath p) → st.compS Kc = 14 ∧ 12 ≤ opt (G.induce (st.compVerts Kc))) ∧
    (11 * st.compS Kc < 14 * opt (G.induce (st.compVerts Kc))) := by
  have hsub_comp : ∀ A : Set V, A ⊆ Kc.verts → st.anchorRegion Kc A ⊆ st.compVerts Kc := by
    intro A hA z hz
    rw [st.mem_anchorRegion_iff] at hz
    rw [st.mem_compVerts_iff]
    rcases hz with hzA | ⟨a, _, S, hSm, hzS⟩
    · exact Or.inl (hA hzA)
    · obtain ⟨w, hsat⟩ := st.mem_anchorSats_iff.mp hSm
      exact Or.inr ⟨S, st.mem_satsOf_iff.mpr ⟨a, w, hsat⟩, hzS⟩
  cases Kc with
  | triangle _ _ _ _ _ _ _ => exact False.elim hsh.2
  | star _ _ _ _ _ _ _ _ => exact False.elim hsh.2
  | edge e =>
    have hKc := (st.isRawCritical_iff.mp hsh.1).1
    have hv_mem : e.v ∈ (HComp.edge e).verts := by simp [HComp.verts_edge, EdgeComp.verts_eq]
    have hw_mem : e.w ∈ (HComp.edge e).verts := by simp [HComp.verts_edge, EdgeComp.verts_eq]
    have hcases := (RescueState.hasLemma14Shortcut_edge_iff.mp hsh).2
    have hs8 : st.compS (.edge e) = 8 := by
      rw [st.compS_edge hKc]
      rcases hcases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have h7 : 7 ≤ opt (G.induce (st.compVerts (.edge e))) := by
      have hex7 : ∃ l : List V, IsVertexPath G l ∧ 7 ≤ l.length ∧
          ∀ z ∈ l, z ∈ st.compVerts (.edge e) := by
        rcases hcases with ⟨h1, h2, S, w, x, hsat, hx, hg⟩ | ⟨h1, h2, S, w, x, hsat, hx, hg⟩
        · obtain ⟨l, hvp, hlen, hreg⟩ :=
            exists_lemma14_sevenPath st hKc hv_mem hw_mem e.adj.ne h1 (by omega) hsat hx hg
          exact ⟨l, hvp, hlen, fun z hz => hsub_comp _
            (by intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
                rcases hy with rfl | rfl <;> assumption) (hreg z hz)⟩
        · obtain ⟨l, hvp, hlen, hreg⟩ :=
            exists_lemma14_sevenPath st hKc hw_mem hv_mem e.adj.ne.symm h1 (by omega) hsat hx hg
          exact ⟨l, hvp, hlen, fun z hz => hsub_comp _
            (by intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
                rcases hy with rfl | rfl <;> assumption) (hreg z hz)⟩
      obtain ⟨l, hvp, hlen, hsub⟩ := hex7
      have hge := opt_induce_compVerts_ge st [l]
        (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨hvp, by omega, hsub⟩)
        (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hge
      omega
    exact ⟨fun _ => ⟨hs8, h7⟩, fun ⟨_, h⟩ => (by cases h), by omega⟩
  | fivePath p =>
    have hKc := (st.isRawCritical_iff.mp hsh.1).1
    have hnd := p.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hv₁ : p.v₁ ∈ (HComp.fivePath p).verts := by
      simp [HComp.verts_fivePath, FivePathComp.verts_eq]
    have hv₂ : p.v₂ ∈ (HComp.fivePath p).verts := by
      simp [HComp.verts_fivePath, FivePathComp.verts_eq]
    have hv₃ : p.v₃ ∈ (HComp.fivePath p).verts := by
      simp [HComp.verts_fivePath, FivePathComp.verts_eq]
    have hv₄ : p.v₄ ∈ (HComp.fivePath p).verts := by
      simp [HComp.verts_fivePath, FivePathComp.verts_eq]
    have hv₅ : p.v₅ ∈ (HComp.fivePath p).verts := by
      simp [HComp.verts_fivePath, FivePathComp.verts_eq]
    have hcases := (RescueState.hasLemma14Shortcut_fivePath_iff.mp hsh).2
    have hs14 : st.compS (.fivePath p) = 14 := by
      rw [st.compS_fivePath hKc]
      rcases hcases with ⟨a, b, c, d, e', _⟩ | ⟨a, b, c, d, e', _⟩ |
        ⟨a, b, c, d, e', _⟩ | ⟨a, b, c, d, e', _⟩ <;> omega
    have h12 : 12 ≤ opt (G.induce (st.compVerts (.fivePath p))) := by
      have helper : ∀ {u v : V}, u ∈ (HComp.fivePath p).verts → v ∈ (HComp.fivePath p).verts →
          u ≠ v → u ≠ p.v₃ → v ≠ p.v₃ →
          st.anchorDeg (.fivePath p) u = 2 → 1 ≤ st.anchorDeg (.fivePath p) v →
          st.anchorDeg (.fivePath p) p.v₃ = 2 →
          (∃ S w x, st.satMap S = some (.fivePath p, u, w) ∧ x ∈ S.verts ∧ G.Adj v x) →
          12 ≤ opt (G.induce (st.compVerts (.fivePath p))) := by
        intro u v hu hv huv hu3 hv3 hdu hdv hd3 ⟨S, w, x, hsat, hx, hg⟩
        obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
          exists_lemma14_sevenPath st hKc hu hv huv hdu hdv hsat hx hg
        obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ := st.exists_anchorP hKc hd3
        have hdisj_reg : Disjoint (st.anchorRegion (.fivePath p) ({u, v} : Set V))
            (st.anchorRegion (.fivePath p) {p.v₃}) :=
          st.disjoint_anchorRegion hKc
            (by intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
                rcases hy with rfl | rfl <;> assumption)
            (Set.singleton_subset_iff.mpr hv₃)
            (by rw [Set.disjoint_left]; intro y hy1 hy2
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy1 hy2
                subst hy2; rcases hy1 with rfl | rfl
                · exact hu3 rfl
                · exact hv3 rfl)
        have hsub1 : ({u, v} : Set V) ⊆ (HComp.fivePath p).verts := by
          intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl <;> assumption
        have hge := opt_induce_compVerts_ge st [l₁, l₂]
          (by
            intro q hq; rw [List.mem_cons, List.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact ⟨hl₁_vp, by omega, fun z hz => hsub_comp _ hsub1 (hl₁_reg z hz)⟩
            · exact ⟨isVertexPath_map_le (st.compGraph_le (.fivePath p)) hl₂_vp, by omega,
                fun z hz => hsub_comp _ (Set.singleton_subset_iff.mpr hv₃) (hl₂_reg z hz)⟩)
          (by
            rw [List.pairwise_pair]
            intro z hz1 hz2
            exact Set.disjoint_left.mp hdisj_reg (hl₁_reg z hz1) (hl₂_reg z hz2))
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hge
        omega
      rcases hcases with ⟨d1, d2, d3, _, _, hex⟩ | ⟨_, _, d3, d4, d5, hex⟩ |
        ⟨d1, d2, d3, _, _, hex⟩ | ⟨_, _, d3, d4, d5, hex⟩
      · exact helper hv₁ hv₂ hnd.1.1 hnd.1.2.1 hnd.2.1.1 d1 (by omega) d3 hex
      · exact helper hv₅ hv₄ (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2) (Ne.symm hnd.2.2.1.1)
          d5 (by omega) d3 hex
      · exact helper hv₂ hv₁ (Ne.symm hnd.1.1) hnd.2.1.1 hnd.1.2.1 d2 (by omega) d3 hex
      · exact helper hv₄ hv₅ hnd.2.2.2.1 (Ne.symm hnd.2.2.1.1) (Ne.symm hnd.2.2.1.2)
          d4 (by omega) d3 hex
    exact ⟨fun ⟨_, h⟩ => (by cases h), fun _ => ⟨hs14, h12⟩, by omega⟩

/-- Effective criticality after Lemma 14 reclassification (`main.tex:1343–1346`): a component is
*critical* iff it is raw-critical and does not admit a Lemma 14 shortcut. -/
def RescueState.IsCritical {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : Prop :=
  st.IsRawCritical Kc ∧ ¬st.HasLemma14Shortcut Kc

/-- Characterization of `RescueState.IsCritical`. -/
theorem RescueState.isCritical_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc : HComp G} :
    st.IsCritical Kc ↔ st.IsRawCritical Kc ∧ ¬st.HasLemma14Shortcut Kc := by rfl

/-- `IsCritical` is preserved whenever two `RescueState`s agree on `Kc` and its satellites. -/
theorem RescueState.isCritical_iff_of_agree {G : SimpleGraph V} {res : Phase1Result G}
    {st₁ st₂ : RescueState res} {Kc : HComp G}
    (hnone : st₁.satMap Kc = st₂.satMap Kc)
    (hagree : ∀ S, (∃ a w, st₁.satMap S = some (Kc, a, w)) ∨
        (∃ a w, st₂.satMap S = some (Kc, a, w)) → st₁.satMap S = st₂.satMap S) :
    st₁.IsCritical Kc ↔ st₂.IsCritical Kc := by
  rw [RescueState.isCritical_iff, RescueState.isCritical_iff,
    (RescueState.local_eq_of_agree hnone hagree).2.2.2.2.2.2.2,
    RescueState.hasLemma14Shortcut_iff_of_agree hnone hagree]

/-- **Definition 9 (`def09`, `main.tex:1227, 1345`)**: A `2`-anchor `a` of an effectively critical
component `Kc`. -/
def RescueState.IsCriticalAnchor {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) (a : V) : Prop :=
  st.IsCritical Kc ∧ Kc.IsAnchor a ∧ st.anchorDeg Kc a = 2

/-- Characterization of `RescueState.IsCriticalAnchor`. -/
theorem RescueState.isCriticalAnchor_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc : HComp G} {a : V} :
    st.IsCriticalAnchor Kc a ↔
      st.IsCritical Kc ∧ Kc.IsAnchor a ∧ st.anchorDeg Kc a = 2 := by rfl

/-- **Definition 9 (`def09`, `main.tex:1230, 1345`)**: A satellite element `S` whose rescue-anchor
is a critical `2`-anchor. -/
def RescueState.IsCriticalSat {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (S : HComp G) : Prop :=
  ∃ Kc a w, st.satMap S = some (Kc, a, w) ∧ st.IsCriticalAnchor Kc a

/-- Characterization of `RescueState.IsCriticalSat`. -/
theorem RescueState.isCriticalSat_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {S : HComp G} :
    st.IsCriticalSat S ↔
      ∃ Kc a w, st.satMap S = some (Kc, a, w) ∧ st.IsCriticalAnchor Kc a := by rfl

/-- Every critical satellite is also a raw-critical satellite. -/
theorem RescueState.isCriticalSat_to_raw {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {S : HComp G} (h : st.IsCriticalSat S) : st.IsRawCriticalSat S := by
  obtain ⟨Kc, a, w, hsat, hca⟩ := st.isCriticalSat_iff.mp h
  exact st.isRawCriticalSat_iff.mpr ⟨Kc, a, w, hsat, ⟨hca.1.1, hca.2.1, hca.2.2⟩⟩

/-- Effective component optimum (`main.tex:1340–1342`): uses the Lemma 14 `G[V(K)]` solution on
components with a Lemma 14 shortcut and `compOpt st Kc` otherwise. -/
noncomputable def RescueState.effCompOpt {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : ℕ := by
  classical
  exact if st.HasLemma14Shortcut Kc then opt (G.induce (st.compVerts Kc)) else st.compOpt Kc

/-- `compOpt st Kc ≤ effCompOpt st Kc`. -/
theorem RescueState.compOpt_le_effCompOpt [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) :
    st.compOpt Kc ≤ st.effCompOpt Kc := by
  classical
  dsimp only [RescueState.effCompOpt]
  split_ifs
  · exact st.compOpt_le_induce Kc
  · exact le_rfl

/-- `effCompOpt st Kc ≤ opt (G.induce (st.compVerts Kc))`. -/
theorem RescueState.effCompOpt_le_induce [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) :
    st.effCompOpt Kc ≤ opt (G.induce (st.compVerts Kc)) := by
  classical
  dsimp only [RescueState.effCompOpt]
  split_ifs
  · exact le_rfl
  · exact st.compOpt_le_induce Kc

/-- Every non-critical center `Kc` satisfies `11 * compS st Kc < 14 * effCompOpt st Kc`
(`main.tex:1342–1343`). -/
theorem RescueState.non_critical_ratio_lt [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc) (hnc : ¬st.IsCritical Kc) :
    11 * st.compS Kc < 14 * st.effCompOpt Kc := by
  classical
  by_cases hsh : st.HasLemma14Shortcut Kc
  · dsimp only [RescueState.effCompOpt]
    simp only [hsh, ↓reduceIte]
    exact (lemma14 st hsh).2.2
  · have hnraw : ¬st.IsRawCritical Kc := fun h => hnc ⟨h, hsh⟩
    have hlt : 11 * st.compS Kc < 14 * st.compOpt Kc := by
      by_contra hle; exact hnraw (st.isRawCritical_iff.mpr ⟨hKc, by omega⟩)
    exact hlt.trans_le (Nat.mul_le_mul_left 14 (st.compOpt_le_effCompOpt Kc))

end Lemma14AndEffectiveCriticality

end Papers.arxiv_2304_12779
