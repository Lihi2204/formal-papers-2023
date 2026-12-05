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

public import Papers.arxiv_2304_12779.Responsibility

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Operations 1–3, Termination, and Bounding `opt(G)` (Operations 1–3, Lemmas 15–17, Notations 8–9)

This module formalizes Section 3.4 and Section 3.5 of Gong–Chen–Lin–Zhan (`arXiv:2304.12779`):

1. **Operations 1, 2, and 3 (`CanApplyOp1`, `CanApplyOp2`, `CanApplyOp3`, `main.tex:1363–1667`)**
   together with state-transition constructors proving that every operation preserves `RescueState`
   and strictly decreases the integer potential `Φ = n_0 + 2 * n_{cc} - 3 * n_c`.
2. **Lemma 15 (`lemma15`, `main.tex:1778`)**: any `G`-edge `{v, v'}` from a critical satellite `S`
   to `v' ∉ V(S)` that is neither a `2`-anchor nor a responsible `1`-anchor triggers one of
   Operations 1–3.
3. **Lemma 16 (`lemma16_exists_terminal`, `main.tex:1799`)**: repeatedly applying Operations 1–3
   terminates in at most `4 * |V(G)|` iterations at a terminal state where none of Operations 1–3
   is applicable.
4. **Notations 8–9 (`setR`, `setK`, `setKi`, `setKic`, `setRc`, `setUc`, `graphGc`,
   `main.tex:1822–1861`)** and **Lemma 17 (`lemma17`, `main.tex:1863`)**:
   `opt(G) ≤ opt(G_c) + 7 * ∑_{i=1}^5 i * |𝒦_i|`.

## Main definitions

- `RescueState.zeroAnchorSet`, `zeroAnchorCount`, `centerCount`, `critCompCount`, `potential`:
  quantities tracked in the termination potential.
- `CanApplyOp1`, `CanApplyOp2`, `CanApplyOp3`, `OpApplicable`: applicability predicates for
  Operations 1–3.
- `RescueState.setR`, `setK`, `compRCount`, `setKi`, `setKic`, `setRc`, `setUc`, `graphGc`:
  Notations 8–9.

## Main results

- `op1_step`, `op2_step`, `op3_step`: valid transitions strictly decreasing `potential`.
- `lemma15`: **Lemma 15**.
- `lemma16_exists_terminal`: **Lemma 16** (termination in `≤ 4 * Nat.card V` steps).
- `lemma17`: **Lemma 17** (see `BoundingOpt.lean`).
- `RescueState.exists_fivePath_packing_Rc`: Step 5(b) packing `⋃_{v ∈ R_c} P_v` of order
  `≥ 5 * |R_c|` inside `R_c ∪ U_c`.
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section PotentialAndOperations

variable {V : Type*}

/-- Set of `0`-anchors in `H + C`. -/
def RescueState.zeroAnchorSet {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : Set V :=
  {v : V | ∃ M, st.IsCenter M ∧ M.IsAnchor v ∧ st.anchorDeg M v = 0}

/-- Characterization of `RescueState.zeroAnchorSet`. -/
theorem RescueState.mem_zeroAnchorSet_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {v : V} :
    v ∈ st.zeroAnchorSet ↔ ∃ M, st.IsCenter M ∧ M.IsAnchor v ∧ st.anchorDeg M v = 0 := by rfl

/-- Number `n_0` of `0`-anchors in `H + C`. -/
noncomputable def RescueState.zeroAnchorCount {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : ℕ :=
  st.zeroAnchorSet.ncard

/-- Number `n_c` of center components in `H + C`. -/
noncomputable def RescueState.centerCount {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : ℕ :=
  ({M : HComp G | st.IsCenter M}).ncard

/-- Number `n_{cc}` of effectively critical components in `H + C`. -/
noncomputable def RescueState.critCompCount {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : ℕ :=
  ({M : HComp G | st.IsCritical M}).ncard

/-- Integer potential `Φ = n_0 + 2 * n_{cc} - 3 * n_c` strictly decreasing on every step of
Operations 1, 2, and 3 (refining Lemma 16's `n_0 + n_{cc} - 3 * n_c` to cover the edge-on-star
case in Operation 2). -/
noncomputable def RescueState.potential {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : ℤ :=
  (st.zeroAnchorCount : ℤ) + 2 * (st.critCompCount : ℤ) - 3 * (st.centerCount : ℤ)

/-- Every `HComp G` has a nonempty vertex set. -/
private theorem HComp.verts_nonempty {G : SimpleGraph V} (K : HComp G) : K.verts.Nonempty := by
  cases K with
  | fivePath p => exact ⟨p.v₁, by simp [HComp.verts_fivePath, FivePathComp.verts_eq]⟩
  | edge e => exact ⟨e.v, by simp [HComp.verts_edge, EdgeComp.verts_eq]⟩
  | triangle v _ _ _ _ _ _ => exact ⟨v, by simp [HComp.verts_triangle]⟩
  | star c _ _ _ _ _ _ _ => exact ⟨c, by rw [HComp.verts_star]; exact Set.mem_insert _ _⟩

/-- Upper and lower bounds on the potential: `-3 * n ≤ Φ ≤ n`. -/
theorem RescueState.potential_bounds [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) :
    -3 * (Nat.card V : ℤ) ≤ st.potential ∧ st.potential ≤ (Nat.card V : ℤ) := by
  have h0 : st.zeroAnchorCount ≤ Nat.card V := by
    rw [RescueState.zeroAnchorCount, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hcc_le : st.critCompCount ≤ st.centerCount := by
    rw [RescueState.critCompCount, RescueState.centerCount]
    exact Set.ncard_le_ncard (fun M h => (st.isRawCritical_iff.mp (st.isCritical_iff.mp h).1).1)
      ((List.finite_toSet res.comps).subset fun M h => (st.isCenter_iff.mp h).1)
  have hc_le : st.centerCount ≤ Nat.card V := by
    let Cset : Set (HComp G) := {M : HComp G | st.IsCenter M}
    have hfinC : Cset.Finite :=
      (List.finite_toSet res.comps).subset fun M h => (st.isCenter_iff.mp h).1
    have : Finite Cset := hfinC.to_subtype
    choose f hf using fun M : Cset => M.1.verts_nonempty
    have hinj : Function.Injective f := by
      intro M₁ M₂ heq
      by_contra hne
      exact Set.disjoint_left.mp
        (res.disjoint_comps (st.isCenter_iff.mp M₁.2).1 (st.isCenter_iff.mp M₂.2).1
          (fun h => hne (Subtype.ext h))) (hf M₁) (heq ▸ hf M₂)
    calc st.centerCount = Cset.ncard := rfl
      _ = Nat.card Cset := (Nat.card_coe_set_eq Cset).symm
      _ = (Set.range f).ncard := (Set.ncard_range_of_injective hinj).symm
      _ ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = Nat.card V := Set.ncard_univ V
  rw [RescueState.potential]
  omega

/-- Helper: a bad non-triangle component `S'` with anchor `v'` has at most one other anchor. -/
private theorem bad_nonTriangle_other_anchors_le_one {G : SimpleGraph V} {S' : HComp G}
    (hbad : S'.isBad) (hntri : ¬S'.isTriangle) {v' : V} (hv' : S'.IsAnchor v') :
    ∃ u : V, ∀ x : V, S'.IsAnchor x → x ≠ v' → x = u := by
  cases S' with
  | fivePath q => exact absurd (HComp.isFivePath_fivePath q) (HComp.isBad_iff.mp hbad)
  | triangle v u z hnd h1 h2 h3 =>
    exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2 h3) hntri
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    have hvc : v' = c := (HComp.isAnchor_star_iff).mp hv'
    refine ⟨c, fun x hx hne' => ?_⟩
    exact absurd (((HComp.isAnchor_star_iff).mp hx).trans hvc.symm) hne'
  | edge e =>
    have hve : v' = e.v ∨ v' = e.w := by
      simpa [HComp.isAnchor_edge_iff, EdgeComp.verts_eq] using hv'
    rcases hve with rfl | rfl
    · refine ⟨e.w, fun x hx hne' => ?_⟩
      have hxe : x = e.v ∨ x = e.w := by
        simpa [HComp.isAnchor_edge_iff, EdgeComp.verts_eq] using hx
      exact hxe.resolve_left hne'
    · refine ⟨e.v, fun x hx hne' => ?_⟩
      have hxe : x = e.v ∨ x = e.w := by
        simpa [HComp.isAnchor_edge_iff, EdgeComp.verts_eq] using hx
      exact hxe.resolve_right hne'

/-- Helper: if `G.Adj x y` between distinct components `M₁, M₂ ∈ res.comps` where `M₂.isBad`, then
`¬M₁.isTriangle` and `M₁.IsAnchor x` (from Lemma 3(3)). -/
private theorem isAnchor_of_adj_bad {G : SimpleGraph V} {res : Phase1Result G}
    {M₁ M₂ : HComp G} (h1 : M₁ ∈ res.comps) (h2 : M₂ ∈ res.comps) (hne : M₁ ≠ M₂)
    {x y : V} (hx : x ∈ M₁.verts) (hy : y ∈ M₂.verts) (hG : G.Adj x y) (h2bad : M₂.isBad) :
    ¬M₁.isTriangle ∧ M₁.IsAnchor x := by
  have hntri : ¬M₁.isTriangle := fun ht =>
    HComp.isBad_iff.mp h2bad
      (HComp.isFivePath_of_isInternalNonMiddle
        (res.adj_starSat_or_triangle M₁ h1 M₂ h2 hne x hx y hy hG (Or.inr ht))).1
  have hanc : M₁.IsAnchor x := by
    by_contra hna
    have hss := M₁.isStarSatellite_of_not_isAnchor hx hntri hna
    exact HComp.isBad_iff.mp h2bad
      (HComp.isFivePath_of_isInternalNonMiddle
        (res.adj_starSat_or_triangle M₁ h1 M₂ h2 hne x hx y hy hG (Or.inl hss))).1
  exact ⟨hntri, hanc⟩

/-- Local helper building a `RescueState res` with `satMap` definitionally equal to `f`. -/
private def mkRescueState [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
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
    have hle := pccWeight_le_maxPCCWeight res hpcc
    have hge : maxPCCWeight res ≤ pccWeight res (rescueGraphOfSatMap f) := by
      rw [← st.max_weight, pccWeight_eq, pccWeight_eq]
      refine Set.ncard_le_ncard ?_
        ((List.finite_toSet res.comps).subset fun _ h => h.1)
      intro B ⟨hB, hbad, hsatB⟩
      exact ⟨hB, hbad, hpres B hB hbad (st.rescueGraph_eq.symm ▸ hsatB)⟩
    exact le_antisymm hle hge

/-- **Operation 1 (`op01`, `main.tex:1363`)** applicability predicate. -/
def CanApplyOp1 {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (S : HComp G) (v v' : V) : Prop :=
  st.IsCriticalSat S ∧ v ∈ S.verts ∧ G.Adj v v' ∧
  ∃ K' : HComp G, st.IsCenter K' ∧ K'.IsAnchor v' ∧
    (st.anchorDeg K' v' = 0 ∨
      (st.anchorDeg K' v' = 1 ∧
        ∀ st' : RescueState res, st'.satMap = st.moveSatMap S K' v' v →
          st'.critCompCount < st.critCompCount))

/-- **Operation 2 (`op02`, `main.tex:1544`)** applicability predicate. -/
def CanApplyOp2 {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (S : HComp G) (v v' : V) : Prop :=
  st.IsCriticalSat S ∧ v ∈ S.verts ∧ G.Adj v v' ∧
  ∃ S' K' : HComp G, ∃ a' w' : V, S' ≠ S ∧ st.satMap S' = some (K', a', w') ∧
    v' ∈ S'.verts ∧ ¬K'.isFivePath ∧ ∀ X ∈ st.satsOf K', X = S'

/-- **Operation 3 (`op03`, `main.tex:1645`)** applicability predicate. -/
def CanApplyOp3 {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (S : HComp G) (v v' : V) : Prop :=
  st.IsCriticalSat S ∧ v ∈ S.verts ∧ G.Adj v v' ∧
  ∃ S' K' : HComp G, ∃ a' w' : V, S' ≠ S ∧ st.satMap S' = some (K', a', w') ∧
    v' ∈ S'.verts ∧ (K'.isFivePath ∨ ∃ S'' ∈ st.satsOf K', S'' ≠ S')

/-- Whether any of Operations 1, 2, or 3 is applicable to `st`. -/
def OpApplicable {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : Prop :=
  ∃ S v v', CanApplyOp1 st S v v' ∨ CanApplyOp2 st S v v' ∨ CanApplyOp3 st S v v'

/-- Characterization of `OpApplicable`. -/
theorem opApplicable_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} :
    OpApplicable st ↔
      ∃ S v v', CanApplyOp1 st S v v' ∨ CanApplyOp2 st S v v' ∨ CanApplyOp3 st S v v' := by rfl

/-- **Operation 1 transition (`op01`, `main.tex:1363–1384`)**: produces a new `RescueState res`
whose potential strictly decreases by at least `1`. -/
theorem op1_step [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {S : HComp G} {v v' : V} (hop : CanApplyOp1 st S v v') :
    ∃ st' : RescueState res, st'.potential + 1 ≤ st.potential := by
  obtain ⟨hScrit, hvS, hGvv', K', hK', hv'_anc, hbr⟩ := hop
  obtain ⟨K, a, w₀, hsat, hca'⟩ := st.isCriticalSat_iff.mp hScrit
  have hca := st.isCriticalAnchor_iff.mp hca'
  have hKraw := (st.isCritical_iff.mp hca.1).1
  have hkeep : (∃ S₂, S₂ ≠ S ∧ S₂ ∈ st.satsOf K) ∨ K.isFivePath :=
    Or.inl ((st.rawCritical_structure hKraw).2.2 S a w₀ hsat)
  have hv'_le1 : st.anchorDeg K' v' ≤ 1 := by rcases hbr with h0 | ⟨h1, _⟩ <;> omega
  let st' := st.moveSat hsat hkeep hK' hv'_anc (Or.inr hv'_le1) hvS hGvv'.symm
  have hmap : st'.satMap = st.moveSatMap S K' v' v :=
    st.moveSat_satMap hsat hkeep hK' hv'_anc (Or.inr hv'_le1) hvS hGvv'.symm
  have hK'p := st.isCenter_iff.mp hK'
  have hKp := st.isCenter_iff.mp (st.isRawCritical_iff.mp hKraw).1
  have hSneK : S ≠ K := (st.center_valid S K a w₀ hsat).2.1
  have hSneK' : S ≠ K' := fun h => by rw [h, hK'p.2.1] at hsat; cases hsat
  -- Centers are identical (`n_c` unchanged).
  have hcenters : {M : HComp G | st'.IsCenter M} = {M : HComp G | st.IsCenter M} := by
    ext M
    simp only [Set.mem_ofPred_eq]
    by_cases hMK : M = K
    · subst hMK
      have hK_c : st.IsCenter M := (st.isRawCritical_iff.mp hKraw).1
      have hK_c' : st'.IsCenter M := by
        obtain ⟨S₂, hS₂ne, hS₂m⟩ := (st.rawCritical_structure hKraw).2.2 S a w₀ hsat
        obtain ⟨a₂, w₂, hsat₂⟩ := st.mem_satsOf_iff.mp hS₂m
        exact st'.isCenter_iff.mpr ⟨hKp.1,
          by rw [hmap, st.moveSatMap_ne K' v' v hSneK.symm]; exact hKp.2.1,
          Or.inr ⟨S₂, a₂, w₂, by rw [hmap, st.moveSatMap_ne K' v' v hS₂ne]; exact hsat₂⟩⟩
      simp [hK_c, hK_c']
    · by_cases hMK' : M = K'
      · subst hMK'
        have hK'_c' : st'.IsCenter M :=
          st'.isCenter_iff.mpr ⟨hK'p.1,
            by rw [hmap, st.moveSatMap_ne M v' v hSneK'.symm]; exact hK'p.2.1,
            Or.inr ⟨S, v', v, by rw [hmap, st.moveSatMap_self]⟩⟩
        simp [hK', hK'_c']
      · by_cases hMS : M = S
        · subst hMS
          have h1 : ¬st.IsCenter M := fun h => by
            rw [(st.isCenter_iff.mp h).2.1] at hsat; cases hsat
          have h2 : ¬st'.IsCenter M := fun h => by
            have := (st'.isCenter_iff.mp h).2.1
            rw [hmap, st.moveSatMap_self] at this; cases this
          simp [h1, h2]
        · exact (RescueState.local_eq_of_agree
            (by rw [hmap, st.moveSatMap_ne K' v' v hMS])
            (fun X hX => by
              by_cases hXS : X = S
              · subst hXS
                exfalso
                rcases hX with ⟨b, u, hu⟩ | ⟨b, u, hu⟩
                · rw [hmap, st.moveSatMap_self] at hu; injection hu with hp
                  exact hMK' (congrArg Prod.fst hp).symm
                · rw [hsat] at hu; injection hu with hp
                  exact hMK (congrArg Prod.fst hp).symm
              · rw [hmap, st.moveSatMap_ne K' v' v hXS])).2.2.2.2.2.2.1
  have hnc_eq : st'.centerCount = st.centerCount := by
    rw [RescueState.centerCount, RescueState.centerCount, hcenters]
  -- Every `0`-anchor of `st'` is already a `0`-anchor of `st`!
  have hzero_sub : st'.zeroAnchorSet ⊆ st.zeroAnchorSet := by
    intro x hx
    obtain ⟨M, hMc', hx_anc, hx0'⟩ := st'.mem_zeroAnchorSet_iff.mp hx
    have hMc : st.IsCenter M := by
      have : M ∈ {M : HComp G | st'.IsCenter M} := hMc'
      rw [hcenters] at this; exact this
    refine st.mem_zeroAnchorSet_iff.mpr ⟨M, hMc, hx_anc, ?_⟩
    have hdeg := RescueState.anchorDeg_moveSat hsat hmap M x
    by_cases h1 : M = K' ∧ x = v'
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : ¬(M = K ∧ x = a) := fun ⟨hEq, hxa⟩ => by
        subst hEq; subst hxa; have := hca.2.2; omega
      have := hdeg.1 ⟨rfl, rfl, hne⟩; omega
    · by_cases h2 : M = K ∧ x = a
      · rcases h2 with ⟨rfl, rfl⟩
        have := hdeg.2.1 ⟨rfl, rfl, h1⟩; have := hca.2.2; omega
      · have := hdeg.2.2 (by simp [h1, h2]); omega
  have hdeg_check : ∀ M, M ≠ K → M ≠ K' → (st'.IsCritical M ↔ st.IsCritical M) := by
    intro M hMK hMK'
    by_cases hMS : M = S
    · subst hMS
      have h1 : ¬st.IsCritical M := fun h => by
        rw [(st.isCenter_iff.mp (st.isRawCritical_iff.mp (st.isCritical_iff.mp h).1).1).2.1] at hsat
        cases hsat
      have h2 : ¬st'.IsCritical M := fun h => by
        have := (st'.isCenter_iff.mp (st'.isRawCritical_iff.mp (st'.isCritical_iff.mp h).1).1).2.1
        rw [hmap, st.moveSatMap_self] at this; cases this
      simp [h1, h2]
    · exact RescueState.isCritical_iff_of_agree
        (by rw [hmap, st.moveSatMap_ne K' v' v hMS])
        (fun X hX => by
          by_cases hXS : X = S
          · subst hXS; exfalso
            rcases hX with ⟨b, u, hu⟩ | ⟨b, u, hu⟩
            · rw [hmap, st.moveSatMap_self] at hu; injection hu with hp
              exact hMK' (congrArg Prod.fst hp).symm
            · rw [hsat] at hu; injection hu with hp
              exact hMK (congrArg Prod.fst hp).symm
          · rw [hmap, st.moveSatMap_ne K' v' v hXS])
  refine ⟨st', ?_⟩
  rcases hbr with hv'0 | ⟨hv'1, hdec⟩
  · -- Branch (a): `v'` is a `0`-anchor of `K'`: `n_0` drops by `1` and `n_{cc}` does not increase!
    have hv'_in : v' ∈ st.zeroAnchorSet := st.mem_zeroAnchorSet_iff.mpr ⟨K', hK', hv'_anc, hv'0⟩
    have hv'_out : v' ∉ st'.zeroAnchorSet := by
      intro hm
      obtain ⟨M, hMc', hv'_ancM, hv'0'⟩ := st'.mem_zeroAnchorSet_iff.mp hm
      have hEq : M = K' := by
        by_contra hne
        exact Set.disjoint_left.mp
          (res.disjoint_comps (st'.isCenter_iff.mp hMc').1 hK'p.1 hne)
          (HComp.mem_verts_of_isAnchor hv'_ancM) (HComp.mem_verts_of_isAnchor hv'_anc)
      subst hEq
      have hne : ¬(M = K ∧ v' = a) := fun ⟨hEq, hxa⟩ => by
        subst hEq; subst hxa; have := hca.2.2; omega
      have := (RescueState.anchorDeg_moveSat hsat hmap M v').1 ⟨rfl, rfl, hne⟩
      omega
    have hn0_lt : st'.zeroAnchorCount < st.zeroAnchorCount :=
      Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
        ⟨hzero_sub, fun h => hv'_out (h ▸ hv'_in)⟩) (Set.toFinite _)
    have hncc_le : st'.critCompCount ≤ st.critCompCount := by
      by_cases hEq : K' = K
      · subst hEq
        have hnotK' : ¬st'.IsCritical K' :=
          (fact02_move_zero hKraw hsat hca.2.2 hv'_anc hv'0 hmap).2
        have hsub : {M : HComp G | st'.IsCritical M} ⊆ {M : HComp G | st.IsCritical M} := by
          intro M hM
          by_cases hMK : M = K'
          · subst hMK; exact absurd hM hnotK'
          · exact (hdeg_check M hMK hMK).mp hM
        exact Set.ncard_le_ncard hsub
          ((List.finite_toSet res.comps).subset fun M h =>
            (st.isCenter_iff.mp (st.isRawCritical_iff.mp (st.isCritical_iff.mp h).1).1).1)
      · have hnotK : ¬st'.IsCritical K := by
          refine (fact02_delete hKraw hsat hca.2.2
            (by rw [hmap, st.moveSatMap_ne K' v' v hSneK.symm]; exact hKp.2.1)
            (by rintro ⟨b, u, hu⟩; rw [hmap, st.moveSatMap_self] at hu; injection hu with hp
                exact hEq (congrArg Prod.fst hp))
            (fun X hXS _ => by rw [hmap, st.moveSatMap_ne K' v' v hXS])).2.1
        have hsub : {M : HComp G | st'.IsCritical M} ⊆
            insert K' ({M : HComp G | st.IsCritical M} \ {K}) := by
          intro M hM
          by_cases hMK' : M = K'
          · exact hMK' ▸ Set.mem_insert _ _
          · by_cases hMK : M = K
            · subst hMK; exact absurd hM hnotK
            · exact Set.mem_insert_of_mem K' ⟨(hdeg_check M hMK hMK').mp hM, hMK⟩
        have hfin : {M : HComp G | st.IsCritical M}.Finite :=
          (List.finite_toSet res.comps).subset fun M h =>
            (st.isCenter_iff.mp (st.isRawCritical_iff.mp (st.isCritical_iff.mp h).1).1).1
        have h1 : ({M : HComp G | st'.IsCritical M}).ncard ≤
            ({M : HComp G | st.IsCritical M} \ {K}).ncard + 1 :=
          (Set.ncard_le_ncard hsub ((hfin.sdiff).insert K')).trans (Set.ncard_insert_le _ _)
        have h2 : ({M : HComp G | st.IsCritical M} \ {K}).ncard + 1 =
            ({M : HComp G | st.IsCritical M}).ncard := by
          have hmemK : K ∈ {M : HComp G | st.IsCritical M} := hca.1
          rw [← Set.ncard_insert_of_notMem (a := K) (by simp) hfin.sdiff,
            Set.insert_sdiff_singleton, Set.insert_eq_of_mem hmemK]
        rw [RescueState.critCompCount, RescueState.critCompCount]; omega
    rw [RescueState.potential, RescueState.potential, hnc_eq]
    omega
  · -- Branch (b): `v'` is a `1`-anchor and `critCompCount` strictly decreases (`n_0` ≤ old).
    have hn0_le : st'.zeroAnchorCount ≤ st.zeroAnchorCount :=
      Set.ncard_le_ncard hzero_sub (Set.toFinite _)
    have hncc_lt : st'.critCompCount < st.critCompCount := hdec st' hmap
    rw [RescueState.potential, RescueState.potential, hnc_eq]
    omega

/-- **Operation 2 transition (`op02`, `main.tex:1544–1563`)**: promotes the unique satellite `S'`
of an edge/star center `K'` to the new center of `K'` with satellites `K'` and `S`. Strictly
decreases `potential` by at least `1` (`Δn_c = 0`, `Δn_{cc} = -1`, `Δn_0 ≤ +1`). -/
theorem op2_step [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {S : HComp G} {v v' : V} (hop : CanApplyOp2 st S v v') :
    ∃ st' : RescueState res, st'.potential + 1 ≤ st.potential := by
  classical
  obtain ⟨hScrit, hvS, hGvv', S', K', a', w', hS'neS, hsatS', hv'S', hK'n5, huniq⟩ := hop
  obtain ⟨K, a, w₀, hsatS, hca'⟩ := st.isCriticalSat_iff.mp hScrit
  have hca := st.isCriticalAnchor_iff.mp hca'
  have hKraw := (st.isCritical_iff.mp hca.1).1
  have hSbad := st.sat_mem_bad S K a w₀ hsatS
  have hS'bad := st.sat_mem_bad S' K' a' w' hsatS'
  have hcvS' := st.center_valid S' K' a' w' hsatS'
  have heS' := st.edge_valid S' K' a' w' hsatS'
  have hKp := st.isCenter_iff.mp (st.isRawCritical_iff.mp hKraw).1
  have hK'c : st.IsCenter K' :=
    st.isCenter_iff.mpr ⟨hcvS'.1, hcvS'.2.2.2, Or.inr ⟨S', a', w', hsatS'⟩⟩
  have hK'bad : K'.isBad := HComp.isBad_iff.mpr hK'n5
  -- `K ≠ K'` since `K` has ≥ 2 satellites while `K'` has only `S'`.
  have hKneK' : K ≠ K' := by
    intro hEq; subst hEq
    obtain ⟨S₂, hS₂ne, hS₂m⟩ := (st.rawCritical_structure hKraw).2.2 S a w₀ hsatS
    have h1 := huniq S (st.mem_satsOf_iff.mpr ⟨a, w₀, hsatS⟩)
    exact hS'neS h1.symm
  have hSneK : S ≠ K := (st.center_valid S K a w₀ hsatS).2.1
  have hSneK' : S ≠ K' := fun h => by rw [h, hcvS'.2.2.2] at hsatS; cases hsatS
  have hS'neK : S' ≠ K := fun h => by rw [h, hKp.2.1] at hsatS'; cases hsatS'
  -- `¬S'.isTriangle`, `S'.IsAnchor v'`, and `S'.IsAnchor w'` by Lemma 3(3).
  have ⟨hS'ntri, hv'_anc⟩ :=
    isAnchor_of_adj_bad hS'bad.1 hSbad.1 hS'neS hv'S' hvS hGvv'.symm hSbad.2
  have ⟨_, hw'_anc⟩ := isAnchor_of_adj_bad hS'bad.1 hcvS'.1 hcvS'.2.1 heS'.2.1
    (HComp.mem_verts_of_isAnchor heS'.1) heS'.2.2.symm hK'bad
  -- Define the new satellite map `f`.
  let f : HComp G → Option (HComp G × V × V) := fun X =>
    if X = S' then none
    else if X = K' then some (S', w', a')
    else if X = S then some (S', v', v)
    else st.satMap X
  have hf_S' : f S' = none := by simp [f]
  have hf_K' : f K' = some (S', w', a') := by simp [f, hcvS'.2.1.symm]
  have hf_S : f S = some (S', v', v) := by simp [f, hS'neS.symm, hSneK']
  have hf_other : ∀ X, X ≠ S' → X ≠ K' → X ≠ S → f X = st.satMap X := by
    intro X h1 h2 h3; simp [f, h1, h2, h3]
  -- Build `st' : RescueState res` via `mkRescueState`.
  let st' : RescueState res := mkRescueState st f
    (by
      intro X M b u hf
      by_cases h1 : X = S'
      · subst h1; rw [hf_S'] at hf; cases hf
      · by_cases h2 : X = K'
        · subst h2; exact ⟨hcvS'.1, hK'bad⟩
        · by_cases h3 : X = S
          · subst h3; exact hSbad
          · rw [hf_other X h1 h2 h3] at hf; exact st.sat_mem_bad X M b u hf)
    (by
      intro X M b u hf
      by_cases h1 : X = S'
      · subst h1; rw [hf_S'] at hf; cases hf
      · by_cases h2 : X = K'
        · subst h2; rw [hf_K'] at hf; injection hf with hp
          have hM : M = S' := (congrArg Prod.fst hp).symm; subst hM
          exact ⟨hS'bad.1, hcvS'.2.1.symm, hS'ntri, hf_S'⟩
        · by_cases h3 : X = S
          · subst h3; rw [hf_S] at hf; injection hf with hp
            have hM : M = S' := (congrArg Prod.fst hp).symm; subst hM
            exact ⟨hS'bad.1, hS'neS.symm, hS'ntri, hf_S'⟩
          · rw [hf_other X h1 h2 h3] at hf
            have hcv := st.center_valid X M b u hf
            have hMneS' : M ≠ S' := fun h => by rw [h, hsatS'] at hcv; cases hcv.2.2.2
            have hMneS : M ≠ S := fun h => by rw [h, hsatS] at hcv; cases hcv.2.2.2
            have hMneK' : M ≠ K' := fun h => by
              subst h; exact h1 (huniq X (st.mem_satsOf_iff.mpr ⟨b, u, hf⟩))
            exact ⟨hcv.1, hcv.2.1, hcv.2.2.1,
              by rw [hf_other M hMneS' hMneK' hMneS]; exact hcv.2.2.2⟩)
    (by
      intro X M b u hf
      by_cases h1 : X = S'
      · subst h1; rw [hf_S'] at hf; cases hf
      · by_cases h2 : X = K'
        · subst h2; rw [hf_K'] at hf; injection hf with hp
          have hM : M = S' := (congrArg Prod.fst hp).symm
          have hb : b = w' := (congrArg (fun t => t.2.1) hp).symm
          have hu : u = a' := (congrArg (fun t => t.2.2) hp).symm
          subst hM; subst hb; subst hu
          exact ⟨hw'_anc, HComp.mem_verts_of_isAnchor heS'.1, heS'.2.2.symm⟩
        · by_cases h3 : X = S
          · subst h3; rw [hf_S] at hf; injection hf with hp
            have hM : M = S' := (congrArg Prod.fst hp).symm
            have hb : b = v' := (congrArg (fun t => t.2.1) hp).symm
            have hu : u = v := (congrArg (fun t => t.2.2) hp).symm
            subst hM; subst hb; subst hu
            exact ⟨hv'_anc, hvS, hGvv'.symm⟩
          · rw [hf_other X h1 h2 h3] at hf; exact st.edge_valid X M b u hf)
    (by
      intro M b
      by_cases hMS' : M = S'
      · subst hMS'
        have hsub : {X : HComp G | ∃ u, f X = some (M, b, u)} ⊆ ({K', S} : Set (HComp G)) := by
          intro X ⟨u, hf⟩
          by_cases h1 : X = M
          · subst h1; rw [hf_S'] at hf; cases hf
          · by_cases h2 : X = K'
            · exact Or.inl h2
            · by_cases h3 : X = S
              · exact Or.inr h3
              · exfalso
                rw [hf_other X h1 h2 h3] at hf
                have := (st.center_valid X M b u hf).2.2.2
                rw [hsatS'] at this; cases this
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
      · have hsub : {X : HComp G | ∃ u, f X = some (M, b, u)} ⊆ st.anchorSats M b := by
          intro X ⟨u, hf⟩
          by_cases h1 : X = S'
          · subst h1; rw [hf_S'] at hf; cases hf
          · by_cases h2 : X = K'
            · subst h2; rw [hf_K'] at hf; injection hf with hp
              exact absurd (congrArg Prod.fst hp).symm hMS'
            · by_cases h3 : X = S
              · subst h3; rw [hf_S] at hf; injection hf with hp
                exact absurd (congrArg Prod.fst hp).symm hMS'
              · rw [hf_other X h1 h2 h3] at hf
                exact st.mem_anchorSats_iff.mpr ⟨u, hf⟩
        exact (Set.ncard_le_ncard hsub (st.finite_anchorSats M b)).trans
          (by rw [← RescueState.anchorDeg_eq]; exact st.anchorDeg_le_two M b))
    (by
      intro B hB hBbad hsatB
      rcases (st.saturates_rescueGraph_iff hB).mp hsatB with hBsat | ⟨hBnone, S₁, a₁, w₁, hsat₁⟩
      · by_cases h1 : B = S'
        · subst h1
          exact saturates_iff.mpr ⟨w', heS'.2.1, a', (rescueGraphOfSatMap_adj_iff _ _ _).mpr
            ⟨heS'.2.2.ne.symm, K', B, w', a', hf_K', Or.inl ⟨rfl, rfl⟩⟩⟩
        · by_cases h3 : B = S
          · subst h3
            exact saturates_iff.mpr ⟨v, hvS, v', (rescueGraphOfSatMap_adj_iff _ _ _).mpr
              ⟨hGvv'.ne, B, S', v', v, hf_S, Or.inr ⟨rfl, rfl⟩⟩⟩
          · obtain ⟨M, b, u, hBm⟩ := st.isSatellite_iff.mp hBsat
            have hBneK' : B ≠ K' := fun h => by rw [h, hcvS'.2.2.2] at hBm; cases hBm
            have he := st.edge_valid B M b u hBm
            exact saturates_iff.mpr ⟨u, he.2.1, b, (rescueGraphOfSatMap_adj_iff _ _ _).mpr
              ⟨he.2.2.ne.symm, B, M, b, u,
                by rw [hf_other B h1 hBneK' h3]; exact hBm, Or.inr ⟨rfl, rfl⟩⟩⟩
      · by_cases hBK' : B = K'
        · subst hBK'
          exact saturates_iff.mpr ⟨a', HComp.mem_verts_of_isAnchor heS'.1, w',
            (rescueGraphOfSatMap_adj_iff _ _ _).mpr
              ⟨heS'.2.2.ne, B, S', w', a', hf_K', Or.inr ⟨rfl, rfl⟩⟩⟩
        · by_cases hBK : B = K
          · subst hBK
            obtain ⟨S₂, hS₂ne, hS₂m⟩ := (st.rawCritical_structure hKraw).2.2 S a w₀ hsatS
            obtain ⟨a₂, w₂, hsat₂⟩ := st.mem_satsOf_iff.mp hS₂m
            have hS₂neS' : S₂ ≠ S' := fun h => by
              rw [h, hsatS'] at hsat₂; injection hsat₂ with hp
              exact hKneK' (congrArg Prod.fst hp).symm
            have hS₂neK' : S₂ ≠ K' := fun h => by rw [h, hcvS'.2.2.2] at hsat₂; cases hsat₂
            have he₂ := st.edge_valid S₂ B a₂ w₂ hsat₂
            exact saturates_iff.mpr ⟨a₂, HComp.mem_verts_of_isAnchor he₂.1, w₂,
              (rescueGraphOfSatMap_adj_iff _ _ _).mpr
                ⟨he₂.2.2.ne, S₂, B, a₂, w₂,
                  by rw [hf_other S₂ hS₂neS' hS₂neK' hS₂ne]; exact hsat₂, Or.inl ⟨rfl, rfl⟩⟩⟩
          · have hS1neS' : S₁ ≠ S' := fun h => by
              rw [h, hsatS'] at hsat₁; injection hsat₁ with hp
              exact hBK' (congrArg Prod.fst hp).symm
            have hS1neS : S₁ ≠ S := fun h => by
              rw [h, hsatS] at hsat₁; injection hsat₁ with hp
              exact hBK (congrArg Prod.fst hp).symm
            have hS1neK' : S₁ ≠ K' := fun h => by rw [h, hcvS'.2.2.2] at hsat₁; cases hsat₁
            have he₁ := st.edge_valid S₁ B a₁ w₁ hsat₁
            exact saturates_iff.mpr ⟨a₁, HComp.mem_verts_of_isAnchor he₁.1, w₁,
              (rescueGraphOfSatMap_adj_iff _ _ _).mpr
                ⟨he₁.2.2.ne, S₁, B, a₁, w₁,
                  by rw [hf_other S₁ hS1neS' hS1neK' hS1neS]; exact hsat₁, Or.inl ⟨rfl, rfl⟩⟩⟩)
  -- Track `K`, `K'`, `S'`, and untouched `M ∉ {K, K', S', S}`.
  have hagree_other : ∀ M, M ≠ K → M ≠ K' → M ≠ S' → M ≠ S →
      st'.satMap M = st.satMap M ∧
      ∀ X, (∃ b u, st'.satMap X = some (M, b, u)) ∨ (∃ b u, st.satMap X = some (M, b, u)) →
        st'.satMap X = st.satMap X := by
    intro M hMK hMK' hMS' hMS
    refine ⟨hf_other M hMS' hMK' hMS, fun X hX => ?_⟩
    by_cases h1 : X = S'
    · subst h1; exfalso
      rcases hX with ⟨b, u, hu⟩ | ⟨b, u, hu⟩
      · change f X = _ at hu; rw [hf_S'] at hu; cases hu
      · rw [hsatS'] at hu; injection hu with hp; exact hMK' (congrArg Prod.fst hp).symm
    · by_cases h2 : X = K'
      · subst h2; exfalso
        rcases hX with ⟨b, u, hu⟩ | ⟨b, u, hu⟩
        · change f X = _ at hu; rw [hf_K'] at hu; injection hu with hp
          exact hMS' (congrArg Prod.fst hp).symm
        · rw [hcvS'.2.2.2] at hu; cases hu
      · by_cases h3 : X = S
        · subst h3; exfalso
          rcases hX with ⟨b, u, hu⟩ | ⟨b, u, hu⟩
          · change f X = _ at hu; rw [hf_S] at hu; injection hu with hp
            exact hMS' (congrArg Prod.fst hp).symm
          · rw [hsatS] at hu; injection hu with hp; exact hMK (congrArg Prod.fst hp).symm
        · exact hf_other X h1 h2 h3
  have hK_fact2 : ¬st'.IsRawCritical K ∧ ¬st'.IsCritical K ∧ st'.IsCenter K := by
    have h := fact02_delete (st' := st') hKraw hsatS hca.2.2
      ((hf_other K hS'neK.symm hKneK' hSneK.symm).trans hKp.2.1)
      (by rintro ⟨b, u, hu⟩; change f S = _ at hu; rw [hf_S] at hu; injection hu with hp
          exact hS'neK (congrArg Prod.fst hp))
      (fun X hXS hX => by
        by_cases h1 : X = S'
        · subst h1; exfalso
          rcases hX with ⟨b, u, hu⟩ | ⟨b, u, hu⟩
          · rw [hsatS'] at hu; injection hu with hp; exact hKneK' (congrArg Prod.fst hp).symm
          · change f X = _ at hu; rw [hf_S'] at hu; cases hu
        · by_cases h2 : X = K'
          · subst h2; exfalso
            rcases hX with ⟨b, u, hu⟩ | ⟨b, u, hu⟩
            · rw [hcvS'.2.2.2] at hu; cases hu
            · change f X = _ at hu; rw [hf_K'] at hu; injection hu with hp
              exact hS'neK (congrArg Prod.fst hp)
          · exact hf_other X h1 h2 hXS)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hS'_c' : st'.IsCenter S' :=
    st'.isCenter_iff.mpr ⟨hS'bad.1, hf_S', Or.inr ⟨K', w', a', hf_K'⟩⟩
  have hK'_nc' : ¬st'.IsCenter K' := fun h => by
    have := (st'.isCenter_iff.mp h).2.1; change f K' = none at this; rw [hf_K'] at this; cases this
  have hS'_nc : ¬st.IsCenter S' :=
    fun h => by rw [(st.isCenter_iff.mp h).2.1] at hsatS'; cases hsatS'
  -- `n_c` unchanged: `centers(st') = insert S' (centers(st) \ {K'})`.
  have hnc_eq : st'.centerCount = st.centerCount := by
    have heq : {M : HComp G | st'.IsCenter M} =
        insert S' ({M : HComp G | st.IsCenter M} \ {K'}) := by
      ext M; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases h1 : M = S'
      · subst h1; simp [hS'_c']
      · by_cases h2 : M = K'
        · subst h2; simp [h1, hK'_nc']
        · by_cases h3 : M = K
          · subst h3; simp [h1, h2, hK_fact2.2.2, (st.isRawCritical_iff.mp hKraw).1]
          · by_cases h4 : M = S
            · subst h4
              have hc1 : ¬st.IsCenter M :=
                fun h => by rw [(st.isCenter_iff.mp h).2.1] at hsatS; cases hsatS
              have hc2 : ¬st'.IsCenter M := fun h => by
                have := (st'.isCenter_iff.mp h).2.1
                change f M = none at this; rw [hf_S] at this; cases this
              simp [h1, h2, hc1, hc2]
            · obtain ⟨hm, hag⟩ := hagree_other M h3 h2 h1 h4
              simp [h1, h2, (RescueState.local_eq_of_agree hm hag).2.2.2.2.2.2.1]
    have hfin : {M : HComp G | st.IsCenter M}.Finite :=
      (List.finite_toSet res.comps).subset fun M h => (st.isCenter_iff.mp h).1
    have hnot : S' ∉ {M : HComp G | st.IsCenter M} \ {K'} := fun h => hS'_nc h.1
    rw [RescueState.centerCount, RescueState.centerCount, heq,
      Set.ncard_insert_of_notMem hnot hfin.sdiff]
    have : ({M : HComp G | st.IsCenter M} \ {K'}).ncard + 1 =
        ({M : HComp G | st.IsCenter M}).ncard := by
      rw [← Set.ncard_insert_of_notMem (a := K') (by simp) hfin.sdiff,
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hK'c]
    omega
  -- `S'` is NOT critical in `st'` (since `S'` is an edge/star with only 2 satellites, `compS =
  -- 6`!).
  have hS'_notcrit : ¬st'.IsCritical S' := by
    intro hcr
    have hsats : st'.satsOf S' = {K', S} := by
      ext X; simp only [st'.mem_satsOf_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨b, u, hu⟩
        by_cases h1 : X = S'
        · subst h1; change f X = _ at hu; rw [hf_S'] at hu; cases hu
        · by_cases h2 : X = K'
          · exact Or.inl h2
          · by_cases h3 : X = S
            · exact Or.inr h3
            · exfalso; change f X = _ at hu; rw [hf_other X h1 h2 h3] at hu
              have := (st.center_valid X S' b u hu).2.2.2; rw [hsatS'] at this; cases this
      · rintro (rfl | rfl)
        · exact ⟨w', a', hf_K'⟩
        · exact ⟨v', v, hf_S⟩
    have hs6 : st'.compS S' = 6 := by
      rw [RescueState.compS_eq, S'.ncard_matchedVerts_of_isBad hS'bad.2, hsats,
        Set.ncard_pair hSneK'.symm]
    have hcr' := (st'.isCritical_iff.mp hcr).1
    rcases (st'.rawCritical_structure hcr').1 with h1 | h2
    · cases S' with
      | fivePath q => exact absurd (HComp.isFivePath_fivePath q) (HComp.isBad_iff.mp hS'bad.2)
      | triangle v₁ v₂ v₃ hnd' h1' h2' h3' =>
        exact absurd (HComp.isTriangle_triangle v₁ v₂ v₃ hnd' h1' h2' h3') hS'ntri
      | edge e =>
        have := (((lemma13_edge_star st').1 e hS'_c' h1).1 hcr').1; omega
      | star c mSat extraSats hne' hcn hmn hcm hextra =>
        exact ((lemma13_edge_star st').2 c mSat extraSats hne' hcn hmn hcm hextra
          hS'_c' h1).2.2 hcr'
    · cases S' with
      | fivePath q => exact absurd (HComp.isFivePath_fivePath q) (HComp.isBad_iff.mp hS'bad.2)
      | triangle v₁ v₂ v₃ hnd' h1' h2' h3' =>
        exact absurd (HComp.isTriangle_triangle v₁ v₂ v₃ hnd' h1' h2' h3') hS'ntri
      | edge e => exact (lemma12_edge st' hS'_c' h2).2.2 hcr'
      | star c mSat extraSats hne' hcn hmn hcm hextra =>
        rw [st'.twoAnchorCount_star] at h2; split_ifs at h2; omega
  -- `n_{cc}` drops by at least 1 (`K` leaves, nobody enters!).
  have hncc_lt : st'.critCompCount < st.critCompCount := by
    have hsub : {M : HComp G | st'.IsCritical M} ⊆ {M : HComp G | st.IsCritical M} := by
      intro M hM
      by_cases h1 : M = S'
      · subst h1; exact absurd hM hS'_notcrit
      · by_cases h2 : M = K'
        · subst h2
          exact absurd (st'.isRawCritical_iff.mp (st'.isCritical_iff.mp hM).1).1 hK'_nc'
        · by_cases h3 : M = K
          · subst h3; exact absurd hM hK_fact2.2.1
          · by_cases h4 : M = S
            · subst h4; exfalso
              have :=
                (st'.isCenter_iff.mp (st'.isRawCritical_iff.mp (st'.isCritical_iff.mp hM).1).1).2.1
              change f M = none at this; rw [hf_S] at this; cases this
            · obtain ⟨hm, hag⟩ := hagree_other M h3 h2 h1 h4
              exact (RescueState.isCritical_iff_of_agree hm hag).mp hM
    exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => hK_fact2.2.1 ((Set.ext_iff.mp h K).mpr hca.1)⟩)
      ((List.finite_toSet res.comps).subset fun M h =>
        (st.isCenter_iff.mp (st.isRawCritical_iff.mp (st.isCritical_iff.mp h).1).1).1)
  -- `n_0` increases by at most 1 (at most one anchor `u` of `S'` other than `v'`).
  obtain ⟨u₀, hu₀⟩ := bad_nonTriangle_other_anchors_le_one hS'bad.2 hS'ntri hv'_anc
  have hn0_le : st'.zeroAnchorCount ≤ st.zeroAnchorCount + 1 := by
    have hsub : st'.zeroAnchorSet ⊆ insert u₀ st.zeroAnchorSet := by
      intro x hx
      obtain ⟨M, hMc', hx_anc, hx0'⟩ := st'.mem_zeroAnchorSet_iff.mp hx
      by_cases h1 : M = S'
      · subst h1
        have hne : x ≠ v' := by
          intro hxv'; subst hxv'
          have hpos : 0 < st'.anchorDeg M x := by
            rw [RescueState.anchorDeg_eq]
            exact (Set.ncard_pos (st'.finite_anchorSats M x)).mpr
              ⟨S, st'.mem_anchorSats_iff.mpr ⟨v, hf_S⟩⟩
          omega
        exact (hu₀ x hx_anc hne) ▸ Set.mem_insert _ _
      · by_cases h2 : M = K'
        · subst h2; exact absurd hMc' hK'_nc'
        · by_cases h3 : M = K
          · subst h3
            refine Set.mem_insert_of_mem u₀ (st.mem_zeroAnchorSet_iff.mpr
              ⟨M, (st.isRawCritical_iff.mp hKraw).1, hx_anc, ?_⟩)
            have hxa : x ≠ a := by
              intro hEq; subst hEq
              obtain ⟨S₂, w₂, hS₂ne, hsat₂⟩ := st.exists_other_sat_of_twoAnchor S hca.2.2
              have hS₂neS' : S₂ ≠ S' := fun h => by
                rw [h, hsatS'] at hsat₂; injection hsat₂ with hp
                exact hKneK' (congrArg Prod.fst hp).symm
              have hS₂neK' : S₂ ≠ K' := fun h => by rw [h, hcvS'.2.2.2] at hsat₂; cases hsat₂
              have hpos : 0 < st'.anchorDeg M x := by
                rw [RescueState.anchorDeg_eq]
                exact (Set.ncard_pos (st'.finite_anchorSats M x)).mpr
                  ⟨S₂, st'.mem_anchorSats_iff.mpr
                    ⟨w₂, by change f S₂ = _; rw [hf_other S₂ hS₂neS' hS₂neK' hS₂ne]; exact hsat₂⟩⟩
              omega
            have heq : st'.anchorSats M x = st.anchorSats M x := by
              ext X; simp only [st'.mem_anchorSats_iff, st.mem_anchorSats_iff]
              by_cases hX1 : X = S'
              · subst hX1; constructor
                · rintro ⟨u, hu⟩; change f X = _ at hu; rw [hf_S'] at hu; cases hu
                · rintro ⟨u, hu⟩; rw [hsatS'] at hu; injection hu with hp
                  exact absurd (congrArg Prod.fst hp).symm hKneK'
              · by_cases hX2 : X = K'
                · subst hX2; constructor
                  · rintro ⟨u, hu⟩; change f X = _ at hu; rw [hf_K'] at hu; injection hu with hp
                    exact absurd (congrArg Prod.fst hp).symm hS'neK.symm
                  · rintro ⟨u, hu⟩; rw [hcvS'.2.2.2] at hu; cases hu
                · by_cases hX3 : X = S
                  · subst hX3; constructor
                    · rintro ⟨u, hu⟩; change f X = _ at hu; rw [hf_S] at hu; injection hu with hp
                      exact absurd (congrArg Prod.fst hp).symm hS'neK.symm
                    · rintro ⟨u, hu⟩; rw [hsatS] at hu; injection hu with hp
                      exact absurd (congrArg (fun t => t.2.1) hp).symm hxa
                  · constructor
                    · rintro ⟨u, hu⟩; change f X = _ at hu; rw [hf_other X hX1 hX2 hX3] at hu
                      exact ⟨u, hu⟩
                    · rintro ⟨u, hu⟩
                      exact ⟨u, by change f X = _; rw [hf_other X hX1 hX2 hX3]; exact hu⟩
            rw [RescueState.anchorDeg_eq] at hx0' ⊢; rwa [← heq]
          · by_cases h4 : M = S
            · subst h4; exfalso
              have := (st'.isCenter_iff.mp hMc').2.1
              change f M = none at this; rw [hf_S] at this; cases this
            · obtain ⟨hm, hag⟩ := hagree_other M h3 h2 h1 h4
              have hloc := RescueState.local_eq_of_agree hm hag
              exact Set.mem_insert_of_mem u₀ (st.mem_zeroAnchorSet_iff.mpr
                ⟨M, hloc.2.2.2.2.2.2.1.mp hMc', hx_anc, by rw [← hloc.2.1 x]; exact hx0'⟩)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  exact ⟨st', by rw [RescueState.potential, RescueState.potential, hnc_eq]; omega⟩

/-- **Operation 3 transition (`op03`, `main.tex:1645–1667`)**: detaches `S` and `S'` from `K` and
`K'` (which may coincide) and pairs them into a new 2-element component centered at `S'`. Strictly
decreases `potential` by at least `1` (`Δn_c = +1`, `Δn_{cc} ≤ 0`, `Δn_0 ≤ +2`). -/
theorem op3_step [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {S : HComp G} {v v' : V} (hop : CanApplyOp3 st S v v') :
    ∃ st' : RescueState res, st'.potential + 1 ≤ st.potential := by
  classical
  obtain ⟨hScrit, hvS, hGvv', S', K', a', w', hS'neS, hsatS', hv'S', hK'keep⟩ := hop
  obtain ⟨K, a, w₀, hsatS, hca'⟩ := st.isCriticalSat_iff.mp hScrit
  have hca := st.isCriticalAnchor_iff.mp hca'
  have hKraw := (st.isCritical_iff.mp hca.1).1
  have hSbad := st.sat_mem_bad S K a w₀ hsatS
  have hS'bad := st.sat_mem_bad S' K' a' w' hsatS'
  have hcvS' := st.center_valid S' K' a' w' hsatS'
  have hKp := st.isCenter_iff.mp (st.isRawCritical_iff.mp hKraw).1
  have hK'c : st.IsCenter K' :=
    st.isCenter_iff.mpr ⟨hcvS'.1, hcvS'.2.2.2, Or.inr ⟨S', a', w', hsatS'⟩⟩
  have hSneK : S ≠ K := (st.center_valid S K a w₀ hsatS).2.1
  have hSneK' : S ≠ K' := fun h => by rw [h, hcvS'.2.2.2] at hsatS; cases hsatS
  have hS'neK : S' ≠ K := fun h => by rw [h, hKp.2.1] at hsatS'; cases hsatS'
  have ⟨hS'ntri, hv'_anc⟩ :=
    isAnchor_of_adj_bad hS'bad.1 hSbad.1 hS'neS hv'S' hvS hGvv'.symm hSbad.2
  -- Key check: if `K = K'` and `K` is bad (so an edge), then `K` has 3 satellites, hence there is
  -- a 3rd satellite `S₃ ∉ {S, S'}`!
  have hK_third : K = K' → ¬K.isFivePath → ∃ S₃, S₃ ≠ S ∧ S₃ ≠ S' ∧ S₃ ∈ st.satsOf K := by
    intro hEq hKn5
    have hKc := (st.isRawCritical_iff.mp hKraw).1
    cases K with
    | fivePath p => exact absurd (HComp.isFivePath_fivePath p) hKn5
    | triangle v₁ v₂ v₃ hnd' h1 h2 h3 =>
      exact absurd (HComp.isTriangle_triangle v₁ v₂ v₃ hnd' h1 h2 h3) (st.lemma07.1 _ hKc)
    | star c mSat extraSats hne' hcn hmn hcm hextra =>
      rcases (st.rawCritical_structure hKraw).1 with h1 | h2
      · exact absurd hKraw
          ((lemma13_edge_star st).2 c mSat extraSats hne' hcn hmn hcm hextra hKc h1).2.2
      · rw [st.twoAnchorCount_star] at h2; split_ifs at h2; omega
    | edge e =>
      have hs8 : st.compS (.edge e) = 8 := by
        rcases (st.rawCritical_structure hKraw).1 with h1 | h2
        · exact (((lemma13_edge_star st).1 e hKc h1).1 hKraw).1
        · exact absurd hKraw (lemma12_edge st hKc h2).2.2
      have hcard3 : (st.satsOf (.edge e)).ncard = 3 := by
        rw [RescueState.compS_eq, HComp.ncard_matchedVerts_of_isBad (HComp.isBad_edge e)] at hs8
        omega
      have hne_diff : (st.satsOf (.edge e) \ ({S, S'} : Set (HComp G))).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        have hle := (Set.ncard_le_ncard hempty (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
        omega
      obtain ⟨S₃, hS₃m, hS₃not⟩ := hne_diff
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hS₃not
      exact ⟨S₃, hS₃not.1, hS₃not.2, hS₃m⟩
  -- Define the new satellite map `f`.
  let f : HComp G → Option (HComp G × V × V) := fun X =>
    if X = S' then none
    else if X = S then some (S', v', v)
    else st.satMap X
  have hf_S' : f S' = none := by simp [f]
  have hf_S : f S = some (S', v', v) := by simp [f, hS'neS.symm]
  have hf_other : ∀ X, X ≠ S' → X ≠ S → f X = st.satMap X := by
    intro X h1 h2; simp [f, h1, h2]
  let st' : RescueState res := mkRescueState st f
    (by
      intro X M b u hf
      by_cases h1 : X = S'
      · subst h1; rw [hf_S'] at hf; cases hf
      · by_cases h2 : X = S
        · subst h2; exact hSbad
        · rw [hf_other X h1 h2] at hf; exact st.sat_mem_bad X M b u hf)
    (by
      intro X M b u hf
      by_cases h1 : X = S'
      · subst h1; rw [hf_S'] at hf; cases hf
      · by_cases h2 : X = S
        · subst h2; rw [hf_S] at hf; injection hf with hp
          have hM : M = S' := (congrArg Prod.fst hp).symm; subst hM
          exact ⟨hS'bad.1, hS'neS.symm, hS'ntri, hf_S'⟩
        · rw [hf_other X h1 h2] at hf
          have hcv := st.center_valid X M b u hf
          have hMneS' : M ≠ S' := fun h => by rw [h, hsatS'] at hcv; cases hcv.2.2.2
          have hMneS : M ≠ S := fun h => by rw [h, hsatS] at hcv; cases hcv.2.2.2
          exact ⟨hcv.1, hcv.2.1, hcv.2.2.1, by rw [hf_other M hMneS' hMneS]; exact hcv.2.2.2⟩)
    (by
      intro X M b u hf
      by_cases h1 : X = S'
      · subst h1; rw [hf_S'] at hf; cases hf
      · by_cases h2 : X = S
        · subst h2; rw [hf_S] at hf; injection hf with hp
          have hM : M = S' := (congrArg Prod.fst hp).symm
          have hb : b = v' := (congrArg (fun t => t.2.1) hp).symm
          have hu : u = v := (congrArg (fun t => t.2.2) hp).symm
          subst hM; subst hb; subst hu
          exact ⟨hv'_anc, hvS, hGvv'.symm⟩
        · rw [hf_other X h1 h2] at hf; exact st.edge_valid X M b u hf)
    (by
      intro M b
      by_cases hMS' : M = S'
      · subst hMS'
        have hsub : {X : HComp G | ∃ u, f X = some (M, b, u)} ⊆ {S} := by
          intro X ⟨u, hf⟩
          by_cases h1 : X = M
          · subst h1; rw [hf_S'] at hf; cases hf
          · by_cases h2 : X = S
            · exact h2
            · exfalso; rw [hf_other X h1 h2] at hf
              have := (st.center_valid X M b u hf).2.2.2; rw [hsatS'] at this; cases this
        exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])).trans
          (by omega)
      · have hsub : {X : HComp G | ∃ u, f X = some (M, b, u)} ⊆ st.anchorSats M b := by
          intro X ⟨u, hf⟩
          by_cases h1 : X = S'
          · subst h1; rw [hf_S'] at hf; cases hf
          · by_cases h2 : X = S
            · subst h2; rw [hf_S] at hf; injection hf with hp
              exact absurd (congrArg Prod.fst hp).symm hMS'
            · rw [hf_other X h1 h2] at hf; exact st.mem_anchorSats_iff.mpr ⟨u, hf⟩
        exact (Set.ncard_le_ncard hsub (st.finite_anchorSats M b)).trans
          (by rw [← RescueState.anchorDeg_eq]; exact st.anchorDeg_le_two M b))
    (by
      intro B hB hBbad hsatB
      rcases (st.saturates_rescueGraph_iff hB).mp hsatB with hBsat | ⟨hBnone, S₁, a₁, w₁, hsat₁⟩
      · by_cases h1 : B = S'
        · subst h1
          exact saturates_iff.mpr ⟨v', hv'S', v, (rescueGraphOfSatMap_adj_iff _ _ _).mpr
            ⟨hGvv'.ne.symm, S, B, v', v, hf_S, Or.inl ⟨rfl, rfl⟩⟩⟩
        · by_cases h2 : B = S
          · subst h2
            exact saturates_iff.mpr ⟨v, hvS, v', (rescueGraphOfSatMap_adj_iff _ _ _).mpr
              ⟨hGvv'.ne, B, S', v', v, hf_S, Or.inr ⟨rfl, rfl⟩⟩⟩
          · obtain ⟨M, b, u, hBm⟩ := st.isSatellite_iff.mp hBsat
            have he := st.edge_valid B M b u hBm
            exact saturates_iff.mpr ⟨u, he.2.1, b, (rescueGraphOfSatMap_adj_iff _ _ _).mpr
              ⟨he.2.2.ne.symm, B, M, b, u,
                by rw [hf_other B h1 h2]; exact hBm, Or.inr ⟨rfl, rfl⟩⟩⟩
      · by_cases hBK : B = K
        · subst hBK
          by_cases hEq : B = K'
          · obtain ⟨S₃, h3S, h3S', h3m⟩ := hK_third hEq (HComp.isBad_iff.mp hBbad)
            obtain ⟨a₃, w₃, hsat₃⟩ := st.mem_satsOf_iff.mp h3m
            have he₃ := st.edge_valid S₃ B a₃ w₃ hsat₃
            exact saturates_iff.mpr ⟨a₃, HComp.mem_verts_of_isAnchor he₃.1, w₃,
              (rescueGraphOfSatMap_adj_iff _ _ _).mpr
                ⟨he₃.2.2.ne, S₃, B, a₃, w₃,
                  by rw [hf_other S₃ h3S' h3S]; exact hsat₃, Or.inl ⟨rfl, rfl⟩⟩⟩
          · obtain ⟨S₂, hS₂ne, hS₂m⟩ := (st.rawCritical_structure hKraw).2.2 S a w₀ hsatS
            obtain ⟨a₂, w₂, hsat₂⟩ := st.mem_satsOf_iff.mp hS₂m
            have hS₂neS' : S₂ ≠ S' := fun h => by
              rw [h, hsatS'] at hsat₂; injection hsat₂ with hp
              exact hEq (congrArg Prod.fst hp).symm
            have he₂ := st.edge_valid S₂ B a₂ w₂ hsat₂
            exact saturates_iff.mpr ⟨a₂, HComp.mem_verts_of_isAnchor he₂.1, w₂,
              (rescueGraphOfSatMap_adj_iff _ _ _).mpr
                ⟨he₂.2.2.ne, S₂, B, a₂, w₂,
                  by rw [hf_other S₂ hS₂neS' hS₂ne]; exact hsat₂, Or.inl ⟨rfl, rfl⟩⟩⟩
        · by_cases hBK' : B = K'
          · subst hBK'
            obtain ⟨S'', hS''m, hS''neS'⟩ := hK'keep.resolve_left (HComp.isBad_iff.mp hBbad)
            obtain ⟨a'', w'', hsat''⟩ := st.mem_satsOf_iff.mp hS''m
            have hS''neS : S'' ≠ S := fun h => by
              rw [h, hsatS] at hsat''; injection hsat'' with hp
              exact hBK (congrArg Prod.fst hp).symm
            have he'' := st.edge_valid S'' B a'' w'' hsat''
            exact saturates_iff.mpr ⟨a'', HComp.mem_verts_of_isAnchor he''.1, w'',
              (rescueGraphOfSatMap_adj_iff _ _ _).mpr
                ⟨he''.2.2.ne, S'', B, a'', w'',
                  by rw [hf_other S'' hS''neS' hS''neS]; exact hsat'', Or.inl ⟨rfl, rfl⟩⟩⟩
          · have hS1neS' : S₁ ≠ S' := fun h => by
              rw [h, hsatS'] at hsat₁; injection hsat₁ with hp
              exact hBK' (congrArg Prod.fst hp).symm
            have hS1neS : S₁ ≠ S := fun h => by
              rw [h, hsatS] at hsat₁; injection hsat₁ with hp
              exact hBK (congrArg Prod.fst hp).symm
            have he₁ := st.edge_valid S₁ B a₁ w₁ hsat₁
            exact saturates_iff.mpr ⟨a₁, HComp.mem_verts_of_isAnchor he₁.1, w₁,
              (rescueGraphOfSatMap_adj_iff _ _ _).mpr
                ⟨he₁.2.2.ne, S₁, B, a₁, w₁,
                  by rw [hf_other S₁ hS1neS' hS1neS]; exact hsat₁, Or.inl ⟨rfl, rfl⟩⟩⟩)
  -- Track untouched `M ∉ {K, K', S', S}`.
  have hagree_other : ∀ M, M ≠ K → M ≠ K' → M ≠ S' → M ≠ S →
      st'.satMap M = st.satMap M ∧
      ∀ X, (∃ b u, st'.satMap X = some (M, b, u)) ∨ (∃ b u, st.satMap X = some (M, b, u)) →
        st'.satMap X = st.satMap X := by
    intro M hMK hMK' hMS' hMS
    refine ⟨hf_other M hMS' hMS, fun X hX => ?_⟩
    by_cases h1 : X = S'
    · subst h1; exfalso
      rcases hX with ⟨b, u, hu⟩ | ⟨b, u, hu⟩
      · change f X = _ at hu; rw [hf_S'] at hu; cases hu
      · rw [hsatS'] at hu; injection hu with hp; exact hMK' (congrArg Prod.fst hp).symm
    · by_cases h2 : X = S
      · subst h2; exfalso
        rcases hX with ⟨b, u, hu⟩ | ⟨b, u, hu⟩
        · change f X = _ at hu; rw [hf_S] at hu; injection hu with hp
          exact hMS' (congrArg Prod.fst hp).symm
        · rw [hsatS] at hu; injection hu with hp; exact hMK (congrArg Prod.fst hp).symm
      · exact hf_other X h1 h2
  -- `S'` becomes a new non-critical center; `K` and `K'` remain centers!
  have hS'_c' : st'.IsCenter S' :=
    st'.isCenter_iff.mpr ⟨hS'bad.1, hf_S', Or.inr ⟨S, v', v, hf_S⟩⟩
  have hS'_nc : ¬st.IsCenter S' :=
    fun h => by rw [(st.isCenter_iff.mp h).2.1] at hsatS'; cases hsatS'
  have hK_c' : st'.IsCenter K := by
    refine st'.isCenter_iff.mpr ⟨hKp.1, (hf_other K hS'neK.symm hSneK.symm).trans hKp.2.1, ?_⟩
    by_cases h5 : K.isFivePath
    · exact Or.inl h5
    · by_cases hEq : K = K'
      · obtain ⟨S₃, h3S, h3S', h3m⟩ := hK_third hEq h5
        obtain ⟨a₃, w₃, hsat₃⟩ := st.mem_satsOf_iff.mp h3m
        exact Or.inr ⟨S₃, a₃, w₃, by change f S₃ = _; rw [hf_other S₃ h3S' h3S]; exact hsat₃⟩
      · obtain ⟨S₂, hS₂ne, hS₂m⟩ := (st.rawCritical_structure hKraw).2.2 S a w₀ hsatS
        obtain ⟨a₂, w₂, hsat₂⟩ := st.mem_satsOf_iff.mp hS₂m
        have hS₂neS' : S₂ ≠ S' := fun h => by
          rw [h, hsatS'] at hsat₂; injection hsat₂ with hp
          exact hEq (congrArg Prod.fst hp).symm
        exact Or.inr ⟨S₂, a₂, w₂, by change f S₂ = _; rw [hf_other S₂ hS₂neS' hS₂ne]; exact hsat₂⟩
  have hK'_c' : st'.IsCenter K' := by
    by_cases hEq : K = K'
    · exact hEq ▸ hK_c'
    · refine st'.isCenter_iff.mpr
        ⟨hcvS'.1, (hf_other K' hcvS'.2.1.symm hSneK'.symm).trans hcvS'.2.2.2, ?_⟩
      rcases hK'keep with h5 | ⟨S'', hS''m, hS''neS'⟩
      · exact Or.inl h5
      · obtain ⟨a'', w'', hsat''⟩ := st.mem_satsOf_iff.mp hS''m
        have hS''neS : S'' ≠ S := fun h => by
          rw [h, hsatS] at hsat''; injection hsat'' with hp
          exact hEq (congrArg Prod.fst hp)
        exact Or.inr ⟨S'', a'', w'',
          by change f S'' = _; rw [hf_other S'' hS''neS' hS''neS]; exact hsat''⟩
  -- `n_c` increases by `+1`!
  have hnc_inc : st'.centerCount = st.centerCount + 1 := by
    have heq : {M : HComp G | st'.IsCenter M} = insert S' {M : HComp G | st.IsCenter M} := by
      ext M; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      by_cases h1 : M = S'
      · subst h1; simp [hS'_c']
      · by_cases h2 : M = K
        · subst h2; simp [h1, hK_c', (st.isRawCritical_iff.mp hKraw).1]
        · by_cases h3 : M = K'
          · subst h3; simp [h1, hK'_c', hK'c]
          · by_cases h4 : M = S
            · subst h4
              have hc1 : ¬st.IsCenter M :=
                fun h => by rw [(st.isCenter_iff.mp h).2.1] at hsatS; cases hsatS
              have hc2 : ¬st'.IsCenter M := fun h => by
                have := (st'.isCenter_iff.mp h).2.1
                change f M = none at this; rw [hf_S] at this; cases this
              simp [h1, hc1, hc2]
            · obtain ⟨hm, hag⟩ := hagree_other M h2 h3 h1 h4
              simp [h1, (RescueState.local_eq_of_agree hm hag).2.2.2.2.2.2.1]
    have hfin : {M : HComp G | st.IsCenter M}.Finite :=
      (List.finite_toSet res.comps).subset fun M h => (st.isCenter_iff.mp h).1
    rw [RescueState.centerCount, RescueState.centerCount, heq,
      Set.ncard_insert_of_notMem hS'_nc hfin]
  -- `S'` has 0 two-anchors, so `¬st'.IsCritical S'`.
  have hS'_notcrit : ¬st'.IsCritical S' := by
    intro hcr
    have h0 : st'.twoAnchorCount S' = 0 := by
      have hempty : {b : V | S'.IsAnchor b ∧ st'.anchorDeg S' b = 2} = ∅ := by
        ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ h2
        have hsub : st'.anchorSats S' b ⊆ {S} := by
          intro X hXm
          obtain ⟨u, hu⟩ := st'.mem_anchorSats_iff.mp hXm
          by_cases h1 : X = S'
          · subst h1; change f X = _ at hu; rw [hf_S'] at hu; cases hu
          · by_cases h2' : X = S
            · exact h2'
            · exfalso; change f X = _ at hu; rw [hf_other X h1 h2'] at hu
              have := (st.center_valid X S' b u hu).2.2.2; rw [hsatS'] at this; cases this
        have hle1 : st'.anchorDeg S' b ≤ 1 := by
          rw [RescueState.anchorDeg_eq]
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
        omega
      cases S' with
      | fivePath q => exact absurd (HComp.isFivePath_fivePath q) (HComp.isBad_iff.mp hS'bad.2)
      | triangle v₁ v₂ v₃ hnd' h1' h2' h3' =>
        exact absurd (HComp.isTriangle_triangle v₁ v₂ v₃ hnd' h1' h2' h3') hS'ntri
      | edge e =>
        have h1 : st'.anchorDeg (.edge e) e.v ≠ 2 := fun h => by
          have : e.v ∈ ({b : V | (HComp.edge e).IsAnchor b ∧ st'.anchorDeg (.edge e) b = 2}) :=
            ⟨HComp.isAnchor_edge_iff.mpr (by simp [EdgeComp.verts_eq]), h⟩
          rw [hempty] at this; exact this
        have h2 : st'.anchorDeg (.edge e) e.w ≠ 2 := fun h => by
          have : e.w ∈ ({b : V | (HComp.edge e).IsAnchor b ∧ st'.anchorDeg (.edge e) b = 2}) :=
            ⟨HComp.isAnchor_edge_iff.mpr (by simp [EdgeComp.verts_eq]), h⟩
          rw [hempty] at this; exact this
        rw [st'.twoAnchorCount_edge]; simp [h1, h2]
      | star c mSat extraSats hne' hcn hmn hcm hextra =>
        have hc : st'.anchorDeg (.star c mSat extraSats hne' hcn hmn hcm hextra) c ≠ 2 := fun h =>
          by
            have : c ∈ {b : V | (HComp.star c mSat extraSats hne' hcn hmn hcm hextra).IsAnchor b ∧
                st'.anchorDeg (.star c mSat extraSats hne' hcn hmn hcm hextra) b = 2} :=
              ⟨HComp.isAnchor_star_iff.mpr rfl, h⟩
            rw [hempty] at this; exact this
        rw [st'.twoAnchorCount_star]; simp [hc]
    exact (lemma10 st' hS'_c' h0).2 (st'.isCritical_iff.mp hcr).1
  -- `n_{cc}` does NOT increase (`Δn_{cc} ≤ 0`).
  have hncc_le : st'.critCompCount ≤ st.critCompCount := by
    have hfin : {M : HComp G | st.IsCritical M}.Finite :=
      (List.finite_toSet res.comps).subset fun M h =>
        (st.isCenter_iff.mp (st.isRawCritical_iff.mp (st.isCritical_iff.mp h).1).1).1
    by_cases hEq : K = K'
    · have hsub : {M : HComp G | st'.IsCritical M} ⊆ {M : HComp G | st.IsCritical M} := by
        intro M hM
        by_cases h1 : M = S'
        · subst h1; exact absurd hM hS'_notcrit
        · by_cases h2 : M = K
          · subst h2; exact hca.1
          · by_cases h4 : M = S
            · subst h4; exfalso
              have :=
                (st'.isCenter_iff.mp (st'.isRawCritical_iff.mp (st'.isCritical_iff.mp hM).1).1).2.1
              change f M = none at this; rw [hf_S] at this; cases this
            · obtain ⟨hm, hag⟩ := hagree_other M h2 (hEq ▸ h2) h1 h4
              exact (RescueState.isCritical_iff_of_agree hm hag).mp hM
      exact Set.ncard_le_ncard hsub hfin
    · have hK_nc' : ¬st'.IsCritical K := by
        refine (fact02_delete hKraw hsatS hca.2.2
          ((hf_other K hS'neK.symm hSneK.symm).trans hKp.2.1)
          (by rintro ⟨b, u, hu⟩; change f S = _ at hu; rw [hf_S] at hu; injection hu with hp
              exact hS'neK (congrArg Prod.fst hp))
          (fun X hXS hX => by
            by_cases h1 : X = S'
            · subst h1; exfalso
              rcases hX with ⟨b, u, hu⟩ | ⟨b, u, hu⟩
              · rw [hsatS'] at hu; injection hu with hp; exact hEq (congrArg Prod.fst hp).symm
              · change f X = _ at hu; rw [hf_S'] at hu; cases hu
            · exact hf_other X h1 hXS)).2.1
      have hsub : {M : HComp G | st'.IsCritical M} ⊆
          insert K' ({M : HComp G | st.IsCritical M} \ {K}) := by
        intro M hM
        by_cases h1 : M = S'
        · subst h1; exact absurd hM hS'_notcrit
        · by_cases h2 : M = K'
          · exact h2 ▸ Set.mem_insert _ _
          · by_cases h3 : M = K
            · subst h3; exact absurd hM hK_nc'
            · by_cases h4 : M = S
              · subst h4; exfalso
                have := (st'.isCenter_iff.mp
                  (st'.isRawCritical_iff.mp (st'.isCritical_iff.mp hM).1).1).2.1
                change f M = none at this; rw [hf_S] at this; cases this
              · obtain ⟨hm, hag⟩ := hagree_other M h3 h2 h1 h4
                exact Set.mem_insert_of_mem K' ⟨(RescueState.isCritical_iff_of_agree hm hag).mp hM,
                  h3⟩
      have h1 := (Set.ncard_le_ncard hsub ((hfin.sdiff).insert K')).trans (Set.ncard_insert_le _ _)
      have h2 : ({M : HComp G | st.IsCritical M} \ {K}).ncard + 1 =
          ({M : HComp G | st.IsCritical M}).ncard := by
        rw [← Set.ncard_insert_of_notMem (a := K) (by simp) hfin.sdiff,
          Set.insert_sdiff_singleton, Set.insert_eq_of_mem hca.1]
      rw [RescueState.critCompCount, RescueState.critCompCount]; omega
  -- `n_0` increases by at most `+2` (at most `a'` and the at most one non-`v'` anchor `u₀` of
  -- `S'`).
  obtain ⟨u₀, hu₀⟩ := bad_nonTriangle_other_anchors_le_one hS'bad.2 hS'ntri hv'_anc
  have hn0_le : st'.zeroAnchorCount ≤ st.zeroAnchorCount + 2 := by
    have hsub : st'.zeroAnchorSet ⊆ insert u₀ (insert a' st.zeroAnchorSet) := by
      intro x hx
      obtain ⟨M, hMc', hx_anc, hx0'⟩ := st'.mem_zeroAnchorSet_iff.mp hx
      by_cases h1 : M = S'
      · subst h1
        have hne : x ≠ v' := by
          intro hxv'; subst hxv'
          have hpos : 0 < st'.anchorDeg M x := by
            rw [RescueState.anchorDeg_eq]
            exact (Set.ncard_pos (st'.finite_anchorSats M x)).mpr
              ⟨S, st'.mem_anchorSats_iff.mpr ⟨v, hf_S⟩⟩
          omega
        exact (hu₀ x hx_anc hne) ▸ Set.mem_insert _ _
      · by_cases hxa' : x = a'
        · exact Set.mem_insert_of_mem u₀ (hxa' ▸ Set.mem_insert _ _)
        · by_cases h4 : M = S
          · subst h4; exfalso
            have := (st'.isCenter_iff.mp hMc').2.1
            change f M = none at this; rw [hf_S] at this; cases this
          · -- Show `M` was a center in `st` and `st.anchorDeg M x = 0`!
            have hMc : st.IsCenter M := by
              by_cases h2 : M = K
              · exact h2 ▸ (st.isRawCritical_iff.mp hKraw).1
              · by_cases h3 : M = K'
                · exact h3 ▸ hK'c
                · obtain ⟨hm, hag⟩ := hagree_other M h2 h3 h1 h4
                  exact (RescueState.local_eq_of_agree hm hag).2.2.2.2.2.2.1.mp hMc'
            refine Set.mem_insert_of_mem u₀ (Set.mem_insert_of_mem a'
              (st.mem_zeroAnchorSet_iff.mpr ⟨M, hMc, hx_anc, ?_⟩))
            -- Could `M = K ∧ x = a`? Then since `x ≠ a'`, `S'` was NOT attached at `(K, a)`, so
            -- `st.exists_other_sat_of_twoAnchor` gives `S₂ ≠ S` at `(K, a)` with `S₂ ≠ S'`!
            have hnot_Ka : ¬(M = K ∧ x = a) := by
              rintro ⟨rfl, rfl⟩
              obtain ⟨S₂, w₂, hS₂ne, hsat₂⟩ := st.exists_other_sat_of_twoAnchor S hca.2.2
              have hS₂neS' : S₂ ≠ S' := fun h => by
                rw [h, hsatS'] at hsat₂; injection hsat₂ with hp
                exact hxa' (congrArg (fun t => t.2.1) hp).symm
              have hpos : 0 < st'.anchorDeg M x := by
                rw [RescueState.anchorDeg_eq]
                exact (Set.ncard_pos (st'.finite_anchorSats M x)).mpr
                  ⟨S₂, st'.mem_anchorSats_iff.mpr
                    ⟨w₂, by change f S₂ = _; rw [hf_other S₂ hS₂neS' hS₂ne]; exact hsat₂⟩⟩
              omega
            have heq : st'.anchorSats M x = st.anchorSats M x := by
              ext X; simp only [st'.mem_anchorSats_iff, st.mem_anchorSats_iff]
              by_cases hX1 : X = S'
              · subst hX1; constructor
                · rintro ⟨u, hu⟩; change f X = _ at hu; rw [hf_S'] at hu; cases hu
                · rintro ⟨u, hu⟩; rw [hsatS'] at hu; injection hu with hp
                  exact absurd (congrArg (fun t => t.2.1) hp).symm hxa'
              · by_cases hX2 : X = S
                · subst hX2; constructor
                  · rintro ⟨u, hu⟩; change f X = _ at hu; rw [hf_S] at hu; injection hu with hp
                    exact absurd (congrArg Prod.fst hp).symm h1
                  · rintro ⟨u, hu⟩; rw [hsatS] at hu; injection hu with hp
                    exact absurd ⟨(congrArg Prod.fst hp).symm, (congrArg (fun t => t.2.1) hp).symm⟩
                      hnot_Ka
                · constructor
                  · rintro ⟨u, hu⟩
                    change f X = _ at hu; rw [hf_other X hX1 hX2] at hu; exact ⟨u, hu⟩
                  · rintro ⟨u, hu⟩; exact ⟨u, by change f X = _; rw [hf_other X hX1 hX2]; exact hu⟩
            rw [RescueState.anchorDeg_eq] at hx0' ⊢; rwa [← heq]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1))
  exact ⟨st', by rw [RescueState.potential, RescueState.potential, hnc_inc]; omega⟩

end PotentialAndOperations

section Lemmas15And16

variable {V : Type*}

/-- **Lemma 15 (`lemma15`, `main.tex:1778`)**: If `G` has an edge `{v, v'}` where `v` lies in a
critical satellite element `S` of `H + C` and `v' ∉ V(S)` is neither a `2`-anchor nor a responsible
`1`-anchor of `H + C`, then one of Operations 1, 2, or 3 is applicable. -/
theorem lemma15 [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {S : HComp G} {v v' : V}
    (hScrit : st.IsCriticalSat S) (hvS : v ∈ S.verts) (hv'notS : v' ∉ S.verts) (hG : G.Adj v v')
    (hnot2 : ¬∃ K', st.IsCenter K' ∧ K'.IsAnchor v' ∧ st.anchorDeg K' v' = 2)
    (hnotR : ¬∃ K', st.IsResponsibleAnchor K' v') :
    CanApplyOp1 st S v v' ∨ CanApplyOp2 st S v v' ∨ CanApplyOp3 st S v v' := by
  obtain ⟨K, a, w₀, hsatS, hca'⟩ := st.isCriticalSat_iff.mp hScrit
  have hca := st.isCriticalAnchor_iff.mp hca'
  have hKraw := (st.isCritical_iff.mp hca.1).1
  have hSbad := st.sat_mem_bad S K a w₀ hsatS
  -- `v'` must belong to some `M ∈ res.comps` (by Lemma 3(4), `S` is bad so has no outside
  -- neighbor).
  have hv'_in_H : v' ∈ res.verts := by
    by_contra hnotH
    have hnotU : v' ∉ ⋃ K ∈ res.comps, K.verts := by
      intro hm; apply hnotH; rw [res.mem_verts_iff]; simpa using hm
    obtain ⟨K₀, hK₀, hinm⟩ := res.adj_outside v' hnotU v hG.symm
    have h5v := HComp.isFivePath_of_isInternalNonMiddle hinm
    have hEq : K₀ = S := by
      by_contra hne
      exact Set.disjoint_left.mp (res.disjoint_comps hK₀ hSbad.1 hne) h5v.2 hvS
    exact HComp.isBad_iff.mp hSbad.2 (hEq ▸ h5v.1)
  obtain ⟨M, hM, hv'M⟩ := (res.mem_verts_iff v').mp hv'_in_H
  have hMneS : M ≠ S := fun h => hv'notS (h ▸ hv'M)
  rcases st.role_trichotomy hM with hMc | hMsat | hMiso
  · -- `M` is a center `K'`: `v'` must be an anchor of `M` by Lemma 3(3).
    have ⟨_, hv'_anc⟩ := isAnchor_of_adj_bad hM hSbad.1 hMneS hv'M hvS hG.symm hSbad.2
    have hdeg_le := st.anchorDeg_le_two M v'
    have hne2 : st.anchorDeg M v' ≠ 2 := fun h2 => hnot2 ⟨M, hMc, hv'_anc, h2⟩
    refine Or.inl ⟨hScrit, hvS, hG, M, hMc, hv'_anc, ?_⟩
    by_cases h0 : st.anchorDeg M v' = 0
    · exact Or.inl h0
    · have h1 : st.anchorDeg M v' = 1 := by omega
      refine Or.inr ⟨h1, fun st' hmap => ?_⟩
      -- Since `¬st.IsResponsibleAnchor M v'`, moving `S` to `v'` gives `¬st'.IsCritical M`!
      have hnotM' : ¬st'.IsCritical M := by
        intro hMc'
        refine hnotR ⟨M, st.isResponsibleAnchor_iff.mpr
          ⟨hMc, hv'_anc, h1, S, v, hScrit, hvS, hG.symm, fun st'' hmap'' => ?_⟩⟩
        exact (RescueState.eq_of_satMap_eq (hmap''.trans hmap.symm)) ▸ hMc'
      have hSneK : S ≠ K := (st.center_valid S K a w₀ hsatS).2.1
      have hKp := st.isCenter_iff.mp (st.isRawCritical_iff.mp hKraw).1
      have hnotK' : ¬st'.IsCritical K := by
        by_cases hEq : M = K
        · exact hEq ▸ hnotM'
        · exact (fact02_delete hKraw hsatS hca.2.2
            (by rw [hmap, st.moveSatMap_ne M v' v hSneK.symm]; exact hKp.2.1)
            (by rintro ⟨b, u, hu⟩; rw [hmap, st.moveSatMap_self] at hu; injection hu with hp
                exact hEq (congrArg Prod.fst hp))
            (fun X hXS _ => by rw [hmap, st.moveSatMap_ne M v' v hXS])).2.1
      have hsub : {X : HComp G | st'.IsCritical X} ⊆ {X : HComp G | st.IsCritical X} := by
        intro X hX
        by_cases h1' : X = M
        · subst h1'; exact absurd hX hnotM'
        · by_cases h2' : X = K
          · subst h2'; exact absurd hX hnotK'
          · by_cases h3' : X = S
            · subst h3'; exfalso
              have :=
                (st'.isCenter_iff.mp (st'.isRawCritical_iff.mp (st'.isCritical_iff.mp hX).1).1).2.1
              rw [hmap, st.moveSatMap_self] at this; cases this
            · exact (RescueState.isCritical_iff_of_agree
                (by rw [hmap, st.moveSatMap_ne M v' v h3'])
                (fun Y hY => by
                  by_cases hYS : Y = S
                  · subst hYS; exfalso
                    rcases hY with ⟨b, u, hu⟩ | ⟨b, u, hu⟩
                    · rw [hmap, st.moveSatMap_self] at hu; injection hu with hp
                      exact h1' (congrArg Prod.fst hp).symm
                    · rw [hsatS] at hu; injection hu with hp
                      exact h2' (congrArg Prod.fst hp).symm
                  · rw [hmap, st.moveSatMap_ne M v' v hYS])).mp hX
      exact Set.ncard_lt_ncard
        (Set.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun h => hnotK' ((Set.ext_iff.mp h K).mpr hca.1)⟩)
        ((List.finite_toSet res.comps).subset fun X h =>
          (st.isCenter_iff.mp (st.isRawCritical_iff.mp (st.isCritical_iff.mp h).1).1).1)
  · -- `M` is a satellite `S' ≠ S` of some `K'`: either Operation 2 or Operation 3 applies!
    obtain ⟨K', a', w', hsatM⟩ := st.isSatellite_iff.mp hMsat
    by_cases hcond : K'.isFivePath ∨ ∃ S'' ∈ st.satsOf K', S'' ≠ M
    · exact Or.inr (Or.inr ⟨hScrit, hvS, hG, M, K', a', w', hMneS, hsatM, hv'M, hcond⟩)
    · push Not at hcond
      exact Or.inr (Or.inl ⟨hScrit, hvS, hG, M, K', a', w', hMneS, hsatM, hv'M, hcond.1, hcond.2⟩)
  · -- `M` is an isolated bad component: impossible by `st.not_adj_sat_isolatedBad`!
    exact absurd hG (st.not_adj_sat_isolatedBad hsatS hMiso hvS hv'M)

/-- **Lemma 16 (`lemma16`, `main.tex:1799`)**: Starting from any `st₀ : RescueState res`,
repeatedly performing Operations 1–3 terminates in at most `4 * Nat.card V` steps at a terminal
`RescueState res` where none of Operations 1, 2, or 3 is applicable. -/
theorem lemma16_exists_terminal [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st₀ : RescueState res) :
    ∃ (k : ℕ) (st : RescueState res),
      k ≤ 4 * Nat.card V ∧ st.potential + k ≤ st₀.potential ∧ ¬OpApplicable st := by
  have haux : ∀ m : ℕ, ∀ st : RescueState res,
      st.potential + 3 * (Nat.card V : ℤ) ≤ m →
      ∃ (k : ℕ) (st' : RescueState res),
        k ≤ m ∧ st'.potential + k ≤ st.potential ∧ ¬OpApplicable st' := by
    intro m
    induction m with
    | zero =>
      intro st hm
      have hlb := st.potential_bounds.1
      by_cases hop : OpApplicable st
      · exfalso
        obtain ⟨S, v, v', h1 | h2 | h3⟩ := hop
        · obtain ⟨st', hdec⟩ := op1_step h1; have := st'.potential_bounds.1; omega
        · obtain ⟨st', hdec⟩ := op2_step h2; have := st'.potential_bounds.1; omega
        · obtain ⟨st', hdec⟩ := op3_step h3; have := st'.potential_bounds.1; omega
      · exact ⟨0, st, le_rfl, by simp, hop⟩
    | succ m ih =>
      intro st hm
      by_cases hop : OpApplicable st
      · have hstep : ∃ st₁ : RescueState res, st₁.potential + 1 ≤ st.potential := by
          obtain ⟨S, v, v', h1 | h2 | h3⟩ := hop
          · exact op1_step h1
          · exact op2_step h2
          · exact op3_step h3
        obtain ⟨st₁, hdec⟩ := hstep
        obtain ⟨k, st', hk, hpot, hterm⟩ := ih st₁ (by omega)
        exact ⟨k + 1, st', by omega, by omega, hterm⟩
      · exact ⟨0, st, Nat.zero_le _, by simp, hop⟩
  obtain ⟨k, st, hk, hpot, hterm⟩ := haux (4 * Nat.card V) st₀ (by
    have := st₀.potential_bounds.2; omega)
  exact ⟨k, st, hk, hpot, hterm⟩

end Lemmas15And16

end Papers.arxiv_2304_12779
