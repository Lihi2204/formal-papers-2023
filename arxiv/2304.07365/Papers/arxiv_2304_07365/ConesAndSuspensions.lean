module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer,
"Freezing and Cold Sets for Digital Cones and Suspensions", arXiv:2304.07365 (v4),
https://arxiv.org/abs/2304.07365v4 (arXiv math.GT, 2026-07-20).
Original paper copyright (c) 2023-2026 Laurence Boxer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import PaperLib.Topology.Digital.Cone
public import PaperLib.Topology.Digital.LimitingSets

import Mathlib.Tactic.FinCases

/-!
# Freezing and Cold Sets for Digital Cones and Suspensions

Formalization of the Section 2 digital-topology preliminaries and Section 3 limiting-set,
cold-set, and freezing-set results for digital cones (`SimpleGraph.digitalCone`) and digital
suspensions (`SimpleGraph.digitalSuspension`) from Laurence Boxer, *Freezing and Cold Sets for
Digital Cones and Suspensions* (`arXiv:2304.07365v4`).

## Main declarations

* **Section 2 isomorphism, neighborhood, pulling, and boundary recalls and theorems**:
  `Papers.arxiv_2304_07365.boxSet_fix_of_corners_fix_box`,
  `Papers.arxiv_2304_07365.isFreezingSet_boxCorners_recall`,
  `Papers.arxiv_2304_07365.isMinimalFreezingSet_boxCorners_one_recall`,
  `Papers.arxiv_2304_07365.isMinimalFreezingSet_boxCorners_two_recall`,
  `Papers.arxiv_2304_07365.IsDigitalIso.isLimitingSet_image_iff`,
  `Papers.arxiv_2304_07365.IsDigitalIso.isSColdSet_image_iff`,
  `Papers.arxiv_2304_07365.IsDigitalIso.isFreezingSet_image_iff`,
  `Papers.arxiv_2304_07365.mem_support_fix_of_unique_shortest_recall`,
  `Papers.arxiv_2304_07365.digitalGridGraph_induce_pulling_gt_recall`,
  `Papers.arxiv_2304_07365.digitalGridGraph_induce_pulling_lt_recall`,
  `Papers.arxiv_2304_07365.pullingSegment_mono_gt`,
  `Papers.arxiv_2304_07365.pullingSegment_mono_lt`,
  `Papers.arxiv_2304_07365.pullingSegment_anti_lt`,
  `Papers.arxiv_2304_07365.pullingSegment_anti_gt`,
  `Papers.arxiv_2304_07365.not_pullingSegment_anti_lt_suffix`,
  `Papers.arxiv_2304_07365.mem_of_digitalNeighborhood_one_subset_of_isFreezingSet`,
  `Papers.arxiv_2304_07365.isFreezingSet_latticeBoundary_recall`,
  `Papers.arxiv_2304_07365.isMinimalFreezingSet_latticeBoundary_boxSet_recall`,
  `Papers.arxiv_2304_07365.exists_isDigitalIso_induce_digitalGridGraph_recall`,
  and `Papers.arxiv_2304_07365.forall_digitalNeighborhood_one_ne_univ_iff`.
* **Pole distances and dominating-set limiting bounds**:
  `Papers.arxiv_2304_07365.edist_digitalSuspension_poles`,
  `Papers.arxiv_2304_07365.dist_digitalSuspension_poles`,
  `Papers.arxiv_2304_07365.isLimitingSet_of_isDominatingSet`,
  `Papers.arxiv_2304_07365.dist_le_add_two_of_isDominatingSet`,
  `Papers.arxiv_2304_07365.isDominatingSet_digitalCone_apex`,
  `Papers.arxiv_2304_07365.isDominatingSet_digitalSuspension_poles`,
  `Papers.arxiv_2304_07365.digitalCone_edist_le_two`,
  `Papers.arxiv_2304_07365.digitalCone_dist_le_two`,
  `Papers.arxiv_2304_07365.digitalSuspension_edist_le_two`,
  `Papers.arxiv_2304_07365.digitalSuspension_dist_le_two`,
  `Papers.arxiv_2304_07365.isLimitingSet_digitalCone_of_le_two`,
  `Papers.arxiv_2304_07365.isLimitingSet_digitalSuspension_of_le_two`.
* **Freezing and pole-containment sets of digital cones and suspensions**:
  `Papers.arxiv_2304_07365.range_inl_subset_of_isFreezingSet_digitalCone`,
  `Papers.arxiv_2304_07365.isFreezingSet_digitalCone_range_inl`,
  `Papers.arxiv_2304_07365.isMinimalFreezingSet_digitalCone_range_inl`,
  `Papers.arxiv_2304_07365.eq_range_inl_of_isMinimalFreezingSet_digitalCone`,
  `Papers.arxiv_2304_07365.poles_subset_of_isFreezingSet_digitalSuspension`,
  `Papers.arxiv_2304_07365.poles_subset_of_isSColdSet_digitalSuspension`,
  `Papers.arxiv_2304_07365.poles_mem_of_isMinimalSColdSet_digitalSuspension`,
  `Papers.arxiv_2304_07365.isMinimalSColdSet_empty_two_digitalSuspension`,
  `Papers.arxiv_2304_07365.exists_inl_eq_of_fix_poles_digitalSuspension`,
  `Papers.arxiv_2304_07365.mapsTo_range_inl_of_fix_poles_digitalSuspension`,
  `Papers.arxiv_2304_07365.isFreezingSet_digitalSuspension_iff`,
  `Papers.arxiv_2304_07365.isMinimalFreezingSet_digitalSuspension_iff`,
  `Papers.arxiv_2304_07365.eq_image_union_poles_of_isFreezingSet_digitalSuspension`,
  `Papers.arxiv_2304_07365.isFreezingSet_preimage_inl_of_isFreezingSet_digitalSuspension`,
  and `isMinimalFreezingSet_preimage_inl_of_isMinimalFreezingSet_digitalSuspension`.
* **Cold sets, `(1, 1)`-limiting sets, and Section 3 witness**:
  `Papers.arxiv_2304_07365.isOneMap_digitalCone_of_isSColdSet`,
  `Papers.arxiv_2304_07365.isOneMap_digitalCone_of_isLimitingSet`,
  `Papers.arxiv_2304_07365.isSColdSet_erase_apex_of_isSColdSet_digitalCone`,
  `Papers.arxiv_2304_07365.not_apex_mem_of_isMinimalSColdSet_digitalCone`,
  `Papers.arxiv_2304_07365.isLimitingSet_erase_apex_of_isLimitingSet_digitalCone_one`,
  `Papers.arxiv_2304_07365.not_apex_mem_of_isMinimalLimitingSet_digitalCone_one`,
  `Papers.arxiv_2304_07365.poles_subset_of_isLimitingSet_digitalSuspension_of_le_one`,
  `Papers.arxiv_2304_07365.poles_subset_of_isLimitingSet_digitalSuspension_one`,
  `Papers.arxiv_2304_07365.poles_mem_of_isLimitingSet_digitalSuspension_one`,
  `Papers.arxiv_2304_07365.joint_section3_witness_pathGraph_four`.

## Source correspondence

Corresponds to `mainJuly20.tex` (`arXiv:2304.07365v4`, Sections 2
and 3, lines 99–852):
* Section 2, lines 297–572: Theorem 2.5, Theorem 2.6, Proposition 2.7, Lemma 2.8, Corollary 2.9
  (`\label{pullingSegment}` — all four sharp monotone cases
  together with the counterexample refuting the literal `m ≤ j ≤ k` range of its second bullet),
  Proposition 2.10, Theorem 2.12,
  Theorem 2.13, Theorem 2.15, and Theorem 2.18
  (Lupton–Oprea–Scoville lattice embedding).
* Section 3, lines 575–647: Remark 3.1, Proposition 3.2, Proposition 3.3, and Remark 3.4.
* Section 3, lines 649–795: Theorem 3.5 (`\label{coneFreezeThm}` and `\label{XnotSmall}`),
  Proposition 3.6, Lemma 3.7, and
  Theorem 3.8.
* Section 3, lines 797–852: Proposition 3.9, Theorem 3.10 (with unconditional cone cold-set
  counterparts), and Theorem 3.11.
-/

public section

namespace Papers.arxiv_2304_07365

open SimpleGraph PaperLib PaperLib.SimpleGraph

variable {V W : Type*}

/-! ### 1. Section 2 Isomorphism, Pulling, Neighborhood, and Boundary Bridges -/

section Section2Bridge

/-- Theorem 2.5 (`\label{corners-min}`, ambient rectangle clause): a `c_1`-continuous map on
`boxSet n m` into a containing rectangle fixing `boxCorners n m` fixes every point of `boxSet n m`.
-/
theorem boxSet_fix_of_corners_fix_box {n : ℕ} {a b : Fin n → ℤ} {m : Fin n → ℕ}
    (hsub : boxSet n m ⊆ {y | ∀ i, a i ≤ y i ∧ y i ≤ b i})
    {f : boxSet n m → {y | ∀ i, a i ≤ y i ∧ y i ≤ b i}}
    (hf : ((intLatticeGraph n).induce (boxSet n m)).DigitalContinuous
      ((intLatticeGraph n).induce {y | ∀ i, a i ≤ y i ∧ y i ≤ b i}) f)
    (hfix : ∀ x : boxSet n m, x.1 ∈ boxCorners n m → f x = ⟨x.1, hsub x.2⟩)
    (x : boxSet n m) : (f x).1 = x.1 :=
  boxSet_fix_of_corners_fix hsub hf hfix x

/-- Theorem 2.5 (`\label{corners-min}`, freezing clause): `boxCorners n m` freezes
`(intLatticeGraph n).induce (boxSet n m)`. -/
theorem isFreezingSet_boxCorners_recall (n : ℕ) (m : Fin n → ℕ) :
    ((intLatticeGraph n).induce (boxSet n m)).IsFreezingSet (Subtype.val ⁻¹' boxCorners n m) :=
  isFreezingSet_boxCorners n m

/-- Theorem 2.5 (`\label{corners-min}`, `n = 1` minimality): `boxCorners 1 m` is a minimal
freezing set for `(intLatticeGraph 1).induce (boxSet 1 m)` when `1 ≤ m 0`. -/
theorem isMinimalFreezingSet_boxCorners_one_recall {m : Fin 1 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    ((intLatticeGraph 1).induce (boxSet 1 m)).IsMinimalFreezingSet
      (Subtype.val ⁻¹' boxCorners 1 m) :=
  isMinimalFreezingSet_boxCorners_one hm

/-- Theorem 2.5 (`\label{corners-min}`, `n = 2` minimality): `boxCorners 2 m` is a minimal
freezing set for `(intLatticeGraph 2).induce (boxSet 2 m)` when `1 ≤ m i` for each `i`. -/
theorem isMinimalFreezingSet_boxCorners_two_recall {m : Fin 2 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    ((intLatticeGraph 2).induce (boxSet 2 m)).IsMinimalFreezingSet
      (Subtype.val ⁻¹' boxCorners 2 m) :=
  isMinimalFreezingSet_boxCorners_two hm

/-- Digital isomorphisms preserve and reflect `(m, n)`-limiting sets. -/
theorem IsDigitalIso.isLimitingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {h : V → W} (hh : SimpleGraph.Digital.IsDigitalIso G H h) {A : Set V} {m n : ℕ} :
    H.IsLimitingSet (h '' A) m n ↔ G.IsLimitingSet A m n := by
  obtain ⟨e, rfl⟩ := Digital.isDigitalIso_iff_exists_iso.mp hh
  exact e.isLimitingSet_image_iff

/-- Digital isomorphisms preserve and reflect `s`-cold sets. -/
theorem IsDigitalIso.isSColdSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {h : V → W} (hh : SimpleGraph.Digital.IsDigitalIso G H h) {A : Set V} {s : ℕ} :
    H.IsSColdSet (h '' A) s ↔ G.IsSColdSet A s := by
  obtain ⟨e, rfl⟩ := Digital.isDigitalIso_iff_exists_iso.mp hh
  exact e.isSColdSet_image_iff

/-- Digital isomorphisms preserve and reflect freezing sets. -/
theorem IsDigitalIso.isFreezingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {h : V → W} (hh : SimpleGraph.Digital.IsDigitalIso G H h) {A : Set V} :
    H.IsFreezingSet (h '' A) ↔ G.IsFreezingSet A := by
  obtain ⟨e, rfl⟩ := Digital.isDigitalIso_iff_exists_iso.mp hh
  exact e.isFreezingSet_image_iff

/-- Proposition 2.7: a `G`-continuous self-map fixing the
endpoints of a unique shortest walk fixes every vertex on that walk. -/
theorem mem_support_fix_of_unique_shortest_recall {G : SimpleGraph V} {f : V → V}
    (hf : G.DigitalContinuous G f) {x y : V} (hx : f x = x) (hy : f y = y)
    {p : G.Walk x y} (hp : p.length = G.dist x y)
    (huniq : ∀ q : G.Walk x y, q.length = G.dist x y → q = p)
    {z : V} (hz : z ∈ p.support) : f z = z :=
  Walk.mem_support_fix_of_unique_shortest hf hx hy hp huniq hz

/-- Lemma 2.8 (`\label{c1pulling}`, upward pulling): `c_u`-continuous self-maps pull upward
coordinate displacements backward along `q' < q`. -/
theorem digitalGridGraph_induce_pulling_gt_recall {n u : ℕ} {X : Set (Fin n → ℤ)} {f : X → X}
    (hf : ((digitalGridGraph n u).induce X).DigitalContinuous
      ((digitalGridGraph n u).induce X) f)
    {q q' : X} (hq : (digitalGridGraph n u).Adj q.1 q'.1) (i : Fin n)
    (hgt : q.1 i > q'.1 i) (hfq : (f q).1 i > q.1 i) : (f q').1 i > q'.1 i :=
  digitalGridGraph_induce_pulling_gt hf hq i hgt hfq

/-- Lemma 2.8 (`\label{c1pulling}`, downward pulling): `c_u`-continuous self-maps pull downward
coordinate displacements forward along `q < q'`. -/
theorem digitalGridGraph_induce_pulling_lt_recall {n u : ℕ} {X : Set (Fin n → ℤ)} {f : X → X}
    (hf : ((digitalGridGraph n u).induce X).DigitalContinuous
      ((digitalGridGraph n u).induce X) f)
    {q q' : X} (hq : (digitalGridGraph n u).Adj q.1 q'.1) (i : Fin n)
    (hlt : q.1 i < q'.1 i) (hfq : (f q).1 i < q.1 i) : (f q').1 i < q'.1 i :=
  digitalGridGraph_induce_pulling_lt hf hq i hlt hfq

private lemma abs_sub_le_one_of_induce_digitalContinuous_cod {n u : ℕ} {R : Set (Fin n → ℤ)}
    {f : R → (Fin n → ℤ)}
    (hf : ((digitalGridGraph n u).induce R).DigitalContinuous (digitalGridGraph n u) f)
    {q q' : R} (hq : (digitalGridGraph n u).Adj q.1 q'.1) (i : Fin n) :
    |f q i - f q' i| ≤ 1 := by
  have hcont := (digitalGridGraph_proj_digitalContinuous n u i).comp hf
  rcases hcont hq with heq | hadj
  · dsimp only [Function.comp_apply] at heq
    rw [heq, sub_self, abs_zero]
    exact zero_le_one
  · dsimp only [Function.comp_apply] at hadj
    exact (intLineGraph_adj.mp hadj).le

private lemma digitalGridGraph_induce_cod_pulling_gt {n u : ℕ} {R : Set (Fin n → ℤ)}
    {f : R → (Fin n → ℤ)}
    (hf : ((digitalGridGraph n u).induce R).DigitalContinuous (digitalGridGraph n u) f)
    {q q' : R} (hq : (digitalGridGraph n u).Adj q.1 q'.1) (i : Fin n)
    (hgt : q.1 i > q'.1 i) (hfq : f q i > q.1 i) : f q' i > q'.1 i := by
  have hdiff := abs_sub_le_one_of_induce_digitalContinuous_cod hf hq i
  rw [abs_le] at hdiff
  omega

private lemma digitalGridGraph_induce_cod_pulling_lt {n u : ℕ} {R : Set (Fin n → ℤ)}
    {f : R → (Fin n → ℤ)}
    (hf : ((digitalGridGraph n u).induce R).DigitalContinuous (digitalGridGraph n u) f)
    {q q' : R} (hq : (digitalGridGraph n u).Adj q.1 q'.1) (i : Fin n)
    (hlt : q.1 i < q'.1 i) (hfq : f q i < q.1 i) : f q' i < q'.1 i := by
  have hdiff := abs_sub_le_one_of_induce_digitalContinuous_cod hf hq i
  rw [abs_le] at hdiff
  omega

private lemma digitalIntervalGraph_adj_nat_succ {k t : ℕ} (ht : t < k) :
    (digitalIntervalGraph 0 k).Adj
      ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht.le⟩
      ⟨((t + 1 : ℕ) : ℤ), Int.natCast_nonneg (t + 1), Int.ofNat_le.mpr ht⟩ := by
  rw [digitalIntervalGraph_adj]
  change |(t : ℤ) - ((t + 1 : ℕ) : ℤ)| = 1
  rw [show (t : ℤ) - ((t + 1 : ℕ) : ℤ) = -1 by push_cast; omega, abs_neg, abs_one]

private lemma nat_prefix_ind {k m j : ℕ} {P : ℕ → Prop} (hstep : ∀ t < k, P (t + 1) → P t)
    (hm : m ≤ k) (hPm : P m) (hj : j ≤ m) : P j := by
  have haux : ∀ d j : ℕ, m = j + d → P j := by
    intro d
    induction d with
    | zero =>
      intro j hd
      have hjm : j = m := by omega
      subst hjm
      exact hPm
    | succ d ih =>
      intro j hd
      exact hstep j (by omega) (ih (j + 1) (by omega))
  exact haux (m - j) j (by omega)

private lemma nat_suffix_ind {k m j : ℕ} {P : ℕ → Prop} (hstep : ∀ t < k, P t → P (t + 1))
    (hPm : P m) (hmj : m ≤ j) (hjk : j ≤ k) : P j := by
  have haux : ∀ d j : ℕ, j ≤ k → j = m + d → P j := by
    intro d
    induction d with
    | zero =>
      intro j _ hd
      have hjm : j = m := by omega
      subst hjm
      exact hPm
    | succ d ih =>
      intro j _ hd
      cases j with
      | zero => omega
      | succ t => exact hstep t (by omega) (ih t (by omega) (by omega))
  exact haux (j - m) j hjk (by omega)

/-- Corollary 2.9 (`\label{pullingSegment}`, increasing-`gt` prefix): if `e` increases strictly in
coordinate `i` and `p_i(e(m)) < p_i(f(e(m)))`, then `p_i(e(j)) < p_i(f(e(j)))` for all
`0 ≤ j ≤ m`. -/
theorem pullingSegment_mono_gt {n u k : ℕ} : 0 < k → 1 ≤ u → u ≤ n →
    ∀ {R : Set (Fin n → ℤ)} (e : digitalIntervalGraph 0 k ≃g (digitalGridGraph n u).induce R)
      {f : R → (Fin n → ℤ)},
      ((digitalGridGraph n u).induce R).DigitalContinuous (digitalGridGraph n u) f →
      ∀ (i : Fin n),
        (∀ (t : ℕ) (ht : t < k),
          (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht.le⟩).1 i <
            (e ⟨((t + 1 : ℕ) : ℤ), Int.natCast_nonneg (t + 1), Int.ofNat_le.mpr ht⟩).1 i) →
        ∀ {m : ℕ} (hm : m ≤ k),
          (e ⟨(m : ℤ), Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩).1 i <
            f (e ⟨(m : ℤ), Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩) i →
          ∀ {j : ℕ} (hj : j ≤ m),
            (e ⟨(j : ℤ), Int.natCast_nonneg j, Int.ofNat_le.mpr (hj.trans hm)⟩).1 i <
              f (e ⟨(j : ℤ), Int.natCast_nonneg j, Int.ofNat_le.mpr (hj.trans hm)⟩) i := by
  intro _ _ _ _ e f hf i hmono m hm hfm j hj
  refine nat_prefix_ind (k := k) (P := fun t ↦ ∀ (ht : t ≤ k),
    (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht⟩).1 i <
      f (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht⟩) i) (fun t htk ih _ ↦ ?_)
    hm (fun _ ↦ hfm) hj (hj.trans hm)
  have hadj := e.map_rel_iff.mpr (digitalIntervalGraph_adj_nat_succ htk).symm
  exact digitalGridGraph_induce_cod_pulling_gt hf hadj i (hmono t htk) (ih htk)

/-- Corollary 2.9 (`\label{pullingSegment}`, increasing-`lt` suffix): if `e` increases strictly in
coordinate `i` and `p_i(f(e(m))) < p_i(e(m))`, then `p_i(f(e(j))) < p_i(e(j))` for all
`m ≤ j ≤ k`. -/
theorem pullingSegment_mono_lt {n u k : ℕ} : 0 < k → 1 ≤ u → u ≤ n →
    ∀ {R : Set (Fin n → ℤ)} (e : digitalIntervalGraph 0 k ≃g (digitalGridGraph n u).induce R)
      {f : R → (Fin n → ℤ)},
      ((digitalGridGraph n u).induce R).DigitalContinuous (digitalGridGraph n u) f →
      ∀ (i : Fin n),
        (∀ (t : ℕ) (ht : t < k),
          (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht.le⟩).1 i <
            (e ⟨((t + 1 : ℕ) : ℤ), Int.natCast_nonneg (t + 1), Int.ofNat_le.mpr ht⟩).1 i) →
        ∀ {m : ℕ} (hm : m ≤ k),
          f (e ⟨(m : ℤ), Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩) i <
            (e ⟨(m : ℤ), Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩).1 i →
          ∀ {j : ℕ}, m ≤ j → ∀ (hjk : j ≤ k),
            f (e ⟨(j : ℤ), Int.natCast_nonneg j, Int.ofNat_le.mpr hjk⟩) i <
              (e ⟨(j : ℤ), Int.natCast_nonneg j, Int.ofNat_le.mpr hjk⟩).1 i := by
  intro _ _ _ _ e f hf i hmono m hm hfm j hmj hjk
  refine nat_suffix_ind (k := k) (P := fun t ↦ ∀ (ht : t ≤ k),
    f (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht⟩) i <
      (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht⟩).1 i) (fun t htk ih _ ↦ ?_)
    (fun _ ↦ hfm) hmj hjk hjk
  have hadj := e.map_rel_iff.mpr (digitalIntervalGraph_adj_nat_succ htk)
  exact digitalGridGraph_induce_cod_pulling_lt hf hadj i (hmono t htk) (ih htk.le)

/-- Corollary 2.9 (`\label{pullingSegment}`, decreasing-`lt` prefix): if `e` decreases strictly in
coordinate `i` and `p_i(f(e(m))) < p_i(e(m))`, then `p_i(f(e(j))) < p_i(e(j))` for all
`0 ≤ j ≤ m` (correcting the `m ≤ j ≤ k` range printed in the second bullet of
`mainJuly20.tex:390–392`). -/
theorem pullingSegment_anti_lt {n u k : ℕ} : 0 < k → 1 ≤ u → u ≤ n →
    ∀ {R : Set (Fin n → ℤ)} (e : digitalIntervalGraph 0 k ≃g (digitalGridGraph n u).induce R)
      {f : R → (Fin n → ℤ)},
      ((digitalGridGraph n u).induce R).DigitalContinuous (digitalGridGraph n u) f →
      ∀ (i : Fin n),
        (∀ (t : ℕ) (ht : t < k),
          (e ⟨((t + 1 : ℕ) : ℤ), Int.natCast_nonneg (t + 1), Int.ofNat_le.mpr ht⟩).1 i <
            (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht.le⟩).1 i) →
        ∀ {m : ℕ} (hm : m ≤ k),
          f (e ⟨(m : ℤ), Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩) i <
            (e ⟨(m : ℤ), Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩).1 i →
          ∀ {j : ℕ} (hj : j ≤ m),
            f (e ⟨(j : ℤ), Int.natCast_nonneg j, Int.ofNat_le.mpr (hj.trans hm)⟩) i <
              (e ⟨(j : ℤ), Int.natCast_nonneg j, Int.ofNat_le.mpr (hj.trans hm)⟩).1 i := by
  intro _ _ _ _ e f hf i hanti m hm hfm j hj
  refine nat_prefix_ind (k := k) (P := fun t ↦ ∀ (ht : t ≤ k),
    f (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht⟩) i <
      (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht⟩).1 i) (fun t htk ih _ ↦ ?_)
    hm (fun _ ↦ hfm) hj (hj.trans hm)
  have hadj := e.map_rel_iff.mpr (digitalIntervalGraph_adj_nat_succ htk).symm
  exact digitalGridGraph_induce_cod_pulling_lt hf hadj i (hanti t htk) (ih htk)

/-- Corollary 2.9 (`\label{pullingSegment}`, decreasing-`gt` suffix): if `e` decreases strictly in
coordinate `i` and `p_i(e(m)) < p_i(f(e(m)))`, then `p_i(e(j)) < p_i(f(e(j)))` for all
`m ≤ j ≤ k`. -/
theorem pullingSegment_anti_gt {n u k : ℕ} : 0 < k → 1 ≤ u → u ≤ n →
    ∀ {R : Set (Fin n → ℤ)} (e : digitalIntervalGraph 0 k ≃g (digitalGridGraph n u).induce R)
      {f : R → (Fin n → ℤ)},
      ((digitalGridGraph n u).induce R).DigitalContinuous (digitalGridGraph n u) f →
      ∀ (i : Fin n),
        (∀ (t : ℕ) (ht : t < k),
          (e ⟨((t + 1 : ℕ) : ℤ), Int.natCast_nonneg (t + 1), Int.ofNat_le.mpr ht⟩).1 i <
            (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht.le⟩).1 i) →
        ∀ {m : ℕ} (hm : m ≤ k),
          (e ⟨(m : ℤ), Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩).1 i <
            f (e ⟨(m : ℤ), Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩) i →
          ∀ {j : ℕ}, m ≤ j → ∀ (hjk : j ≤ k),
            (e ⟨(j : ℤ), Int.natCast_nonneg j, Int.ofNat_le.mpr hjk⟩).1 i <
              f (e ⟨(j : ℤ), Int.natCast_nonneg j, Int.ofNat_le.mpr hjk⟩) i := by
  intro _ _ _ _ e f hf i hanti m hm hfm j hmj hjk
  refine nat_suffix_ind (k := k) (P := fun t ↦ ∀ (ht : t ≤ k),
    (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht⟩).1 i <
      f (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht⟩) i) (fun t htk ih _ ↦ ?_)
    (fun _ ↦ hfm) hmj hjk hjk
  have hadj := e.map_rel_iff.mpr (digitalIntervalGraph_adj_nat_succ htk)
  exact digitalGridGraph_induce_cod_pulling_gt hf hadj i (hanti t htk) (ih htk.le)

/-- Explicit counterexample refuting the literal `m ≤ j ≤ k` suffix range in the second bullet of
Corollary 2.9 (`mainJuly20.tex:390–392`): taking `n = 1`, `u = 1`, `k = 2`, `e(t) = 2 - t`,
`f(x) = fun _ ↦ max 0 (x 0 - 1)`, and `m = 1`, we have `f(e(1)) 0 = 0 < 1 = e(1) 0` while at
`j = 2`, `f(e(2)) 0 = 0 = e(2) 0`. -/
theorem not_pullingSegment_anti_lt_suffix :
    ¬ ∀ (n u k : ℕ), 0 < k → 1 ≤ u → u ≤ n →
      ∀ (R : Set (Fin n → ℤ)) (e : digitalIntervalGraph 0 k ≃g (digitalGridGraph n u).induce R)
        (f : R → (Fin n → ℤ)),
        ((digitalGridGraph n u).induce R).DigitalContinuous (digitalGridGraph n u) f →
        ∀ (i : Fin n),
          (∀ (t : ℕ) (ht : t < k),
            (e ⟨((t + 1 : ℕ) : ℤ), Int.natCast_nonneg (t + 1), Int.ofNat_le.mpr ht⟩).1 i <
              (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht.le⟩).1 i) →
          ∀ (m : ℕ), 0 < m → ∀ (hm : m ≤ k),
            f (e ⟨(m : ℤ), Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩) i <
              (e ⟨(m : ℤ), Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩).1 i →
            ∀ (j : ℕ), m ≤ j → ∀ (hjk : j ≤ k),
              f (e ⟨(j : ℤ), Int.natCast_nonneg j, Int.ofNat_le.mpr hjk⟩) i <
                (e ⟨(j : ℤ), Int.natCast_nonneg j, Int.ofNat_le.mpr hjk⟩).1 i := by
  intro H
  let R : Set (Fin 1 → ℤ) := {x | x 0 ∈ Set.Icc (0 : ℤ) ((2 : ℕ) : ℤ)}
  let e : digitalIntervalGraph 0 2 ≃g (digitalGridGraph 1 1).induce R :=
    (reverseIntervalIso 2).trans (digitalIntervalIsoGrid 0 ((2 : ℕ) : ℤ))
  let f : R → (Fin 1 → ℤ) := fun x _ ↦ max 0 (x.1 0 - 1)
  have hf : ((digitalGridGraph 1 1).induce R).DigitalContinuous (digitalGridGraph 1 1) f := by
    rw [digitalContinuous_iff]
    intro x y hxy
    have hdiff : |x.1 0 - y.1 0| = 1 :=
      intLineGraph_adj.mp (digitalGridGraphOneIsoIntLineGraph.map_rel_iff.mpr hxy)
    by_cases heq : max (0 : ℤ) (x.1 0 - 1) = max 0 (y.1 0 - 1)
    · exact Or.inl (funext fun _ ↦ heq)
    · right
      refine digitalGridGraphOneIsoIntLineGraph.map_rel_iff.mp (intLineGraph_adj.mpr ?_)
      change |max (0 : ℤ) (x.1 0 - 1) - max 0 (y.1 0 - 1)| = 1
      rw [abs_eq zero_le_one] at hdiff ⊢
      simp only [max_def] at heq ⊢
      split_ifs at heq ⊢ <;> omega
  have hanti : ∀ (t : ℕ) (ht : t < 2),
      (e ⟨((t + 1 : ℕ) : ℤ), Int.natCast_nonneg (t + 1), Int.ofNat_le.mpr ht⟩).1 0 <
        (e ⟨(t : ℤ), Int.natCast_nonneg t, Int.ofNat_le.mpr ht.le⟩).1 0 := by
    intro t ht
    change ((2 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) < ((2 : ℕ) : ℤ) - (t : ℤ)
    push_cast
    omega
  have hfm : f (e ⟨(1 : ℤ), Int.natCast_nonneg 1, Int.ofNat_le.mpr (by decide : 1 ≤ 2)⟩) 0 <
      (e ⟨(1 : ℤ), Int.natCast_nonneg 1, Int.ofNat_le.mpr (by decide : 1 ≤ 2)⟩).1 0 := by
    change max (0 : ℤ) (((2 : ℕ) : ℤ) - (1 : ℤ) - 1) < ((2 : ℕ) : ℤ) - (1 : ℤ)
    decide
  have hcontra := H 1 1 2 (by decide) le_rfl le_rfl R e f hf 0 hanti 1 (by decide)
    (by decide) hfm 2 (by decide) le_rfl
  change max (0 : ℤ) (((2 : ℕ) : ℤ) - (2 : ℤ) - 1) < ((2 : ℕ) : ℤ) - (2 : ℤ) at hcontra
  revert hcontra
  decide

/-- Proposition 2.10: if `y' ≠ y` and the unit digital
neighborhood of `y` is contained in that of `y'`, then `y` belongs to every freezing set `A` of
`G`. -/
theorem mem_of_digitalNeighborhood_one_subset_of_isFreezingSet {G : SimpleGraph V} {A : Set V}
    (hA : G.IsFreezingSet A) {y y' : V} (hne : y' ≠ y)
    (hsub : G.digitalNeighborhood y 1 ⊆ G.digitalNeighborhood y' 1) : y ∈ A := by
  classical
  by_contra hy
  let f : V → V := fun x ↦ if x = y then y' else x
  have hf : G.DigitalContinuous G f := by
    rw [digitalContinuous_iff]
    intro u v huv
    by_cases hu : u = y
    · subst hu
      simp only [f, ↓reduceIte, huv.ne.symm]
      have hv_nbhd : v ∈ G.digitalNeighborhood u 1 := by
        rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet]
        exact Or.inr huv
      have hv' := hsub hv_nbhd
      rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet] at hv'
      exact hv'.imp Eq.symm id
    · by_cases hv : v = y
      · subst hv
        simp only [f, hu, ↓reduceIte]
        have hu_nbhd : u ∈ G.digitalNeighborhood v 1 := by
          rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet]
          exact Or.inr huv.symm
        have hu' := hsub hu_nbhd
        rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet] at hu'
        exact hu'.imp id SimpleGraph.Adj.symm
      · simp only [f, hu, hv, ↓reduceIte]
        exact Or.inr huv
  have hfix : ∀ x ∈ A, f x = x := fun x hx ↦ by
    have hne_xy : x ≠ y := fun h ↦ hy (h ▸ hx)
    simp only [f, hne_xy, ↓reduceIte]
  have hid := (isFreezingSet_iff.mp hA) f hf hfix
  have hy_eq := congrFun hid y
  simp only [f, ↓reduceIte, id_eq] at hy_eq
  exact hne hy_eq

/-- Theorem 2.12: for any finite lattice subset `X : Set (Fin n → ℤ)` and
`1 ≤ u`, `latticeBoundary n X` is a freezing set for `(digitalGridGraph n u).induce X`. -/
theorem isFreezingSet_latticeBoundary_recall {n : ℕ} {X : Set (Fin n → ℤ)} (hX : X.Finite)
    (u : ℕ) (hu : 1 ≤ u) :
    ((digitalGridGraph n u).induce X).IsFreezingSet (Subtype.val ⁻¹' latticeBoundary n X) :=
  isFreezingSet_latticeBoundary hX u hu

/-- Theorem 2.13: when `1 < m i` for all `i`, `latticeBoundary n
(boxSet n m)` is a minimal freezing set for `(digitalGridGraph n n).induce (boxSet n m)`. -/
theorem isMinimalFreezingSet_latticeBoundary_boxSet_recall {n : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i, 1 < m i) :
    ((digitalGridGraph n n).induce (boxSet n m)).IsMinimalFreezingSet
      (Subtype.val ⁻¹' latticeBoundary n (boxSet n m)) :=
  isMinimalFreezingSet_latticeBoundary_boxSet hm

/-- Theorem 2.18 (Lupton–Oprea–Scoville): every finite nonempty graph on `n = Fintype.card V`
vertices is digitally isomorphic to an induced subgraph of `digitalGridGraph (n - 1) (n - 1)`. -/
theorem exists_isDigitalIso_induce_digitalGridGraph_recall [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ S : Set (Fin (Fintype.card V - 1) → ℤ), ∃ h : V → S,
      SimpleGraph.Digital.IsDigitalIso G
        ((digitalGridGraph (Fintype.card V - 1) (Fintype.card V - 1)).induce S) h :=
  exists_isDigitalIso_induce_digitalGridGraph G

/-- Every unit digital neighborhood `G.digitalNeighborhood x 1` is a proper subset of `Set.univ`
if and only if every vertex `x` has a distinct non-neighbor `y`. -/
theorem forall_digitalNeighborhood_one_ne_univ_iff (G : SimpleGraph V) :
    (∀ x : V, G.digitalNeighborhood x 1 ≠ Set.univ) ↔
      ∀ x : V, ∃ y : V, y ≠ x ∧ ¬ G.Adj x y := by
  simp only [ne_eq, Set.eq_univ_iff_forall, digitalNeighborhood_one, Set.mem_insert_iff,
    mem_neighborSet]
  push Not
  rfl

end Section2Bridge

/-! ### 2. Pole Distances, Domination Bounds, and Diameter-`2` Limiting Sets -/

section PoleDistAndDomination

/-- Whenever `V` is nonempty, the upper pole `.inr true` and lower pole `.inr false` lie at
extended graph distance `2` in `digitalSuspension G`. -/
theorem edist_digitalSuspension_poles (G : SimpleGraph V) [Nonempty V] :
    (digitalSuspension G).edist (.inr true) (.inr false) = 2 :=
  edist_digitalSuspension_true_false G

/-- Whenever `V` is nonempty, the upper pole `.inr true` and lower pole `.inr false` lie at
graph distance `2` in `digitalSuspension G`. -/
theorem dist_digitalSuspension_poles (G : SimpleGraph V) [Nonempty V] :
    (digitalSuspension G).dist (.inr true) (.inr false) = 2 :=
  dist_digitalSuspension_true_false G

/-- Every dominating set `D` in `G` is an `(m, m + 2)`-limiting set for every `m : ℕ`. -/
theorem isLimitingSet_of_isDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) (m : ℕ) :
    G.IsLimitingSet D m (m + 2) :=
  hD.isLimitingSet m

/-- Connected finite-distance form of the dominating-set limiting bound: if `D` dominates a
connected graph `G` and a `G`-continuous self-map `f` moves points of `D` by distance at most
`m`, then `f` moves every vertex of `G` by distance at most `m + 2`. -/
theorem dist_le_add_two_of_isDominatingSet {G : SimpleGraph V} (hG : G.Connected)
    {D : Set V} (hD : G.IsDominatingSet D) {f : V → V} (hf : G.DigitalContinuous G f)
    {m : ℕ} (hm : ∀ x ∈ D, G.dist x (f x) ≤ m) (x : V) :
    G.dist x (f x) ≤ m + 2 :=
  (isLimitingSet_iff_dist hG).mp (hD.isLimitingSet m) f hf hm x

/-- The singleton apex `{.inr PUnit.unit}` is a dominating set in `digitalCone G` unconditionally
on `V`. -/
theorem isDominatingSet_digitalCone_apex (G : SimpleGraph V) :
    (digitalCone G).IsDominatingSet ({.inr PUnit.unit} : Set (V ⊕ PUnit)) := by
  rw [isDominatingSet_iff]
  intro u hu
  rcases u with v | p
  · refine ⟨.inr PUnit.unit, Set.mem_singleton _, ?_⟩
    simp
  · exact False.elim (hu (Set.mem_singleton_iff.mpr (congrArg Sum.inr (Subsingleton.elim p _))))

/-- The two poles `{.inr true, .inr false}` form a dominating set in `digitalSuspension G`
unconditionally on `V`. -/
theorem isDominatingSet_digitalSuspension_poles (G : SimpleGraph V) :
    (digitalSuspension G).IsDominatingSet ({.inr true, .inr false} : Set (V ⊕ Bool)) := by
  rw [isDominatingSet_iff]
  intro u hu
  rcases u with v | b
  · exact ⟨.inr true, Or.inl rfl, (digitalSuspension_adj_inl_inr G v true).mpr trivial⟩
  · cases b
    · exact False.elim (hu (Or.inr rfl))
    · exact False.elim (hu (Or.inl rfl))

/-- Every pair of vertices in `digitalCone G` lies at extended distance at most `2`. -/
theorem digitalCone_edist_le_two (G : SimpleGraph V) (x y : V ⊕ PUnit) :
    (digitalCone G).edist x y ≤ 2 :=
  edist_digitalCone_le_two G x y

/-- Every pair of vertices in `digitalCone G` lies at finite distance at most `2`. -/
theorem digitalCone_dist_le_two (G : SimpleGraph V) (x y : V ⊕ PUnit) :
    (digitalCone G).dist x y ≤ 2 :=
  dist_digitalCone_le_two G x y

/-- Whenever `V` is nonempty, every pair of vertices in `digitalSuspension G` lies at extended
distance at most `2`. -/
theorem digitalSuspension_edist_le_two (G : SimpleGraph V) [Nonempty V] (a b : V ⊕ Bool) :
    (digitalSuspension G).edist a b ≤ 2 :=
  edist_digitalSuspension_le_two G a b

/-- Whenever `V` is nonempty, every pair of vertices in `digitalSuspension G` lies at finite
distance at most `2`. -/
theorem digitalSuspension_dist_le_two (G : SimpleGraph V) [Nonempty V] (a b : V ⊕ Bool) :
    (digitalSuspension G).dist a b ≤ 2 :=
  dist_digitalSuspension_le_two G a b

/-- Every subset `A` of `digitalCone G` is `(m, 2)`-limiting for every `m : ℕ`. -/
theorem isLimitingSet_digitalCone_of_le_two (G : SimpleGraph V) (A : Set (V ⊕ PUnit)) (m : ℕ) :
    (digitalCone G).IsLimitingSet A m 2 :=
  fun f _ _ x ↦ edist_digitalCone_le_two G x (f x)

/-- Whenever `V` is nonempty, every subset `A'` of `digitalSuspension G` is `(m, 2)`-limiting
for every `m : ℕ`. -/
theorem isLimitingSet_digitalSuspension_of_le_two (G : SimpleGraph V) [Nonempty V]
    (A' : Set (V ⊕ Bool)) (m : ℕ) :
    (digitalSuspension G).IsLimitingSet A' m 2 :=
  fun f _ _ x ↦ edist_digitalSuspension_le_two G x (f x)

end PoleDistAndDomination

/-! ### 3. Freezing Sets for Digital Cones and Suspensions -/

section FreezingConesAndSuspensions

private lemma digitalSuspension_flip_pole_digitalContinuous (G : SimpleGraph V) (b : Bool) :
    (digitalSuspension G).DigitalContinuous (digitalSuspension G)
      (fun z ↦ match z with
        | .inl v => .inl v
        | .inr b' => if b' = b then .inr (!b) else .inr b') := by
  rw [digitalContinuous_iff]
  intro u v huv
  rcases u with x | b₁ <;> rcases v with y | b₂
  · exact Or.inr huv
  · by_cases hb₂ : b₂ = b
    · simp only [hb₂, ↓reduceIte]
      exact Or.inr ((digitalSuspension_adj_inl_inr G x (!b)).mpr trivial)
    · simp only [hb₂, ↓reduceIte]
      exact Or.inr huv
  · by_cases hb₁ : b₁ = b
    · simp only [hb₁, ↓reduceIte]
      exact Or.inr ((digitalSuspension_adj_inr_inl G (!b) y).mpr trivial)
    · simp only [hb₁, ↓reduceIte]
      exact Or.inr huv
  · exact False.elim ((digitalSuspension_adj_inr_inr G b₁ b₂).mp huv)

private lemma not_edist_digitalSuspension_pole_flip_le_one (G : SimpleGraph V) (b : Bool) :
    ¬ ((digitalSuspension G).edist (.inr b) (.inr (!b)) ≤ 1) := by
  rw [edist_le_one_iff_adj_or_eq, digitalSuspension_adj_inr_inr, false_or]
  intro h
  have hb := Sum.inr.inj h
  cases b <;> simp at hb

private lemma pole_mem_of_isLimitingSet_digitalSuspension_of_le_one {G : SimpleGraph V}
    {A : Set (V ⊕ Bool)} {m n : ℕ} (hn : n ≤ 1)
    (hA : (digitalSuspension G).IsLimitingSet A m n) (b : Bool) :
    .inr b ∈ A := by
  by_contra hb
  let f : V ⊕ Bool → V ⊕ Bool := fun z ↦ match z with
    | .inl v => .inl v
    | .inr b' => if b' = b then .inr (!b) else .inr b'
  have hf := digitalSuspension_flip_pole_digitalContinuous G b
  have hbound : ∀ z ∈ A, (digitalSuspension G).edist z (f z) ≤ m := fun z hz ↦ by
    rcases z with v | b'
    · simp [f]
    · have hne : b' ≠ b := fun h ↦ hb (h ▸ hz)
      simp [f, hne]
  have hle : (digitalSuspension G).edist (.inr b) (f (.inr b)) ≤ n :=
    (isLimitingSet_iff.mp hA) f hf hbound (.inr b)
  have hfb : f (.inr b) = .inr (!b) := by simp [f]
  rw [hfb] at hle
  exact not_edist_digitalSuspension_pole_flip_le_one G b (hle.trans (Nat.cast_le.mpr hn))

/-- Every freezing set `A` for `digitalCone G` contains the entire base `Set.range Sum.inl`
unconditionally on `G`. -/
theorem range_inl_subset_of_isFreezingSet_digitalCone {G : SimpleGraph V}
    {A : Set (V ⊕ PUnit)} (hA : (digitalCone G).IsFreezingSet A) :
    Set.range Sum.inl ⊆ A := by
  classical
  rintro z ⟨x₀, rfl⟩
  by_contra hx₀
  let f : V ⊕ PUnit → V ⊕ PUnit := fun x ↦ if x = .inl x₀ then .inr PUnit.unit else x
  have hf : (digitalCone G).DigitalContinuous (digitalCone G) f := by
    rw [digitalContinuous_iff]
    intro u v huv
    by_cases hu : u = .inl x₀
    · subst hu
      rcases v with y | p
      · have hy : Sum.inl y ≠ Sum.inl x₀ := huv.ne.symm
        simp only [f, ↓reduceIte, hy]
        exact Or.inr (by simp)
      · simp only [f, ↓reduceIte, Sum.inr_ne_inl]
        exact Or.inl trivial
    · by_cases hv : v = .inl x₀
      · subst hv
        rcases u with y | p
        · simp only [f, hu, ↓reduceIte]
          exact Or.inr (by simp)
        · simp only [f, Sum.inr_ne_inl, ↓reduceIte]
          exact Or.inl trivial
      · simp only [f, hu, hv, ↓reduceIte]
        exact Or.inr huv
  have hfix : ∀ x ∈ A, f x = x := fun x hx ↦ by
    have hne : x ≠ .inl x₀ := fun h ↦ hx₀ (h ▸ hx)
    simp [f, hne]
  have hid := hA f hf hfix
  have hf0 := congrFun hid (.inl x₀)
  simp only [f, ↓reduceIte, id_eq] at hf0
  exact Sum.inr_ne_inl hf0

/-- If every vertex of `G` has a non-universal unit digital neighborhood, then the base
`Set.range Sum.inl` is a freezing set for `digitalCone G`. -/
theorem isFreezingSet_digitalCone_range_inl {G : SimpleGraph V}
    (hN : ∀ x : V, G.digitalNeighborhood x 1 ≠ Set.univ) :
    (digitalCone G).IsFreezingSet (Set.range Sum.inl) := by
  rw [isFreezingSet_iff]
  intro g hg hfix
  funext z
  rcases z with x | p
  · exact hfix (.inl x) ⟨x, rfl⟩
  · rcases hgp : g (.inr p) with y | q
    · obtain ⟨w, hwy, hnadj⟩ :=
        (forall_digitalNeighborhood_one_ne_univ_iff G).mp hN y
      have hadj : (digitalCone G).Adj (.inr p) (.inl w) := by simp
      have hcont := (digitalContinuous_iff.mp hg) hadj
      have hgw : g (.inl w) = .inl w := hfix (.inl w) ⟨w, rfl⟩
      rw [hgp, hgw] at hcont
      rcases hcont with heq | hadj_yw
      · exact False.elim (hwy (Sum.inl.inj heq).symm)
      · rw [digitalCone_adj_inl_inl] at hadj_yw
        exact False.elim (hnadj hadj_yw)
    · exact congrArg Sum.inr (Subsingleton.elim q p)

/-- If every vertex of `G` has a non-universal unit digital neighborhood, then the base
`Set.range Sum.inl` is a minimal freezing set for `digitalCone G`. -/
theorem isMinimalFreezingSet_digitalCone_range_inl {G : SimpleGraph V}
    (hN : ∀ x : V, G.digitalNeighborhood x 1 ≠ Set.univ) :
    (digitalCone G).IsMinimalFreezingSet (Set.range Sum.inl) := by
  refine (isMinimalFreezingSet_iff).mpr ⟨isFreezingSet_digitalCone_range_inl hN, ?_⟩
  intro A' hA' hfreeze
  exact hA'.2 (range_inl_subset_of_isFreezingSet_digitalCone hfreeze)

/-- If every vertex of `G` has a non-universal unit digital neighborhood, then `Set.range Sum.inl`
is the unique minimal freezing set for `digitalCone G`. -/
theorem eq_range_inl_of_isMinimalFreezingSet_digitalCone {G : SimpleGraph V}
    (hN : ∀ x : V, G.digitalNeighborhood x 1 ≠ Set.univ)
    {A : Set (V ⊕ PUnit)} (hA : (digitalCone G).IsMinimalFreezingSet A) :
    A = Set.range Sum.inl := by
  have hsub : Set.range Sum.inl ⊆ A :=
    range_inl_subset_of_isFreezingSet_digitalCone hA.1
  by_contra hne
  exact hA.2 (Set.range Sum.inl) (ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne h.symm⟩)
    (isFreezingSet_digitalCone_range_inl hN)

private lemma pole_mem_of_isFreezingSet_digitalSuspension {G : SimpleGraph V}
    {A : Set (V ⊕ Bool)} (hA : (digitalSuspension G).IsFreezingSet A) (b : Bool) :
    .inr b ∈ A := by
  by_contra hb
  let f : V ⊕ Bool → V ⊕ Bool := fun z ↦ match z with
    | .inl v => .inl v
    | .inr b' => if b' = b then .inr (!b) else .inr b'
  have hf := digitalSuspension_flip_pole_digitalContinuous G b
  have hfix : ∀ z ∈ A, f z = z := fun z hz ↦ by
    rcases z with v | b'
    · rfl
    · have hne : b' ≠ b := fun h ↦ hb (h ▸ hz)
      simp [f, hne]
  have hid := hA f hf hfix
  have hfb := congrFun hid (.inr b)
  simp only [f, ↓reduceIte, id_eq, Sum.inr.injEq] at hfb
  cases b <;> simp at hfb

/-- Every freezing set `A` for `digitalSuspension G` contains both poles `.inr true` and
`.inr false` unconditionally on `G`. -/
theorem poles_subset_of_isFreezingSet_digitalSuspension {G : SimpleGraph V}
    {A : Set (V ⊕ Bool)} (hA : (digitalSuspension G).IsFreezingSet A) :
    ({.inr true, .inr false} : Set (V ⊕ Bool)) ⊆ A := by
  rintro z (rfl | rfl)
  · exact pole_mem_of_isFreezingSet_digitalSuspension hA true
  · exact pole_mem_of_isFreezingSet_digitalSuspension hA false

/-- Proposition 3.6 (`\label{polesInFreezeSX}`, cold-set clause): for every graph `G` and every
`s ≤ 1`, every `s`-cold set `A` of `digitalSuspension G` contains both poles `.inr true` and
`.inr false`. -/
theorem poles_subset_of_isSColdSet_digitalSuspension {G : SimpleGraph V}
    {A : Set (V ⊕ Bool)} {s : ℕ} (hs : s ≤ 1)
    (hA : (digitalSuspension G).IsSColdSet A s) :
    ({.inr true, .inr false} : Set (V ⊕ Bool)) ⊆ A := by
  have hlim : (digitalSuspension G).IsLimitingSet A 0 s :=
    isSColdSet_iff_isLimitingSet_zero.mp hA
  rintro z (rfl | rfl)
  · exact pole_mem_of_isLimitingSet_digitalSuspension_of_le_one hs hlim true
  · exact pole_mem_of_isLimitingSet_digitalSuspension_of_le_one hs hlim false

/-- Every minimal `1`-cold set of `digitalSuspension G` contains both poles `.inr true` and
`.inr false`. -/
theorem poles_mem_of_isMinimalSColdSet_digitalSuspension {G : SimpleGraph V}
    {A : Set (V ⊕ Bool)} (hA : (digitalSuspension G).IsMinimalSColdSet A 1) :
    .inr true ∈ A ∧ .inr false ∈ A :=
  let h := poles_subset_of_isSColdSet_digitalSuspension le_rfl (isMinimalSColdSet_iff.mp hA).1
  ⟨h (Or.inl rfl), h (Or.inr rfl)⟩

/-- Sharpness of `s ≤ 1` in `poles_subset_of_isSColdSet_digitalSuspension`: for any nonempty base
graph `G`, the empty set `∅` is a minimal `2`-cold set of `digitalSuspension G` and contains
neither pole. -/
theorem isMinimalSColdSet_empty_two_digitalSuspension (G : SimpleGraph V) [Nonempty V] :
    (digitalSuspension G).IsMinimalSColdSet ∅ 2 := by
  refine (isMinimalSColdSet_iff).mpr ⟨?_, fun A' hA' _ ↦ ?_⟩
  · rw [isSColdSet_iff]
    intro f _ _ x
    exact digitalSuspension_edist_le_two G x (f x)
  · obtain ⟨x, hx, _⟩ := Set.exists_of_ssubset hA'
    exact False.elim (Set.notMem_empty x hx)

/-- Any `(digitalSuspension G)`-continuous self-map fixing both poles sends every base vertex into
the base `Set.range Sum.inl`. -/
theorem exists_inl_eq_of_fix_poles_digitalSuspension {G : SimpleGraph V}
    {f : V ⊕ Bool → V ⊕ Bool}
    (hf : (digitalSuspension G).DigitalContinuous (digitalSuspension G) f)
    (htrue : f (.inr true) = .inr true) (hfalse : f (.inr false) = .inr false)
    (x : V) : ∃ y : V, f (.inl x) = .inl y := by
  rcases hfx : f (.inl x) with y | b
  · exact ⟨y, rfl⟩
  · cases b
    · have hadj : (digitalSuspension G).Adj (.inl x) (.inr true) :=
        (digitalSuspension_adj_inl_inr G x true).mpr trivial
      have hcont := (digitalContinuous_iff.mp hf) hadj
      rw [hfx, htrue] at hcont
      rcases hcont with heq | hadj_ft
      · exact False.elim (by cases Sum.inr.inj heq)
      · exact False.elim ((digitalSuspension_adj_inr_inr G false true).mp hadj_ft)
    · have hadj : (digitalSuspension G).Adj (.inl x) (.inr false) :=
        (digitalSuspension_adj_inl_inr G x false).mpr trivial
      have hcont := (digitalContinuous_iff.mp hf) hadj
      rw [hfx, hfalse] at hcont
      rcases hcont with heq | hadj_tf
      · exact False.elim (by cases Sum.inr.inj heq)
      · exact False.elim ((digitalSuspension_adj_inr_inr G true false).mp hadj_tf)

/-- Any `(digitalSuspension G)`-continuous self-map fixing both poles maps `Set.range Sum.inl`
into itself. -/
theorem mapsTo_range_inl_of_fix_poles_digitalSuspension {G : SimpleGraph V}
    {f : V ⊕ Bool → V ⊕ Bool}
    (hf : (digitalSuspension G).DigitalContinuous (digitalSuspension G) f)
    (htrue : f (.inr true) = .inr true) (hfalse : f (.inr false) = .inr false) :
    Set.MapsTo f (Set.range Sum.inl) (Set.range Sum.inl) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := exists_inl_eq_of_fix_poles_digitalSuspension hf htrue hfalse x
  exact ⟨y, hy.symm⟩

/-- A subset `Sum.inl '' A ∪ {.inr true, .inr false}` freezes `digitalSuspension G` if and only
if `A` freezes `G`. -/
theorem isFreezingSet_digitalSuspension_iff {G : SimpleGraph V} (A : Set V) :
    (digitalSuspension G).IsFreezingSet (Sum.inl '' A ∪ {.inr true, .inr false}) ↔
      G.IsFreezingSet A := by
  classical
  constructor
  · intro hB
    rw [isFreezingSet_iff]
    intro f hf hfix
    let g : V ⊕ Bool → V ⊕ Bool := Sum.map f id
    have hg : (digitalSuspension G).DigitalContinuous (digitalSuspension G) g :=
      hf.digitalSuspensionMap
    have hfixg : ∀ z ∈ Sum.inl '' A ∪ {.inr true, .inr false}, g z = z := by
      rintro z (⟨x, hx, rfl⟩ | rfl | rfl)
      · simp [g, hfix x hx]
      · rfl
      · rfl
    have hid := hB g hg hfixg
    funext x
    exact Sum.inl.inj (congrFun hid (.inl x))
  · intro hA
    rw [isFreezingSet_iff]
    intro f hf hfix
    have htrue : f (.inr true) = .inr true :=
      hfix (.inr true) (Or.inr (Or.inl rfl))
    have hfalse : f (.inr false) = .inr false :=
      hfix (.inr false) (Or.inr (Or.inr rfl))
    have hex : ∀ x : V, ∃ y : V, f (.inl x) = .inl y :=
      exists_inl_eq_of_fix_poles_digitalSuspension hf htrue hfalse
    let f₀ : V → V := fun x ↦ Classical.choose (hex x)
    have hf₀_eq : ∀ x : V, f (.inl x) = .inl (f₀ x) :=
      fun x ↦ Classical.choose_spec (hex x)
    have hf₀ : G.DigitalContinuous G f₀ := by
      rw [digitalContinuous_iff]
      intro u v huv
      have hadj : (digitalSuspension G).Adj (.inl u) (.inl v) :=
        (digitalSuspension_adj_inl_inl G u v).mpr huv
      rcases (digitalContinuous_iff.mp hf) hadj with heq | hadj'
      · rw [hf₀_eq u, hf₀_eq v] at heq
        exact Or.inl (Sum.inl.inj heq)
      · rw [hf₀_eq u, hf₀_eq v, digitalSuspension_adj_inl_inl] at hadj'
        exact Or.inr hadj'
    have hfix₀ : ∀ x ∈ A, f₀ x = x := fun x hx ↦ by
      have hfx := hfix (.inl x) (Or.inl ⟨x, hx, rfl⟩)
      rw [hf₀_eq x] at hfx
      exact Sum.inl.inj hfx
    have hid₀ := hA f₀ hf₀ hfix₀
    funext z
    rcases z with x | b
    · rw [hf₀_eq x, congrFun hid₀ x]; rfl
    · cases b
      · exact hfalse
      · exact htrue

/-- Every freezing set `B` of `digitalSuspension G` splits as
`Sum.inl '' (Sum.inl ⁻¹' B) ∪ {.inr true, .inr false}`. -/
theorem eq_image_union_poles_of_isFreezingSet_digitalSuspension {G : SimpleGraph V}
    {B : Set (V ⊕ Bool)} (hB : (digitalSuspension G).IsFreezingSet B) :
    B = Sum.inl '' (Sum.inl ⁻¹' B) ∪ {.inr true, .inr false} := by
  have hpoles := poles_subset_of_isFreezingSet_digitalSuspension hB
  ext z
  constructor
  · intro hz
    rcases z with x | b
    · exact Or.inl ⟨x, hz, rfl⟩
    · cases b
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  · rintro (⟨x, hx, rfl⟩ | rfl | rfl)
    · exact hx
    · exact hpoles (Or.inl rfl)
    · exact hpoles (Or.inr rfl)

/-- For every freezing set `B` of `digitalSuspension G`, its base slice `Sum.inl ⁻¹' B` is a
freezing set of `G`. -/
theorem isFreezingSet_preimage_inl_of_isFreezingSet_digitalSuspension {G : SimpleGraph V}
    {B : Set (V ⊕ Bool)} (hB : (digitalSuspension G).IsFreezingSet B) :
    G.IsFreezingSet (Sum.inl ⁻¹' B) := by
  rw [← isFreezingSet_digitalSuspension_iff,
    ← eq_image_union_poles_of_isFreezingSet_digitalSuspension hB]
  exact hB

/-- A subset `Sum.inl '' A ∪ {.inr true, .inr false}` is a minimal freezing set for
`digitalSuspension G` if and only if `A` is a minimal freezing set for `G`. -/
theorem isMinimalFreezingSet_digitalSuspension_iff {G : SimpleGraph V} (A : Set V) :
    (digitalSuspension G).IsMinimalFreezingSet (Sum.inl '' A ∪ {.inr true, .inr false}) ↔
      G.IsMinimalFreezingSet A := by
  simp only [isMinimalFreezingSet_iff]
  constructor
  · rintro ⟨hB, hBmin⟩
    refine ⟨(isFreezingSet_digitalSuspension_iff A).mp hB, fun A' hA' hfreeze ↦ ?_⟩
    let B' : Set (V ⊕ Bool) := Sum.inl '' A' ∪ {.inr true, .inr false}
    have hB' : (digitalSuspension G).IsFreezingSet B' :=
      (isFreezingSet_digitalSuspension_iff A').mpr hfreeze
    have hB'sub : B' ⊂ Sum.inl '' A ∪ {.inr true, .inr false} := by
      refine ⟨Set.union_subset_union_left _ (Set.image_mono hA'.1), fun hsub ↦ ?_⟩
      obtain ⟨x, hxA, hxA'⟩ := Set.exists_of_ssubset hA'
      have hxB' : Sum.inl x ∈ B' := hsub (Or.inl ⟨x, hxA, rfl⟩)
      rcases hxB' with ⟨y, hy, hyx⟩ | h | h
      · exact hxA' (Sum.inl.inj hyx ▸ hy)
      · exact Sum.inl_ne_inr h
      · exact Sum.inl_ne_inr h
    exact hBmin B' hB'sub hB'
  · rintro ⟨hA, hAmin⟩
    refine ⟨(isFreezingSet_digitalSuspension_iff A).mpr hA, fun B' hB' hfreeze ↦ ?_⟩
    have hA'freeze : G.IsFreezingSet (Sum.inl ⁻¹' B') :=
      isFreezingSet_preimage_inl_of_isFreezingSet_digitalSuspension hfreeze
    have hA'sub : Sum.inl ⁻¹' B' ⊂ A := by
      refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · rcases hB'.1 hx with ⟨y, hy, hyx⟩ | h | h
        · exact Sum.inl.inj hyx ▸ hy
        · exact False.elim (Sum.inl_ne_inr h)
        · exact False.elim (Sum.inl_ne_inr h)
      · obtain ⟨z, hzB, hzB'⟩ := Set.exists_of_ssubset hB'
        have hpoles := poles_subset_of_isFreezingSet_digitalSuspension hfreeze
        rcases hzB with ⟨x, hxA, rfl⟩ | rfl | rfl
        · exact hzB' (hsub hxA)
        · exact hzB' (hpoles (Or.inl rfl))
        · exact hzB' (hpoles (Or.inr rfl))
    exact hAmin (Sum.inl ⁻¹' B') hA'sub hA'freeze

/-- For every minimal freezing set `B` of `digitalSuspension G`, its base slice `Sum.inl ⁻¹' B`
is a minimal freezing set of `G`. -/
theorem isMinimalFreezingSet_preimage_inl_of_isMinimalFreezingSet_digitalSuspension
    {G : SimpleGraph V} {B : Set (V ⊕ Bool)}
    (hB : (digitalSuspension G).IsMinimalFreezingSet B) :
    G.IsMinimalFreezingSet (Sum.inl ⁻¹' B) := by
  have hBeq := eq_image_union_poles_of_isFreezingSet_digitalSuspension hB.1
  rw [← isMinimalFreezingSet_digitalSuspension_iff, ← hBeq]
  exact hB

end FreezingConesAndSuspensions

/-! ### 4. Cold Sets and `(1, 1)`-Limiting Sets for Digital Cones and Suspensions -/

section ColdAndLimitingConesAndSuspensions

private lemma edist_digitalCone_inr_le_one (G : SimpleGraph V) (p : PUnit) (z : V ⊕ PUnit) :
    (digitalCone G).edist (.inr p) z ≤ 1 := by
  rcases z with v | q
  · exact (edist_eq_one_iff_adj.mpr ((digitalCone_adj_inr_inl G p v).mpr trivial)).le
  · rw [Subsingleton.elim q p]
    simp

private lemma digitalCone_base_restrict_continuous {G : SimpleGraph V}
    {f : V ⊕ PUnit → V ⊕ PUnit}
    (hf : (digitalCone G).DigitalContinuous (digitalCone G) f)
    (hmap : Set.MapsTo f (Set.range Sum.inl) (Set.range Sum.inl)) :
    ∃ f₀ : V → V, (∀ x : V, f (.inl x) = .inl (f₀ x)) ∧ G.DigitalContinuous G f₀ := by
  classical
  have hex : ∀ x : V, ∃ y : V, f (.inl x) = .inl y := fun x ↦ by
    obtain ⟨y, hy⟩ := hmap ⟨x, rfl⟩
    exact ⟨y, hy.symm⟩
  let f₀ : V → V := fun x ↦ Classical.choose (hex x)
  have hf₀_eq : ∀ x : V, f (.inl x) = .inl (f₀ x) := fun x ↦ Classical.choose_spec (hex x)
  refine ⟨f₀, hf₀_eq, ?_⟩
  rw [digitalContinuous_iff]
  intro u v huv
  rcases (digitalContinuous_iff.mp hf) (x := .inl u) (y := .inl v) huv with heq | hadj'
  · rw [hf₀_eq u, hf₀_eq v] at heq
    exact Or.inl (Sum.inl.inj heq)
  · rw [hf₀_eq u, hf₀_eq v] at hadj'
    exact Or.inr hadj'

private lemma isOneMap_digitalCone_of_base_le_one {G : SimpleGraph V}
    {f : V ⊕ PUnit → V ⊕ PUnit} {f₀ : V → V}
    (hf₀_eq : ∀ x : V, f (.inl x) = .inl (f₀ x))
    (hbound : ∀ x : V, G.edist x (f₀ x) ≤ (1 : ℕ)) :
    ∀ z : V ⊕ PUnit, (digitalCone G).edist z (f z) ≤ 1 := by
  intro z
  rcases z with x | p
  · have hx := hbound x
    rw [Nat.cast_one, edist_le_one_iff_adj_or_eq] at hx
    rw [hf₀_eq x, edist_le_one_iff_adj_or_eq, digitalCone_adj_inl_inl, Sum.inl.injEq]
    exact hx
  · exact edist_digitalCone_inr_le_one G p (f (.inr p))

/-- Proposition 3.9 (cold-set half): if `Y` is a `1`-cold set for `G`, and `f` is a
`(digitalCone G)`-continuous self-map mapping `Set.range Sum.inl` into itself and fixing
`Sum.inl '' Y` pointwise, then `f` is a `1`-map on `digitalCone G`. -/
theorem isOneMap_digitalCone_of_isSColdSet {G : SimpleGraph V} {Y : Set V}
    (hY : G.IsSColdSet Y 1) {f : V ⊕ PUnit → V ⊕ PUnit}
    (hf : (digitalCone G).DigitalContinuous (digitalCone G) f)
    (hmap : Set.MapsTo f (Set.range Sum.inl) (Set.range Sum.inl))
    (hfix : ∀ y ∈ Y, f (.inl y) = .inl y) :
    ∀ z : V ⊕ PUnit, (digitalCone G).edist z (f z) ≤ 1 := by
  obtain ⟨f₀, hf₀_eq, hf₀⟩ := digitalCone_base_restrict_continuous hf hmap
  have hfix₀ : ∀ y ∈ Y, f₀ y = y := fun y hy ↦ by
    have hfy := hfix y hy
    rw [hf₀_eq y] at hfy
    exact Sum.inl.inj hfy
  exact isOneMap_digitalCone_of_base_le_one hf₀_eq ((isSColdSet_iff.mp hY) f₀ hf₀ hfix₀)

/-- Proposition 3.9 (`(1, 1)`-limiting half): if `Y` is a `(1, 1)`-limiting set for `G`, and `f`
is a `(digitalCone G)`-continuous self-map mapping `Set.range Sum.inl` into itself such that `f`
moves `Sum.inl '' Y` by extended distance at most `1`, then `f` is a `1`-map on `digitalCone G`.
-/
theorem isOneMap_digitalCone_of_isLimitingSet {G : SimpleGraph V} {Y : Set V}
    (hY : G.IsLimitingSet Y 1 1) {f : V ⊕ PUnit → V ⊕ PUnit}
    (hf : (digitalCone G).DigitalContinuous (digitalCone G) f)
    (hmap : Set.MapsTo f (Set.range Sum.inl) (Set.range Sum.inl))
    (hY1 : ∀ y ∈ Y, (digitalCone G).edist (.inl y) (f (.inl y)) ≤ 1) :
    ∀ z : V ⊕ PUnit, (digitalCone G).edist z (f z) ≤ 1 := by
  obtain ⟨f₀, hf₀_eq, hf₀⟩ := digitalCone_base_restrict_continuous hf hmap
  have hY₀ : ∀ y ∈ Y, G.edist y (f₀ y) ≤ (1 : ℕ) := fun y hy ↦ by
    have h1 := hY1 y hy
    rw [hf₀_eq y, edist_le_one_iff_adj_or_eq, digitalCone_adj_inl_inl, Sum.inl.injEq] at h1
    rw [Nat.cast_one, edist_le_one_iff_adj_or_eq]
    exact h1
  exact isOneMap_digitalCone_of_base_le_one hf₀_eq ((isLimitingSet_iff.mp hY) f₀ hf₀ hY₀)

/-- For every graph `G`, removing the cone apex `.inr PUnit.unit` from a `1`-cold set of
`digitalCone G` yields a `1`-cold set. -/
theorem isSColdSet_erase_apex_of_isSColdSet_digitalCone {G : SimpleGraph V}
    {A : Set (V ⊕ PUnit)} (hA : (digitalCone G).IsSColdSet A 1) :
    (digitalCone G).IsSColdSet (A \ {.inr PUnit.unit}) 1 := by
  rw [isSColdSet_iff] at hA ⊢
  intro f hf hfix
  let g : V ⊕ PUnit → V ⊕ PUnit := fun z ↦ match z with
    | .inl v => f (.inl v)
    | .inr p => .inr p
  have hg : (digitalCone G).DigitalContinuous (digitalCone G) g := by
    rw [digitalContinuous_iff]
    intro u v huv
    rcases u with x | p <;> rcases v with y | q
    · exact (digitalContinuous_iff.mp hf) huv
    · rcases hfx : f (.inl x) with w | r
      · exact Or.inr (by simp [g, hfx])
      · exact Or.inl (by simp [g, hfx, Subsingleton.elim r q])
    · rcases hfy : f (.inl y) with w | r
      · exact Or.inr (by simp [g, hfy])
      · exact Or.inl (by simp [g, hfy, Subsingleton.elim p r])
    · exact False.elim ((digitalCone_adj_inr_inr G p q).mp huv)
  have hfixg : ∀ z ∈ A, g z = z := fun z hz ↦ by
    rcases z with v | p
    · exact hfix (.inl v) ⟨hz, Sum.inl_ne_inr⟩
    · rfl
  have hbound := hA g hg hfixg
  intro z
  rcases z with v | p
  · exact hbound (.inl v)
  · exact edist_digitalCone_inr_le_one G p (f (.inr p))

/-- For every graph `G`, the cone apex `.inr PUnit.unit` does not belong to any minimal `1`-cold
set of `digitalCone G`. -/
theorem not_apex_mem_of_isMinimalSColdSet_digitalCone {G : SimpleGraph V}
    {A : Set (V ⊕ PUnit)} (hA : (digitalCone G).IsMinimalSColdSet A 1) :
    .inr PUnit.unit ∉ A := by
  intro hmem
  exact (isMinimalSColdSet_iff.mp hA).2 (A \ {.inr PUnit.unit})
    (Set.sdiff_singleton_ssubset.mpr hmem)
    (isSColdSet_erase_apex_of_isSColdSet_digitalCone (isMinimalSColdSet_iff.mp hA).1)

/-- For every graph `G`, removing the cone apex `.inr PUnit.unit` from a `(1, 1)`-limiting set
of `digitalCone G` yields a `(1, 1)`-limiting set. -/
theorem isLimitingSet_erase_apex_of_isLimitingSet_digitalCone_one {G : SimpleGraph V}
    {A : Set (V ⊕ PUnit)} (hA : (digitalCone G).IsLimitingSet A 1 1) :
    (digitalCone G).IsLimitingSet (A \ {.inr PUnit.unit}) 1 1 := by
  rw [isLimitingSet_iff] at hA ⊢
  intro f hf hbound
  refine hA f hf fun z hz ↦ ?_
  by_cases hzap : z = .inr PUnit.unit
  · subst hzap
    exact edist_digitalCone_inr_le_one G PUnit.unit (f (.inr PUnit.unit))
  · exact hbound z ⟨hz, hzap⟩

/-- For every graph `G`, the cone apex `.inr PUnit.unit` does not belong to any minimal
`(1, 1)`-limiting set of `digitalCone G`. -/
theorem not_apex_mem_of_isMinimalLimitingSet_digitalCone_one {G : SimpleGraph V}
    {A : Set (V ⊕ PUnit)} (hA : (digitalCone G).IsMinimalLimitingSet A 1 1) :
    .inr PUnit.unit ∉ A := by
  intro hmem
  exact (isMinimalLimitingSet_iff.mp hA).2 (A \ {.inr PUnit.unit})
    (Set.sdiff_singleton_ssubset.mpr hmem)
    (isLimitingSet_erase_apex_of_isLimitingSet_digitalCone_one (isMinimalLimitingSet_iff.mp hA).1)

/-- For every graph `G`, every `m : ℕ`, and every `n ≤ 1`, every `(m, n)`-limiting set `A` of
`digitalSuspension G` contains both poles `.inr true` and `.inr false`. -/
theorem poles_subset_of_isLimitingSet_digitalSuspension_of_le_one {G : SimpleGraph V}
    {A : Set (V ⊕ Bool)} {m n : ℕ} (hn : n ≤ 1)
    (hA : (digitalSuspension G).IsLimitingSet A m n) :
    ({.inr true, .inr false} : Set (V ⊕ Bool)) ⊆ A := by
  rintro z (rfl | rfl)
  · exact pole_mem_of_isLimitingSet_digitalSuspension_of_le_one hn hA true
  · exact pole_mem_of_isLimitingSet_digitalSuspension_of_le_one hn hA false

/-- For every graph `G`, every `(1, 1)`-limiting set `A` of `digitalSuspension G` contains both
poles `.inr true` and `.inr false`. -/
theorem poles_subset_of_isLimitingSet_digitalSuspension_one {G : SimpleGraph V}
    {A : Set (V ⊕ Bool)} (hA : (digitalSuspension G).IsLimitingSet A 1 1) :
    ({.inr true, .inr false} : Set (V ⊕ Bool)) ⊆ A :=
  poles_subset_of_isLimitingSet_digitalSuspension_of_le_one le_rfl hA

/-- For every graph `G`, both `.inr true` and `.inr false` belong to every `(1, 1)`-limiting set
of `digitalSuspension G`. -/
theorem poles_mem_of_isLimitingSet_digitalSuspension_one {G : SimpleGraph V}
    {A : Set (V ⊕ Bool)} (hA : (digitalSuspension G).IsLimitingSet A 1 1) :
    .inr true ∈ A ∧ .inr false ∈ A :=
  let h := poles_subset_of_isLimitingSet_digitalSuspension_one hA
  ⟨h (Or.inl rfl), h (Or.inr rfl)⟩

end ColdAndLimitingConesAndSuspensions

/-! ### 5. Standing-Hypothesis Non-Vacuity Witness -/

section JointWitnesses

private lemma connected_pathGraph_four : (pathGraph 4).Connected :=
  { preconnected := (isDigitalConnected_iff_preconnected (pathGraph 4)).mp
      isDigitalConnected_pathGraph_four }

private lemma pathGraph_four_digitalNeighborhood_one_ne_univ :
    ∀ x : Fin 4, (pathGraph 4).digitalNeighborhood x 1 ≠ Set.univ := by
  rw [forall_digitalNeighborhood_one_ne_univ_iff]
  intro x
  fin_cases x
  · exact ⟨3, by decide, by rw [pathGraph_adj]; decide⟩
  · exact ⟨3, by decide, by rw [pathGraph_adj]; decide⟩
  · exact ⟨0, by decide, by rw [pathGraph_adj]; decide⟩
  · exact ⟨0, by decide, by rw [pathGraph_adj]; decide⟩

private lemma isMinimalFreezingSet_pathGraph_four_endpoints :
    (pathGraph 4).IsMinimalFreezingSet ({0, 3} : Set (Fin 4)) := by
  refine (isMinimalFreezingSet_iff).mpr ⟨?_, fun A' hA' hfreeze ↦ ?_⟩
  · rw [isFreezingSet_iff]
    intro f hf hfix
    have h0 : f 0 = 0 := hfix 0 (Or.inl rfl)
    have h3 : f 3 = 3 := hfix 3 (Or.inr rfl)
    have h01 : (pathGraph 4).Adj 0 1 := by rw [pathGraph_adj]; left; rfl
    have h12 : (pathGraph 4).Adj 1 2 := by rw [pathGraph_adj]; left; rfl
    have h23 : (pathGraph 4).Adj 2 3 := by rw [pathGraph_adj]; left; rfl
    have hcont01 := (digitalContinuous_iff.mp hf) h01
    have hcont12 := (digitalContinuous_iff.mp hf) h12
    have hcont23 := (digitalContinuous_iff.mp hf) h23
    rw [h0] at hcont01
    rw [h3] at hcont23
    have hf1 : f 1 = 1 := by
      rcases hv1 : f 1 with v1
      rcases hv2 : f 2 with v2
      rw [hv1] at hcont01 hcont12
      rw [hv2] at hcont12 hcont23
      fin_cases v1 <;> fin_cases v2 <;> simp_all [pathGraph_adj]
    have hf2 : f 2 = 2 := by
      rcases hv2 : f 2 with v2
      rw [hf1, hv2] at hcont12
      rw [hv2] at hcont23
      fin_cases v2 <;> simp_all [pathGraph_adj]
    funext x
    fin_cases x
    · exact h0
    · exact hf1
    · exact hf2
    · exact h3
  · obtain ⟨c, hc_mem, hc_nmem⟩ := Set.exists_of_ssubset hA'
    rcases hc_mem with rfl | rfl
    · have hid := (isFreezingSet_iff.mp hfreeze) (fun _ ↦ 3)
        (digitalContinuous_const _ _ 3) fun x hx ↦ by
        rcases hA'.1 hx with rfl | rfl
        · exact False.elim (hc_nmem hx)
        · rfl
      have h0 := congrFun hid 0
      revert h0; decide
    · have hid := (isFreezingSet_iff.mp hfreeze) (fun _ ↦ 0)
        (digitalContinuous_const _ _ 0) fun x hx ↦ by
        rcases hA'.1 hx with rfl | rfl
        · rfl
        · exact False.elim (hc_nmem hx)
      have h3 := congrFun hid 3
      revert h3; decide

/-- Standing-hypothesis non-vacuity sanity check on `pathGraph 4`: `pathGraph 4` is connected,
every vertex has a non-universal unit digital neighborhood, `Set.range Sum.inl` is a minimal
freezing set of `digitalCone (pathGraph 4)`, `Sum.inl '' {0, 3} ∪ {.inr true, .inr false}` is a
minimal freezing set (and `1`-cold set containing both poles) of `digitalSuspension (pathGraph 4)`,
and `{0, 3}` is a `1`-cold set of `pathGraph 4` satisfying the Proposition 3.9 `1`-map conclusion on
`digitalCone (pathGraph 4)`. -/
theorem joint_section3_witness_pathGraph_four :
    (pathGraph 4).Connected ∧
      (∀ x : Fin 4, (pathGraph 4).digitalNeighborhood x 1 ≠ Set.univ) ∧
      (digitalCone (pathGraph 4)).IsMinimalFreezingSet (Set.range Sum.inl) ∧
      (digitalSuspension (pathGraph 4)).IsMinimalFreezingSet
        (Sum.inl '' ({0, 3} : Set (Fin 4)) ∪ {.inr true, .inr false}) ∧
      (pathGraph 4).IsSColdSet ({0, 3} : Set (Fin 4)) 1 ∧
      (digitalSuspension (pathGraph 4)).IsSColdSet
        (Sum.inl '' ({0, 3} : Set (Fin 4)) ∪ {.inr true, .inr false}) 1 ∧
      (∀ f : Fin 4 ⊕ PUnit → Fin 4 ⊕ PUnit,
        (digitalCone (pathGraph 4)).DigitalContinuous (digitalCone (pathGraph 4)) f →
        Set.MapsTo f (Set.range Sum.inl) (Set.range Sum.inl) →
        (∀ y ∈ ({0, 3} : Set (Fin 4)), f (.inl y) = .inl y) →
        ∀ z : Fin 4 ⊕ PUnit, (digitalCone (pathGraph 4)).edist z (f z) ≤ 1) ∧
      ({.inr true, .inr false} : Set (Fin 4 ⊕ Bool)) ⊆
        Sum.inl '' ({0, 3} : Set (Fin 4)) ∪ {.inr true, .inr false} := by
  have hcone_min := isMinimalFreezingSet_digitalCone_range_inl
    pathGraph_four_digitalNeighborhood_one_ne_univ
  have hsusp_min := (isMinimalFreezingSet_digitalSuspension_iff ({0, 3} : Set (Fin 4))).mpr
    isMinimalFreezingSet_pathGraph_four_endpoints
  have hpath_cold : (pathGraph 4).IsSColdSet ({0, 3} : Set (Fin 4)) 1 := by
    rw [isSColdSet_iff_isLimitingSet_zero]
    exact (isFreezingSet_iff_isLimitingSet_zero.mp
      isMinimalFreezingSet_pathGraph_four_endpoints.1).mono_params le_rfl zero_le_one
  have hsusp_cold : (digitalSuspension (pathGraph 4)).IsSColdSet
      (Sum.inl '' ({0, 3} : Set (Fin 4)) ∪ {.inr true, .inr false}) 1 := by
    rw [isSColdSet_iff_isLimitingSet_zero]
    exact (isFreezingSet_iff_isLimitingSet_zero.mp hsusp_min.1).mono_params le_rfl zero_le_one
  exact ⟨connected_pathGraph_four, pathGraph_four_digitalNeighborhood_one_ne_univ,
    hcone_min, hsusp_min, hpath_cold, hsusp_cold,
    fun f hf hmap hfix ↦ isOneMap_digitalCone_of_isSColdSet hpath_cold hf hmap hfix,
    poles_subset_of_isSColdSet_digitalSuspension le_rfl hsusp_cold⟩

end JointWitnesses

end Papers.arxiv_2304_07365
