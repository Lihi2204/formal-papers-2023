module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16088.GrowthRate

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Long-Range First-Passage Percolation on the Torus: Typical Distance Lower Bound

This module formalizes Section 3.1 (`sec-typical`) of Remco van der Hofstad and Bas Lodewijks,
*Long-range first-passage percolation on the torus*, `arXiv:2311.16088`,
in Lean 4 under standard Lean axioms:

1. **Deterministic midpoint path decomposition**:
   `exists_ball_witness_of_transmissionTime_le_two_mul` and its disjoint dichotomy form repairing
   the discrete-edge midpoint crossing in `eq:firstbound`, together with an explicit two-vertex
   counterexample `discrete_midpoint_ball_intersection_counterexample` showing `X_{u,v} ≤ 2t` need
   not entail `B_u(t) ∩ B_v(t) ≠ ∅`.
2. **Three-way edge-partition probability bound**: `prob_transmissionTime_le_two_mul_le`, by
   factoring out the exterior ball `subsetTransmissionTime` over `edgeRem` via
   `threeWayEdgeConfigEquiv` and bounding the conditional cut-edge exceedance probability.
3. **Translation invariance and averaged subset bound**: `expected_card_fppBall_eq_zero`,
   `sum_prob_transmissionTime_le_eq_expected_card_fppBall`, and
   `avg_prob_transmissionTime_le_two_mul_le` (shared with the flooding-time lower bound for subsets
   `A` of size `⌊n^{1 - ε}⌋`).
4. **Asymptotic lower-tail limits for typical distances**:
   `tendsto_prob_typical_distance_fixed_le_one_sub` and `tendsto_prob_typical_distance_le_one_sub`.

## Main declarations

* `Papers.«arxiv-2311.16088».exists_ball_witness_of_transmissionTime_le_two_mul`
* `Papers.«arxiv-2311.16088».discrete_midpoint_ball_intersection_counterexample`
* `Papers.«arxiv-2311.16088».prob_transmissionTime_le_two_mul_le`
* `Papers.«arxiv-2311.16088».expected_card_fppBall_eq_zero`,
  `Papers.«arxiv-2311.16088».sum_prob_transmissionTime_le_eq_expected_card_fppBall`,
  `Papers.«arxiv-2311.16088».avg_prob_transmissionTime_le_two_mul_le`
* `Papers.«arxiv-2311.16088».tendsto_prob_typical_distance_fixed_le_one_sub`,
  `Papers.«arxiv-2311.16088».tendsto_prob_typical_distance_le_one_sub`

## Source correspondence

* Section 3.1 (`sec-typical`, `eq:firstbound`–`eq:expballsize`):
  `exists_ball_witness_of_transmissionTime_le_two_mul`, `prob_transmissionTime_le_two_mul_le`,
  `avg_prob_transmissionTime_le_two_mul_le`, `tendsto_prob_typical_distance_fixed_le_one_sub`, and
  `tendsto_prob_typical_distance_le_one_sub`.
* Theorem `thrm:fpp` (`typical`, lower bound): `tendsto_prob_typical_distance_le_one_sub`.

## Formalization notes

* Section 3.1 (`sec-typical`, `eq:firstbound` in `arXiv:2311.16088`): on a discrete graph,
  `X_{u,v} ≤ 2t` does not imply `B_u(t) ∩ B_v(t) ≠ ∅` when a single edge has weight in `(t, 2t]`;
  `discrete_midpoint_ball_intersection_counterexample` exhibits this on `DiscreteTorus 1 2`, and
  `exists_ball_witness_of_transmissionTime_le_two_mul` supplies the exact discrete replacement via a
  straddling cut edge `(w, y)` with `w ∈ B_u(t)`, `y ∉ B_u(t)`, and `T_{w,y} ≤ 2t`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2311_16088

namespace Papers.arxiv_2311_16088

/-! ### 1. Deterministic Midpoint Path Decomposition -/

private noncomputable def walkWeight {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    {u v : DiscreteTorus d m} (w : (TorusGraph d m).Walk u v) : ℝ :=
  (w.darts.map fun δ ↦ edgeWeight p α E ⟨δ.edge, δ.edge_mem⟩).sum

@[simp]
private theorem walkWeight_nil {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u : DiscreteTorus d m) :
    walkWeight p α E (SimpleGraph.Walk.nil : (TorusGraph d m).Walk u u) = 0 := by
  simp [walkWeight]

private theorem walkWeight_cons {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    {u v w : DiscreteTorus d m} (h : (TorusGraph d m).Adj u v)
    (q : (TorusGraph d m).Walk v w) :
    walkWeight p α E (SimpleGraph.Walk.cons h q) =
      pairWeight p α E u v + walkWeight p α E q := by
  simp only [walkWeight, SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
  congr 1
  rw [pairWeight_of_ne p α E h.ne]
  congr 1
  exact Subtype.ext (mkTorusEdge_val h.ne).symm

private theorem walkWeight_nonneg {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) {u v : DiscreteTorus d m} (q : (TorusGraph d m).Walk u v) :
    0 ≤ walkWeight p α E q :=
  List.sum_nonneg fun _ hx ↦ by
    rcases List.mem_map.mp hx with ⟨_, -, rfl⟩
    exact edgeWeight_nonneg (hE _)

private theorem sublist_map_sum_le {α : Type*} {l₁ l₂ : List α} (h : List.Sublist l₁ l₂)
    {f : α → ℝ} (hf : ∀ x ∈ l₂, 0 ≤ f x) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | @cons _ _ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hf a List.mem_cons_self, ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)]
  | @cons_cons _ _ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)]

private theorem pathWeight_toPath_le_walkWeight {d m : ℕ} {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {u v : DiscreteTorus d m}
    (q : (TorusGraph d m).Walk u v) :
    pathWeight p α E q.toPath ≤ walkWeight p α E q := by
  rw [pathWeight_def]
  exact sublist_map_sum_le (SimpleGraph.Walk.darts_bypass_sublist_darts q)
    fun _ _ ↦ edgeWeight_nonneg (hE _)

private theorem walk_first_entry_into_finset {d m : ℕ} {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (S : Finset (DiscreteTorus d m))
    {a b : DiscreteTorus d m} (ha : a ∉ S) (hb : b ∈ S) (q : (TorusGraph d m).Walk a b) :
    ∃ (y w : DiscreteTorus d m) (q₁ : (TorusGraph d m).Walk a y) (q₂ : (TorusGraph d m).Walk w b),
      (TorusGraph d m).Adj y w ∧ y ∉ S ∧ w ∈ S ∧ (∀ z ∈ q₁.support, z ∉ S) ∧
        walkWeight p α E q = walkWeight p α E q₁ + pairWeight p α E y w + walkWeight p α E q₂ := by
  induction q with
  | nil => exact False.elim (ha hb)
  | @cons a c b hadj r ih =>
    by_cases hc : c ∈ S
    · refine ⟨a, c, SimpleGraph.Walk.nil, r, hadj, ha, hc, ?_, ?_⟩
      · intro z hz
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ ha
      · rw [walkWeight_cons, walkWeight_nil, zero_add]
    · obtain ⟨y, w, r₁, r₂, hyw, hy, hw, hr₁, hwt⟩ := ih hc hb
      refine ⟨y, w, SimpleGraph.Walk.cons hadj r₁, r₂, hyw, hy, hw, ?_, ?_⟩
      · intro z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun hza ↦ hza ▸ ha) (hr₁ z)
      · rw [walkWeight_cons, walkWeight_cons, hwt]
        ring

private theorem dichotomy_of_transmissionTime_le_two_mul {d m : ℕ} [NeZero m]
    {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e)
    {u v : DiscreteTorus d m} {t : ℝ} (ht : 0 ≤ t)
    (huv : transmissionTime p α E u v ≤ 2 * t) :
    v ∈ fppBall p α E u t ∨
      (v ∉ fppBall p α E u t ∧ ∃ w ∈ fppBall p α E u t, ∃ y ∈ Finset.univ \ fppBall p α E u t,
        pairWeight p α E w y ≤ 2 * t ∧
          subsetTransmissionTime p α E (Finset.univ \ fppBall p α E u t) v y ≤ t) := by
  by_cases hv : v ∈ fppBall p α E u t
  · exact Or.inl hv
  · refine Or.inr ⟨hv, ?_⟩
    obtain ⟨π, hπ_eq⟩ := exists_path_pathWeight_eq_transmissionTime p α E u v
    let q : (TorusGraph d m).Walk v u := π.reverse.1
    have hq_wt : walkWeight p α E q ≤ 2 * t := by
      have hwt : walkWeight p α E q = pathWeight p α E π.reverse := by
        rw [walkWeight, pathWeight_def]
      rw [hwt, pathWeight_reverse, hπ_eq]
      exact huv
    obtain ⟨y, w, q₁, q₂, hyw, hy, hw, hq₁_supp, hdecomp⟩ :=
      walk_first_entry_into_finset (p := p) (α := α) (E := E)
        (fppBall p α E u t) hv (self_mem_fppBall hE u ht) q
    refine ⟨w, hw, y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩, ?_, ?_⟩
    · have h1 := walkWeight_nonneg (p := p) (α := α) hE q₁
      have h2 := walkWeight_nonneg (p := p) (α := α) hE q₂
      rw [pairWeight_comm]
      linarith
    · have hq₁_sub : ∀ z ∈ q₁.toPath.1.support, z ∈ Finset.univ \ fppBall p α E u t :=
        fun z hz ↦ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ z, hq₁_supp z (SimpleGraph.Walk.support_toPath_subset_support q₁ hz)⟩
      have hsub_le : subsetTransmissionTime p α E (Finset.univ \ fppBall p α E u t) v y ≤
          walkWeight p α E q₁ :=
        (subsetTransmissionTime_le_pathWeight p α E _ hq₁_sub).trans
          (pathWeight_toPath_le_walkWeight hE q₁)
      have hy_gt : t < transmissionTime p α E u y :=
        not_le.mp fun hle ↦ hy (mem_fppBall.mpr hle)
      let q_tail : (TorusGraph d m).Walk y u := SimpleGraph.Walk.cons hyw q₂
      have htail_le : transmissionTime p α E u y ≤ pairWeight p α E y w + walkWeight p α E q₂ := by
        rw [transmissionTime_symm]
        exact (transmissionTime_le_pathWeight p α E q_tail.toPath).trans
          ((pathWeight_toPath_le_walkWeight hE q_tail).trans_eq (walkWeight_cons p α E hyw q₂))
      linarith

/-- Deterministic discrete midpoint path decomposition repairing `eq:firstbound`: if
`transmissionTime p α E u v ≤ 2 * t` (`0 ≤ E`, `0 ≤ t`), then either there is a witness
`w ∈ fppBall p α E u t` with `v ∈ insert w (fppBall p α E u t)ᶜ` and
`subsetTransmissionTime p α E (insert w (fppBall p α E u t)ᶜ) v w ≤ t`, or `v ∉ fppBall p α E u t`
and there is a straddling cut edge `(w, y)` with `w ∈ fppBall p α E u t`,
`y ∉ fppBall p α E u t`, `pairWeight p α E w y ≤ 2 * t`, and
`subsetTransmissionTime p α E (insert y (fppBall p α E u t)ᶜ) v y ≤ t`. -/
theorem exists_ball_witness_of_transmissionTime_le_two_mul {d m : ℕ} [NeZero m]
    {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e)
    {u v : DiscreteTorus d m} {t : ℝ} (ht : 0 ≤ t)
    (huv : transmissionTime p α E u v ≤ 2 * t) :
    (∃ w : DiscreteTorus d m, w ∈ fppBall p α E u t ∧
        v ∈ insert w (fppBall p α E u t)ᶜ ∧
        subsetTransmissionTime p α E (insert w (fppBall p α E u t)ᶜ) v w ≤ t) ∨
      (∃ (w y : DiscreteTorus d m), w ∈ fppBall p α E u t ∧ y ∉ fppBall p α E u t ∧
        v ∉ fppBall p α E u t ∧ pairWeight p α E w y ≤ 2 * t ∧
        subsetTransmissionTime p α E (insert y (fppBall p α E u t)ᶜ) v y ≤ t) := by
  classical
  rcases dichotomy_of_transmissionTime_le_two_mul hE ht huv with hv |
    ⟨hv, w, hw, y, hy, hwy, hsub⟩
  · refine Or.inl ⟨v, hv, Finset.mem_insert_self v _, ?_⟩
    rw [subsetTransmissionTime_self hE]
    exact ht
  · have hy_not : y ∉ fppBall p α E u t := (Finset.mem_sdiff.mp hy).2
    have hcomp : insert y (fppBall p α E u t)ᶜ = Finset.univ \ fppBall p α E u t := by
      rw [Finset.compl_eq_univ_sdiff]
      exact Finset.insert_eq_of_mem hy
    refine Or.inr ⟨w, y, hw, hy_not, hv, hwy, ?_⟩
    rwa [hcomp]

/-- Explicit two-vertex counterexample to the continuum midpoint crossing in `eq:firstbound`:
on `DiscreteTorus 1 2` with `p = 1`, `α = 0`, `t = 1`, and constant edge weights `3 / 2`, we have
`transmissionTime 1 0 E 0 v ≤ 2 * 1` for `v ≠ 0`, yet `fppBall 1 0 E 0 1` and
`fppBall 1 0 E v 1` are disjoint. -/
theorem discrete_midpoint_ball_intersection_counterexample :
    let E : TorusEdge 1 2 → ℝ := fun _ ↦ (3 : ℝ) / 2
    let v : DiscreteTorus 1 2 := fun _ ↦ (1 : ZMod 2)
    (∀ e, 0 ≤ E e) ∧ (0 : DiscreteTorus 1 2) ≠ v ∧
      transmissionTime 1 0 E 0 v ≤ 2 * (1 : ℝ) ∧
      Disjoint (fppBall 1 0 E 0 1) (fppBall 1 0 E v 1) := by
  intro E v
  have hE : ∀ e, 0 ≤ E e := fun _ ↦ by norm_num [E]
  have h0v : (0 : DiscreteTorus 1 2) ≠ v := by
    intro h
    have h0 := congr_fun h 0
    norm_num [v] at h0
  have h_le : transmissionTime 1 0 E 0 v ≤ 2 * (1 : ℝ) := by
    refine (transmissionTime_le_pairWeight 1 0 E 0 v).trans ?_
    rw [pairWeight_of_ne 1 0 E h0v, edgeWeight_def, Real.rpow_zero, one_mul]
    norm_num [E]
  have hgt_one : ∀ x y : DiscreteTorus 1 2, x ≠ y → 1 < transmissionTime 1 0 E x y := by
    intro x y hxy
    obtain ⟨π, hπ_eq⟩ := exists_path_pathWeight_eq_transmissionTime 1 0 E x y
    rw [← hπ_eq]
    cases hπ : π.1 with
    | nil => exact False.elim (hxy rfl)
    | @cons x z y hadj q =>
      have hsub : π = ⟨SimpleGraph.Walk.cons hadj q, by rw [← hπ]; exact π.2⟩ := by
        ext1; exact hπ
      have hq_path : q.IsPath :=
        (by rw [← hπ]; exact π.2 : (SimpleGraph.Walk.cons hadj q).IsPath).of_cons
      rw [hsub, pathWeight_cons, edgeWeight_def, Real.rpow_zero, one_mul]
      have hq_nn : 0 ≤ pathWeight 1 0 E ⟨q, hq_path⟩ := pathWeight_nonneg hE _
      change 1 < (3 : ℝ) / 2 + pathWeight 1 0 E ⟨q, hq_path⟩
      linarith
  refine ⟨hE, h0v, h_le, Finset.disjoint_left.mpr fun z hz0 hzv ↦ ?_⟩
  rw [mem_fppBall] at hz0 hzv
  by_cases hz : z = 0
  · subst hz
    linarith [hgt_one v 0 h0v.symm]
  · linarith [hgt_one 0 z (Ne.symm hz)]

/-! ### 2. Three-Way Edge Independence and Cut-Edge Probability Bound -/

private theorem expMeasure_real_Ioi_inter_Iic_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (expMeasure 1).real (Set.Ioi a ∩ Set.Iic b) ≤ b * (expMeasure 1).real (Set.Ioi a) := by
  by_cases hba : b ≤ a
  · have hempty : Set.Ioi a ∩ Set.Iic b = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦ by
        have h1 : a < x := Set.mem_Ioi.mp hx1
        have h2 : x ≤ b := Set.mem_Iic.mp hx2
        linarith
    rw [hempty, measureReal_empty]
    exact mul_nonneg hb measureReal_nonneg
  · have hab : a < b := lt_of_not_ge hba
    have hsplit : Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi hab.le
    have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi le_rfl
    have hmeas_sum : (expMeasure 1).real (Set.Ioi a) =
        (expMeasure 1).real (Set.Ioc a b) + (expMeasure 1).real (Set.Ioi b) := by
      rw [← hsplit, measureReal_union hdisj measurableSet_Ioi]
    have hIoi_a : (expMeasure 1).real (Set.Ioi a) = Real.exp (-a) := by
      rw [measureReal_def, TauCeti.Probability.measure_Ioi_expMeasure one_pos a, ite_eq_left ha,
        one_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    have hIoi_b : (expMeasure 1).real (Set.Ioi b) = Real.exp (-b) := by
      rw [measureReal_def, TauCeti.Probability.measure_Ioi_expMeasure one_pos b, ite_eq_left hb,
        one_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    have hIoc_eq : (expMeasure 1).real (Set.Ioi a ∩ Set.Iic b) =
        Real.exp (-a) - Real.exp (-b) := by
      change (expMeasure 1).real (Set.Ioc a b) = _
      linarith
    have hdiff : Real.exp (-a) - Real.exp (-b) =
        Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    have hexp_le : 1 - Real.exp (-(b - a)) ≤ b := by
      linarith [Real.add_one_le_exp (-(b - a))]
    rw [hIoc_eq, hdiff, hIoi_a]
    calc Real.exp (-a) * (1 - Real.exp (-(b - a)))
        ≤ Real.exp (-a) * b := mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)
      _ = b * Real.exp (-a) := mul_comm _ _

private theorem measurableSet_fppBall_eq {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : DiscreteTorus d m) (t : ℝ) (S : Finset (DiscreteTorus d m)) :
    MeasurableSet {E₀ : TorusEdge d m → ℝ | fppBall p α E₀ u t = S} := by
  have hset : {E₀ : TorusEdge d m → ℝ | fppBall p α E₀ u t = S} =
      (⋂ x ∈ S, {E₀ | transmissionTime p α E₀ u x ≤ t}) ∩
        (⋂ x ∈ Finset.univ \ S, {E₀ | ¬transmissionTime p α E₀ u x ≤ t}) := by
    ext E₀
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, ← mem_fppBall]
    rw [Finset.ext_iff]
    constructor
    · intro h
      exact ⟨fun x hx ↦ (h x).mpr hx, fun x hx hB ↦ hx ((h x).mp hB)⟩
    · rintro ⟨h1, h2⟩ x
      exact ⟨fun hB ↦ by_contra fun hx ↦ h2 x hx hB, fun hx ↦ h1 x hx⟩
  rw [hset]
  exact (MeasurableSet.biInter (Finset.countable_toSet S) fun x _ ↦
    measurableSet_le (measurable_transmissionTime p α u x) measurable_const).inter
    (MeasurableSet.biInter (Finset.countable_toSet (Finset.univ \ S)) fun x _ ↦
      (measurableSet_le (measurable_transmissionTime p α u x) measurable_const).compl)

private theorem measurableSet_pairWeight_le {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (w y : DiscreteTorus d m) (s : ℝ) :
    MeasurableSet {E₀ : TorusEdge d m → ℝ | pairWeight p α E₀ w y ≤ s} := by
  by_cases hwy : w = y
  · subst hwy
    simp only [pairWeight_self]
    exact measurableSet_setOfPred.mpr measurable_const
  · have hcont : Continuous (fun E₀ : TorusEdge d m → ℝ ↦ pairWeight p α E₀ w y) := by
      simp_rw [pairWeight_of_ne p α _ hwy, edgeWeight_def]
      exact continuous_const.mul (continuous_apply (mkTorusEdge hwy))
    exact measurableSet_le hcont.measurable measurable_const

private theorem edgeRem_of_endpoints_not_mem {d m : ℕ} [NeZero m] {S : Finset (DiscreteTorus d m)}
    {e : TorusEdge d m} (he : ∀ z ∈ e.1, z ∈ Finset.univ \ S) :
    edgeRem S Finset.univ e := by
  rw [edgeRem_iff]
  refine ⟨?_, ?_⟩
  · rw [edgeInS_iff]
    intro hin
    rcases e with ⟨s, _⟩
    induction s using Sym2.ind with | _ a b =>
    exact (Finset.mem_sdiff.mp (he a (Sym2.mem_mk_left a b))).2 (hin a (Sym2.mem_mk_left a b))
  · rw [edgeCross_iff]
    rintro ⟨x, hxS, _, _, hxy⟩
    exact (Finset.mem_sdiff.mp (he x (hxy ▸ Sym2.mem_mk_left x _))).2 hxS

private theorem measureReal_fppBall_inter_cut_inter_ext_le {d m : ℕ} [NeZero m]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ) {S : Finset (DiscreteTorus d m)}
    {u v w y : DiscreteTorus d m} (hu : u ∈ S) (hv : v ∉ S) (hw : w ∈ S)
    (hy : y ∈ Finset.univ \ S) {t : ℝ} (ht : 0 ≤ t) :
    (edgeSpaceMeasure d m).real
        {E₀ | fppBall p α E₀ u t = S ∧ pairWeight p α E₀ w y ≤ 2 * t ∧
          subsetTransmissionTime p α E₀ (Finset.univ \ S) v y ≤ t} ≤
      (2 * t * torusNorm p (w - y) ^ (-α)) *
        (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} *
        (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t} := by
  classical
  let μin := Measure.pi fun _ : {e : TorusEdge d m // edgeInS S e} ↦ expMeasure 1
  let μcut := Measure.pi fun _ : ↥(S ×ˢ (Finset.univ \ S)) ↦ expMeasure 1
  let μrem := Measure.pi fun _ : {e : TorusEdge d m // edgeRem S Finset.univ e} ↦ expMeasure 1
  let _ : IsProbabilityMeasure μin := inferInstance
  let _ : IsProbabilityMeasure μcut := inferInstance
  let _ : IsProbabilityMeasure μrem := inferInstance
  let E_of_in : ({e : TorusEdge d m // edgeInS S e} → ℝ) → TorusEdge d m → ℝ :=
    fun f₁ e ↦ if h : edgeInS S e then f₁ ⟨e, h⟩ else 0
  let E_of_rem : ({e : TorusEdge d m // edgeRem S Finset.univ e} → ℝ) → TorusEdge d m → ℝ :=
    fun f₃ e ↦ if h : edgeRem S Finset.univ e then f₃ ⟨e, h⟩ else 0
  let r : ↥(S ×ˢ (Finset.univ \ S)) → ℝ := fun xz ↦
    edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ (-α)
  let c : ({e : TorusEdge d m // edgeInS S e} → ℝ) → ↥(S ×ˢ (Finset.univ \ S)) → ℝ :=
    fun f₁ xz ↦ t - subsetTransmissionTime p α (E_of_in f₁) S u xz.1.1
  let xy₀ : ↥(S ×ˢ (Finset.univ \ S)) := ⟨(w, y), Finset.mem_product.mpr ⟨hw, hy⟩⟩
  let b : ℝ := 2 * t * torusNorm p (w - y) ^ (-α)
  have hb_nn : 0 ≤ b := mul_nonneg (by positivity) (Real.rpow_nonneg (torusNorm_nonneg hp _) _)
  have hr_pos : ∀ xz, 0 < r xz := fun xz ↦ by
    have hne : xz.1.1 ≠ xz.1.2 := fun heq ↦
      (Finset.mem_sdiff.mp (Finset.mem_product.mp xz.2).2).2
        (heq ▸ (Finset.mem_product.mp xz.2).1)
    dsimp [r]
    refine Real.rpow_pos_of_pos ?_ (-α)
    rw [edgeNorm_def, cutPairOfEdge_val]
    simpa [Sym2.lift_mk] using torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hne)
  have hb_eq : b = 2 * t * r xy₀ := by
    dsimp [b, r, xy₀]
    rw [edgeNorm_def, cutPairOfEdge_val]
    simp
  have hmeas_E_in : Measurable E_of_in :=
    measurable_pi_iff.mpr fun e ↦ by
      dsimp [E_of_in]; split_ifs with h
      · exact measurable_pi_apply (⟨e, h⟩ : {e : TorusEdge d m // edgeInS S e})
      · exact measurable_const
  have hmeas_E_rem : Measurable E_of_rem :=
    measurable_pi_iff.mpr fun e ↦ by
      dsimp [E_of_rem]; split_ifs with h
      · exact measurable_pi_apply (⟨e, h⟩ : {e : TorusEdge d m // edgeRem S Finset.univ e})
      · exact measurable_const
  have hc_meas : ∀ xz, Measurable (fun f₁ ↦ c f₁ xz) := fun xz ↦
    measurable_const.sub ((continuous_subsetTransmissionTime p α S u xz.1.1).measurable.comp
      hmeas_E_in)
  let Q_ball : Set (({e : TorusEdge d m // edgeInS S e} → ℝ) × (↥(S ×ˢ (Finset.univ \ S)) → ℝ)) :=
    {q | (∀ x ∈ S, subsetTransmissionTime p α (E_of_in q.1) S u x ≤ t) ∧
      ∀ xz : ↥(S ×ˢ (Finset.univ \ S)), r xz * c q.1 xz < q.2 xz}
  let Q_inter : Set (({e : TorusEdge d m // edgeInS S e} → ℝ) × (↥(S ×ˢ (Finset.univ \ S)) → ℝ)) :=
    {q | q ∈ Q_ball ∧ q.2 xy₀ ≤ b}
  let R_set : Set ({e : TorusEdge d m // edgeRem S Finset.univ e} → ℝ) :=
    {f₃ | subsetTransmissionTime p α (E_of_rem f₃) (Finset.univ \ S) v y ≤ t}
  have hQ_ball_meas : MeasurableSet Q_ball := by
    have heq : Q_ball =
        ((⋂ x ∈ S, {q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
            (↥(S ×ˢ (Finset.univ \ S)) → ℝ) |
            subsetTransmissionTime p α (E_of_in q.1) S u x ≤ t})) ∩
          (⋂ xz : ↥(S ×ˢ (Finset.univ \ S)), {q | r xz * c q.1 xz < q.2 xz}) := by
      ext q; simp [Q_ball]
    rw [heq]
    refine (MeasurableSet.biInter (Finset.countable_toSet S) fun x _ ↦ ?_).inter
      (MeasurableSet.iInter fun xz ↦ ?_)
    · exact measurableSet_le ((continuous_subsetTransmissionTime p α S u x).measurable.comp
        (hmeas_E_in.comp measurable_fst)) measurable_const
    · exact measurableSet_lt (measurable_const.mul ((hc_meas xz).comp measurable_fst))
        ((measurable_pi_apply xz : Measurable fun w : ↥(S ×ˢ (Finset.univ \ S)) → ℝ ↦
          w xz).comp measurable_snd)
  have hQ_inter_meas : MeasurableSet Q_inter :=
    hQ_ball_meas.inter (measurableSet_le
      ((measurable_pi_apply xy₀ : Measurable fun w : ↥(S ×ˢ (Finset.univ \ S)) → ℝ ↦
        w xy₀).comp measurable_snd) measurable_const)
  have hR_meas : MeasurableSet R_set :=
    measurableSet_le ((continuous_subsetTransmissionTime p α (Finset.univ \ S) v y).measurable.comp
      hmeas_E_rem) measurable_const
  let mp := measurePreserving_threeWayEdgeConfigEquiv S Finset.univ
  have hae_nonneg : ∀ᵐ z ∂((μin.prod μcut).prod μrem),
      (∀ e, 0 ≤ z.1.1 e) ∧ (∀ xz, 0 ≤ z.1.2 xz) ∧ (∀ e, 0 ≤ z.2 e) := by
    refine (mp.symm.quasiMeasurePreserving.ae ae_edgeSpaceMeasure_pos).mono fun z hz ↦ ?_
    have hE_nn : ∀ e : TorusEdge d m, 0 ≤ (threeWayEdgeConfigEquiv S Finset.univ).symm z e :=
      fun e ↦ (hz e).le
    refine ⟨fun e ↦ ?_, fun xz ↦ ?_, fun e ↦ ?_⟩
    · have h1 := threeWayEdgeConfigEquiv_apply_left_left S Finset.univ
        ((threeWayEdgeConfigEquiv S Finset.univ).symm z) e
      rw [MeasurableEquiv.apply_symm_apply] at h1
      exact le_trans (hE_nn e.1) (le_of_eq h1.symm)
    · have h2 := threeWayEdgeConfigEquiv_apply_left_right S Finset.univ
        ((threeWayEdgeConfigEquiv S Finset.univ).symm z) xz
      rw [MeasurableEquiv.apply_symm_apply] at h2
      exact le_trans (hE_nn (cutPairOfEdge S Finset.univ xz)) (le_of_eq h2.symm)
    · have h3 := threeWayEdgeConfigEquiv_apply_right S Finset.univ
        ((threeWayEdgeConfigEquiv S Finset.univ).symm z) e
      rw [MeasurableEquiv.apply_symm_apply] at h3
      exact le_trans (hE_nn e.1) (le_of_eq h3.symm)
  have hcongr_in : ∀ f₁ f₂ f₃ e, (∀ z ∈ e.1, z ∈ S) →
      (threeWayEdgeConfigEquiv S Finset.univ).symm ((f₁, f₂), f₃) e = E_of_in f₁ e := by
    intro f₁ f₂ f₃ e he
    have h1 : edgeInS S e := edgeInS_iff.mpr he
    have he1 := threeWayEdgeConfigEquiv_apply_left_left S Finset.univ
      ((threeWayEdgeConfigEquiv S Finset.univ).symm ((f₁, f₂), f₃)) ⟨e, h1⟩
    rw [MeasurableEquiv.apply_symm_apply] at he1
    simp [E_of_in, h1, ← he1]
  have hcongr_rem : ∀ f₁ f₂ f₃ e, (∀ z ∈ e.1, z ∈ Finset.univ \ S) →
      (threeWayEdgeConfigEquiv S Finset.univ).symm ((f₁, f₂), f₃) e = E_of_rem f₃ e := by
    intro f₁ f₂ f₃ e he
    have h3 : edgeRem S Finset.univ e := edgeRem_of_endpoints_not_mem he
    have he3 := threeWayEdgeConfigEquiv_apply_right S Finset.univ
      ((threeWayEdgeConfigEquiv S Finset.univ).symm ((f₁, f₂), f₃)) ⟨e, h3⟩
    rw [MeasurableEquiv.apply_symm_apply] at he3
    simp [E_of_rem, h3, ← he3]
  have hball_iff_ae : ∀ (f₁ : {e : TorusEdge d m // edgeInS S e} → ℝ)
      (f₂ : ↥(S ×ˢ (Finset.univ \ S)) → ℝ)
      (f₃ : {e : TorusEdge d m // edgeRem S Finset.univ e} → ℝ),
      (∀ e, 0 ≤ f₁ e) → (∀ xz, 0 ≤ f₂ xz) → (∀ e, 0 ≤ f₃ e) →
      (fppBall p α ((threeWayEdgeConfigEquiv S Finset.univ).symm ((f₁, f₂), f₃)) u t = S ↔
        ((f₁, f₂) ∈ Q_ball)) := by
    intro f₁ f₂ f₃ hf₁ hf₂ hf₃
    let E₀ := (threeWayEdgeConfigEquiv S Finset.univ).symm ((f₁, f₂), f₃)
    have hE₀_nn : ∀ e, 0 ≤ E₀ e := threeWayEdgeConfigEquiv_symm_nonneg S Finset.univ hf₁ hf₂ hf₃
    rw [fppBall_eq_iff hE₀_nn hu]
    have hst : ∀ x, subsetTransmissionTime p α E₀ S u x =
        subsetTransmissionTime p α (E_of_in f₁) S u x :=
      fun x ↦ subsetTransmissionTime_congr_edges p α (hcongr_in f₁ f₂ f₃) u x
    refine and_congr (forall₂_congr fun x _ ↦ by rw [hst x]) ?_
    constructor
    · intro hout xz
      have hxz := hout xz.1.1 (Finset.mem_product.mp xz.2).1 xz.1.2 (Finset.mem_product.mp xz.2).2
      have hf2 : E₀ (cutPairOfEdge S Finset.univ xz) = f₂ xz := by
        have := threeWayEdgeConfigEquiv_apply_left_right S Finset.univ E₀ xz
        simpa [E₀] using this.symm
      rw [edgeWeight_cutPairOfEdge, hf2, hst xz.1.1] at hxz
      have hrp := hr_pos xz
      have hn_pos : 0 < edgeNorm p (cutPairOfEdge S Finset.univ xz) := by
        have hne : xz.1.1 ≠ xz.1.2 := fun heq ↦
          (Finset.mem_sdiff.mp (Finset.mem_product.mp xz.2).2).2
            (heq ▸ (Finset.mem_product.mp xz.2).1)
        rw [edgeNorm_def, cutPairOfEdge_val]
        simpa [Sym2.lift_mk] using torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hne)
      have hmul : edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ (-α) *
          edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ α = 1 := by
        rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
      have h1 := mul_lt_mul_of_pos_left (show c f₁ xz <
          edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ α * f₂ xz by dsimp [c]; linarith) hrp
      calc r xz * c f₁ xz
          < r xz * (edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ α * f₂ xz) := h1
        _ = (edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ (-α) *
              edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ α) * f₂ xz := by dsimp [r]; ring
        _ = f₂ xz := by rw [hmul, one_mul]
    · intro hxz x hx z hz
      let xz : ↥(S ×ˢ (Finset.univ \ S)) := ⟨(x, z), Finset.mem_product.mpr ⟨hx, hz⟩⟩
      have hlt := hxz xz
      have hf2 : E₀ (cutPairOfEdge S Finset.univ xz) = f₂ xz := by
        have := threeWayEdgeConfigEquiv_apply_left_right S Finset.univ E₀ xz
        simpa [E₀] using this.symm
      have hn_pos : 0 < edgeNorm p (cutPairOfEdge S Finset.univ xz) := by
        have hne : x ≠ z := fun heq ↦ (Finset.mem_sdiff.mp hz).2 (heq ▸ hx)
        rw [edgeNorm_def, cutPairOfEdge_val]
        simpa [Sym2.lift_mk] using torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hne)
      have hα_pos : 0 < edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ α :=
        Real.rpow_pos_of_pos hn_pos α
      have hmul : edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ α *
          edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ (-α) = 1 := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      have h1 := mul_lt_mul_of_pos_left hlt hα_pos
      have h2 : c f₁ xz < edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ α * f₂ xz := by
        calc c f₁ xz = (edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ α * r xz) * c f₁ xz := by
              dsimp [r]; rw [hmul, one_mul]
          _ = edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ α * (r xz * c f₁ xz) := by ring
          _ < edgeNorm p (cutPairOfEdge S Finset.univ xz) ^ α * f₂ xz := h1
      rw [edgeWeight_cutPairOfEdge p α E₀ xz, hf2, hst x]
      dsimp [c, xz] at h2
      linarith
  have hcut_iff : ∀ (f₁ : {e : TorusEdge d m // edgeInS S e} → ℝ)
      (f₂ : ↥(S ×ˢ (Finset.univ \ S)) → ℝ)
      (f₃ : {e : TorusEdge d m // edgeRem S Finset.univ e} → ℝ),
      pairWeight p α ((threeWayEdgeConfigEquiv S Finset.univ).symm ((f₁, f₂), f₃)) w y ≤ 2 * t ↔
        f₂ xy₀ ≤ b := by
    intro f₁ f₂ f₃
    let E₀ := (threeWayEdgeConfigEquiv S Finset.univ).symm ((f₁, f₂), f₃)
    have hf2 : E₀ (cutPairOfEdge S Finset.univ xy₀) = f₂ xy₀ := by
      have := threeWayEdgeConfigEquiv_apply_left_right S Finset.univ E₀ xy₀
      simpa [E₀] using this.symm
    change pairWeight p α E₀ xy₀.1.1 xy₀.1.2 ≤ 2 * t ↔ f₂ xy₀ ≤ b
    rw [edgeWeight_cutPairOfEdge p α E₀ xy₀, hf2]
    have hwy_ne : w ≠ y := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hw)
    have hn_pos : 0 < edgeNorm p (cutPairOfEdge S Finset.univ xy₀) := by
      rw [edgeNorm_def, cutPairOfEdge_val]
      simpa [xy₀, Sym2.lift_mk] using torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hwy_ne)
    have hα_pos : 0 < edgeNorm p (cutPairOfEdge S Finset.univ xy₀) ^ α :=
      Real.rpow_pos_of_pos hn_pos α
    have hr_mul : edgeNorm p (cutPairOfEdge S Finset.univ xy₀) ^ α * r xy₀ = 1 := by
      dsimp [r]; rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    rw [hb_eq]
    constructor
    · intro hle
      have h1 := mul_le_mul_of_nonneg_left hle (hr_pos xy₀).le
      calc f₂ xy₀ = (r xy₀ * edgeNorm p (cutPairOfEdge S Finset.univ xy₀) ^ α) * f₂ xy₀ := by
            rw [mul_comm (r xy₀), hr_mul, one_mul]
        _ ≤ r xy₀ * (2 * t) := by linarith
        _ = 2 * t * r xy₀ := mul_comm _ _
    · intro hle
      have h1 := mul_le_mul_of_nonneg_left hle hα_pos.le
      calc edgeNorm p (cutPairOfEdge S Finset.univ xy₀) ^ α * f₂ xy₀
          ≤ edgeNorm p (cutPairOfEdge S Finset.univ xy₀) ^ α * (2 * t * r xy₀) := h1
        _ = (edgeNorm p (cutPairOfEdge S Finset.univ xy₀) ^ α * r xy₀) * (2 * t) := by ring
        _ = 2 * t := by rw [hr_mul, one_mul]
  let S_lhs : Set (TorusEdge d m → ℝ) :=
    {E₀ | fppBall p α E₀ u t = S ∧ pairWeight p α E₀ w y ≤ 2 * t ∧
      subsetTransmissionTime p α E₀ (Finset.univ \ S) v y ≤ t}
  have hS_lhs_meas : MeasurableSet S_lhs :=
    (measurableSet_fppBall_eq p α u t S).inter
      ((measurableSet_pairWeight_le p α w y (2 * t)).inter
        (measurableSet_le (measurable_subsetTransmissionTime p α (Finset.univ \ S) v y)
          measurable_const))
  have hlhs_eq : (edgeSpaceMeasure d m).real S_lhs =
      (μin.prod μcut).real Q_inter * μrem.real R_set := by
    rw [← mp.symm.measureReal_preimage hS_lhs_meas.nullMeasurableSet]
    have hpre_ae : ((threeWayEdgeConfigEquiv S Finset.univ).symm ⁻¹' S_lhs)
        =ᵐ[(μin.prod μcut).prod μrem] Q_inter ×ˢ R_set := by
      filter_upwards [hae_nonneg] with z ⟨hf₁, hf₂, hf₃⟩
      rcases z with ⟨⟨f₁, f₂⟩, f₃⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, S_lhs, Q_inter, R_set]
      rw [hball_iff_ae f₁ f₂ f₃ hf₁ hf₂ hf₃, hcut_iff f₁ f₂ f₃,
        subsetTransmissionTime_congr_edges p α (hcongr_rem f₁ f₂ f₃) v y]
      tauto
    rw [measureReal_congr hpre_ae, measureReal_prod_prod]
  have hball_eq : (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} =
      (μin.prod μcut).real Q_ball := by
    rw [← mp.symm.measureReal_preimage (measurableSet_fppBall_eq p α u t S).nullMeasurableSet]
    have hpre_ae : ((threeWayEdgeConfigEquiv S Finset.univ).symm ⁻¹'
          {E₀ | fppBall p α E₀ u t = S}) =ᵐ[(μin.prod μcut).prod μrem] Q_ball ×ˢ Set.univ := by
      filter_upwards [hae_nonneg] with z ⟨hf₁, hf₂, hf₃⟩
      rcases z with ⟨⟨f₁, f₂⟩, f₃⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
      exact hball_iff_ae f₁ f₂ f₃ hf₁ hf₂ hf₃
    rw [measureReal_congr hpre_ae, measureReal_prod_prod, probReal_univ, mul_one]
  have hrem_eq : μrem.real R_set =
      (edgeSpaceMeasure d m).real
        {E₀ | subsetTransmissionTime p α E₀ (Finset.univ \ S) v y ≤ t} := by
    have hm_ext : MeasurableSet {E₀ : TorusEdge d m → ℝ |
        subsetTransmissionTime p α E₀ (Finset.univ \ S) v y ≤ t} :=
      measurableSet_le (measurable_subsetTransmissionTime p α (Finset.univ \ S) v y)
        measurable_const
    rw [← mp.symm.measureReal_preimage hm_ext.nullMeasurableSet]
    have hpre_ae : ((threeWayEdgeConfigEquiv S Finset.univ).symm ⁻¹'
          {E₀ | subsetTransmissionTime p α E₀ (Finset.univ \ S) v y ≤ t})
        =ᵐ[(μin.prod μcut).prod μrem] Set.univ ×ˢ R_set := by
      filter_upwards [hae_nonneg] with z _
      rcases z with ⟨⟨f₁, f₂⟩, f₃⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, R_set]
      rw [subsetTransmissionTime_congr_edges p α (hcongr_rem f₁ f₂ f₃) v y]
    rw [measureReal_congr hpre_ae, measureReal_prod_prod, probReal_univ, one_mul]
  have hrem_le : μrem.real R_set ≤
      (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t} := by
    rw [hrem_eq]
    refine measureReal_mono fun E₀ hE₀ ↦ ?_
    have hvS : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    exact (transmissionTime_le_subsetTransmissionTime p α E₀ hvS hy).trans hE₀
  have hcut_le : (μin.prod μcut).real Q_inter ≤ b * (μin.prod μcut).real Q_ball := by
    rw [measureReal_def, Measure.prod_apply hQ_inter_meas,
      toReal_lintegral_measure_prodMk μin μcut hQ_inter_meas,
      measureReal_def, Measure.prod_apply hQ_ball_meas,
      toReal_lintegral_measure_prodMk μin μcut hQ_ball_meas, ← integral_const_mul]
    have hint1 : Integrable (fun f₁ ↦ (μcut (Prod.mk f₁ ⁻¹' Q_inter)).toReal) μin :=
      Integrable.of_bound ((measurable_measure_prodMk_left hQ_inter_meas).ennreal_toReal
        |>.aestronglyMeasurable) 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    have hint2 : Integrable (fun f₁ ↦ b * (μcut (Prod.mk f₁ ⁻¹' Q_ball)).toReal) μin :=
      (Integrable.of_bound ((measurable_measure_prodMk_left hQ_ball_meas).ennreal_toReal
        |>.aestronglyMeasurable) 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))).const_mul b
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards with f₁
    by_cases h_in : ∀ x ∈ S, subsetTransmissionTime p α (E_of_in f₁) S u x ≤ t
    · have hslice_ball : Prod.mk f₁ ⁻¹' Q_ball =
          Set.univ.pi fun xz ↦ Set.Ioi (r xz * c f₁ xz) := by
        ext f₂
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Q_ball]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h_in, h⟩⟩
      have hslice_inter : Prod.mk f₁ ⁻¹' Q_inter =
          Set.univ.pi fun xz ↦
            if xz = xy₀ then Set.Ioi (r xz * c f₁ xz) ∩ Set.Iic b
            else Set.Ioi (r xz * c f₁ xz) := by
        ext f₂
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Q_inter, Q_ball]
        constructor
        · rintro ⟨⟨_, h1⟩, h2⟩ xz
          split_ifs with hxz
          · subst hxz; exact ⟨h1 xy₀, h2⟩
          · exact h1 xz
        · intro h
          refine ⟨⟨h_in, fun xz ↦ ?_⟩, ?_⟩
          · have hx := h xz; split_ifs at hx
            · exact hx.1
            · exact hx
          · have hx := h xy₀; simp only [↓reduceIte] at hx; exact hx.2
      rw [hslice_inter, hslice_ball, ← measureReal_def, ← measureReal_def]
      dsimp [μcut]
      rw [measureReal_def, measureReal_def, Measure.pi_pi, Measure.pi_pi,
        ENNReal.toReal_prod, ENNReal.toReal_prod]
      have hsplit1 := Finset.mul_prod_erase (Finset.univ : Finset ↥(S ×ˢ (Finset.univ \ S)))
        (fun xz ↦ (expMeasure 1 (if xz = xy₀ then Set.Ioi (r xz * c f₁ xz) ∩ Set.Iic b
          else Set.Ioi (r xz * c f₁ xz))).toReal) (Finset.mem_univ xy₀)
      have hsplit2 := Finset.mul_prod_erase (Finset.univ : Finset ↥(S ×ˢ (Finset.univ \ S)))
        (fun xz ↦ (expMeasure 1 (Set.Ioi (r xz * c f₁ xz))).toReal) (Finset.mem_univ xy₀)
      rw [← hsplit1, ← hsplit2]
      have hrest : ∏ xz ∈ (Finset.univ : Finset ↥(S ×ˢ (Finset.univ \ S))).erase xy₀,
          (expMeasure 1 (if xz = xy₀ then Set.Ioi (r xz * c f₁ xz) ∩ Set.Iic b
            else Set.Ioi (r xz * c f₁ xz))).toReal =
          ∏ xz ∈ (Finset.univ : Finset ↥(S ×ˢ (Finset.univ \ S))).erase xy₀,
            (expMeasure 1 (Set.Ioi (r xz * c f₁ xz))).toReal := by
        refine Finset.prod_congr rfl fun xz hxz ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hxz)]
      rw [ite_eq_left rfl, hrest, ← mul_assoc]
      have hc_nn : 0 ≤ r xy₀ * c f₁ xy₀ :=
        mul_nonneg (hr_pos xy₀).le (sub_nonneg.mpr (h_in w hw))
      have hfactor := expMeasure_real_Ioi_inter_Iic_le hc_nn hb_nn
      change (expMeasure 1).real (Set.Ioi (r xy₀ * c f₁ xy₀) ∩ Set.Iic b) ≤
        b * (expMeasure 1).real (Set.Ioi (r xy₀ * c f₁ xy₀)) at hfactor
      rw [measureReal_def, measureReal_def] at hfactor
      exact mul_le_mul_of_nonneg_right hfactor (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    · have h1 : Prod.mk f₁ ⁻¹' Q_inter = ∅ := by
        ext f₂; simp [Q_inter, Q_ball, h_in]
      have h2 : Prod.mk f₁ ⁻¹' Q_ball = ∅ := by
        ext f₂; simp [Q_ball, h_in]
      simp [h1, h2]
  have hcut_le' : (μin.prod μcut).real Q_inter ≤
      b * (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} :=
    hball_eq ▸ hcut_le
  rw [hlhs_eq]
  calc (μin.prod μcut).real Q_inter * μrem.real R_set
      ≤ (b * (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S}) * μrem.real R_set :=
        mul_le_mul_of_nonneg_right hcut_le' measureReal_nonneg
    _ ≤ (b * (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S}) *
          (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t} :=
        mul_le_mul_of_nonneg_left hrem_le (mul_nonneg hb_nn measureReal_nonneg)

/-! ### 3. Pointwise, Translated, and Averaged Transmission-Time Bounds -/

private theorem prob_transmissionTime_le_two_mul_le_edgeSpace {d m : ℕ} [NeZero m]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ) (u v : DiscreteTorus d m) {t : ℝ} (ht : 0 ≤ t) :
    (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ u v ≤ 2 * t} ≤
      (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ u v ≤ t} +
        2 * t * ∑ w : DiscreteTorus d m, ∑ y ∈ Finset.univ.erase w,
          torusNorm p (w - y) ^ (-α) *
            (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ u w ≤ t} *
            (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t} := by
  classical
  let F : Finset (Finset (DiscreteTorus d m)) :=
    Finset.univ.powerset.filter fun S ↦ u ∈ S ∧ v ∉ S
  have hae_sub :
      {E₀ : TorusEdge d m → ℝ | transmissionTime p α E₀ u v ≤ 2 * t} ≤ᵐ[edgeSpaceMeasure d m]
      {E₀ | transmissionTime p α E₀ u v ≤ t} ∪
        ⋃ S ∈ F, ⋃ w ∈ S, ⋃ y ∈ Finset.univ \ S,
          {E₀ | fppBall p α E₀ u t = S ∧ pairWeight p α E₀ w y ≤ 2 * t ∧
            subsetTransmissionTime p α E₀ (Finset.univ \ S) v y ≤ t} := by
    filter_upwards [ae_edgeSpaceMeasure_pos] with E₀ hE_pos hle
    have hE_nn : ∀ e, 0 ≤ E₀ e := fun e ↦ (hE_pos e).le
    rcases dichotomy_of_transmissionTime_le_two_mul hE_nn ht hle with hv |
      ⟨hv, w, hw, y, hy, hwy, hsub⟩
    · exact Or.inl (mem_fppBall.mp hv)
    · refine Or.inr ?_
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, F, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_univ, true_and]
      exact ⟨fppBall p α E₀ u t, ⟨self_mem_fppBall hE_nn u ht, hv⟩, w, hw, y, hy, rfl, hwy, hsub⟩
  have hmeas_union : MeasurableSet (⋃ S ∈ F, ⋃ w ∈ S, ⋃ y ∈ Finset.univ \ S,
      {E₀ : TorusEdge d m → ℝ | fppBall p α E₀ u t = S ∧ pairWeight p α E₀ w y ≤ 2 * t ∧
        subsetTransmissionTime p α E₀ (Finset.univ \ S) v y ≤ t}) :=
    MeasurableSet.biUnion (Finset.countable_toSet F) fun S _ ↦
      MeasurableSet.biUnion (Finset.countable_toSet S) fun w _ ↦
        MeasurableSet.biUnion (Finset.countable_toSet (Finset.univ \ S)) fun y _ ↦
          (measurableSet_fppBall_eq p α u t S).inter
            ((measurableSet_pairWeight_le p α w y (2 * t)).inter
              (measurableSet_le (measurable_subsetTransmissionTime p α (Finset.univ \ S) v y)
                measurable_const))
  have hmono : (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ u v ≤ 2 * t} ≤
      (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ u v ≤ t} +
        (edgeSpaceMeasure d m).real (⋃ S ∈ F, ⋃ w ∈ S, ⋃ y ∈ Finset.univ \ S,
          {E₀ | fppBall p α E₀ u t = S ∧ pairWeight p α E₀ w y ≤ 2 * t ∧
            subsetTransmissionTime p α E₀ (Finset.univ \ S) v y ≤ t}) :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)).trans
      (measureReal_union_le _ _)
  have hunion_le : (edgeSpaceMeasure d m).real (⋃ S ∈ F, ⋃ w ∈ S, ⋃ y ∈ Finset.univ \ S,
        {E₀ | fppBall p α E₀ u t = S ∧ pairWeight p α E₀ w y ≤ 2 * t ∧
          subsetTransmissionTime p α E₀ (Finset.univ \ S) v y ≤ t}) ≤
      ∑ S ∈ F, ∑ w ∈ S, ∑ y ∈ Finset.univ \ S,
        (2 * t * torusNorm p (w - y) ^ (-α)) *
          (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} *
          (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t} := by
    refine (measureReal_biUnion_finset_le F _).trans (Finset.sum_le_sum fun S hSF ↦ ?_)
    refine (measureReal_biUnion_finset_le S _).trans (Finset.sum_le_sum fun w hw ↦ ?_)
    refine (measureReal_biUnion_finset_le (Finset.univ \ S) _).trans
      (Finset.sum_le_sum fun y hy ↦ ?_)
    have hS := Finset.mem_filter.mp hSF
    exact measureReal_fppBall_inter_cut_inter_ext_le hp α hS.2.1 hS.2.2 hw hy ht
  have hswap : ∑ S ∈ F, ∑ w ∈ S, ∑ y ∈ Finset.univ \ S,
        (2 * t * torusNorm p (w - y) ^ (-α)) *
          (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} *
          (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t} ≤
      2 * t * ∑ w : DiscreteTorus d m, ∑ y ∈ Finset.univ.erase w,
        torusNorm p (w - y) ^ (-α) *
          (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ u w ≤ t} *
          (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t} := by
    have hinner : ∀ S ∈ F, ∑ w ∈ S, ∑ y ∈ Finset.univ \ S,
          (2 * t * torusNorm p (w - y) ^ (-α)) *
            (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} *
            (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t} =
        ∑ w : DiscreteTorus d m, ∑ y ∈ Finset.univ.erase w,
          if w ∈ S ∧ y ∉ S then
            2 * t * torusNorm p (w - y) ^ (-α) *
              (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} *
              (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t}
          else 0 := fun S _ ↦ by
      have hw_sum : ∀ w : DiscreteTorus d m,
          ∑ y ∈ Finset.univ.erase w, (if w ∈ S ∧ y ∉ S then
              2 * t * torusNorm p (w - y) ^ (-α) *
                (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} *
                (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t}
            else 0) =
          if w ∈ S then
            ∑ y ∈ Finset.univ \ S,
              2 * t * torusNorm p (w - y) ^ (-α) *
                (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} *
                (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t}
          else 0 := fun w ↦ by
        by_cases hw : w ∈ S
        · simp only [hw, true_and, ite_true]
          rw [← Finset.sum_filter (p := fun y ↦ y ∉ S)]
          congr 1
          ext y
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_sdiff, true_and]
          exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨fun h ↦ hy (h ▸ hw), hy⟩⟩
        · simp [hw]
      simp_rw [hw_sum]
      rw [← Finset.sum_filter (p := fun w ↦ w ∈ S)]
      congr 1
      ext w
      simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := F)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hsum_ball : ∑ S ∈ F, (if w ∈ S ∧ y ∉ S then
          2 * t * torusNorm p (w - y) ^ (-α) *
            (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} *
            (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t}
        else 0) ≤
        2 * t * torusNorm p (w - y) ^ (-α) *
          (∑ S ∈ Finset.univ.powerset.filter (fun S ↦ w ∈ S),
            (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S}) *
          (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t} := by
      have hterm_nn : ∀ S : Finset (DiscreteTorus d m),
          0 ≤ 2 * t * torusNorm p (w - y) ^ (-α) *
            (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} *
            (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t} := fun S ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ht)
          (Real.rpow_nonneg (torusNorm_nonneg hp _) _)) measureReal_nonneg) measureReal_nonneg
      have hterm : ∀ S ∈ F, (if w ∈ S ∧ y ∉ S then
            2 * t * torusNorm p (w - y) ^ (-α) *
              (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} *
              (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t}
          else 0) ≤
          (if w ∈ S then
            2 * t * torusNorm p (w - y) ^ (-α) *
              (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} *
              (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ v y ≤ t}
          else 0) := fun S _ ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 h1.1)
        · exact hterm_nn S
        · exact le_rfl
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter (p := fun S ↦ w ∈ S)]
      have hFsub : F.filter (fun S ↦ w ∈ S) ⊆ Finset.univ.powerset.filter (fun S ↦ w ∈ S) :=
        fun S hS ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), (Finset.mem_filter.mp hS).2⟩
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg hFsub fun S _ _ ↦ hterm_nn S
      refine hsub_le.trans_eq ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    have hdisj : (↑(Finset.univ.powerset.filter (fun S : Finset (DiscreteTorus d m) ↦ w ∈ S)) :
        Set (Finset (DiscreteTorus d m))).PairwiseDisjoint
        fun S ↦ {E₀ : TorusEdge d m → ℝ | fppBall p α E₀ u t = S} := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro E₀ h1 h2
      exact hne (h1.symm.trans h2)
    have hball_eq : ∑ S ∈ Finset.univ.powerset.filter (fun S ↦ w ∈ S),
          (edgeSpaceMeasure d m).real {E₀ | fppBall p α E₀ u t = S} =
        (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ u w ≤ t} := by
      rw [← measureReal_biUnion_finset hdisj fun S _ ↦ measurableSet_fppBall_eq p α u t S]
      congr 1
      ext E₀
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and, Set.mem_ofPred_eq, ← mem_fppBall]
      exact ⟨fun ⟨S, hwS, hball⟩ ↦ hball ▸ hwS, fun hwB ↦ ⟨fppBall p α E₀ u t, hwB, rfl⟩⟩
    rw [hball_eq] at hsum_ball
    exact hsum_ball.trans_eq (by ring)
  exact hmono.trans (add_le_add le_rfl (hunion_le.trans hswap))

/-- Pointwise upper bound on `P(X_{u,v} ≤ 2t)` via the midpoint ball and straddling cut-edge
decomposition. -/
theorem prob_transmissionTime_le_two_mul_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E)
    (u v : DiscreteTorus d m) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | transmissionTime p α (fun e ↦ E e ω) u v ≤ 2 * t} ≤
      P.real {ω | transmissionTime p α (fun e ↦ E e ω) u v ≤ t} +
        2 * t * ∑ w : DiscreteTorus d m, ∑ y ∈ Finset.univ.erase w,
          torusNorm p (w - y) ^ (-α) *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) u w ≤ t} *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t} := by
  have hlaw := hE.hasLaw_edgeSpaceMeasure
  have hpre : ∀ a b s,
      P.real {ω | transmissionTime p α (fun e ↦ E e ω) a b ≤ s} =
        (edgeSpaceMeasure d m).real {E₀ | transmissionTime p α E₀ a b ≤ s} := fun a b s ↦ by
    have hm : MeasurableSet {E₀ : TorusEdge d m → ℝ | transmissionTime p α E₀ a b ≤ s} :=
      measurableSet_le (measurable_transmissionTime p α a b) measurable_const
    rw [← hlaw.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm]
    rfl
  simp_rw [hpre]
  exact prob_transmissionTime_le_two_mul_le_edgeSpace hp α u v ht

/-- Translation invariance of expected ball size: `𝔼[|B_w(t)|] = 𝔼[|B_0(t)|]` for all `w`. -/
theorem expected_card_fppBall_eq_zero {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E)
    (w : DiscreteTorus d m) (t : ℝ) :
    ∫ ω, ((fppBall p α (fun e ↦ E e ω) w t).card : ℝ) ∂P =
      ∫ ω, ((fppBall p α (fun e ↦ E e ω) 0 t).card : ℝ) ∂P := by
  have hlaw := hE.hasLaw_edgeSpaceMeasure
  have hmeas_card : ∀ v : DiscreteTorus d m,
      Measurable (fun E₀ : TorusEdge d m → ℝ ↦ ((fppBall p α E₀ v t).card : ℝ)) := fun v ↦ by
    classical
    have heq : (fun E₀ : TorusEdge d m → ℝ ↦ ((fppBall p α E₀ v t).card : ℝ)) =
        fun E₀ ↦ ∑ u : DiscreteTorus d m,
          if transmissionTime p α E₀ v u ≤ t then (1 : ℝ) else 0 := by
      ext E₀
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (DiscreteTorus d m)).filter
            (fun u ↦ transmissionTime p α E₀ v u ≤ t) = fppBall p α E₀ v t := by
        ext u; simp [mem_fppBall]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [heq]
    exact Finset.measurable_sum _ fun u _ ↦
      Measurable.ite (measurableSet_le (measurable_transmissionTime p α v u) measurable_const)
        measurable_const measurable_const
  have hw1 := hlaw.integral_comp (hmeas_card w).aestronglyMeasurable
  have hw0 := hlaw.integral_comp (hmeas_card 0).aestronglyMeasurable
  dsimp only [Function.comp_apply] at hw1 hw0
  rw [hw1, hw0]
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : TorusEdge d m ↦ ℝ) (translateEdge w)
  have hmp : MeasurePreserving eqv.symm (edgeSpaceMeasure d m) (edgeSpaceMeasure d m) := by
    rw [edgeSpaceMeasure_def]
    exact (measurePreserving_piCongrLeft (fun _ : TorusEdge d m ↦ expMeasure 1)
      (translateEdge w)).symm
  have hcomp : ∀ E₀ : TorusEdge d m → ℝ,
      ((fppBall p α (eqv.symm E₀) 0 t).card : ℝ) = ((fppBall p α E₀ w t).card : ℝ) := fun E₀ ↦ by
    have hfun : eqv.symm E₀ = E₀ ∘ translateEdge w := rfl
    rw [hfun, card_fppBall_translateEdge, zero_add]
  have hint := hmp.integral_comp' (g := fun E₀ : TorusEdge d m → ℝ ↦
    ((fppBall p α E₀ 0 t).card : ℝ))
  simp_rw [hcomp] at hint
  exact hint

/-- Exact identity relating vertex reachability probabilities to expected ball size:
`∑_{u ∈ 𝕋_n^d} P(X_{v,u} ≤ t) = 𝔼[|B_v(t)|]`. -/
theorem sum_prob_transmissionTime_le_eq_expected_card_fppBall {d m : ℕ} [NeZero m]
    (p : ℝ≥0∞) (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E)
    (v : DiscreteTorus d m) (t : ℝ) :
    ∑ u : DiscreteTorus d m, P.real {ω | transmissionTime p α (fun e ↦ E e ω) v u ≤ t} =
      ∫ ω, ((fppBall p α (fun e ↦ E e ω) v t).card : ℝ) ∂P := by
  classical
  have hlaw := hE.hasLaw_edgeSpaceMeasure
  let ind : DiscreteTorus d m → Ω → ℝ := fun u ω ↦
    if transmissionTime p α (fun e ↦ E e ω) v u ≤ t then 1 else 0
  have hind_int : ∀ u : DiscreteTorus d m, Integrable (ind u) P := fun u ↦ by
    have hm : Measurable (fun E₀ : TorusEdge d m → ℝ ↦
        if transmissionTime p α E₀ v u ≤ t then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le (measurable_transmissionTime p α v u) measurable_const)
        measurable_const measurable_const
    exact Integrable.of_bound (hm.comp_aemeasurable hlaw.aemeasurable).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by dsimp [ind]; split_ifs <;> norm_num)
  have hind_eq : ∀ u : DiscreteTorus d m,
      P.real {ω | transmissionTime p α (fun e ↦ E e ω) v u ≤ t} = ∫ ω, ind u ω ∂P := fun u ↦ by
    let S_u : Set (TorusEdge d m → ℝ) := {E₀ | transmissionTime p α E₀ v u ≤ t}
    have hSu_meas : MeasurableSet S_u :=
      measurableSet_le (measurable_transmissionTime p α v u) measurable_const
    have hcomp_eq : ∀ ω, ind u ω = (S_u.indicator fun _ ↦ (1 : ℝ)) (fun e ↦ E e ω) := fun ω ↦ by
      simp [ind, S_u, Set.indicator_apply]
    simp_rw [hcomp_eq]
    have h1_meas : Measurable (fun _ : TorusEdge d m → ℝ ↦ (1 : ℝ)) := measurable_const
    have hcomp_int := hlaw.integral_comp (h1_meas.indicator hSu_meas).aestronglyMeasurable
    dsimp only [Function.comp_apply] at hcomp_int
    rw [hcomp_int, integral_indicator_const 1 hSu_meas, smul_eq_mul, mul_one, ← hlaw.map_eq,
      measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable hSu_meas]
    rfl
  simp_rw [hind_eq]
  rw [← integral_finsetSum _ fun u _ ↦ hind_int u]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp [ind]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset (DiscreteTorus d m)).filter
        (fun u ↦ transmissionTime p α (fun e ↦ E e ω) v u ≤ t) =
      fppBall p α (fun e ↦ E e ω) v t := by
    ext u; simp [mem_fppBall]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem sum_subset_prob_transmissionTime_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E)
    (v : DiscreteTorus d m) (A : Finset (DiscreteTorus d m)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ u ∈ A, P.real {ω | transmissionTime p α (fun e ↦ E e ω) v u ≤ t} ≤
      Real.exp (torusRateSum d m p α * t) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ ↦
    measureReal_nonneg).trans ?_
  rw [sum_prob_transmissionTime_le_eq_expected_card_fppBall p α hE v t]
  exact expected_card_fppBall_le hp α hE v ht

/-- Uniform-over-subset averaged upper bound on lower-tail transmission-time probabilities:
for any `v : DiscreteTorus d m`, `A : Finset (DiscreteTorus d m)`, and `0 ≤ t`,
`|A|⁻¹ * ∑_{u ∈ A} P(X_{u,v} ≤ 2t) ≤ ((1 + 2 t R_n) / |A|) * exp(R_n t) ^ 2`. -/
theorem avg_prob_transmissionTime_le_two_mul_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E)
    (v : DiscreteTorus d m) (A : Finset (DiscreteTorus d m))
    {t : ℝ} (ht : 0 ≤ t) :
    (A.card : ℝ)⁻¹ * ∑ u ∈ A, P.real {ω | transmissionTime p α (fun e ↦ E e ω) u v ≤ 2 * t} ≤
      ((1 + 2 * t * torusRateSum d m p α) / (A.card : ℝ)) *
        (Real.exp (torusRateSum d m p α * t)) ^ 2 := by
  have hsum_le : ∑ u ∈ A, P.real {ω | transmissionTime p α (fun e ↦ E e ω) u v ≤ 2 * t} ≤
      ∑ u ∈ A, P.real {ω | transmissionTime p α (fun e ↦ E e ω) u v ≤ t} +
        2 * t * ∑ u ∈ A, ∑ w : DiscreteTorus d m, ∑ y ∈ Finset.univ.erase w,
          torusNorm p (w - y) ^ (-α) *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) u w ≤ t} *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t} := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ ↦ prob_transmissionTime_le_two_mul_le hp α hE u v ht
  have hR_nn : 0 ≤ torusRateSum d m p α := by
    rw [torusRateSum_def]
    exact Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg (torusNorm_nonneg hp u) (-α)
  have hexp_ge_one : 1 ≤ Real.exp (torusRateSum d m p α * t) :=
    Real.one_le_exp (mul_nonneg hR_nn ht)
  have hfirst : ∑ u ∈ A, P.real {ω | transmissionTime p α (fun e ↦ E e ω) u v ≤ t} ≤
      (Real.exp (torusRateSum d m p α * t)) ^ 2 := by
    have hsym : ∑ u ∈ A, P.real {ω | transmissionTime p α (fun e ↦ E e ω) u v ≤ t} =
        ∑ u ∈ A, P.real {ω | transmissionTime p α (fun e ↦ E e ω) v u ≤ t} :=
      Finset.sum_congr rfl fun u _ ↦ by simp_rw [transmissionTime_symm p α _ u v]
    rw [hsym]
    exact (sum_subset_prob_transmissionTime_le hp α hE v A ht).trans
      (by nlinarith [hexp_ge_one])
  have hsecond : ∑ u ∈ A, ∑ w : DiscreteTorus d m, ∑ y ∈ Finset.univ.erase w,
        torusNorm p (w - y) ^ (-α) *
          P.real {ω | transmissionTime p α (fun e ↦ E e ω) u w ≤ t} *
          P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t} ≤
      torusRateSum d m p α * (Real.exp (torusRateSum d m p α * t)) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := A)]
    have hstep1 : ∑ w : DiscreteTorus d m, ∑ y ∈ Finset.univ.erase w, ∑ u ∈ A,
          torusNorm p (w - y) ^ (-α) *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) u w ≤ t} *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t} ≤
        ∑ w : DiscreteTorus d m, ∑ y ∈ Finset.univ.erase w,
          torusNorm p (w - y) ^ (-α) * Real.exp (torusRateSum d m p α * t) *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t} := by
      refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
      have hfactor : ∑ u ∈ A, torusNorm p (w - y) ^ (-α) *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) u w ≤ t} *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t} =
          torusNorm p (w - y) ^ (-α) *
            (∑ u ∈ A, P.real {ω | transmissionTime p α (fun e ↦ E e ω) w u ≤ t}) *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t} := by
        simp_rw [transmissionTime_symm p α _ _ w, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfactor]
      have hsub := sum_subset_prob_transmissionTime_le hp α hE w A ht
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg (torusNorm_nonneg hp _) _))
        measureReal_nonneg
    have hswap_wy : ∑ w : DiscreteTorus d m, ∑ y ∈ Finset.univ.erase w,
          torusNorm p (w - y) ^ (-α) * Real.exp (torusRateSum d m p α * t) *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t} =
        ∑ y : DiscreteTorus d m, ∑ w ∈ Finset.univ.erase y,
          torusNorm p (w - y) ^ (-α) * Real.exp (torusRateSum d m p α * t) *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t} := by
      have hite : ∀ f : DiscreteTorus d m → DiscreteTorus d m → ℝ,
          ∑ w : DiscreteTorus d m, ∑ y ∈ Finset.univ.erase w, f w y =
            ∑ w : DiscreteTorus d m, ∑ y : DiscreteTorus d m, if w ≠ y then f w y else 0 := by
        intro f
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Finset.sum_filter (p := fun y ↦ w ≠ y)]
        congr 1
        ext y
        simp [Finset.mem_erase, ne_comm]
      rw [hite, Finset.sum_comm]
      refine (Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_).trans
        (hite (fun y w ↦ torusNorm p (w - y) ^ (-α) * Real.exp (torusRateSum d m p α * t) *
          P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t})).symm
      simp_rw [ne_comm]
    refine hstep1.trans ?_
    rw [hswap_wy]
    have hcol : ∑ y : DiscreteTorus d m, ∑ w ∈ Finset.univ.erase y,
          torusNorm p (w - y) ^ (-α) * Real.exp (torusRateSum d m p α * t) *
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t} =
        torusRateSum d m p α * Real.exp (torusRateSum d m p α * t) *
          ∑ y : DiscreteTorus d m,
            P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t} := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_congr rfl (fun w _ ↦ by rw [torusNorm_sub_comm]),
        ← torusRateSum_eq_sum_erase p α y]
    rw [hcol]
    have htot := sum_subset_prob_transmissionTime_le hp α hE v Finset.univ ht
    calc torusRateSum d m p α * Real.exp (torusRateSum d m p α * t) *
          ∑ y : DiscreteTorus d m, P.real {ω | transmissionTime p α (fun e ↦ E e ω) v y ≤ t}
        ≤ torusRateSum d m p α * Real.exp (torusRateSum d m p α * t) *
            Real.exp (torusRateSum d m p α * t) :=
          mul_le_mul_of_nonneg_left htot (mul_nonneg hR_nn (Real.exp_nonneg _))
      _ = torusRateSum d m p α * (Real.exp (torusRateSum d m p α * t)) ^ 2 := by ring
  have hcomb : ∑ u ∈ A, P.real {ω | transmissionTime p α (fun e ↦ E e ω) u v ≤ 2 * t} ≤
      (1 + 2 * t * torusRateSum d m p α) * (Real.exp (torusRateSum d m p α * t)) ^ 2 := by
    calc ∑ u ∈ A, P.real {ω | transmissionTime p α (fun e ↦ E e ω) u v ≤ 2 * t}
        ≤ (Real.exp (torusRateSum d m p α * t)) ^ 2 +
            2 * t * (torusRateSum d m p α * (Real.exp (torusRateSum d m p α * t)) ^ 2) :=
          hsum_le.trans (add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond (by positivity)))
      _ = (1 + 2 * t * torusRateSum d m p α) * (Real.exp (torusRateSum d m p α * t)) ^ 2 := by ring
  have hA_pos : 0 ≤ (A.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  calc (A.card : ℝ)⁻¹ * ∑ u ∈ A, P.real {ω | transmissionTime p α (fun e ↦ E e ω) u v ≤ 2 * t}
      ≤ (A.card : ℝ)⁻¹ *
          ((1 + 2 * t * torusRateSum d m p α) * (Real.exp (torusRateSum d m p α * t)) ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb hA_pos
    _ = ((1 + 2 * t * torusRateSum d m p α) / (A.card : ℝ)) *
          (Real.exp (torusRateSum d m p α * t)) ^ 2 := by ring

/-! ### 4. Asymptotic Lower-Tail Limits for Typical Distances -/

private theorem tendsto_typical_tail_bound {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun m : ℕ ↦
      ((1 + (1 - ε) * Real.log ((m ^ d : ℕ) : ℝ)) / (((m ^ d : ℕ) : ℝ) - 1)) *
        (((m ^ d : ℕ) : ℝ)) ^ (1 - ε)) atTop (𝓝 0) := by
  have hm_top : Tendsto (fun m : ℕ ↦ (((m ^ d : ℕ) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by omega : d ≠ 0))
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log ((m ^ d : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hm_top
  have hlog_rpow : Tendsto (fun m : ℕ ↦
      Real.log ((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ (-ε)) atTop (𝓝 0) := by
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (hlog_top.const_mul_atTop' hε₀)
    have hdiv : Tendsto (fun m : ℕ ↦
        (1 / ε) * ((ε * Real.log ((m ^ d : ℕ) : ℝ)) ^ 1 *
          Real.exp (-(ε * Real.log ((m ^ d : ℕ) : ℝ))))) atTop (𝓝 0) := by
      simpa using hbase.const_mul (1 / ε)
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by positivity
    rw [pow_one, Real.rpow_def_of_pos hn_pos]
    have hexp : Real.exp (-(ε * Real.log ((m ^ d : ℕ) : ℝ))) =
        Real.exp (Real.log ((m ^ d : ℕ) : ℝ) * (-ε)) := by ring_nf
    rw [hexp]
    field_simp [hε₀.ne']
  have hrpow_neg : Tendsto (fun m : ℕ ↦ (((m ^ d : ℕ) : ℝ)) ^ (-ε)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hlog_top.const_mul_atTop' hε₀))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by positivity
    dsimp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hratio : Tendsto (fun m : ℕ ↦
      (((m ^ d : ℕ) : ℝ)) / ((((m ^ d : ℕ) : ℝ)) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 - (1 : ℝ) / (((m ^ d : ℕ) : ℝ))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hm_top)
    have hinv1 := (tendsto_inv₀ one_ne_zero).comp (by simpa using hinv)
    rw [inv_one] at hinv1
    refine hinv1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    have hm_ne : (((m ^ d : ℕ) : ℝ)) ≠ 0 := by positivity
    have hsub_ne : (((m ^ d : ℕ) : ℝ)) - 1 ≠ 0 := by
      have hge2 : (2 : ℕ) ≤ m ^ d := le_trans hm2 (Nat.le_self_pow (by omega : d ≠ 0) m)
      have hge2r : (2 : ℝ) ≤ ((m ^ d : ℕ) : ℝ) := by exact_mod_cast hge2
      linarith
    dsimp only [Function.comp_apply]
    push_cast at hm_ne hsub_ne ⊢
    field_simp [hm_ne, hsub_ne]
  have hpoly : Tendsto (fun m : ℕ ↦
      (((m ^ d : ℕ) : ℝ)) ^ (-ε) + (1 - ε) * (Real.log ((m ^ d : ℕ) : ℝ) *
        (((m ^ d : ℕ) : ℝ)) ^ (-ε))) atTop (𝓝 0) := by
    simpa using hrpow_neg.add (hlog_rpow.const_mul (1 - ε))
  have hprod := hratio.mul hpoly
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm2
  have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by positivity
  have hpow_split : (((m ^ d : ℕ) : ℝ)) ^ (1 - ε) =
      (((m ^ d : ℕ) : ℝ)) * (((m ^ d : ℕ) : ℝ)) ^ (-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
  rw [hpow_split]
  ring

private theorem typical_distance_le_mono_eps {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} {ε : ℝ} (hε : 1 ≤ ε)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {U V : ∀ m, Ω m → DiscreteTorus d m}
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (h_half : Tendsto (fun m : ℕ ↦ (P m).real {ω |
      transmissionTime p α (fun e ↦ E m e ω) (U m ω) (V m ω) ≤
        (1 - 1 / 2) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)}) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω |
      transmissionTime p α (fun e ↦ E m e ω) (U m ω) (V m ω) ≤
        (1 - ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_half
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm2
  refine measureReal_mono fun ω (hω : _ ≤ _) ↦ hω.trans ?_
  have hm_ge2 : (2 : ℕ) ≤ m ^ d := le_trans hm2 (Nat.le_self_pow (by omega : d ≠ 0) m)
  have hlog_nn : 0 ≤ Real.log ((m ^ d : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m ^ d))
  have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm2 hp α
  exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlog_nn hR_pos.le)

/-- Lower-tail convergence in probability for the typical distance between a uniformly random
vertex `U m` and an arbitrary deterministic vertex `v m` (Section 3.1 `sec-typical`, `L744–765`).
-/
theorem tendsto_prob_typical_distance_fixed_le_one_sub {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    {U : ∀ m, Ω m → DiscreteTorus d m}
    (hU_meas : ∀ m : ℕ, 2 ≤ m → Measurable (U m))
    (hU_unif : ∀ m : ℕ, 2 ≤ m → ∀ u : DiscreteTorus d m,
      (P m).real {ω | U m ω = u} = ((m ^ d : ℕ) : ℝ)⁻¹)
    (hind : ∀ m : ℕ, 2 ≤ m → IndepFun (U m) (fun ω e ↦ E m e ω) (P m))
    (v : ∀ m, DiscreteTorus d m) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω |
      transmissionTime p α (fun e ↦ E m e ω) (U m ω) (v m) ≤
        (1 - ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)}) atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < d := lt_of_le_of_lt hα₀ hαd
  have hd : 1 ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (fun h ↦ by simp [h] at hd_pos))
  suffices hsub : ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      Tendsto (fun m : ℕ ↦ (P m).real {ω |
        transmissionTime p α (fun e ↦ E m e ω) (U m ω) (v m) ≤
          (1 - δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)}) atTop (𝓝 0) by
    by_cases hε₁ : ε < 1
    · exact hsub hε hε₁
    · exact typical_distance_le_mono_eps hd hp (not_lt.mp hε₁) (hsub (by norm_num) (by norm_num))
  intro δ hδ₀ hδ₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_typical_tail_bound hd hδ₀ hδ₁) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm2
  have : NeZero m := ⟨by omega⟩
  let t : ℝ := ((1 - δ) / 2) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)
  have hm_ge2 : (2 : ℕ) ≤ m ^ d := le_trans hm2 (Nat.le_self_pow (by omega : d ≠ 0) m)
  have hlog_nn : 0 ≤ Real.log ((m ^ d : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m ^ d))
  have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm2 hp α
  have ht_nn : 0 ≤ t := mul_nonneg (by linarith) (div_nonneg hlog_nn hR_pos.le)
  have h2t : 2 * t = (1 - δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) := by
    dsimp [t]; ring
  have hset_eq : {ω : Ω m | transmissionTime p α (fun e ↦ E m e ω) (U m ω) (v m) ≤ 2 * t} =
      ⋃ u : DiscreteTorus d m,
        ((U m) ⁻¹' {u} ∩
          (fun ω e ↦ E m e ω) ⁻¹' {E₀ | transmissionTime p α E₀ u (v m) ≤ 2 * t}) := by
    ext ω; simp
  have hdisj : (↑(Finset.univ : Finset (DiscreteTorus d m)) : Set (DiscreteTorus d m)).Pairwise
      (AEDisjoint (P m) on fun u ↦ (U m) ⁻¹' {u} ∩
        (fun ω e ↦ E m e ω) ⁻¹' {E₀ | transmissionTime p α E₀ u (v m) ≤ 2 * t}) := by
    intro u₁ _ u₂ _ hne
    dsimp [AEDisjoint, Function.onFun]
    have hempty : ((U m) ⁻¹' {u₁} ∩
        (fun ω e ↦ E m e ω) ⁻¹' {E₀ | transmissionTime p α E₀ u₁ (v m) ≤ 2 * t}) ∩
        ((U m) ⁻¹' {u₂} ∩
          (fun ω e ↦ E m e ω) ⁻¹' {E₀ | transmissionTime p α E₀ u₂ (v m) ≤ 2 * t}) = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      exact hne (h1.symm.trans h2)
    change (P m) (((U m) ⁻¹' {u₁} ∩
        (fun ω e ↦ E m e ω) ⁻¹' {E₀ | transmissionTime p α E₀ u₁ (v m) ≤ 2 * t}) ∩
        ((U m) ⁻¹' {u₂} ∩
          (fun ω e ↦ E m e ω) ⁻¹' {E₀ | transmissionTime p α E₀ u₂ (v m) ≤ 2 * t})) = 0
    rw [hempty, measure_empty]
  have hnull_meas : ∀ u ∈ (Finset.univ : Finset (DiscreteTorus d m)),
      NullMeasurableSet ((U m) ⁻¹' {u} ∩
        (fun ω e ↦ E m e ω) ⁻¹' {E₀ | transmissionTime p α E₀ u (v m) ≤ 2 * t}) (P m) := fun u _ ↦
    ((measurableSet_singleton u).preimage (hU_meas m hm2)).nullMeasurableSet.inter
      ((hE m hm2).hasLaw_edgeSpaceMeasure.aemeasurable.nullMeasurable
        (measurableSet_le (measurable_transmissionTime p α u (v m)) measurable_const))
  have hdecomp : (P m).real {ω | transmissionTime p α (fun e ↦ E m e ω) (U m ω) (v m) ≤ 2 * t} =
      ((m ^ d : ℕ) : ℝ)⁻¹ * ∑ u : DiscreteTorus d m,
        (P m).real {ω | transmissionTime p α (fun e ↦ E m e ω) u (v m) ≤ 2 * t} := by
    rw [hset_eq]
    have hbi := measureReal_biUnion_finset₀ hdisj hnull_meas
    simp only [Finset.mem_univ, Set.iUnion_true] at hbi
    rw [hbi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have him := (hind m hm2).measure_inter_preimage_eq_mul {u}
      {E₀ | transmissionTime p α E₀ u (v m) ≤ 2 * t} (measurableSet_singleton u)
      (measurableSet_le (measurable_transmissionTime p α u (v m)) measurable_const)
    have hreal : (P m).real ((U m) ⁻¹' {u} ∩
          (fun ω e ↦ E m e ω) ⁻¹' {E₀ | transmissionTime p α E₀ u (v m) ≤ 2 * t}) =
        (P m).real {ω | U m ω = u} *
          (P m).real {ω | transmissionTime p α (fun e ↦ E m e ω) u (v m) ≤ 2 * t} := by
      rw [measureReal_def, measureReal_def, measureReal_def, him, ENNReal.toReal_mul]
      rfl
    rw [hreal, hU_unif m hm2 u]
  have havg := avg_prob_transmissionTime_le_two_mul_le hp α (hE m hm2) (v m)
    Finset.univ ht_nn
  rw [Finset.card_univ, card_discreteTorus] at havg
  have hle_univ : ((1 + 2 * t * torusRateSum d m p α) / ((m ^ d : ℕ) : ℝ)) *
        (Real.exp (torusRateSum d m p α * t)) ^ 2 ≤
      ((1 + (1 - δ) * Real.log ((m ^ d : ℕ) : ℝ)) / (((m ^ d : ℕ) : ℝ) - 1)) *
        (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) := by
    have h2t_R : 2 * t * torusRateSum d m p α = (1 - δ) * Real.log ((m ^ d : ℕ) : ℝ) := by
      dsimp [t]; field_simp [hR_pos.ne']
    have hexp_sq : (Real.exp (torusRateSum d m p α * t)) ^ 2 =
        (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) := by
      have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by positivity
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, Real.rpow_def_of_pos hn_pos]
      congr 1; dsimp [t]; field_simp [hR_pos.ne']
    rw [h2t_R, hexp_sq]
    have hsub_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((m ^ d : ℕ) : ℝ) := by exact_mod_cast hm_ge2
      linarith
    have hnum_nn : 0 ≤ 1 + (1 - δ) * Real.log ((m ^ d : ℕ) : ℝ) :=
      add_nonneg zero_le_one (mul_nonneg (by linarith) hlog_nn)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hnum_nn hsub_pos (by linarith)) (by positivity)
  rw [← h2t, hdecomp]
  exact havg.trans hle_univ

/-- Lower-tail convergence in probability for the typical distance between two uniformly random
distinct vertices `U m` and `V m` (Theorem `thrm:fpp` `typical`, Section 3.1 `sec-typical`). -/
theorem tendsto_prob_typical_distance_le_one_sub {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    {U V : ∀ m, Ω m → DiscreteTorus d m}
    (hUV : ∀ m : ℕ, 2 ≤ m → IsUniformDistinctPair (P m) (U m) (V m))
    (hind : ∀ m : ℕ, 2 ≤ m →
      IndepFun (fun ω ↦ (U m ω, V m ω)) (fun ω e ↦ E m e ω) (P m)) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω |
      transmissionTime p α (fun e ↦ E m e ω) (U m ω) (V m ω) ≤
        (1 - ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)}) atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < d := lt_of_le_of_lt hα₀ hαd
  have hd : 1 ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (fun h ↦ by simp [h] at hd_pos))
  suffices hsub : ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      Tendsto (fun m : ℕ ↦ (P m).real {ω |
        transmissionTime p α (fun e ↦ E m e ω) (U m ω) (V m ω) ≤
          (1 - δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)}) atTop (𝓝 0) by
    by_cases hε₁ : ε < 1
    · exact hsub hε hε₁
    · exact typical_distance_le_mono_eps hd hp (not_lt.mp hε₁) (hsub (by norm_num) (by norm_num))
  intro δ hδ₀ hδ₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_typical_tail_bound hd hδ₀ hδ₁) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm2
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hU_meas, hV_meas, hne_ae, hpair_prob⟩ := (isUniformDistinctPair_iff _ _ _).mp (hUV m hm2)
  let t : ℝ := ((1 - δ) / 2) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)
  have hm_ge2 : (2 : ℕ) ≤ m ^ d := le_trans hm2 (Nat.le_self_pow (by omega : d ≠ 0) m)
  have hlog_nn : 0 ≤ Real.log ((m ^ d : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m ^ d))
  have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm2 hp α
  have ht_nn : 0 ≤ t := mul_nonneg (by linarith) (div_nonneg hlog_nn hR_pos.le)
  have h2t : 2 * t = (1 - δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) := by
    dsimp [t]; ring
  let f : Ω m → DiscreteTorus d m × DiscreteTorus d m := fun ω ↦ (U m ω, V m ω)
  let g : Ω m → TorusEdge d m → ℝ := fun ω e ↦ E m e ω
  let off : Finset (DiscreteTorus d m × DiscreteTorus d m) := Finset.univ.offDiag
  have hae_set : {ω : Ω m | transmissionTime p α (g ω) (U m ω) (V m ω) ≤ 2 * t} =ᵐ[P m]
      ⋃ uv ∈ off, (f ⁻¹' {uv} ∩ g ⁻¹' {E₀ | transmissionTime p α E₀ uv.1 uv.2 ≤ 2 * t}) := by
    filter_upwards [hne_ae] with ω hne
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, off, Finset.mem_offDiag, Finset.mem_univ, true_and]
    constructor
    · intro hle
      refine ⟨(U m ω, V m ω), hne, rfl, ?_⟩
      simpa [g] using hle
    · rintro ⟨⟨u, v⟩, _, huv, hle⟩
      have hu : U m ω = u := congrArg Prod.fst huv
      have hv : V m ω = v := congrArg Prod.snd huv
      simpa [hu, hv, g] using hle
  have hdisj : (↑off : Set (DiscreteTorus d m × DiscreteTorus d m)).Pairwise
      (AEDisjoint (P m) on fun uv ↦
        f ⁻¹' {uv} ∩ g ⁻¹' {E₀ | transmissionTime p α E₀ uv.1 uv.2 ≤ 2 * t}) := by
    intro uv₁ _ uv₂ _ hne
    dsimp [AEDisjoint, Function.onFun]
    have hempty : (f ⁻¹' {uv₁} ∩ g ⁻¹' {E₀ | transmissionTime p α E₀ uv₁.1 uv₁.2 ≤ 2 * t}) ∩
        (f ⁻¹' {uv₂} ∩ g ⁻¹' {E₀ | transmissionTime p α E₀ uv₂.1 uv₂.2 ≤ 2 * t}) = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      exact hne (h1.symm.trans h2)
    change (P m) ((f ⁻¹' {uv₁} ∩ g ⁻¹' {E₀ | transmissionTime p α E₀ uv₁.1 uv₁.2 ≤ 2 * t}) ∩
        (f ⁻¹' {uv₂} ∩ g ⁻¹' {E₀ | transmissionTime p α E₀ uv₂.1 uv₂.2 ≤ 2 * t})) = 0
    rw [hempty, measure_empty]
  have hnull_meas : ∀ uv ∈ off, NullMeasurableSet
      (f ⁻¹' {uv} ∩ g ⁻¹' {E₀ | transmissionTime p α E₀ uv.1 uv.2 ≤ 2 * t}) (P m) := fun uv _ ↦
    ((measurableSet_singleton uv).preimage (hU_meas.prodMk hV_meas)).nullMeasurableSet.inter
      ((hE m hm2).hasLaw_edgeSpaceMeasure.aemeasurable.nullMeasurable
        (measurableSet_le (measurable_transmissionTime p α uv.1 uv.2) measurable_const))
  have hprob_eq : (P m).real {ω | transmissionTime p α (g ω) (U m ω) (V m ω) ≤ 2 * t} =
      ((m ^ d : ℕ) : ℝ)⁻¹ * ∑ v : DiscreteTorus d m,
        (((m ^ d : ℕ) : ℝ) - 1)⁻¹ * ∑ u ∈ Finset.univ.erase v,
          (P m).real {ω | transmissionTime p α (g ω) u v ≤ 2 * t} := by
    rw [measureReal_congr hae_set, measureReal_biUnion_finset₀ hdisj hnull_meas]
    have hprod_sum : ∑ uv ∈ off, (P m).real
          (f ⁻¹' {uv} ∩ g ⁻¹' {E₀ | transmissionTime p α E₀ uv.1 uv.2 ≤ 2 * t}) =
        ∑ v : DiscreteTorus d m, ∑ u ∈ Finset.univ.erase v,
          (1 / (((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ) - 1))) *
            (P m).real {ω | transmissionTime p α (g ω) u v ≤ 2 * t} := by
      have hterm : ∀ uv ∈ off, (P m).real
            (f ⁻¹' {uv} ∩ g ⁻¹' {E₀ | transmissionTime p α E₀ uv.1 uv.2 ≤ 2 * t}) =
          (1 / (((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ) - 1))) *
            (P m).real {ω | transmissionTime p α (g ω) uv.1 uv.2 ≤ 2 * t} := fun uv huv ↦ by
        have hne : uv.1 ≠ uv.2 := (Finset.mem_offDiag.mp huv).2.2
        have him := (hind m hm2).measure_inter_preimage_eq_mul {uv}
          {E₀ | transmissionTime p α E₀ uv.1 uv.2 ≤ 2 * t} (measurableSet_singleton uv)
          (measurableSet_le (measurable_transmissionTime p α uv.1 uv.2) measurable_const)
        have hset_uv : f ⁻¹' {uv} = {ω | U m ω = uv.1 ∧ V m ω = uv.2} := by
          ext ω; simp [f, Prod.ext_iff]
        have hreal : (P m).real
              (f ⁻¹' {uv} ∩ g ⁻¹' {E₀ | transmissionTime p α E₀ uv.1 uv.2 ≤ 2 * t}) =
            (P m).real {ω | U m ω = uv.1 ∧ V m ω = uv.2} *
              (P m).real {ω | transmissionTime p α (g ω) uv.1 uv.2 ≤ 2 * t} := by
          rw [measureReal_def, measureReal_def, measureReal_def, him, ENNReal.toReal_mul, hset_uv]
          rfl
        rw [hreal, hpair_prob uv.1 uv.2 hne]
        push_cast; rfl
      have hsig : ∑ v : DiscreteTorus d m, ∑ u ∈ Finset.univ.erase v,
            (1 / (((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ) - 1))) *
              (P m).real {ω | transmissionTime p α (g ω) u v ≤ 2 * t} =
          ∑ x ∈ (Finset.univ : Finset (DiscreteTorus d m)).sigma
              (fun v ↦ Finset.univ.erase v),
            (1 / (((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ) - 1))) *
              (P m).real {ω | transmissionTime p α (g ω) x.2 x.1 ≤ 2 * t} :=
        Finset.sum_sigma' Finset.univ (fun v ↦ Finset.univ.erase v) fun v u ↦
          (1 / (((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ) - 1))) *
            (P m).real {ω | transmissionTime p α (g ω) u v ≤ 2 * t}
      rw [Finset.sum_congr rfl hterm, hsig]
      refine Finset.sum_bij (fun uv _ ↦ ⟨uv.2, uv.1⟩) ?_ ?_ ?_ ?_
      · intro uv huv
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_univ uv.2, Finset.mem_erase.mpr
          ⟨(Finset.mem_offDiag.mp huv).2.2, Finset.mem_univ uv.1⟩⟩
      · intro _ _ _ _ h
        exact Prod.ext (congrArg Sigma.snd h) (congrArg Sigma.fst h)
      · rintro ⟨v, u⟩ hvu
        rw [Finset.mem_sigma] at hvu
        exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v,
          (Finset.mem_erase.mp hvu.2).1⟩, rfl⟩
      · intro _ _; rfl
    have hm_ne : ((m ^ d : ℕ) : ℝ) ≠ 0 := by positivity
    have hsub_ne : ((m ^ d : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ ((m ^ d : ℕ) : ℝ) := by exact_mod_cast hm_ge2
      linarith
    rw [hprod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    field_simp [hm_ne, hsub_ne]
  have havg_v : ∀ v : DiscreteTorus d m,
      (((m ^ d : ℕ) : ℝ) - 1)⁻¹ * ∑ u ∈ Finset.univ.erase v,
        (P m).real {ω | transmissionTime p α (g ω) u v ≤ 2 * t} ≤
      ((1 + (1 - δ) * Real.log ((m ^ d : ℕ) : ℝ)) / (((m ^ d : ℕ) : ℝ) - 1)) *
        (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) := fun v ↦ by
    have hbound := avg_prob_transmissionTime_le_two_mul_le hp α (hE m hm2) v
      (Finset.univ.erase v) ht_nn
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, card_discreteTorus,
      Nat.cast_sub (by omega : 1 ≤ m ^ d), Nat.cast_one] at hbound
    have h2t_R : 2 * t * torusRateSum d m p α = (1 - δ) * Real.log ((m ^ d : ℕ) : ℝ) := by
      dsimp [t]; field_simp [hR_pos.ne']
    have hexp_sq : (Real.exp (torusRateSum d m p α * t)) ^ 2 =
        (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) := by
      have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by positivity
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, Real.rpow_def_of_pos hn_pos]
      congr 1; dsimp [t]; field_simp [hR_pos.ne']
    rwa [h2t_R, hexp_sq] at hbound
  rw [← h2t, hprob_eq]
  calc ((m ^ d : ℕ) : ℝ)⁻¹ * ∑ v : DiscreteTorus d m,
        (((m ^ d : ℕ) : ℝ) - 1)⁻¹ * ∑ u ∈ Finset.univ.erase v,
          (P m).real {ω | transmissionTime p α (g ω) u v ≤ 2 * t}
      ≤ ((m ^ d : ℕ) : ℝ)⁻¹ * ∑ _v : DiscreteTorus d m,
          ((1 + (1 - δ) * Real.log ((m ^ d : ℕ) : ℝ)) / (((m ^ d : ℕ) : ℝ) - 1)) *
            (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ havg_v v) (by positivity)
    _ = ((1 + (1 - δ) * Real.log ((m ^ d : ℕ) : ℝ)) / (((m ^ d : ℕ) : ℝ) - 1)) *
          (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) := by
        rw [Finset.sum_const, Finset.card_univ, card_discreteTorus, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]

end Papers.arxiv_2311_16088
