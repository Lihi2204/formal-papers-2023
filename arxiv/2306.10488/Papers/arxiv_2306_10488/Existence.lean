module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.Energy

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Existence of Energy-Maximizing Polygons and Non-Extensible Closed Curves

Formalization of the existence of maximizers for pairwise interaction energies `E^f_n` and
power-type energies `E^\alpha_n` over `n`-vertex polygons with unit-bounded edges and over
non-extensible closed curves in `ℝ³`, from Shiu-Yuen Cheng and Zhongzi Wang, *Distributions of
points on non-extensible closed curves in $\mathbb{R}^3$ realizing maximum energies*
(`arXiv:2306.10488`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».exists_max_pairEnergyWithBot_polygon`: existence of a polygon in `ℝ³`
  with unit-bounded edges maximizing `pairEnergyWithBot f` for any continuous monotone kernel
  `f : (0, ∞) → ℝ`.
* `Papers.«arxiv-2306.10488».exists_max_pairEnergyWithBot_curve`: existence of a
  `NonExtensibleClosedCurve n` (`1 ≤ n`) maximizing `pairEnergyWithBot f`.
* `Papers.«arxiv-2306.10488».exists_max_powerEnergyWithBot_polygon`: existence of an `n`-gon in
  `ℝ³` with unit-bounded edges maximizing `powerEnergyWithBot α`.
* `Papers.«arxiv-2306.10488».exists_max_powerEnergyWithBot_curve`: existence of a
  `NonExtensibleClosedCurve n` (`1 ≤ n`) maximizing `powerEnergyWithBot α`.

## Source correspondence

* Section 2 (`Cheng-Wang_4.tex`, lines 291–349): Theorem 2.1 (`\label{exist1}`), formalized for
  both unit-bounded polygons (`exists_max_pairEnergyWithBot_polygon`) and non-extensible closed
  curves (`exists_max_pairEnergyWithBot_curve`).
* Section 2 (`Cheng-Wang_4.tex`, lines 353–358): Corollary 2.2 (`\label{exist}`), formalized for
  both unit-bounded polygons (`exists_max_powerEnergyWithBot_polygon`) and non-extensible closed
  curves (`exists_max_powerEnergyWithBot_curve`).

-/

public section

open Filter Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_2306_10488

/-! ### Compact Grounded Configuration Space -/

section ConfigurationSpace

/-- Grounded configuration set `B ⊂ (ℝ³)^n`: vertex configurations with `x 0 = 0` and all
consecutive edge lengths at most `1`. -/
private def groundedUnitEdgeSet {n : ℕ} (hn : 1 ≤ n) :
    Set (Fin n → EuclideanSpace ℝ (Fin 3)) :=
  {x | x ⟨0, by omega⟩ = 0 ∧ ∀ i : Fin n, dist (x i) (x (finRotate n i)) ≤ 1}

/-- Along any vertex tuple with consecutive distances at most `1`, the distance between vertices
`p` and `q` with `p.val ≤ q.val` is bounded by `q.val - p.val`. -/
private lemma dist_le_sub_of_unitSteps {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hstep : ∀ i : Fin n, dist (x i) (x (finRotate n i)) ≤ 1) :
    ∀ {p q : Fin n}, p.val ≤ q.val → dist (x p) (x q) ≤ ((q.val - p.val : ℕ) : ℝ) := by
  have haux : ∀ (d : ℕ) (p q : Fin n), p.val + d = q.val → dist (x p) (x q) ≤ (d : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro p q hpq
      have hEq : p = q := Fin.ext (by omega)
      simp [hEq]
    | succ d ih =>
      intro p q hpq
      let r : Fin n := ⟨p.val + d, by omega⟩
      have hr_rot : finRotate n r = q := by
        ext
        rw [Fin.coe_finRotate_of_add_one_lt (by dsimp [r]; omega)]
        dsimp [r]
        omega
      have hpr : dist (x p) (x r) ≤ (d : ℝ) := ih p r rfl
      have hrq : dist (x r) (x q) ≤ 1 := by
        rw [← hr_rot]
        exact hstep r
      have htri := dist_triangle (x p) (x r) (x q)
      push_cast
      linarith
  intro p q hpq
  exact haux (q.val - p.val) p q (by omega)

/-- Any two vertices in a unit-step configuration of `n ≥ 1` points are at distance at most
`n - 1`. -/
private lemma dist_le_pred_of_unitSteps {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hstep : ∀ i : Fin n, dist (x i) (x (finRotate n i)) ≤ 1) (p q : Fin n) :
    dist (x p) (x q) ≤ ((n - 1 : ℕ) : ℝ) := by
  wlog hle : p.val ≤ q.val generalizing p q
  · rw [dist_comm]
    exact this q p (le_of_not_ge hle)
  refine (dist_le_sub_of_unitSteps hstep hle).trans ?_
  have hsub : q.val - p.val ≤ n - 1 := by omega
  exact_mod_cast hsub

/-- Every vertex of `x ∈ groundedUnitEdgeSet hn` has distance at most `n` from the origin. -/
private lemma dist_zero_le_of_mem_groundedUnitEdgeSet {n : ℕ} {hn : 1 ≤ n}
    {x : Fin n → EuclideanSpace ℝ (Fin 3)} (hx : x ∈ groundedUnitEdgeSet hn) (i : Fin n) :
    dist (x i) 0 ≤ (n : ℝ) := by
  rw [← hx.1, dist_comm]
  refine (dist_le_pred_of_unitSteps hn hx.2 ⟨0, by omega⟩ i).trans ?_
  exact_mod_cast (Nat.sub_le n 1)

/-- The grounded configuration space `groundedUnitEdgeSet hn` is closed in `(ℝ³)^n`. -/
private lemma isClosed_groundedUnitEdgeSet {n : ℕ} (hn : 1 ≤ n) :
    IsClosed (groundedUnitEdgeSet hn) := by
  have hEq : groundedUnitEdgeSet hn =
      {x : Fin n → EuclideanSpace ℝ (Fin 3) | x ⟨0, by omega⟩ = 0} ∩
        ⋂ i : Fin n, {x : Fin n → EuclideanSpace ℝ (Fin 3) |
          dist (x i) (x (finRotate n i)) ≤ 1} := by
    ext x
    simp [groundedUnitEdgeSet]
  rw [hEq]
  refine (isClosed_eq (continuous_apply (⟨0, by omega⟩ : Fin n)) continuous_const).inter ?_
  refine isClosed_iInter fun i ↦ ?_
  exact isClosed_le
    ((continuous_apply i).dist (continuous_apply (finRotate n i))) continuous_const

/-- The grounded configuration space `groundedUnitEdgeSet hn` is compact by Heine–Borel. -/
private lemma isCompact_groundedUnitEdgeSet {n : ℕ} (hn : 1 ≤ n) :
    IsCompact (groundedUnitEdgeSet hn) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_groundedUnitEdgeSet hn) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → EuclideanSpace ℝ (Fin 3)))
    (r := (n : ℝ))).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff (Nat.cast_nonneg n)]
  intro i
  exact dist_zero_le_of_mem_groundedUnitEdgeSet hx i

/-- Every polygon with unit-bounded edges translates isometrically into `groundedUnitEdgeSet hn`
with the same pairwise energy. -/
private lemma exists_mem_groundedUnitEdgeSet_eq_pairEnergyWithBot {n : ℕ} (hn : 1 ≤ n)
    (f : ℝ → ℝ) {q : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hq : IsUnitBoundedEdges q) :
    ∃ x ∈ groundedUnitEdgeSet hn,
      pairEnergyWithBot f ⟨x⟩ = pairEnergyWithBot f q := by
  let τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun v ↦ v - q ⟨0, by omega⟩
  have hτ : Isometry τ := Isometry.of_dist_eq fun a b ↦ dist_sub_right a b (q ⟨0, by omega⟩)
  refine ⟨fun i ↦ τ (q i), ⟨sub_self _, fun i ↦ ?_⟩, ?_⟩
  · rw [hτ.dist_eq]
    have hi := isUnitBoundedEdges_iff.mp hq i
    rwa [Polygon.edgeLength_def] at hi
  · have hmap : (⟨fun i ↦ τ (q i)⟩ : Polygon (EuclideanSpace ℝ (Fin 3)) n) = q.map τ :=
      Polygon.ext fun i ↦ (Polygon.map_apply τ q i).symm
    rw [hmap, pairEnergyWithBot_map_isometry hτ]

end ConfigurationSpace

/-! ### Continuous Extension and Bounded-Below / Unbounded-Below Cases -/

section ExistenceCases

/-- Continuous extension of a continuous monotone function `f : (0, ∞) → ℝ` that is bounded below
to `[0, ∞)` by assigning `sInf (f '' Ioi 0)` at `0`. -/
private lemma continuousOn_extendZero_of_bddBelow {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0)) (hmono : MonotoneOn f (Set.Ioi 0))
    (hbdd : BddBelow (f '' Set.Ioi 0)) :
    ContinuousOn (fun x : ℝ ↦ if 0 < x then f x else sInf (f '' Set.Ioi 0)) (Set.Ici 0) := by
  set c : ℝ := sInf (f '' Set.Ioi 0)
  set f₀ : ℝ → ℝ := fun x ↦ if 0 < x then f x else c
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxpos
  · rw [ContinuousWithinAt]
    have hf0 : f₀ 0 = c := by simp [f₀]
    rw [hf0, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hne : (f '' Set.Ioi 0).Nonempty := ⟨f 1, 1, zero_lt_one, rfl⟩
    obtain ⟨_, ⟨δ, hδpos, rfl⟩, hδlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right c hε)
    refine ⟨δ, hδpos, fun t ht htdist ↦ ?_⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | htpos
    · simpa [f₀] using hε
    · have htlt : t < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos htpos] at htdist
        exact htdist
      have hlow : c ≤ f t := csInf_le hbdd ⟨t, htpos, rfl⟩
      have hhigh : f t < c + ε := (hmono htpos hδpos htlt.le).trans_lt hδlt
      have hft : f₀ t = f t := ite_eq_left_iff.mpr fun h ↦ absurd htpos h
      rw [hft, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
      linarith
  · have hcontAt : ContinuousAt f x := hcont.continuousAt (Ioi_mem_nhds hxpos)
    have heq : f₀ =ᶠ[𝓝 x] f :=
      Filter.eventually_of_mem (Ioi_mem_nhds hxpos) fun y hy ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hy h
    exact (hcontAt.congr heq.symm).continuousWithinAt

/-- When `f '' Ioi 0` is bounded below, `pairEnergyWithBot f` agrees everywhere with the coercion
of `pairEnergy` for the zero-extended kernel. -/
private lemma pairEnergyWithBot_eq_coe_extendZero_of_bddBelow {P : Type*} [PseudoMetricSpace P]
    {n : ℕ} {f : ℝ → ℝ} (hbdd : BddBelow (f '' Set.Ioi 0)) (poly : Polygon P n) :
    pairEnergyWithBot f poly =
      (pairEnergy (fun x : ℝ ↦ if 0 < x then f x else sInf (f '' Set.Ioi 0)) poly :
        WithBot ℝ) := by
  let f₀ : ℝ → ℝ := fun x ↦ if 0 < x then f x else sInf (f '' Set.Ioi 0)
  rw [pairEnergyWithBot_def, pairEnergy_def]
  change (∑ p : Fin n, ∑ q ∈ Finset.Ioi p, Polygon.evalIoiWithBot f (dist (poly p) (poly q))) =
    ((∑ p : Fin n, ∑ q ∈ Finset.Ioi p, f₀ (dist (poly p) (poly q)) : ℝ) : WithBot ℝ)
  rw [WithBot.coe_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [WithBot.coe_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rcases eq_or_lt_of_le (dist_nonneg (x := poly p) (y := poly q)) with h0 | hpos
  · rw [← h0, Polygon.evalIoiWithBot_of_nonpos_of_bddBelow f le_rfl hbdd]
    simp [f₀]
  · rw [Polygon.evalIoiWithBot_of_pos f hpos]
    simp [f₀, hpos]

/-- Existence of a maximizing grounded configuration when `f '' Ioi 0` is bounded below. -/
private lemma exists_max_grounded_of_bddBelow {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0)) (hmono : MonotoneOn f (Set.Ioi 0))
    (hbdd : BddBelow (f '' Set.Ioi 0)) :
    ∃ x ∈ groundedUnitEdgeSet hn, ∀ y ∈ groundedUnitEdgeSet hn,
      pairEnergyWithBot f ⟨y⟩ ≤ pairEnergyWithBot f ⟨x⟩ := by
  let f₀ : ℝ → ℝ := fun t ↦ if 0 < t then f t else sInf (f '' Set.Ioi 0)
  have hf₀_cont : ContinuousOn f₀ (Set.Ici 0) :=
    continuousOn_extendZero_of_bddBelow hcont hmono hbdd
  have hE_cont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin 3) ↦ pairEnergy f₀ ⟨x⟩) := by
    have hfun : (fun x : Fin n → EuclideanSpace ℝ (Fin 3) ↦ pairEnergy f₀ ⟨x⟩) =
        fun x ↦ ∑ p : Fin n, ∑ q ∈ Finset.Ioi p, f₀ (dist (x p) (x q)) := by
      funext x
      rw [pairEnergy_def]
    rw [hfun]
    refine continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦ ?_
    exact hf₀_cont.comp_continuous ((continuous_apply p).dist (continuous_apply q))
      fun _ ↦ dist_nonneg
  have hne : (groundedUnitEdgeSet hn).Nonempty :=
    ⟨0, rfl, fun _ ↦ by simp⟩
  obtain ⟨x, hx_mem, hx_max⟩ :=
    (isCompact_groundedUnitEdgeSet hn).exists_isMaxOn hne hE_cont.continuousOn
  refine ⟨x, hx_mem, fun y hy ↦ ?_⟩
  rw [pairEnergyWithBot_eq_coe_extendZero_of_bddBelow hbdd,
    pairEnergyWithBot_eq_coe_extendZero_of_bddBelow hbdd]
  exact WithBot.coe_le_coe.mpr (hx_max hy)

/-- If `f` is monotone on `(0, ∞)` and `f '' Ioi 0` is not bounded below, then for any real target
`T` there exists `ε ∈ (0, 1)` with `f ε < T`. -/
private lemma exists_pos_lt_one_apply_lt_of_not_bddBelow {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Ioi 0)) (hnb : ¬ BddBelow (f '' Set.Ioi 0)) (T : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ f ε < T := by
  have hlt : ∃ t : ℝ, 0 < t ∧ f t < T := by
    by_contra h
    push Not at h
    apply hnb
    refine ⟨T, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  obtain ⟨t, htpos, hft⟩ := hlt
  refine ⟨min t (1 / 2), lt_min htpos (by norm_num),
    (min_le_right t (1 / 2)).trans_lt (by norm_num), ?_⟩
  exact (hmono (lt_min htpos (by norm_num)) htpos (min_le_left t (1 / 2))).trans_lt hft

/-- Existence of a maximizing grounded configuration when `2 ≤ n` and `f '' Ioi 0` is not bounded
below, obtained by restricting to the compact well-separated subset `B_ε`. -/
private lemma exists_max_grounded_of_not_bddBelow {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0)) (hmono : MonotoneOn f (Set.Ioi 0))
    (hnb : ¬ BddBelow (f '' Set.Ioi 0)) :
    ∃ x ∈ groundedUnitEdgeSet (by omega : 1 ≤ n),
      ∀ y ∈ groundedUnitEdgeSet (by omega : 1 ≤ n),
        pairEnergyWithBot f ⟨y⟩ ≤ pairEnergyWithBot f ⟨x⟩ := by
  have hn1 : 1 ≤ n := by omega
  let x₀ : Fin n → EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ unitRegularSpace n i - unitRegularSpace n ⟨0, by omega⟩
  have hτ₀ :
      Isometry (fun v : EuclideanSpace ℝ (Fin 3) ↦ v - unitRegularSpace n ⟨0, by omega⟩) :=
    Isometry.of_dist_eq fun a b ↦ dist_sub_right a b (unitRegularSpace n ⟨0, by omega⟩)
  have hx₀_mem : x₀ ∈ groundedUnitEdgeSet hn1 := by
    refine ⟨sub_self _, fun i ↦ ?_⟩
    dsimp [x₀]
    rw [hτ₀.dist_eq]
    have hedge := edgeLength_unitRegularSpace hn i
    rw [Polygon.edgeLength_def] at hedge
    exact hedge.le
  have hx₀_sep : ∀ p q : Fin n, p ≠ q → 1 ≤ dist (x₀ p) (x₀ q) := fun p q hpq ↦ by
    dsimp [x₀]
    rw [hτ₀.dist_eq]
    exact one_le_dist_unitRegularSpace hn hpq
  let K : ℝ := f ((n - 1 : ℕ) : ℝ)
  let M : ℝ := ∑ p : Fin n, ((Finset.Ioi p).card : ℝ)
  have hpred_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨ε, hεpos, hεlt1, hfε⟩ := exists_pos_lt_one_apply_lt_of_not_bddBelow hmono hnb
    (pairEnergy f ⟨x₀⟩ - (M - 1) * K)
  let Bε : Set (Fin n → EuclideanSpace ℝ (Fin 3)) :=
    groundedUnitEdgeSet hn1 ∩
      ⋂ (p : Fin n) (q : Fin n) (_ : p < q),
        {x : Fin n → EuclideanSpace ℝ (Fin 3) | ε ≤ dist (x p) (x q)}
  have hBε_closed : IsClosed Bε := by
    refine (isClosed_groundedUnitEdgeSet hn1).inter ?_
    refine isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le continuous_const ((continuous_apply p).dist (continuous_apply q))
  have hBε_compact : IsCompact Bε :=
    (isCompact_groundedUnitEdgeSet hn1).of_isClosed_subset hBε_closed Set.inter_subset_left
  have hx₀_Bε : x₀ ∈ Bε := by
    refine ⟨hx₀_mem, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro p q hpq
    exact hεlt1.le.trans (hx₀_sep p q hpq.ne)
  have hE_cont :
      ContinuousOn (fun x : Fin n → EuclideanSpace ℝ (Fin 3) ↦ pairEnergy f ⟨x⟩) Bε := by
    have hfun : (fun x : Fin n → EuclideanSpace ℝ (Fin 3) ↦ pairEnergy f ⟨x⟩) =
        fun x ↦ ∑ p : Fin n, ∑ q ∈ Finset.Ioi p, f (dist (x p) (x q)) := by
      funext x
      rw [pairEnergy_def]
    rw [hfun]
    refine continuousOn_finsetSum _ fun p _ ↦ continuousOn_finsetSum _ fun q hq ↦ ?_
    refine hcont.comp ((continuous_apply p).dist (continuous_apply q)).continuousOn fun x hx ↦ ?_
    have hge : ε ≤ dist (x p) (x q) := by
      have hmem := hx.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hmem
      exact hmem p q (Finset.mem_Ioi.mp hq)
    exact lt_of_lt_of_le hεpos hge
  obtain ⟨x, hx_Bε, hx_max⟩ := hBε_compact.exists_isMaxOn ⟨x₀, hx₀_Bε⟩ hE_cont
  have hpos_of_Bε : ∀ {y : Fin n → EuclideanSpace ℝ (Fin 3)}, y ∈ Bε →
      ∀ p q : Fin n, p < q → 0 < dist (y p) (y q) := fun {y} hy p q hpq ↦ by
    have hmem := hy.2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hmem
    exact lt_of_lt_of_le hεpos (hmem p q hpq)
  have hx_coe : pairEnergyWithBot f ⟨x⟩ = (pairEnergy f ⟨x⟩ : WithBot ℝ) :=
    pairEnergyWithBot_eq_coe_of_pos f (hpos_of_Bε hx_Bε)
  refine ⟨x, hx_Bε.1, fun y hy ↦ ?_⟩
  by_cases hy_Bε : y ∈ Bε
  · rw [pairEnergyWithBot_eq_coe_of_pos f (hpos_of_Bε hy_Bε), hx_coe]
    exact WithBot.coe_le_coe.mpr (hx_max hy_Bε)
  · by_cases hy_pos : ∀ p q : Fin n, p < q → 0 < dist (y p) (y q)
    · have hex : ∃ p₀ q₀ : Fin n, p₀ < q₀ ∧ dist (y p₀) (y q₀) < ε := by
        by_contra hall
        push Not at hall
        apply hy_Bε
        refine ⟨hy, ?_⟩
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        exact hall
      obtain ⟨p₀, q₀, hp₀q₀, hdlt⟩ := hex
      have hterm_le : ∀ (p : Fin n) (q : Fin n), q ∈ Finset.Ioi p →
          f (dist (y p) (y q)) ≤ K + if p = p₀ ∧ q = q₀ then f ε - K else 0 := fun p q hq ↦ by
        have hpq : p < q := Finset.mem_Ioi.mp hq
        have hdp : 0 < dist (y p) (y q) := hy_pos p q hpq
        split_ifs with hmatch
        · rcases hmatch with ⟨rfl, rfl⟩
          have hle : f (dist (y p) (y q)) ≤ f ε := hmono hdp hεpos hdlt.le
          linarith
        · have hle : dist (y p) (y q) ≤ ((n - 1 : ℕ) : ℝ) :=
            dist_le_pred_of_unitSteps hn1 hy.2 p q
          have hfK : f (dist (y p) (y q)) ≤ K := hmono hdp hpred_pos hle
          linarith
      have hsum_le : pairEnergy f ⟨y⟩ ≤ f ε + (M - 1) * K := by
        rw [pairEnergy_def]
        have h1 : (∑ p : Fin n, ∑ q ∈ Finset.Ioi p, f (dist (y p) (y q))) ≤
            ∑ p : Fin n, ∑ q ∈ Finset.Ioi p, (K + if p = p₀ ∧ q = q₀ then f ε - K else 0) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q hq ↦ hterm_le p q hq
        have hconst : (∑ p : Fin n, ∑ _q ∈ Finset.Ioi p, K) = M * K := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, M]
        have hdelta : (∑ p : Fin n, ∑ q ∈ Finset.Ioi p,
            if p = p₀ ∧ q = q₀ then f ε - K else 0) = f ε - K := by
          have hinner : ∀ p : Fin n,
              (∑ q ∈ Finset.Ioi p, if p = p₀ ∧ q = q₀ then f ε - K else 0) =
                if p = p₀ then f ε - K else 0 := fun p ↦ by
            by_cases hp : p = p₀
            · subst hp
              simp [Finset.mem_Ioi.mpr hp₀q₀]
            · simp [hp]
          simp_rw [hinner]
          simp
        calc
          (∑ p : Fin n, ∑ q ∈ Finset.Ioi p, f (dist (y p) (y q)))
              ≤ ∑ p : Fin n, ∑ q ∈ Finset.Ioi p,
                  (K + if p = p₀ ∧ q = q₀ then f ε - K else 0) := h1
          _ = (∑ p : Fin n, ∑ _q ∈ Finset.Ioi p, K) +
                ∑ p : Fin n, ∑ q ∈ Finset.Ioi p,
                  if p = p₀ ∧ q = q₀ then f ε - K else 0 := by
              simp_rw [Finset.sum_add_distrib]
          _ = M * K + (f ε - K) := by rw [hconst, hdelta]
          _ = f ε + (M - 1) * K := by ring
      have hlt_x₀ : pairEnergy f ⟨y⟩ < pairEnergy f ⟨x₀⟩ := by linarith
      have hle_x : pairEnergy f ⟨y⟩ ≤ pairEnergy f ⟨x⟩ :=
        hlt_x₀.le.trans (hx_max hx₀_Bε)
      rw [pairEnergyWithBot_eq_coe_of_pos f hy_pos, hx_coe]
      exact WithBot.coe_le_coe.mpr hle_x
    · push Not at hy_pos
      obtain ⟨p₁, q₁, hp₁q₁, hdle⟩ := hy_pos
      have hbot : pairEnergyWithBot f ⟨y⟩ = ⊥ := by
        rw [pairEnergyWithBot_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hp₁q₁),
          Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow f hdle hnb,
          WithBot.bot_add, WithBot.bot_add]
      rw [hbot]
      exact bot_le

end ExistenceCases

/-! ### Main Existence Theorems -/

section MainTheorems

/-- For every continuous monotone kernel `f : (0, ∞) → ℝ` and every `n : ℕ`, there exists an
`n`-gon in `ℝ³` with unit-bounded edges maximizing `pairEnergyWithBot f`. -/
theorem exists_max_pairEnergyWithBot_polygon (n : ℕ) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0)) (hmono : MonotoneOn f (Set.Ioi 0)) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges poly ∧
      ∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges q →
        pairEnergyWithBot f q ≤ pairEnergyWithBot f poly := by
  by_cases hn2 : 2 ≤ n
  · have hn1 : 1 ≤ n := by omega
    have hground : ∃ x ∈ groundedUnitEdgeSet hn1, ∀ y ∈ groundedUnitEdgeSet hn1,
        pairEnergyWithBot f ⟨y⟩ ≤ pairEnergyWithBot f ⟨x⟩ := by
      by_cases hbdd : BddBelow (f '' Set.Ioi 0)
      · exact exists_max_grounded_of_bddBelow hn1 hcont hmono hbdd
      · exact exists_max_grounded_of_not_bddBelow hn2 hcont hmono hbdd
    obtain ⟨x, hx_mem, hx_max⟩ := hground
    refine ⟨⟨x⟩, isUnitBoundedEdges_iff.mpr fun i ↦ by
      rw [Polygon.edgeLength_def]; exact hx_mem.2 i, fun q hq ↦ ?_⟩
    obtain ⟨y, hy_mem, hy_eq⟩ :=
      exists_mem_groundedUnitEdgeSet_eq_pairEnergyWithBot hn1 f hq
    rw [← hy_eq]
    exact hx_max y hy_mem
  · refine ⟨⟨fun _ ↦ 0⟩, isUnitBoundedEdges_iff.mpr fun i ↦ by
      rw [Polygon.edgeLength_def]; simp, fun q _ ↦ ?_⟩
    have hzero : ∀ poly : Polygon (EuclideanSpace ℝ (Fin 3)) n,
        pairEnergyWithBot f poly = 0 := fun poly ↦ by
      rw [pairEnergyWithBot_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hempty : Finset.Ioi p = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
          have hlt := Fin.lt_def.mp (Finset.mem_Ioi.mp hr)
          omega
      simp [hempty]
    rw [hzero q, hzero]

/-- For every continuous monotone kernel `f : (0, ∞) → ℝ` and every `1 ≤ n`, there exists a
non-extensible closed curve of length `n` in `ℝ³` maximizing `pairEnergyWithBot f`. -/
theorem exists_max_pairEnergyWithBot_curve {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0)) (hmono : MonotoneOn f (Set.Ioi 0)) :
    ∃ γ : NonExtensibleClosedCurve n,
      ∀ δ : NonExtensibleClosedCurve n,
        pairEnergyWithBot f δ.toPolygon ≤ pairEnergyWithBot f γ.toPolygon := by
  obtain ⟨poly, hpoly_edge, hpoly_max⟩ := exists_max_pairEnergyWithBot_polygon n hcont hmono
  obtain ⟨γ, hγ_poly, _⟩ := exists_nonExtensibleClosedCurve_toPolygon_eq hn hpoly_edge
  refine ⟨γ, fun δ ↦ ?_⟩
  rw [hγ_poly]
  exact hpoly_max δ.toPolygon δ.isUnitBoundedEdges

/-- For every real exponent `α` and every `n : ℕ`, there exists an `n`-gon in `ℝ³` with
unit-bounded edges maximizing `powerEnergyWithBot α`. -/
theorem exists_max_powerEnergyWithBot_polygon (n : ℕ) (α : ℝ) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges poly ∧
      ∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges q →
        powerEnergyWithBot α q ≤ powerEnergyWithBot α poly := by
  simp_rw [powerEnergyWithBot_def]
  exact exists_max_pairEnergyWithBot_polygon n (continuousOn_powerKernel α)
    (monotoneOn_powerKernel α)

/-- For every real exponent `α` and every `1 ≤ n`, there exists a non-extensible closed curve of
length `n` in `ℝ³` maximizing `powerEnergyWithBot α`. -/
theorem exists_max_powerEnergyWithBot_curve {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    ∃ γ : NonExtensibleClosedCurve n,
      ∀ δ : NonExtensibleClosedCurve n,
        powerEnergyWithBot α δ.toPolygon ≤ powerEnergyWithBot α γ.toPolygon := by
  simp_rw [powerEnergyWithBot_def]
  exact exists_max_pairEnergyWithBot_curve hn (continuousOn_powerKernel α)
    (monotoneOn_powerKernel α)

end MainTheorems

end Papers.arxiv_2306_10488
