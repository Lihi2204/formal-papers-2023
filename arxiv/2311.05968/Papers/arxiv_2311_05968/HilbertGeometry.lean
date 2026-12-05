module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_05968/README.md.
-/

public import PaperLib.Geometry.Horofunction.Visual
public import PaperLib.Geometry.Metric.Busemann
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Planar Hilbert Geometry and Euclidean Geodesic Segments

This module formalizes the Hilbert cross-ratio metric $d_{\mathcal{H}}$ on a bounded open convex
domain $U \subset \mathbb{C}$ (following Papadopoulos, *Metric Spaces, Convexity and Nonpositive
Curvature*, Ch. 5, §6, as used in Section 5 of `arXiv:2311.05968`):
- `BoundedOpenConvexDomain`, ray-frontier intersection times `rayExitTime`, and the
  `MetricSpace (HilbertPoint U)` instance via cross-ratio monotonicity on planar chords.
- Homeomorphism `hilbertPointHomeomorph : HilbertPoint U ≃ₜ ↥U.carrier` between the Hilbert
  metric topology and the Euclidean subspace topology.
- Euclidean segments in $U$ as Hilbert geodesics (`TauCeti.IsGeodesicSegment`),
  `TauCeti.IsGeodesicSpace (HilbertPoint U)`, and geodesic segment concatenation.

Boundary divergence and non-uniqueness of geodesics are proved in `HilbertBoundary.lean`.
All declarations are proved under standard Lean axioms.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_05968

/-! ### Bounded open convex planar domains and ray-frontier intersections -/

/-- A nonempty bounded open convex subset of the complex plane $\mathbb{C}$. -/
structure BoundedOpenConvexDomain where
  /-- The underlying open convex subset of $\mathbb{C}$. -/
  carrier : Set ℂ
  /-- The domain is open in $\mathbb{C}$. -/
  isOpen : IsOpen carrier
  /-- The domain is convex over $\mathbb{R}$. -/
  convex : Convex ℝ carrier
  /-- The domain is bounded in $\mathbb{C}$. -/
  isBounded : Bornology.IsBounded carrier
  /-- The domain is nonempty. -/
  nonempty : carrier.Nonempty

/-- Points of a bounded open convex planar domain `U`, equipped with the Hilbert metric. -/
@[ext]
structure HilbertPoint (U : BoundedOpenConvexDomain) where
  /-- The underlying point in $\mathbb{C}$. -/
  val : ℂ
  /-- Membership in `U.carrier`. -/
  mem : val ∈ U.carrier

namespace HilbertPoint

variable {U : BoundedOpenConvexDomain}

/-- The underlying coordinate projection `HilbertPoint U → ℂ` is injective. -/
theorem val_injective : Function.Injective (HilbertPoint.val : HilbertPoint U → ℂ) :=
  fun _ _ h ↦ HilbertPoint.ext h

/-- Distinct points of `HilbertPoint U` have distinct complex coordinates. -/
theorem val_ne_of_ne {x y : HilbertPoint U} (h : x ≠ y) : x.val ≠ y.val :=
  fun hv ↦ h (HilbertPoint.ext hv)

end HilbertPoint

namespace BoundedOpenConvexDomain

variable (U : BoundedOpenConvexDomain)

/-- For an open domain `U`, the topological frontier equals `closure U.carrier \ U.carrier`. -/
theorem frontier_eq : frontier U.carrier = closure U.carrier \ U.carrier := by
  rw [frontier, U.isOpen.interior_eq]

/-- Any half-open combination `(1 - t) • x + t • z` (`0 ≤ t < 1`) between `x ∈ U.carrier` and
`z ∈ closure U.carrier` lies in `U.carrier`. -/
theorem mem_of_mem_of_mem_closure {x z : ℂ} (hx : x ∈ U.carrier) (hz : z ∈ closure U.carrier)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : (1 - t) • x + t • z ∈ U.carrier := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp [hx]
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    obtain ⟨w, hwU, hwdist⟩ := Metric.mem_closure_iff.mp hz _ (mul_pos (div_pos h1t htpos) hr)
    have hpt : x + (t / (1 - t)) • (z - w) ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_pos htpos h1t).le]
      rw [dist_eq_norm] at hwdist
      calc (t / (1 - t)) * ‖z - w‖
          < (t / (1 - t)) * (((1 - t) / t) * r) :=
            mul_lt_mul_of_pos_left hwdist (div_pos htpos h1t)
        _ = r := by field_simp [htpos.ne', h1t.ne']
    have hcomb : (1 - t) • (x + (t / (1 - t)) • (z - w)) + t • w = (1 - t) • x + t • z := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ h1t.ne', smul_sub]; abel
    rw [← hcomb]
    exact U.convex (hball hpt) hwU h1t.le ht0 (sub_add_cancel 1 t)

/-- If `x ∈ U.carrier` and `z ∈ closure U.carrier`, then `openSegment ℝ x z ⊆ U.carrier`. -/
theorem openSegment_subset_of_mem_of_mem_closure {x z : ℂ} (hx : x ∈ U.carrier)
    (hz : z ∈ closure U.carrier) : openSegment ℝ x z ⊆ U.carrier := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rw [show a = 1 - b by linarith]
  exact U.mem_of_mem_of_mem_closure hx hz hb.le (by linarith)

/-- Positive exit time along the ray `t ↦ x + t • v` from `x` in direction `v`. -/
noncomputable def rayExitTime (x v : ℂ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ x + t • v ∈ U.carrier}

/-- Definitional formula for `rayExitTime`. -/
theorem rayExitTime_def (x v : ℂ) :
    U.rayExitTime x v = sSup {t : ℝ | 0 ≤ t ∧ x + t • v ∈ U.carrier} := by rfl

private theorem raySet_bddAbove {x v : ℂ} (hv : v ≠ 0) :
    BddAbove {t : ℝ | 0 ≤ t ∧ x + t • v ∈ U.carrier} := by
  obtain ⟨R, _, hbound⟩ := U.isBounded.exists_pos_norm_le
  refine ⟨(R + ‖x‖) / ‖v‖, fun t ht ↦ ?_⟩
  rw [le_div_iff₀ (norm_pos_iff.mpr hv)]
  have h1 : ‖t • v‖ ≤ ‖x + t • v‖ + ‖x‖ := by
    calc ‖t • v‖ = ‖(x + t • v) - x‖ := by ring_nf
      _ ≤ ‖x + t • v‖ + ‖x‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg ht.1] at h1
  linarith [hbound _ ht.2]

/-- For `x ∈ U.carrier` and `v ≠ 0`, `rayExitTime U x v > 0`. -/
theorem rayExitTime_pos {x v : ℂ} (hx : x ∈ U.carrier) (hv : v ≠ 0) :
    0 < U.rayExitTime x v := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t₀ : ℝ := r / (2 * ‖v‖)
  have ht₀ : 0 < t₀ := div_pos hr (by positivity)
  have hmem : t₀ ∈ {t : ℝ | 0 ≤ t ∧ x + t • v ∈ U.carrier} := by
    refine ⟨ht₀.le, hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht₀.le]
    calc t₀ * ‖v‖ = r / 2 := by unfold t₀; field_simp [hvpos.ne']
      _ < r := half_lt_self hr
  exact lt_of_lt_of_le ht₀ (le_csSup (U.raySet_bddAbove hv) hmem)

/-- For `x ∈ U.carrier`, `v ≠ 0`, and `t ≥ 0`, `x + t • v ∈ U.carrier` iff
`t < U.rayExitTime x v`. -/
theorem mem_iff_lt_rayExitTime {x v : ℂ} (hx : x ∈ U.carrier) (hv : v ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) : x + t • v ∈ U.carrier ↔ t < U.rayExitTime x v := by
  constructor
  · intro hmem
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen (x + t • v) hmem
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set δ : ℝ := r / (2 * ‖v‖)
    have hδ : 0 < δ := div_pos hr (by positivity)
    have hmem' : t + δ ∈ {s : ℝ | 0 ≤ s ∧ x + s • v ∈ U.carrier} := by
      refine ⟨by linarith, hball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : x + (t + δ) • v - (x + t • v) = δ • v := by rw [add_smul]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg hδ.le]
      calc δ * ‖v‖ = r / 2 := by unfold δ; field_simp [hvpos.ne']
        _ < r := half_lt_self hr
    exact lt_of_lt_of_le (lt_add_of_pos_right t hδ) (le_csSup (U.raySet_bddAbove hv) hmem')
  · intro hlt
    have hne : ({s : ℝ | 0 ≤ s ∧ x + s • v ∈ U.carrier}).Nonempty :=
      ⟨0, le_rfl, by simpa using hx⟩
    obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hne hlt
    have hspos : 0 < s := lt_of_le_of_lt ht hts
    have hcomb : (1 - t / s) • x + (t / s) • (x + s • v) = x + t • v := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hspos.ne', sub_smul, one_smul]; abel
    rw [← hcomb]
    exact U.convex hx hs.2 (sub_nonneg.mpr ((div_le_one hspos).mpr hts.le))
      (div_nonneg ht hspos.le) (sub_add_cancel 1 (t / s))

/-- The ray from `x ∈ U.carrier` in direction `v ≠ 0` hits `frontier U.carrier` at `rayExitTime`. -/
theorem add_rayExitTime_smul_mem_frontier {x v : ℂ} (hx : x ∈ U.carrier) (hv : v ≠ 0) :
    x + U.rayExitTime x v • v ∈ frontier U.carrier := by
  set τ := U.rayExitTime x v
  have hτ : 0 < τ := U.rayExitTime_pos hx hv
  rw [U.frontier_eq]
  refine ⟨?_, fun hmem ↦ (lt_irrefl τ) ((U.mem_iff_lt_rayExitTime hx hv hτ.le).mp hmem)⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set δ : ℝ := min (τ / 2) (ε / (2 * ‖v‖))
  have hδpos : 0 < δ := lt_min (half_pos hτ) (div_pos hε (by positivity))
  have hτδ : 0 ≤ τ - δ := by linarith [min_le_left (τ / 2) (ε / (2 * ‖v‖))]
  refine ⟨x + (τ - δ) • v,
    (U.mem_iff_lt_rayExitTime hx hv hτδ).mpr (sub_lt_self τ hδpos), ?_⟩
  rw [dist_eq_norm]
  have hdiff : x + τ • v - (x + (τ - δ) • v) = δ • v := by rw [sub_smul]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg hδpos.le]
  calc δ * ‖v‖ ≤ (ε / (2 * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hvpos.le
    _ = ε / 2 := by field_simp [hvpos.ne']
    _ < ε := half_lt_self hε

/-- Any nonnegative parameter `t` where `x + t • v ∈ frontier U.carrier` equals `rayExitTime`. -/
theorem eq_rayExitTime_of_mem_frontier {x v : ℂ} (hx : x ∈ U.carrier) (hv : v ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) (hfr : x + t • v ∈ frontier U.carrier) : t = U.rayExitTime x v := by
  rw [U.frontier_eq] at hfr
  set τ := U.rayExitTime x v
  have hτ : 0 < τ := U.rayExitTime_pos hx hv
  rcases lt_trichotomy t τ with hlt | rfl | hgt
  · exact False.elim (hfr.2 ((U.mem_iff_lt_rayExitTime hx hv ht).mpr hlt))
  · rfl
  · have htpos : 0 < t := lt_trans hτ hgt
    have hcomb : (1 - τ / t) • x + (τ / t) • (x + t • v) = x + τ • v := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ htpos.ne', sub_smul, one_smul]; abel
    have hmemτ : x + τ • v ∈ U.carrier := by
      rw [← hcomb]
      exact U.mem_of_mem_of_mem_closure hx hfr.1 (div_nonneg hτ.le htpos.le)
        ((div_lt_one htpos).mpr hgt)
    exact False.elim ((lt_irrefl τ) ((U.mem_iff_lt_rayExitTime hx hv hτ.le).mp hmemτ))

/-- For `x ∈ U.carrier`, `v ≠ 0`, and `t ≥ 0`, `x + t • v ∈ closure U.carrier` iff
`t ≤ U.rayExitTime x v`. -/
theorem mem_closure_iff_le_rayExitTime {x v : ℂ} (hx : x ∈ U.carrier) (hv : v ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) : x + t • v ∈ closure U.carrier ↔ t ≤ U.rayExitTime x v := by
  constructor
  · intro hcl; by_contra hlt; push Not at hlt
    set τ := U.rayExitTime x v
    have hτ : 0 < τ := U.rayExitTime_pos hx hv
    have htpos : 0 < t := lt_trans hτ hlt
    have hcomb : (1 - τ / t) • x + (τ / t) • (x + t • v) = x + τ • v := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ htpos.ne', sub_smul, one_smul]; abel
    have hmemτ : x + τ • v ∈ U.carrier := by
      rw [← hcomb]
      exact U.mem_of_mem_of_mem_closure hx hcl (div_nonneg hτ.le htpos.le)
        ((div_lt_one htpos).mpr hlt)
    exact (lt_irrefl τ) ((U.mem_iff_lt_rayExitTime hx hv hτ.le).mp hmemτ)
  · intro hle; rcases eq_or_lt_of_le hle with rfl | hlt
    · exact frontier_subset_closure (U.add_rayExitTime_smul_mem_frontier hx hv)
    · exact subset_closure ((U.mem_iff_lt_rayExitTime hx hv ht).mpr hlt)

/-- Continuity of `rayExitTime U x` in the nonzero ray direction `v`. -/
theorem tendsto_rayExitTime_of_tendsto {x : ℂ} (hx : x ∈ U.carrier) {v : ℕ → ℂ} {v₀ : ℂ}
    (hv₀ : v₀ ≠ 0) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n ↦ U.rayExitTime x (v n)) atTop (𝓝 (U.rayExitTime x v₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set τ := U.rayExitTime x v₀
  have hτ : 0 < τ := U.rayExitTime_pos hx hv₀
  set t₁ : ℝ := max (τ / 2) (τ - ε / 2)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos hτ) (le_max_left _ _)
  have ht₁_lt : t₁ < τ := max_lt (half_lt_self hτ) (sub_lt_self τ (half_pos hε))
  have hmem₁ : x + t₁ • v₀ ∈ U.carrier := (U.mem_iff_lt_rayExitTime hx hv₀ ht₁_pos.le).mpr ht₁_lt
  have hmem₂ : x + (τ + ε / 2) • v₀ ∈ (closure U.carrier)ᶜ := by
    rw [mem_compl_iff, U.mem_closure_iff_le_rayExitTime hx hv₀ (by linarith)]; linarith
  filter_upwards [hv.eventually_ne hv₀,
    (tendsto_const_nhds.add (tendsto_const_nhds.smul hv)).eventually (U.isOpen.mem_nhds hmem₁),
    (tendsto_const_nhds.add (tendsto_const_nhds.smul hv)).eventually
      (isClosed_closure.isOpen_compl.mem_nhds hmem₂)] with n hvn hm₁ hm₂
  have hlo : t₁ < U.rayExitTime x (v n) := (U.mem_iff_lt_rayExitTime hx hvn ht₁_pos.le).mp hm₁
  have hhi : U.rayExitTime x (v n) < τ + ε / 2 := by
    by_contra hle; push Not at hle
    exact hm₂ ((U.mem_closure_iff_le_rayExitTime hx hvn (by linarith)).mpr hle)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (τ / 2) (τ - ε / 2)], by linarith⟩

end BoundedOpenConvexDomain

/-! ### Hilbert cross-ratio distance, metric space, and Euclidean homeomorphism -/

section HilbertMetric

variable (U : BoundedOpenConvexDomain)

/-- Forward exit parameter `t_+ > 1` such that `x + t_+ • (y - x) ∈ frontier U.carrier`. -/
noncomputable def tPos (x y : HilbertPoint U) : ℝ := U.rayExitTime x.val (y.val - x.val)

/-- Definitional formula for `tPos`. -/
theorem tPos_def (x y : HilbertPoint U) :
    tPos U x y = U.rayExitTime x.val (y.val - x.val) := by rfl

/-- Backward exit parameter `t_- > 0` such that `x - t_- • (y - x) ∈ frontier U.carrier`. -/
noncomputable def tNeg (x y : HilbertPoint U) : ℝ := U.rayExitTime x.val (x.val - y.val)

/-- Definitional formula for `tNeg`. -/
theorem tNeg_def (x y : HilbertPoint U) :
    tNeg U x y = U.rayExitTime x.val (x.val - y.val) := by rfl

/-- Forward boundary intersection `x + tPos U x y • (y - x) ∈ frontier U.carrier`. -/
noncomputable def frontierPos (x y : HilbertPoint U) : ℂ := x.val + tPos U x y • (y.val - x.val)

/-- Definitional formula for `frontierPos`. -/
theorem frontierPos_def (x y : HilbertPoint U) :
    frontierPos U x y = x.val + tPos U x y • (y.val - x.val) := by rfl

/-- Backward boundary intersection `x - tNeg U x y • (y - x) ∈ frontier U.carrier`. -/
noncomputable def frontierNeg (x y : HilbertPoint U) : ℂ := x.val - tNeg U x y • (y.val - x.val)

/-- Definitional formula for `frontierNeg`. -/
theorem frontierNeg_def (x y : HilbertPoint U) :
    frontierNeg U x y = x.val - tNeg U x y • (y.val - x.val) := by rfl

private lemma frontierNeg_eq_add (x y : HilbertPoint U) :
    frontierNeg U x y = x.val + tNeg U x y • (x.val - y.val) := by
  rw [frontierNeg_def]; module

theorem frontierPos_mem_frontier {x y : HilbertPoint U} (hxy : x ≠ y) :
    frontierPos U x y ∈ frontier U.carrier :=
  U.add_rayExitTime_smul_mem_frontier x.mem (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy.symm))

theorem frontierNeg_mem_frontier {x y : HilbertPoint U} (hxy : x ≠ y) :
    frontierNeg U x y ∈ frontier U.carrier := by
  rw [frontierNeg_eq_add]
  exact U.add_rayExitTime_smul_mem_frontier x.mem (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy))

theorem one_lt_tPos {x y : HilbertPoint U} (hxy : x ≠ y) : 1 < tPos U x y :=
  (U.mem_iff_lt_rayExitTime x.mem (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy.symm))
    zero_le_one).mp (by simp [y.mem])

theorem tNeg_pos {x y : HilbertPoint U} (hxy : x ≠ y) : 0 < tNeg U x y :=
  U.rayExitTime_pos x.mem (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy))

theorem tPos_symm {x y : HilbertPoint U} (hxy : x ≠ y) : tPos U y x = 1 + tNeg U x y := by
  have ht1 : 1 < tPos U y x := one_lt_tPos U hxy.symm
  have hfr : x.val + (tPos U y x - 1) • (x.val - y.val) ∈ frontier U.carrier := by
    have heq : x.val + (tPos U y x - 1) • (x.val - y.val) = frontierPos U y x := by
      rw [frontierPos_def]; module
    rw [heq]; exact frontierPos_mem_frontier U hxy.symm
  have heq := U.eq_rayExitTime_of_mem_frontier x.mem
    (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy)) (by linarith) hfr
  rw [← tNeg_def] at heq; linarith

theorem tNeg_symm {x y : HilbertPoint U} (hxy : x ≠ y) : tNeg U y x = tPos U x y - 1 := by
  linarith [tPos_symm U hxy.symm]

/-- Cross-ratio `((1 + t_-) * t_+) / (t_- * (t_+ - 1))` along the chord through `x` and `y`. -/
noncomputable def hilbertCrossRatio (x y : HilbertPoint U) : ℝ :=
  @ite _ (x = y) (Classical.dec _) 1
    (((1 + tNeg U x y) * tPos U x y) / (tNeg U x y * (tPos U x y - 1)))

/-- Definitional formula for `hilbertCrossRatio`. -/
theorem hilbertCrossRatio_def (x y : HilbertPoint U) :
    hilbertCrossRatio U x y =
      @ite _ (x = y) (Classical.dec _) 1
        (((1 + tNeg U x y) * tPos U x y) / (tNeg U x y * (tPos U x y - 1))) := by rfl

/-- The Hilbert cross-ratio metric on a bounded open convex planar domain. -/
noncomputable def hilbertDist (x y : HilbertPoint U) : ℝ :=
  @ite _ (x = y) (Classical.dec _) 0
    ((1 / 2 : ℝ) *
      Real.log (((1 + tNeg U x y) * tPos U x y) / (tNeg U x y * (tPos U x y - 1))))

/-- Definitional formula for `hilbertDist`. -/
theorem hilbertDist_def (x y : HilbertPoint U) :
    hilbertDist U x y =
      @ite _ (x = y) (Classical.dec _) 0
        ((1 / 2 : ℝ) *
          Real.log (((1 + tNeg U x y) * tPos U x y) / (tNeg U x y * (tPos U x y - 1)))) := by rfl

theorem hilbertDist_eq_half_log_crossRatio (x y : HilbertPoint U) :
    hilbertDist U x y = (1 / 2 : ℝ) * Real.log (hilbertCrossRatio U x y) := by
  rw [hilbertDist_def, hilbertCrossRatio_def]; split_ifs <;> simp

theorem hilbertDist_eq_norm_ratio {x y : HilbertPoint U} (hxy : x ≠ y) :
    hilbertDist U x y = (1 / 2 : ℝ) * Real.log
      ((‖y.val - frontierNeg U x y‖ * ‖x.val - frontierPos U x y‖) /
        (‖x.val - frontierNeg U x y‖ * ‖y.val - frontierPos U x y‖)) := by
  rw [hilbertDist_def, @ite_eq_right_iff _ _ (Classical.dec _) _ _ |>.mpr
    (fun h ↦ False.elim (hxy h))]
  congr 2
  have htn : 0 < tNeg U x y := tNeg_pos U hxy
  have htp : 1 < tPos U x y := one_lt_tPos U hxy
  have hnorm : ‖y.val - x.val‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy.symm))
  have h1 : y.val - frontierNeg U x y = (1 + tNeg U x y) • (y.val - x.val) := by
    rw [frontierNeg_def]; module
  have h2 : x.val - frontierPos U x y = (-tPos U x y) • (y.val - x.val) := by
    rw [frontierPos_def]; module
  have h3 : x.val - frontierNeg U x y = (tNeg U x y) • (y.val - x.val) := by
    rw [frontierNeg_def]; module
  have h4 : y.val - frontierPos U x y = (1 - tPos U x y) • (y.val - x.val) := by
    rw [frontierPos_def]; module
  rw [h1, h2, h3, h4, norm_smul, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (by linarith), Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith),
    Real.norm_of_nonneg htn.le, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
  field_simp [hnorm]

@[simp]
theorem hilbertDist_self (x : HilbertPoint U) : hilbertDist U x x = 0 := by
  classical rw [hilbertDist_def]; simp

theorem one_lt_hilbertCrossRatio {x y : HilbertPoint U} (hxy : x ≠ y) :
    1 < hilbertCrossRatio U x y := by
  classical
  rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h))]
  have htn : 0 < tNeg U x y := tNeg_pos U hxy
  have htp : 1 < tPos U x y := one_lt_tPos U hxy
  rw [one_lt_div (mul_pos htn (sub_pos.mpr htp))]; nlinarith

theorem hilbertCrossRatio_pos (x y : HilbertPoint U) : 0 < hilbertCrossRatio U x y := by
  classical
  by_cases hxy : x = y
  · subst hxy; rw [hilbertCrossRatio_def]; simp
  · exact lt_trans zero_lt_one (one_lt_hilbertCrossRatio U hxy)

theorem hilbertDist_pos_of_ne {x y : HilbertPoint U} (hxy : x ≠ y) : 0 < hilbertDist U x y := by
  rw [hilbertDist_eq_half_log_crossRatio]
  exact mul_pos (by norm_num) (Real.log_pos (one_lt_hilbertCrossRatio U hxy))

theorem hilbertDist_nonneg (x y : HilbertPoint U) : 0 ≤ hilbertDist U x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (hilbertDist_pos_of_ne U hxy).le

theorem eq_of_hilbertDist_eq_zero {x y : HilbertPoint U} (h : hilbertDist U x y = 0) : x = y := by
  by_contra hxy; exact (hilbertDist_pos_of_ne U hxy).ne' h

theorem hilbertCrossRatio_symm (x y : HilbertPoint U) :
    hilbertCrossRatio U x y = hilbertCrossRatio U y x := by
  classical
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    rw [hilbertCrossRatio_def, hilbertCrossRatio_def,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hyx h)),
      tPos_symm U hxy, tNeg_symm U hxy]
    ring

theorem hilbertDist_symm (x y : HilbertPoint U) : hilbertDist U x y = hilbertDist U y x := by
  rw [hilbertDist_eq_half_log_crossRatio, hilbertDist_eq_half_log_crossRatio,
    hilbertCrossRatio_symm]

private lemma tPos_tNeg_collinear {x y z : HilbertPoint U} (hxz : x ≠ z) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hy : y.val = x.val + s • (z.val - x.val)) :
    x ≠ y ∧ y ≠ z ∧ tPos U x y = tPos U x z / s ∧ tNeg U x y = tNeg U x z / s ∧
      tPos U y z = (tPos U x z - s) / (1 - s) ∧ tNeg U y z = (tNeg U x z + s) / (1 - s) := by
  have hxy : x ≠ y := by
    intro h
    have h0 : s • (z.val - x.val) = 0 := by rw [← h] at hy; exact add_eq_left.mp hy.symm
    rcases smul_eq_zero.mp h0 with rfl | hzx
    · exact lt_irrefl 0 hs0
    · exact hxz (HilbertPoint.ext (sub_eq_zero.mp hzx).symm)
  have hyz : y ≠ z := by
    intro h
    have h0 : (1 - s) • (z.val - x.val) = 0 := by
      have heq : (1 - s) • (z.val - x.val) = z.val - (x.val + s • (z.val - x.val)) := by module
      rw [heq, ← hy, h, sub_self]
    rcases smul_eq_zero.mp h0 with h1 | hzx
    · linarith
    · exact hxz (HilbertPoint.ext (sub_eq_zero.mp hzx).symm)
  set tp := tPos U x z; set tn := tNeg U x z
  have htp1 : 1 < tp := one_lt_tPos U hxz
  have htn0 : 0 < tn := tNeg_pos U hxz
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have htp_xy : tPos U x y = tp / s := by
    have heq : x.val + (tp / s) • (y.val - x.val) = frontierPos U x z := by
      rw [frontierPos_def, hy, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hs0.ne']
    exact (U.eq_rayExitTime_of_mem_frontier x.mem
      (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy.symm))
      (div_nonneg (by linarith) hs0.le) (heq ▸ frontierPos_mem_frontier U hxz)).symm
  have htn_xy : tNeg U x y = tn / s := by
    have heq : x.val + (tn / s) • (x.val - y.val) = frontierNeg U x z := by
      rw [frontierNeg_def, hy]
      have hsub : x.val - (x.val + s • (z.val - x.val)) = (-s) • (z.val - x.val) := by module
      have hmul : (tn / s) * (-s) = -tn := by field_simp [hs0.ne']
      rw [hsub, smul_smul, hmul]; module
    exact (U.eq_rayExitTime_of_mem_frontier x.mem
      (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy))
      (div_nonneg htn0.le hs0.le) (heq ▸ frontierNeg_mem_frontier U hxz)).symm
  have htp_yz : tPos U y z = (tp - s) / (1 - s) := by
    have heq : y.val + ((tp - s) / (1 - s)) • (z.val - y.val) = frontierPos U x z := by
      rw [frontierPos_def, hy]
      have hsub : z.val - (x.val + s • (z.val - x.val)) = (1 - s) • (z.val - x.val) := by module
      rw [hsub, smul_smul, div_mul_cancel₀ _ h1s.ne']; module
    exact (U.eq_rayExitTime_of_mem_frontier y.mem
      (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hyz.symm))
      (div_nonneg (by linarith) h1s.le) (heq ▸ frontierPos_mem_frontier U hxz)).symm
  have htn_yz : tNeg U y z = (tn + s) / (1 - s) := by
    have heq : y.val + ((tn + s) / (1 - s)) • (y.val - z.val) = frontierNeg U x z := by
      rw [frontierNeg_def, hy]
      have hsub : x.val + s • (z.val - x.val) - z.val = (-(1 - s)) • (z.val - x.val) := by module
      have hmul : ((tn + s) / (1 - s)) * (-(1 - s)) = -(tn + s) := by field_simp [h1s.ne']
      rw [hsub, smul_smul, hmul]; module
    exact (U.eq_rayExitTime_of_mem_frontier y.mem
      (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hyz))
      (div_nonneg (by linarith) h1s.le) (heq ▸ frontierNeg_mem_frontier U hxz)).symm
  exact ⟨hxy, hyz, htp_xy, htn_xy, htp_yz, htn_yz⟩

/-- Along a Euclidean chord, the Hilbert cross-ratio is multiplicative. -/
theorem hilbertCrossRatio_collinear_mul {x y z : HilbertPoint U} {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hy : y.val = x.val + s • (z.val - x.val)) :
    hilbertCrossRatio U x z = hilbertCrossRatio U x y * hilbertCrossRatio U y z := by
  classical
  by_cases hxz : x = z
  · subst hxz
    have hyx : y = x := HilbertPoint.ext (by simpa using hy)
    subst hyx; rw [hilbertCrossRatio_def]; simp
  · obtain ⟨hxy, hyz, htp_xy, htn_xy, htp_yz, htn_yz⟩ := tPos_tNeg_collinear U hxz hs0 hs1 hy
    set tp := tPos U x z; set tn := tNeg U x z
    have htp1 : 1 < tp := one_lt_tPos U hxz
    have htn0 : 0 < tn := tNeg_pos U hxz
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    rw [hilbertCrossRatio_def, hilbertCrossRatio_def, hilbertCrossRatio_def,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hxz h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hyz h)), htp_xy, htn_xy, htp_yz, htn_yz]
    dsimp only [tp, tn] at *
    field_simp [hs0.ne', h1s.ne', htn0.ne', show tPos U x z - s ≠ 0 by linarith,
      show tNeg U x z + s ≠ 0 by linarith, show tPos U x z - 1 ≠ 0 by linarith]; ring

/-- Along a Euclidean chord, `hilbertDist` is additive. -/
theorem hilbertDist_collinear_add {x y z : HilbertPoint U} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hy : y.val = x.val + s • (z.val - x.val)) :
    hilbertDist U x z = hilbertDist U x y + hilbertDist U y z := by
  rw [hilbertDist_eq_half_log_crossRatio, hilbertDist_eq_half_log_crossRatio,
    hilbertDist_eq_half_log_crossRatio, hilbertCrossRatio_collinear_mul U hs0 hs1 hy,
    Real.log_mul (hilbertCrossRatio_pos U x y).ne' (hilbertCrossRatio_pos U y z).ne']
  ring

private def det2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma exists_smul_of_det2_eq_zero {u v : ℂ} (hv : v ≠ 0) (h : det2 u v = 0) :
    ∃ t : ℝ, u = t • v := by
  have hv2 : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
    intro h0; apply hv; apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;>
      nlinarith [sq_nonneg v.re, sq_nonneg v.im]
  refine ⟨(u.re * v.re + u.im * v.im) / (v.re ^ 2 + v.im ^ 2), ?_⟩
  apply Complex.ext <;> simp only [Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero]
  · unfold det2 at h; field_simp [hv2]; linear_combination v.im * h
  · unfold det2 at h; field_simp [hv2]; linear_combination -v.re * h

private lemma det2_eq_zero_iff_collinear (x y z : ℂ) :
    det2 (x - y) (z - y) = 0 ↔ Collinear ℝ ({x, y, z} : Set ℂ) := by
  constructor
  · intro hdet
    by_cases hxy : x = y
    · subst hxy; rw [show ({x, x, z} : Set ℂ) = ({x, z} : Set ℂ) by ext w; simp]
      exact collinear_pair ℝ x z
    · have hdet' : det2 (z - y) (x - y) = 0 := by unfold det2 at hdet ⊢; linarith
      obtain ⟨c, hc⟩ := exists_smul_of_det2_eq_zero (sub_ne_zero.mpr hxy) hdet'
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨y, x - y, fun w hw ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨c, by rw [vadd_eq_add, add_comm]; exact eq_add_of_sub_eq' hc⟩
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, d, hd⟩ := hcol
    obtain ⟨tx, htx⟩ := hd x (by simp); obtain ⟨ty, hty⟩ := hd y (by simp)
    obtain ⟨tz, htz⟩ := hd z (by simp)
    have hxy : x - y = (tx - ty) • d := by
      rw [htx, hty, vadd_eq_add, vadd_eq_add, sub_smul]; abel
    have hzy : z - y = (tz - ty) • d := by
      rw [htz, hty, vadd_eq_add, vadd_eq_add, sub_smul]; abel
    rw [hxy, hzy]; unfold det2
    simp only [Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, zero_mul, sub_zero, add_zero]; ring

private theorem hilbertCrossRatio_mul_ge_of_noncollinear {x y z : HilbertPoint U}
    (hnc : ¬ Collinear ℝ ({x.val, y.val, z.val} : Set ℂ)) :
    hilbertCrossRatio U x z ≤ hilbertCrossRatio U x y * hilbertCrossRatio U y z := by
  have hxy : x ≠ y := fun h ↦ hnc (by rw [h]; simp [collinear_pair])
  have hyz : y ≠ z := fun h ↦ hnc (by rw [h]; simp [collinear_pair])
  have hxz : x ≠ z := fun h ↦ hnc (by rw [h]; simp [collinear_pair])
  set u₁ := tPos U y x; set v₁ := tNeg U y x; set u₂ := tPos U y z; set v₂ := tNeg U y z
  set s₁ := tNeg U x z; set s₂ := tPos U x z - 1
  have hu₁ : 1 < u₁ := one_lt_tPos U hxy.symm; have hv₁ : 0 < v₁ := tNeg_pos U hxy.symm
  have hu₂ : 1 < u₂ := one_lt_tPos U hyz; have hv₂ : 0 < v₂ := tNeg_pos U hyz
  have hs₁ : 0 < s₁ := tNeg_pos U hxz; have hs₂ : 0 < s₂ := sub_pos.mpr (one_lt_tPos U hxz)
  set sA : ℝ := (v₂ * (u₁ - 1)) / (u₁ + v₂)
  set sB : ℝ := (v₁ * (u₂ - 1)) / (u₂ + v₁)
  have hsA : 0 < sA := div_pos (mul_pos hv₂ (sub_pos.mpr hu₁)) (by linarith)
  have hsB : 0 < sB := div_pos (mul_pos hv₁ (sub_pos.mpr hu₂)) (by linarith)
  have hsA_le : sA ≤ s₁ := by
    have hsum : (1 + sA) / u₁ + sA / v₂ = 1 := by
      unfold sA; field_simp [show u₁ + v₂ ≠ 0 by linarith, show u₁ ≠ 0 by linarith, hv₂.ne']; ring
    have heq : z.val + (1 + sA) • (x.val - z.val) =
        ((1 + sA) / u₁) • frontierPos U y x + (sA / v₂) • frontierNeg U y z := by
      rw [frontierPos_def, frontierNeg_def]; dsimp only [u₁, v₂]
      rw [smul_add, smul_smul, div_mul_cancel₀ _ (show u₁ ≠ 0 by linarith),
        smul_sub (sA / tNeg U y z), smul_smul, div_mul_cancel₀ _ hv₂.ne']
      calc z.val + (1 + sA) • (x.val - z.val)
          = (1 + sA) • x.val - sA • z.val := by module
        _ = (1 : ℝ) • y.val + (1 + sA) • (x.val - y.val) - sA • (z.val - y.val) := by module
        _ = ((1 + sA) / tPos U y x + sA / tNeg U y z) • y.val + (1 + sA) • (x.val - y.val) -
            sA • (z.val - y.val) := by
            rw [show (1 + sA) / tPos U y x + sA / tNeg U y z = 1 from hsum]
        _ = ((1 + sA) / tPos U y x) • y.val + (1 + sA) • (x.val - y.val) +
            ((sA / tNeg U y z) • y.val - sA • (z.val - y.val)) := by module
    have hmem_cl : z.val + (1 + sA) • (x.val - z.val) ∈ closure U.carrier := by
      rw [heq]
      exact U.convex.closure (frontier_subset_closure (frontierPos_mem_frontier U hxy.symm))
        (frontier_subset_closure (frontierNeg_mem_frontier U hyz))
        (div_nonneg (by linarith) (by linarith)) (div_nonneg hsA.le hv₂.le) hsum
    have hle := (U.mem_closure_iff_le_rayExitTime z.mem
      (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxz)) (by linarith)).mp hmem_cl
    rw [← tPos_def, tPos_symm U hxz] at hle; linarith
  have hsB_le : sB ≤ s₂ := by
    have hsum : sB / v₁ + (1 + sB) / u₂ = 1 := by
      unfold sB; field_simp [show u₂ + v₁ ≠ 0 by linarith, show u₂ ≠ 0 by linarith, hv₁.ne']; ring
    have heq : x.val + (1 + sB) • (z.val - x.val) =
        (sB / v₁) • frontierNeg U y x + ((1 + sB) / u₂) • frontierPos U y z := by
      rw [frontierNeg_def, frontierPos_def]; dsimp only [v₁, u₂]
      rw [smul_sub (sB / tNeg U y x), smul_smul, div_mul_cancel₀ _ hv₁.ne',
        smul_add, smul_smul, div_mul_cancel₀ _ (show u₂ ≠ 0 by linarith)]
      calc x.val + (1 + sB) • (z.val - x.val)
          = (1 + sB) • z.val - sB • x.val := by module
        _ = (1 : ℝ) • y.val - sB • (x.val - y.val) + (1 + sB) • (z.val - y.val) := by module
        _ = (sB / tNeg U y x + (1 + sB) / tPos U y z) • y.val - sB • (x.val - y.val) +
            (1 + sB) • (z.val - y.val) := by
            rw [show sB / tNeg U y x + (1 + sB) / tPos U y z = 1 from hsum]
        _ = (sB / tNeg U y x) • y.val - sB • (x.val - y.val) +
            (((1 + sB) / tPos U y z) • y.val + (1 + sB) • (z.val - y.val)) := by module
    have hmem_cl : x.val + (1 + sB) • (z.val - x.val) ∈ closure U.carrier := by
      rw [heq]
      exact U.convex.closure (frontier_subset_closure (frontierNeg_mem_frontier U hxy.symm))
        (frontier_subset_closure (frontierPos_mem_frontier U hyz))
        (div_nonneg hsB.le hv₁.le) (div_nonneg (by linarith) (by linarith)) hsum
    have hle := (U.mem_closure_iff_le_rayExitTime x.mem
      (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxz.symm)) (by linarith)).mp hmem_cl
    rw [← tPos_def] at hle; linarith
  have hsA_ratio : (1 + sA) / sA = (u₁ * (1 + v₂)) / ((u₁ - 1) * v₂) := by
    unfold sA; field_simp [show u₁ + v₂ ≠ 0 by linarith, show u₁ - 1 ≠ 0 by linarith, hv₂.ne']; ring
  have hsB_ratio : (1 + sB) / sB = (u₂ * (1 + v₁)) / ((u₂ - 1) * v₁) := by
    unfold sB; field_simp [show u₂ + v₁ ≠ 0 by linarith, show u₂ - 1 ≠ 0 by linarith, hv₁.ne']; ring
  have h1 : (1 + s₁) / s₁ ≤ (1 + sA) / sA := by rw [div_le_div_iff₀ hs₁ hsA]; nlinarith
  have h2 : (1 + s₂) / s₂ ≤ (1 + sB) / sB := by rw [div_le_div_iff₀ hs₂ hsB]; nlinarith
  have hLHS : hilbertCrossRatio U x z = ((1 + s₁) / s₁) * ((1 + s₂) / s₂) := by
    classical
    rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxz h))]
    dsimp only [s₁, s₂]; field_simp [hs₁.ne', show tPos U x z - 1 ≠ 0 by linarith]; ring
  have hRHS : hilbertCrossRatio U x y * hilbertCrossRatio U y z =
      ((1 + sA) / sA) * ((1 + sB) / sB) := by
    classical
    rw [hilbertCrossRatio_symm U x y, hilbertCrossRatio_def, hilbertCrossRatio_def,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy.symm h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hyz h)), hsA_ratio, hsB_ratio]
    dsimp only [u₁, v₁, u₂, v₂]
    field_simp [show tPos U y x - 1 ≠ 0 by linarith, hv₂.ne',
      show tPos U y z - 1 ≠ 0 by linarith, hv₁.ne']
  rw [hLHS, hRHS]
  exact mul_le_mul h1 h2 (div_nonneg (by linarith) hs₂.le) (div_nonneg (by linarith) hsA.le)

/-- Triangle inequality for the Hilbert metric on `HilbertPoint U`. -/
theorem hilbertDist_triangle (x y z : HilbertPoint U) :
    hilbertDist U x z ≤ hilbertDist U x y + hilbertDist U y z := by
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hyz : y = z
  · subst hyz; simp
  by_cases hxz : x = z
  · subst hxz; rw [hilbertDist_self]
    exact add_nonneg (hilbertDist_nonneg U x y) (hilbertDist_nonneg U y x)
  by_cases hcol : Collinear ℝ ({x.val, y.val, z.val} : Set ℂ)
  · rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, d, hd⟩ := hcol
    obtain ⟨tx, htx⟩ := hd x.val (by simp); obtain ⟨ty, hty⟩ := hd y.val (by simp)
    obtain ⟨tz, htz⟩ := hd z.val (by simp)
    have hseg : ∀ (a b c : HilbertPoint U) (ta tb tc : ℝ),
        a.val = ta • d +ᵥ p₀ → b.val = tb • d +ᵥ p₀ → c.val = tc • d +ᵥ p₀ →
        (ta < tb ∧ tb < tc ∨ tc < tb ∧ tb < ta) →
        hilbertDist U a c = hilbertDist U a b + hilbertDist U b c := by
      intro a b c ta tb tc ha hb hc hord
      have htac : ta ≠ tc := by rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have hs0 : 0 < (tb - ta) / (tc - ta) := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      have hs1 : (tb - ta) / (tc - ta) < 1 := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (div_lt_one (by linarith)).mpr (by linarith)
        · rw [div_lt_iff_of_neg (by linarith)]; linarith
      have hb_eq : b.val = a.val + ((tb - ta) / (tc - ta)) • (c.val - a.val) := by
        rw [ha, hb, hc, vadd_eq_add, vadd_eq_add, vadd_eq_add]
        have hsub : tc • d + p₀ - (ta • d + p₀) = (tc - ta) • d := by rw [sub_smul]; abel
        rw [hsub, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr htac.symm), sub_smul]; abel
      exact hilbertDist_collinear_add U hs0 hs1 hb_eq
    have htxy : tx ≠ ty := fun h ↦ hxy (HilbertPoint.ext (by rw [htx, hty, h]))
    have htyz : ty ≠ tz := fun h ↦ hyz (HilbertPoint.ext (by rw [hty, htz, h]))
    have htxz : tx ≠ tz := fun h ↦ hxz (HilbertPoint.ext (by rw [htx, htz, h]))
    rcases lt_or_gt_of_ne htxz with h1 | h1
    · rcases lt_or_gt_of_ne htxy.symm with h2 | h2
      · have := hseg y x z ty tx tz hty htx htz (Or.inl ⟨h2, h1⟩)
        rw [hilbertDist_symm U x y]; linarith [hilbertDist_nonneg U y x]
      · rcases lt_or_gt_of_ne htyz with h3 | h3
        · exact (hseg x y z tx ty tz htx hty htz (Or.inl ⟨h2, h3⟩)).le
        · have := hseg x z y tx tz ty htx htz hty (Or.inl ⟨h1, h3⟩)
          rw [hilbertDist_symm U z y] at this; linarith [hilbertDist_nonneg U y z]
    · rcases lt_or_gt_of_ne htyz with h2 | h2
      · have := hseg x z y tx tz ty htx htz hty (Or.inr ⟨h2, h1⟩)
        rw [hilbertDist_symm U z y] at this; linarith [hilbertDist_nonneg U y z]
      · rcases lt_or_gt_of_ne htxy.symm with h3 | h3
        · exact (hseg x y z tx ty tz htx hty htz (Or.inr ⟨h2, h3⟩)).le
        · have := hseg y x z ty tx tz hty htx htz (Or.inr ⟨h1, h3⟩)
          rw [hilbertDist_symm U x y]; linarith [hilbertDist_nonneg U y x]
  · have hcr := hilbertCrossRatio_mul_ge_of_noncollinear U hcol
    rw [hilbertDist_eq_half_log_crossRatio, hilbertDist_eq_half_log_crossRatio,
      hilbertDist_eq_half_log_crossRatio]
    have hlog := Real.log_le_log (hilbertCrossRatio_pos U x z) hcr
    rw [Real.log_mul (hilbertCrossRatio_pos U x y).ne' (hilbertCrossRatio_pos U y z).ne'] at hlog
    linarith

/-- The Hilbert metric `MetricSpace (HilbertPoint U)` on a bounded open convex planar domain. -/
noncomputable instance instMetricSpaceHilbertPoint : MetricSpace (HilbertPoint U) where
  dist := hilbertDist U
  dist_self := hilbertDist_self U
  dist_comm := hilbertDist_symm U
  dist_triangle := hilbertDist_triangle U
  eq_of_dist_eq_zero := eq_of_hilbertDist_eq_zero U

/-- The `MetricSpace` distance on `HilbertPoint U` coincides with `hilbertDist U`. -/
theorem dist_eq_hilbertDist (x y : HilbertPoint U) : dist x y = hilbertDist U x y := by rfl

/-- The coordinate projection `HilbertPoint U → ℂ` is continuous from the Hilbert metric topology
to the Euclidean topology. -/
theorem continuous_hilbertPoint_val : Continuous (fun x : HilbertPoint U ↦ x.val) := by
  obtain ⟨R, hR, hbound⟩ := U.isBounded.exists_pos_norm_le
  have hcl_bound : ∀ z ∈ closure U.carrier, ‖z‖ ≤ R := fun z hz ↦ by
    have hsub : closure U.carrier ⊆ Metric.closedBall (0 : ℂ) R :=
      closure_minimal (fun w hw ↦ by simpa [Metric.mem_closedBall] using hbound w hw)
        Metric.isClosed_closedBall
    simpa [Metric.mem_closedBall] using hsub hz
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨(1 / 2 : ℝ) * Real.log (1 + ε / (2 * R)),
    mul_pos (by norm_num) (Real.log_pos (by linarith [div_pos hε (by positivity : 0 < 2 * R)])),
    fun y hdy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simpa using hε
  · have htp : 1 < tPos U x y := one_lt_tPos U hxy
    have htn : 0 < tNeg U x y := tNeg_pos U hxy
    have hfp_le : tPos U x y * ‖y.val - x.val‖ ≤ 2 * R := by
      have h1 := hcl_bound _ (frontier_subset_closure (frontierPos_mem_frontier U hxy))
      have h2 := hbound x.val x.mem
      calc tPos U x y * ‖y.val - x.val‖
          = ‖frontierPos U x y - x.val‖ := by
              rw [frontierPos_def, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (by linarith)]
        _ ≤ ‖frontierPos U x y‖ + ‖x.val‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    have hcr_ge : 1 + ‖y.val - x.val‖ / (2 * R) ≤ hilbertCrossRatio U x y := by
      classical
      rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h))]
      have hstep1 : 1 + 1 / tPos U x y ≤
          ((1 + tNeg U x y) * tPos U x y) / (tNeg U x y * (tPos U x y - 1)) := by
        rw [le_div_iff₀ (mul_pos htn (sub_pos.mpr htp))]
        have htp_pos : 0 < tPos U x y := by linarith
        have hcalc : (1 + 1 / tPos U x y) * (tNeg U x y * (tPos U x y - 1)) =
            tNeg U x y * tPos U x y - tNeg U x y / tPos U x y := by
          field_simp [htp_pos.ne']; ring
        rw [hcalc]
        have : 0 < tNeg U x y / tPos U x y := div_pos htn htp_pos
        nlinarith
      have hstep2 : ‖y.val - x.val‖ / (2 * R) ≤ 1 / tPos U x y := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
      linarith
    rw [dist_comm, dist_eq_hilbertDist, hilbertDist_eq_half_log_crossRatio] at hdy
    have hlog_lt : Real.log (hilbertCrossRatio U x y) < Real.log (1 + ε / (2 * R)) := by linarith
    have hcr_lt : hilbertCrossRatio U x y < 1 + ε / (2 * R) :=
      (Real.log_lt_log_iff (hilbertCrossRatio_pos U x y) (by positivity)).mp hlog_lt
    have hdiv_lt : ‖y.val - x.val‖ / (2 * R) < ε / (2 * R) := by linarith
    rw [div_lt_div_iff_of_pos_right (by positivity)] at hdiv_lt
    simpa [dist_eq_norm, norm_sub_rev] using hdiv_lt

/-- The inclusion `↥U.carrier → HilbertPoint U` is continuous from the Euclidean subspace
topology to the Hilbert metric topology. -/
theorem continuous_mk_hilbertPoint :
    Continuous (fun z : ↥U.carrier ↦ (⟨z.1, z.2⟩ : HilbertPoint U)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen x.1 x.2
  set E : ℝ := Real.exp (2 * ε)
  have hE : 1 < E := Real.one_lt_exp_iff.mpr (by linarith)
  set δ : ℝ := r * (E - 1) / (E + 1)
  have hδ_pos : 0 < δ := div_pos (mul_pos hr (by linarith)) (by linarith)
  have hδ_lt : δ < r := by
    unfold δ; rw [div_lt_iff₀ (by linarith)]; nlinarith
  refine ⟨δ, hδ_pos, fun y hdy ↦ ?_⟩
  set x' : HilbertPoint U := ⟨x.1, x.2⟩
  set y' : HilbertPoint U := ⟨y.1, y.2⟩
  by_cases hxy : x' = y'
  · rw [← hxy, dist_self]; exact hε
  · set d : ℝ := ‖y.1 - x.1‖
    have hd_lt : d < δ := by simpa [d, Subtype.dist_eq, dist_eq_norm] using hdy
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy).symm)
    have htp_ge : r ≤ tPos U x' y' * d := by
      by_contra hlt; push Not at hlt
      have hmem : frontierPos U x' y' ∈ Metric.ball x.1 r := by
        rw [Metric.mem_ball, dist_eq_norm, frontierPos_def, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by linarith [one_lt_tPos U hxy])]
        exact hlt
      exact (U.frontier_eq ▸ frontierPos_mem_frontier U hxy).2 (hball hmem)
    have htn_ge : r ≤ tNeg U x' y' * d := by
      by_contra hlt; push Not at hlt
      have hmem : frontierNeg U x' y' ∈ Metric.ball x.1 r := by
        rw [Metric.mem_ball, dist_eq_norm, frontierNeg_def, sub_sub_cancel_left, norm_neg,
          norm_smul, Real.norm_of_nonneg (tNeg_pos U hxy).le]
        exact hlt
      exact (U.frontier_eq ▸ frontierNeg_mem_frontier U hxy).2 (hball hmem)
    have htn : 0 < tNeg U x' y' := tNeg_pos U hxy
    have htp : 1 < tPos U x' y' := one_lt_tPos U hxy
    have hrd : 0 < r - d := by linarith
    have hcr_le : hilbertCrossRatio U x' y' ≤ (r + d) / (r - d) := by
      classical
      rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h))]
      have h1 : (1 + tNeg U x' y') / tNeg U x' y' ≤ (r + d) / r := by
        rw [div_le_div_iff₀ htn hr]; nlinarith
      have h2 : tPos U x' y' / (tPos U x' y' - 1) ≤ r / (r - d) := by
        rw [div_le_div_iff₀ (sub_pos.mpr htp) hrd]; nlinarith
      have hmul := mul_le_mul h1 h2 (div_nonneg (by linarith) (sub_pos.mpr htp).le)
        (div_nonneg (by linarith) hr.le)
      have hrew1 : ((1 + tNeg U x' y') * tPos U x' y') / (tNeg U x' y' * (tPos U x' y' - 1)) =
          ((1 + tNeg U x' y') / tNeg U x' y') * (tPos U x' y' / (tPos U x' y' - 1)) := by
        rw [div_mul_div_comm]
      have hrew2 : ((r + d) / r) * (r / (r - d)) = (r + d) / (r - d) := by
        field_simp [hr.ne', hrd.ne']
      rw [hrew1, ← hrew2]; exact hmul
    have hfrac_lt : (r + d) / (r - d) < E := by
      rw [div_lt_iff₀ hrd]
      have hδ_eq : δ * (E + 1) = r * (E - 1) := div_mul_cancel₀ _ (by linarith)
      nlinarith
    have hcr_lt : hilbertCrossRatio U x' y' < Real.exp (2 * ε) := lt_of_le_of_lt hcr_le hfrac_lt
    rw [dist_comm, dist_eq_hilbertDist, hilbertDist_eq_half_log_crossRatio]
    have hlog := Real.log_lt_log (hilbertCrossRatio_pos U x' y') hcr_lt
    rw [Real.log_exp] at hlog; linarith

/-- Homeomorphism between `(HilbertPoint U, hilbertDist U)` and the Euclidean subspace
`↥U.carrier`. -/
noncomputable def hilbertPointHomeomorph : HilbertPoint U ≃ₜ ↥U.carrier where
  toFun x := ⟨x.val, x.mem⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_hilbertPoint_val U).subtype_mk _
  continuous_invFun := continuous_mk_hilbertPoint U

@[simp]
theorem hilbertPointHomeomorph_apply (x : HilbertPoint U) :
    hilbertPointHomeomorph U x = ⟨x.val, x.mem⟩ := by rfl

@[simp]
theorem hilbertPointHomeomorph_symm_apply (z : ↥U.carrier) :
    (hilbertPointHomeomorph U).symm z = ⟨z.1, z.2⟩ := by rfl

end HilbertMetric

/-! ### Euclidean segments as Hilbert geodesics -/

section Geodesics

variable (U : BoundedOpenConvexDomain)

private noncomputable def hilbertParam (x y : HilbertPoint U) (u : ℝ) : ℝ := by
  classical
  exact if x = y then 0
  else
    let c := hilbertCrossRatio U x y; let tp := tPos U x y; let tn := tNeg U x y
    let u₀ := max 0 (min 1 u)
    (tn * tp * (c ^ u₀ - 1)) / (tp + c ^ u₀ * tn)

private lemma hilbertParam_zero (x y : HilbertPoint U) : hilbertParam U x y 0 = 0 := by
  classical unfold hilbertParam; split_ifs <;> simp

private lemma hilbertParam_one {x y : HilbertPoint U} (hxy : x ≠ y) :
    hilbertParam U x y 1 = 1 := by
  classical
  unfold hilbertParam; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h))]
  have hc : hilbertCrossRatio U x y =
      ((1 + tNeg U x y) * tPos U x y) / (tNeg U x y * (tPos U x y - 1)) := by
    rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h))]
  have htn : 0 < tNeg U x y := tNeg_pos U hxy; have htp : 1 < tPos U x y := one_lt_tPos U hxy
  simp only [min_self, max_eq_right zero_le_one, Real.rpow_one, hc]
  field_simp [htn.ne', show tPos U x y - 1 ≠ 0 by linarith,
    show tPos U x y + tNeg U x y ≠ 0 by linarith]; ring

private lemma hilbertParam_mem_Ioo {x y : HilbertPoint U} (hxy : x ≠ y) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) : 0 < hilbertParam U x y u ∧ hilbertParam U x y u < 1 := by
  classical
  unfold hilbertParam; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h))]
  have hc1 : 1 < hilbertCrossRatio U x y := one_lt_hilbertCrossRatio U hxy
  have htn : 0 < tNeg U x y := tNeg_pos U hxy; have htp : 1 < tPos U x y := one_lt_tPos U hxy
  rw [min_eq_right hu1.le, max_eq_right hu0.le]
  have hpow_gt : 1 < hilbertCrossRatio U x y ^ u := Real.one_lt_rpow hc1 hu0
  have hpow_lt : hilbertCrossRatio U x y ^ u < hilbertCrossRatio U x y := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hc1 hu1
  have hden : 0 < tPos U x y + hilbertCrossRatio U x y ^ u * tNeg U x y := by positivity
  refine ⟨div_pos (mul_pos (mul_pos htn (by linarith)) (by linarith)) hden, ?_⟩
  rw [div_lt_one hden]
  have hcr_def : hilbertCrossRatio U x y =
      ((1 + tNeg U x y) * tPos U x y) / (tNeg U x y * (tPos U x y - 1)) := by
    rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h))]
  have hpow_mul : hilbertCrossRatio U x y ^ u * (tNeg U x y * (tPos U x y - 1)) <
      (1 + tNeg U x y) * tPos U x y := by
    rwa [← lt_div_iff₀ (mul_pos htn (by linarith)), ← hcr_def]
  nlinarith

private lemma hilbertParam_mem_Icc (x y : HilbertPoint U) (u : ℝ) :
    hilbertParam U x y u ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp [hilbertParam]
  · set u₀ := max 0 (min 1 u)
    have hu₀0 : 0 ≤ u₀ := le_max_left _ _
    have hu₀1 : u₀ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have heq : hilbertParam U x y u = hilbertParam U x y u₀ := by
      unfold hilbertParam
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h))]
      simp [u₀]
    rw [heq]; rcases eq_or_lt_of_le hu₀0 with h0 | hpos
    · rw [← h0, hilbertParam_zero]; exact left_mem_Icc.mpr zero_le_one
    · rcases eq_or_lt_of_le hu₀1 with h1 | hlt1
      · rw [h1, hilbertParam_one U hxy]; exact right_mem_Icc.mpr zero_le_one
      · exact ⟨(hilbertParam_mem_Ioo U hxy hpos hlt1).1.le,
          (hilbertParam_mem_Ioo U hxy hpos hlt1).2.le⟩

/-- Cross-ratio reparametrization of the Euclidean segment `[x, y]` in `HilbertPoint U`. -/
noncomputable def hilbertSegment (x y : HilbertPoint U) (u : ℝ) : HilbertPoint U :=
  ⟨x.val + hilbertParam U x y u • (y.val - x.val), by
    have hs := hilbertParam_mem_Icc U x y u
    have hcomb : x.val + hilbertParam U x y u • (y.val - x.val) =
        (1 - hilbertParam U x y u) • x.val + hilbertParam U x y u • y.val := by module
    rw [hcomb]; exact U.convex x.mem y.mem (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 _)⟩

/-- The Hilbert segment from `x` to `y` starts at `x`. -/
@[simp]
theorem hilbertSegment_zero (x y : HilbertPoint U) : hilbertSegment U x y 0 = x :=
  HilbertPoint.ext (by simp [hilbertSegment, hilbertParam_zero])

/-- The Hilbert segment from `x` to `y` ends at `y`. -/
@[simp]
theorem hilbertSegment_one (x y : HilbertPoint U) : hilbertSegment U x y 1 = y := by
  by_cases hxy : x = y
  · subst hxy; exact HilbertPoint.ext (by simp [hilbertSegment])
  · exact HilbertPoint.ext (by simp [hilbertSegment, hilbertParam_one U hxy])

/-- Every point of `hilbertSegment U x y` lies on the Euclidean closed segment `[x.val, y.val]`. -/
theorem hilbertSegment_val_mem_segment (x y : HilbertPoint U) (u : ℝ) :
    (hilbertSegment U x y u).val ∈ segment ℝ x.val y.val := by
  have hs := hilbertParam_mem_Icc U x y u
  refine ⟨1 - hilbertParam U x y u, hilbertParam U x y u,
    sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 _, ?_⟩
  change (1 - hilbertParam U x y u) • x.val + hilbertParam U x y u • y.val =
    x.val + hilbertParam U x y u • (y.val - x.val)
  module

/-- The cross-ratio reparametrization of the Euclidean segment `[x, y]` is a Hilbert geodesic
segment (`TauCeti.IsGeodesicSegment`). -/
theorem isGeodesicSegment_hilbertSegment (x y : HilbertPoint U) :
    TauCeti.IsGeodesicSegment (hilbertSegment U x y) x y := by
  classical
  by_cases hxy : x = y
  · subst hxy
    refine ⟨hilbertSegment_zero U x x, hilbertSegment_one U x x, fun s _ t _ ↦ ?_⟩
    have h0 : ∀ r, hilbertSegment U x x r = x := fun r ↦
      HilbertPoint.ext (by simp [hilbertSegment])
    rw [h0 s, h0 t, dist_self, mul_zero]
  · have hdist_source : ∀ u ∈ Icc (0 : ℝ) 1,
        dist x (hilbertSegment U x y u) = u * dist x y := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · simp
      · have hs := hilbertParam_mem_Ioo U hxy hu0 hu1
        set s := hilbertParam U x y u
        obtain ⟨hxz, _, htp_xz, htn_xz, _, _⟩ :=
          tPos_tNeg_collinear U hxy hs.1 hs.2 (y := hilbertSegment U x y u) rfl
        have hcr_xz : hilbertCrossRatio U x (hilbertSegment U x y u) =
            hilbertCrossRatio U x y ^ u := by
          rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxz h)),
            htp_xz, htn_xz]
          have htn0 : 0 < tNeg U x y := tNeg_pos U hxy
          have htp1 : 1 < tPos U x y := one_lt_tPos U hxy
          have hs_def : s = (tNeg U x y * tPos U x y * (hilbertCrossRatio U x y ^ u - 1)) /
              (tPos U x y + hilbertCrossRatio U x y ^ u * tNeg U x y) := by
            unfold s hilbertParam
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h)),
              min_eq_right hu1.le, max_eq_right hu0.le]
          have hpow1 : 1 < hilbertCrossRatio U x y ^ u :=
            Real.one_lt_rpow (one_lt_hilbertCrossRatio U hxy) hu0
          have hden : tPos U x y + hilbertCrossRatio U x y ^ u * tNeg U x y ≠ 0 := by positivity
          have hsum_ne : tPos U x y + tNeg U x y ≠ 0 := by positivity
          have hnum : (1 + tNeg U x y / s) * (tPos U x y / s) /
              (tNeg U x y / s * (tPos U x y / s - 1)) =
              ((s + tNeg U x y) * tPos U x y) / (tNeg U x y * (tPos U x y - s)) := by
            field_simp [hs.1.ne', htn0.ne', show tPos U x y - s ≠ 0 by linarith]
          rw [hnum, div_eq_iff (mul_ne_zero htn0.ne' (show tPos U x y - s ≠ 0 by linarith))]
          have hcross : s * (tPos U x y + hilbertCrossRatio U x y ^ u * tNeg U x y) =
              tNeg U x y * tPos U x y * (hilbertCrossRatio U x y ^ u - 1) := by
            rw [hs_def]; exact div_mul_cancel₀ _ hden
          linear_combination hcross
        rw [dist_eq_hilbertDist, dist_eq_hilbertDist, hilbertDist_eq_half_log_crossRatio,
          hilbertDist_eq_half_log_crossRatio, hcr_xz,
          Real.log_rpow (hilbertCrossRatio_pos U x y)]
        ring
    refine TauCeti.isGeodesicSegment_of_dist_le (hilbertSegment_zero U x y)
      (hilbertSegment_one U x y) ?_
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · rw [hilbertSegment_zero, hdist_source t ht, sub_zero]
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rw [hilbertSegment_one]
          have hps := hilbertParam_mem_Ioo U hxy hs0 hlt
          have hadd : dist x y =
              dist x (hilbertSegment U x y s) + dist (hilbertSegment U x y s) y :=
            hilbertDist_collinear_add U hps.1 hps.2 rfl
          rw [hdist_source s hs] at hadd; linarith
        · have hps := hilbertParam_mem_Ioo U hxy hs0 (lt_trans hlt ht1)
          have hpt := hilbertParam_mem_Ioo U hxy (lt_trans hs0 hlt) ht1
          have hlt_param : hilbertParam U x y s < hilbertParam U x y t := by
            unfold hilbertParam
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h)),
              min_eq_right (lt_trans hlt ht1).le, max_eq_right hs0.le,
              min_eq_right ht1.le, max_eq_right (lt_trans hs0 hlt).le]
            have hc1 : 1 < hilbertCrossRatio U x y := one_lt_hilbertCrossRatio U hxy
            have hpow_lt : hilbertCrossRatio U x y ^ s < hilbertCrossRatio U x y ^ t :=
              Real.rpow_lt_rpow_of_exponent_lt hc1 hlt
            have htn : 0 < tNeg U x y := tNeg_pos U hxy
            have htp : 1 < tPos U x y := one_lt_tPos U hxy
            have hpow_s : 0 < hilbertCrossRatio U x y ^ s :=
              Real.rpow_pos_of_pos (lt_trans zero_lt_one hc1) s
            have hpow_t : 0 < hilbertCrossRatio U x y ^ t :=
              Real.rpow_pos_of_pos (lt_trans zero_lt_one hc1) t
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            have hdiff : 0 < tNeg U x y * tPos U x y * (tPos U x y + tNeg U x y) *
                (hilbertCrossRatio U x y ^ t - hilbertCrossRatio U x y ^ s) := by
              have h1 : 0 < tNeg U x y * tPos U x y * (tPos U x y + tNeg U x y) := by positivity
              exact mul_pos h1 (sub_pos.mpr hpow_lt)
            linarith
          have hseg_eq : (hilbertSegment U x y s).val =
              x.val + (hilbertParam U x y s / hilbertParam U x y t) •
                ((hilbertSegment U x y t).val - x.val) := by
            change x.val + hilbertParam U x y s • (y.val - x.val) =
              x.val + (hilbertParam U x y s / hilbertParam U x y t) •
                (x.val + hilbertParam U x y t • (y.val - x.val) - x.val)
            rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hpt.1.ne']
          have hadd : dist x (hilbertSegment U x y t) =
              dist x (hilbertSegment U x y s) +
                dist (hilbertSegment U x y s) (hilbertSegment U x y t) :=
            hilbertDist_collinear_add U (div_pos hps.1 hpt.1)
              ((div_lt_one hpt.1).mpr hlt_param) hseg_eq
          rw [hdist_source s hs, hdist_source t ht] at hadd; linarith

/-- `(HilbertPoint U, hilbertDist U)` is a geodesic metric space. -/
instance instIsGeodesicSpaceHilbertPoint : TauCeti.IsGeodesicSpace (HilbertPoint U) where
  exists_isGeodesicSegment x y := ⟨hilbertSegment U x y, isGeodesicSegment_hilbertSegment U x y⟩

/-- Concatenating two geodesic segments `γ₁` (from `x` to `w`) and `γ₂` (from `w` to `y`) when
`dist x y = dist x w + dist w y` produces a geodesic segment from `x` to `y` passing through `w`
at time `t₀ = dist x w / dist x y` (or `1 / 2` when `dist x y = 0`). -/
theorem isGeodesicSegment_concat_of_dist_eq {X : Type*} [PseudoMetricSpace X]
    {x w y : X} {γ₁ γ₂ : ℝ → X}
    (h₁ : TauCeti.IsGeodesicSegment γ₁ x w) (h₂ : TauCeti.IsGeodesicSegment γ₂ w y)
    (hadd : dist x y = dist x w + dist w y) (hxy : 0 < dist x y)
    (hxw : 0 < dist x w) (hwy : 0 < dist w y) :
    TauCeti.IsGeodesicSegment
      (fun t ↦ if t ≤ dist x w / dist x y then γ₁ (t * (dist x y / dist x w))
               else γ₂ ((t - dist x w / dist x y) * (dist x y / dist w y))) x y := by
  set α : ℝ := dist x w / dist x y
  have hα0 : 0 < α := div_pos hxw hxy
  have hα1 : α < 1 := (div_lt_one hxy).mpr (by linarith)
  have h1α : 1 - α = dist w y / dist x y := by
    dsimp only [α]; field_simp [hxy.ne']; linarith
  have hsrc : (if (0 : ℝ) ≤ α then γ₁ (0 * (dist x y / dist x w))
      else γ₂ ((0 - α) * (dist x y / dist w y))) = x := by
    rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hα0.le nh), zero_mul, h₁.source]
  have htgt : (if (1 : ℝ) ≤ α then γ₁ (1 * (dist x y / dist x w))
      else γ₂ ((1 - α) * (dist x y / dist w y))) = y := by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hα1)), h1α]
    have hmul : (dist w y / dist x y) * (dist x y / dist w y) = 1 := by
      field_simp [hxy.ne', hwy.ne']
    rw [hmul, h₂.target]
  refine TauCeti.isGeodesicSegment_of_dist_le hsrc htgt ?_
  intro s hs t ht hst
  have hs0 : 0 ≤ s := hs.1
  have ht0 : 0 ≤ t := ht.1
  split_ifs with hsα htα htα
  · have hs' : s * (dist x y / dist x w) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hs0 (by positivity), ?_⟩
      have hle : s ≤ dist x w / dist x y := hsα
      calc s * (dist x y / dist x w) ≤ (dist x w / dist x y) * (dist x y / dist x w) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 1 := by field_simp [hxy.ne', hxw.ne']
    have ht' : t * (dist x y / dist x w) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg ht0 (by positivity), ?_⟩
      have hle : t ≤ dist x w / dist x y := htα
      calc t * (dist x y / dist x w) ≤ (dist x w / dist x y) * (dist x y / dist x w) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 1 := by field_simp [hxy.ne', hxw.ne']
    rw [h₁.dist_eq _ hs' _ ht',
      abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hst (by positivity)))]
    have hcalc : -(s * (dist x y / dist x w) - t * (dist x y / dist x w)) * dist x w =
        (t - s) * dist x y := by field_simp [hxw.ne']; ring
    linarith
  · have hs' : s * (dist x y / dist x w) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hs0 (by positivity), ?_⟩
      have hle : s ≤ dist x w / dist x y := hsα
      calc s * (dist x y / dist x w) ≤ (dist x w / dist x y) * (dist x y / dist x w) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 1 := by field_simp [hxy.ne', hxw.ne']
    have ht' : (t - α) * (dist x y / dist w y) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (by linarith) (by positivity), ?_⟩
      have hle : t - α ≤ 1 - α := by linarith [ht.2]
      calc (t - α) * (dist x y / dist w y) ≤ (1 - α) * (dist x y / dist w y) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 1 := by rw [h1α]; field_simp [hxy.ne', hwy.ne']
    have hd1 : dist (γ₁ (s * (dist x y / dist x w))) w = (α - s) * dist x y := by
      have h := h₁.dist_eq (s * (dist x y / dist x w)) hs' 1 (right_mem_Icc.mpr zero_le_one)
      rw [h₁.target, abs_of_nonpos (sub_nonpos.mpr hs'.2)] at h
      rw [h]; dsimp only [α]; field_simp [hxw.ne', hxy.ne']; ring
    have hd2 : dist w (γ₂ ((t - α) * (dist x y / dist w y))) = (t - α) * dist x y := by
      have h := h₂.dist_eq 0 (left_mem_Icc.mpr zero_le_one) ((t - α) * (dist x y / dist w y)) ht'
      rw [h₂.source, zero_sub, abs_neg, abs_of_nonneg ht'.1] at h
      rw [h]; field_simp [hwy.ne']
    calc dist (γ₁ (s * (dist x y / dist x w))) (γ₂ ((t - α) * (dist x y / dist w y)))
        ≤ dist (γ₁ (s * (dist x y / dist x w))) w +
            dist w (γ₂ ((t - α) * (dist x y / dist w y))) := dist_triangle _ _ _
      _ = (α - s) * dist x y + (t - α) * dist x y := by rw [hd1, hd2]
      _ = (t - s) * dist x y := by ring
  · linarith
  · have hs' : (s - α) * (dist x y / dist w y) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (by linarith) (by positivity), ?_⟩
      have hle : s - α ≤ 1 - α := by linarith [hs.2]
      calc (s - α) * (dist x y / dist w y) ≤ (1 - α) * (dist x y / dist w y) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 1 := by rw [h1α]; field_simp [hxy.ne', hwy.ne']
    have ht' : (t - α) * (dist x y / dist w y) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (by linarith) (by positivity), ?_⟩
      have hle : t - α ≤ 1 - α := by linarith [ht.2]
      calc (t - α) * (dist x y / dist w y) ≤ (1 - α) * (dist x y / dist w y) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 1 := by rw [h1α]; field_simp [hxy.ne', hwy.ne']
    rw [h₂.dist_eq _ hs' _ ht',
      abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))]
    have hcalc : -((s - α) * (dist x y / dist w y) - (t - α) * (dist x y / dist w y)) * dist w y =
        (t - s) * dist x y := by field_simp [hwy.ne']; ring
    linarith

end Geodesics

end Papers.arxiv_2311_05968
