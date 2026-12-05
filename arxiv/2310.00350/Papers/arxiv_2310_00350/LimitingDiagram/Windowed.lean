module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Papers.arxiv_2310_00350.Persistence.Diagram
public import Papers.arxiv_2310_00350.Persistence.Stability
public import Papers.arxiv_2310_00350.TorusGeometry.MeasurableEnum

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Windowed Euclidean $k$-Cluster Persistence and Stability

Defines the persistence half-plane `PersistenceHalfPlane`, centered boxes
$Q_L = [-L/2, L/2]^d$, the all-finite-moments predicate `HasAllFiniteMoments`, Euclidean
distance-weighted complete graphs on windowed point configurations, windowed persistent Betti
numbers `windowKClusterBetti`, and finite windowed persistence diagrams `windowKClusterDiagram`.

Establishes shift invariance, Minkowski-halo vertex-boundary stability, separated-union
additivity, measurability, and integrability of `windowKClusterBetti`.

## Main declarations

- `Papers.arxiv_2310_00350.PersistenceHalfPlane`,
  `Papers.arxiv_2310_00350.locallyCompactSpace_persistenceHalfPlane`:
  open above-diagonal half-plane $\{(x, y) \in \mathbb{R}^2 : x < y\}$.
- `Papers.arxiv_2310_00350.centeredBox`, `Papers.arxiv_2310_00350.volume_centeredBox`:
  centered Euclidean cube $Q_L = [-L/2, L/2]^d$ and its volume $L^d$.
- `Papers.arxiv_2310_00350.HasAllFiniteMoments`,
  `Papers.arxiv_2310_00350.hasAllFiniteMoments_iff_halfOpenUnitCube`:
  all finite window moments for stationary point processes.
- `Papers.arxiv_2310_00350.euclidDistWeight`, `Papers.arxiv_2310_00350.windowKClusterBetti`,
  `Papers.arxiv_2310_00350.windowKClusterDiagram`:
  Euclidean distance weights, windowed persistent Betti numbers, and persistence diagrams.
- `Papers.arxiv_2310_00350.windowKClusterBetti_vadd_eq_shift`,
  `Papers.arxiv_2310_00350.abs_windowKClusterBetti_sub_of_subset`,
  `Papers.arxiv_2310_00350.windowKClusterBetti_biUnion_eq_sum`,
  `Papers.arxiv_2310_00350.measurable_windowKClusterBetti`,
  `Papers.arxiv_2310_00350.integrable_windowKClusterBetti`:
  shift equivariance, Minkowski-halo boundary stability, separated-union additivity, measurability,
  and integrability.

## Source correspondence

- `main.tex` Section 6.2 (lines 531–552): centered window $Q_L$, all-finite-moments assumption,
  and windowed persistence diagrams.
- `main.tex` Appendix C (lines 764–808): vertex-boundary stability applied to Euclidean windows.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set SimpleGraph TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Persistence Half-Plane and Centered Boxes -/

section HalfPlaneAndBoxes

/-- The open above-diagonal persistence half-plane $\Delta := \{(b, d) \in \mathbb{R}^2 : b < d\}$,
carrying the canonical subspace topology and Borel $\sigma$-algebra. -/
abbrev PersistenceHalfPlane : Type := {p : ℝ × ℝ // p.1 < p.2}

/-- Embed a strictly above-diagonal `ℝ≥0 × ℝ≥0` pair into `PersistenceHalfPlane`. -/
def mkHalfPlanePt (p : ℝ≥0 × ℝ≥0) (hp : p.1 < p.2) : PersistenceHalfPlane :=
  ⟨((p.1 : ℝ), (p.2 : ℝ)), NNReal.coe_lt_coe.mpr hp⟩

/-- Underlying coordinates of `mkHalfPlanePt`. -/
@[simp]
theorem mkHalfPlanePt_val (p : ℝ≥0 × ℝ≥0) (hp : p.1 < p.2) :
    (mkHalfPlanePt p hp).1 = ((p.1 : ℝ), (p.2 : ℝ)) := by
  rfl

/-- `PersistenceHalfPlane` is locally compact as an open subset of `ℝ × ℝ`. -/
theorem locallyCompactSpace_persistenceHalfPlane : LocallyCompactSpace PersistenceHalfPlane :=
  (isOpen_lt continuous_fst continuous_snd).locallyCompactSpace

/-- Local instance of `LocallyCompactSpace PersistenceHalfPlane` (scoped to this paper
namespace). -/
scoped instance instLocallyCompactSpacePersistenceHalfPlane :
    LocallyCompactSpace PersistenceHalfPlane :=
  locallyCompactSpace_persistenceHalfPlane

/-- Centered Euclidean box $Q_L = [-L/2, L/2]^d \subseteq \mathbb{R}^d$ (`main.tex:540`). -/
def centeredBox (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, -(L / 2) ≤ x i ∧ x i ≤ L / 2}

/-- Definitional equality for `centeredBox`. -/
theorem centeredBox_def (d : ℕ) (L : ℝ) :
    centeredBox d L = {x : EuclideanSpace ℝ (Fin d) | ∀ i, -(L / 2) ≤ x i ∧ x i ≤ L / 2} := by
  rfl

/-- Membership characterization for `centeredBox`. -/
@[simp, grind =]
theorem mem_centeredBox {d : ℕ} {L : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ centeredBox d L ↔ ∀ i : Fin d, -(L / 2) ≤ x i ∧ x i ≤ L / 2 := by
  rfl

/-- `centeredBox d (2 * n)` coincides with `ProbabilityTheory.closedCube d n`. -/
@[simp, grind =]
theorem centeredBox_two_mul_nat (d n : ℕ) :
    centeredBox d (2 * (n : ℝ)) = closedCube d n := by
  ext x
  simp only [mem_centeredBox, mem_closedCube]
  have h : (2 * (n : ℝ)) / 2 = (n : ℝ) := by ring
  simp [h]

/-- Monotonicity of `centeredBox d` in the side length `L`. -/
theorem monotone_centeredBox (d : ℕ) : Monotone (centeredBox d) := by
  intro L₁ L₂ hL x hx i
  have hi := hx i
  exact ⟨by linarith, by linarith⟩

/-- Every `centeredBox d L` is compact. -/
theorem isCompact_centeredBox (d : ℕ) (L : ℝ) : IsCompact (centeredBox d L) := by
  have hpre : centeredBox d L =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
        Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-(L / 2)) (L / 2)) := by
    ext x
    simp only [mem_centeredBox, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_const]
  rw [hpre]
  exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Every `centeredBox d L` is closed. -/
theorem isClosed_centeredBox (d : ℕ) (L : ℝ) : IsClosed (centeredBox d L) :=
  (isCompact_centeredBox d L).isClosed

/-- Every `centeredBox d L` is bounded. -/
theorem isBounded_centeredBox (d : ℕ) (L : ℝ) : IsBounded (centeredBox d L) :=
  (isCompact_centeredBox d L).isBounded

/-- Every `centeredBox d L` is Borel measurable. -/
theorem measurableSet_centeredBox (d : ℕ) (L : ℝ) : MeasurableSet (centeredBox d L) :=
  (isClosed_centeredBox d L).measurableSet

/-- Exact Lebesgue volume of `centeredBox d L` for `0 ≤ L`: `volume (centeredBox d L) = L ^ d`. -/
@[simp, grind =]
theorem volume_centeredBox (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredBox d L) = ENNReal.ofReal (L ^ d) := by
  have hpre : centeredBox d L =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
        Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-(L / 2)) (L / 2)) := by
    ext x
    simp only [mem_centeredBox, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_const]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  have hsub : L / 2 - -(L / 2) = L := by ring
  simp only [Real.volume_Icc, hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow hL d).symm

/-- `centeredBox d L` is convex. -/
theorem convex_centeredBox (d : ℕ) (L : ℝ) : Convex ℝ (centeredBox d L) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

/-- For `0 < L`, `Metric.ball 0 (L / 2)` is contained in `centeredBox d L`. -/
theorem ball_zero_subset_centeredBox (d : ℕ) (L : ℝ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2) ⊆ centeredBox d L := by
  intro x hx i
  have hnorm : ‖x‖ < L / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have habs : |x i| < L / 2 := (PiLp.norm_apply_le x i).trans_lt hnorm
  exact ⟨(neg_lt_of_abs_lt habs).le, (lt_of_abs_lt habs).le⟩

/-- A stationary point-process law `P` on `PointConfig (EuclideanSpace ℝ (Fin d))` has all finite
window moments if every bounded measurable window has finite `m`-th moment for every `m : ℕ`
(`main.tex:542`). -/
def HasAllFiniteMoments {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ Λ : Set (EuclideanSpace ℝ (Fin d)), IsBounded Λ → MeasurableSet Λ →
    ∀ m : ℕ, ∫⁻ ω, ((ω.pts ∩ Λ).encard : ℝ≥0∞) ^ m ∂P ≠ ∞

/-- Definitional equality for `HasAllFiniteMoments`. -/
theorem hasAllFiniteMoments_def {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) :
    HasAllFiniteMoments P =
      (∀ Λ : Set (EuclideanSpace ℝ (Fin d)), IsBounded Λ → MeasurableSet Λ →
        ∀ m : ℕ, ∫⁻ ω, ((ω.pts ∩ Λ).encard : ℝ≥0∞) ^ m ∂P ≠ ∞) := by
  rfl

/-- Characterization of `HasAllFiniteMoments`. -/
@[simp, grind =]
theorem hasAllFiniteMoments_iff {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} :
    HasAllFiniteMoments P ↔
      ∀ Λ : Set (EuclideanSpace ℝ (Fin d)), IsBounded Λ → MeasurableSet Λ →
        ∀ m : ℕ, ∫⁻ ω, ((ω.pts ∩ Λ).encard : ℝ≥0∞) ^ m ∂P ≠ ∞ := by
  rfl

/-- `HasAllFiniteMoments P` immediately gives finite first moment on `halfOpenUnitCube d`. -/
theorem HasAllFiniteMoments.lintegral_halfOpenUnitCube_ne_top {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} (hmom : HasAllFiniteMoments P) :
    ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞ := by
  simpa using hmom (halfOpenUnitCube d) (isBounded_halfOpenUnitCube d)
    (measurableSet_halfOpenUnitCube d) 1

/-- Finite sum power bound in `ℝ≥0∞`. -/
private lemma finset_sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι)
    (a : ι → ℝ≥0∞) (m : ℕ) :
    (∑ i ∈ s, a i) ^ m ≤ (max (s.card : ℝ≥0∞) 1) ^ m * (1 + ∑ i ∈ s, a i ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [zero_pow hm.ne']
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image s a hne
      have hsum_le : ∑ i ∈ s, a i ≤ (s.card : ℝ≥0∞) * a i₀ := by
        calc
          ∑ i ∈ s, a i ≤ ∑ _i ∈ s, a i₀ := Finset.sum_le_sum fun i hi ↦ hmax i hi
          _ = (s.card : ℝ≥0∞) * a i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (s.card : ℝ≥0∞) ≤ max (s.card : ℝ≥0∞) 1 := le_max_left _ _
      have hpow_le : a i₀ ^ m ≤ 1 + ∑ i ∈ s, a i ^ m :=
        (Finset.single_le_sum (f := fun i ↦ a i ^ m) (fun _ _ ↦ zero_le) hi₀).trans
          le_add_self
      calc
        (∑ i ∈ s, a i) ^ m ≤ ((s.card : ℝ≥0∞) * a i₀) ^ m := pow_le_pow_left' hsum_le m
        _ = (s.card : ℝ≥0∞) ^ m * a i₀ ^ m := mul_pow _ _ _
        _ ≤ (max (s.card : ℝ≥0∞) 1) ^ m * (1 + ∑ i ∈ s, a i ^ m) :=
          mul_le_mul' (pow_le_pow_left' hcard_le m) hpow_le

/-- For a stationary probability law `P`, having all finite moments on `halfOpenUnitCube d` is
equivalent to `HasAllFiniteMoments P`. -/
theorem hasAllFiniteMoments_iff_halfOpenUnitCube {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P) :
    HasAllFiniteMoments P ↔
      ∀ m : ℕ, ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ^ m ∂P ≠ ∞ := by
  constructor
  · intro h m
    exact h (halfOpenUnitCube d) (isBounded_halfOpenUnitCube d)
      (measurableSet_halfOpenUnitCube d) m
  · intro hunit Λ hΛb _hΛm m
    obtain ⟨n, hn⟩ := exists_subset_halfOpenCube_of_isBounded hΛb
    have hpt (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
        ((ω.pts ∩ Λ).encard : ℝ≥0∞) ≤
          ∑ k ∈ latticeIndexFinset d n, ((ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) := by
      calc
        ((ω.pts ∩ Λ).encard : ℝ≥0∞) ≤ ((ω.pts ∩ halfOpenCube d n).encard : ℝ≥0∞) := by
          exact_mod_cast Set.encard_le_encard (Set.inter_subset_inter_right ω.pts hn)
        _ = ((ω.pts ∩ ⋃ k ∈ latticeIndexFinset d n, latticeCube d k).encard : ℝ≥0∞) := by
          rw [biUnion_latticeIndexFinset_latticeCube]
        _ = ((⋃ k ∈ latticeIndexFinset d n, ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) := by
          rw [Set.inter_iUnion₂]
        _ ≤ ∑ k ∈ latticeIndexFinset d n, ((ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) := by
          classical
          induction (latticeIndexFinset d n) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            have hun : ((ω.pts ∩ latticeCube d a ∪
                ⋃ k ∈ s, ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) ≤
                ((ω.pts ∩ latticeCube d a).encard : ℝ≥0∞) +
                  ((⋃ k ∈ s, ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) := by
              exact_mod_cast Set.encard_union_le _ _
            exact hun.trans (add_le_add_right ih _)
    have hlat_eq (k : Fin d → ℤ) :
        ∫⁻ ω, ((ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) ^ m ∂P =
          ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ^ m ∂P := by
      let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (k i : ℝ)
      have hmeas : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
          ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ^ m :=
        (measurable_from_top.comp
          (measurable_encard_inter_of_isBounded (isBounded_halfOpenUnitCube d)
            (measurableSet_halfOpenUnitCube d))).pow_const m
      have hmap := lintegral_map (μ := P) hmeas (PointConfig.measurable_shift v)
      rw [isStationaryConfigLaw_iff.mp hstat v] at hmap
      rw [hmap]
      refine lintegral_congr fun ω ↦ ?_
      congr 1
      rw [latticeCube_eq_vadd_halfOpenUnitCube]
      have hset : (ω.shift v).pts ∩ halfOpenUnitCube d =
          (fun y ↦ y - v) '' (ω.pts ∩ (v +ᵥ halfOpenUnitCube d)) := by
        ext x
        simp only [mem_inter_iff, PointConfig.mem_pts_shift, mem_image, mem_vadd_set, vadd_eq_add]
        refine ⟨fun ⟨hxω, hxU⟩ ↦ ⟨x + v, ⟨hxω, x, hxU, add_comm v x⟩, add_sub_cancel_right x v⟩,
          fun ⟨y, ⟨hyω, z, hzU, hzy⟩, hyx⟩ ↦ ?_⟩
        have hy : y = x + v := eq_add_of_sub_eq hyx
        exact ⟨hy ▸ hyω, add_left_cancel (hzy.trans (hy.trans (add_comm x v))) ▸ hzU⟩
      rw [hset, (sub_left_injective (b := v)).injOn.encard_image]
    have hlt : ∫⁻ ω, ((ω.pts ∩ Λ).encard : ℝ≥0∞) ^ m ∂P < ∞ := by
      let C : ℝ≥0∞ := (max ((latticeIndexFinset d n).card : ℝ≥0∞) 1) ^ m
      have hC_ne : C ≠ ∞ :=
        ENNReal.pow_ne_top (max_ne_top (ENNReal.natCast_ne_top _) ENNReal.one_ne_top)
      have hlat_meas (k : Fin d → ℤ) :
          Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
            ((ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) ^ m := by
        have hk_bdd : IsBounded (latticeCube d k) := by
          rw [latticeCube_eq_vadd_halfOpenUnitCube]
          exact isBounded_vadd _ (isBounded_halfOpenUnitCube d)
        exact (measurable_from_top.comp
          (measurable_encard_inter_of_isBounded hk_bdd
            (measurableSet_latticeCube d k))).pow_const m
      have hsum_int :
          ∫⁻ ω, (∑ k ∈ latticeIndexFinset d n,
              ((ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) ^ m) ∂P =
            ∑ k ∈ latticeIndexFinset d n,
              ∫⁻ ω, ((ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) ^ m ∂P := by
        classical
        induction (latticeIndexFinset d n) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left (hlat_meas a), ih]
      calc
        ∫⁻ ω, ((ω.pts ∩ Λ).encard : ℝ≥0∞) ^ m ∂P
            ≤ ∫⁻ ω, (∑ k ∈ latticeIndexFinset d n,
                ((ω.pts ∩ latticeCube d k).encard : ℝ≥0∞)) ^ m ∂P :=
          lintegral_mono fun ω ↦ pow_le_pow_left' (hpt ω) m
        _ ≤ ∫⁻ ω, C * (1 + ∑ k ∈ latticeIndexFinset d n,
              ((ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) ^ m) ∂P :=
          lintegral_mono fun ω ↦ finset_sum_pow_le_card_pow_mul_sum_pow _ _ m
        _ = C * ∫⁻ ω, (1 + ∑ k ∈ latticeIndexFinset d n,
              ((ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) ^ m) ∂P :=
          lintegral_const_mul' C _ hC_ne
        _ = C * (1 + ∑ k ∈ latticeIndexFinset d n,
              ∫⁻ ω, ((ω.pts ∩ latticeCube d k).encard : ℝ≥0∞) ^ m ∂P) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hsum_int]
        _ = C * (1 + ((latticeIndexFinset d n).card : ℝ≥0∞) *
              ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ^ m ∂P) := by
          simp_rw [hlat_eq, Finset.sum_const, nsmul_eq_mul]
        _ < ∞ := by
          refine ENNReal.mul_lt_top hC_ne.lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ?_⟩)
          exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hunit m).lt_top
    exact hlt.ne

end HalfPlaneAndBoxes

/-! ### 2. Windowed Euclidean $k$-Cluster Persistence and Basic Properties -/

section WindowedPersistence

/-- Pairwise Euclidean distance edge weight on a subtype `V` of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclidDistWeight {d : ℕ} {V : Type*} (f : V → EuclideanSpace ℝ (Fin d)) :
    Sym2 V → ℝ≥0 :=
  Sym2.lift ⟨fun u v ↦ ⟨dist (f u) (f v), dist_nonneg⟩,
    fun u v ↦ Subtype.ext (dist_comm (f u) (f v))⟩

/-- Evaluation of `euclidDistWeight` on `s(u, v)`. -/
@[simp]
theorem euclidDistWeight_mk {d : ℕ} {V : Type*} (f : V → EuclideanSpace ℝ (Fin d)) (u v : V) :
    (euclidDistWeight f s(u, v) : ℝ) = dist (f u) (f v) := by
  rfl

/-- Windowed $k$-cluster persistent Betti number $\beta_0^{r, s}((\omega \cap Q)^{(k)})$ on a
bounded window `Q ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def windowKClusterBetti {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℕ :=
  kClusterPersistentBetti (⊤ : SimpleGraph (ω.windowFinset hQb))
    (euclidDistWeight (Subtype.val : ω.windowFinset hQb → EuclideanSpace ℝ (Fin d))) k r s hrs

/-- Definitional equality for `windowKClusterBetti`. -/
theorem windowKClusterBetti_def {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    windowKClusterBetti hQb k r s hrs ω =
      kClusterPersistentBetti (⊤ : SimpleGraph (ω.windowFinset hQb))
        (euclidDistWeight (Subtype.val : ω.windowFinset hQb → EuclideanSpace ℝ (Fin d)))
        k r s hrs := by
  rfl

/-- Windowed finite $k$-cluster persistence diagram $\mathrm{Dgm}^{(k)}(\omega \cap Q)$ on a
bounded window `Q ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def windowKClusterDiagram {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    Multiset (ℝ≥0 × ℝ≥0) :=
  kClusterDiagram (⊤ : SimpleGraph (ω.windowFinset hQb))
    (euclidDistWeight (Subtype.val : ω.windowFinset hQb → EuclideanSpace ℝ (Fin d))) k

/-- Definitional equality for `windowKClusterDiagram`. -/
theorem windowKClusterDiagram_def {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    windowKClusterDiagram hQb k ω =
      kClusterDiagram (⊤ : SimpleGraph (ω.windowFinset hQb))
        (euclidDistWeight (Subtype.val : ω.windowFinset hQb → EuclideanSpace ℝ (Fin d))) k := by
  rfl

/-- Linear upper bound `windowKClusterBetti hQb k r s hrs ω ≤ (ω.pts ∩ Q).ncard`. -/
theorem windowKClusterBetti_le_ncard {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    windowKClusterBetti hQb k r s hrs ω ≤ (ω.pts ∩ Q).ncard := by
  calc
    windowKClusterBetti hQb k r s hrs ω ≤ Fintype.card (ω.windowFinset hQb) :=
      kClusterPersistentBetti_le_card _ _ _ _
    _ = (ω.windowFinset hQb).card := Fintype.card_coe _
    _ = (ω.pts ∩ Q).ncard := ω.card_windowFinset_eq_ncard hQb

/-- Linear upper bound `(windowKClusterDiagram hQb k ω).card ≤ (ω.pts ∩ Q).ncard`. -/
theorem card_windowKClusterDiagram_le_ncard {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    (windowKClusterDiagram hQb k ω).card ≤ (ω.pts ∩ Q).ncard := by
  calc
    (windowKClusterDiagram hQb k ω).card ≤ Fintype.card (ω.windowFinset hQb) :=
      card_kClusterDiagram_le_card _ _ _
    _ = (ω.windowFinset hQb).card := Fintype.card_coe _
    _ = (ω.pts ∩ Q).ncard := ω.card_windowFinset_eq_ncard hQb

/-- Every bar `(b, d)` in `windowKClusterDiagram hQb k ω` satisfies `b < d`. -/
theorem lt_of_mem_windowKClusterDiagram {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    {p : ℝ≥0 × ℝ≥0} (hp : p ∈ windowKClusterDiagram hQb k ω) : p.1 < p.2 :=
  lt_of_mem_kClusterDiagram hp

/-- In dimension `d = 0`, every finite window contains at most one point, so
`windowKClusterDiagram hQb k ω = 0`. -/
theorem windowKClusterDiagram_dim_zero {Q : Set (EuclideanSpace ℝ (Fin 0))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin 0))) :
    windowKClusterDiagram hQb k ω = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro p hp
  obtain ⟨u, v, huv, _⟩ := snd_mem_weights_of_mem_kClusterDiagram hp
  exact huv (Subsingleton.elim u v)

/-- `windowKClusterBetti` is independent of the boundedness proof and congruent under set equality
of windows. -/
theorem windowKClusterBetti_congr_set {d : ℕ} {Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hQ₁ : IsBounded Q₁) (hQ₂ : IsBounded Q₂) (hQ : Q₁ = Q₂) (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    windowKClusterBetti hQ₁ k r s hrs ω = windowKClusterBetti hQ₂ k r s hrs ω := by
  subst hQ
  rfl

/-- `windowKClusterBetti` on an empty window is `0`. -/
theorem windowKClusterBetti_empty {d : ℕ} (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    windowKClusterBetti (isBounded_empty : IsBounded (∅ : Set (EuclideanSpace ℝ (Fin d))))
      k r s hrs ω = 0 := by
  have hle := windowKClusterBetti_le_ncard
    (isBounded_empty : IsBounded (∅ : Set (EuclideanSpace ℝ (Fin d)))) k hrs ω
  simp only [inter_empty, Set.ncard_empty, Nat.le_zero] at hle
  exact hle

/-- Shifting a window by `v` matches shifting the point configuration by `v`. -/
theorem windowKClusterBetti_vadd_eq_shift {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (v : EuclideanSpace ℝ (Fin d)) (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    windowKClusterBetti (isBounded_vadd v hQb) k r s hrs ω =
      windowKClusterBetti hQb k r s hrs (ω.shift v) := by
  have hwf := ω.windowFinset_shift v hQb
  let e : (ω.windowFinset (isBounded_vadd v hQb)) ≃ ((ω.shift v).windowFinset hQb) :=
    { toFun := fun x ↦ ⟨x.1 - v, by rw [hwf]; exact Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨y.1 + v, by
        have hy : y.1 ∈ (ω.windowFinset (isBounded_vadd v hQb)).map
            (Equiv.subRight v).toEmbedding := hwf ▸ y.2
        obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp hy
        have hEq : a = y.1 + v := eq_add_of_sub_eq hay
        exact hEq ▸ ha⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 v)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 v) }
  refine kClusterPersistentBetti_congr_equiv e (fun u w ↦ ?_) (fun u w _ ↦ ?_) k hrs
  · simp [e.injective.ne_iff]
  · apply Subtype.ext
    change dist u.1 w.1 = dist (u.1 - v) (w.1 - v)
    rw [dist_sub_right]

/-- Adding isolated vertices to a finite weighted graph changes `kClusterPersistentBetti` by at
most the number of isolated vertices. -/
private lemma abs_kClusterPersistentBetti_sum_bot_sub_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (W₁ : Sym2 V₁ → ℝ≥0) (W : Sym2 (V₁ ⊕ V₂) → ℝ≥0)
    (hW₁ : ∀ u v, G₁.Adj u v → W s(.inl u, .inl v) = W₁ s(u, v))
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    |(kClusterPersistentBetti (G₁.sum (⊥ : SimpleGraph V₂)) W k r s hrs : ℤ) -
      (kClusterPersistentBetti G₁ W₁ k r s hrs : ℤ)| ≤ (Fintype.card V₂ : ℤ) := by
  have hsum := kClusterPersistentBetti_sum G₁ W₁ (⊥ : SimpleGraph V₂) (fun _ ↦ 0) W hW₁
    (fun _ _ h ↦ h.elim) k hrs
  have hbot : kClusterPersistentBetti (⊥ : SimpleGraph V₂) (fun _ ↦ 0) k r s hrs ≤
      Fintype.card V₂ := kClusterPersistentBetti_le_card _ _ _ _
  rw [hsum, abs_le]
  omega

/-- **Minkowski-halo vertex-boundary stability**: restricting a bounded window `Q` to `U ⊆ Q`
changes `windowKClusterBetti` by at most `2 * |ω.pts ∩ (Q ∩ minkowskiHalo (Q \ U) s)|`. -/
theorem abs_windowKClusterBetti_sub_of_subset {d : ℕ}
    {U Q : Set (EuclideanSpace ℝ (Fin d))} (hQb : IsBounded Q) (hUQ : U ⊆ Q)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    |(windowKClusterBetti hQb k r s hrs ω : ℤ) -
      (windowKClusterBetti (hQb.subset hUQ) k r s hrs ω : ℤ)| ≤
      2 * ((ω.pts ∩ (Q ∩ minkowskiHalo (Q \ U) (s : ℝ))).ncard : ℤ) := by
  classical
  let hUb : IsBounded U := hQb.subset hUQ
  let VQ := ω.windowFinset hQb
  let VU := ω.windowFinset hUb
  let W : Sym2 VQ → ℝ≥0 := euclidDistWeight (Subtype.val : VQ → EuclideanSpace ℝ (Fin d))
  let WU : Sym2 VU → ℝ≥0 := euclidDistWeight (Subtype.val : VU → EuclideanSpace ℝ (Fin d))
  let G₂ : SimpleGraph VQ :=
    { Adj := fun x y ↦ x ≠ y ∧ x.1 ∈ VU ∧ y.1 ∈ VU
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let B : Finset VQ := Finset.univ.filter fun x : VQ ↦ x.1 ∈ minkowskiHalo (Q \ U) (s : ℝ)
  have hB_card : B.card = (ω.pts ∩ (Q ∩ minkowskiHalo (Q \ U) (s : ℝ))).ncard := by
    have himg : (B.image (Subtype.val : VQ → EuclideanSpace ℝ (Fin d)) : Set _) =
        ω.pts ∩ (Q ∩ minkowskiHalo (Q \ U) (s : ℝ)) := by
      ext y
      simp only [Finset.coe_image, mem_image, Finset.mem_coe, B, Finset.mem_filter,
        Finset.mem_univ, true_and, Subtype.exists, exists_and_right, exists_eq_right,
        mem_inter_iff]
      simp only [VQ, PointConfig.mem_windowFinset]
      tauto
    rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]
  have hstab :
      |(kClusterPersistentBetti (⊤ : SimpleGraph VQ) W k r s hrs : ℤ) -
        (kClusterPersistentBetti G₂ W k r s hrs : ℤ)| ≤ (B.card : ℤ) := by
    refine abs_kClusterPersistentBetti_sub_le_card_boundary ⊤ G₂ W W B k hrs ?_
    intro t ht x y hxB
    have ht_le : (t : ℝ) ≤ (s : ℝ) := by
      rcases ht with rfl | rfl
      · exact NNReal.coe_le_coe.mpr hrs
      · exact le_rfl
    have hxnot : x.1 ∉ minkowskiHalo (Q \ U) (s : ℝ) := fun h ↦
      hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    have hxU : x.1 ∈ VU := by
      rw [PointConfig.mem_windowFinset]
      have hxQ := (PointConfig.mem_windowFinset ω hQb).mp x.2
      refine ⟨hxQ.1, ?_⟩
      by_contra hnotU
      exact hxnot (subset_minkowskiHalo (Q \ U) s.coe_nonneg ⟨hxQ.2, hnotU⟩)
    simp only [standardSublevel_adj, top_adj, G₂]
    constructor
    · rintro ⟨hne, hwt⟩
      have hdist : dist x.1 y.1 ≤ (s : ℝ) := (NNReal.coe_le_coe.mpr hwt).trans ht_le
      have hyU : y.1 ∈ VU := by
        rw [PointConfig.mem_windowFinset]
        have hyQ := (PointConfig.mem_windowFinset ω hQb).mp y.2
        refine ⟨hyQ.1, ?_⟩
        by_contra hnotU
        exact hxnot (mem_minkowskiHalo.mpr ⟨y.1, ⟨hyQ.2, hnotU⟩, hdist⟩)
      exact ⟨⟨hne, hxU, hyU⟩, hwt⟩
    · rintro ⟨⟨hne, _, _⟩, hwt⟩
      exact ⟨hne, hwt⟩
  let Vout : Finset VQ := Finset.univ.filter fun x : VQ ↦ x.1 ∉ VU
  have hVout_le : Vout.card ≤ B.card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ x, subset_minkowskiHalo (Q \ U) s.coe_nonneg ?_⟩
    have hxQ := (PointConfig.mem_windowFinset ω hQb).mp x.2
    refine ⟨hxQ.2, fun hxU ↦ hx.2 ((PointConfig.mem_windowFinset ω hUb).mpr ⟨hxQ.1, hxU⟩)⟩
  let e : VQ ≃ VU ⊕ Vout :=
    { toFun := fun x ↦
        if hx : x.1 ∈ VU then .inl ⟨x.1, hx⟩
        else .inr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      invFun := fun z ↦
        match z with
        | .inl u => ⟨u.1, (PointConfig.mem_windowFinset ω hQb).mpr
            ⟨((PointConfig.mem_windowFinset ω hUb).mp u.2).1,
              hUQ ((PointConfig.mem_windowFinset ω hUb).mp u.2).2⟩⟩
        | .inr v => v.1
      left_inv := fun x ↦ by
        by_cases hx : x.1 ∈ VU <;> simp [hx]
      right_inv := fun z ↦ by
        rcases z with u | v
        · simp [u.2]
        · have hv : v.1.1 ∉ VU := (Finset.mem_filter.mp v.2).2
          simp [hv] }
  let Wsum : Sym2 (VU ⊕ Vout) → ℝ≥0 := fun a ↦ W (a.map e.symm)
  have hG₂_iso : kClusterPersistentBetti G₂ W k r s hrs =
      kClusterPersistentBetti ((⊤ : SimpleGraph VU).sum (⊥ : SimpleGraph Vout)) Wsum k r s hrs := by
    refine kClusterPersistentBetti_congr_equiv e (fun x y ↦ ?_) (fun x y _ ↦ ?_) k hrs
    · by_cases hx : x.1 ∈ VU <;> by_cases hy : y.1 ∈ VU
      · change (x ≠ y ∧ x.1 ∈ VU ∧ y.1 ∈ VU) ↔ _
        simp only [e, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, sum_adj_inl, top_adj, and_true]
        exact ⟨fun hne hEq ↦ hne (Subtype.ext (congrArg (Subtype.val : VU → _) hEq)),
          fun hne hEq ↦ hne (Subtype.ext (congrArg (Subtype.val : VQ → _) hEq))⟩
      · change (x ≠ y ∧ x.1 ∈ VU ∧ y.1 ∈ VU) ↔ _
        simp only [e, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, not_adj_sum_inl_inr, and_false]
      · change (x ≠ y ∧ x.1 ∈ VU ∧ y.1 ∈ VU) ↔ _
        simp only [e, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, false_and, and_false, false_iff]
        intro hadj
        exact not_adj_sum_inl_inr _ _ hadj.symm
      · change (x ≠ y ∧ x.1 ∈ VU ∧ y.1 ∈ VU) ↔ _
        simp only [e, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, sum_adj_inr, bot_adj, and_false]
    · simp only [Wsum, Sym2.map_mk, Equiv.symm_apply_apply]
  have hWsum_inl : ∀ u v : VU, (⊤ : SimpleGraph VU).Adj u v →
      Wsum s(.inl u, .inl v) = WU s(u, v) := by
    intro u v _
    apply Subtype.ext
    change dist u.1 v.1 = dist u.1 v.1
    rfl
  have hisol := abs_kClusterPersistentBetti_sum_bot_sub_le (⊤ : SimpleGraph VU) WU Wsum
    hWsum_inl k hrs
  rw [← hG₂_iso, Fintype.card_coe] at hisol
  have htri : |(windowKClusterBetti hQb k r s hrs ω : ℤ) -
      (windowKClusterBetti hUb k r s hrs ω : ℤ)| ≤
      |(kClusterPersistentBetti (⊤ : SimpleGraph VQ) W k r s hrs : ℤ) -
        (kClusterPersistentBetti G₂ W k r s hrs : ℤ)| +
      |(kClusterPersistentBetti G₂ W k r s hrs : ℤ) -
        (kClusterPersistentBetti (⊤ : SimpleGraph VU) WU k r s hrs : ℤ)| := by
    simpa [windowKClusterBetti_def, VQ, VU, W, WU] using
      abs_sub_le (kClusterPersistentBetti (⊤ : SimpleGraph VQ) W k r s hrs : ℤ)
        (kClusterPersistentBetti G₂ W k r s hrs : ℤ)
        (kClusterPersistentBetti (⊤ : SimpleGraph VU) WU k r s hrs : ℤ)
  have hVout_le_int : (Vout.card : ℤ) ≤ (B.card : ℤ) := Int.ofNat_le.mpr hVout_le
  rw [← hB_card]
  linarith

/-- Binary separated-union additivity: if `A` and `B` are bounded windows separated by Euclidean
distance `> s`, then `windowKClusterBetti` on `A ∪ B` equals the sum of its values on `A` and
`B`. -/
theorem windowKClusterBetti_union_eq_add {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hAb : IsBounded A) (hBb : IsBounded B)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, (s : ℝ) < dist x y)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    windowKClusterBetti (hAb.union hBb) k r s hrs ω =
      windowKClusterBetti hAb k r s hrs ω + windowKClusterBetti hBb k r s hrs ω := by
  classical
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
    have h := hsep x hxA x hxB
    rw [_root_.dist_self] at h
    exact not_lt_of_ge s.coe_nonneg h
  let VAB := ω.windowFinset (hAb.union hBb)
  let VA := ω.windowFinset hAb
  let VB := ω.windowFinset hBb
  let WAB : Sym2 VAB → ℝ≥0 := euclidDistWeight (Subtype.val : VAB → EuclideanSpace ℝ (Fin d))
  let WA : Sym2 VA → ℝ≥0 := euclidDistWeight (Subtype.val : VA → EuclideanSpace ℝ (Fin d))
  let WB : Sym2 VB → ℝ≥0 := euclidDistWeight (Subtype.val : VB → EuclideanSpace ℝ (Fin d))
  let e : VAB ≃ VA ⊕ VB :=
    { toFun := fun x ↦
        if hx : x.1 ∈ VA then .inl ⟨x.1, hx⟩
        else .inr ⟨x.1, by
          have hxAB := (PointConfig.mem_windowFinset ω (hAb.union hBb)).mp x.2
          rw [PointConfig.mem_windowFinset]
          refine ⟨hxAB.1, hxAB.2.resolve_left fun hxA ↦ hx ?_⟩
          exact (PointConfig.mem_windowFinset ω hAb).mpr ⟨hxAB.1, hxA⟩⟩
      invFun := fun z ↦
        match z with
        | .inl u => ⟨u.1, (PointConfig.mem_windowFinset ω (hAb.union hBb)).mpr
            ⟨((PointConfig.mem_windowFinset ω hAb).mp u.2).1,
              Or.inl ((PointConfig.mem_windowFinset ω hAb).mp u.2).2⟩⟩
        | .inr v => ⟨v.1, (PointConfig.mem_windowFinset ω (hAb.union hBb)).mpr
            ⟨((PointConfig.mem_windowFinset ω hBb).mp v.2).1,
              Or.inr ((PointConfig.mem_windowFinset ω hBb).mp v.2).2⟩⟩
      left_inv := fun x ↦ by
        by_cases hx : x.1 ∈ VA <;> simp [hx]
      right_inv := fun z ↦ by
        rcases z with u | v
        · simp [u.2]
        · have hv : v.1 ∉ VA := fun hmem ↦
            Set.disjoint_left.mp hdisj
              ((PointConfig.mem_windowFinset ω hAb).mp hmem).2
              ((PointConfig.mem_windowFinset ω hBb).mp v.2).2
          simp [hv] }
  let Wsum : Sym2 (VA ⊕ VB) → ℝ≥0 := fun a ↦ WAB (a.map e.symm)
  let Gsplit : SimpleGraph VAB :=
    { Adj := fun x y ↦ x ≠ y ∧ ((x.1 ∈ VA ∧ y.1 ∈ VA) ∨ (x.1 ∈ VB ∧ y.1 ∈ VB))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hsub_eq : ∀ t : ℝ≥0, t ≤ s →
      standardSublevel (⊤ : SimpleGraph VAB) WAB t = standardSublevel Gsplit WAB t := by
    intro t ht
    ext x y
    simp only [standardSublevel_adj, top_adj, Gsplit]
    constructor
    · rintro ⟨hne, hwt⟩
      have hdist : dist x.1 y.1 ≤ (s : ℝ) :=
        (NNReal.coe_le_coe.mpr hwt).trans (NNReal.coe_le_coe.mpr ht)
      have hxAB := (PointConfig.mem_windowFinset ω (hAb.union hBb)).mp x.2
      have hyAB := (PointConfig.mem_windowFinset ω (hAb.union hBb)).mp y.2
      refine ⟨⟨hne, ?_⟩, hwt⟩
      rcases hxAB.2 with hxA | hxB <;> rcases hyAB.2 with hyA | hyB
      · exact Or.inl ⟨(PointConfig.mem_windowFinset ω hAb).mpr ⟨hxAB.1, hxA⟩,
          (PointConfig.mem_windowFinset ω hAb).mpr ⟨hyAB.1, hyA⟩⟩
      · exact absurd (hsep x.1 hxA y.1 hyB) (not_lt_of_ge hdist)
      · rw [_root_.dist_comm] at hdist
        exact absurd (hsep y.1 hyA x.1 hxB) (not_lt_of_ge hdist)
      · exact Or.inr ⟨(PointConfig.mem_windowFinset ω hBb).mpr ⟨hxAB.1, hxB⟩,
          (PointConfig.mem_windowFinset ω hBb).mpr ⟨hyAB.1, hyB⟩⟩
    · rintro ⟨⟨hne, _⟩, hwt⟩
      exact ⟨hne, hwt⟩
  have hbetti_split :
      kClusterPersistentBetti (⊤ : SimpleGraph VAB) WAB k r s hrs =
        kClusterPersistentBetti Gsplit WAB k r s hrs := by
    rw [kClusterPersistentBetti_eq_ncard_activeComponents,
      kClusterPersistentBetti_eq_ncard_activeComponents,
      kClusterActiveComponents_def, kClusterActiveComponents_def]
    have hsz : ∀ x : VAB, clusterSize (⊤ : SimpleGraph VAB) WAB r x =
        clusterSize Gsplit WAB r x := fun x ↦ by
      rw [clusterSize_eq_ncard_supp, clusterSize_eq_ncard_supp, hsub_eq r hrs]
    exact ncard_activeComponents_congr_graph (hsub_eq s le_rfl) fun x ↦ by rw [hsz x]
  have hsplit_iso :
      kClusterPersistentBetti Gsplit WAB k r s hrs =
        kClusterPersistentBetti ((⊤ : SimpleGraph VA).sum (⊤ : SimpleGraph VB)) Wsum k r s hrs := by
    refine kClusterPersistentBetti_congr_equiv e (fun x y ↦ ?_) (fun x y _ ↦ ?_) k hrs
    · by_cases hx : x.1 ∈ VA <;> by_cases hy : y.1 ∈ VA
      · change (x ≠ y ∧ ((x.1 ∈ VA ∧ y.1 ∈ VA) ∨ (x.1 ∈ VB ∧ y.1 ∈ VB))) ↔ _
        simp only [e, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, sum_adj_inl, top_adj, and_self,
          true_or, and_true]
        exact ⟨fun hne hEq ↦ hne (Subtype.ext (congrArg (Subtype.val : VA → _) hEq)),
          fun hne hEq ↦ hne (Subtype.ext (congrArg (Subtype.val : VAB → _) hEq))⟩
      · have hxB : x.1 ∉ VB := fun h ↦ Set.disjoint_left.mp hdisj
          ((PointConfig.mem_windowFinset ω hAb).mp hx).2
          ((PointConfig.mem_windowFinset ω hBb).mp h).2
        change (x ≠ y ∧ ((x.1 ∈ VA ∧ y.1 ∈ VA) ∨ (x.1 ∈ VB ∧ y.1 ∈ VB))) ↔ _
        simp only [e, Equiv.coe_fn_mk, hx, hy, hxB, ↓reduceDIte, not_adj_sum_inl_inr,
          and_false, false_and, or_self]
      · have hyB : y.1 ∉ VB := fun h ↦ Set.disjoint_left.mp hdisj
          ((PointConfig.mem_windowFinset ω hAb).mp hy).2
          ((PointConfig.mem_windowFinset ω hBb).mp h).2
        change (x ≠ y ∧ ((x.1 ∈ VA ∧ y.1 ∈ VA) ∨ (x.1 ∈ VB ∧ y.1 ∈ VB))) ↔ _
        simp only [e, Equiv.coe_fn_mk, hx, hy, hyB, ↓reduceDIte, and_false, false_and, or_self,
          false_iff]
        intro hadj
        exact not_adj_sum_inl_inr _ _ hadj.symm
      · have hxB : x.1 ∈ VB := by
          have hxAB := (PointConfig.mem_windowFinset ω (hAb.union hBb)).mp x.2
          exact (PointConfig.mem_windowFinset ω hBb).mpr
            ⟨hxAB.1, hxAB.2.resolve_left fun h ↦ hx ((PointConfig.mem_windowFinset ω hAb).mpr
              ⟨hxAB.1, h⟩)⟩
        have hyB : y.1 ∈ VB := by
          have hyAB := (PointConfig.mem_windowFinset ω (hAb.union hBb)).mp y.2
          exact (PointConfig.mem_windowFinset ω hBb).mpr
            ⟨hyAB.1, hyAB.2.resolve_left fun h ↦ hy ((PointConfig.mem_windowFinset ω hAb).mpr
              ⟨hyAB.1, h⟩)⟩
        change (x ≠ y ∧ ((x.1 ∈ VA ∧ y.1 ∈ VA) ∨ (x.1 ∈ VB ∧ y.1 ∈ VB))) ↔ _
        simp only [e, Equiv.coe_fn_mk, hx, hy, hxB, hyB, ↓reduceDIte, sum_adj_inr, top_adj,
          and_self, or_true, and_true]
        exact ⟨fun hne hEq ↦ hne (Subtype.ext (congrArg (Subtype.val : VB → _) hEq)),
          fun hne hEq ↦ hne (Subtype.ext (congrArg (Subtype.val : VAB → _) hEq))⟩
    · simp only [Wsum, Sym2.map_mk, Equiv.symm_apply_apply]
  rw [windowKClusterBetti_def, hbetti_split, hsplit_iso]
  exact kClusterPersistentBetti_sum (⊤ : SimpleGraph VA) WA (⊤ : SimpleGraph VB) WB Wsum
    (fun u v _ ↦ by
      apply Subtype.ext
      change dist u.1 v.1 = dist u.1 v.1
      rfl)
    (fun u v _ ↦ by
      apply Subtype.ext
      change dist u.1 v.1 = dist u.1 v.1
      rfl)
    k hrs

/-- Finite separated-union additivity: if `{C i | i ∈ I}` is a finite family of bounded windows
pairwise separated by Euclidean distance `> s`, then `windowKClusterBetti` on `⋃ i ∈ I, C i`
equals `∑ i ∈ I, windowKClusterBetti` on `C i`. -/
theorem windowKClusterBetti_biUnion_eq_sum {d : ℕ} {ι : Type*} (I : Finset ι)
    (C : ι → Set (EuclideanSpace ℝ (Fin d))) (hCb : ∀ i, IsBounded (C i))
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, (s : ℝ) < dist x y)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    windowKClusterBetti ((isBounded_biUnion_finset I).mpr fun i _ ↦ hCb i) k r s hrs ω =
      ∑ i ∈ I, windowKClusterBetti (hCb i) k r s hrs ω := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hempty : (⋃ i ∈ (∅ : Finset ι), C i) = ∅ := by simp
    rw [windowKClusterBetti_congr_set _ isBounded_empty hempty]
    exact windowKClusterBetti_empty k hrs ω
  | @insert a I ha ih =>
    have hunion : (⋃ i ∈ insert a I, C i) = C a ∪ ⋃ i ∈ I, C i := by
      ext x
      simp
    have hIb : IsBounded (⋃ i ∈ I, C i) := (isBounded_biUnion_finset I).mpr fun i _ ↦ hCb i
    rw [windowKClusterBetti_congr_set _ ((hCb a).union hIb) hunion,
      windowKClusterBetti_union_eq_add (hCb a) hIb k hrs (fun x hx y hy ↦ by
        obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
        exact hsep a (Finset.mem_insert_self a I) j (Finset.mem_insert_of_mem hj)
          (fun heq ↦ ha (heq ▸ hj)) x hx y hyj),
      Finset.sum_insert ha,
      ih (fun i hi j hj hij ↦
        hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- Finite `Fintype` separated-union additivity. -/
theorem windowKClusterBetti_iUnion_eq_sum {d : ℕ} {ι : Type*} [Fintype ι]
    (C : ι → Set (EuclideanSpace ℝ (Fin d))) (hCb : ∀ i, IsBounded (C i))
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s)
    (hsep : ∀ i j : ι, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, (s : ℝ) < dist x y)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    windowKClusterBetti (isBounded_iUnion.mpr hCb) k r s hrs ω =
      ∑ i : ι, windowKClusterBetti (hCb i) k r s hrs ω := by
  classical
  have heq : (⋃ i : ι, C i) = ⋃ i ∈ (Finset.univ : Finset ι), C i := by simp
  rw [windowKClusterBetti_congr_set _
    ((isBounded_biUnion_finset Finset.univ).mpr fun i _ ↦ hCb i) heq]
  exact windowKClusterBetti_biUnion_eq_sum Finset.univ C hCb k hrs
    (fun i _ j _ hij ↦ hsep i j hij) ω

end WindowedPersistence

/-! ### 3. Measurability and Integrability of `windowKClusterBetti` -/

section WindowedMeasurability

/-- Tuple-level persistent Betti number computed from the geometric graphs on `x : Fin m → ℝ^d`. -/
noncomputable def tupleKClusterBetti {d : ℕ} (m k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) : ℕ :=
  kClusterPersistentBetti (⊤ : SimpleGraph (Fin m)) (euclidDistWeight x) k r s hrs

/-- Definitional equality for `tupleKClusterBetti`. -/
theorem tupleKClusterBetti_def {d : ℕ} (m k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    tupleKClusterBetti m k r s hrs x =
      kClusterPersistentBetti (⊤ : SimpleGraph (Fin m)) (euclidDistWeight x) k r s hrs := by
  rfl

/-- Express `tupleKClusterBetti` purely through the pair of finite geometric graphs
`(geometricGraph x r, geometricGraph x s)`. -/
private lemma tupleKClusterBetti_eq_pair {d : ℕ} (m k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    tupleKClusterBetti m k r s hrs x =
      ({C : (SimpleGraph.geometricGraph x (s : ℝ)).ConnectedComponent |
        ∃ v : Fin m, (SimpleGraph.geometricGraph x (s : ℝ)).connectedComponentMk v = C ∧
          k ≤ ((SimpleGraph.geometricGraph x (r : ℝ)).connectedComponentMk v).supp.ncard}).ncard
      := by
  rw [tupleKClusterBetti, kClusterPersistentBetti_eq_ncard_activeComponents,
    kClusterActiveComponents_def]
  have hstd (t : ℝ≥0) : standardSublevel (⊤ : SimpleGraph (Fin m)) (euclidDistWeight x) t =
      SimpleGraph.geometricGraph x (t : ℝ) := by
    ext i j
    simp only [standardSublevel_adj, top_adj, SimpleGraph.geometricGraph_adj]
    exact and_congr_right fun _ ↦ NNReal.coe_le_coe.symm
  have hsz (v : Fin m) :
      clusterSize (⊤ : SimpleGraph (Fin m)) (euclidDistWeight x) r v =
        ((SimpleGraph.geometricGraph x (r : ℝ)).connectedComponentMk v).supp.ncard := by
    rw [clusterSize_eq_ncard_supp, hstd r]
  exact ncard_activeComponents_congr_graph (hstd s) fun v ↦ by rw [hsz v]

/-- Measurability of `tupleKClusterBetti m k r s hrs` on `Fin m → EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_tupleKClusterBetti {d : ℕ} (m k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s) :
    Measurable (tupleKClusterBetti (d := d) m k r s hrs) := by
  classical
  let Φ (G₁ G₂ : SimpleGraph (Fin m)) : ℕ :=
    ({C : G₂.ConnectedComponent |
      ∃ v : Fin m, G₂.connectedComponentMk v = C ∧
        k ≤ (G₁.connectedComponentMk v).supp.ncard}).ncard
  have hpair_meas (G₁ G₂ : SimpleGraph (Fin m)) :
      MeasurableSet {x : Fin m → EuclideanSpace ℝ (Fin d) |
        SimpleGraph.geometricGraph x (r : ℝ) = G₁ ∧
        SimpleGraph.geometricGraph x (s : ℝ) = G₂} := by
    have h1 := measurableSet_geometricGraph_invariant (S := EuclideanSpace ℝ (Fin d)) m (r : ℝ)
      (· = G₁)
    have h2 := measurableSet_geometricGraph_invariant (S := EuclideanSpace ℝ (Fin d)) m (s : ℝ)
      (· = G₂)
    exact h1.inter h2
  intro A _
  have hpre : tupleKClusterBetti (d := d) m k r s hrs ⁻¹' A =
      ⋃ G₁ : SimpleGraph (Fin m), ⋃ G₂ : SimpleGraph (Fin m),
        if Φ G₁ G₂ ∈ A then
          {x : Fin m → EuclideanSpace ℝ (Fin d) |
            SimpleGraph.geometricGraph x (r : ℝ) = G₁ ∧
            SimpleGraph.geometricGraph x (s : ℝ) = G₂}
        else ∅ := by
    ext x
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro hx
      refine ⟨SimpleGraph.geometricGraph x (r : ℝ), SimpleGraph.geometricGraph x (s : ℝ), ?_⟩
      have hmem : Φ (SimpleGraph.geometricGraph x (r : ℝ))
          (SimpleGraph.geometricGraph x (s : ℝ)) ∈ A := by
        simpa [Φ, tupleKClusterBetti_eq_pair] using hx
      simp [hmem]
    · rintro ⟨G₁, G₂, hG⟩
      by_cases hmem : Φ G₁ G₂ ∈ A
      · simp only [hmem, ↓reduceIte, mem_ofPred_eq] at hG
        rw [tupleKClusterBetti_eq_pair, hG.1, hG.2]
        exact hmem
      · simp [hmem] at hG
  rw [hpre]
  refine MeasurableSet.iUnion fun G₁ ↦ MeasurableSet.iUnion fun G₂ ↦ ?_
  split_ifs
  · exact hpair_meas G₁ G₂
  · exact MeasurableSet.empty

/-- Measurability of `windowKClusterBetti hQb k r s hrs` for any bounded Borel window `Q`. -/
theorem measurable_windowKClusterBetti {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (hQm : MeasurableSet Q) (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    Measurable (windowKClusterBetti hQb k r s hrs) := by
  refine measurable_of_finGraphInvariant_box hQb hQm fun m ↦ ?_
  refine ⟨tupleKClusterBetti m k r s hrs, measurable_tupleKClusterBetti m k r s hrs,
    fun ω x _ hinj hrange ↦ ?_⟩
  have hx_mem (i : Fin m) : x i ∈ ω.windowFinset hQb := by
    rw [PointConfig.mem_windowFinset]
    have hm : x i ∈ ω.pts ∩ Q := hrange ▸ mem_range_self i
    exact hm
  have hinv_ex (u : ω.windowFinset hQb) : ∃ i : Fin m, x i = u.1 :=
    mem_range.mp (hrange.symm ▸ (PointConfig.mem_windowFinset ω hQb).mp u.2)
  let e : ω.windowFinset hQb ≃ Fin m :=
    { toFun := fun u ↦ (hinv_ex u).choose
      invFun := fun i ↦ ⟨x i, hx_mem i⟩
      left_inv := fun u ↦ Subtype.ext (hinv_ex u).choose_spec
      right_inv := fun i ↦ hinj (hinv_ex ⟨x i, hx_mem i⟩).choose_spec }
  refine kClusterPersistentBetti_congr_equiv e (fun u v ↦ ?_) (fun u v _ ↦ ?_) k hrs
  · simp [e.injective.ne_iff]
  · apply Subtype.ext
    change dist u.1 v.1 = dist (x (hinv_ex u).choose) (x (hinv_ex v).choose)
    rw [(hinv_ex u).choose_spec, (hinv_ex v).choose_spec]

/-- Integrability of `fun ω ↦ (windowKClusterBetti hQb k r s hrs ω : ℝ)` under any stationary
probability law with finite intensity on `halfOpenUnitCube d`. -/
theorem integrable_windowKClusterBetti {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQb : IsBounded Q) (hQm : MeasurableSet Q)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    Integrable (fun ω ↦ (windowKClusterBetti hQb k r s hrs ω : ℝ)) P := by
  have hmeas : Measurable (fun ω ↦ (windowKClusterBetti hQb k r s hrs ω : ℝ)) :=
    measurable_from_nat.comp (measurable_windowKClusterBetti hQb hQm k hrs)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hbound : ∀ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
      ‖(windowKClusterBetti hQb k r s hrs ω : ℝ)‖ₑ ≤ ((ω.pts ∩ Q).encard : ℝ≥0∞) := by
    intro ω
    rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ← (ω.finite_inter hQb).cast_ncard_eq, ENat.toENNReal_coe]
    exact_mod_cast windowKClusterBetti_le_ncard hQb k hrs ω
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_encard_window_eq_mul_volume hstat hfin hQm]
  exact ENNReal.mul_lt_top hfin.lt_top hQb.measure_lt_top

end WindowedMeasurability

end Papers.arxiv_2310_00350
