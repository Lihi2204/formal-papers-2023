module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sovit Bhandari, Thang X. Vu, Symeon
   Chatzinotas, "User-centric Flexible Resource Management Framework for LEO Satellites with
   Fully Regenerative Payload", arXiv:2312.11127 (v1), https://arxiv.org/abs/2312.11127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PaperLib.Statistics.Clustering.KMeans
public import Papers.arxiv_2312_11127.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spot Beam Coverage Area Minimization, Clustering Reformulation, and UE Elevation Angle

Formalization of the long-timescale spot beam coverage area minimization problem ($\mathcal{P}_1$),
its user-clustering reformulation ($\mathcal{P}_1'$), the $K$-means / Voronoi / centroid / ceiling
enclosing-radius steps of Algorithm 1, and the Earth-centered Earth-fixed (ECEF) user elevation
angle formula for a LEO satellite downlink with a fully regenerative payload.

## Main declarations

- `totalBeamArea`, `totalBeamArea_def`, `totalBeamArea_empty`, `totalBeamArea_nonneg`,
  `totalBeamArea_pos`, `totalBeamArea_mono`, `totalBeamArea_strictMono`: total circular spot beam
  footprint area $\sum_{m \in \mathcal{M}} \pi r_m^2$, nonnegativity, positivity, and monotonicity.
- `IsBeamAreaFeasible`, `isBeamAreaFeasible_iff`, `IsBeamAreaFeasible.rMax_pos`,
  `IsBeamAreaFeasible.totalBeamArea_le_card_mul`, `IsBeamAreaFeasible.aSum_le_card_mul`,
  `IsBeamAreaFeasible.toMainProblemArea`: feasibility predicate for Problem $\mathcal{P}_1$,
  necessary capacity bound, and link to the joint problem feasibility constraints.
- `IsClusterCoverageFeasible`, `isClusterCoverageFeasible_iff`, `clusterCentroid`,
  `clusterWCSS_clusterCentroid_le`, `partitionWCSS_clusterCentroid_le`,
  `alg1_lloydStep_wcss_le`, `alg1ClusterRadius`, `dist_le_alg1ClusterRadius`,
  `dist_sq_le_alg1ClusterRadius_sq`, `alg1ClusterRadius_le`, `alg1ClusterRadius_pos`,
  `isClusterCoverageFeasible_of_alg1ClusterRadius`,
  `IsClusterCoverageFeasible.toIsBeamAreaFeasible`: clustering reformulation $\mathcal{P}_1'$,
  centroid and Lloyd one-step WCSS descent via `PaperLib.Statistics.Clustering.KMeans`,
  ceiling enclosing radius properties, and projection to $\mathcal{P}_1$.
- `ueElevationAngle`, `ueElevationAngle_def`, `ueElevationAngle_mem_Icc`,
  `ueElevationAngle_eq_pi_div_two_of_zenith`, `ueElevationAngle_eq_zero_of_inner_zero`,
  `ueElevationAngle_nonneg_of_inner_nonneg`: ECEF user elevation angle $\epsilon_u$, range bounds,
  zenith ($\pi / 2$) characterization, and horizon orthogonality.
- `exists_nontrivial_clusterCoverageFeasible`: explicit 2-beam, 4-UE Voronoi and centroid witness
  jointly satisfying `IsClusterCoverageFeasible` and `IsBeamAreaFeasible`.

## Source correspondence

Corresponds to `Final_version_Dec17.tex` (arXiv:2312.11127v1):
- Section III-B-1 ($\mathcal{P}_1$, Eqs. 9a–9c): `totalBeamArea`, `IsBeamAreaFeasible`,
  `IsBeamAreaFeasible.aSum_le_card_mul`.
- Section III-B-1 ($\mathcal{P}_1'$, Eqs. 10a–10c) & Algorithm 1 (lines 390–415):
  `IsClusterCoverageFeasible`, `clusterCentroid`, `clusterWCSS_clusterCentroid_le`,
  `alg1_lloydStep_wcss_le`, `alg1ClusterRadius`, `dist_sq_le_alg1ClusterRadius_sq`,
  `alg1ClusterRadius_le`, `alg1ClusterRadius_pos`,
  `IsClusterCoverageFeasible.toIsBeamAreaFeasible`.
- Section VI-C (line 899): `ueElevationAngle`, `ueElevationAngle_mem_Icc`,
  `ueElevationAngle_eq_pi_div_two_of_zenith`, `ueElevationAngle_eq_zero_of_inner_zero`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped RealInnerProductSpace
open ProbabilityTheory

namespace Papers.arxiv_2312_11127

/-! ### Spot Beam Coverage Area Minimization ($\mathcal{P}_1$) -/

section SpotBeamAreaMinimization

/-- Total circular footprint area $\sum_{m \in \mathcal{M}} \pi r_m^2$ covered by a finite set of
spot beams with radii $r_m$. -/
noncomputable def totalBeamArea {β : Type*} (beams : Finset β) (r : β → ℝ) : ℝ :=
  ∑ m ∈ beams, Real.pi * r m ^ 2

/-- Definitional unfolding of `totalBeamArea`. -/
@[simp, grind =]
lemma totalBeamArea_def {β : Type*} (beams : Finset β) (r : β → ℝ) :
    totalBeamArea beams r = ∑ m ∈ beams, Real.pi * r m ^ 2 := rfl

/-- Total beam area over an empty set of spot beams vanishes. -/
@[simp]
lemma totalBeamArea_empty {β : Type*} (r : β → ℝ) :
    totalBeamArea (∅ : Finset β) r = 0 := by
  simp [totalBeamArea_def]

/-- Nonnegativity of `totalBeamArea` for arbitrary real radii. -/
lemma totalBeamArea_nonneg {β : Type*} (beams : Finset β) (r : β → ℝ) :
    0 ≤ totalBeamArea beams r := by
  rw [totalBeamArea_def]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg Real.pi_pos.le (sq_nonneg _)

/-- Positivity of `totalBeamArea` when there is at least one active beam and all radii are
strictly positive. -/
lemma totalBeamArea_pos {β : Type*} {beams : Finset β} (hbeams : beams.Nonempty) {r : β → ℝ}
    (hr : ∀ m ∈ beams, 0 < r m) : 0 < totalBeamArea beams r := by
  rw [totalBeamArea_def]
  exact Finset.sum_pos (fun m hm ↦ mul_pos Real.pi_pos (sq_pos_of_pos (hr m hm))) hbeams

/-- Monotonicity of `totalBeamArea` with respect to nonnegative spot beam radii. -/
theorem totalBeamArea_mono {β : Type*} {beams : Finset β} {r₁ r₂ : β → ℝ}
    (hr₀ : ∀ m ∈ beams, 0 ≤ r₁ m) (hr : ∀ m ∈ beams, r₁ m ≤ r₂ m) :
    totalBeamArea beams r₁ ≤ totalBeamArea beams r₂ := by
  rw [totalBeamArea_def, totalBeamArea_def]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have h1 := hr₀ m hm
  have h2 := hr m hm
  gcongr

/-- Strict monotonicity of `totalBeamArea` when the beam set is nonempty and every radius
strictly increases. -/
theorem totalBeamArea_strictMono {β : Type*} {beams : Finset β} (hbeams : beams.Nonempty)
    {r₁ r₂ : β → ℝ} (hr₀ : ∀ m ∈ beams, 0 ≤ r₁ m) (hr : ∀ m ∈ beams, r₁ m < r₂ m) :
    totalBeamArea beams r₁ < totalBeamArea beams r₂ := by
  rw [totalBeamArea_def, totalBeamArea_def]
  refine Finset.sum_lt_sum_of_nonempty hbeams fun m hm ↦ ?_
  have h1 := hr₀ m hm
  have h2 := hr m hm
  gcongr

/-- Feasibility predicate for the spot beam coverage area minimization problem $\mathcal{P}_1$:
every spot beam radius $r_m$ satisfies $0 < r_m \le r_{\max}$, and the total circular footprint
area $\sum_{m \in \mathcal{M}} \pi r_m^2$ covers at least $A_{\sum}$. -/
def IsBeamAreaFeasible {β : Type*} (beams : Finset β) (aSum rMax : ℝ) (r : β → ℝ) : Prop :=
  (∀ m ∈ beams, 0 < r m ∧ r m ≤ rMax) ∧ aSum ≤ totalBeamArea beams r

/-- Characterization of `IsBeamAreaFeasible`. -/
@[simp, grind =]
lemma isBeamAreaFeasible_iff {β : Type*} (beams : Finset β) (aSum rMax : ℝ) (r : β → ℝ) :
    IsBeamAreaFeasible beams aSum rMax r ↔
      (∀ m ∈ beams, 0 < r m ∧ r m ≤ rMax) ∧ aSum ≤ totalBeamArea beams r := Iff.rfl

/-- Every active beam radius in a feasible $\mathcal{P}_1$ solution is strictly positive. -/
lemma IsBeamAreaFeasible.radius_pos {β : Type*} {beams : Finset β} {aSum rMax : ℝ} {r : β → ℝ}
    (h : IsBeamAreaFeasible beams aSum rMax r) {m : β} (hm : m ∈ beams) : 0 < r m :=
  (h.1 m hm).1

/-- Every active beam radius in a feasible $\mathcal{P}_1$ solution is bounded above by $r_{\max}$.
-/
lemma IsBeamAreaFeasible.radius_le {β : Type*} {beams : Finset β} {aSum rMax : ℝ} {r : β → ℝ}
    (h : IsBeamAreaFeasible beams aSum rMax r) {m : β} (hm : m ∈ beams) : r m ≤ rMax :=
  (h.1 m hm).2

/-- The total footprint area in a feasible $\mathcal{P}_1$ solution is at least $A_{\sum}$. -/
lemma IsBeamAreaFeasible.totalArea_ge {β : Type*} {beams : Finset β} {aSum rMax : ℝ} {r : β → ℝ}
    (h : IsBeamAreaFeasible beams aSum rMax r) : aSum ≤ totalBeamArea beams r := h.2

/-- When at least one spot beam is active, feasibility of $\mathcal{P}_1$ forces $0 < r_{\max}$. -/
theorem IsBeamAreaFeasible.rMax_pos {β : Type*} {beams : Finset β} (hbeams : beams.Nonempty)
    {aSum rMax : ℝ} {r : β → ℝ} (h : IsBeamAreaFeasible beams aSum rMax r) : 0 < rMax := by
  obtain ⟨m, hm⟩ := hbeams
  exact lt_of_lt_of_le (h.radius_pos hm) (h.radius_le hm)

/-- Upper bound on the total footprint area of a feasible $\mathcal{P}_1$ solution in terms of
$|\mathcal{M}| \pi r_{\max}^2$. -/
theorem IsBeamAreaFeasible.totalBeamArea_le_card_mul {β : Type*} {beams : Finset β}
    {aSum rMax : ℝ} {r : β → ℝ} (h : IsBeamAreaFeasible beams aSum rMax r) :
    totalBeamArea beams r ≤ (beams.card : ℝ) * (Real.pi * rMax ^ 2) := by
  have hle : totalBeamArea beams r ≤ totalBeamArea beams (fun _ ↦ rMax) :=
    totalBeamArea_mono (fun m hm ↦ (h.radius_pos hm).le) (fun m hm ↦ h.radius_le hm)
  simpa [totalBeamArea_def] using hle

/-- Necessary area capacity condition for $\mathcal{P}_1$: any feasible radius assignment requires
$A_{\sum} \le |\mathcal{M}| \pi r_{\max}^2$. -/
theorem IsBeamAreaFeasible.aSum_le_card_mul {β : Type*} {beams : Finset β} {aSum rMax : ℝ}
    {r : β → ℝ} (h : IsBeamAreaFeasible beams aSum rMax r) :
    aSum ≤ (beams.card : ℝ) * (Real.pi * rMax ^ 2) :=
  h.totalArea_ge.trans h.totalBeamArea_le_card_mul

/-- A feasible spot beam radius assignment for $\mathcal{P}_1$ satisfies both the radius
positivity and total service-area coverage constraints of the joint problem $\mathcal{P}$. -/
theorem IsBeamAreaFeasible.toMainProblemArea {β α κ ι : Type*} {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {alloc : ResourceAllocation β α κ N} {rMax : ℝ}
    (h : IsBeamAreaFeasible cfg.beams link.totalArea rMax alloc.beamRadius) :
    (∀ m ∈ cfg.beams, 0 < alloc.beamRadius m) ∧
      link.totalArea ≤ ∑ m ∈ cfg.beams, Real.pi * alloc.beamRadius m ^ 2 :=
  ⟨fun m hm ↦ h.radius_pos hm, by simpa [totalBeamArea_def] using h.totalArea_ge⟩

end SpotBeamAreaMinimization

/-! ### Clustering Reformulation ($\mathcal{P}_1'$) and Algorithm 1 -/

section ClusteringReformulation

/-- Feasibility predicate for the user-clustering reformulation $\mathcal{P}_1'$:
`cluster` partitions `users` across `beams`, each beam radius satisfies $0 < r_m \le r_{\max}$, and
every user $u \in \mathcal{U}_m$ lies within the closed circular spot beam of radius $r_m$
centered at $\boldsymbol{c}_{\mathcal{U}_m} \in \mathbb{R}^2$. -/
def IsClusterCoverageFeasible {β ι : Type*} [DecidableEq ι] (users : Finset ι)
    (beams : Finset β) (y : ι → EuclideanSpace ℝ (Fin 2)) (rMax : ℝ)
    (cluster : β → Finset ι) (center : β → EuclideanSpace ℝ (Fin 2)) (r : β → ℝ) : Prop :=
  IsClusterPartition users beams cluster ∧
    (∀ m ∈ beams, 0 < r m ∧ r m ≤ rMax) ∧
    (∀ m ∈ beams, ∀ u ∈ cluster m, ‖y u - center m‖ ^ 2 ≤ r m ^ 2)

/-- Characterization of `IsClusterCoverageFeasible`. -/
@[simp, grind =]
lemma isClusterCoverageFeasible_iff {β ι : Type*} [DecidableEq ι] (users : Finset ι)
    (beams : Finset β) (y : ι → EuclideanSpace ℝ (Fin 2)) (rMax : ℝ)
    (cluster : β → Finset ι) (center : β → EuclideanSpace ℝ (Fin 2)) (r : β → ℝ) :
    IsClusterCoverageFeasible users beams y rMax cluster center r ↔
      IsClusterPartition users beams cluster ∧
        (∀ m ∈ beams, 0 < r m ∧ r m ≤ rMax) ∧
        (∀ m ∈ beams, ∀ u ∈ cluster m, ‖y u - center m‖ ^ 2 ≤ r m ^ 2) := Iff.rfl

/-- Underlying user partition of a feasible $\mathcal{P}_1'$ solution. -/
lemma IsClusterCoverageFeasible.isClusterPartition {β ι : Type*} [DecidableEq ι]
    {users : Finset ι} {beams : Finset β} {y : ι → EuclideanSpace ℝ (Fin 2)} {rMax : ℝ}
    {cluster : β → Finset ι} {center : β → EuclideanSpace ℝ (Fin 2)} {r : β → ℝ}
    (h : IsClusterCoverageFeasible users beams y rMax cluster center r) :
    IsClusterPartition users beams cluster := h.1

/-- Euclidean distance bound $\|y_u - c_m\| \le r_m$ for every user assigned to beam $m$ in a
feasible $\mathcal{P}_1'$ solution. -/
theorem IsClusterCoverageFeasible.dist_le {β ι : Type*} [DecidableEq ι] {users : Finset ι}
    {beams : Finset β} {y : ι → EuclideanSpace ℝ (Fin 2)} {rMax : ℝ}
    {cluster : β → Finset ι} {center : β → EuclideanSpace ℝ (Fin 2)} {r : β → ℝ}
    (h : IsClusterCoverageFeasible users beams y rMax cluster center r)
    {m : β} (hm : m ∈ beams) {u : ι} (hu : u ∈ cluster m) :
    ‖y u - center m‖ ≤ r m := by
  have hsq : ‖y u - center m‖ ^ 2 ≤ r m ^ 2 := h.2.2 m hm u hu
  have hr : 0 ≤ r m := (h.2.1 m hm).1.le
  nlinarith [norm_nonneg (y u - center m)]

/-- Projection from the clustering reformulation $\mathcal{P}_1'$ to $\mathcal{P}_1$: whenever the
resulting circular spot beams cover at least $A_{\sum}$, the radii `r` are feasible for
$\mathcal{P}_1$ with identical objective value `totalBeamArea beams r`. -/
theorem IsClusterCoverageFeasible.toIsBeamAreaFeasible {β ι : Type*} [DecidableEq ι]
    {users : Finset ι} {beams : Finset β} {y : ι → EuclideanSpace ℝ (Fin 2)}
    {aSum rMax : ℝ} {cluster : β → Finset ι} {center : β → EuclideanSpace ℝ (Fin 2)}
    {r : β → ℝ} (h : IsClusterCoverageFeasible users beams y rMax cluster center r)
    (hArea : aSum ≤ totalBeamArea beams r) :
    IsBeamAreaFeasible beams aSum rMax r :=
  ⟨h.2.1, hArea⟩

/-- Empirical 2D centroid $\boldsymbol{c}_{\mathcal{U}_m}$ of a finite user cluster in
$\mathbb{R}^2$. -/
noncomputable def clusterCentroid {ι : Type*} (s : Finset ι)
    (y : ι → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  s.centroid ℝ y

/-- Definitional unfolding of `clusterCentroid`. -/
@[simp, grind =]
lemma clusterCentroid_def {ι : Type*} (s : Finset ι) (y : ι → EuclideanSpace ℝ (Fin 2)) :
    clusterCentroid s y = s.centroid ℝ y := rfl

/-- Centroid update step of Algorithm 1: `clusterCentroid s y` minimizes the within-cluster sum
of squared Euclidean distances `clusterWCSS s y` over all candidate beam centers. -/
theorem clusterWCSS_clusterCentroid_le {ι : Type*} (s : Finset ι)
    (y : ι → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    clusterWCSS s y (clusterCentroid s y) ≤ clusterWCSS s y c :=
  clusterWCSS_centroid_le s y c

/-- Updating every beam center to its empirical cluster centroid never increases total
`partitionWCSS`. -/
theorem partitionWCSS_clusterCentroid_le {β ι : Type*} (beams : Finset β)
    (cluster : β → Finset ι) (y : ι → EuclideanSpace ℝ (Fin 2))
    (center : β → EuclideanSpace ℝ (Fin 2)) :
    partitionWCSS beams cluster y (fun m ↦ clusterCentroid (cluster m) y) ≤
      partitionWCSS beams cluster y center :=
  partitionWCSS_centroid_le beams cluster y center

/-- One iteration of Voronoi cluster reassignment followed by empirical centroid update in
Algorithm 1 monotonically decreases (never increases) `partitionWCSS`. -/
theorem alg1_lloydStep_wcss_le {β ι : Type*} [DecidableEq ι] [DecidableEq β]
    {users : Finset ι} {beams : Finset β} {cluster : β → Finset ι}
    (hPart : IsClusterPartition users beams cluster) {assign : ι → β}
    (hassign : ∀ u ∈ users, assign u ∈ beams) (y : ι → EuclideanSpace ℝ (Fin 2))
    (center : β → EuclideanSpace ℝ (Fin 2))
    (hvor : ∀ u ∈ users, ∀ m ∈ beams, ‖y u - center (assign u)‖ ≤ ‖y u - center m‖) :
    partitionWCSS beams (voronoiCluster users assign) y
        (fun m ↦ clusterCentroid (voronoiCluster users assign m) y) ≤
      partitionWCSS beams cluster y center :=
  partitionWCSS_lloydStep_le hPart hassign y center hvor

/-- Integer ceiling enclosing radius $r_m = \lceil \max_{u \in \mathcal{U}_m} \|y_u - c_m\| \rceil$
computed by Algorithm 1 (returning $0$ on an empty cluster). -/
noncomputable def alg1ClusterRadius {ι : Type*} (s : Finset ι)
    (y : ι → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  if hs : s.Nonempty then Nat.ceil (s.sup' hs fun u ↦ ‖y u - c‖) else 0

/-- On an empty cluster, `alg1ClusterRadius` returns $0$. -/
@[simp]
lemma alg1ClusterRadius_empty {ι : Type*} (y : ι → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    alg1ClusterRadius (∅ : Finset ι) y c = 0 := by
  simp [alg1ClusterRadius]

/-- Evaluation of `alg1ClusterRadius` on a nonempty cluster. -/
lemma alg1ClusterRadius_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (y : ι → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    alg1ClusterRadius s y c = Nat.ceil (s.sup' hs fun u ↦ ‖y u - c‖) := by
  simp [alg1ClusterRadius, hs]

/-- Every user in `s` lies within distance `alg1ClusterRadius s y c` of center `c`. -/
theorem dist_le_alg1ClusterRadius {ι : Type*} {s : Finset ι}
    (y : ι → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) {u : ι} (hu : u ∈ s) :
    ‖y u - c‖ ≤ (alg1ClusterRadius s y c : ℝ) := by
  have hs : s.Nonempty := ⟨u, hu⟩
  rw [alg1ClusterRadius_of_nonempty hs]
  exact (Finset.le_sup' (fun v ↦ ‖y v - c‖) hu).trans (Nat.le_ceil _)

/-- Every user in `s` satisfies the squared-radius coverage constraint
$\|y_u - c\|^2 \le r_m^2$ for $r_m = \mathrm{alg1ClusterRadius}(s, y, c)$. -/
theorem dist_sq_le_alg1ClusterRadius_sq {ι : Type*} {s : Finset ι}
    (y : ι → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) {u : ι} (hu : u ∈ s) :
    ‖y u - c‖ ^ 2 ≤ ((alg1ClusterRadius s y c : ℝ)) ^ 2 := by
  have h := dist_le_alg1ClusterRadius y c hu
  nlinarith [norm_nonneg (y u - c)]

/-- Minimality of `alg1ClusterRadius`: any natural number $R$ whose closed disk around `c`
contains every user in `s` satisfies $\mathrm{alg1ClusterRadius}(s, y, c) \le R$. -/
theorem alg1ClusterRadius_le {ι : Type*} {s : Finset ι}
    (y : ι → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) {R : ℕ}
    (hR : ∀ u ∈ s, ‖y u - c‖ ≤ (R : ℝ)) :
    alg1ClusterRadius s y c ≤ R := by
  by_cases hs : s.Nonempty
  · rw [alg1ClusterRadius_of_nonempty hs, Nat.ceil_le]
    exact Finset.sup'_le _ _ hR
  · simp [alg1ClusterRadius, hs]

/-- Squared-distance version of `alg1ClusterRadius_le`: any natural number $R$ satisfying
$\|y_u - c\|^2 \le R^2$ for all $u \in s$ bounds `alg1ClusterRadius s y c` from above. -/
theorem alg1ClusterRadius_le_of_sq {ι : Type*} {s : Finset ι}
    (y : ι → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) {R : ℕ}
    (hR : ∀ u ∈ s, ‖y u - c‖ ^ 2 ≤ (R : ℝ) ^ 2) :
    alg1ClusterRadius s y c ≤ R := by
  refine alg1ClusterRadius_le y c fun u hu ↦ ?_
  have hsq := hR u hu
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  nlinarith [norm_nonneg (y u - c)]

/-- Positivity of `alg1ClusterRadius` whenever the cluster contains at least one user not
coincident with the beam center `c`. -/
theorem alg1ClusterRadius_pos {ι : Type*} {s : Finset ι}
    (y : ι → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (h : ∃ u ∈ s, y u ≠ c) : 0 < alg1ClusterRadius s y c := by
  obtain ⟨u, hu, hne⟩ := h
  have hnorm : 0 < ‖y u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hle : ‖y u - c‖ ≤ (alg1ClusterRadius s y c : ℝ) := dist_le_alg1ClusterRadius y c hu
  exact Nat.cast_pos.mp (lt_of_lt_of_le hnorm hle)

/-- Any cluster partition equipped with beam centers `center` and Algorithm 1 ceiling radii
`alg1ClusterRadius` is feasible for $\mathcal{P}_1'$ whenever each beam has a non-coincident user
and its ceiling radius does not exceed $r_{\max}$. -/
theorem isClusterCoverageFeasible_of_alg1ClusterRadius {β ι : Type*} [DecidableEq ι]
    {users : Finset ι} {beams : Finset β} {y : ι → EuclideanSpace ℝ (Fin 2)} {rMax : ℝ}
    {cluster : β → Finset ι} {center : β → EuclideanSpace ℝ (Fin 2)}
    (hPart : IsClusterPartition users beams cluster)
    (hNondeg : ∀ m ∈ beams, ∃ u ∈ cluster m, y u ≠ center m)
    (hBound : ∀ m ∈ beams, (alg1ClusterRadius (cluster m) y (center m) : ℝ) ≤ rMax) :
    IsClusterCoverageFeasible users beams y rMax cluster center
      (fun m ↦ (alg1ClusterRadius (cluster m) y (center m) : ℝ)) := by
  refine ⟨hPart, fun m hm ↦ ?_, fun m hm u hu ↦ dist_sq_le_alg1ClusterRadius_sq y (center m) hu⟩
  exact ⟨Nat.cast_pos.mpr (alg1ClusterRadius_pos y (center m) (hNondeg m hm)), hBound m hm⟩

end ClusteringReformulation

/-! ### Earth-Centered Earth-Fixed User Elevation Angle -/

section ElevationAngle

/-- User elevation angle $\epsilon_u = \arcsin\bigl(\frac{\langle \boldsymbol{y}_u,
\boldsymbol{y}_s - \boldsymbol{y}_u \rangle}{\|\boldsymbol{y}_u\| \,
\|\boldsymbol{y}_s - \boldsymbol{y}_u\|}\bigr)$ in ECEF coordinates. -/
noncomputable def ueElevationAngle (y_u y_s : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arcsin (⟪y_u, y_s - y_u⟫ / (‖y_u‖ * ‖y_s - y_u‖))

/-- Definitional unfolding of `ueElevationAngle`. -/
@[simp, grind =]
lemma ueElevationAngle_def (y_u y_s : EuclideanSpace ℝ (Fin 3)) :
    ueElevationAngle y_u y_s = Real.arcsin (⟪y_u, y_s - y_u⟫ / (‖y_u‖ * ‖y_s - y_u‖)) := rfl

/-- The user elevation angle always lies in $[-\pi / 2, \pi / 2]$. -/
theorem ueElevationAngle_mem_Icc (y_u y_s : EuclideanSpace ℝ (Fin 3)) :
    ueElevationAngle y_u y_s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arcsin_mem_Icc _

/-- When the satellite is directly at zenith above a nonzero user position ($\boldsymbol{y}_s = c
\boldsymbol{y}_u$ with $c > 1$), the elevation angle equals $\pi / 2$ ($90^\circ$). -/
theorem ueElevationAngle_eq_pi_div_two_of_zenith {y_u y_s : EuclideanSpace ℝ (Fin 3)}
    (hy : y_u ≠ 0) {c : ℝ} (hc : 1 < c) (hs : y_s = c • y_u) :
    ueElevationAngle y_u y_s = Real.pi / 2 := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hdiff : y_s - y_u = (c - 1) • y_u := by rw [hs, sub_smul, one_smul]
  have hinner : ⟪y_u, y_s - y_u⟫ = (c - 1) * ‖y_u‖ ^ 2 := by
    rw [hdiff, inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖y_s - y_u‖ = (c - 1) * ‖y_u‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hc1.le]
  have hy_norm : ‖y_u‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hden : (c - 1) * ‖y_u‖ ^ 2 ≠ 0 := mul_ne_zero hc1.ne' (pow_ne_zero 2 hy_norm)
  have hratio : ⟪y_u, y_s - y_u⟫ / (‖y_u‖ * ‖y_s - y_u‖) = 1 := by
    rw [hinner, hnorm]
    have hmul : ‖y_u‖ * ((c - 1) * ‖y_u‖) = (c - 1) * ‖y_u‖ ^ 2 := by ring
    rw [hmul, div_self hden]
  rw [ueElevationAngle_def, hratio, Real.arcsin_one]

/-- When the slant vector $\boldsymbol{y}_s - \boldsymbol{y}_u$ is orthogonal to the user's
radial vector $\boldsymbol{y}_u$, the user elevation angle vanishes ($0^\circ$, local horizon). -/
theorem ueElevationAngle_eq_zero_of_inner_zero {y_u y_s : EuclideanSpace ℝ (Fin 3)}
    (horth : ⟪y_u, y_s - y_u⟫ = 0) :
    ueElevationAngle y_u y_s = 0 := by
  rw [ueElevationAngle_def, horth, zero_div, Real.arcsin_zero]

/-- Whenever $\langle \boldsymbol{y}_u, \boldsymbol{y}_s - \boldsymbol{y}_u \rangle \ge 0$,
the user elevation angle is nonnegative. -/
theorem ueElevationAngle_nonneg_of_inner_nonneg {y_u y_s : EuclideanSpace ℝ (Fin 3)}
    (h : 0 ≤ ⟪y_u, y_s - y_u⟫) :
    0 ≤ ueElevationAngle y_u y_s := by
  rw [ueElevationAngle_def]
  exact Real.arcsin_nonneg.mpr (div_nonneg h (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

end ElevationAngle

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Non-vacuity witness: an explicit 2-beam, 4-UE configuration in $\mathbb{R}^2$ with distinct
empirical centroids, Voronoi cluster partition, Algorithm 1 ceiling radii, and $A_{\sum} > 0$
jointly satisfying `IsClusterCoverageFeasible` and `IsBeamAreaFeasible`. -/
theorem exists_nontrivial_clusterCoverageFeasible :
    ∃ (users : Finset (Fin 4)) (beams : Finset (Fin 2))
      (y : Fin 4 → EuclideanSpace ℝ (Fin 2)) (aSum rMax : ℝ)
      (assign : Fin 4 → Fin 2) (center : Fin 2 → EuclideanSpace ℝ (Fin 2)) (r : Fin 2 → ℝ),
      0 < aSum ∧ center 0 ≠ center 1 ∧
      (∀ u ∈ users, ∀ m ∈ beams, ‖y u - center (assign u)‖ ≤ ‖y u - center m‖) ∧
      (∀ m ∈ beams, center m = clusterCentroid (voronoiCluster users assign m) y) ∧
      (∀ m ∈ beams, r m = (alg1ClusterRadius (voronoiCluster users assign m) y (center m) : ℝ)) ∧
      IsClusterCoverageFeasible users beams y rMax (voronoiCluster users assign) center r ∧
      IsBeamAreaFeasible beams aSum rMax r := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ : EuclideanSpace ℝ (Fin 2) := b 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := b 1
  let users : Finset (Fin 4) := Finset.univ
  let beams : Finset (Fin 2) := Finset.univ
  let y : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun u ↦
    if u = 0 then 0
    else if u = 1 then (2 : ℝ) • e₀
    else if u = 2 then (10 : ℝ) • e₁
    else (2 : ℝ) • e₀ + (10 : ℝ) • e₁
  let assign : Fin 4 → Fin 2 := fun u ↦ if u = 0 ∨ u = 1 then 0 else 1
  let center : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun m ↦
    if m = 0 then e₀ else e₀ + (10 : ℝ) • e₁
  let cluster := voronoiCluster users assign
  let r : Fin 2 → ℝ := fun m ↦ (alg1ClusterRadius (cluster m) y (center m) : ℝ)
  have hcl0 : cluster 0 = {0, 1} := by ext u; fin_cases u <;> simp [cluster, users, assign]
  have hcl1 : cluster 1 = {2, 3} := by ext u; fin_cases u <;> simp [cluster, users, assign]
  have hb_orth := orthonormal_iff_ite.mp b.orthonormal
  have he0_norm : ‖e₀‖ = 1 := b.orthonormal.1 0
  have he1_norm : ‖e₁‖ = 1 := b.orthonormal.1 1
  have he01_inner : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, hb_orth]
  have hnorm_lin : ∀ x z : ℝ, ‖x • e₀ + z • e₁‖ ^ 2 = x ^ 2 + z ^ 2 := fun x z ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he0_norm, he1_norm, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      he01_inner]
    ring
  have hnorm_eq1 : ∀ {v : EuclideanSpace ℝ (Fin 2)} (a b : ℝ),
      v = a • e₀ + b • e₁ → a ^ 2 + b ^ 2 = 1 → ‖v‖ = 1 := by
    intro v a b hv hab
    have hsq := hnorm_lin a b; rw [← hv, hab] at hsq; nlinarith [norm_nonneg v]
  have hnorm_ge1 : ∀ {v : EuclideanSpace ℝ (Fin 2)} (a b : ℝ),
      v = a • e₀ + b • e₁ → 1 ≤ a ^ 2 + b ^ 2 → 1 ≤ ‖v‖ := by
    intro v a b hv hab
    have hsq := hnorm_lin a b; rw [← hv] at hsq; nlinarith [norm_nonneg v]
  have hcent2 : ∀ u v : Fin 4, u ≠ v →
      (2 : ℝ) • ({u, v} : Finset (Fin 4)).centroid ℝ y = y u + y v := by
    intro u v huv
    let c := ({u, v} : Finset (Fin 4)).centroid ℝ y
    have hsum := Finset.sum_sub_centroid ℝ (by simp : ({u, v} : Finset (Fin 4)).Nonempty) y
    rw [Finset.sum_pair huv] at hsum
    calc (2 : ℝ) • c = c + c := two_smul ℝ c
      _ = (y u + y v) - ((y u - c) + (y v - c)) := by abel
      _ = y u + y v := by rw [hsum, sub_zero]
  have hc0 : center 0 = clusterCentroid (cluster 0) y := by
    have h2 : (2 : ℝ) • center 0 = (2 : ℝ) • ({0, 1} : Finset (Fin 4)).centroid ℝ y := by
      rw [hcent2 0 1 (by decide)]; simp [y, center]
    rw [hcl0, clusterCentroid_def]
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (2 : ℝ) ≠ 0) h2
  have hc1 : center 1 = clusterCentroid (cluster 1) y := by
    have h2 : (2 : ℝ) • center 1 = (2 : ℝ) • ({2, 3} : Finset (Fin 4)).centroid ℝ y := by
      rw [hcent2 2 3 (by decide)]
      simp only [y, center, one_ne_zero, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]
      module
    rw [hcl1, clusterCentroid_def]
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (2 : ℝ) ≠ 0) h2
  have hc_ne : center 0 ≠ center 1 := by
    intro heq
    have hdiff : center 1 - center 0 = (0 : ℝ) • e₀ + (10 : ℝ) • e₁ := by
      simp only [center, one_ne_zero, ↓reduceIte]; module
    have hsq := hnorm_lin 0 10
    rw [← hdiff, heq, sub_self, norm_zero] at hsq; norm_num at hsq
  have hy0 : y 0 - center (assign 0) = (-1 : ℝ) • e₀ + (0 : ℝ) • e₁ := by simp [y, assign, center]
  have hy1 : y 1 - center (assign 1) = (1 : ℝ) • e₀ + (0 : ℝ) • e₁ := by
    simp only [y, assign, center, Fin.isValue, one_ne_zero, or_true, ↓reduceIte]; module
  have hy2 : y 2 - center (assign 2) = (-1 : ℝ) • e₀ + (0 : ℝ) • e₁ := by simp [y, assign, center]
  have hy3 : y 3 - center (assign 3) = (1 : ℝ) • e₀ + (0 : ℝ) • e₁ := by
    have ha3 : assign 3 = 1 := by decide
    have hy3' : y 3 = (2 : ℝ) • e₀ + (10 : ℝ) • e₁ := by
      simp only [y, Fin.isValue, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]
    rw [ha3, hy3']; simp only [center, one_ne_zero, ↓reduceIte]; module
  have hd_u : ∀ u : Fin 4, ‖y u - center (assign u)‖ = 1 := by
    intro u; fin_cases u
    · exact hnorm_eq1 (-1) 0 hy0 (by norm_num)
    · exact hnorm_eq1 1 0 hy1 (by norm_num)
    · exact hnorm_eq1 (-1) 0 hy2 (by norm_num)
    · exact hnorm_eq1 1 0 hy3 (by norm_num)
  have hd_other : ∀ u : Fin 4, ∀ m : Fin 2, 1 ≤ ‖y u - center m‖ := by
    intro u m; fin_cases u <;> fin_cases m
    · simpa [assign] using (hd_u 0).ge
    · exact hnorm_ge1 (-1) (-10) (by simp [y, center]; module) (by norm_num)
    · simpa [assign] using (hd_u 1).ge
    · exact hnorm_ge1 1 (-10) (by simp [y, center]; module) (by norm_num)
    · exact hnorm_ge1 (-1) 10 (by simp [y, center]; module) (by norm_num)
    · simpa [assign] using (hd_u 2).ge
    · exact hnorm_ge1 1 10 (by simp [y, center]; module) (by norm_num)
    · simpa [assign] using (hd_u 3).ge
  have hvor : ∀ u ∈ users, ∀ m ∈ beams, ‖y u - center (assign u)‖ ≤ ‖y u - center m‖ := by
    intro u _ m _; rw [hd_u u]; exact hd_other u m
  have hr_eq : ∀ m : Fin 2, r m = 1 := by
    intro m
    have hle1 : alg1ClusterRadius (cluster m) y (center m) ≤ 1 := by
      refine alg1ClusterRadius_le y (center m) fun u hu ↦ ?_
      have hass : assign u = m := ((mem_voronoiCluster_iff users assign m u).mp hu).2
      rw [← hass, hd_u u, Nat.cast_one]
    have hpos : 0 < alg1ClusterRadius (cluster m) y (center m) := by
      fin_cases m
      · refine alg1ClusterRadius_pos y (center 0) ⟨0, by simp [hcl0], fun heq ↦ ?_⟩
        have h1 : ‖y 0 - center 0‖ = 1 := by simpa [assign] using hd_u 0
        rw [heq, sub_self, norm_zero] at h1; norm_num at h1
      · refine alg1ClusterRadius_pos y (center 1) ⟨2, by simp [hcl1], fun heq ↦ ?_⟩
        have h2 : assign 2 = 1 := by simp [assign]
        have h1 : ‖y 2 - center 1‖ = 1 := by rw [← h2]; exact hd_u 2
        rw [heq, sub_self, norm_zero] at h1; norm_num at h1
    have hnat : alg1ClusterRadius (cluster m) y (center m) = 1 := by omega
    simp [r, hnat]
  have hPart : IsClusterPartition users beams cluster :=
    isClusterPartition_voronoiCluster fun u _ ↦ Finset.mem_univ _
  have hClustFeas : IsClusterCoverageFeasible users beams y 2 cluster center r := by
    refine ⟨hPart, fun m _ ↦ by rw [hr_eq m]; norm_num, fun m _ u hu ↦ ?_⟩
    have hass : assign u = m := ((mem_voronoiCluster_iff users assign m u).mp hu).2
    rw [← hass, hd_u u, hr_eq (assign u)]
  have hAreaFeas : IsBeamAreaFeasible beams 6 2 r := by
    refine hClustFeas.toIsBeamAreaFeasible ?_
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    simp only [totalBeamArea_def, beams, Fin.sum_univ_two, hr_eq]; linarith
  exact ⟨users, beams, y, 6, 2, assign, center, r, by norm_num, hc_ne, hvor,
    fun m _ ↦ by fin_cases m <;> [exact hc0; exact hc1],
    fun _ _ ↦ rfl, hClustFeas, hAreaFeas⟩

end NonVacuityWitness

end Papers.arxiv_2312_11127
