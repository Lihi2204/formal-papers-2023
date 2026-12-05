module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Paluzo-Hidalgo, Miguel A.
   Gutiérrez-Naranjo, Rocio Gonzalez-Diaz, "Trainable and Explainable Simplicial Map Neural
   Networks", arXiv:2306.00010 (v1), https://arxiv.org/abs/2306.00010, DOI:
   https://doi.org/10.1016/j.ins.2024.120474. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SimplexFacetNormal.FinsetNormal
public import Mathlib.Analysis.Convex.Gauge
public import Papers.arxiv_2306_00010.SimplicialMapNN

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Hypersphere Boundary Extension

Formalizes the geometric hypersphere boundary extension and coordinate continuity from Section 3 of
Paluzo-Hidalgo, Gutiérrez-Naranjo, and Gonzalez-Diaz (`arXiv:2306.00010v1`):

- Dataset translation to center of mass at the origin (`centerOfMass`, `centeredDataset`),
  surrounding hypersphere `Metric.sphere 0 R`, open ball `Metric.ball 0 R`, and closed ball
  `Metric.closedBall 0 R`.
- Boundary facets $\delta\mathrm{Del}(U)$ (`boundaryFacets`, `mem_boundaryFacets_iff_existsUnique`)
  and visible boundary facets $\Gamma$ (`visibleBoundaryFacets`).
- Radial hypersphere projection `sphereProj R x = (R / ‖x‖) • x` and Minkowski-gauge star-cone
  barycentric coordinate extension `extBaryCoord` ($\xi_U : B^n \to \mathbb{R}^m$).
- **Lemma 1 (`Continuity`, coordinate and feature-vector forms)**: continuity of
  `extBaryCoord` and $\xi_U$ (`continuousOn_extBaryCoord`, `continuousOn_smnnExtFeatureVec`) on
  $B^n$.

## Main declarations

- `Papers.arxiv_2306_00010.centerOfMass`, `Papers.arxiv_2306_00010.centeredDataset`,
  `Papers.arxiv_2306_00010.centerOfMass_centeredDataset`,
  `Papers.arxiv_2306_00010.subset_ball_of_norm_lt`,
  `Papers.arxiv_2306_00010.subset_closedBall_of_norm_lt`
- `Papers.arxiv_2306_00010.boundaryFacets`,
  `Papers.arxiv_2306_00010.mem_boundaryFacets_iff_existsUnique`,
  `Papers.arxiv_2306_00010.visibleBoundaryFacets`
- `Papers.arxiv_2306_00010.sphereProj`, `Papers.arxiv_2306_00010.norm_sphereProj`,
  `Papers.arxiv_2306_00010.sphereProj_mem_sphere`,
  `Papers.arxiv_2306_00010.continuousOn_sphereProj`
- `Papers.arxiv_2306_00010.extScaleFactor`, `Papers.arxiv_2306_00010.extBaryCoord`,
  `Papers.arxiv_2306_00010.cone_convexCombination_eq`,
  `Papers.arxiv_2306_00010.extBaryCoord_nonneg`,
  `Papers.arxiv_2306_00010.sum_extBaryCoord_le_one`,
  `Papers.arxiv_2306_00010.continuousOn_extBaryCoord`,
  `Papers.arxiv_2306_00010.smnnExtFeatureVec`,
  `Papers.arxiv_2306_00010.continuousOn_smnnExtFeatureVec`

## Source correspondence

- `main.tex` (`arXiv:2306.00010v1`), Section `\ref{sec:unknown}`:
  - Dataset centering & hypersphere $S^n, B^n$: `centerOfMass`, `centeredDataset`,
    `centerOfMass_centeredDataset`, `subset_ball_of_norm_lt`, `subset_closedBall_of_norm_lt`.
  - Boundary $\delta\mathrm{Del}(U)$ and $\Gamma$: `boundaryFacets`,
    `mem_boundaryFacets_iff_existsUnique`, `visibleBoundaryFacets`.
  - Radial projection $w^x$ and extended coordinates $\xi_U(x)$: `sphereProj`, `extScaleFactor`,
    `extBaryCoord`, `cone_convexCombination_eq`, `smnnExtFeatureVec`.
  - Lemma 1 (`Continuity`, coordinate and feature-vector forms): `continuousOn_extBaryCoord`,
    `continuousOn_smnnExtFeatureVec`.

## Formalization notes

- In `main.tex` line 329, the hyperplane offset for $\mu = \langle u^{i_1}, \dots, u^{i_n} \rangle$
  is written $c = N \cdot u^{i_1}$ while line 324 writes $N \cdot y + c$; to vanish on $\mu$ the
  offset is $c = - N \cdot u^{i_1}$, which `visibleBoundaryFacets` enforces directly via
  `inner ℝ N (y - u₁)`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00010

open Finset Set Geometry
open scoped BigOperators InnerProductSpace

section DatasetCenteringAndBoundary

variable {n : ℕ}

/-- Center of mass $\frac{1}{|V|} \sum_{v \in V} v$ of a finite point set $V \subset \mathbb{R}^n$
(Section 3), realized via `Finset.centroid`. -/
noncomputable abbrev centerOfMass (V : Finset (Euc n)) : Euc n :=
  V.centroid ℝ id

/-- Unfolding equation for `centerOfMass` on nonempty finite point sets. -/
theorem centerOfMass_def {V : Finset (Euc n)} (hV : V.Nonempty) :
    centerOfMass V = (V.card : ℝ)⁻¹ • ∑ v ∈ V, v := by
  rw [centerOfMass, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _
      (V.sum_centroidWeights_eq_one_of_nonempty ℝ hV)]
  simp [Finset.centroidWeights_apply, Finset.smul_sum]

/-- Translate a finite dataset $V$ so that its center of mass lies at the origin
$0 \in \mathbb{R}^n$ (Section 3). -/
noncomputable def centeredDataset (V : Finset (Euc n)) : Finset (Euc n) :=
  V.image fun v ↦ v - centerOfMass V

/-- The center of mass of `centeredDataset V` is the origin $0 \in \mathbb{R}^n$ whenever
`V` is nonempty. -/
theorem centerOfMass_centeredDataset {V : Finset (Euc n)} (hV : V.Nonempty) :
    centerOfMass (centeredDataset V) = 0 := by
  have hinj : Function.Injective (fun v : Euc n ↦ v - centerOfMass V) :=
    fun _ _ h ↦ sub_left_injective h
  let e : Euc n ↪ Euc n := ⟨fun v ↦ v - centerOfMass V, hinj⟩
  have himg : centeredDataset V = V.map e := (Finset.map_eq_image e V).symm
  rw [centerOfMass, himg, Finset.centroid_map]
  have hfn : id ∘ e = fun v ↦ v -ᵥ V.centroid ℝ id := rfl
  rw [hfn, ← V.centroid_vsub_const ℝ hV]
  exact vsub_self _

/-- Any finite set $V$ whose points satisfy $\|v\| < R$ lies inside the open ball
`Metric.ball 0 R` surrounded by $S^n$ (Section 3). -/
theorem subset_ball_of_norm_lt {V : Finset (Euc n)} {R : ℝ} (hR : ∀ v ∈ V, ‖v‖ < R) :
    (V : Set (Euc n)) ⊆ Metric.ball 0 R := by
  intro v hv
  rw [Metric.mem_ball, dist_zero_right]
  exact hR v hv

/-- Any finite set $V$ whose points satisfy $\|v\| < R$ ($0 < R$) lies inside the surrounding
closed ball `Metric.closedBall 0 R` (Section 3). -/
theorem subset_closedBall_of_norm_lt {V : Finset (Euc n)} {R : ℝ}
    (hR : ∀ v ∈ V, ‖v‖ < R) :
    (V : Set (Euc n)) ⊆ Metric.closedBall 0 R := by
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hR v hv).le

/-- Boundary facets $\delta\mathrm{Del}(U)$ of a `d`-simplicial complex `K`: the set of
`(d - 1)`-faces `μ ∈ K.faces` (`μ.card = d`) that are faces of a unique `d`-simplex
`σ ∈ K.faces` (`σ.card = d + 1`) (Section 3), realized via
`Geometry.SimplicialComplex.boundaryFacets`. -/
noncomputable abbrev boundaryFacets (K : SimplicialComplex ℝ (Euc n)) (d : ℕ) :
    Set (Finset (Euc n)) :=
  PaperLib.Geometry.SimplicialComplex.boundaryFacets K d

/-- Combinatorial unique-coface characterization of `boundaryFacets`. -/
theorem mem_boundaryFacets_iff_existsUnique {K : SimplicialComplex ℝ (Euc n)} {d : ℕ}
    {μ : Finset (Euc n)} :
    μ ∈ boundaryFacets K d ↔
      μ ∈ K.faces ∧ μ.card = d ∧ ∃! σ, σ ∈ K.faces ∧ σ.card = d + 1 ∧ μ ⊆ σ := by
  rw [boundaryFacets, PaperLib.Geometry.SimplicialComplex.mem_boundaryFacets_iff_exists_singleton,
    PaperLib.Geometry.SimplicialComplex.mem_codimOneFaces_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_, fun τ hτ ↦ ?_⟩
    · have hmem : σ ∈ PaperLib.Geometry.SimplicialComplex.cofaces K d μ := by
        rw [hσ]; exact Set.mem_singleton σ
      rw [PaperLib.Geometry.SimplicialComplex.mem_cofaces_iff,
        PaperLib.Geometry.SimplicialComplex.mem_topSimplices_iff, and_assoc] at hmem
      exact hmem
    · have hmem : τ ∈ PaperLib.Geometry.SimplicialComplex.cofaces K d μ := by
        rw [PaperLib.Geometry.SimplicialComplex.mem_cofaces_iff,
          PaperLib.Geometry.SimplicialComplex.mem_topSimplices_iff, and_assoc]
        exact hτ
      rw [hσ, Set.mem_singleton_iff] at hmem
      exact hmem
  · rintro ⟨σ, hσ, huniq⟩
    refine ⟨σ, Set.ext fun τ ↦ ?_⟩
    rw [PaperLib.Geometry.SimplicialComplex.mem_cofaces_iff,
      PaperLib.Geometry.SimplicialComplex.mem_topSimplices_iff, Set.mem_singleton_iff, and_assoc]
    exact ⟨fun hτ ↦ huniq τ hτ, fun hτ ↦ hτ ▸ hσ⟩

/-- Visible boundary facets $\Gamma \subseteq \delta\mathrm{Del}(U)$ for a point
`x ∉ |K|`: boundary `(n - 1)`-facets `μ` whose supporting hyperplane separates `x` from the
opposite vertex `u₀` of the unique `n`-simplex `σ = insert u₀ μ ∈ K.faces` (Section 3). -/
def visibleBoundaryFacets (K : SimplicialComplex ℝ (Euc n)) (x : Euc n) :
    Set (Finset (Euc n)) :=
  {μ ∈ boundaryFacets K n |
    ∃ (u₀ u₁ : Euc n) (N : Euc n),
      u₁ ∈ μ ∧ insert u₀ μ ∈ K.faces ∧ u₀ ∉ μ ∧
      (∀ v ∈ μ, ∀ w ∈ μ, inner ℝ N (v - w) = 0) ∧
      inner ℝ N (u₀ - u₁) * inner ℝ N (x - u₁) < 0}

end DatasetCenteringAndBoundary

section RadialExtension

variable {n m : ℕ}

/-- Radial projection $w^x = R \frac{x}{\|x\|}$ of a nonzero point $x \in \mathbb{R}^n$ onto the
hypersphere $S^n = \{w \in \mathbb{R}^n : \|w\| = R\}$ of radius $R$ (Section 3). -/
noncomputable def sphereProj (R : ℝ) (x : Euc n) : Euc n :=
  (R / ‖x‖) • x

/-- Unfolding equation for `sphereProj`. -/
theorem sphereProj_def (R : ℝ) (x : Euc n) :
    sphereProj R x = (R / ‖x‖) • x := rfl

/-- For $0 \le R$ and $x \ne 0$, `sphereProj R x` has Euclidean norm $R$. -/
theorem norm_sphereProj {R : ℝ} (hR : 0 ≤ R) {x : Euc n} (hx : x ≠ 0) :
    ‖sphereProj R x‖ = R := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [sphereProj, norm_smul, Real.norm_of_nonneg (div_nonneg hR hnorm.le),
    div_mul_cancel₀ _ hnorm.ne']

/-- For $0 \le R$ and $x \ne 0$, `sphereProj R x` lies on `Metric.sphere 0 R`. -/
theorem sphereProj_mem_sphere {R : ℝ} (hR : 0 ≤ R) {x : Euc n} (hx : x ≠ 0) :
    sphereProj R x ∈ Metric.sphere (0 : Euc n) R := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact norm_sphereProj hR hx

/-- `sphereProj R` is continuous on $\{x \in \mathbb{R}^n : x \ne 0\}$. -/
theorem continuousOn_sphereProj (R : ℝ) :
    ContinuousOn (sphereProj R : Euc n → Euc n) {x : Euc n | x ≠ 0} :=
  ((continuousOn_const (c := R) (s := {x : Euc n | x ≠ 0})).div
    continuous_norm.continuousOn fun _ hx ↦ norm_ne_zero_iff.mpr hx).smul continuousOn_id

/-- Radial convex-combination weight $\lambda(x) = \frac{R - \|x\|}{R - \|x\| / \gamma(x)}$
relating $x \in B^n \setminus |K|$ to its radial boundary point $p(x) = \gamma(x)^{-1} x$
and hypersphere projection $w^x = R x / \|x\|$, where $\gamma = \mathrm{gauge}\ |K|$. -/
noncomputable def extScaleFactor (K : SimplicialComplex ℝ (Euc n)) (R : ℝ) (x : Euc n) : ℝ :=
  (R - ‖x‖) / (R - ‖x‖ / gauge K.space x)

/-- Star-cone extended barycentric coordinates $\xi_U(x) : \mathbb{R}^n \to \mathbb{R}$ on
$B^n = \mathrm{closedBall}(0, R)$ (Section 3): agrees with `baryCoordComplex K x` for
$x \in |K|$, and on $B^n \setminus |K|$ equals $\lambda(x) \cdot \mathrm{baryCoordComplex}\ K\ p(x)$
obtained from the barycentric coordinates of $x$ in the cone simplex $\langle w^x, \mu \rangle$
(with the coordinate on the boundary sphere vertex $w^x$ omitted). -/
noncomputable def extBaryCoord (K : SimplicialComplex ℝ (Euc n)) (R : ℝ) (x : Euc n) :
    Euc n → ℝ := by
  classical
  exact if x ∈ K.space then baryCoordComplex K x
  else extScaleFactor K R x • baryCoordComplex K ((gauge K.space x)⁻¹ • x)

/-- Inside `K.space`, `extBaryCoord K R x` equals `baryCoordComplex K x`. -/
theorem extBaryCoord_eq_of_mem_space (K : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    {x : Euc n} (hx : x ∈ K.space) :
    extBaryCoord K R x = baryCoordComplex K x := by
  classical
  simp [extBaryCoord, hx]

/-- Outside `K.space`, `extBaryCoord K R x` equals `extScaleFactor K R x • baryCoordComplex K p(x)`
where `p(x) = (gauge K.space x)⁻¹ • x`. -/
theorem extBaryCoord_eq_of_notMem_space (K : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    {x : Euc n} (hx : x ∉ K.space) :
    extBaryCoord K R x = extScaleFactor K R x • baryCoordComplex K ((gauge K.space x)⁻¹ • x) := by
  classical
  simp [extBaryCoord, hx]

/-- For a finite geometric simplicial complex `K`, its underlying space `K.space` is closed
(and compact). -/
theorem isClosed_space_of_finite {K : SimplicialComplex ℝ (Euc n)} (hK : K.faces.Finite) :
    IsClosed K.space := by
  have hspace : K.space = ⋃ s : K.faces, convexHull ℝ (s.1 : Set (Euc n)) := by
    ext x
    simp only [SimplicialComplex.mem_space_iff, mem_iUnion, Subtype.exists, exists_prop]
  rw [hspace]
  let _ : Finite K.faces := hK.to_subtype
  exact isClosed_iUnion_of_finite fun s ↦ (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed

/-- Whenever `0 ∈ interior K.space` and `K.space` is convex, `1 ≤ gauge K.space x` for every
`x ∉ interior K.space`. -/
theorem one_le_gauge_of_notMem_interior {K : SimplicialComplex ℝ (Euc n)}
    (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {x : Euc n} (hx : x ∉ interior K.space) :
    1 ≤ gauge K.space x := by
  by_contra hlt
  push Not at hlt
  exact hx ((gauge_lt_one_iff_mem_interior hconv hzero).mp hlt)

/-- Whenever `K` is finite, convex, and `0 ∈ interior K.space`, `1 < gauge K.space x` for every
`x ∉ K.space`. -/
theorem one_lt_gauge_of_notMem_space {K : SimplicialComplex ℝ (Euc n)}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {x : Euc n} (hx : x ∉ K.space) :
    1 < gauge K.space x := by
  by_contra hle
  push Not at hle
  have hcl : x ∈ closure K.space := (gauge_le_one_iff_mem_closure hconv hzero).mp hle
  rw [(isClosed_space_of_finite hK).closure_eq] at hcl
  exact hx hcl

/-- Radial boundary projection `(gauge K.space x)⁻¹ • x` lies on `frontier K.space` (and hence
in `K.space`) for every `x ∉ K.space`. -/
theorem radialBoundary_mem_frontier {K : SimplicialComplex ℝ (Euc n)}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {x : Euc n} (hx : x ∉ K.space) :
    (gauge K.space x)⁻¹ • x ∈ frontier K.space := by
  have hg_gt : 1 < gauge K.space x := one_lt_gauge_of_notMem_space hK hconv hzero hx
  have hg_pos : 0 < gauge K.space x := zero_lt_one.trans hg_gt
  rw [← gauge_eq_one_iff_mem_frontier hconv hzero,
    gauge_smul_of_nonneg (inv_nonneg.mpr hg_pos.le), smul_eq_mul, inv_mul_cancel₀ hg_pos.ne']

/-- Radial boundary projection `(gauge K.space x)⁻¹ • x` lies in `K.space` for every
`x ∉ K.space`. -/
theorem radialBoundary_mem_space {K : SimplicialComplex ℝ (Euc n)}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {x : Euc n} (hx : x ∉ K.space) :
    (gauge K.space x)⁻¹ • x ∈ K.space := by
  have hfr := radialBoundary_mem_frontier hK hconv hzero hx
  rw [frontier, (isClosed_space_of_finite hK).closure_eq] at hfr
  exact hfr.1

/-- On `Metric.closedBall 0 R \ interior K.space`, the denominator `R - ‖x‖ / gauge K.space x`
of `extScaleFactor` is strictly positive whenever `K.space ⊆ Metric.ball 0 R` (`0 < R`). -/
theorem extScaleFactor_denom_pos {K : SimplicialComplex ℝ (Euc n)} {R : ℝ}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    (hR : 0 < R) (hball : K.space ⊆ Metric.ball 0 R)
    {x : Euc n} (hxB : x ∈ Metric.closedBall 0 R) (hxI : x ∉ interior K.space) :
    0 < R - ‖x‖ / gauge K.space x := by
  have hnorm_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
  have hg_ge : 1 ≤ gauge K.space x := one_le_gauge_of_notMem_interior hconv hzero hxI
  have hg_pos : 0 < gauge K.space x := zero_lt_one.trans_le hg_ge
  by_cases hxK : x ∈ K.space
  · have hlt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hball hxK
    have hdiv : ‖x‖ / gauge K.space x ≤ ‖x‖ := div_le_self (norm_nonneg x) hg_ge
    linarith
  · have hg_gt : 1 < gauge K.space x := one_lt_gauge_of_notMem_space hK hconv hzero hxK
    by_cases hnorm0 : ‖x‖ = 0
    · simp [hnorm0, hR]
    · have hnorm_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hnorm0)
      have hdiv : ‖x‖ / gauge K.space x < ‖x‖ := div_lt_self hnorm_pos hg_gt
      linarith

/-- For `x ∈ Metric.closedBall 0 R \ K.space`, `extScaleFactor K R x` satisfies
`0 ≤ extScaleFactor K R x < 1` (with `0 < extScaleFactor K R x` whenever `‖x‖ < R`). -/
theorem extScaleFactor_bounds {K : SimplicialComplex ℝ (Euc n)} {R : ℝ}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    (hR : 0 < R) (hball : K.space ⊆ Metric.ball 0 R)
    {x : Euc n} (hxB : x ∈ Metric.closedBall 0 R) (hxK : x ∉ K.space) :
    0 ≤ extScaleFactor K R x ∧ extScaleFactor K R x < 1 := by
  have hxI : x ∉ interior K.space := fun h ↦ hxK (interior_subset h)
  have hden : 0 < R - ‖x‖ / gauge K.space x :=
    extScaleFactor_denom_pos hK hconv hzero hR hball hxB hxI
  have hnorm_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
  have hg_gt : 1 < gauge K.space x := one_lt_gauge_of_notMem_space hK hconv hzero hxK
  have hnorm_pos : 0 < ‖x‖ := by
    rw [norm_pos_iff]
    rintro rfl
    exact hxK (mem_of_mem_nhds hzero)
  have hdiv_lt : ‖x‖ / gauge K.space x < ‖x‖ := div_lt_self hnorm_pos hg_gt
  refine ⟨div_nonneg (sub_nonneg.mpr hnorm_le) hden.le, ?_⟩
  rw [extScaleFactor, div_lt_one hden]
  linarith

/-- **Star-cone convex combination identity (Section 3)**: for every
`x ∈ Metric.closedBall 0 R \ K.space`, `x` is the convex combination
$\lambda(x) p(x) + (1 - \lambda(x)) w^x$ of its radial boundary point
$p(x) = \gamma(x)^{-1} x \in \partial|K|$ and hypersphere projection $w^x = R x / \|x\| \in S^n$. -/
theorem cone_convexCombination_eq {K : SimplicialComplex ℝ (Euc n)} {R : ℝ}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    (hR : 0 < R) (hball : K.space ⊆ Metric.ball 0 R)
    {x : Euc n} (hxB : x ∈ Metric.closedBall 0 R) (hxK : x ∉ K.space) :
    extScaleFactor K R x • ((gauge K.space x)⁻¹ • x) +
      (1 - extScaleFactor K R x) • sphereProj R x = x := by
  have hxI : x ∉ interior K.space := fun h ↦ hxK (interior_subset h)
  have hden : 0 < R - ‖x‖ / gauge K.space x :=
    extScaleFactor_denom_pos hK hconv hzero hR hball hxB hxI
  have hg_gt : 1 < gauge K.space x := one_lt_gauge_of_notMem_space hK hconv hzero hxK
  have hg_ne : gauge K.space x ≠ 0 := (zero_lt_one.trans hg_gt).ne'
  have hnorm_ne : ‖x‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    rintro rfl
    exact hxK (mem_of_mem_nhds hzero)
  simp only [sphereProj, smul_smul]
  rw [← add_smul]
  have hcoeff : extScaleFactor K R x * (gauge K.space x)⁻¹ +
      (1 - extScaleFactor K R x) * (R / ‖x‖) = 1 := by
    have hden' : R * gauge K.space x - ‖x‖ ≠ 0 := by
      have h1 : 0 < (R - ‖x‖ / gauge K.space x) * gauge K.space x :=
        mul_pos hden (zero_lt_one.trans hg_gt)
      rw [sub_mul, div_mul_cancel₀ _ hg_ne] at h1
      exact h1.ne'
    dsimp only [extScaleFactor]
    field_simp [hden.ne', hden', hg_ne, hnorm_ne]
    ring
  rw [hcoeff, one_smul]

/-- Non-negativity of `extBaryCoord K R x v` on `Metric.closedBall 0 R`. -/
theorem extBaryCoord_nonneg {K : SimplicialComplex ℝ (Euc n)} {R : ℝ}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    (hR : 0 < R) (hball : K.space ⊆ Metric.ball 0 R)
    {x : Euc n} (hxB : x ∈ Metric.closedBall 0 R) (v : Euc n) :
    0 ≤ extBaryCoord K R x v := by
  by_cases hxK : x ∈ K.space
  · rw [extBaryCoord_eq_of_mem_space K R hxK]
    exact baryCoordComplex_nonneg K x v
  · rw [extBaryCoord_eq_of_notMem_space K R hxK]
    exact mul_nonneg (extScaleFactor_bounds hK hconv hzero hR hball hxB hxK).1
      (baryCoordComplex_nonneg K _ v)

/-- Sum bound `∑ v ∈ U, extBaryCoord K R x v ≤ 1` on `Metric.closedBall 0 R` (with equality `= 1`
for `x ∈ K.space`; the deficit `1 - ∑ v ∈ U, extBaryCoord K R x v` is the barycentric weight on
the outer hypersphere vertex `w^x`). -/
theorem sum_extBaryCoord_le_one {K : SimplicialComplex ℝ (Euc n)} {R : ℝ}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    (hR : 0 < R) (hball : K.space ⊆ Metric.ball 0 R)
    {U : Finset (Euc n)} (hU : K.vertices ⊆ (U : Set (Euc n)))
    {x : Euc n} (hxB : x ∈ Metric.closedBall 0 R) :
    ∑ v ∈ U, extBaryCoord K R x v ≤ 1 := by
  by_cases hxK : x ∈ K.space
  · simp_rw [extBaryCoord_eq_of_mem_space K R hxK]
    exact (sum_baryCoordComplex_eq_one hU hxK).le
  · simp_rw [extBaryCoord_eq_of_notMem_space K R hxK, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hp : (gauge K.space x)⁻¹ • x ∈ K.space :=
      radialBoundary_mem_space hK hconv hzero hxK
    rw [sum_baryCoordComplex_eq_one hU hp, mul_one]
    exact (extScaleFactor_bounds hK hconv hzero hR hball hxB hxK).2.le

/-- **Lemma 1 (`Continuity`, coordinate form)**: for every vertex `v`, the extended barycentric
coordinate `x ↦ extBaryCoord K R x v` is continuous on the entire surrounding closed ball
$B^n = \mathrm{closedBall}(0, R)$ (Section 3). -/
theorem continuousOn_extBaryCoord {K : SimplicialComplex ℝ (Euc n)} {R : ℝ}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    (hR : 0 < R) (hball : K.space ⊆ Metric.ball 0 R) (v : Euc n) :
    ContinuousOn (fun x ↦ extBaryCoord K R x v) (Metric.closedBall 0 R) := by
  have hcl_in : IsClosed (Metric.closedBall (0 : Euc n) R ∩ K.space) :=
    Metric.isClosed_closedBall.inter (isClosed_space_of_finite hK)
  have hcl_out : IsClosed (Metric.closedBall (0 : Euc n) R \ interior K.space) :=
    Metric.isClosed_closedBall.sdiff isOpen_interior
  have hunion : Metric.closedBall (0 : Euc n) R =
      (Metric.closedBall (0 : Euc n) R ∩ K.space) ∪
        (Metric.closedBall (0 : Euc n) R \ interior K.space) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_sdiff]
    refine ⟨fun hxB ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases hxK : x ∈ K.space
    · exact Or.inl ⟨hxB, hxK⟩
    · exact Or.inr ⟨hxB, fun hI ↦ hxK (interior_subset hI)⟩
  let VK : Finset (Euc n) := hK.toFinset.biUnion id
  have hsub : K.vertices ⊆ (VK : Set (Euc n)) := by
    intro w hw
    simp only [VK, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finite.mem_toFinset, id_eq]
    exact ⟨{w}, hw, Finset.mem_singleton_self w⟩
  have hcont_bary : ContinuousOn (fun x ↦ baryCoordComplex K x v) K.space := by
    have hmap := continuousOn_simplicialMap (d := 1) hK hsub
      (fun w ↦ if w = v then WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) else 0)
    have hcoord : (fun x ↦ baryCoordComplex K x v) =
        fun x ↦ (simplicialMap K VK
          (fun w ↦ if w = v then WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) else 0) x) 0 := by
      ext x
      have hterm : ∀ w ∈ VK,
          baryCoordComplex K x w *
            (if w = v then WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) else 0) 0 =
            if w = v then baryCoordComplex K x v else 0 := by
        intro w _
        split_ifs with hwv
        · subst hwv; simp
        · simp
      simp only [simplicialMap_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hvVK
      · rfl
      · exact baryCoordComplex_eq_zero_of_notMem_vertices fun hvK ↦ hvVK (hsub hvK)
    rw [hcoord]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn hmap
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl_in hcl_out
  · exact (hcont_bary.mono inter_subset_right).congr fun x hx ↦ by
      rw [extBaryCoord_eq_of_mem_space K R hx.2]
  · let g : Euc n → ℝ := fun x ↦
      extScaleFactor K R x * baryCoordComplex K ((gauge K.space x)⁻¹ • x) v
    have hg_cont : ContinuousOn g (Metric.closedBall 0 R \ interior K.space) := by
      have hgauge_cont : Continuous (gauge K.space) := continuous_gauge hconv hzero
      have hden_ne : ∀ x ∈ Metric.closedBall (0 : Euc n) R \ interior K.space,
          R - ‖x‖ / gauge K.space x ≠ 0 := fun x hx ↦
        (extScaleFactor_denom_pos hK hconv hzero hR hball hx.1 hx.2).ne'
      have hgauge_ne : ∀ x ∈ Metric.closedBall (0 : Euc n) R \ interior K.space,
          gauge K.space x ≠ 0 := fun x hx ↦
        (zero_lt_one.trans_le (one_le_gauge_of_notMem_interior hconv hzero hx.2)).ne'
      have hlam_cont : ContinuousOn (extScaleFactor K R)
          (Metric.closedBall 0 R \ interior K.space) := by
        refine ContinuousOn.div (continuousOn_const.sub continuous_norm.continuousOn) ?_ hden_ne
        exact continuousOn_const.sub
          (continuous_norm.continuousOn.div hgauge_cont.continuousOn hgauge_ne)
      have hrad_cont : ContinuousOn (fun x : Euc n ↦ (gauge K.space x)⁻¹ • x)
          (Metric.closedBall 0 R \ interior K.space) :=
        (hgauge_cont.continuousOn.inv₀ hgauge_ne).smul continuousOn_id
      have hrad_maps : MapsTo (fun x : Euc n ↦ (gauge K.space x)⁻¹ • x)
          (Metric.closedBall 0 R \ interior K.space) K.space := by
        intro x hx
        by_cases hxK : x ∈ K.space
        · have hfr : x ∈ frontier K.space := by
            rw [frontier, (isClosed_space_of_finite hK).closure_eq]
            exact ⟨hxK, hx.2⟩
          have hg1 : gauge K.space x = 1 :=
            (gauge_eq_one_iff_mem_frontier hconv hzero).mpr hfr
          simpa [hg1] using hxK
        · exact radialBoundary_mem_space hK hconv hzero hxK
      exact hlam_cont.mul (hcont_bary.comp hrad_cont hrad_maps)
    refine hg_cont.congr fun x hx ↦ ?_
    by_cases hxK : x ∈ K.space
    · rw [extBaryCoord_eq_of_mem_space K R hxK]
      have hfr : x ∈ frontier K.space := by
        rw [frontier, (isClosed_space_of_finite hK).closure_eq]
        exact ⟨hxK, hx.2⟩
      have hg1 : gauge K.space x = 1 :=
        (gauge_eq_one_iff_mem_frontier hconv hzero).mpr hfr
      have hlam1 : extScaleFactor K R x = 1 := by
        have hden : R - ‖x‖ ≠ 0 := by
          have hlt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hball hxK
          linarith
        simp [extScaleFactor, hg1, div_self hden]
      simp [g, hlam1, hg1]
    · rw [extBaryCoord_eq_of_notMem_space K R hxK]
      rfl

/-- Extended barycentric feature vector $\xi_U(x) \in \mathbb{R}^m$ for an indexed support set
$U = \{u^1, \dots, u^m\}$ (Section 3). -/
noncomputable def smnnExtFeatureVec (K : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    (ω : Fin m → Euc n) (x : Euc n) : Fin m → ℝ :=
  fun t ↦ extBaryCoord K R x (ω t)

/-- **Lemma 1 (`Continuity`, vector form)**: $\lim_{y \to x} \xi_U(y) = \xi_U(x)$ on $B^n$, i.e.
`smnnExtFeatureVec K R ω` is continuous on `Metric.closedBall 0 R` (Section 3). -/
theorem continuousOn_smnnExtFeatureVec {K : SimplicialComplex ℝ (Euc n)} {R : ℝ}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    (hR : 0 < R) (hball : K.space ⊆ Metric.ball 0 R) (ω : Fin m → Euc n) :
    ContinuousOn (smnnExtFeatureVec K R ω) (Metric.closedBall 0 R) := by
  rw [continuousOn_pi]
  intro t
  exact continuousOn_extBaryCoord hK hconv hzero hR hball (ω t)

end RadialExtension

end Papers.arxiv_2306_00010
