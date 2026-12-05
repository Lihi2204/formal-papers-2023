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

public import Papers.arxiv_2311_05968.ProjectionContinuity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact

/-!
# Prescribed-Geodesic Metric on Convex Polygons in the Unit Disk

Formalizes the directional cross-ratio pseudometrics $d_\theta$ (Eq. `\ref{starTHETA}`,
Lemma `\ref{dTHETA}`), the weighted boundary set $\Theta$ (Definition `\ref{defd}`), the
weighted metric $d(x, y) = \sum_i w_i d_{\theta_i}(x, y)$ (Proposition `\ref{6one}`), and
topological equivalence with the Euclidean subspace topology on $P$ (Proposition `\ref{equivTOP}`)
from Section 3 of Charalampos Charitos, Ioannis Papadoperakis, and Georgios Tsapogas,
*Geometries on Polygons in the unit disc* (`arXiv:2311.05968`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_05968.ConvexPolygonInDisk.thetaPseudoDist`: the directional pseudometric
  $d_\theta(x, y)$ defined via `arcCrossRatioDist`, together with nonnegativity, symmetry,
  triangle inequality, boundary cross-ratio identity, vanishing characterization, additivity
  along $\mathcal{C}$-segments, joint continuity, and divergence to $+\infty$ at boundary sides.
- `Papers.arxiv_2311_05968.WeightedBoundarySet`,
  `Papers.arxiv_2311_05968.nonempty_weightedBoundarySet`: countable dense boundary subsets
  containing all side-line endpoints with positive summable weights.
- `Papers.arxiv_2311_05968.PolyPoint`, `Papers.arxiv_2311_05968.polyDist`,
  `Papers.arxiv_2311_05968.instMetricSpacePolyPoint`,
  `Papers.arxiv_2311_05968.polyPointHomeomorph`: the metric space $(P, d)$ and its
  homeomorphism with the Euclidean open polygon `↥P.carrier`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_05968

/-! ### 1. Private Circle-Order and Divergence Helpers -/

private lemma cwArcLen_inj_right' {θ u v : CirclePt} (h : cwArcLen θ u = cwArcLen θ v) :
    u = v := by
  have hadd := cwArcLen_add_of_le (le_of_eq h)
  exact cwArcLen_eq_zero_iff.mp (by linarith)

private lemma mem_cwArc_iff_cwArcLen_between' {θ u v w : CirclePt}
    (huv : cwArcLen θ u ≤ cwArcLen θ v) :
    w ∈ cwArc u v ↔ cwArcLen θ u ≤ cwArcLen θ w ∧ cwArcLen θ w ≤ cwArcLen θ v := by
  have hadd_uv := cwArcLen_add_of_le huv
  rw [mem_cwArc_iff_le]
  constructor
  · intro hle
    have hge : cwArcLen θ u ≤ cwArcLen θ w := by
      by_contra hlt; push Not at hlt
      have hadd_wu := cwArcLen_add_of_le hlt.le
      have hsymm := cwArcLen_add_symm (show u ≠ w from fun e ↦ by subst e; exact hlt.false)
      linarith [cwArcLen_nonneg θ w, cwArcLen_lt_two_pi θ v]
    have hadd_uw := cwArcLen_add_of_le hge
    exact ⟨hge, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hadd_uw := cwArcLen_add_of_le h1
    linarith

private lemma mem_openCwArc_symm_iff' {θ u w : CirclePt} (h : θ ≠ u) :
    w ∈ openCwArc u θ ↔ cwArcLen θ u < cwArcLen θ w := by
  have hne : u ≠ θ := h.symm
  constructor
  · intro hw
    have hnot : w ∉ cwArc θ u := (not_mem_cwArc_iff h (openCwArc.ne_right hw)
      (openCwArc.ne_left hw)).mpr hw.1
    rw [mem_cwArc_iff_le, not_le] at hnot
    exact hnot
  · intro hlt
    have hwθ : w ≠ θ := fun e ↦ by
      rw [e, cwArcLen_self] at hlt; linarith [cwArcLen_nonneg θ u]
    have hwu : w ≠ u := fun e ↦ by rw [e] at hlt; exact hlt.false
    have hnot : w ∉ cwArc θ u := by rw [mem_cwArc_iff_le]; exact not_le.mpr hlt
    exact ⟨(not_mem_cwArc_iff h hwθ hwu).mp hnot, by simp [hwu, hwθ]⟩

private lemma arcLenAvoiding_of_openCwArc {η ξ x θ : CirclePt}
    (hx : x ∈ openCwArc η ξ) (hθ : θ ∉ cwArc η ξ) :
    arcLenAvoiding η x θ = cwArcLen η x ∧ arcLenAvoiding ξ x θ = cwArcLen x ξ := by
  obtain ⟨hsub1, hsub2⟩ := cwArc_subset_cwArc_of_mem hx.1
  have hθξ : θ ≠ ξ := fun h ↦ hθ (h ▸ right_mem_cwArc η ξ)
  have hθx : θ ≠ x := fun h ↦ hθ (h ▸ hx.1)
  refine ⟨?_, ?_⟩
  · rw [arcLenAvoiding_def]; split_ifs with h
    · exact (hθ (hsub1 h)).elim
    · rfl
  · rw [arcLenAvoiding_symm (openCwArc.ne_right hx).symm hθξ hθx, arcLenAvoiding_def]
    split_ifs with h
    · exact (hθ (hsub2 h)).elim
    · rfl

private lemma cwClosedSide_inter_disk_eq' (c : ProperDiskCurve) :
    c.cwClosedSide ∩ Disk2D = c.cwSide ∪ c.diskTrace := by
  ext z
  simp only [mem_inter_iff, mem_union, ProperDiskCurve.diskTrace_def]
  rw [← c.closure_cwSide, closure_eq_interior_union_frontier, c.cwSide_isOpen.interior_eq,
    c.frontier_cwSide]
  constructor
  · rintro ⟨hz | (⟨θ, _, rfl⟩ | hzi), hzD⟩
    · exact Or.inl hz
    · exfalso; linarith [circlePt_norm θ, mem_ball_zero_iff.mp hzD]
    · exact Or.inr ⟨hzi, hzD⟩
  · rintro (hz | ⟨hzi, hzD⟩)
    · exact ⟨Or.inl hz, c.cwSide_subset_disk hz⟩
    · exact ⟨Or.inr (Or.inr hzi), hzD⟩

private lemma ccwClosedSide_inter_disk_eq' (c : ProperDiskCurve) :
    c.ccwClosedSide ∩ Disk2D = c.ccwSide ∪ c.diskTrace := by
  simpa using cwClosedSide_inter_disk_eq' c.reverse

private lemma tendsto_arcCrossRatioDist_atTop_of_tendsto_endpoint {ι : Type*} {l : Filter ι}
    {θ ξ η x ζ : CirclePt} (hx : x ∈ openCwArc η ξ) (hθ : θ ∉ cwArc η ξ)
    {w : ι → CirclePt} (hw : ∀ n, w n ∈ openCwArc η ξ)
    (hζ : ζ = η ∨ ζ = ξ) (htend : Tendsto w l (𝓝 ζ)) :
    Tendsto (fun n ↦ arcCrossRatioDist θ ξ η x (w n)) l atTop := by
  have hηξ : η ≠ ξ := openCwArc.ne hx
  have hL_pos : 0 < cwArcLen η ξ := cwArcLen_pos_iff.mpr hηξ
  have hx_pos : 0 < cwArcLen η x := (mem_openCwArc_iff.mp hx).1
  have hx_lt : cwArcLen η x < cwArcLen η ξ := (mem_openCwArc_iff.mp hx).2
  have hxξ_pos : 0 < cwArcLen x ξ := by linarith [mem_cwArc_iff.mp hx.1]
  have hηx_ξ : arcLenAvoiding η x ξ = cwArcLen η x := by
    rw [arcLenAvoiding_def, ite_eq_right (by rw [mem_cwArc_iff_le, not_le]; exact hx_lt)]
  have hξx_η : arcLenAvoiding ξ x η = cwArcLen x ξ := by
    have hη_not : η ∉ cwArc x ξ := fun hmem ↦ by
      have h1 := mem_cwArc_iff.mp hx.1
      have h2 := mem_cwArc_iff_le.mp hmem
      have hsymm := cwArcLen_add_symm (openCwArc.ne_left hx).symm
      linarith [cwArcLen_lt_two_pi η ξ]
    rw [arcLenAvoiding_symm (openCwArc.ne_right hx).symm hηξ (openCwArc.ne_left hx).symm,
      arcLenAvoiding_def, ite_eq_right hη_not]
  have harc_end : ∀ n, arcLenAvoiding η (w n) ξ = cwArcLen η (w n) ∧
      arcLenAvoiding ξ (w n) η = cwArcLen (w n) ξ := fun n ↦ by
    refine ⟨?_, ?_⟩
    · rw [arcLenAvoiding_def,
        ite_eq_right (by rw [mem_cwArc_iff_le, not_le]; exact (mem_openCwArc_iff.mp (hw n)).2)]
    · have hη_not : η ∉ cwArc (w n) ξ := fun hmem ↦ by
        have h1 := mem_cwArc_iff.mp (hw n).1
        have h2 := mem_cwArc_iff_le.mp hmem
        have hsymm := cwArcLen_add_symm (openCwArc.ne_left (hw n)).symm
        linarith [cwArcLen_lt_two_pi η ξ]
      rw [arcLenAvoiding_symm (openCwArc.ne_right (hw n)).symm hηξ (openCwArc.ne_left (hw n)).symm,
        arcLenAvoiding_def, ite_eq_right hη_not]
  rcases hζ with hζη | hζξ
  · rw [hζη] at htend
    have ht_right : Tendsto (fun n ↦ cwArcLen (w n) ξ) l (𝓝 (cwArcLen η ξ)) :=
      (continuousAt_cwArcLen hηξ).tendsto.comp (htend.prodMk_nhds tendsto_const_nhds)
    have hsub_eq : ∀ n, cwArcLen η (w n) = cwArcLen η ξ - cwArcLen (w n) ξ := fun n ↦ by
      linarith [mem_cwArc_iff.mp (hw n).1]
    have ht_left : Tendsto (fun n ↦ cwArcLen η (w n)) l (𝓝 0) := by
      simp_rw [hsub_eq]
      simpa [sub_self] using (tendsto_const_nhds (x := cwArcLen η ξ)).sub ht_right
    have hev_lt : ∀ᶠ n in l, cwArcLen η (w n) < cwArcLen η x :=
      ht_left.eventually (gt_mem_nhds hx_pos)
    have hinv : Tendsto (fun n ↦ (cwArcLen η (w n))⁻¹) l atTop :=
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_left
          (Filter.Eventually.of_forall fun n ↦ (mem_openCwArc_iff.mp (hw n)).1))
    have hconst : 0 < cwArcLen η x / cwArcLen x ξ := div_pos hx_pos hxξ_pos
    have hprod : Tendsto (fun n ↦
        (cwArcLen η x * cwArcLen (w n) ξ) / (cwArcLen η (w n) * cwArcLen x ξ)) l atTop := by
      have h1 : Tendsto (fun n ↦ (cwArcLen η x / cwArcLen x ξ) * cwArcLen (w n) ξ) l
          (𝓝 ((cwArcLen η x / cwArcLen x ξ) * cwArcLen η ξ)) :=
        tendsto_const_nhds.mul ht_right
      have h2 := Filter.Tendsto.pos_mul_atTop (mul_pos hconst hL_pos) h1 hinv
      exact h2.congr fun n ↦ by ring
    have hlog := Real.tendsto_log_atTop.comp hprod
    refine hlog.congr' (hev_lt.mono fun n hn ↦ ?_)
    have hwx : x ∈ cwArc (w n) ξ := by
      have hadd := cwArcLen_add_of_le hn.le
      exact mem_cwArc_iff.mpr (by linarith [mem_cwArc_iff.mp hx.1, mem_cwArc_iff.mp (hw n).1])
    dsimp only [Function.comp_apply]
    rw [arcCrossRatioDist_eq_log_boundaryCrossRatio hx (hw n) hθ hwx, boundaryCrossRatio_def,
      hηx_ξ, hξx_η, (harc_end n).1, (harc_end n).2]
  · rw [hζξ] at htend
    have ht_left : Tendsto (fun n ↦ cwArcLen η (w n)) l (𝓝 (cwArcLen η ξ)) :=
      (continuousAt_cwArcLen hηξ).tendsto.comp (tendsto_const_nhds.prodMk_nhds htend)
    have hsub_eq : ∀ n, cwArcLen (w n) ξ = cwArcLen η ξ - cwArcLen η (w n) := fun n ↦ by
      linarith [mem_cwArc_iff.mp (hw n).1]
    have ht_right : Tendsto (fun n ↦ cwArcLen (w n) ξ) l (𝓝 0) := by
      simp_rw [hsub_eq]
      simpa [sub_self] using (tendsto_const_nhds (x := cwArcLen η ξ)).sub ht_left
    have hev_gt : ∀ᶠ n in l, cwArcLen η x < cwArcLen η (w n) :=
      ht_left.eventually (lt_mem_nhds hx_lt)
    have hinv : Tendsto (fun n ↦ (cwArcLen (w n) ξ)⁻¹) l atTop :=
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_right
          (Filter.Eventually.of_forall fun n ↦ show 0 < cwArcLen (w n) ξ by
            linarith [mem_cwArc_iff.mp (hw n).1, (mem_openCwArc_iff.mp (hw n)).2]))
    have hconst : 0 < cwArcLen x ξ / cwArcLen η x := div_pos hxξ_pos hx_pos
    have hprod : Tendsto (fun n ↦
        (cwArcLen η (w n) * cwArcLen x ξ) / (cwArcLen η x * cwArcLen (w n) ξ)) l atTop := by
      have h1 : Tendsto (fun n ↦ (cwArcLen x ξ / cwArcLen η x) * cwArcLen η (w n)) l
          (𝓝 ((cwArcLen x ξ / cwArcLen η x) * cwArcLen η ξ)) :=
        tendsto_const_nhds.mul ht_left
      have h2 := Filter.Tendsto.pos_mul_atTop (mul_pos hconst hL_pos) h1 hinv
      exact h2.congr fun n ↦ by ring
    have hlog := Real.tendsto_log_atTop.comp hprod
    refine hlog.congr' (hev_gt.mono fun n hn ↦ ?_)
    have hxw : w n ∈ cwArc x ξ := by
      have hadd := cwArcLen_add_of_le hn.le
      exact mem_cwArc_iff.mpr (by linarith [mem_cwArc_iff.mp hx.1, mem_cwArc_iff.mp (hw n).1])
    dsimp only [Function.comp_apply]
    rw [arcCrossRatioDist_symm, arcCrossRatioDist_eq_log_boundaryCrossRatio (hw n) hx hθ hxw,
      boundaryCrossRatio_def, hηx_ξ, hξx_η, (harc_end n).1, (harc_end n).2]

/-! ### 2. Directional Pseudometric `d_θ` (Eq. `\ref{starTHETA}`, Lemma `\ref{dTHETA}`) -/

namespace ConvexPolygonInDisk

variable {𝒞 : CurveSystem}

private lemma projPt_mem_openCwArc_supports (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    {x : DiskPt} (hx : x.1 ∈ P.carrier) :
    𝒞.projPt x θ ∈ openCwArc (P.supportRight θ) (P.supportLeft θ) ∧
      θ ∉ cwArc (P.supportRight θ) (P.supportLeft θ) := by
  have hcyc := (P.strictCyclicOrder4_support_projPt θ hx).rotate
  obtain ⟨hηξ, hx_arc, hθ_arc⟩ := (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp hcyc
  refine ⟨hx_arc, ?_⟩
  exact (not_mem_cwArc_iff hηξ (openCwArc.ne_right hθ_arc) (openCwArc.ne_left hθ_arc)).mpr hθ_arc.1

/-- The directional pseudometric $d_\theta(x, y)$ on $P$ defined by the boundary logarithmic
cross-ratio relative to the supporting points $(g_2(\theta), g_1(\theta)) = (\eta_\theta,
\xi_\theta)$ (Eq. `\ref{starTHETA}` of `arXiv:2311.05968`). -/
noncomputable def thetaPseudoDist (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    (x y : DiskPt) : ℝ :=
  arcCrossRatioDist θ (P.supportLeft θ) (P.supportRight θ) (𝒞.projPt x θ) (𝒞.projPt y θ)

theorem thetaPseudoDist_def (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) (x y : DiskPt) :
    P.thetaPseudoDist θ x y =
      arcCrossRatioDist θ (P.supportLeft θ) (P.supportRight θ) (𝒞.projPt x θ) (𝒞.projPt y θ) := by
  rfl

/-- Nonnegativity of the directional pseudometric $d_\theta$. -/
theorem thetaPseudoDist_nonneg (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) (x y : DiskPt) :
    0 ≤ P.thetaPseudoDist θ x y :=
  arcCrossRatioDist_nonneg _ _ _ _ _

/-- Vanishing on the diagonal of $d_\theta$. -/
@[simp]
theorem thetaPseudoDist_self (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) (x : DiskPt) :
    P.thetaPseudoDist θ x x = 0 :=
  arcCrossRatioDist_self _ _ _ _

/-- Symmetry of $d_\theta$ (Lemma `\ref{dTHETA}`). -/
theorem thetaPseudoDist_symm (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) (x y : DiskPt) :
    P.thetaPseudoDist θ x y = P.thetaPseudoDist θ y x :=
  arcCrossRatioDist_symm _ _ _ _ _

/-- Triangle inequality for $d_\theta$ (Lemma `\ref{dTHETA}`). -/
theorem thetaPseudoDist_triangle (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) (x y z : DiskPt) :
    P.thetaPseudoDist θ x y ≤ P.thetaPseudoDist θ x z + P.thetaPseudoDist θ z y :=
  arcCrossRatioDist_triangle _ _ _

/-- Explicit cross-ratio logarithm formula matching Eq. `\ref{starTHETA}` when $x_\theta$ lies
clockwise between $y_\theta$ and $\xi_\theta = g_1(\theta)$. -/
theorem thetaPseudoDist_eq_log_boundaryCrossRatio (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    {x y : DiskPt} (hx : x.1 ∈ P.carrier) (hy : y.1 ∈ P.carrier)
    (hyx : 𝒞.projPt x θ ∈ cwArc (𝒞.projPt y θ) (P.supportLeft θ)) :
    P.thetaPseudoDist θ x y =
      Real.log (boundaryCrossRatio (P.supportRight θ) (𝒞.projPt y θ)
        (𝒞.projPt x θ) (P.supportLeft θ)) := by
  obtain ⟨hx_arc, hθ_not⟩ := P.projPt_mem_openCwArc_supports θ hx
  obtain ⟨hy_arc, _⟩ := P.projPt_mem_openCwArc_supports θ hy
  exact arcCrossRatioDist_eq_log_boundaryCrossRatio hx_arc hy_arc hθ_not hyx

/-- Characterization of equal boundary projections in terms of endpoints of $c_{xy}$. -/
theorem projPt_eq_iff_eq_or_mem_endpoints (𝒞 : CurveSystem) (θ : CirclePt) (x y : DiskPt) :
    𝒞.projPt x θ = 𝒞.projPt y θ ↔ x = y ∨ ∃ h : x ≠ y, θ ∈ (𝒞.curveThrough h).endpoints := by
  constructor
  · intro heq
    by_cases hxy : x = y
    · exact Or.inl hxy
    · refine Or.inr ⟨hxy, ?_⟩
      have hline : (𝒞.curveFrom x θ).image = (𝒞.curveFrom y θ).image := by
        rw [𝒞.curveFrom_image_eq_line x θ, 𝒞.curveFrom_image_eq_line y θ]
        exact 𝒞.unique_of_circle' (𝒞.line_represents _) (𝒞.line_represents _)
          (𝒞.projPt_ne_self x θ).symm (𝒞.line_endpoints _) (by rw [𝒞.line_endpoints, heq])
      have hy_mem : y.1 ∈ (𝒞.curveFrom x θ).image := hline ▸ 𝒞.mem_curveFrom y θ
      have hcur : (𝒞.curveThrough hxy).image = (𝒞.curveFrom x θ).image :=
        𝒞.unique_of_disk' (𝒞.curveThrough_represents hxy) (𝒞.curveFrom_represents x θ)
          x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)
          (𝒞.left_mem_curveThrough hxy) (𝒞.right_mem_curveThrough hxy)
          (𝒞.mem_curveFrom x θ) hy_mem
      rw [ProperDiskCurve.endpoints_eq_of_image_eq hcur]
      have hst := (𝒞.curveFrom x θ).startPt_mem_endpoints
      rwa [𝒞.curveFrom_startPt x θ] at hst
  · rintro (rfl | ⟨hxy, hθ⟩)
    · rfl
    · set c := 𝒞.curveThrough hxy
      rcases hθ with rfl | rfl
      · have hx' := 𝒞.projPt_eq_of_represents (𝒞.curveThrough_represents hxy)
          (𝒞.left_mem_curveThrough hxy) c.endpoints_def
        have hy' := 𝒞.projPt_eq_of_represents (𝒞.curveThrough_represents hxy)
          (𝒞.right_mem_curveThrough hxy) c.endpoints_def
        exact hx'.trans hy'.symm
      · have hend : c.endpoints = {c.endPt, c.startPt} := by
          rw [ProperDiskCurve.endpoints_def, pair_comm]
        have hx' := 𝒞.projPt_eq_of_represents (𝒞.curveThrough_represents hxy)
          (𝒞.left_mem_curveThrough hxy) hend
        have hy' := 𝒞.projPt_eq_of_represents (𝒞.curveThrough_represents hxy)
          (𝒞.right_mem_curveThrough hxy) hend
        exact hx'.trans hy'.symm

/-- For $x, y \in P$, $d_\theta(x, y) = 0$ if and only if $x_\theta = y_\theta$ (equivalently
$x = y$ or $\theta$ is an endpoint of $c_{xy}$, Eq. `\ref{xytheta}`). -/
theorem thetaPseudoDist_eq_zero_iff (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    {x y : DiskPt} (hx : x.1 ∈ P.carrier) (hy : y.1 ∈ P.carrier) :
    P.thetaPseudoDist θ x y = 0 ↔ 𝒞.projPt x θ = 𝒞.projPt y θ := by
  obtain ⟨hx_arc, hθ_not⟩ := P.projPt_mem_openCwArc_supports θ hx
  obtain ⟨hy_arc, _⟩ := P.projPt_mem_openCwArc_supports θ hy
  exact arcCrossRatioDist_eq_zero_iff hx_arc hy_arc hθ_not

/-- Equivalent form of Eq. `\ref{xytheta}`: $d_\theta(x, y) = 0$ iff $x = y$ or $\theta$ is an
endpoint of $c_{xy}$. -/
theorem thetaPseudoDist_eq_zero_iff_eq_or_mem_endpoints (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    {x y : DiskPt} (hx : x.1 ∈ P.carrier) (hy : y.1 ∈ P.carrier) :
    P.thetaPseudoDist θ x y = 0 ↔ x = y ∨ ∃ h : x ≠ y, θ ∈ (𝒞.curveThrough h).endpoints := by
  rw [P.thetaPseudoDist_eq_zero_iff θ hx hy, projPt_eq_iff_eq_or_mem_endpoints]

/-- Strict positivity of $d_\theta(x, y)$ for distinct $x, y \in P$ whenever $\theta$ is not an
endpoint of $c_{xy}$. -/
theorem thetaPseudoDist_pos_of_ne_of_not_endpoint (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    {x y : DiskPt} (hx : x.1 ∈ P.carrier) (hy : y.1 ∈ P.carrier) (hxy : x ≠ y)
    (hθ : θ ∉ (𝒞.curveThrough hxy).endpoints) :
    0 < P.thetaPseudoDist θ x y := by
  refine lt_of_le_of_ne (P.thetaPseudoDist_nonneg θ x y) (Ne.symm fun h0 ↦ ?_)
  rw [P.thetaPseudoDist_eq_zero_iff_eq_or_mem_endpoints θ hx hy] at h0
  rcases h0 with rfl | ⟨_, hmem⟩
  · exact hxy rfl
  · exact hθ hmem

/-- Additivity of $d_\theta$ along $\mathcal{C}$-segments in $P$
(Eqs. `\ref{triangleequality}` and `\ref{sumequality}`). -/
theorem thetaPseudoDist_add_of_mem_seg (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    {x y z : DiskPt} (hx : x.1 ∈ P.carrier) (hy : y.1 ∈ P.carrier) (hz : z.1 ∈ 𝒞.seg x y) :
    P.thetaPseudoDist θ x z + P.thetaPseudoDist θ z y = P.thetaPseudoDist θ x y := by
  have hzP : z.1 ∈ P.carrier := P.isConvex.2 x y hx hy hz
  by_cases hxy : x = y
  · subst hxy
    rw [𝒞.seg_self] at hz
    have hzx : z = x := Subtype.ext (mem_singleton_iff.mp hz)
    subst hzx; simp
  · by_cases hθ_end : θ ∈ (𝒞.curveThrough hxy).endpoints
    · obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy
      obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy
      have hz_img : z.1 ∈ (𝒞.curveThrough hxy).image := by
        rw [𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents hxy) hs ht] at hz
        obtain ⟨u, _, hu⟩ := hz
        exact ⟨u, hu⟩
      have hproj_xz : 𝒞.projPt x θ = 𝒞.projPt z θ := by
        set c := 𝒞.curveThrough hxy
        rcases hθ_end with rfl | rfl
        · exact (𝒞.projPt_eq_of_represents (𝒞.curveThrough_represents hxy)
            (𝒞.left_mem_curveThrough hxy) c.endpoints_def).trans
            (𝒞.projPt_eq_of_represents (𝒞.curveThrough_represents hxy) hz_img c.endpoints_def).symm
        · have hend : c.endpoints = {c.endPt, c.startPt} := by
            rw [ProperDiskCurve.endpoints_def, pair_comm]
          exact (𝒞.projPt_eq_of_represents (𝒞.curveThrough_represents hxy)
            (𝒞.left_mem_curveThrough hxy) hend).trans
            (𝒞.projPt_eq_of_represents (𝒞.curveThrough_represents hxy) hz_img hend).symm
      have hproj_xy : 𝒞.projPt x θ = 𝒞.projPt y θ :=
        (projPt_eq_iff_eq_or_mem_endpoints 𝒞 θ x y).mpr (Or.inr ⟨hxy, hθ_end⟩)
      have h1 : P.thetaPseudoDist θ x z = 0 :=
        (P.thetaPseudoDist_eq_zero_iff θ hx hzP).mpr hproj_xz
      have h2 : P.thetaPseudoDist θ z y = 0 :=
        (P.thetaPseudoDist_eq_zero_iff θ hzP hy).mpr (hproj_xz.symm.trans hproj_xy)
      have h3 : P.thetaPseudoDist θ x y = 0 :=
        (P.thetaPseudoDist_eq_zero_iff θ hx hy).mpr hproj_xy
      linarith
    · have hproj_ne : 𝒞.projPt x θ ≠ 𝒞.projPt y θ := by
        intro heq
        rcases (projPt_eq_iff_eq_or_mem_endpoints 𝒞 θ x y).mp heq with rfl | ⟨_, hmem⟩
        · exact hxy rfl
        · exact hθ_end hmem
      have hbetween : ∀ {a b : DiskPt}, a.1 ∈ P.carrier → b.1 ∈ P.carrier →
          z.1 ∈ 𝒞.seg a b → cwArcLen θ (𝒞.projPt a θ) < cwArcLen θ (𝒞.projPt b θ) →
          𝒞.projPt z θ ∈ arcAvoiding (𝒞.projPt a θ) (𝒞.projPt b θ) θ := by
        intro a b _ _ hzab hlt
        set ha := (𝒞.projPt_ne_self a θ).symm
        set hb := (𝒞.projPt_ne_self b θ).symm
        set La := 𝒞.line ha
        set Lb := 𝒞.line hb
        have ha_ccw : a.1 ∈ La.ccwClosedSide ∩ Disk2D := by
          rw [ccwClosedSide_inter_disk_eq']
          exact Or.inr ((mem_diskTrace_line_iff_projPt_eq 𝒞 ha a).mpr rfl)
        have hb_ccw : b.1 ∈ La.ccwClosedSide ∩ Disk2D := by
          rw [ccwClosedSide_inter_disk_eq']
          exact Or.inl ((mem_ccwSide_line_iff_projPt_mem_openCwArc 𝒞 ha b).mpr
            ((mem_openCwArc_symm_iff' ha).mpr hlt))
        have hz_ccw : z.1 ∈ La.ccwClosedSide ∩ Disk2D :=
          (isConvex_ccwClosedSide_inter_disk 𝒞 (𝒞.line_represents ha)).2 a b ha_ccw hb_ccw hzab
        have hle_left : cwArcLen θ (𝒞.projPt a θ) ≤ cwArcLen θ (𝒞.projPt z θ) := by
          rcases ccwClosedSide_inter_disk_eq' La ▸ hz_ccw with hccw | htr
          · exact ((mem_openCwArc_symm_iff' ha).mp
              ((mem_ccwSide_line_iff_projPt_mem_openCwArc 𝒞 ha z).mp hccw)).le
          · rw [(mem_diskTrace_line_iff_projPt_eq 𝒞 ha z).mp htr]
        have ha_cw : a.1 ∈ Lb.cwClosedSide ∩ Disk2D := by
          rw [cwClosedSide_inter_disk_eq']
          exact Or.inl ((mem_cwSide_line_iff_projPt_mem_openCwArc 𝒞 hb a).mpr
            (mem_openCwArc_iff.mpr ⟨cwArcLen_pos_iff.mpr ha, hlt⟩))
        have hb_cw : b.1 ∈ Lb.cwClosedSide ∩ Disk2D := by
          rw [cwClosedSide_inter_disk_eq']
          exact Or.inr ((mem_diskTrace_line_iff_projPt_eq 𝒞 hb b).mpr rfl)
        have hz_cw : z.1 ∈ Lb.cwClosedSide ∩ Disk2D :=
          (isConvex_cwClosedSide_inter_disk 𝒞 (𝒞.line_represents hb)).2 a b ha_cw hb_cw hzab
        have hle_right : cwArcLen θ (𝒞.projPt z θ) ≤ cwArcLen θ (𝒞.projPt b θ) := by
          rcases cwClosedSide_inter_disk_eq' Lb ▸ hz_cw with hcw | htr
          · exact (mem_openCwArc_iff.mp
              ((mem_cwSide_line_iff_projPt_mem_openCwArc 𝒞 hb z).mp hcw)).2.le
          · rw [(mem_diskTrace_line_iff_projPt_eq 𝒞 hb z).mp htr]
        have hnotθ : θ ∉ cwArc (𝒞.projPt a θ) (𝒞.projPt b θ) := by
          rw [mem_cwArc_iff_cwArcLen_between' hlt.le, cwArcLen_self]
          rintro ⟨h1, _⟩
          linarith [cwArcLen_pos_iff.mpr ha]
        rw [arcAvoiding_def, ite_eq_right hnotθ]
        exact (mem_cwArc_iff_cwArcLen_between' hlt.le).mpr ⟨hle_left, hle_right⟩
      obtain ⟨hx_arc, hθ_not⟩ := P.projPt_mem_openCwArc_supports θ hx
      obtain ⟨hy_arc, _⟩ := P.projPt_mem_openCwArc_supports θ hy
      obtain ⟨hz_arc, _⟩ := P.projPt_mem_openCwArc_supports θ hzP
      rcases lt_or_gt_of_ne (fun heq ↦ hproj_ne (cwArcLen_inj_right' heq)) with hlt | hgt
      · exact arcCrossRatioDist_add_of_mem_arcAvoiding hx_arc hy_arc hz_arc hθ_not
          (hbetween hx hy hz hlt)
      · rw [P.thetaPseudoDist_symm θ x z, P.thetaPseudoDist_symm θ z y,
          P.thetaPseudoDist_symm θ x y, add_comm]
        exact arcCrossRatioDist_add_of_mem_arcAvoiding hy_arc hx_arc hz_arc hθ_not
          (hbetween hy hx (𝒞.seg_symm x y ▸ hz) hgt)

/-- Joint continuity of $(\theta, x, y) \mapsto d_\theta(x, y)$ on
$\partial\mathbb{D}^2 \times P \times P$. -/
theorem continuous_thetaPseudoDist (P : ConvexPolygonInDisk 𝒞) :
    Continuous (fun p : CirclePt × ↥P.carrier × ↥P.carrier ↦
      P.thetaPseudoDist p.1 ⟨p.2.1.1, P.subset_disk p.2.1.2⟩
        ⟨p.2.2.1, P.subset_disk p.2.2.2⟩) := by
  let toDisk : ↥P.carrier → DiskPt := fun x ↦ ⟨x.1, P.subset_disk x.2⟩
  have htoDisk : Continuous toDisk := continuous_subtype_val.subtype_mk _
  let F : CirclePt × ↥P.carrier × ↥P.carrier →
      CirclePt × CirclePt × CirclePt × CirclePt × CirclePt := fun p ↦
    (p.1, P.supportLeft p.1, P.supportRight p.1,
      𝒞.projPt (toDisk p.2.1) p.1, 𝒞.projPt (toDisk p.2.2) p.1)
  have hproj1 : Continuous (fun p : CirclePt × ↥P.carrier × ↥P.carrier ↦
      𝒞.projPt (toDisk p.2.1) p.1) :=
    ((continuous_projMap 𝒞).comp
      ((htoDisk.comp (continuous_fst.comp continuous_snd)).prodMk continuous_fst)).congr
      (fun p ↦ projMap_apply 𝒞 (toDisk p.2.1, p.1))
  have hproj2 : Continuous (fun p : CirclePt × ↥P.carrier × ↥P.carrier ↦
      𝒞.projPt (toDisk p.2.2) p.1) :=
    ((continuous_projMap 𝒞).comp
      ((htoDisk.comp (continuous_snd.comp continuous_snd)).prodMk continuous_fst)).congr
      (fun p ↦ projMap_apply 𝒞 (toDisk p.2.2, p.1))
  have hF_cont : Continuous F :=
    continuous_fst.prodMk
      ((P.continuous_supportLeft.comp continuous_fst).prodMk
        ((P.continuous_supportRight.comp continuous_fst).prodMk (hproj1.prodMk hproj2)))
  rw [continuous_iff_continuousAt]
  rintro ⟨θ, x, y⟩
  obtain ⟨hx_arc, hθ_not⟩ := P.projPt_mem_openCwArc_supports θ (x := toDisk x) x.2
  obtain ⟨hy_arc, _⟩ := P.projPt_mem_openCwArc_supports θ (x := toDisk y) y.2
  have hc : ContinuousAt
      (fun p : CirclePt × ↥P.carrier × ↥P.carrier ↦
        arcCrossRatioDist (F p).1 (F p).2.1 (F p).2.2.1 (F p).2.2.2.1 (F p).2.2.2.2)
      (θ, x, y) :=
    ContinuousAt.comp
      (g := fun q : CirclePt × CirclePt × CirclePt × CirclePt × CirclePt ↦
        arcCrossRatioDist q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (f := F) (continuousAt_arcCrossRatioDist hx_arc hy_arc hθ_not) hF_cont.continuousAt
  refine hc.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  exact (P.thetaPseudoDist_def p.1 (toDisk p.2.1) (toDisk p.2.2)).symm

/-- If $v$ lies on the $i$-th side segment $[v_i, v_{i+1}]$ of $\partial P$ and $\theta$ is an
endpoint of the supporting side line $\sigma_i$, then $d_\theta(x, y_n) \to +\infty$ along any
filter of points $y_n \in P$ converging in $\mathbb{C}$ to $v$. -/
theorem tendsto_thetaPseudoDist_atTop_of_tendsto_sideSeg {ι : Type*} {l : Filter ι}
    (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) {θ : CirclePt}
    (hθ : θ ∈ (P.sideLine i).endpoints) {x : DiskPt} (hx : x.1 ∈ P.carrier)
    {v : DiskPt} (hv : v.1 ∈ P.sideSeg i)
    {y : ι → DiskPt} (hyP : ∀ n, (y n).1 ∈ P.carrier)
    (hy : Tendsto (fun n ↦ (y n).1) l (𝓝 v.1)) :
    Tendsto (fun n ↦ P.thetaPseudoDist θ x (y n)) l atTop := by
  set L := P.sideLine i
  have hother : ∃ ζ : CirclePt, L.endpoints = {θ, ζ} := by
    rcases hθ with rfl | rfl
    · exact ⟨L.endPt, L.endpoints_def⟩
    · exact ⟨L.startPt, by rw [ProperDiskCurve.endpoints_def, pair_comm]⟩
  obtain ⟨ζ, hζ_end⟩ := hother
  have hζ_sup : ζ = P.supportRight θ ∨ ζ = P.supportLeft θ :=
    P.sideLine_other_endpoint_eq_support i hζ_end
  have hv_img : v.1 ∈ L.image := by
    obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough (P.verts_ne_next i)
    obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough (P.verts_ne_next i)
    have hv_seg : v.1 ∈ 𝒞.seg (P.verts i) (P.verts ⟨(i.val + 1) % P.numSides,
        Nat.mod_lt _ (by have := P.three_le; omega)⟩) := by
      rwa [P.sideSeg_def, P.nextIdx_def] at hv
    have hseg_eq := 𝒞.seg_eq_subsegment_of_represents
      (𝒞.curveThrough_represents (P.verts_ne_next i)) hs ht
    rw [hseg_eq] at hv_seg
    obtain ⟨u, _, hu⟩ := hv_seg
    exact ⟨u, by simpa only [L, P.sideLine_def i] using hu⟩
  have hv_proj : 𝒞.projPt v θ = ζ :=
    𝒞.projPt_eq_of_represents (P.sideLine_represents i) hv_img hζ_end
  have hy_disk : Tendsto y l (𝓝 v) := tendsto_subtype_rng.mpr hy
  have hy_proj : Tendsto (fun n ↦ 𝒞.projPt (y n) θ) l (𝓝 ζ) := by
    rw [← hv_proj]
    have hpf : ContinuousAt (fun z : DiskPt ↦ 𝒞.projPt z θ) v :=
      ((continuous_projFrom 𝒞 θ).continuousAt (x := v)).congr
        (Filter.Eventually.of_forall fun z ↦ projFrom_apply 𝒞 θ z)
    exact hpf.tendsto.comp hy_disk
  obtain ⟨hx_arc, hθ_not⟩ := P.projPt_mem_openCwArc_supports θ hx
  exact tendsto_arcCrossRatioDist_atTop_of_tendsto_endpoint hx_arc hθ_not
    (fun n ↦ (P.projPt_mem_openCwArc_supports θ (hyP n)).1) hζ_sup hy_proj

end ConvexPolygonInDisk

/-! ### 3. Weighted Boundary Sets (Definition `\ref{defd}`) -/

/-- A countable dense subset $\Theta = \{\theta_i \mid i \in \mathbb{N}\} \subset
\partial\mathbb{D}^2$ containing the endpoints of every side line of $P$, equipped with positive
summable weights $w_i > 0$ (Definition `\ref{defd}` of `arXiv:2311.05968`). -/
structure WeightedBoundarySet {𝒞 : CurveSystem} (P : ConvexPolygonInDisk 𝒞) where
  /-- Enumeration of the dense boundary subset $\Theta$. -/
  theta : ℕ → CirclePt
  /-- Density of $\Theta$ in $\partial\mathbb{D}^2$. -/
  dense_range : DenseRange theta
  /-- Both endpoints of every side line $\sigma_i$ lie in $\Theta$. -/
  side_endpoints_mem : ∀ i : Fin P.numSides,
    (P.sideLine i).startPt ∈ Set.range theta ∧ (P.sideLine i).endPt ∈ Set.range theta
  /-- Positive weights $w_i$. -/
  weight : ℕ → ℝ
  /-- Strict positivity of every weight. -/
  weight_pos : ∀ i : ℕ, 0 < weight i
  /-- Convergence of $\sum_{i=0}^\infty w_i$. -/
  summable_weight : Summable weight

/-- Every convex polygon $P \subset \mathbb{D}^2$ admits a `WeightedBoundarySet`. -/
theorem nonempty_weightedBoundarySet {𝒞 : CurveSystem} (P : ConvexPolygonInDisk 𝒞) :
    Nonempty (WeightedBoundarySet P) := by
  have : Nonempty CirclePt := ⟨⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩⟩
  obtain ⟨d₀, hd₀⟩ := TopologicalSpace.exists_dense_seq CirclePt
  let m := P.numSides
  let theta : ℕ → CirclePt := fun k ↦
    if hk₁ : k < m then (P.sideLine ⟨k, hk₁⟩).startPt
    else if hk₂ : k < 2 * m then (P.sideLine ⟨k - m, by omega⟩).endPt
    else d₀ (k - 2 * m)
  have hdense : DenseRange theta := by
    refine hd₀.mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨k + 2 * m, ?_⟩
    simp only [theta, show ¬ k + 2 * m < m by omega, show ¬ k + 2 * m < 2 * m by omega,
      ↓reduceDIte, Nat.add_sub_cancel]
  have hside : ∀ i : Fin P.numSides,
      (P.sideLine i).startPt ∈ Set.range theta ∧ (P.sideLine i).endPt ∈ Set.range theta := by
    intro i
    have hi : i.1 < m := i.2
    refine ⟨⟨i.1, ?_⟩, ⟨i.1 + m, ?_⟩⟩
    · simp only [theta, hi, ↓reduceDIte]
    · simp only [theta, show ¬ i.1 + m < m by omega, show i.1 + m < 2 * m by omega,
        ↓reduceDIte, Nat.add_sub_cancel]
  exact ⟨{
    theta := theta
    dense_range := hdense
    side_endpoints_mem := hside
    weight := fun i ↦ (1 / 2 : ℝ) ^ i
    weight_pos := fun i ↦ by positivity
    summable_weight := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  }⟩

/-! ### 4. The Metric Space $(P, d)$ and Topological Equivalence -/

/-- A point of the open convex polygon $P \subset \mathbb{D}^2$, equipped with the weighted
cross-ratio metric determined by `W : WeightedBoundarySet P`. -/
@[ext]
structure PolyPoint {𝒞 : CurveSystem} (P : ConvexPolygonInDisk 𝒞) (W : WeightedBoundarySet P) where
  /-- The underlying point in $\mathbb{C}$. -/
  val : ℂ
  /-- Membership in the open polygon interior $P$. -/
  mem : val ∈ P.carrier

namespace PolyPoint

variable {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞} {W : WeightedBoundarySet P}

/-- View a `PolyPoint` as a point of the open unit disk `DiskPt`. -/
def toDiskPt (x : PolyPoint P W) : DiskPt := ⟨x.val, P.subset_disk x.mem⟩

@[simp]
theorem toDiskPt_val (x : PolyPoint P W) : x.toDiskPt.1 = x.val := by rfl

/-- View a `PolyPoint` as a point of the Euclidean subspace `↥P.carrier`. -/
def toCarrier (x : PolyPoint P W) : ↥P.carrier := ⟨x.val, x.mem⟩

@[simp]
theorem toCarrier_val (x : PolyPoint P W) : x.toCarrier.1 = x.val := by rfl

end PolyPoint

/-- The weighted cross-ratio metric $d(x, y) = \sum_{i=0}^\infty w_i d_{\theta_i}(x, y)$ on $P$
(Definition `\ref{defd}` of `arXiv:2311.05968`). -/
noncomputable def polyDist {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} (x y : PolyPoint P W) : ℝ :=
  ∑' i : ℕ, W.weight i * P.thetaPseudoDist (W.theta i) x.toDiskPt y.toDiskPt

theorem polyDist_def {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} (x y : PolyPoint P W) :
    polyDist x y =
      ∑' i : ℕ, W.weight i * P.thetaPseudoDist (W.theta i) x.toDiskPt y.toDiskPt := by
  rfl

private lemma compactSpace_circlePt' : CompactSpace CirclePt :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)

/-- Summability of the weighted series defining `polyDist` (Definition `\ref{defd}`). -/
theorem summable_polyDistTerm {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} (x y : PolyPoint P W) :
    Summable (fun i : ℕ ↦ W.weight i * P.thetaPseudoDist (W.theta i) x.toDiskPt y.toDiskPt) := by
  have : CompactSpace CirclePt := compactSpace_circlePt'
  have hcont : Continuous (fun θ : CirclePt ↦ P.thetaPseudoDist θ x.toDiskPt y.toDiskPt) :=
    Continuous.comp
      (g := fun p : CirclePt × ↥P.carrier × ↥P.carrier ↦
        P.thetaPseudoDist p.1 ⟨p.2.1.1, P.subset_disk p.2.1.2⟩ ⟨p.2.2.1, P.subset_disk p.2.2.2⟩)
      (f := fun θ : CirclePt ↦ (θ, x.toCarrier, y.toCarrier))
      P.continuous_thetaPseudoDist
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (W.weight_pos i).le (P.thetaPseudoDist_nonneg _ _ _))
    (fun i ↦ ?_) (W.summable_weight.mul_right M)
  have hle : P.thetaPseudoDist (W.theta i) x.toDiskPt y.toDiskPt ≤ M := by
    have h1 := hM (W.theta i) (mem_univ _)
    rwa [Real.norm_of_nonneg (P.thetaPseudoDist_nonneg _ _ _)] at h1
  exact mul_le_mul_of_nonneg_left hle (W.weight_pos i).le

/-- Each weighted directional pseudometric term is bounded above by `polyDist`. -/
theorem weight_mul_thetaPseudoDist_le_polyDist {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} (i : ℕ) (x y : PolyPoint P W) :
    W.weight i * P.thetaPseudoDist (W.theta i) x.toDiskPt y.toDiskPt ≤ polyDist x y := by
  rw [polyDist_def]
  exact (summable_polyDistTerm x y).le_tsum i fun j _ ↦
    mul_nonneg (W.weight_pos j).le (P.thetaPseudoDist_nonneg _ _ _)

private lemma polyDist_self {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} (x : PolyPoint P W) : polyDist x x = 0 := by
  simp [polyDist_def]

private lemma polyDist_symm {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} (x y : PolyPoint P W) : polyDist x y = polyDist y x := by
  simp only [polyDist_def, ConvexPolygonInDisk.thetaPseudoDist_symm]

private lemma polyDist_triangle {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} (x z y : PolyPoint P W) :
    polyDist x y ≤ polyDist x z + polyDist z y := by
  rw [polyDist_def, polyDist_def, polyDist_def,
    ← (summable_polyDistTerm x z).tsum_add (summable_polyDistTerm z y)]
  refine (summable_polyDistTerm x y).tsum_le_tsum (fun i ↦ ?_)
    ((summable_polyDistTerm x z).add (summable_polyDistTerm z y))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (P.thetaPseudoDist_triangle _ _ _ _) (W.weight_pos i).le

private lemma eq_of_polyDist_eq_zero {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} {x y : PolyPoint P W} (h : polyDist x y = 0) : x = y := by
  by_contra hxy
  have hxy' : x.toDiskPt ≠ y.toDiskPt := fun e ↦ hxy (PolyPoint.ext (congrArg Subtype.val e))
  set c := 𝒞.curveThrough hxy'
  have hopen : IsOpen (c.endpointsᶜ : Set CirclePt) := by
    rw [ProperDiskCurve.endpoints_def]
    exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
  have hne : (c.endpointsᶜ : Set CirclePt).Nonempty := by
    obtain ⟨θ, hθ⟩ := exists_mem_openCwArc c.startPt_ne_endPt
    exact ⟨θ, fun hmem ↦ by
      rcases hmem with rfl | rfl
      · exact openCwArc.ne_left hθ rfl
      · exact openCwArc.ne_right hθ rfl⟩
  obtain ⟨k, hk⟩ := W.dense_range.exists_mem_open hopen hne
  have hpos : 0 < P.thetaPseudoDist (W.theta k) x.toDiskPt y.toDiskPt :=
    P.thetaPseudoDist_pos_of_ne_of_not_endpoint (W.theta k) x.mem y.mem hxy' hk
  have hle := weight_mul_thetaPseudoDist_le_polyDist k x y
  linarith [mul_pos (W.weight_pos k) hpos]

/-- Proposition `\ref{6one}` of `arXiv:2311.05968`: $(P, d)$ is a metric space. -/
noncomputable instance instMetricSpacePolyPoint {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} : MetricSpace (PolyPoint P W) where
  dist := polyDist
  dist_self x := by exact polyDist_self x
  dist_comm x y := by exact polyDist_symm x y
  dist_triangle x z y := by exact polyDist_triangle x z y
  eq_of_dist_eq_zero h := by exact eq_of_polyDist_eq_zero h

/-- The metric distance on `PolyPoint` coincides definitionally with `polyDist`. -/
@[simp]
theorem dist_polyPoint_eq {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} (x y : PolyPoint P W) : dist x y = polyDist x y := by
  rfl

private lemma continuous_mk_polyPoint {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} :
    Continuous (fun z : ↥P.carrier ↦ (⟨z.1, z.2⟩ : PolyPoint P W)) := by
  have : CompactSpace CirclePt := compactSpace_circlePt'
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set S := ∑' i : ℕ, W.weight i
  have hS_pos : 0 < S := lt_of_lt_of_le (W.weight_pos 0)
    (W.summable_weight.le_tsum 0 fun j _ ↦ (W.weight_pos j).le)
  set ε' := ε / (2 * S)
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  let F : CirclePt × ↥P.carrier → ℝ := fun p ↦
    P.thetaPseudoDist p.1 ⟨z₀.1, P.subset_disk z₀.2⟩ ⟨p.2.1, P.subset_disk p.2.2⟩
  have hF_cont : Continuous F :=
    Continuous.comp
      (g := fun q : CirclePt × ↥P.carrier × ↥P.carrier ↦
        P.thetaPseudoDist q.1 ⟨q.2.1.1, P.subset_disk q.2.1.2⟩ ⟨q.2.2.1, P.subset_disk q.2.2.2⟩)
      (f := fun p : CirclePt × ↥P.carrier ↦ (p.1, z₀, p.2))
      P.continuous_thetaPseudoDist
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hopen : IsOpen (F ⁻¹' Iio ε') := isOpen_Iio.preimage hF_cont
  have hsub : (univ : Set CirclePt) ×ˢ ({z₀} : Set ↥P.carrier) ⊆ F ⁻¹' Iio ε' := by
    rintro ⟨θ, z⟩ ⟨_, rfl⟩
    simpa [F] using hε'_pos
  obtain ⟨U, V, _, hVopen, hUsub, hz₀V, htube⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVopen z₀ (hz₀V rfl)
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hzV : z ∈ V := hball hz
  have hterm : ∀ i : ℕ,
      W.weight i * P.thetaPseudoDist (W.theta i)
        ⟨z₀.1, P.subset_disk z₀.2⟩ ⟨z.1, P.subset_disk z.2⟩ ≤ W.weight i * ε' := by
    intro i
    have hlt : F (W.theta i, z) < ε' :=
      htube (Set.mk_mem_prod (hUsub (mem_univ (W.theta i))) hzV)
    exact mul_le_mul_of_nonneg_left hlt.le (W.weight_pos i).le
  rw [dist_comm, dist_polyPoint_eq, polyDist_def]
  calc ∑' i : ℕ, W.weight i * P.thetaPseudoDist (W.theta i)
        ⟨z₀.1, P.subset_disk z₀.2⟩ ⟨z.1, P.subset_disk z.2⟩
      ≤ ∑' i : ℕ, W.weight i * ε' :=
        (summable_polyDistTerm (⟨z₀.1, z₀.2⟩ : PolyPoint P W) ⟨z.1, z.2⟩).tsum_le_tsum
          hterm (W.summable_weight.mul_right ε')
    _ = S * ε' := tsum_mul_right
    _ = ε / 2 := by dsimp only [ε']; field_simp [hS_pos.ne']
    _ < ε := by linarith

private lemma continuous_polyPoint_val {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞}
    {W : WeightedBoundarySet P} :
    Continuous (fun x : PolyPoint P W ↦ x.val) := by
  rw [continuous_iff_seqContinuous]
  intro z z₀ hz
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  have hex : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ε₀ ≤ dist (z m).val z₀.val := hfreq
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
    (fun _ prev ↦ Classical.choose (hex (prev + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (φ n + 1))).1
  have hφ_dist : ∀ n : ℕ, ε₀ ≤ dist (z (φ n)).val z₀.val := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k => exact (Classical.choose_spec (hex (φ k + 1))).2
  obtain ⟨z', hz'_cl, ψ, hψ_strict, hz'_tend⟩ :=
    P.isCompact_closure.tendsto_subseq (fun n ↦ subset_closure (z (φ n)).mem)
  have hsub_tend_metric : Tendsto (fun n ↦ z (φ (ψ n))) atTop (𝓝 z₀) :=
    hz.comp (hφ_strict.comp hψ_strict).tendsto_atTop
  have hdist0 : Tendsto (fun n ↦ dist z₀ (z (φ (ψ n)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hsub_tend_metric ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsub_tend_metric ε hε
    exact ⟨N, fun n hn ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
      exact hN n hn⟩
  have hz'_ne : z' ≠ z₀.val := by
    intro heq
    have hle : ε₀ ≤ dist z' z₀.val :=
      ge_of_tendsto (hz'_tend.dist tendsto_const_nhds)
        (Filter.Eventually.of_forall fun n ↦ hφ_dist (ψ n))
    rw [heq, dist_self] at hle
    linarith
  have hcl_eq : closure P.carrier = P.carrier ∪ frontier P.carrier := by
    rw [closure_eq_interior_union_frontier, P.isOpen.interior_eq]
  rcases hcl_eq ▸ hz'_cl with hz'P | hz'fr
  · let z'Pt : PolyPoint P W := ⟨z', hz'P⟩
    have hne' : z₀.toDiskPt ≠ z'Pt.toDiskPt := fun e ↦
      hz'_ne (congrArg Subtype.val e).symm
    set c := 𝒞.curveThrough hne'
    have hopen : IsOpen (c.endpointsᶜ : Set CirclePt) := by
      rw [ProperDiskCurve.endpoints_def]
      exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
    have hne_c : (c.endpointsᶜ : Set CirclePt).Nonempty := by
      obtain ⟨θ, hθ⟩ := exists_mem_openCwArc c.startPt_ne_endPt
      exact ⟨θ, fun hmem ↦ by
        rcases hmem with rfl | rfl
        · exact openCwArc.ne_left hθ rfl
        · exact openCwArc.ne_right hθ rfl⟩
    obtain ⟨k, hk⟩ := W.dense_range.exists_mem_open hopen hne_c
    have hpos : 0 < P.thetaPseudoDist (W.theta k) z₀.toDiskPt z'Pt.toDiskPt :=
      P.thetaPseudoDist_pos_of_ne_of_not_endpoint (W.theta k) z₀.mem z'Pt.mem hne' hk
    have hcont_k : Continuous (fun w : ↥P.carrier ↦
        P.thetaPseudoDist (W.theta k) ⟨z₀.toCarrier.1, P.subset_disk z₀.toCarrier.2⟩
          ⟨w.1, P.subset_disk w.2⟩) :=
      Continuous.comp
        (g := fun q : CirclePt × ↥P.carrier × ↥P.carrier ↦
          P.thetaPseudoDist q.1 ⟨q.2.1.1, P.subset_disk q.2.1.2⟩ ⟨q.2.2.1, P.subset_disk q.2.2.2⟩)
        (f := fun w : ↥P.carrier ↦ (W.theta k, z₀.toCarrier, w))
        P.continuous_thetaPseudoDist
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have ht_sub : Tendsto (fun n ↦ (z (φ (ψ n))).toCarrier) atTop (𝓝 z'Pt.toCarrier) :=
      tendsto_subtype_rng.mpr hz'_tend
    have ht_gk : Tendsto (fun n ↦
        P.thetaPseudoDist (W.theta k) ⟨z₀.toCarrier.1, P.subset_disk z₀.toCarrier.2⟩
          ⟨(z (φ (ψ n))).toCarrier.1, P.subset_disk (z (φ (ψ n))).toCarrier.2⟩)
        atTop (𝓝 (P.thetaPseudoDist (W.theta k) ⟨z₀.toCarrier.1, P.subset_disk z₀.toCarrier.2⟩
          ⟨z'Pt.toCarrier.1, P.subset_disk z'Pt.toCarrier.2⟩)) :=
      (hcont_k.continuousAt (x := z'Pt.toCarrier)).tendsto.comp ht_sub
    have hgk_eq : ∀ w : PolyPoint P W,
        P.thetaPseudoDist (W.theta k) ⟨z₀.toCarrier.1, P.subset_disk z₀.toCarrier.2⟩
          ⟨w.toCarrier.1, P.subset_disk w.toCarrier.2⟩ =
        P.thetaPseudoDist (W.theta k) z₀.toDiskPt w.toDiskPt := fun _ ↦ rfl
    have ht_pos : Tendsto (fun n ↦
        W.weight k * P.thetaPseudoDist (W.theta k) z₀.toDiskPt (z (φ (ψ n))).toDiskPt)
        atTop (𝓝 (W.weight k * P.thetaPseudoDist (W.theta k) z₀.toDiskPt z'Pt.toDiskPt)) := by
      simpa only [hgk_eq] using tendsto_const_nhds.mul ht_gk
    have hle_zero : W.weight k * P.thetaPseudoDist (W.theta k) z₀.toDiskPt z'Pt.toDiskPt ≤ 0 :=
      le_of_tendsto_of_tendsto ht_pos hdist0
        (Filter.Eventually.of_forall fun n ↦
          weight_mul_thetaPseudoDist_le_polyDist k z₀ (z (φ (ψ n))))
    linarith [mul_pos (W.weight_pos k) hpos]
  · rw [P.frontier_eq, mem_iUnion] at hz'fr
    obtain ⟨i, hi⟩ := hz'fr
    obtain ⟨k, hk⟩ := (W.side_endpoints_mem i).1
    let v : DiskPt := ⟨z', P.closure_subset_disk hz'_cl⟩
    have hv_side : v.1 ∈ P.sideSeg i := by
      rw [P.sideSeg_def, P.nextIdx_def]; exact hi
    have htop : Tendsto (fun n ↦
        P.thetaPseudoDist (W.theta k) z₀.toDiskPt (z (φ (ψ n))).toDiskPt) atTop atTop := by
      rw [hk]
      exact P.tendsto_thetaPseudoDist_atTop_of_tendsto_sideSeg i
        (P.sideLine i).startPt_mem_endpoints z₀.mem (v := v) hv_side
        (fun n ↦ (z (φ (ψ n))).mem) hz'_tend
    have hdist_top : Tendsto (fun n ↦ dist z₀ (z (φ (ψ n)))) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ weight_mul_thetaPseudoDist_le_polyDist k z₀ (z (φ (ψ n))))
        (Filter.Tendsto.const_mul_atTop (W.weight_pos k) htop)
    have hgt1 : ∀ᶠ n in atTop, (1 : ℝ) ≤ dist z₀ (z (φ (ψ n))) := hdist_top.eventually_ge_atTop 1
    have hlt1 : ∀ᶠ n in atTop, dist z₀ (z (φ (ψ n))) < 1 :=
      (Metric.tendsto_nhds.mp hdist0 1 zero_lt_one).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn; exact hn
    obtain ⟨n, h1, h2⟩ := (hgt1.and hlt1).exists
    linarith

/-- Proposition `\ref{equivTOP}` of `arXiv:2311.05968`: the metric topology on $(P, d)$ is
homeomorphic to the Euclidean subspace topology on $P \subset \mathbb{C}$. -/
noncomputable def polyPointHomeomorph {𝒞 : CurveSystem} (P : ConvexPolygonInDisk 𝒞)
    (W : WeightedBoundarySet P) : PolyPoint P W ≃ₜ ↥P.carrier where
  toFun x := x.toCarrier
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_polyPoint_val.subtype_mk _
  continuous_invFun := continuous_mk_polyPoint

@[simp]
theorem polyPointHomeomorph_apply {𝒞 : CurveSystem} (P : ConvexPolygonInDisk 𝒞)
    (W : WeightedBoundarySet P) (x : PolyPoint P W) :
    polyPointHomeomorph P W x = x.toCarrier := by rfl

@[simp]
theorem polyPointHomeomorph_symm_apply {𝒞 : CurveSystem} (P : ConvexPolygonInDisk 𝒞)
    (W : WeightedBoundarySet P) (z : ↥P.carrier) :
    (polyPointHomeomorph P W).symm z = ⟨z.1, z.2⟩ := by rfl

end Papers.arxiv_2311_05968
