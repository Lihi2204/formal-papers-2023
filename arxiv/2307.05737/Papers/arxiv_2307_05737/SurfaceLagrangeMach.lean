module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios N. Zachos, "D'Alembert-Lagrange
   principle for point masses yields a system of weighted balancing unit vectors in the three
   dimensional Euclidean Space", arXiv:2307.05737 (v1), https://arxiv.org/abs/2307.05737v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import Papers.arxiv_2307_05737.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Sphere.Connected

import PaperLib.Geometry.Riemannian.BonnetMyers
import PaperLib.Geometry.Riemannian.HessianComparison
import PaperLib.Geometry.Riemannian.SpaceForm
import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Papers.arxiv_2307_05737.PlanarLagrangeMach
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.RadialLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

/-!
# D'Alembert-Lagrange Balancing Principle on Smooth Surfaces and Riemannian Manifolds

This module formalizes Theorem 2 of `arXiv:2307.05737v1`
for Lagrange-Mach's mechanical construction of pulleys on a smooth surface `M` isometrically
embedded in `ℝ³ := EuclideanSpace ℝ (Fin 3)`, as well as its natural generalization to smooth
boundaryless Riemannian manifolds.

## Main declarations

* `mgradient_dist_right_eq_neg_unit_riemannianLog`: on overlapping normal balls around `p` and
  `q ≠ p` (without requiring completeness), the Riemannian gradient of `x ↦ dist x q` at `p` is
  `-(‖v‖⁻¹ • v)` where `v = riemannianLog I M p (Metric.ball 0 r₀) q`.
* `isNormalDomain_ball_of_le_injectivityRadiusAt`, `exists_normalDomain_pair_of_ball_half_inj`:
  complete-manifold injectivity-radius bridges producing normal balls containing all pairs inside
  a ball of radius `R` with `2 * R ≤ I_rad ≤ injectivityRadius I M`.
* `surfacePulleyPotential`, `IsSurfaceDALEquilibrium`, `mgradient_surfacePulleyPotential`,
  `isSurfaceDALEquilibrium_iff_isDALEquilibrium_tangentSpace`: intrinsic pulley potential
  `x ↦ ∑ i ∈ s, b i * dist x (A i)`, virtual-work equilibrium on `T_{A₀} M`, gradient formula,
  and exact reduction to Euclidean virtual-work equilibrium in `TangentSpace I A₀` via `exp_{A₀}⁻¹`.
* `dalembertLagrangeMach_manifold`,
  `isSurfaceDALEquilibrium_iff_sum_smul_unit_riemannianLog_eq_zero`,
  `dalembertLagrangeMach_surface`: Theorem 2 on general smooth Riemannian manifolds and on smooth
  2-dimensional surfaces isometrically embedded in `ℝ³`.
* `injectivityRadius_sphere_two`, `sphere_two_dalembertLagrangeMach_witness`: concrete non-vacuity
  witness on the round unit 2-sphere `S² ⊂ ℝ³` with 3 symmetric anchor points at colatitude `π / 6`.
* `sphere_two_inj_ball_counterexample`: concrete counterexample on `S² ⊂ ℝ³` demonstrating that
  the paper's disk bound `R = I = inj(M)` (`main.tex:194-195`) fails to guarantee uniqueness of
  minimizing geodesics or membership in the normal ball at `A₀`.

## Source correspondence

* `main.tex` (`arXiv:2307.05737v1`), Section 2 (lines 191–210),
  Theorem 2 (`\label{DalembertLagrangeMachM}`, equation `\label{sumweightedunitvectorssurface}`).

## Formalization Notes

* `main.tex:194–195` assumes `D ⊆ B(X, I)` with `R = I = inj(M)` and claims every geodesic arc
  between points of `D` is a unique shortest segment. On `S² ⊂ ℝ³`, `inj(S²) = π`, and
  `A₀ = (1, 0, 0)`, `A₁ = (-1, 0, 0)` both lie in `B((0, 0, 1), π)` at distance `π / 2 < π`, yet
  `dist A₀ A₁ = π`, `A₁ ∉ exp_{A₀}(B(0, π))`, and two distinct minimizing geodesics join `A₀`
  to `A₁` (`sphere_two_inj_ball_counterexample`). Tightening to `2 * R ≤ I ≤ inj(M)` (or directly
  requiring normal balls) restores the theorem (`dalembertLagrangeMach_surface`).
* `main.tex:202` writes `exp_{A₀}^{-1}(A₀, Aᵢ)` for the single-argument logarithm
  `exp_{A₀}^{-1}(Aᵢ) = riemannianLog I M A₀ (Metric.ball 0 r₀) (A i)`.
-/

public section

noncomputable section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology
open TauCeti TauCeti.Manifold

namespace Papers.arxiv_2307_05737

namespace TauCeti
export PaperLib.Geometry.Riemannian (IsIsometricEmbedding)
end TauCeti

/-! ### 1. Riemannian Distance Gradient Symmetry on Normal Balls -/

section DistanceGradientSymmetry

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Away from `q`, the function `x ↦ dist x q` is `C^∞` at every point `p` inside a normal ball
around `q`. -/
theorem contMDiffAt_dist_right_of_mem_ball_ne {p q : M} {r_q : ℝ}
    (hUq : IsNormalDomain I M q (Metric.ball 0 r_q))
    (hp : p ∈ Metric.ball q r_q) (hqp : q ≠ p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ dist x q) p := by
  have hfun : (fun x : M ↦ dist x q) = dist q := funext fun x ↦ dist_comm x q
  rw [hfun]
  exact contMDiffAt_dist_of_mem_ball_ne hUq hp hqp.symm

/-- **Riemannian distance gradient symmetry bridge (without completeness).**
If `q ≠ p` lies in a normal ball `Metric.ball p r₀` around `p` and `p` lies in a normal ball
`Metric.ball q r_q` around `q`, then the Riemannian gradient of `x ↦ dist x q` at `p` equals
the negated unit Riemannian logarithm `-(‖v‖⁻¹ • v)` where
`v = riemannianLog I M p (Metric.ball 0 r₀) q`. -/
theorem mgradient_dist_right_eq_neg_unit_riemannianLog {p q : M} {r₀ r_q : ℝ}
    (hU₀ : IsNormalDomain I M p (Metric.ball 0 r₀)) (hq : q ∈ Metric.ball p r₀) (hqp : q ≠ p)
    (hUq : IsNormalDomain I M q (Metric.ball 0 r_q)) (hp : p ∈ Metric.ball q r_q) :
    mgradient I (fun x ↦ dist x q) p =
      -(‖riemannianLog I M p (Metric.ball 0 r₀) q‖⁻¹ •
        riemannianLog I M p (Metric.ball 0 r₀) q) := by
  have hfun : (fun x : M ↦ dist x q) = dist q := funext fun x ↦ dist_comm x q
  rw [hfun]
  let L : ℝ := dist p q
  have hL : 0 < L := dist_pos.mpr hqp.symm
  let v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r₀) q
  have hq_img : q ∈ riemannianExp I M p '' Metric.ball 0 r₀ :=
    mem_image_riemannianExp_ball_of_mem_ball hU₀ hq
  have hv_mem : v ∈ Metric.ball (0 : TangentSpace I p) r₀ := riemannianLog_mem hq_img
  have hv_norm : ‖v‖ = L := norm_riemannianLog_eq_dist hU₀ hq
  have hexp_v : riemannianExp I M p v = q := riemannianExp_riemannianLog hq_img
  let w : TangentSpace I q := riemannianLog I M q (Metric.ball 0 r_q) p
  have hp_img : p ∈ riemannianExp I M q '' Metric.ball 0 r_q :=
    mem_image_riemannianExp_ball_of_mem_ball hUq hp
  have hw_mem : w ∈ Metric.ball (0 : TangentSpace I q) r_q := riemannianLog_mem hp_img
  have hw_norm : ‖w‖ = L := by rw [norm_riemannianLog_eq_dist hUq hp, dist_comm]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    exact hL.ne hw_norm
  have hexp_w : riemannianExp I M q w = p := riemannianExp_riemannianLog hp_img
  -- Forward and reversed radial geodesic segments between `p` and `q`.
  let α : ℝ → M := fun u ↦ riemannianExp I M p (u • v)
  let γ : ℝ → M := fun s ↦ riemannianExp I M p ((1 - s) • v)
  let γ₂ : ℝ → M := fun s ↦ riemannianExp I M q (s • w)
  have hα_eq : α = maximalGeodesic I M p v := funext fun u ↦ riemannianExp_smul p v u
  have hα_geo : IsGeodesicCurveOn I α (Icc 0 1) := by
    rw [hα_eq]
    exact (isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn.mono
      (uniqueDiffOn_Icc zero_lt_one) fun u hu ↦ hU₀.mem_geodesicInterval hv_mem hu.1 hu.2
  have hγ_eq_comp : γ = α ∘ fun s : ℝ ↦ (-1 : ℝ) * s + 1 := by
    funext s
    simp only [γ, α, Function.comp_apply, neg_one_mul, neg_add_eq_sub]
  have hγ_geo : IsGeodesicCurveOn I γ (Icc 0 1) := by
    rw [hγ_eq_comp]
    exact hα_geo.comp_affine (-1) 1 (uniqueDiffOn_Icc zero_lt_one) fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hγ_maps : MapsTo γ (Icc 0 1) (riemannianExp I M q '' Metric.ball 0 r_q) := by
    intro s hs
    apply mem_image_riemannianExp_ball_of_mem_ball hUq
    rw [Metric.mem_ball]
    have hsub : Icc (1 - s) 1 ⊆ Icc (0 : ℝ) 1 := fun u hu ↦
      ⟨by linarith [hu.1, hs.2], hu.2⟩
    have hα_c1 : CMDiff[Icc (1 - s) 1] 1 α :=
      (hα_geo.contMDiffOn.mono hsub).of_le (by simp)
    have hlen_sub : pathELength I α (1 - s) 1 = ‖v‖ₑ * ENNReal.ofReal s := by
      have h := pathELength_riemannianExp_smul hU₀ hv_mem
        ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩ ⟨zero_le_one, le_rfl⟩
      simpa only [α, sub_sub_cancel] using h
    have hfin : pathELength I α (1 - s) 1 ≠ ⊤ := by
      rw [hlen_sub]
      exact ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top
    have hdist_le : dist (γ s) q ≤ (pathELength I α (1 - s) 1).toReal :=
      IsRiemannianManifold.dist_le_toReal_pathELength I hα_c1 rfl
        (by simp only [α, one_smul, hexp_v]) (sub_le_self _ hs.1) hfin
    have htoReal : (pathELength I α (1 - s) 1).toReal = L * s := by
      rw [hlen_sub, ENNReal.toReal_mul, toReal_eNorm, hv_norm, ENNReal.toReal_ofReal hs.1]
    have hp_lt : L < r_q := Metric.mem_ball.mp hp
    have hLs : L * s ≤ L := by nlinarith [hL, hs.2]
    exact (hdist_le.trans_eq htoReal).trans_lt (hLs.trans_lt hp_lt)
  -- Compute velocity of `γ` at `s = 1`, where `γ 1 = p`.
  have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 1 := by
    have h0 : (1 - (1 : ℝ)) • v ∈ expDomain I M p := by
      rw [sub_self, zero_smul]
      exact zero_mem_expDomain p
    have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞
        (fun s : ℝ ↦ (1 - s) • v) 1 :=
      (contDiff_const.sub contDiff_id).smul contDiff_const |>.contMDiff.contMDiffAt
    exact ((contMDiffAt_riemannianExp h0).comp 1 hline).mdifferentiableAt (by simp)
  have hγ1 : γ 1 = p := by simp [γ, riemannianExp_zero]
  have hγ_vel1_E : (curveVelocity I γ 1 : E) = (-v : E) := by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) • v) (-v) 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).const_sub 1).smul_const v)
    have h0 : (1 - (1 : ℝ)) • v ∈ expDomain I M p := by
      rw [sub_self, zero_smul]
      exact zero_mem_expDomain p
    have hc := curveVelocity_riemannianExp_comp (I := I) (M := M) (p := p) hd h0
    have h0eq : (1 - (1 : ℝ)) • v = 0 := by rw [sub_self, zero_smul]
    have h1 : (curveVelocity I γ 1 : E) =
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((1 - (1 : ℝ)) • v) (-v) : E) :=
      congrArg (fun z : TangentSpace I (γ 1) ↦ (z : E)) hc
    have h2 : (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
        ((1 - (1 : ℝ)) • v) (-v) : E) =
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 (-v) : E) := by
      rw [h0eq]
    rw [h1, h2, mfderiv_riemannianExp_apply_zero]
  have hγ_velWithin : curveVelocityWithin I γ (Icc 0 1) 1 = curveVelocity I γ 1 :=
    (curveVelocityWithin_subset (subset_univ _)
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
      hγ_mdiff.mdifferentiableWithinAt).trans (congrFun curveVelocityWithin_univ 1)
  have hγ_len : pathELength I γ 0 1 ≤ pathELength I γ₂ 0 1 := by
    have h1 : pathELength I γ 0 1 = ‖curveVelocityWithin I γ (Icc 0 1) 1‖ₑ := by
      simpa only [sub_zero, ENNReal.ofReal_one, mul_one] using
        hγ_geo.pathELength_eq isPreconnected_Icc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          ⟨zero_le_one, le_rfl⟩
    have hnorm_vel : ‖curveVelocity I γ 1‖ₑ = ‖v‖ₑ := by
      have haux : ∀ (y : M) (hy : y = p) (z : TangentSpace I y),
          (z : E) = (-v : E) → ‖z‖ₑ = ‖v‖ₑ := by
        intro y hy z hz
        subst hy
        have hz' : z = -v := hz
        rw [hz', eNorm_neg]
      exact haux (γ 1) hγ1 (curveVelocity I γ 1) hγ_vel1_E
    rw [h1, hγ_velWithin, hnorm_vel, pathELength_riemannianExp_smul_zero_one hUq hw_mem,
      ← ofReal_norm, ← ofReal_norm, hv_norm, hw_norm]
  -- By uniqueness of minimizing geodesics in the normal ball around `q`, `γ = γ₂` on `[0, 1]`.
  have hγ_eq : EqOn γ γ₂ (Icc 0 1) :=
    hUq.eqOn_riemannianExp_smul_of_geodesic_pathELength_le hw_mem hγ_geo hγ_maps
      (by simp [γ, one_smul, hexp_v]) (by simp [γ, riemannianExp_zero, hexp_w]) hγ_len
  -- Compare velocities at `s = 1` to obtain `L • mgradient I (dist q) p = -v`.
  have hγ₂_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ₂ 1 := by
    have hw_exp : (1 : ℝ) • w ∈ expDomain I M q := by
      rw [one_smul]
      exact hUq.subset_expDomain hw_mem
    have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I q) ∞ (fun s : ℝ ↦ s • w) 1 :=
      (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
    exact ((contMDiffAt_riemannianExp hw_exp).comp 1 hline).mdifferentiableAt (by simp)
  have hγ₂_velWithin : curveVelocityWithin I γ₂ (Icc 0 1) 1 = curveVelocity I γ₂ 1 :=
    (curveVelocityWithin_subset (subset_univ _)
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
      hγ₂_mdiff.mdifferentiableWithinAt).trans (congrFun curveVelocityWithin_univ 1)
  have hvel_congr :
      (curveVelocityWithin I γ (Icc 0 1) 1 : E) = (curveVelocityWithin I γ₂ (Icc 0 1) 1 : E) := by
    rw [curveVelocityWithin_apply, curveVelocityWithin_apply,
      mfderivWithin_congr hγ_eq (hγ_eq ⟨zero_le_one, le_rfl⟩)]
    rfl
  have hγ₂_vel1 :
      (curveVelocity I γ₂ 1 : E) = L • (mgradient I (dist q) p : E) := by
    have hw_exp : (1 : ℝ) • w ∈ expDomain I M q := by
      rw [one_smul]
      exact hUq.subset_expDomain hw_mem
    have hc := curveVelocity_riemannianExp_smul (I := I) (M := M) (p := q) (v := w) (t := 1) hw_exp
    have hgrad := mgradient_dist_riemannianExp hUq hw_mem hw_ne
    have hscale :
        mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) w w =
          L • mgradient I (dist q) (riemannianExp I M q w) := by
      let w' : TangentSpace 𝓘(ℝ, TangentSpace I q) w := w
      have hgrad' : mgradient I (dist q) (riemannianExp I M q w) =
          mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) w (‖w‖⁻¹ • w') := hgrad
      change mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) w w' = _
      rw [hgrad', map_smul, smul_smul, hw_norm, mul_inv_cancel₀ hL.ne', one_smul]
    have h1 : (curveVelocity I γ₂ 1 : E) =
        (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) ((1 : ℝ) • w) w : E) :=
      congrArg (fun z : TangentSpace I (γ₂ 1) ↦ (z : E)) hc
    have h2 : (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) ((1 : ℝ) • w) w : E) =
        (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) w w : E) := by
      rw [one_smul]
    have h3 : ((L • mgradient I (dist q) (riemannianExp I M q w) :
        TangentSpace I (riemannianExp I M q w)) : E) = L • (mgradient I (dist q) p : E) := by
      exact congrArg (fun x ↦ L • (mgradient I (dist q) x : E)) hexp_w
    exact h1.trans (h2.trans ((congrArg (fun z : TangentSpace I (riemannianExp I M q w) ↦ (z : E))
      hscale).trans h3))
  have hmain : (L • mgradient I (dist q) p : TangentSpace I p) = -v := by
    have hE : (L • mgradient I (dist q) p : E) = (-v : E) :=
      hγ₂_vel1.symm.trans ((congrArg (fun z ↦ z) (by rw [← hγ₂_velWithin, ← hvel_congr,
        hγ_velWithin])).trans hγ_vel1_E)
    exact hE
  rw [show ‖v‖ = L from hv_norm]
  apply smul_right_injective (TangentSpace I p) hL.ne'
  dsimp only
  rw [hmain, smul_neg, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

end DistanceGradientSymmetry

/-! ### 2. Injectivity-Radius Normal-Ball Bridges -/

section InjectivityRadiusBridges

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- On a complete boundaryless Riemannian manifold, the open tangent ball `Metric.ball 0 r` is a
normal domain at `p` even at the endpoint `ENNReal.ofReal r ≤ injectivityRadiusAt I M p`, as an
increasing union of strictly smaller normal balls. -/
theorem isNormalDomain_ball_of_le_injectivityRadiusAt {p : M} {r : ℝ} (hr : 0 < r)
    (hle : ENNReal.ofReal r ≤ injectivityRadiusAt I M p) :
    IsNormalDomain I M p (Metric.ball 0 r) where
  isOpen := Metric.isOpen_ball
  zero_mem := Metric.mem_ball_self hr
  starConvex := (convex_ball (0 : TangentSpace I p) r).starConvex (Metric.mem_ball_self hr)
  subset_expDomain w hw := by
    let r' : ℝ := (‖w‖ + r) / 2
    have hr'0 : 0 < r' := by dsimp only [r']; linarith [norm_nonneg w, hr]
    have hr'lt : r' < r := by dsimp only [r']; linarith [mem_ball_zero_iff.mp hw]
    have hnorm : ‖w‖ < r' := by dsimp only [r']; linarith [mem_ball_zero_iff.mp hw]
    have hU' := isNormalDomain_ball_of_lt_injectivityRadiusAt hr'0
      (((ENNReal.ofReal_lt_ofReal_iff hr).mpr hr'lt).trans_le hle)
    exact hU'.subset_expDomain (mem_ball_zero_iff.mpr hnorm)
  injOn v hv w hw hvw := by
    let r' : ℝ := (max ‖v‖ ‖w‖ + r) / 2
    have hmax_lt : max ‖v‖ ‖w‖ < r := max_lt (mem_ball_zero_iff.mp hv) (mem_ball_zero_iff.mp hw)
    have hr'0 : 0 < r' := by
      dsimp only [r']; linarith [le_max_of_le_left (c := ‖w‖) (norm_nonneg v), hr]
    have hr'lt : r' < r := by dsimp only [r']; linarith
    have hU' := isNormalDomain_ball_of_lt_injectivityRadiusAt hr'0
      (((ENNReal.ofReal_lt_ofReal_iff hr).mpr hr'lt).trans_le hle)
    exact hU'.injOn (mem_ball_zero_iff.mpr (by dsimp only [r']; linarith [le_max_left ‖v‖ ‖w‖]))
      (mem_ball_zero_iff.mpr (by dsimp only [r']; linarith [le_max_right ‖v‖ ‖w‖])) hvw
  isLocalDiffeomorphOn w := by
    let r' : ℝ := (‖w.1‖ + r) / 2
    have hwlt : ‖w.1‖ < r := mem_ball_zero_iff.mp w.2
    have hr'0 : 0 < r' := by dsimp only [r']; linarith [norm_nonneg w.1, hr]
    have hr'lt : r' < r := by dsimp only [r']; linarith
    have hU' := isNormalDomain_ball_of_lt_injectivityRadiusAt hr'0
      (((ENNReal.ofReal_lt_ofReal_iff hr).mpr hr'lt).trans_le hle)
    exact hU'.isLocalDiffeomorphOn ⟨w.1, mem_ball_zero_iff.mpr (by dsimp only [r']; linarith)⟩

/-- If `p, q ∈ Metric.ball X R` with `0 < I_rad`, `2 * R ≤ I_rad`, and
`ENNReal.ofReal I_rad ≤ injectivityRadius I M`, then `r := (dist p q + I_rad) / 2` satisfies
`0 < r < I_rad` and yields normal balls around both `p` and `q` containing the opposite point. -/
theorem exists_normalDomain_pair_of_ball_half_inj {X p q : M} {R I_rad : ℝ}
    (hp : p ∈ Metric.ball X R) (hq : q ∈ Metric.ball X R)
    (hI : 0 < I_rad) (hRI : 2 * R ≤ I_rad)
    (hinj : ENNReal.ofReal I_rad ≤ injectivityRadius I M) :
    ∃ r : ℝ, 0 < r ∧ r < I_rad ∧
      IsNormalDomain I M p (Metric.ball 0 r) ∧ q ∈ Metric.ball p r ∧
      IsNormalDomain I M q (Metric.ball 0 r) ∧ p ∈ Metric.ball q r := by
  have hdist_lt : dist p q < I_rad := by
    calc dist p q ≤ dist p X + dist X q := dist_triangle p X q
      _ = dist p X + dist q X := by rw [dist_comm X q]
      _ < R + R := add_lt_add (Metric.mem_ball.mp hp) (Metric.mem_ball.mp hq)
      _ = 2 * R := by ring
      _ ≤ I_rad := hRI
  let r : ℝ := (dist p q + I_rad) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [dist_nonneg (x := p) (y := q), hI]
  have hr_lt : r < I_rad := by dsimp only [r]; linarith
  have hdist_lt_r : dist p q < r := by dsimp only [r]; linarith
  have hofReal_lt : ENNReal.ofReal r < injectivityRadius I M :=
    ((ENNReal.ofReal_lt_ofReal_iff hI).mpr hr_lt).trans_le hinj
  refine ⟨r, hr_pos, hr_lt,
    isNormalDomain_ball_of_lt_injectivityRadiusAt hr_pos
      (hofReal_lt.trans_le (injectivityRadius_le_injectivityRadiusAt p)),
    Metric.mem_ball.mpr (by rwa [dist_comm]),
    isNormalDomain_ball_of_lt_injectivityRadiusAt hr_pos
      (hofReal_lt.trans_le (injectivityRadius_le_injectivityRadiusAt q)),
    Metric.mem_ball.mpr hdist_lt_r⟩

end InjectivityRadiusBridges

/-! ### 3. Surface Pulley Potential and D'Alembert-Lagrange Equilibrium -/

section SurfacePulley

section PotentialDef

variable {M ι : Type*} [PseudoMetricSpace M]

/-- Intrinsic pulley potential energy on a metric manifold: weighted sum of intrinsic distances
from `x` to fixed pulley anchor points `A i`, `f(x) = ∑ i ∈ s, b i * dist x (A i)`. -/
def surfacePulleyPotential (s : Finset ι) (b : ι → ℝ) (A : ι → M) (x : M) : ℝ :=
  ∑ i ∈ s, b i * dist x (A i)

/-- Definitional unfolding of `surfacePulleyPotential`. -/
theorem surfacePulleyPotential_def (s : Finset ι) (b : ι → ℝ) (A : ι → M) (x : M) :
    surfacePulleyPotential s b A x = ∑ i ∈ s, b i * dist x (A i) := by
  rw [surfacePulleyPotential]

end PotentialDef

section EquilibriumDef

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {M ι : Type*} [PseudoMetricSpace M] [ChartedSpace H M]

/-- **D'Alembert-Lagrange static virtual-work equilibrium on a smooth manifold**: the intrinsic
pulley potential is differentiable at `A₀` and its differential (virtual work) vanishes on every
tangent variation `ξ : TangentSpace I A₀`. -/
def IsSurfaceDALEquilibrium (I : ModelWithCorners ℝ E H)
    (s : Finset ι) (b : ι → ℝ) (A : ι → M) (A₀ : M) : Prop :=
  MDifferentiableAt I 𝓘(ℝ) (surfacePulleyPotential s b A) A₀ ∧
    ∀ ξ : TangentSpace I A₀, mvfderiv I (surfacePulleyPotential s b A) A₀ ξ = 0

/-- Definitional unfolding of `IsSurfaceDALEquilibrium`. -/
theorem isSurfaceDALEquilibrium_def (I : ModelWithCorners ℝ E H)
    (s : Finset ι) (b : ι → ℝ) (A : ι → M) (A₀ : M) :
    IsSurfaceDALEquilibrium I s b A A₀ ↔
      MDifferentiableAt I 𝓘(ℝ) (surfacePulleyPotential s b A) A₀ ∧
        ∀ ξ : TangentSpace I A₀, mvfderiv I (surfacePulleyPotential s b A) A₀ ξ = 0 := by
  rw [IsSurfaceDALEquilibrium]

end EquilibriumDef

section EquilibriumGradient

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M ι : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- On a Riemannian manifold, at any point `A₀` where `surfacePulleyPotential` is differentiable,
`IsSurfaceDALEquilibrium` holds if and only if its Riemannian gradient vanishes at `A₀`. -/
theorem isSurfaceDALEquilibrium_iff_mgradient_eq_zero
    {s : Finset ι} {b : ι → ℝ} {A : ι → M} {A₀ : M}
    (hd : MDifferentiableAt I 𝓘(ℝ) (surfacePulleyPotential s b A) A₀) :
    IsSurfaceDALEquilibrium I s b A A₀ ↔
      mgradient I (surfacePulleyPotential s b A) A₀ = 0 := by
  rw [isSurfaceDALEquilibrium_def, and_iff_right hd, mgradient_eq_zero_iff,
    ContinuousLinearMap.ext_iff]
  simp

end EquilibriumGradient

section EquilibriumCalculus

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M ι : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Away from the anchor points, `surfacePulleyPotential` is differentiable at `A₀` whenever `A₀`
lies in a normal ball around each anchor `A i`. -/
theorem mdifferentiableAt_surfacePulleyPotential
    {s : Finset ι} {b : ι → ℝ} {A : ι → M} {A₀ : M} {r : ι → ℝ}
    (hUi : ∀ i ∈ s, IsNormalDomain I M (A i) (Metric.ball 0 (r i)))
    (hA₀ : ∀ i ∈ s, A₀ ∈ Metric.ball (A i) (r i))
    (hsep : ∀ i ∈ s, A i ≠ A₀) :
    MDifferentiableAt I 𝓘(ℝ) (surfacePulleyPotential s b A) A₀ := by
  classical
  have hfun : surfacePulleyPotential s b A = fun x ↦ ∑ i ∈ s, b i * dist x (A i) :=
    funext (surfacePulleyPotential_def s b A)
  rw [hfun]
  clear hfun
  induction s using Finset.induction with
  | empty => simp [mdifferentiableAt_const]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hd : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ dist x (A i)) A₀ :=
        (contMDiffAt_dist_right_of_mem_ball_ne (hUi i (Finset.mem_insert_self i s))
          (hA₀ i (Finset.mem_insert_self i s))
          (hsep i (Finset.mem_insert_self i s))).mdifferentiableAt (by simp)
      have hterm : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ b i * dist x (A i)) A₀ :=
        (mdifferentiableAt_const (c := b i)).mul hd
      exact hterm.add (ih (fun j hj ↦ hUi j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hA₀ j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hsep j (Finset.mem_insert_of_mem hj)))

/-- Exact Riemannian gradient of `surfacePulleyPotential` at `A₀` inside overlapping normal
balls. -/
theorem mgradient_surfacePulleyPotential
    {s : Finset ι} {b : ι → ℝ} {A : ι → M} {A₀ : M} {r₀ : ℝ} {r : ι → ℝ}
    (hU₀ : IsNormalDomain I M A₀ (Metric.ball 0 r₀))
    (hAi : ∀ i ∈ s, A i ∈ Metric.ball A₀ r₀)
    (hsep : ∀ i ∈ s, A i ≠ A₀)
    (hUi : ∀ i ∈ s, IsNormalDomain I M (A i) (Metric.ball 0 (r i)))
    (hA₀ : ∀ i ∈ s, A₀ ∈ Metric.ball (A i) (r i)) :
    mgradient I (surfacePulleyPotential s b A) A₀ =
      -∑ i ∈ s, b i •
        (‖riemannianLog I M A₀ (Metric.ball 0 r₀) (A i)‖⁻¹ •
          riemannianLog I M A₀ (Metric.ball 0 r₀) (A i)) := by
  have hfun : surfacePulleyPotential s b A = fun x ↦ ∑ i ∈ s, b i * dist x (A i) :=
    funext (surfacePulleyPotential_def s b A)
  have hmd : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (fun x ↦ b i * dist x (A i)) A₀ := fun i hi ↦
    (mdifferentiableAt_const (c := b i)).mul
      ((contMDiffAt_dist_right_of_mem_ball_ne (hUi i hi) (hA₀ i hi) (hsep i hi)).mdifferentiableAt
        (by simp))
  refine ext_inner_right ℝ fun ξ ↦ ?_
  rw [inner_mgradient, hfun, TauCeti.mvfderiv_fun_sum hmd]
  simp only [FunLike.coe_sum, Finset.sum_apply, inner_neg_left, sum_inner]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hd : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ dist x (A i)) A₀ :=
    (contMDiffAt_dist_right_of_mem_ball_ne (hUi i hi) (hA₀ i hi) (hsep i hi)).mdifferentiableAt
      (by simp)
  have hsmul : (fun x ↦ b i * dist x (A i)) = fun x ↦ b i • dist x (A i) := rfl
  rw [hsmul, TauCeti.mvfderiv_const_smul hd (b i), smul_apply, smul_eq_mul,
    ← inner_mgradient,
    mgradient_dist_right_eq_neg_unit_riemannianLog hU₀ (hAi i hi) (hsep i hi) (hUi i hi) (hA₀ i hi),
    inner_neg_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, mul_neg]

/-- Passing to the tangent space `T_{A₀} M` via `exp_{A₀}⁻¹`: the virtual work of
`surfacePulleyPotential` at `A₀` coincides identically with the Euclidean Fréchet derivative of
`pulleyPotential` at `0 ∈ T_{A₀} M` for anchor vectors
`v i = riemannianLog I M A₀ (ball 0 r₀) (A i)`. -/
theorem mvfderiv_surfacePulleyPotential_eq_fderiv_tangentSpace
    {s : Finset ι} {b : ι → ℝ} {A : ι → M} {A₀ : M} {r₀ : ℝ} {r : ι → ℝ}
    (hU₀ : IsNormalDomain I M A₀ (Metric.ball 0 r₀))
    (hAi : ∀ i ∈ s, A i ∈ Metric.ball A₀ r₀)
    (hsep : ∀ i ∈ s, A i ≠ A₀)
    (hUi : ∀ i ∈ s, IsNormalDomain I M (A i) (Metric.ball 0 (r i)))
    (hA₀ : ∀ i ∈ s, A₀ ∈ Metric.ball (A i) (r i))
    (ξ : TangentSpace I A₀) :
    mvfderiv I (surfacePulleyPotential s b A) A₀ ξ =
      fderiv ℝ (pulleyPotential s b (fun i ↦ riemannianLog I M A₀ (Metric.ball 0 r₀) (A i)))
        (0 : TangentSpace I A₀) ξ := by
  have hsep_tan : ∀ i ∈ s,
      (0 : TangentSpace I A₀) ≠ riemannianLog I M A₀ (Metric.ball 0 r₀) (A i) :=
    fun i hi h0 ↦ hsep i hi ((riemannianLog_eq_zero_iff_of_mem_ball hU₀ (hAi i hi)).mp h0.symm)
  rw [← inner_mgradient, mgradient_surfacePulleyPotential hU₀ hAi hsep hUi hA₀,
    fderiv_pulleyPotential_apply hsep_tan ξ, inner_neg_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, unitVec_def, sub_zero]

/-- **Exact reduction to Euclidean equilibrium in `T_{A₀} M` (`main.tex:208`).**
Surface D'Alembert-Lagrange equilibrium at `A₀` is equivalent to Euclidean D'Alembert-Lagrange
equilibrium at `0 ∈ TangentSpace I A₀` for the logarithmically lifted pulley anchors
`exp_{A₀}⁻¹(Aᵢ)`. -/
theorem isSurfaceDALEquilibrium_iff_isDALEquilibrium_tangentSpace
    {s : Finset ι} {b : ι → ℝ} {A : ι → M} {A₀ : M} {r₀ : ℝ} {r : ι → ℝ}
    (hU₀ : IsNormalDomain I M A₀ (Metric.ball 0 r₀))
    (hAi : ∀ i ∈ s, A i ∈ Metric.ball A₀ r₀)
    (hsep : ∀ i ∈ s, A i ≠ A₀)
    (hUi : ∀ i ∈ s, IsNormalDomain I M (A i) (Metric.ball 0 (r i)))
    (hA₀ : ∀ i ∈ s, A₀ ∈ Metric.ball (A i) (r i)) :
    IsSurfaceDALEquilibrium I s b A A₀ ↔
      IsDALEquilibrium s b (fun i ↦ riemannianLog I M A₀ (Metric.ball 0 r₀) (A i))
        (0 : TangentSpace I A₀) := by
  have hsep_tan : ∀ i ∈ s,
      (0 : TangentSpace I A₀) ≠ riemannianLog I M A₀ (Metric.ball 0 r₀) (A i) :=
    fun i hi h0 ↦ hsep i hi ((riemannianLog_eq_zero_iff_of_mem_ball hU₀ (hAi i hi)).mp h0.symm)
  rw [isSurfaceDALEquilibrium_def, isDALEquilibrium_def,
    and_iff_right (mdifferentiableAt_surfacePulleyPotential hUi hA₀ hsep),
    and_iff_right (hasFDerivAt_pulleyPotential hsep_tan).differentiableAt]
  exact forall_congr' fun ξ ↦ by
    rw [mvfderiv_surfacePulleyPotential_eq_fderiv_tangentSpace hU₀ hAi hsep hUi hA₀ ξ]

end EquilibriumCalculus

end SurfacePulley

/-! ### 4. Theorem 2 on Smooth Riemannian Manifolds and Embedded Surfaces in `ℝ³` -/

section TheoremTwo

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M ι : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Theorem 2 (equivalence form on a smooth boundaryless Riemannian manifold).**
Under overlapping normal-ball hypotheses around `A₀` and each `A i ≠ A₀`, D'Alembert-Lagrange
virtual-work equilibrium at `A₀` holds if and only if the weighted unit Riemannian logarithms
balance: `∑ i ∈ s, b i • (‖exp_{A₀}⁻¹(Aᵢ)‖⁻¹ • exp_{A₀}⁻¹(Aᵢ)) = 0`. -/
theorem isSurfaceDALEquilibrium_iff_sum_smul_unit_riemannianLog_eq_zero
    {s : Finset ι} {b : ι → ℝ} {A : ι → M} {A₀ : M} {r₀ : ℝ} {r : ι → ℝ}
    (hU₀ : IsNormalDomain I M A₀ (Metric.ball 0 r₀))
    (hAi : ∀ i ∈ s, A i ∈ Metric.ball A₀ r₀)
    (hsep : ∀ i ∈ s, A i ≠ A₀)
    (hUi : ∀ i ∈ s, IsNormalDomain I M (A i) (Metric.ball 0 (r i)))
    (hA₀ : ∀ i ∈ s, A₀ ∈ Metric.ball (A i) (r i)) :
    IsSurfaceDALEquilibrium I s b A A₀ ↔
      ∑ i ∈ s, b i •
        (‖riemannianLog I M A₀ (Metric.ball 0 r₀) (A i)‖⁻¹ •
          riemannianLog I M A₀ (Metric.ball 0 r₀) (A i)) = 0 := by
  have hsep_tan : ∀ i ∈ s,
      (0 : TangentSpace I A₀) ≠ riemannianLog I M A₀ (Metric.ball 0 r₀) (A i) :=
    fun i hi h0 ↦ hsep i hi ((riemannianLog_eq_zero_iff_of_mem_ball hU₀ (hAi i hi)).mp h0.symm)
  rw [isSurfaceDALEquilibrium_iff_isDALEquilibrium_tangentSpace hU₀ hAi hsep hUi hA₀,
    isDALEquilibrium_iff_sum_smul_unitVec_eq_zero hsep_tan]
  simp only [unitVec_def, sub_zero]

/-- **Theorem 2 on a smooth boundaryless Riemannian manifold.**
D'Alembert-Lagrange equilibrium for Lagrange-Mach's pulley construction on `(M, g)` implies
the weighted logarithmic balancing condition in `T_{A₀} M`, proved by moving to `T_{A₀} M`
via `exp_{A₀}⁻¹` and applying the inner-product balancing principle (`Defs`). -/
theorem dalembertLagrangeMach_manifold
    {s : Finset ι} {b : ι → ℝ} {A : ι → M} {A₀ : M} {r₀ : ℝ} {r : ι → ℝ}
    (hU₀ : IsNormalDomain I M A₀ (Metric.ball 0 r₀))
    (hAi : ∀ i ∈ s, A i ∈ Metric.ball A₀ r₀)
    (hsep : ∀ i ∈ s, A i ≠ A₀)
    (hUi : ∀ i ∈ s, IsNormalDomain I M (A i) (Metric.ball 0 (r i)))
    (hA₀ : ∀ i ∈ s, A₀ ∈ Metric.ball (A i) (r i))
    (heq : IsSurfaceDALEquilibrium I s b A A₀) :
    ∑ i ∈ s, b i •
      (‖riemannianLog I M A₀ (Metric.ball 0 r₀) (A i)‖⁻¹ •
        riemannianLog I M A₀ (Metric.ball 0 r₀) (A i)) = 0 := by
  have hsep_tan : ∀ i ∈ s,
      (0 : TangentSpace I A₀) ≠ riemannianLog I M A₀ (Metric.ball 0 r₀) (A i) :=
    fun i hi h0 ↦ hsep i hi ((riemannianLog_eq_zero_iff_of_mem_ball hU₀ (hAi i hi)).mp h0.symm)
  have htan : IsDALEquilibrium s b (fun i ↦ riemannianLog I M A₀ (Metric.ball 0 r₀) (A i))
      (0 : TangentSpace I A₀) :=
    (isSurfaceDALEquilibrium_iff_isDALEquilibrium_tangentSpace hU₀ hAi hsep hUi hA₀).mp heq
  simpa only [unitVec_def, sub_zero] using
    sum_smul_unitVec_eq_zero_of_isDALEquilibrium hsep_tan htan

/-- **Theorem 2 on a smooth embedded 2-dimensional surface `M ⊂ ℝ³`
(`\label{DalembertLagrangeMachM}`, `main.tex:199–209`).**
Let `M` be a complete smooth 2D Riemannian manifold (`Module.finrank ℝ E = 2`) isometrically
embedded in `ℝ³ := EuclideanSpace ℝ (Fin 3)` via `φ`. Suppose `D ⊆ Metric.ball X R` with
`2 * R ≤ I_rad` and `ENNReal.ofReal I_rad ≤ injectivityRadius I M`, and `A₀ ∈ D`,
`A i ∈ D \ {A₀}` for all `i ∈ s`. Then D'Alembert-Lagrange equilibrium at `A₀` implies both:
1. the intrinsic weighted logarithmic balancing equation in `T_{A₀} M` (transported through the
   2-dimensional tangent plane `EuclideanSpace ℝ (Fin 2)`), and
2. the pushed-forward ambient balancing equation in `ℝ³` under `dφ_{A₀}`. -/
theorem dalembertLagrangeMach_surface [CompleteSpace M]
    (hdim : Module.finrank ℝ E = 2)
    {φ : M → EuclideanSpace ℝ (Fin 3)}
    (hφ : TauCeti.IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ)
    {X : M} {R I_rad : ℝ} {D : Set M} (hD : D ⊆ Metric.ball X R) (hRI : 2 * R ≤ I_rad)
    (hinj : ENNReal.ofReal I_rad ≤ injectivityRadius I M)
    {s : Finset ι} {b : ι → ℝ} {A : ι → M} {A₀ : M}
    (hA₀ : A₀ ∈ D) (hA : ∀ i ∈ s, A i ∈ D ∧ A i ≠ A₀)
    (heq : IsSurfaceDALEquilibrium I s b A A₀) :
    (∑ i ∈ s, b i •
      (‖riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i)‖⁻¹ •
        riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i)) = 0) ∧
    (∑ i ∈ s, b i •
      (‖mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ A₀
          (riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i))‖⁻¹ •
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ A₀
          (riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i))) = 0) := by
  have hR_pos : 0 < R := (dist_nonneg (x := A₀) (y := X)).trans_lt (Metric.mem_ball.mp (hD hA₀))
  have hI_pos : 0 < I_rad := by linarith
  have hU₀ : IsNormalDomain I M A₀ (Metric.ball 0 I_rad) :=
    isNormalDomain_ball_of_le_injectivityRadiusAt hI_pos
      (hinj.trans (injectivityRadius_le_injectivityRadiusAt A₀))
  have hUi : ∀ i ∈ s, IsNormalDomain I M (A i) (Metric.ball 0 I_rad) := fun i _ ↦
    isNormalDomain_ball_of_le_injectivityRadiusAt hI_pos
      (hinj.trans (injectivityRadius_le_injectivityRadiusAt (A i)))
  have hdist_lt : ∀ i ∈ s, dist (A i) A₀ < I_rad := fun i hi ↦ by
    calc dist (A i) A₀ ≤ dist (A i) X + dist X A₀ := dist_triangle (A i) X A₀
      _ = dist (A i) X + dist A₀ X := by rw [dist_comm X A₀]
      _ < R + R := add_lt_add (Metric.mem_ball.mp (hD (hA i hi).1)) (Metric.mem_ball.mp (hD hA₀))
      _ = 2 * R := by ring
      _ ≤ I_rad := hRI
  have hAi : ∀ i ∈ s, A i ∈ Metric.ball A₀ I_rad := fun i hi ↦
    Metric.mem_ball.mpr (hdist_lt i hi)
  have hA₀_mem : ∀ i ∈ s, A₀ ∈ Metric.ball (A i) I_rad := fun i hi ↦
    Metric.mem_ball.mpr (by rw [dist_comm]; exact hdist_lt i hi)
  have hsep : ∀ i ∈ s, A i ≠ A₀ := fun i hi ↦ (hA i hi).2
  -- Identify the 2D tangent plane `T_{A₀} M` isometrically with `ℝ²` (`main.tex:208`).
  have hfin : Module.finrank ℝ (TangentSpace I A₀) = 2 :=
    (TauCeti.finrank_tangentSpace (I := I) A₀).trans hdim
  let e : TangentSpace I A₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((stdOrthonormalBasis ℝ (TangentSpace I A₀)).reindex (finCongr hfin)).repr
  have htan : IsDALEquilibrium s b (fun i ↦ riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i))
      (0 : TangentSpace I A₀) :=
    (isSurfaceDALEquilibrium_iff_isDALEquilibrium_tangentSpace hU₀ hAi hsep hUi hA₀_mem).mp heq
  have hsep_tan : ∀ i ∈ s,
      (0 : TangentSpace I A₀) ≠ riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i) :=
    fun i hi h0 ↦ hsep i hi ((riemannianLog_eq_zero_iff_of_mem_ball hU₀ (hAi i hi)).mp h0.symm)
  have hsep_r2 : ∀ i ∈ s,
      (0 : EuclideanSpace ℝ (Fin 2)) ≠ e (riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i)) :=
    fun i hi h0 ↦ hsep_tan i hi (e.injective (by simpa using h0))
  have hr2_eq : IsDALEquilibrium s b
      (fun i ↦ e (riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i))) 0 := by
    rw [isDALEquilibrium_iff hsep_r2]
    rw [isDALEquilibrium_iff hsep_tan] at htan
    intro ξ
    have h := htan (e.symm ξ)
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [unitVec_def, unitVec_def, sub_zero, sub_zero, e.norm_map, real_inner_smul_left,
      real_inner_smul_left, ← e.inner_map_map, e.apply_symm_apply]
  have hsum_r2 : ∑ i ∈ s, b i •
      unitVec (0 : EuclideanSpace ℝ (Fin 2))
        (e (riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i))) = 0 :=
    dalembertLagrangeMach_planar hsep_r2 hr2_eq
  have hintrinsic :
      ∑ i ∈ s, b i •
        (‖riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i)‖⁻¹ •
          riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i)) = 0 := by
    apply e.injective
    rw [map_zero, map_sum]
    refine Eq.trans ?_ hsum_r2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unitVec_def, sub_zero, map_smul, map_smul, e.norm_map]
  refine ⟨hintrinsic, ?_⟩
  let dφ : TangentSpace I A₀ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ A₀
  have hpush : dφ (∑ i ∈ s, b i •
      (‖riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i)‖⁻¹ •
        riemannianLog I M A₀ (Metric.ball 0 I_rad) (A i))) = 0 := by
    rw [hintrinsic, map_zero]
  rw [map_sum] at hpush
  refine Eq.trans ?_ hpush
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, hφ.norm_mfderiv A₀]
  dsimp only [dφ]
  rfl

end TheoremTwo

/-! ### 5. Round 2-Sphere `S² ⊂ ℝ³`: Injectivity Radius, Non-Vacuity Witness, and Counterexample -/

section SphereTwoWitnessAndErrata

/-- The intrinsic Riemannian injectivity radius of the round unit 2-sphere `S² ⊂ ℝ³` is `π`. -/
theorem injectivityRadius_sphere_two :
    let S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : ConnectedSpace S2 := TauCeti.connectedSpace_sphere (n := 2)
    let ms : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
    @injectivityRadius (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2)
      S2 ms _ _ _ _ = ENNReal.ofReal Real.pi := by
  let S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hF : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hConn : ConnectedSpace S2 := TauCeti.connectedSpace_sphere (n := 2)
  let ms : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
  have hdist_eq : ∀ x y : S2,
      @dist S2 ms.toDist x y = (Manifold.riemannianEDist (𝓡 2) x y).toReal := fun x y ↦ by
    have h := @dist_edist S2 ms.toPseudoMetricSpace x y
    exact h
  apply le_antisymm
  · -- Upper bound: `injectivityRadius ≤ π` because `dist p (exp_p (t • v)) ≤ π < t` for `t > π`.
    let p₀ : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩
    let w₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have hw₀_orth : w₀ ∈ (ℝ ∙ (p₀ : EuclideanSpace ℝ (Fin 3)))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [p₀, w₀, EuclideanSpace.inner_single_left]
    let v₀ : TangentSpace (𝓡 2) p₀ := (TauCeti.sphereTangentEquiv p₀).symm ⟨w₀, hw₀_orth⟩
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [(TauCeti.sphereTangentEquiv p₀).symm.norm_map]
      simp [w₀]
    refine (@injectivityRadius_le_cutTime (EuclideanSpace ℝ (Fin 2)) _ _ _
      (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) S2 ms _ _ _ _ p₀ v₀ hv₀_norm).trans ?_
    refine iSup₂_le fun t ht ↦ ?_
    have hle_ed : Manifold.riemannianEDist (𝓡 2) p₀ (riemannianExp (𝓡 2) S2 p₀ (t • v₀)) ≤
        ENNReal.ofReal Real.pi :=
      TauCeti.riemannianEDist_sphere_le_pi (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by omega) _ _
    have hle_real : @dist S2 ms.toDist p₀ (riemannianExp (𝓡 2) S2 p₀ (t • v₀)) ≤ Real.pi := by
      rw [hdist_eq]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ed).trans_eq
        (ENNReal.toReal_ofReal Real.pi_pos.le)
    exact ENNReal.ofReal_le_ofReal (ht.2 ▸ hle_real)
  · -- Lower bound: `π ≤ cutTime p v` for every `p ∈ S²` and every unit `v ∈ T_p S²`.
    refine le_iInf fun p ↦ le_iInf fun v' ↦ ?_
    rcases v' with ⟨v, hv⟩
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hexp_neg : riemannianExp (𝓡 2) S2 p (Real.pi • v) = -p := by
      apply Subtype.ext
      rw [TauCeti.coe_riemannianExp_sphere p (Real.pi • v), norm_smul,
        Real.norm_of_nonneg Real.pi_pos.le, hv1, mul_one, Real.cos_pi, Real.sin_pi, zero_div,
        zero_smul, add_zero, neg_one_smul]
      rfl
    have hdist_pi : @dist S2 ms.toDist p (riemannianExp (𝓡 2) S2 p (Real.pi • v)) = Real.pi := by
      rw [hexp_neg, hdist_eq,
        TauCeti.riemannianEDist_neg_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by omega) p,
        ENNReal.toReal_ofReal Real.pi_pos.le]
    exact @le_cutTime_of_dist_eq (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _
      (𝓡 2) S2 ms _ _ _ _ p v Real.pi Real.pi_pos.le hdist_pi

/-- **Concrete `S² ⊂ ℝ³` non-vacuity witness for Theorem 2 (`dalembertLagrangeMach_surface`).**
On the round unit 2-sphere `S²` equipped with its intrinsic Riemannian metric
`TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S²` and isometric embedding `S² ↪ ℝ³`, place `A₀`
at the North pole `(0, 0, 1)` and 3 equally spaced points `A₀, A₁, A₂` at colatitude `π / 6`
inside `D := Metric.ball A₀ (π / 4)` (`2 * (π / 4) = π / 2 ≤ π = inj(S²)`). With equal unit
weights `b i = 1`, all hypotheses of `dalembertLagrangeMach_surface` jointly hold, the pulley
system is in D'Alembert-Lagrange equilibrium at `A₀`, and the weighted unit logarithmic sum
vanishes. -/
theorem sphere_two_dalembertLagrangeMach_witness :
    let S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : ConnectedSpace S2 := TauCeti.connectedSpace_sphere (n := 2)
    let ms : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
    ∃ (X A₀ : S2) (R I_rad : ℝ) (D : Set S2) (A : Fin 3 → S2),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      TauCeti.IsIsometricEmbedding (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) ∧
      @CompleteSpace S2 ms.toUniformSpace ∧
      @IsRiemannianManifold (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2)
        S2 _ ms.toPseudoEMetricSpace _ _ ∧
      D ⊆ @Metric.ball S2 ms.toPseudoMetricSpace X R ∧
      2 * R ≤ I_rad ∧
      ENNReal.ofReal I_rad ≤
        @injectivityRadius (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2)
          S2 ms _ _ _ _ ∧
      A₀ ∈ D ∧
      (∀ i : Fin 3, A i ∈ D ∧ A i ≠ A₀) ∧
      Function.Injective A ∧
      @IsSurfaceDALEquilibrium (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanSpace ℝ (Fin 2)) _
        S2 (Fin 3) ms.toPseudoMetricSpace _ (𝓡 2) Finset.univ (fun _ ↦ 1) A A₀ ∧
      (∑ i : Fin 3, (1 : ℝ) •
        (‖riemannianLog (𝓡 2) S2 A₀ (Metric.ball 0 I_rad) (A i)‖⁻¹ •
          riemannianLog (𝓡 2) S2 A₀ (Metric.ball 0 I_rad) (A i)) = 0) := by
  let S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hF : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hConn : ConnectedSpace S2 := TauCeti.connectedSpace_sphere (n := 2)
  let ms : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
  have hcomp : @CompleteSpace S2 ms.toUniformSpace :=
    (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
      (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ)
  have hriem : @IsRiemannianManifold (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanSpace ℝ (Fin 2)) _
      (𝓡 2) S2 _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 2) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  have hφ : TauCeti.IsIsometricEmbedding (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) :=
    (PaperLib.Geometry.Riemannian.isIsometricEmbedding_coe_sphere_euclideanSpace 2).of_le le_top
  -- North pole `A₀ = (0, 0, 1)` and three symmetric unit tangent vectors in `(ℝ ∙ A₀)ᗮ`.
  let A₀ : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩
  let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦
    match k with
    | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2, 0]
    | ⟨2, _⟩ => WithLp.toLp 2 ![-1 / 2, -(Real.sqrt 3 / 2), 0]
  have hw_orth : ∀ k : Fin 3, w k ∈ (ℝ ∙ (A₀ : EuclideanSpace ℝ (Fin 3)))ᗮ := fun k ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    fin_cases k <;> simp [A₀, w, EuclideanSpace.inner_single_left]
  have hw_norm : ∀ k : Fin 3, ‖w k‖ = 1 := fun k ↦ by
    have hsq : ‖w k‖ ^ 2 = 1 := by
      fin_cases k <;>
        simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] <;>
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [norm_nonneg (w k)]
  have hw_sum : w 0 + w 1 + w 2 = 0 := by
    ext j
    fin_cases j
    · simp [w]; ring
    · simp [w]
    · simp [w]
  let u : Fin 3 → TangentSpace (𝓡 2) A₀ := fun k ↦
    (TauCeti.sphereTangentEquiv A₀).symm ⟨w k, hw_orth k⟩
  have hu_norm : ∀ k : Fin 3, ‖u k‖ = 1 := fun k ↦ by
    simpa [u] using hw_norm k
  have hu_sum : u 0 + u 1 + u 2 = 0 := by
    apply (TauCeti.sphereTangentEquiv A₀).injective
    apply Subtype.ext
    simpa [u, map_add] using hw_sum
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    have hval := congrArg (fun z : TangentSpace (𝓡 2) A₀ ↦
      ((TauCeti.sphereTangentEquiv A₀ z : (ℝ ∙ (A₀ : EuclideanSpace ℝ (Fin 3)))ᗮ) :
        EuclideanSpace ℝ (Fin 3))) hij
    simp only [u, LinearIsometryEquiv.apply_symm_apply] at hval
    have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso
    · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hval
      norm_num [w] at h0
    · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hval
      norm_num [w] at h0
    · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hval
      norm_num [w] at h0
    · have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hval
      simp [w] at h1
      exact hsqrt (by linarith)
    · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hval
      norm_num [w] at h0
    · have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hval
      simp [w] at h1
      exact hsqrt (by linarith)
  -- Place `A k = exp_{A₀}((π / 6) • u k)` inside `Metric.ball A₀ (π / 4)`.
  let A : Fin 3 → S2 := fun k ↦ riemannianExp (𝓡 2) S2 A₀ ((Real.pi / 6) • u k)
  let R : ℝ := Real.pi / 4
  let I_rad : ℝ := Real.pi
  let D : Set S2 := @Metric.ball S2 ms.toPseudoMetricSpace A₀ R
  have hpi6_pos : 0 < Real.pi / 6 := by linarith [Real.pi_pos]
  have hpi4_pos : 0 < R := by dsimp only [R]; linarith [Real.pi_pos]
  have hU₀ : IsNormalDomain (𝓡 2) S2 A₀ (Metric.ball 0 I_rad) :=
    TauCeti.isNormalDomain_ball_unitSphere A₀ Real.pi_pos le_rfl
  have hUi : ∀ k : Fin 3, IsNormalDomain (𝓡 2) S2 (A k) (Metric.ball 0 I_rad) := fun k ↦
    TauCeti.isNormalDomain_ball_unitSphere (A k) Real.pi_pos le_rfl
  have hv_mem : ∀ k : Fin 3, (Real.pi / 6) • u k ∈ Metric.ball (0 : TangentSpace (𝓡 2) A₀) I_rad :=
    fun k ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hpi6_pos.le, hu_norm k, mul_one]
      dsimp only [I_rad]
      linarith [Real.pi_pos]
  have hlog : ∀ k : Fin 3,
      riemannianLog (𝓡 2) S2 A₀ (Metric.ball 0 I_rad) (A k) = (Real.pi / 6) • u k := fun k ↦
    hU₀.riemannianLog_riemannianExp (hv_mem k)
  have hdist_Ak : ∀ k : Fin 3, @dist S2 ms.toDist A₀ (A k) = Real.pi / 6 := fun k ↦ by
    have h := @IsNormalDomain.dist_riemannianExp_eq_of_mem_ball (EuclideanSpace ℝ (Fin 2)) _ _
      (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _ _ S2 ms _ _ _ _ hriem A₀ (Metric.ball 0 I_rad) I_rad
      ((Real.pi / 6) • u k) hU₀ Subset.rfl (hv_mem k)
    rw [norm_smul, Real.norm_of_nonneg hpi6_pos.le, hu_norm k, mul_one] at h
    exact h
  have hA_mem_D : ∀ k : Fin 3, A k ∈ D := fun k ↦ by
    change @dist S2 ms.toDist (A k) A₀ < R
    rw [@dist_comm S2 ms.toPseudoMetricSpace, hdist_Ak k]
    dsimp only [R]
    linarith [Real.pi_pos]
  have hA_ne : ∀ k : Fin 3, A k ≠ A₀ := fun k h ↦ by
    have hd := hdist_Ak k
    rw [h, @dist_self S2 ms.toPseudoMetricSpace] at hd
    linarith [Real.pi_pos]
  have hA_inj : Function.Injective A := fun i j hij ↦ by
    have h1 := hU₀.injOn (hv_mem i) (hv_mem j) hij
    exact hu_inj (smul_right_injective (TangentSpace (𝓡 2) A₀) hpi6_pos.ne' h1)
  have hsum_zero :
      ∑ i : Fin 3, (1 : ℝ) •
        (‖riemannianLog (𝓡 2) S2 A₀ (Metric.ball 0 I_rad) (A i)‖⁻¹ •
          riemannianLog (𝓡 2) S2 A₀ (Metric.ball 0 I_rad) (A i)) = 0 := by
    have hterm : ∀ i : Fin 3,
        (1 : ℝ) • (‖riemannianLog (𝓡 2) S2 A₀ (Metric.ball 0 I_rad) (A i)‖⁻¹ •
          riemannianLog (𝓡 2) S2 A₀ (Metric.ball 0 I_rad) (A i)) = u i := fun i ↦ by
      rw [one_smul, hlog i, norm_smul, Real.norm_of_nonneg hpi6_pos.le, hu_norm i, mul_one,
        smul_smul, inv_mul_cancel₀ hpi6_pos.ne', one_smul]
    simp only [hterm, Fin.sum_univ_three]
    exact hu_sum
  have hAi_ball : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      A i ∈ @Metric.ball S2 ms.toPseudoMetricSpace A₀ I_rad := fun i _ ↦ by
    change @dist S2 ms.toDist (A i) A₀ < I_rad
    rw [@dist_comm S2 ms.toPseudoMetricSpace, hdist_Ak i]
    dsimp only [I_rad]
    linarith [Real.pi_pos]
  have hA₀_ball : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      A₀ ∈ @Metric.ball S2 ms.toPseudoMetricSpace (A i) I_rad := fun i _ ↦ by
    change @dist S2 ms.toDist A₀ (A i) < I_rad
    rw [hdist_Ak i]
    dsimp only [I_rad]
    linarith [Real.pi_pos]
  have heq : @IsSurfaceDALEquilibrium (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanSpace ℝ (Fin 2)) _
      S2 (Fin 3) ms.toPseudoMetricSpace _ (𝓡 2) Finset.univ (fun _ ↦ 1) A A₀ :=
    (@isSurfaceDALEquilibrium_iff_sum_smul_unit_riemannianLog_eq_zero
      (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
      S2 (Fin 3) ms _ _ _ _ hriem Finset.univ (fun _ ↦ 1) A A₀ I_rad (fun _ ↦ I_rad)
      hU₀ hAi_ball (fun i _ ↦ hA_ne i) (fun i _ ↦ hUi i) hA₀_ball).mpr hsum_zero
  refine ⟨A₀, A₀, R, I_rad, D, A, by rw [finrank_euclideanSpace_fin], hφ, hcomp, hriem,
    Subset.rfl, by dsimp only [R, I_rad]; linarith [Real.pi_pos],
    injectivityRadius_sphere_two.ge,
    @Metric.mem_ball_self S2 ms.toPseudoMetricSpace A₀ R hpi4_pos,
    fun i ↦ ⟨hA_mem_D i, hA_ne i⟩, hA_inj, heq, hsum_zero⟩

/-- **Errata counterexample to `main.tex:194–195` (`R = I = inj(M)`).**
On the round unit 2-sphere `S² ⊂ ℝ³` equipped with its intrinsic Riemannian metric, the global
injectivity radius is `I = π`, the open disk `B(X, π)` centered at the North pole `X = (0, 0, 1)`
is bounded and connected, and the equatorial antipodal points `A₀ = (1, 0, 0)` and
`A₁ = (-1, 0, 0)` both belong to `B(X, π)` (each at distance `π / 2 < π` from `X`). Nevertheless:
1. `dist A₀ A₁ = π`,
2. `A₁ ∉ exp_{A₀} '' Metric.ball 0 π` (so `exp_{A₀}^{-1}(A₁)` is undefined on the open normal ball
   of radius `inj(S²) = π`), and
3. there exist two distinct minimizing geodesics `γ₁ ≠ γ₂` on `[0, π]` joining `A₀` to `A₁`
   (passing through `(0, 0, 1)` and `(0, 0, -1)` at `t = π / 2`). -/
theorem sphere_two_inj_ball_counterexample :
    let S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : ConnectedSpace S2 := TauCeti.connectedSpace_sphere (n := 2)
    let ms : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
    let X : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩
    let A₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let A₁ : S2 := -A₀
    @injectivityRadius (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2)
        S2 ms _ _ _ _ = ENNReal.ofReal Real.pi ∧
      @Bornology.IsBounded S2 ms.toPseudoMetricSpace.toBornology
        (@Metric.ball S2 ms.toPseudoMetricSpace X Real.pi) ∧
      IsConnected (@Metric.ball S2 ms.toPseudoMetricSpace X Real.pi) ∧
      @dist S2 ms.toDist A₀ X = Real.pi / 2 ∧
      @dist S2 ms.toDist A₁ X = Real.pi / 2 ∧
      A₀ ∈ @Metric.ball S2 ms.toPseudoMetricSpace X Real.pi ∧
      A₁ ∈ @Metric.ball S2 ms.toPseudoMetricSpace X Real.pi ∧
      @dist S2 ms.toDist A₀ A₁ = Real.pi ∧
      A₁ ∉ riemannianExp (𝓡 2) S2 A₀ '' Metric.ball 0 Real.pi ∧
      ∃ γ₁ γ₂ : ℝ → S2,
        γ₁ ≠ γ₂ ∧
        γ₁ 0 = A₀ ∧ γ₁ Real.pi = A₁ ∧
        γ₂ 0 = A₀ ∧ γ₂ Real.pi = A₁ ∧
        γ₁ (Real.pi / 2) = X ∧ γ₂ (Real.pi / 2) = -X ∧
        IsGeodesicCurveOn (𝓡 2) γ₁ (Icc 0 Real.pi) ∧
        IsGeodesicCurveOn (𝓡 2) γ₂ (Icc 0 Real.pi) ∧
        Manifold.pathELength (𝓡 2) γ₁ 0 Real.pi = Manifold.riemannianEDist (𝓡 2) A₀ A₁ ∧
        Manifold.pathELength (𝓡 2) γ₂ 0 Real.pi = Manifold.riemannianEDist (𝓡 2) A₀ A₁ := by
  let S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hF : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hConn : ConnectedSpace S2 := TauCeti.connectedSpace_sphere (n := 2)
  let ms : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
  have hriem : @IsRiemannianManifold (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanSpace ℝ (Fin 2)) _
      (𝓡 2) S2 _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 2) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  let X : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩
  let A₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let A₁ : S2 := -A₀
  have hdist_eq : ∀ x y : S2,
      @dist S2 ms.toDist x y = (Manifold.riemannianEDist (𝓡 2) x y).toReal := fun x y ↦
    @dist_edist S2 ms.toPseudoMetricSpace x y
  have hball_bdd : @Bornology.IsBounded S2 ms.toPseudoMetricSpace.toBornology
      (@Metric.ball S2 ms.toPseudoMetricSpace X Real.pi) :=
    @Metric.isBounded_ball S2 X Real.pi ms.toPseudoMetricSpace
  have hball_conn : IsConnected (@Metric.ball S2 ms.toPseudoMetricSpace X Real.pi) := by
    have hUX : IsNormalDomain (𝓡 2) S2 X (Metric.ball 0 Real.pi) :=
      TauCeti.isNormalDomain_ball_unitSphere X Real.pi_pos le_rfl
    have himg : riemannianExp (𝓡 2) S2 X '' Metric.ball 0 Real.pi =
        @Metric.ball S2 ms.toPseudoMetricSpace X Real.pi := by
      have he := @IsNormalDomain.image_riemannianExp_ball (EuclideanSpace ℝ (Fin 2)) _ _
        (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) S2 ms.toEMetricSpace _ _ _ _ _ _ X
        (Metric.ball 0 Real.pi) Real.pi hriem hUX Subset.rfl
      rw [he]
      ext q
      change @edist S2 ms.toEDist q X < ENNReal.ofReal Real.pi ↔ @dist S2 ms.toDist q X < Real.pi
      rw [@edist_dist S2 ms.toPseudoMetricSpace q X,
        ENNReal.ofReal_lt_ofReal_iff Real.pi_pos]
    have hcont : ContinuousOn (riemannianExp (𝓡 2) S2 X) (Metric.ball 0 Real.pi) := fun w hw ↦
      (contMDiffAt_riemannianExp (hUX.subset_expDomain hw)).continuousAt.continuousWithinAt
    rw [← himg]
    exact ((convex_ball (0 : TangentSpace (𝓡 2) X) Real.pi).isConnected
      (Metric.nonempty_ball.mpr Real.pi_pos)).image _ hcont
  have hA₀X_inner : inner ℝ (A₀ : EuclideanSpace ℝ (Fin 3)) (X : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp [A₀, X, EuclideanSpace.inner_single_left]
  have hA₁X_inner : inner ℝ (A₁ : EuclideanSpace ℝ (Fin 3)) (X : EuclideanSpace ℝ (Fin 3)) = 0 := by
    change inner ℝ (-(A₀ : EuclideanSpace ℝ (Fin 3))) (X : EuclideanSpace ℝ (Fin 3)) = 0
    rw [inner_neg_left, hA₀X_inner, neg_zero]
  have hA₀negX_inner :
      inner ℝ (A₀ : EuclideanSpace ℝ (Fin 3)) ((-X : S2) : EuclideanSpace ℝ (Fin 3)) = 0 := by
    change inner ℝ (A₀ : EuclideanSpace ℝ (Fin 3)) (-(X : EuclideanSpace ℝ (Fin 3))) = 0
    rw [inner_neg_right, hA₀X_inner, neg_zero]
  have hdist_A₀X : @dist S2 ms.toDist A₀ X = Real.pi / 2 := by
    rw [hdist_eq, TauCeti.Manifold.riemannianEDist_sphere_eq_arccos (m := 2) (by omega) A₀ X,
      hA₀X_inner, Real.arccos_zero, ENNReal.toReal_ofReal (by positivity)]
  have hdist_A₁X : @dist S2 ms.toDist A₁ X = Real.pi / 2 := by
    rw [hdist_eq, TauCeti.Manifold.riemannianEDist_sphere_eq_arccos (m := 2) (by omega) A₁ X,
      hA₁X_inner, Real.arccos_zero, ENNReal.toReal_ofReal (by positivity)]
  have hed_A₀A₁ : Manifold.riemannianEDist (𝓡 2) A₀ A₁ = ENNReal.ofReal Real.pi :=
    TauCeti.riemannianEDist_neg_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by omega) A₀
  have hdist_A₀A₁ : @dist S2 ms.toDist A₀ A₁ = Real.pi := by
    rw [hdist_eq, hed_A₀A₁, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hnot_mem : A₁ ∉ riemannianExp (𝓡 2) S2 A₀ '' Metric.ball 0 Real.pi := by
    rintro ⟨v, hv, hveq⟩
    have hU₀ : IsNormalDomain (𝓡 2) S2 A₀ (Metric.ball 0 Real.pi) :=
      TauCeti.isNormalDomain_ball_unitSphere A₀ Real.pi_pos le_rfl
    have h := @IsNormalDomain.dist_riemannianExp_eq_of_mem_ball (EuclideanSpace ℝ (Fin 2)) _ _
      (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _ _ S2 ms _ _ _ _ hriem A₀ (Metric.ball 0 Real.pi)
      Real.pi v hU₀ Subset.rfl hv
    rw [hveq, hdist_A₀A₁] at h
    exact (mem_ball_zero_iff.mp hv).ne' h
  let γ₁ : ℝ → S2 := TauCeti.sphereGreatCircle A₀ X hA₀X_inner
  let γ₂ : ℝ → S2 := TauCeti.sphereGreatCircle A₀ (-X) hA₀negX_inner
  have hγ₁_ne : γ₁ ≠ γ₂ := by
    intro h
    have hmid := congrFun h (Real.pi / 2)
    dsimp only [γ₁, γ₂] at hmid
    rw [TauCeti.sphereGreatCircle_pi_div_two, TauCeti.sphereGreatCircle_pi_div_two] at hmid
    have h2 := congrArg (fun p : S2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 2) hmid
    have hX2 : (X : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by simp [X]
    have hnegX2 : ((-X : S2) : EuclideanSpace ℝ (Fin 3)) 2 = -1 := by
      change (-(X : EuclideanSpace ℝ (Fin 3))) 2 = -1
      simp [X]
    rw [hX2, hnegX2] at h2
    linarith
  have hγ₁_geo : IsGeodesicCurveOn (𝓡 2) γ₁ (Icc 0 Real.pi) :=
    (isGeodesicCurveOn_univ.mpr (TauCeti.isGeodesicCurve_sphereGreatCircle A₀ X hA₀X_inner)).mono
      (uniqueDiffOn_Icc Real.pi_pos) (subset_univ _)
  have hγ₂_geo : IsGeodesicCurveOn (𝓡 2) γ₂ (Icc 0 Real.pi) :=
    (isGeodesicCurveOn_univ.mpr
      (TauCeti.isGeodesicCurve_sphereGreatCircle A₀ (-X) hA₀negX_inner)).mono
      (uniqueDiffOn_Icc Real.pi_pos) (subset_univ _)
  have hlen1 : Manifold.pathELength (𝓡 2) γ₁ 0 Real.pi = Manifold.riemannianEDist (𝓡 2) A₀ A₁ := by
    rw [hed_A₀A₁]
    simpa only [sub_zero] using
      (pathELength_eq_of_norm_curveVelocity_eq_one (I := 𝓡 2) (a := 0) (b := Real.pi)
        (fun t _ ↦ TauCeti.norm_curveVelocity_sphereGreatCircle A₀ X hA₀X_inner t))
  have hlen2 : Manifold.pathELength (𝓡 2) γ₂ 0 Real.pi = Manifold.riemannianEDist (𝓡 2) A₀ A₁ := by
    rw [hed_A₀A₁]
    simpa only [sub_zero] using
      (pathELength_eq_of_norm_curveVelocity_eq_one (I := 𝓡 2) (a := 0) (b := Real.pi)
        (fun t _ ↦ TauCeti.norm_curveVelocity_sphereGreatCircle A₀ (-X) hA₀negX_inner t))
  refine ⟨injectivityRadius_sphere_two, hball_bdd, hball_conn, hdist_A₀X, hdist_A₁X,
    (by change @dist S2 ms.toDist A₀ X < Real.pi; rw [hdist_A₀X]; linarith [Real.pi_pos]),
    (by change @dist S2 ms.toDist A₁ X < Real.pi; rw [hdist_A₁X]; linarith [Real.pi_pos]),
    hdist_A₀A₁, hnot_mem, γ₁, γ₂, hγ₁_ne,
    TauCeti.sphereGreatCircle_zero A₀ X hA₀X_inner,
    (by simpa only [zero_add, TauCeti.sphereGreatCircle_zero] using
      TauCeti.antiperiodic_sphereGreatCircle A₀ X hA₀X_inner 0),
    TauCeti.sphereGreatCircle_zero A₀ (-X) hA₀negX_inner,
    (by simpa only [zero_add, TauCeti.sphereGreatCircle_zero] using
      TauCeti.antiperiodic_sphereGreatCircle A₀ (-X) hA₀negX_inner 0),
    TauCeti.sphereGreatCircle_pi_div_two A₀ X hA₀X_inner,
    TauCeti.sphereGreatCircle_pi_div_two A₀ (-X) hA₀negX_inner,
    hγ₁_geo, hγ₂_geo, hlen1, hlen2⟩

end SphereTwoWitnessAndErrata

end Papers.arxiv_2307_05737

end
