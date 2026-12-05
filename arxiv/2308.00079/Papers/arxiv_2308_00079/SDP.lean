module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Kenis, Emanuel Laude, Panagiotis
   Patrinos, "Convex relaxations for large-scale graphically structured nonconvex problems with
   spherical constraints: An optimal transport approach", arXiv:2308.00079,
   https://arxiv.org/abs/2308.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2308_00079.Basic
public import Papers.arxiv_2308_00079.Defs
public import Papers.arxiv_2308_00079.DegreeOne
public import Papers.arxiv_2308_00079.Duality

import PaperLib.AlgebraicTopology.Sphere.HairyBall
import PaperLib.Geometry.Riemannian.SphereSobolev.Stereographic
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Degree-1 Relative Error, SDP Algebraic Reformulations, and Non-Vacuity Witness

This file formalizes the Section 3.3 degree-1 relative error remark (`content.tex:452-454`) and
Section 4 (SDP algebraic reformulations, Hairy Ball obstruction, and ball-constraint remark,
`content.tex:458-527`) of Kenis, Laude, and Patrinos (2023), *Convex relaxations for large-scale
graphically structured nonconvex problems with spherical constraints: An optimal transport
approach* (`arXiv:2308.00079`), together with a concrete joint non-vacuity witness on `S^1`,
using only standard Lean axioms:

* `sphere_chord_eq_two_mul_sin`, `sphere_chord_div_geodesic_eq_sinc`,
  `degree_one_ot_dirac_eq_chord` (Remark, `content.tex:452-454`): exact degree-1 approximation
  of `OT_{d_g}(δ_x, δ_y)` and relative error `sin(θ / 2) / (θ / 2)`.
* `neg_probSupportFun_eq_iInf_and_iSup` (§4.1), `inner_proj_eq_inner_factor`,
  `norm_sq_eq_norm_sq_factor_of_proj_eq`, `norm_le_iff_forall_sphere_sub_inner_nonneg` (§4.2),
  `not_exists_continuous_tangent_frame_evenSphere` (Hairy Ball remark, `content.tex:491-493`),
  and `ball_constraint_nonneg_of_mem_sphere` (Ball constraint remark, `content.tex:517-519`).
* `nonvacuity_witness_circle_tree`: concrete non-degenerate witness on `S^1` satisfying the
  hypotheses of Theorems 2.1, 2.2, 2.4, Corollary 2.5, and Theorem 3.7 simultaneously.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology RealInnerProductSpace Matrix
open MeasureTheory Set Filter

namespace Papers.arxiv_2308_00079

/-! ### Part 1: Relative Error for the Degree-1 Case (Remark, `content.tex:452-454`) -/

section RelativeErrorRemark

/-- Chord length on `S^m` equals `2 * sin(θ / 2)` where `θ = sphereDist x y`
(`content.tex:452-454`). -/
theorem sphere_chord_eq_two_mul_sin {m : ℕ}
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - (y : EuclideanSpace ℝ (Fin (m + 1)))‖ =
      2 * Real.sin (TauCeti.sphereDist x y / 2) :=
  TauCeti.norm_sub_eq_two_mul_sin x y

/-- Relative approximation ratio for the degree-1 relaxation between two distinct points on `S^m`:
`‖x - y‖ / θ = sin(θ / 2) / (θ / 2)` (`content.tex:452-454`). -/
theorem sphere_chord_div_geodesic_eq_sinc {m : ℕ}
    {x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hθ : 0 < TauCeti.sphereDist x y) :
    ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - (y : EuclideanSpace ℝ (Fin (m + 1)))‖ /
        TauCeti.sphereDist x y =
      Real.sin (TauCeti.sphereDist x y / 2) / (TauCeti.sphereDist x y / 2) := by
  rw [sphere_chord_eq_two_mul_sin x y]; field_simp [hθ.ne']

/-- For two Dirac masses `δ_x, δ_y` on `S^m` (`1 ≤ m`), `OT_{d_g}(δ_x, δ_y) = sphereDist x y`
while the degree-1 `1`-Lipschitz dual approximation equals the Euclidean chord `‖x - y‖`
(`content.tex:452-454`). -/
theorem degree_one_ot_dirac_eq_chord {m : ℕ} (hm : 1 ≤ m)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    otCost (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ TauCeti.sphereDist p.1 p.2)
      ⟨Measure.dirac x, inferInstance⟩ ⟨Measure.dirac y, inferInstance⟩ =
      (TauCeti.sphereDist x y : EReal) ∧
    (⨆ (φ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ℝ))
      (_ : IsPolyOfDegreeLe 1 φ)
      (_ : IsOneLipschitz (fun p ↦ TauCeti.sphereDist p.1 p.2) φ),
      ((φ x - φ y : ℝ) : EReal)) =
      (‖(x : EuclideanSpace ℝ (Fin (m + 1))) - (y : EuclideanSpace ℝ (Fin (m + 1)))‖ : EReal) := by
  refine ⟨otCost_dirac x y, le_antisymm ?_ ?_⟩
  · refine iSup_le fun φ ↦ iSup_le fun hpoly ↦ iSup_le fun hlip ↦ ?_
    obtain ⟨w, c, hφ⟩ := isPolyOfDegreeLe_one_iff.mp hpoly
    have hw : ‖w‖ ≤ 1 := (isOneLipschitz_sphereDist_affine_iff hm w c).mp (by
      rw [isOneLipschitz_iff]; intro a b; rw [← hφ a, ← hφ b]
      exact isOneLipschitz_iff.mp hlip a b)
    rw [EReal.coe_le_coe_iff, hφ x, hφ y]
    have hdiff : (⟪w, (x : EuclideanSpace ℝ (Fin (m + 1)))⟫ + c) -
        (⟪w, (y : EuclideanSpace ℝ (Fin (m + 1)))⟫ + c) =
        ⟪w, (x : EuclideanSpace ℝ (Fin (m + 1))) - (y : EuclideanSpace ℝ (Fin (m + 1)))⟫ := by
      rw [inner_sub_right]; ring
    rw [hdiff]
    exact (real_inner_le_norm _ _).trans (by
      simpa using mul_le_mul_of_nonneg_right hw (norm_nonneg
        ((x : EuclideanSpace ℝ (Fin (m + 1))) - (y : EuclideanSpace ℝ (Fin (m + 1))))))
  · let dxy : EuclideanSpace ℝ (Fin (m + 1)) :=
      (x : EuclideanSpace ℝ (Fin (m + 1))) - (y : EuclideanSpace ℝ (Fin (m + 1)))
    let w : EuclideanSpace ℝ (Fin (m + 1)) := if dxy = 0 then 0 else ‖dxy‖⁻¹ • dxy
    have hw : ‖w‖ ≤ 1 := by
      dsimp only [w]; split_ifs with h0
      · simp
      · have hpos : 0 < ‖dxy‖ := norm_pos_iff.mpr h0
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    let φ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ℝ) :=
      ⟨fun z ↦ ⟪w, (z : EuclideanSpace ℝ (Fin (m + 1)))⟫,
        continuous_const.inner continuous_subtype_val⟩
    have hpoly : IsPolyOfDegreeLe 1 φ :=
      isPolyOfDegreeLe_one_iff.mpr ⟨w, 0, fun z ↦ by simp [φ]⟩
    have hlip : IsOneLipschitz (fun p ↦ TauCeti.sphereDist p.1 p.2) φ := by
      simpa [φ] using (isOneLipschitz_sphereDist_affine_iff hm w 0).mpr hw
    refine le_trans (le_of_eq ?_)
      (le_iSup_of_le φ (le_iSup_of_le hpoly (le_iSup_of_le hlip le_rfl)))
    congr 1
    change ‖dxy‖ =
      ⟪w, (x : EuclideanSpace ℝ (Fin (m + 1)))⟫ - ⟪w, (y : EuclideanSpace ℝ (Fin (m + 1)))⟫
    rw [← inner_sub_right]; change ‖dxy‖ = ⟪w, dxy⟫
    dsimp only [w]; split_ifs with h0
    · simp [h0]
    · have hpos : 0 < ‖dxy‖ := norm_pos_iff.mpr h0
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]; field_simp [hpos.ne']

end RelativeErrorRemark

/-! ### Part 2: Section 4 — SDP Algebraic Reformulations & Remarks -/

section SDPReformulations

/-- **Support function reformulation** (`content.tex` §4.1, lines 464–472): for a continuous
function `p : C(Ω, ℝ)` on compact nonempty `Ω`,
`-σ_{𝒫(Ω)}(-p) = inf_{x ∈ Ω} p(x) = sup {ζ ∈ ℝ : ∀ x ∈ Ω, ζ ≤ p(x)}`. -/
theorem neg_probSupportFun_eq_iInf_and_iSup {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω] (p : C(Ω, ℝ)) :
    -probSupportFun (fun x ↦ -p x) = (⨅ x : Ω, (p x : EReal)) ∧
      (⨅ x : Ω, (p x : EReal)) = ⨆ (ζ : ℝ) (_ : ∀ x : Ω, ζ ≤ p x), (ζ : EReal) := by
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc p.continuous.lowerSemicontinuous
  have hinf_eq : (⨅ x : Ω, (p x : EReal)) = (p x₀ : EReal) :=
    le_antisymm (iInf_le _ x₀) (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (hx₀ x))
  constructor
  · have h1 := neg_probSupportFun_eq_negSupportReal (0 : C(Ω, ℝ)) p.continuous.lowerSemicontinuous
    have hfun : (fun x : Ω ↦ (0 : C(Ω, ℝ)) x - p x) = fun x ↦ -p x := by ext x; simp
    rw [hfun, negSupportReal_def] at h1
    rw [h1, hinf_eq]; congr 1
    have hsub : (fun x : Ω ↦ p x - (0 : C(Ω, ℝ)) x) = fun x ↦ p x := by ext x; simp
    rw [hsub]
    exact le_antisymm (ciInf_le ⟨p x₀, forall_mem_range.mpr hx₀⟩ x₀) (le_ciInf hx₀)
  · rw [hinf_eq]
    exact le_antisymm (le_iSup_of_le (p x₀) (le_iSup_of_le hx₀ le_rfl))
      (iSup₂_le fun ζ hζ ↦ EReal.coe_le_coe_iff.mpr (hζ x₀))

/-- **Orthogonal projection factorization identity** (`content.tex` §4.2,
`eq:projection_matrix_and_Orthonormal_basis`, line 488): for symmetric idempotent `P = J Jᵀ`,
`⟪P v, P w⟫ = ⟪P v, w⟫ = ⟪Jᵀ v, Jᵀ w⟫`. -/
theorem inner_proj_eq_inner_factor {M p : ℕ}
    (P : Matrix (Fin M) (Fin M) ℝ) (J : Matrix (Fin M) (Fin p) ℝ)
    (hP_symm : P.IsSymm) (hP_idem : P * P = P) (hfact : P = J * Jᵀ)
    (v w : EuclideanSpace ℝ (Fin M)) :
    ⟪Matrix.toEuclideanLin P v, Matrix.toEuclideanLin P w⟫ =
        ⟪Matrix.toEuclideanLin P v, w⟫ ∧
      ⟪Matrix.toEuclideanLin P v, w⟫ =
        ⟪Matrix.toEuclideanLin Jᵀ v, Matrix.toEuclideanLin Jᵀ w⟫ := by
  have hinner_mat : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
      (u : EuclideanSpace ℝ (Fin b)) (z : EuclideanSpace ℝ (Fin a)),
      ⟪Matrix.toEuclideanLin A u, z⟫ = (A *ᵥ u.ofLp) ⬝ᵥ z.ofLp := by
    intro a b A u z
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct, Matrix.toLpLin_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h1 : ⟪Matrix.toEuclideanLin P v, Matrix.toEuclideanLin P w⟫ =
      ⟪Matrix.toEuclideanLin P v, w⟫ := by
    rw [hinner_mat, hinner_mat]
    calc (P *ᵥ v.ofLp) ⬝ᵥ (P *ᵥ w.ofLp)
        = ((P *ᵥ v.ofLp) ᵥ* P) ⬝ᵥ w.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = ((P *ᵥ v.ofLp) ᵥ* Pᵀ) ⬝ᵥ w.ofLp := by rw [hP_symm.eq]
      _ = (P *ᵥ (P *ᵥ v.ofLp)) ⬝ᵥ w.ofLp := by rw [Matrix.vecMul_transpose]
      _ = ((P * P) *ᵥ v.ofLp) ⬝ᵥ w.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = (P *ᵥ v.ofLp) ⬝ᵥ w.ofLp := by rw [hP_idem]
  have h2 : ⟪Matrix.toEuclideanLin P v, w⟫ =
      ⟪Matrix.toEuclideanLin Jᵀ v, Matrix.toEuclideanLin Jᵀ w⟫ := by
    rw [hinner_mat, hinner_mat]
    calc (P *ᵥ v.ofLp) ⬝ᵥ w.ofLp
        = ((J * Jᵀ) *ᵥ v.ofLp) ⬝ᵥ w.ofLp := by rw [hfact]
      _ = (J *ᵥ (Jᵀ *ᵥ v.ofLp)) ⬝ᵥ w.ofLp := by rw [← Matrix.mulVec_mulVec]
      _ = w.ofLp ⬝ᵥ (J *ᵥ (Jᵀ *ᵥ v.ofLp)) := dotProduct_comm _ _
      _ = (w.ofLp ᵥ* J) ⬝ᵥ (Jᵀ *ᵥ v.ofLp) := Matrix.dotProduct_mulVec _ _ _
      _ = (Jᵀ *ᵥ w.ofLp) ⬝ᵥ (Jᵀ *ᵥ v.ofLp) := by rw [← Matrix.mulVec_transpose]
      _ = (Jᵀ *ᵥ v.ofLp) ⬝ᵥ (Jᵀ *ᵥ w.ofLp) := dotProduct_comm _ _
  exact ⟨h1, h2⟩

/-- **Tangent norm preservation under orthogonal projection factorization** (`content.tex` §4.2,
line 496): if `P v = v` and `P = J Jᵀ` is symmetric idempotent, then `‖v‖^2 = ‖Jᵀ v‖^2`. -/
theorem norm_sq_eq_norm_sq_factor_of_proj_eq {M p : ℕ}
    (P : Matrix (Fin M) (Fin M) ℝ) (J : Matrix (Fin M) (Fin p) ℝ)
    (hP_symm : P.IsSymm) (hP_idem : P * P = P) (hfact : P = J * Jᵀ)
    {v : EuclideanSpace ℝ (Fin M)} (hv : Matrix.toEuclideanLin P v = v) :
    ‖v‖ ^ 2 = ‖Matrix.toEuclideanLin Jᵀ v‖ ^ 2 := by
  have h2 := (inner_proj_eq_inner_factor P J hP_symm hP_idem hfact v v).2
  rwa [hv, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2

/-- **Dual-norm sphere reformulation of the manifold gradient inequality** (`content.tex` §4.2,
`eq:manifold_gradient_inequality`, line 511): for `1 ≤ p`, `g ∈ ℝ^p`, and `L : ℝ`,
`‖g‖ ≤ L ↔ ∀ ξ ∈ S^{p-1}, 0 ≤ L - ⟪ξ, g⟫`. -/
theorem norm_le_iff_forall_sphere_sub_inner_nonneg {p : ℕ} (hp : 1 ≤ p)
    (g : EuclideanSpace ℝ (Fin p)) (L : ℝ) :
    ‖g‖ ≤ L ↔
      ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        0 ≤ L - ⟪(ξ : EuclideanSpace ℝ (Fin p)), g⟫ := by
  constructor
  · intro hL ξ
    have hξ : ‖(ξ : EuclideanSpace ℝ (Fin p))‖ = 1 := by simp
    have hinner : ⟪(ξ : EuclideanSpace ℝ (Fin p)), g⟫ ≤ L :=
      (real_inner_le_norm _ _).trans (by rw [hξ, one_mul]; exact hL)
    linarith
  · intro h
    by_cases hg : g = 0
    · subst hg
      let e0 : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, by omega⟩ 1
      have h0 := h ⟨e0, by simp [e0]⟩
      simp at h0; simpa using h0
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
      let ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
        ⟨‖g‖⁻¹ • g, by
          simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hg_pos), inv_mul_cancel₀ hg_pos.ne']⟩
      have hξ := h ξ
      have hinner : ⟪(ξ : EuclideanSpace ℝ (Fin p)), g⟫ = ‖g‖ := by
        simp only [ξ, real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
        field_simp [hg_pos.ne']
      linarith

/-- **Hairy Ball obstruction to polynomial/continuous orthonormal tangent frames on `S^{2m}`**
(Remark, `content.tex:491-493`): for any `1 ≤ m`, there does not exist a continuous map
`J : S^{2m} → ℝ^{(2m+1) × 2m}` factoring the orthogonal tangent-space projection
`J(x) J(x)ᵀ = I - x xᵀ` for all `x ∈ S^{2m}`. -/
theorem not_exists_continuous_tangent_frame_evenSphere {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ J : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 →
        Matrix (Fin (2 * m + 1)) (Fin (2 * m)) ℝ,
      Continuous J ∧
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
          J x * (J x)ᵀ = 1 - Matrix.vecMulVec x.1.ofLp x.1.ofLp := by
  rintro ⟨J, hJ_cont, hJ_fact⟩
  let j0 : Fin (2 * m) := ⟨0, by omega⟩
  let V : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 →
      EuclideanSpace ℝ (Fin (2 * m + 1)) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ J x i j0)
  have hV_cont : Continuous V :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (continuous_apply j0).comp ((continuous_apply i).comp hJ_cont))
  have hnorm_x : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      x.1.ofLp ⬝ᵥ x.1.ofLp = 1 := fun x ↦ by
    have h1 : ‖(x : EuclideanSpace ℝ (Fin (2 * m + 1)))‖ = 1 := by simp
    have h2 :
        ⟪(x : EuclideanSpace ℝ (Fin (2 * m + 1))), (x : EuclideanSpace ℝ (Fin (2 * m + 1)))⟫ = 1 :=
      by rw [real_inner_self_eq_norm_sq, h1, one_pow]
    rw [PiLp.inner_apply] at h2
    simpa [dotProduct, RCLike.inner_apply, conj_trivial, sq] using h2
  have hV_orth : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      ⟪(x : EuclideanSpace ℝ (Fin (2 * m + 1))), V x⟫ = 0 := by
    intro x
    let w : Fin (2 * m) → ℝ := (J x)ᵀ *ᵥ x.1.ofLp
    have hP_x : (1 - Matrix.vecMulVec x.1.ofLp x.1.ofLp) *ᵥ x.1.ofLp = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hnorm_x x,
        MulOpposite.op_one, one_smul, sub_self]
    have hw_sq : w ⬝ᵥ w = 0 := by
      calc w ⬝ᵥ w
          = ((J x)ᵀ *ᵥ x.1.ofLp) ⬝ᵥ ((J x)ᵀ *ᵥ x.1.ofLp) := rfl
        _ = (J x *ᵥ ((J x)ᵀ *ᵥ x.1.ofLp)) ⬝ᵥ x.1.ofLp := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        _ = ((1 - Matrix.vecMulVec x.1.ofLp x.1.ofLp) *ᵥ x.1.ofLp) ⬝ᵥ x.1.ofLp := by
            rw [Matrix.mulVec_mulVec, hJ_fact x]
        _ = 0 := by rw [hP_x, zero_dotProduct]
    have hw_zero : ∀ j : Fin (2 * m), w j = 0 := fun j ↦ by
      have hsum : ∑ k : Fin (2 * m), (w k) ^ 2 = 0 := by simpa [dotProduct, sq] using hw_sq
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ sq_nonneg (w k))).mp hsum j (Finset.mem_univ j))
    have hinner_eq : ⟪(x : EuclideanSpace ℝ (Fin (2 * m + 1))), V x⟫ = w j0 := by
      rw [PiLp.inner_apply]
      simp only [V, w, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
    rw [hinner_eq, hw_zero j0]
  have hodd : Odd (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))) := by
    rw [finrank_euclideanSpace_fin]; exact ⟨m, rfl⟩
  obtain ⟨x, hx0⟩ := TauCeti.exists_eq_zero_of_isSphereTangentField hodd
    (TauCeti.isSphereTangentField_iff.mpr ⟨hV_cont, hV_orth⟩)
  let P : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
    1 - Matrix.vecMulVec x.1.ofLp x.1.ofLp
  let M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := (J x)ᵀ * J x
  have hP_idem : P * P = P := by
    simp only [P, sub_mul, mul_sub, one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec,
      hnorm_x x, one_smul]
    abel
  have htrP : Matrix.trace P = (2 * m : ℝ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, P, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hdot : ∑ i : Fin (2 * m + 1), x.1.ofLp i * x.1.ofLp i = 1 := hnorm_x x
    rw [hdot]; push_cast; ring
  have htrM : Matrix.trace M = (2 * m : ℝ) := by
    rw [show M = (J x)ᵀ * J x from rfl, Matrix.trace_mul_comm, hJ_fact x]; exact htrP
  have htrMM : Matrix.trace (M * M) = (2 * m : ℝ) := by
    calc Matrix.trace (M * M)
        = Matrix.trace ((J x)ᵀ * ((J x * (J x)ᵀ) * J x)) := by simp only [M, Matrix.mul_assoc]
      _ = Matrix.trace (((J x * (J x)ᵀ) * J x) * (J x)ᵀ) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (P * P) := by simp only [Matrix.mul_assoc, hJ_fact x, P]
      _ = (2 * m : ℝ) := by rw [hP_idem, htrP]
  have hM_symm : Mᵀ = M := by simp [M, Matrix.transpose_mul]
  have htr_diff : Matrix.trace ((1 - M)ᵀ * (1 - M)) = 0 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hM_symm]
    have hexp : (1 - M) * (1 - M) = 1 - M - M + M * M := by noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htrM, htrMM]
    have htr1 : Matrix.trace (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) = (2 * m : ℝ) := by
      simp [Matrix.trace]
    rw [htr1]; ring
  have hM_eq_one : M = 1 := by
    have hsum_zero : ∑ j : Fin (2 * m), ∑ i : Fin (2 * m), ((1 - M) i j) ^ 2 = 0 := by
      rw [← htr_diff, Matrix.trace]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg _)).mp hsum_zero j (Finset.mem_univ j)
    have h0 : (1 - M) i j = 0 := sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ sq_nonneg _)).mp hj i (Finset.mem_univ i))
    simp only [Matrix.sub_apply] at h0; linarith
  have hMj0 : M j0 j0 = 1 := by rw [hM_eq_one]; simp
  have hcol_zero : ∀ i : Fin (2 * m + 1), J x i j0 = 0 := fun i ↦ by
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ v i) hx0
    simpa [V] using hi
  have hMj0_zero : M j0 j0 = 0 := by simp [M, Matrix.mul_apply, hcol_zero]
  linarith

/-- **Ball constraint remark** (`content.tex:517-519`): on the unit sphere `S^m`, the additional
polynomial inequality `R^2 - ‖x‖^2 ≥ 0` holds trivially for every `R ≥ 1`. -/
theorem ball_constraint_nonneg_of_mem_sphere {m : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ R ^ 2 - ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by simp
  rw [hx, one_pow]; nlinarith

end SDPReformulations

/-! ### Part 3: Non-Vacuity Witness on `S^1` -/

section NonVacuity

/-- **Joint non-vacuity witness on `S^1`**: on the unit circle `S^1 ⊆ ℝ^2` with the 2-vertex
directed tree `V = Fin 2`, `E = {(0, 1)}`, non-constant polynomial unary costs `fV 0 x = x_0`,
`fV 1 x = x_1`, and geodesic pairwise distance `TauCeti.sphereDist`, the hypotheses of
Theorem 2.1 (`IsDirectedTree`), Theorem 2.2 (strong duality & primal attainment), Theorem 2.4
(`HasProdModulusOfContinuity`), Corollary 2.5 (metric duality & attainment), and Theorem 3.7
(general and metric degree-1 relaxations) are jointly satisfied. -/
theorem nonvacuity_witness_circle_tree :
    let E : Finset (Fin 2 × Fin 2) := {(0, 1)}
    let fV : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
      fun u x ↦ if u = 0 then (x : EuclideanSpace ℝ (Fin 2)) 0 else (x : EuclideanSpace ℝ (Fin 2)) 1
    let d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
      fun p ↦ TauCeti.sphereDist p.1 p.2
    IsDirectedTree E ∧
      (∃ x y, fV 0 x ≠ fV 0 y) ∧
      (∀ u, LowerSemicontinuous (fV u)) ∧
      Continuous d ∧
      HasProdModulusOfContinuity d id d ∧
      localMarginalVal E fV (fun _ ↦ d) = metricDualVal E fV d ∧
      metricPolyDualVal E fV d 1 =
        ⨅ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
          (∑ u : Fin 2, biconj (fV u) (x u) + ∑ e ∈ E, (‖x e.1 - x e.2‖ : EReal)) := by
  intro E fV d
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have htree : IsDirectedTree E := by
    rw [isDirectedTree_iff]
    refine ⟨by decide, by decide, ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, fun u p hp ↦ ?_⟩⟩
    · fin_cases u <;> fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [E, underlyingSimpleGraph_adj])
      · exact SimpleGraph.Adj.reachable (by simp [E, underlyingSimpleGraph_adj])
      · exact SimpleGraph.Reachable.refl _
    · have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
      have hlen : 3 ≤ p.length := hp.three_le_length
      have hlen_le : p.support.tail.length ≤ Fintype.card (Fin 2) := hp.support_nodup.length_le_card
      have htail : p.support.tail.length = p.length := by simp [SimpleGraph.Walk.length_support]
      omega
  have hnonconst : ∃ x y, fV 0 x ≠ fV 0 y := by
    refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 1 1, by simp⟩, ?_⟩
    simp [fV]
  have hfV : ∀ u, LowerSemicontinuous (fV u) := fun u ↦ by
    fin_cases u
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
        continuous_subtype_val).lowerSemicontinuous
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
        continuous_subtype_val).lowerSemicontinuous
  have hd_cont : Continuous d := TauCeti.continuous_sphereDist
  have hd_mod : HasProdModulusOfContinuity d id d := by
    rw [hasProdModulusOfContinuity_iff]
    refine ⟨monotoneOn_id, continuousAt_id, rfl, fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
    · dsimp only [id, d]
      exact abs_le.mpr
        ⟨by linarith [PaperLib.sphereDist_triangle x₂ x₁ y, TauCeti.sphereDist_symm x₂ x₁],
          by linarith [PaperLib.sphereDist_triangle x₁ x₂ y]⟩
    · dsimp only [id, d]
      exact abs_le.mpr
        ⟨by linarith [PaperLib.sphereDist_triangle x y₁ y₂],
          by linarith [PaperLib.sphereDist_triangle x y₂ y₁, TauCeti.sphereDist_symm y₂ y₁]⟩
  exact ⟨htree, hnonconst, hfV, hd_cont, hd_mod,
    (metric_duality_and_attainment E d hd_cont TauCeti.sphereDist_self
      TauCeti.sphereDist_symm PaperLib.sphereDist_triangle hfV).1,
    degree_one_relaxation_metric (m := 1) le_rfl E hfV⟩

end NonVacuity

end Papers.arxiv_2308_00079

end
