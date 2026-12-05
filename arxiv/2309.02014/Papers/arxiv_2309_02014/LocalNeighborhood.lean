module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_02014.QuadraticRegularity

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Strong

/-!
# Sufficient Conditions for Quadratic Regularity and Local Neighborhoods

Sufficient conditions for quadratic regularity (`proposition:QuadRegConds`, items 1–2), local
Hessian-ellipsoidal neighborhoods `localNbhd` (`theory.tex` line 648), convexity, Euclidean radius
and diameter bounds, local quadratic regularity (`lem:sksvrg_local_basic_lemmas` item 1),
monotonicity/contraction inclusions, and the concrete `Fin 2` witness.

## Main declarations

* `Papers.arxiv_2309_02014.smul_one_le_hessianMatrix_of_strongConvexOn`,
  `hessianMatrix_bounds_of_strongConvexOn_of_hasLipschitzGrad`, `posDef_of_smul_one_le`,
  `smul_norm_sq_le_quadNormSq_hessianMatrix_of_strongConvexOn`,
  `quadNormSq_hessianMatrix_le_of_lipschitzGradOn`
* `Papers.arxiv_2309_02014.isQuadRegular_of_smooth_strongConvex`,
  `isQuadRegular_of_lipschitzHessian`
* `Papers.arxiv_2309_02014.localNbhd`, `localNbhd_def`, `mem_localNbhd_iff`,
  `localNbhd_eq_weightedClosedBall`, `self_mem_localNbhd`, `convex_localNbhd`,
  `sub_localNbhd`, `two_thirds_localNbhd_subset`, `mem_localNbhd_of_weightedNorm_le`,
  `isQuadRegular_of_localNbhd_sub`
* `Papers.arxiv_2309_02014.norm_sub_wStar_le_of_mem_localNbhd`,
  `norm_sub_le_of_mem_localNbhd`, `isQuadRegular_on_localNbhd`
* `Papers.arxiv_2309_02014.quadRegular_quadratic_witness_fin_two`,
  `quadRegular_exp_closedBall_witness_fin_two`

## Source correspondence

Formalized from the compiled (`\preprintfalse`) JMLR revision of `arXiv:2309.02014`
(dated `2023-09-05`; distinct from the longer preprint `arXiv:2309.02014v2` cited in
`main.tex:131`):

* `theory.tex` (compiled): `\label{proposition:QuadRegConds}`
  (items 1–2, lines 185–200) and `\label{thm:sksvrg_loc_con}` local neighborhood
  `N_{ε₀}(w_⋆)` (line 648).
* `proofs_appendix.tex` (compiled statement in Appendix A, lines
  598–634; proof at lines 635–684 is `\ifpreprint`-only): `\label{lem:sksvrg_local_basic_lemmas}`
  (item 1, lines 614–617, `isQuadRegular_on_localNbhd`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. Sufficient Conditions for Quadratic Regularity and Local Neighborhood -/

section SufficientConditionsAndLocalNbhd

variable {p : ℕ}

/-- Lower Hessian Loewner bound `μ • 1 ≤ Optimization.hessianMatrix F w` for `μ`-strongly convex
functions. -/
theorem smul_one_le_hessianMatrix_of_strongConvexOn {μ : ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hsc : StrongConvexOn univ μ F) (hdiff : Differentiable ℝ F)
    {w : EuclideanSpace ℝ (Fin p)} (hg : DifferentiableAt ℝ (gradient F) w) :
    μ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F w := by
  have hsym := isSymm_hessianMatrix_of_differentiableAt (Eventually.of_forall fun y ↦ hdiff y) hg
  have hH_deriv : HasFDerivAt (gradient F) (TauCeti.hessianOperator F w) w := by
    rw [← TauCeti.fderiv_gradient]; exact hg.hasFDerivAt
  have hhd : ∀ z, HasFDerivAt F (innerSL ℝ (gradient F z)) z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt.1 (hdiff z).hasGradientAt).congr_fderiv (by ext u; simp)
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hsym.sub (Matrix.isSymm_one.smul μ))) fun x ↦ ?_
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  have hcoer : μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator F w v, v⟫_ℝ := by
    have hpath : HasDerivAt (fun t : ℝ ↦ w + t • v) v (0 : ℝ) := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w
    have hHw0 : HasFDerivAt (gradient F) (TauCeti.hessianOperator F w) (w + (0 : ℝ) • v) := by
      simpa using hH_deriv
    have hd : HasDerivAt (fun t : ℝ ↦ gradient F (w + t • v))
        (TauCeti.hessianOperator F w v) (0 : ℝ) := by
      simpa only [Function.comp_def] using hHw0.comp_hasDerivAt (0 : ℝ) hpath
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (gradient F (w + t • v) - gradient F w))
        (𝓝[>] (0 : ℝ)) (𝓝 (TauCeti.hessianOperator F w v)) := by
      simpa [slope_def_module, zero_add] using hd.tendsto_slope_zero_right
    refine ge_of_tendsto (hslope.inner tendsto_const_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    have h1 := hsc.add_inner_add_half_le_of_hasFDerivAt (hhd w) (w + t • v)
    have h2 := hsc.add_inner_add_half_le_of_hasFDerivAt (hhd (w + t • v)) w
    rw [add_sub_cancel_left] at h1
    rw [show w - (w + t • v) = -(t • v) by abel, inner_neg_right, norm_neg] at h2
    have hmono : μ * (t ^ 2 * ‖v‖ ^ 2) ≤ t * ⟪gradient F (w + t • v) - gradient F w, v⟫_ℝ := by
      have htv : μ * ‖t • v‖ ^ 2 ≤ ⟪gradient F (w + t • v) - gradient F w, t • v⟫_ℝ := by
        rw [inner_sub_left]; linarith
      rwa [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, real_inner_smul_right] at htv
    rw [real_inner_smul_left, le_inv_mul_iff₀ ht]
    exact le_of_mul_le_mul_left (by nlinarith) ht
  have hquad : x ⬝ᵥ (Optimization.hessianMatrix F w - μ • 1) *ᵥ x =
      ⟪TauCeti.hessianOperator F w v, v⟫_ℝ - μ * ‖v‖ ^ 2 := by
    have hq := quadNormSq_eq_dotProduct (Optimization.hessianMatrix F w - μ • 1) v
    simp only [v, quadNormSq_sub_left, quadNormSq_hessianMatrix, quadNormSq_smul_left,
      quadNormSq_one] at hq
    rw [← hq, real_inner_comm]
  simpa only [star_trivial, hquad] using sub_nonneg.mpr hcoer

/-- Loewner sandwich `μ • 1 ≤ Optimization.hessianMatrix F w ≤ L • 1` from `StrongConvexOn` and
`HasLipschitzGrad`. -/
theorem hessianMatrix_bounds_of_strongConvexOn_of_hasLipschitzGrad {μ L : ℝ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} (hsc : StrongConvexOn univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F))
    {w : EuclideanSpace ℝ (Fin p)} (hg : DifferentiableAt ℝ (gradient F) w) :
    μ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F w ∧
      Optimization.hessianMatrix F w ≤ L • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  refine ⟨smul_one_le_hessianMatrix_of_strongConvexOn hsc
    (PaperLib.Optimization.HasLipschitzGrad.differentiable hsmooth) hg, ?_⟩
  have hsym := isSymm_hessianMatrix_of_differentiableAt
    (Eventually.of_forall fun y ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable hsmooth y)
    hg
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul L).sub hsym)) fun x ↦ ?_
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  have hquad : x ⬝ᵥ (L • (1 : Matrix (Fin p) (Fin p) ℝ) - Optimization.hessianMatrix F w) *ᵥ x =
      L * ‖v‖ ^ 2 - ⟪v, TauCeti.hessianOperator F w v⟫_ℝ := by
    have hq := quadNormSq_eq_dotProduct
      (L • (1 : Matrix (Fin p) (Fin p) ℝ) - Optimization.hessianMatrix F w) v
    simp only [v, quadNormSq_sub_left, quadNormSq_smul_left, quadNormSq_one,
      quadNormSq_hessianMatrix] at hq
    rw [← hq]
  have hupp : ⟪v, TauCeti.hessianOperator F w v⟫_ℝ ≤ L * ‖v‖ ^ 2 := by
    calc ⟪v, TauCeti.hessianOperator F w v⟫_ℝ
        ≤ ‖v‖ * ‖TauCeti.hessianOperator F w v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖TauCeti.hessianOperator F w‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖v‖ * (L * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (PaperLib.Optimization.HasLipschitzGrad.norm_hessianOperator_le hsmooth w)
            (norm_nonneg _)) (norm_nonneg _)
      _ = L * ‖v‖ ^ 2 := by ring
  simpa only [star_trivial, hquad] using sub_nonneg.mpr hupp

/-- Positive definiteness of `H` when `0 < μ` and `μ • 1 ≤ H`. -/
theorem posDef_of_smul_one_le {μ : ℝ} {H : Matrix (Fin p) (Fin p) ℝ} (hμ : 0 < μ)
    (hle : μ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ H) : H.PosDef := by
  simpa only [add_sub_cancel] using
    ((Matrix.PosDef.one (n := Fin p) (R := ℝ)).smul hμ).add_posSemidef (Matrix.le_iff.mp hle)

private lemma tendsto_secant_hessianOperator_of_convex {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {w₀ w₁ w₂ : EuclideanSpace ℝ (Fin p)} (hg : DifferentiableAt ℝ (gradient F) w₀) :
    let q : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ w₀ + t • (w₂ - w₀)
    let p_ : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ w₀ + t • (w₁ - w₀)
    Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (gradient F (q t) - gradient F (p_ t)), w₂ - w₁⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 (quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁))) := by
  intro q p_
  have hH_deriv : HasFDerivAt (gradient F) (TauCeti.hessianOperator F w₀) w₀ := by
    rw [← TauCeti.fderiv_gradient]; exact hg.hasFDerivAt
  have hp_path : HasDerivAt p_ (w₁ - w₀) (0 : ℝ) := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (w₁ - w₀)).const_add w₀
  have hq_path : HasDerivAt q (w₂ - w₀) (0 : ℝ) := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (w₂ - w₀)).const_add w₀
  have hd_p : HasDerivAt (fun t ↦ gradient F (p_ t))
      (TauCeti.hessianOperator F w₀ (w₁ - w₀)) (0 : ℝ) := by
    have hH0 : HasFDerivAt (gradient F) (TauCeti.hessianOperator F w₀) (p_ 0) := by
      simpa [p_] using hH_deriv
    simpa only [Function.comp_def] using hH0.comp_hasDerivAt (0 : ℝ) hp_path
  have hd_q : HasDerivAt (fun t ↦ gradient F (q t))
      (TauCeti.hessianOperator F w₀ (w₂ - w₀)) (0 : ℝ) := by
    have hH0 : HasFDerivAt (gradient F) (TauCeti.hessianOperator F w₀) (q 0) := by
      simpa [q] using hH_deriv
    simpa only [Function.comp_def] using hH0.comp_hasDerivAt (0 : ℝ) hq_path
  have hd_sub : HasDerivAt (fun t ↦ gradient F (q t) - gradient F (p_ t))
      (TauCeti.hessianOperator F w₀ (w₂ - w₁)) (0 : ℝ) := by
    refine (hd_q.sub hd_p).congr_deriv ?_
    rw [← map_sub]; congr 1; abel
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (gradient F (q t) - gradient F (p_ t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (TauCeti.hessianOperator F w₀ (w₂ - w₁))) := by
    simpa [slope_def_module, q, p_] using hd_sub.tendsto_slope_zero_right
  rw [quadNormSq_hessianMatrix, real_inner_comm]
  exact hslope.inner tendsto_const_nhds

/-- **Local strong-convexity quadratic lower bound** on any convex set `C`: for `w₀, w₁, w₂ ∈ C`,
`μ * ‖w₂ - w₁‖ ^ 2 ≤ quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁)`. -/
theorem smul_norm_sq_le_quadNormSq_hessianMatrix_of_strongConvexOn {μ : ℝ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {C : Set (EuclideanSpace ℝ (Fin p))}
    (hC : Convex ℝ C) (hsc : StrongConvexOn C μ F) (hF : ∀ z ∈ C, DifferentiableAt ℝ F z)
    {w₀ w₁ w₂ : EuclideanSpace ℝ (Fin p)} (hw₀ : w₀ ∈ C) (hw₁ : w₁ ∈ C) (hw₂ : w₂ ∈ C)
    (hg : DifferentiableAt ℝ (gradient F) w₀) :
    μ * ‖w₂ - w₁‖ ^ 2 ≤ quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁) := by
  let q : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ w₀ + t • (w₂ - w₀)
  let p_ : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ w₀ + t • (w₁ - w₀)
  refine ge_of_tendsto (tendsto_secant_hessianOperator_of_convex hg)
    (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
  have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hp_mem : p_ t ∈ C := hC.add_smul_sub_mem hw₀ hw₁ ht_icc
  have hq_mem : q t ∈ C := hC.add_smul_sub_mem hw₀ hw₂ ht_icc
  have hd_p : HasFDerivWithinAt F (innerSL ℝ (gradient F (p_ t))) C (p_ t) :=
    ((hasGradientAt_iff_hasFDerivAt.1 (hF (p_ t) hp_mem).hasGradientAt).congr_fderiv
      (by ext u; simp)).hasFDerivWithinAt
  have hd_q : HasFDerivWithinAt F (innerSL ℝ (gradient F (q t))) C (q t) :=
    ((hasGradientAt_iff_hasFDerivAt.1 (hF (q t) hq_mem).hasGradientAt).congr_fderiv
      (by ext u; simp)).hasFDerivWithinAt
  have h1 := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hsc hp_mem hq_mem hd_p
  have h2 := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hsc hq_mem hp_mem hd_q
  have hqp : q t - p_ t = t • (w₂ - w₁) := by
    dsimp only [q, p_]; rw [add_sub_add_left_eq_sub, ← smul_sub]; abel_nf
  have hpq : p_ t - q t = -(t • (w₂ - w₁)) := by rw [← neg_sub, hqp]
  rw [hqp, innerSL_apply_apply] at h1
  rw [hpq, innerSL_apply_apply, inner_neg_right, norm_neg] at h2
  have hmono : μ * (t ^ 2 * ‖w₂ - w₁‖ ^ 2) ≤
      t * ⟪gradient F (q t) - gradient F (p_ t), w₂ - w₁⟫_ℝ := by
    have htv : μ * ‖t • (w₂ - w₁)‖ ^ 2 ≤
        ⟪gradient F (q t) - gradient F (p_ t), t • (w₂ - w₁)⟫_ℝ := by
      rw [inner_sub_left]; linarith
    rwa [norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow, real_inner_smul_right] at htv
  change μ * ‖w₂ - w₁‖ ^ 2 ≤ ⟪t⁻¹ • (gradient F (q t) - gradient F (p_ t)), w₂ - w₁⟫_ℝ
  rw [real_inner_smul_left, le_inv_mul_iff₀ ht.1]
  exact le_of_mul_le_mul_left (by nlinarith) ht.1

/-- **Local Lipschitz-gradient quadratic upper bound** on any convex set `C`: for `w₀, w₁, w₂ ∈ C`,
`quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁) ≤ L * ‖w₂ - w₁‖ ^ 2`. -/
theorem quadNormSq_hessianMatrix_le_of_lipschitzGradOn {L : ℝ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {C : Set (EuclideanSpace ℝ (Fin p))}
    (hC : Convex ℝ C) (hsmooth : ∀ x ∈ C, ∀ y ∈ C, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    {w₀ w₁ w₂ : EuclideanSpace ℝ (Fin p)} (hw₀ : w₀ ∈ C) (hw₁ : w₁ ∈ C) (hw₂ : w₂ ∈ C)
    (hg : DifferentiableAt ℝ (gradient F) w₀) :
    quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁) ≤ L * ‖w₂ - w₁‖ ^ 2 := by
  let q : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ w₀ + t • (w₂ - w₀)
  let p_ : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ w₀ + t • (w₁ - w₀)
  refine le_of_tendsto (tendsto_secant_hessianOperator_of_convex hg)
    (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
  have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hp_mem : p_ t ∈ C := hC.add_smul_sub_mem hw₀ hw₁ ht_icc
  have hq_mem : q t ∈ C := hC.add_smul_sub_mem hw₀ hw₂ ht_icc
  have hqp : q t - p_ t = t • (w₂ - w₁) := by
    dsimp only [q, p_]; rw [add_sub_add_left_eq_sub, ← smul_sub]; abel_nf
  change ⟪t⁻¹ • (gradient F (q t) - gradient F (p_ t)), w₂ - w₁⟫_ℝ ≤ L * ‖w₂ - w₁‖ ^ 2
  rw [real_inner_smul_left]
  calc t⁻¹ * ⟪gradient F (q t) - gradient F (p_ t), w₂ - w₁⟫_ℝ
      ≤ t⁻¹ * (‖gradient F (q t) - gradient F (p_ t)‖ * ‖w₂ - w₁‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.2 ht.1.le)
    _ ≤ t⁻¹ * ((L * ‖q t - p_ t‖) * ‖w₂ - w₁‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hsmooth (q t) hq_mem (p_ t) hp_mem) (norm_nonneg _)) (inv_nonneg.2 ht.1.le)
    _ = L * ‖w₂ - w₁‖ ^ 2 := by
        rw [hqp, norm_smul, Real.norm_of_nonneg ht.1.le]
        have ht_ne : t ≠ 0 := ht.1.ne'
        field_simp [ht_ne]

/-- **Sufficient condition via smoothness and strong convexity** (`proposition:QuadRegConds`,
item 1, `theory.tex` lines 189–193): if `F` is `L`-smooth and `μ`-strongly convex over convex `C`
(`0 < μ ≤ L`), with `F` and `gradient F` differentiable on `C` and `TauCeti.hessianOperator F`
continuous on `C`, then `IsQuadRegular F C (μ / L) (L / μ)`. -/
theorem isQuadRegular_of_smooth_strongConvex {μ L : ℝ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {C : Set (EuclideanSpace ℝ (Fin p))}
    (hC : Convex ℝ C) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hF : ∀ w ∈ C, DifferentiableAt ℝ F w)
    (hgrad : ∀ w ∈ C, DifferentiableAt ℝ (gradient F) w)
    (hHcont : ContinuousOn (fun w ↦ TauCeti.hessianOperator F w) C)
    (hsmooth : ∀ x ∈ C, ∀ y ∈ C, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hsc : StrongConvexOn C μ F) :
    IsQuadRegular F C (μ / L) (L / μ) := by
  have hL : 0 < L := hμ.trans_le hμL
  rw [← inv_div L μ]
  refine isQuadRegular_of_hessian_ratio_aux hC (div_pos hL hμ) hF hgrad hHcont ?_ ?_ <;>
    intro w₀ hw₀ w₁ hw₁ u hu v hv
  · have hq0_upp :=
      quadNormSq_hessianMatrix_le_of_lipschitzGradOn hC hsmooth hw₀ hu hv (hgrad w₀ hw₀)
    have hq1_low :=
      smul_norm_sq_le_quadNormSq_hessianMatrix_of_strongConvexOn hC hsc hF hw₁ hu hv
        (hgrad w₁ hw₁)
    calc (L / μ)⁻¹ * quadNormSq (Optimization.hessianMatrix F w₀) (v - u)
        ≤ (μ / L) * (L * ‖v - u‖ ^ 2) := by
          rw [inv_div]; exact mul_le_mul_of_nonneg_left hq0_upp (div_nonneg hμ.le hL.le)
      _ = μ * ‖v - u‖ ^ 2 := by field_simp [hL.ne']
      _ ≤ quadNormSq (Optimization.hessianMatrix F w₁) (v - u) := hq1_low
  · have hq0_low :=
      smul_norm_sq_le_quadNormSq_hessianMatrix_of_strongConvexOn hC hsc hF hw₀ hu hv
        (hgrad w₀ hw₀)
    have hq1_upp :=
      quadNormSq_hessianMatrix_le_of_lipschitzGradOn hC hsmooth hw₁ hu hv (hgrad w₁ hw₁)
    calc quadNormSq (Optimization.hessianMatrix F w₁) (v - u)
        ≤ (L / μ) * (μ * ‖v - u‖ ^ 2) := by
          have : L * ‖v - u‖ ^ 2 = (L / μ) * (μ * ‖v - u‖ ^ 2) := by field_simp [hμ.ne']
          linarith
      _ ≤ (L / μ) * quadNormSq (Optimization.hessianMatrix F w₀) (v - u) :=
          mul_le_mul_of_nonneg_left hq0_low (div_nonneg hL.le hμ.le)

/-- **Sufficient condition via Lipschitz Hessian** (`proposition:QuadRegConds`, item 2,
`theory.tex` lines 194–198): if `F` is `μ`-strongly convex (`0 < μ`) and has an `M`-Lipschitz
Hessian over convex `C` of diameter bounded by `D` (`0 ≤ D`), with `F` and `gradient F`
differentiable on `C`, then `IsQuadRegular F C (1 + M * D / μ)⁻¹ (1 + M * D / μ)`. -/
theorem isQuadRegular_of_lipschitzHessian {μ M D : ℝ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {C : Set (EuclideanSpace ℝ (Fin p))}
    (hC : Convex ℝ C) (hμ : 0 < μ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D)
    (hF : ∀ w ∈ C, DifferentiableAt ℝ F w)
    (hgrad : ∀ w ∈ C, DifferentiableAt ℝ (gradient F) w)
    (hsc : StrongConvexOn C μ F)
    (hHlip : ∀ x ∈ C, ∀ y ∈ C,
      ‖TauCeti.hessianOperator F x - TauCeti.hessianOperator F y‖ ≤ M * ‖x - y‖) :
    IsQuadRegular F C (1 + M * D / μ)⁻¹ (1 + M * D / μ) := by
  set Γ := 1 + M * D / μ
  have hΓ : 0 < Γ := by dsimp [Γ]; positivity
  have hHcont : ContinuousOn (fun w ↦ TauCeti.hessianOperator F w) C := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (M + 1), div_pos hε (by positivity), fun y hy hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    calc ‖TauCeti.hessianOperator F y - TauCeti.hessianOperator F x‖
        ≤ M * ‖y - x‖ := hHlip y hy x hx
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hxy.le hM
      _ < (M + 1) * (ε / (M + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hupp_key : ∀ w₀ ∈ C, ∀ w₁ ∈ C, ∀ u ∈ C, ∀ v ∈ C,
      quadNormSq (Optimization.hessianMatrix F w₁) (v - u) ≤
        Γ * quadNormSq (Optimization.hessianMatrix F w₀) (v - u) := by
    intro w₀ hw₀ w₁ hw₁ u hu v hv
    have hlow0 := smul_norm_sq_le_quadNormSq_hessianMatrix_of_strongConvexOn hC hsc hF hw₀ hu hv
      (hgrad w₀ hw₀)
    have hdiff_q : quadNormSq (Optimization.hessianMatrix F w₁) (v - u) -
        quadNormSq (Optimization.hessianMatrix F w₀) (v - u) ≤ (M * D) * ‖v - u‖ ^ 2 := by
      calc quadNormSq (Optimization.hessianMatrix F w₁) (v - u) -
              quadNormSq (Optimization.hessianMatrix F w₀) (v - u)
          ≤ ‖Optimization.hessianMatrix F w₁ - Optimization.hessianMatrix F w₀‖ * ‖v - u‖ ^ 2 :=
            (le_abs_self _).trans (abs_quadNormSq_sub_le _ _ (v - u))
        _ ≤ (M * ‖w₁ - w₀‖) * ‖v - u‖ ^ 2 := by
            rw [norm_hessianMatrix_sub]
            exact mul_le_mul_of_nonneg_right (hHlip w₁ hw₁ w₀ hw₀) (sq_nonneg _)
        _ ≤ (M * D) * ‖v - u‖ ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hdiam w₁ hw₁ w₀ hw₀) hM) (sq_nonneg _)
    have hmd_le : (M * D) * ‖v - u‖ ^ 2 ≤
        (M * D / μ) * quadNormSq (Optimization.hessianMatrix F w₀) (v - u) := by
      rw [show (M * D) * ‖v - u‖ ^ 2 = (M * D / μ) * (μ * ‖v - u‖ ^ 2) by field_simp [hμ.ne']]
      exact mul_le_mul_of_nonneg_left hlow0 (div_nonneg (mul_nonneg hM hD) hμ.le)
    dsimp [Γ]; linarith
  exact isQuadRegular_of_hessian_ratio_aux hC hΓ hF hgrad hHcont
    (fun w₀ hw₀ w₁ hw₁ u hu v hv ↦ (inv_mul_le_iff₀ hΓ).mpr (hupp_key w₁ hw₁ w₀ hw₀ u hu v hv))
    hupp_key

/-- The local Hessian-ellipsoidal neighborhood `N_{ε₀}(w_⋆)` (`theory.tex` line 648). -/
def localNbhd (F : EuclideanSpace ℝ (Fin p) → ℝ) (wStar : EuclideanSpace ℝ (Fin p))
    (ν M ε₀ : ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {w | Matrix.weightedNorm (Optimization.hessianMatrix F wStar) (w - wStar) ≤
    ε₀ * ν ^ ((3 : ℝ) / 2) / (2 * M)}

theorem localNbhd_def (F : EuclideanSpace ℝ (Fin p) → ℝ) (wStar : EuclideanSpace ℝ (Fin p))
    (ν M ε₀ : ℝ) : localNbhd F wStar ν M ε₀ =
      {w | Matrix.weightedNorm (Optimization.hessianMatrix F wStar) (w - wStar) ≤
        ε₀ * ν ^ ((3 : ℝ) / 2) / (2 * M)} := rfl

@[simp, grind =]
theorem mem_localNbhd_iff {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} :
    w ∈ localNbhd F wStar ν M ε₀ ↔
      Matrix.weightedNorm (Optimization.hessianMatrix F wStar) (w - wStar) ≤
        ε₀ * ν ^ ((3 : ℝ) / 2) / (2 * M) := Iff.rfl

/-- Identification of `localNbhd F wStar ν M ε₀` with `Matrix.weightedClosedBall`. -/
theorem localNbhd_eq_weightedClosedBall (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (wStar : EuclideanSpace ℝ (Fin p)) (ν M ε₀ : ℝ) :
    localNbhd F wStar ν M ε₀ =
      Matrix.weightedClosedBall (Optimization.hessianMatrix F wStar) wStar
        (ε₀ * ν ^ ((3 : ℝ) / 2) / (2 * M)) := by
  ext w
  rw [mem_localNbhd_iff, Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_comm,
    Matrix.weightedDist_def]

/-- The optimum `wStar` belongs to `localNbhd F wStar ν M ε₀` when `0 ≤ ν`, `0 ≤ M`, `0 ≤ ε₀`. -/
theorem self_mem_localNbhd {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (wStar : EuclideanSpace ℝ (Fin p)) {ν M ε₀ : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) (hε : 0 ≤ ε₀) :
    wStar ∈ localNbhd F wStar ν M ε₀ := by
  rw [localNbhd_eq_weightedClosedBall]; exact Matrix.mem_weightedClosedBall_self (by positivity)

/-- Convexity of `localNbhd F wStar ν M ε₀` whenever
`(Optimization.hessianMatrix F wStar).PosSemidef`. -/
theorem convex_localNbhd {F : EuclideanSpace ℝ (Fin p) → ℝ} (wStar : EuclideanSpace ℝ (Fin p))
    (ν M ε₀ : ℝ) (hpsd : (Optimization.hessianMatrix F wStar).PosSemidef) :
    Convex ℝ (localNbhd F wStar ν M ε₀) := by
  rw [localNbhd_eq_weightedClosedBall]
  exact Matrix.convex_weightedClosedBall_of_posSemidef hpsd _ _

/-- Radius-monotonicity inclusion `localNbhd F wStar ν M ε₁ ⊆ localNbhd F wStar ν M ε₂` for
`ε₁ ≤ ε₂` when `0 ≤ ν` and `0 ≤ M`. -/
theorem sub_localNbhd {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (wStar : EuclideanSpace ℝ (Fin p)) {ν M ε₁ ε₂ : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) (hε : ε₁ ≤ ε₂) :
    localNbhd F wStar ν M ε₁ ⊆ localNbhd F wStar ν M ε₂ := by
  intro w hw
  rw [mem_localNbhd_iff] at hw ⊢
  exact hw.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hε (Real.rpow_nonneg hν _)) (by positivity))

/-- One-stage shrinking inclusion `localNbhd F wStar ν M ((2 / 3) * ε₀) ⊆ localNbhd F wStar ν M ε₀`
for `0 ≤ ν`, `0 ≤ M`, and `0 ≤ ε₀`. -/
theorem two_thirds_localNbhd_subset {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (wStar : EuclideanSpace ℝ (Fin p)) {ν M ε₀ : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) (hε : 0 ≤ ε₀) :
    localNbhd F wStar ν M ((2 / 3) * ε₀) ⊆ localNbhd F wStar ν M ε₀ :=
  sub_localNbhd wStar hν hM (by linarith)

/-- Membership transfer under weighted-norm contraction `‖w - wStar‖_H ≤ c * ‖w₀ - wStar‖_H`. -/
theorem mem_localNbhd_of_weightedNorm_le {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w₀ w : EuclideanSpace ℝ (Fin p)} {ν M ε₀ c : ℝ} (hc : 0 ≤ c)
    (hw₀ : w₀ ∈ localNbhd F wStar ν M ε₀)
    (hle : Matrix.weightedNorm (Optimization.hessianMatrix F wStar) (w - wStar) ≤
      c * Matrix.weightedNorm (Optimization.hessianMatrix F wStar) (w₀ - wStar)) :
    w ∈ localNbhd F wStar ν M (c * ε₀) := by
  rw [mem_localNbhd_iff] at hw₀ ⊢
  calc Matrix.weightedNorm (Optimization.hessianMatrix F wStar) (w - wStar)
      ≤ c * Matrix.weightedNorm (Optimization.hessianMatrix F wStar) (w₀ - wStar) := hle
    _ ≤ c * (ε₀ * ν ^ ((3 : ℝ) / 2) / (2 * M)) := mul_le_mul_of_nonneg_left hw₀ hc
    _ = (c * ε₀) * ν ^ ((3 : ℝ) / 2) / (2 * M) := by ring

/-- Restriction of `IsQuadRegular` to a smaller local neighborhood `ε₁ ≤ ε₂`. -/
theorem isQuadRegular_of_localNbhd_sub {F G : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin p)} {ν M ε₁ ε₂ γ_l γ_u : ℝ}
    (hν : 0 ≤ ν) (hM : 0 ≤ M) (hε : ε₁ ≤ ε₂)
    (hqr : IsQuadRegular G (localNbhd F wStar ν M ε₂) γ_l γ_u) :
    IsQuadRegular G (localNbhd F wStar ν M ε₁) γ_l γ_u :=
  hqr.subset (sub_localNbhd wStar hν hM hε)

/-- Euclidean radius bound `‖w - wStar‖ ≤ ε₀ * ν / (2 * M)` for `w ∈ localNbhd`. -/
theorem norm_sub_wStar_le_of_mem_localNbhd {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} (hν : 0 < ν) (hM : 0 < M) (hε : 0 ≤ ε₀)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hw : w ∈ localNbhd F wStar ν M ε₀) : ‖w - wStar‖ ≤ ε₀ * ν / (2 * M) := by
  have hpsd : (Optimization.hessianMatrix F wStar).PosSemidef :=
    (posDef_of_smul_one_le hν hH).posSemidef
  have hlow : ν * ‖w - wStar‖ ^ 2 ≤
      Matrix.weightedNorm (Optimization.hessianMatrix F wStar) (w - wStar) ^ 2 := by
    rw [← quadNormSq_eq_weightedNorm_sq hpsd]
    simpa [quadNormSq_smul_left, quadNormSq_one] using quadNormSq_mono hH (w - wStar)
  have hrpow : (ν ^ ((3 : ℝ) / 2)) ^ 2 = ν * ν ^ 2 := by
    rw [← Real.rpow_natCast (ν ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hν.le,
      show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have hsq_upp : Matrix.weightedNorm (Optimization.hessianMatrix F wStar) (w - wStar) ^ 2 ≤
      ν * (ε₀ * ν / (2 * M)) ^ 2 :=
    (pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) hw 2).trans_eq (by
      calc (ε₀ * ν ^ ((3 : ℝ) / 2) / (2 * M)) ^ 2
          = (ε₀ / (2 * M)) ^ 2 * (ν ^ ((3 : ℝ) / 2)) ^ 2 := by ring
        _ = ν * (ε₀ * ν / (2 * M)) ^ 2 := by rw [hrpow]; ring)
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (hlow.trans hsq_upp) hν) (by positivity)

/-- Euclidean diameter bound `‖w₁ - w₂‖ ≤ ε₀ * ν / M` on `localNbhd F wStar ν M ε₀`. -/
theorem norm_sub_le_of_mem_localNbhd {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w₁ w₂ : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} (hν : 0 < ν) (hM : 0 < M) (hε : 0 ≤ ε₀)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hw₁ : w₁ ∈ localNbhd F wStar ν M ε₀) (hw₂ : w₂ ∈ localNbhd F wStar ν M ε₀) :
    ‖w₁ - w₂‖ ≤ ε₀ * ν / M := by
  calc ‖w₁ - w₂‖ = ‖(w₁ - wStar) - (w₂ - wStar)‖ := by congr 1; abel
    _ ≤ ‖w₁ - wStar‖ + ‖w₂ - wStar‖ := norm_sub_le _ _
    _ ≤ ε₀ * ν / (2 * M) + ε₀ * ν / (2 * M) :=
        add_le_add (norm_sub_wStar_le_of_mem_localNbhd hν hM hε hH hw₁)
          (norm_sub_wStar_le_of_mem_localNbhd hν hM hε hH hw₂)
    _ = ε₀ * ν / M := by ring

/-- Local quadratic regularity on `localNbhd F wStar ν M ε₀` (`lem:sksvrg_local_basic_lemmas`,
item 1). -/
theorem isQuadRegular_on_localNbhd {F G : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} (hν : 0 < ν) (hM : 0 < M) (hε : 0 ≤ ε₀)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G) :
    IsQuadRegular G (localNbhd F wStar ν M ε₀) (1 + ε₀)⁻¹ (1 + ε₀) := by
  have hpsd : (Optimization.hessianMatrix F wStar).PosSemidef :=
    (posDef_of_smul_one_le hν hH).posSemidef
  have hqr := isQuadRegular_of_lipschitzHessian (D := ε₀ * ν / M)
    (convex_localNbhd wStar ν M ε₀ hpsd) hν hHlipG.nonneg (by positivity)
    (fun x hx y hy ↦ norm_sub_le_of_mem_localNbhd hν hM hε hH hx hy)
    (fun w _ ↦ hHlipG.differentiable w) (fun w _ ↦ hHlipG.differentiable_gradient w)
    ⟨convex_localNbhd wStar ν M ε₀ hpsd, fun x _ y _ a b ha hb hab ↦
      hscG.2 (mem_univ x) (mem_univ y) ha hb hab⟩
    (fun x _ y _ ↦ hHlipG.lipschitz_hessian x y)
  rwa [show M * (ε₀ * ν / M) / ν = ε₀ by field_simp [hM.ne', hν.ne']] at hqr

end SufficientConditionsAndLocalNbhd

/-! ### 2. Concrete `Fin 2` Non-Vacuity Witnesses -/

section Witnesses

/-- **Concrete `Fin 2` non-vacuity witness** verifying exact quadratic regularity (`γ_l = γ_u = 1`,
`q = 1`) vs. smooth strongly convex conditioning (`2 / 8` and `8 / 2`), and local ellipsoidal
neighborhood regularity on `Q = diagonal ![2, 8]`. -/
theorem quadRegular_quadratic_witness_fin_two :
    Nontrivial (Fin 2) ∧
      let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 8]
      let b : EuclideanSpace ℝ (Fin 2) := 0
      let F : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticObj Q b 1
      Q.PosDef ∧
        IsQuadRegular F univ 1 1 ∧ quadRegRatio 1 1 = 1 ∧
        IsQuadRegular F univ (2 / 8) (8 / 2) ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ localNbhd F 0 2 1 (1 / 4) ∧
        Convex ℝ (localNbhd F 0 2 1 (1 / 4)) ∧
        IsQuadRegular F (localNbhd F 0 2 1 (1 / 4)) (1 + 1 / 4)⁻¹ (1 + 1 / 4) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 8]
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticObj Q 0 1
  have hQ_pd : Q.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_pd.isHermitian
  have hqr_exact := isQuadRegular_quadratic hQ_pd 0 1
  have hF_cd : ContDiff ℝ 2 F := by
    have hq_cd : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ⟪w, Q.toEuclideanLin w⟫_ℝ) :=
      contDiff_const.mul (contDiff_id.inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).contDiff)
    have hl_cd : ContDiff ℝ 2
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪(0 : EuclideanSpace ℝ (Fin 2)), w⟫_ℝ) :=
      (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 2))).contDiff
    exact (hq_cd.add hl_cd).add contDiff_const
  have hF_grad : ∀ w, gradient F w = Matrix.toEuclideanCLM (𝕜 := ℝ) Q w := fun w ↦ by
    simp [F, gradient_quadraticObj hQ_symm]
  have hQ_norm : ‖Q‖ ≤ 8 := by
    rw [show Q = Matrix.diagonal ![2, 8] from rfl, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i <;> norm_num
  have hF_smooth : TauCeti.HasLipschitzGrad 8 F (gradient F) := by
    rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
    refine ⟨by norm_num, hF_cd.differentiable (by decide), fun x y ↦ ?_⟩
    rw [hF_grad, hF_grad, ← map_sub]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q (x - y)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖Q‖ * ‖x - y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ 8 * ‖x - y‖ := mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)
  have hF_sc : StrongConvexOn univ 2 F := by
    rw [strongConvexOn_iff_convex]
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ F w - 2 / 2 * ‖w‖ ^ 2
    have hΦ_deriv : ∀ x ∈ univ, HasFDerivAt (gradient Φ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) x :=
      fun x _ ↦ by
      have hgrad_Φ : gradient Φ = fun w ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Q - (2 : ℝ) • 1) w := by
        ext w i
        have hhd_F : HasFDerivAt F (innerSL ℝ (Q.toEuclideanLin w)) w := by
          simpa using hasFDerivAt_quadraticObj hQ_symm 0 1 w
        have hhd_Φ : HasFDerivAt Φ
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
              (Q.toEuclideanLin w - (2 : ℝ) • w)) w := by
          simpa [Φ, inner_sub_left, real_inner_smul_left] using
            (TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := 2) hhd_F).congr_fderiv (by ext v; simp)
        rw [(hasGradientAt_iff_hasFDerivAt.2 hhd_Φ).gradient]
        simp
      rw [hgrad_Φ]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q - (2 : ℝ) • 1)).hasFDerivAt
    have hΦ_diff : ∀ x ∈ univ, DifferentiableAt ℝ Φ x := fun x _ ↦
      ((hasFDerivAt_quadraticObj hQ_symm 0 1 x).sub
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul ((2 : ℝ) / 2))).differentiableAt
    have hΦ_psd : (Q - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
      have heq : Q - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 6] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q]; norm_num
      rw [heq]; exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ hΦ_diff hΦ_deriv
      fun _ _ v ↦ ?_
    rw [real_inner_comm, Matrix.toEuclideanCLM_apply]
    exact quadNormSq_nonneg_of_posSemidef hΦ_psd v
  have hqr_sc := isQuadRegular_of_smooth_strongConvex convex_univ (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 8) (fun w _ ↦ (hF_cd.differentiable (by decide)) w)
    (fun w _ ↦ ((hF_cd.gradient_right (m := 1) le_rfl).differentiable one_ne_zero) w)
    (by
      have heq : (fun w ↦ TauCeti.hessianOperator F w) = fderiv ℝ (gradient F) :=
        funext fun w ↦ (TauCeti.fderiv_gradient F w).symm
      rw [heq]; exact ((hF_cd.gradient_right (m := 1) le_rfl).continuous_fderiv
        one_ne_zero).continuousOn)
    (fun x _ y _ ↦ hF_smooth.lipschitz x y) hF_sc
  have hF_lipH : PaperLib.Optimization.HasLipschitzHessian 1 F := by
    refine ⟨zero_le_one, hF_cd.differentiable (by decide),
      (hF_cd.gradient_right (m := 1) le_rfl).differentiable one_ne_zero, fun x y ↦ ?_⟩
    simp [F, hessianOperator_quadraticObj hQ_symm]
  have hH_ge : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Optimization.hessianMatrix F 0 := by
    rw [hessianMatrix_quadraticObj hQ_symm, Matrix.le_iff]
    have heq : Q - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 6] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q]; norm_num
    rw [heq]; exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hmem0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ localNbhd F 0 2 1 (1 / 4) :=
    self_mem_localNbhd 0 (by norm_num) zero_le_one (by norm_num)
  have hconv_nbhd : Convex ℝ (localNbhd F 0 2 1 (1 / 4)) :=
    convex_localNbhd 0 2 1 (1 / 4) (posDef_of_smul_one_le (by norm_num) hH_ge).posSemidef
  have hqr_nbhd := isQuadRegular_on_localNbhd (by norm_num : (0 : ℝ) < 2) zero_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hH_ge hF_sc hF_lipH
  exact ⟨hQ_pd, hqr_exact.1, hqr_exact.2, hqr_sc, hmem0, hconv_nbhd, hqr_nbhd⟩

/-- **Concrete non-global `Fin 2` witness** on `C = Metric.closedBall 0 1` for
`F(w) = exp(w₀) + ‖w‖²`, which satisfies both local criteria of `proposition:QuadRegConds`
(`μ = 2, L = 5` and `M = 3, D = 2`) while failing global Lipschitz gradient smoothness. -/
theorem quadRegular_exp_closedBall_witness_fin_two :
    Nontrivial (Fin 2) ∧
      let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.exp (w.ofLp 0) + ‖w‖ ^ 2
      let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
      Convex ℝ C ∧
        IsQuadRegular F C (2 / 5) (5 / 2) ∧
        IsQuadRegular F C (1 + 3 * 2 / 2)⁻¹ (1 + 3 * 2 / 2) ∧
        ¬ ∃ L : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 2),
          ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖ := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.exp (w.ofLp 0) + ‖w‖ ^ 2
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₀
  have hL₀ : ∀ v : EuclideanSpace ℝ (Fin 2), L₀ v = v.ofLp 0 := fun v ↦ by
    simp only [L₀, e₀, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two]
    simp
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hF_hasFDeriv (w : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt F (innerSL ℝ (Real.exp (w.ofLp 0) • e₀ + (2 : ℝ) • w)) w := by
    have h1 : HasFDerivAt (fun x ↦ Real.exp (x.ofLp 0)) (Real.exp (w.ofLp 0) • L₀) w := by
      have hcomp := (Real.hasDerivAt_exp (L₀ w)).comp_hasFDerivAt w L₀.hasFDerivAt
      simpa only [Function.comp_def, hL₀] using hcomp
    have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ w) w :=
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    refine (h1.add h2).congr_fderiv ?_
    ext v; simp [L₀]
  have hF_grad (w : EuclideanSpace ℝ (Fin 2)) :
      gradient F w = Real.exp (w.ofLp 0) • e₀ + (2 : ℝ) • w :=
    (hasGradientAt_iff_hasFDerivAt.2 ((hF_hasFDeriv w).congr_fderiv (by ext v; simp))).gradient
  have hF_diff : ∀ w ∈ C, DifferentiableAt ℝ F w := fun w _ ↦ (hF_hasFDeriv w).differentiableAt
  let T₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := L₀.smulRight e₀
  have hT₀_norm : ‖T₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    simp only [T₀, ContinuousLinearMap.smulRight_apply, norm_smul, he₀_norm, mul_one,
      Real.norm_eq_abs, hL₀]
    exact PiLp.norm_apply_le v 0
  have hgrad_hasFDeriv (w : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (gradient F)
        (Real.exp (w.ofLp 0) • T₀ + (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        w := by
    rw [funext hF_grad]
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x.ofLp 0))
        (Real.exp (w.ofLp 0) • L₀) w := by
      have hcomp := (Real.hasDerivAt_exp (L₀ w)).comp_hasFDerivAt w L₀.hasFDerivAt
      simpa only [Function.comp_def, hL₀] using hcomp
    have h1s : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x.ofLp 0) • e₀)
        (Real.exp (w.ofLp 0) • T₀) w :=
      (h1.smul_const e₀).congr_fderiv (by ext v; simp [T₀]; ring)
    have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) w :=
      ((hasFDerivAt_id w).const_smul (2 : ℝ))
    exact h1s.add h2
  have hgrad_diff : ∀ w ∈ C, DifferentiableAt ℝ (gradient F) w := fun w _ ↦
    (hgrad_hasFDeriv w).differentiableAt
  have hH_eq (w : EuclideanSpace ℝ (Fin 2)) :
      TauCeti.hessianOperator F w =
        Real.exp (w.ofLp 0) • T₀ +
          (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← TauCeti.fderiv_gradient]
    exact (hgrad_hasFDeriv w).fderiv
  have hH_cont : ContinuousOn (fun w ↦ TauCeti.hessianOperator F w) C := by
    rw [show (fun w ↦ TauCeti.hessianOperator F w) = fun w ↦
      Real.exp (w.ofLp 0) • T₀ +
        (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) from funext hH_eq]
    have hcont_exp : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (w.ofLp 0)) :=
      Real.continuous_exp.comp (L₀.continuous.congr fun v ↦ hL₀ v)
    exact ((hcont_exp.smul continuous_const).add continuous_const).continuousOn
  have hexp_lip : ∀ a b : ℝ, a ≤ 1 → b ≤ 1 → |Real.exp a - Real.exp b| ≤ 3 * |a - b| :=
    fun a b ha hb ↦ by
    simpa only [Real.norm_eq_abs, abs_sub_comm] using
      (convex_Iic (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos t).le]
          exact (Real.exp_le_exp.mpr ht).trans (by linarith [Real.exp_one_lt_d9]))
        hb ha
  have hmem_le_one {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ C) : x.ofLp 0 ≤ 1 := by
    have hn : ‖x‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hx
    exact (le_abs_self _).trans ((PiLp.norm_apply_le x 0).trans hn)
  have hexp_lip_C {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ C) (hy : y ∈ C) :
      |Real.exp (x.ofLp 0) - Real.exp (y.ofLp 0)| ≤ 3 * ‖x - y‖ :=
    (hexp_lip _ _ (hmem_le_one hx) (hmem_le_one hy)).trans
      (mul_le_mul_of_nonneg_left (by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0) (by norm_num))
  have hgrad_lip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient F x - gradient F y‖ ≤ 5 * ‖x - y‖ := by
    intro x hx y hy
    rw [hF_grad x, hF_grad y,
      show (Real.exp (x.ofLp 0) • e₀ + (2 : ℝ) • x) -
          (Real.exp (y.ofLp 0) • e₀ + (2 : ℝ) • y) =
        (Real.exp (x.ofLp 0) - Real.exp (y.ofLp 0)) • e₀ + (2 : ℝ) • (x - y) by
          rw [sub_smul, smul_sub]; abel]
    calc ‖(Real.exp (x.ofLp 0) - Real.exp (y.ofLp 0)) • e₀ + (2 : ℝ) • (x - y)‖
        ≤ ‖(Real.exp (x.ofLp 0) - Real.exp (y.ofLp 0)) • e₀‖ + ‖(2 : ℝ) • (x - y)‖ :=
          norm_add_le _ _
      _ = |Real.exp (x.ofLp 0) - Real.exp (y.ofLp 0)| + 2 * ‖x - y‖ := by
          rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, norm_smul,
            Real.norm_of_nonneg (by norm_num)]
      _ ≤ 3 * ‖x - y‖ + 2 * ‖x - y‖ := add_le_add (hexp_lip_C hx hy) le_rfl
      _ = 5 * ‖x - y‖ := by ring
  have hH_lip : ∀ x ∈ C, ∀ y ∈ C,
      ‖TauCeti.hessianOperator F x - TauCeti.hessianOperator F y‖ ≤ 3 * ‖x - y‖ := by
    intro x hx y hy
    rw [hH_eq x, hH_eq y, add_sub_add_right_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    calc |Real.exp (x.ofLp 0) - Real.exp (y.ofLp 0)| * ‖T₀‖
        ≤ |Real.exp (x.ofLp 0) - Real.exp (y.ofLp 0)| * 1 :=
          mul_le_mul_of_nonneg_left hT₀_norm (abs_nonneg _)
      _ = |Real.exp (x.ofLp 0) - Real.exp (y.ofLp 0)| := mul_one _
      _ ≤ 3 * ‖x - y‖ := hexp_lip_C hx hy
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have hF_sc : StrongConvexOn C 2 F := by
    rw [strongConvexOn_iff_convex]
    refine ⟨hC_conv, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [F, show (2 : ℝ) / 2 * ‖x‖ ^ 2 = ‖x‖ ^ 2 by ring,
      show (2 : ℝ) / 2 * ‖y‖ ^ 2 = ‖y‖ ^ 2 by ring,
      show (2 : ℝ) / 2 * ‖a • x + b • y‖ ^ 2 = ‖a • x + b • y‖ ^ 2 by ring,
      add_sub_cancel_right, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hdiam : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ 2 := fun x hx y hy ↦ by
    have hx1 : ‖x‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hx
    have hy1 : ‖y‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hy
    exact (norm_sub_le x y).trans (by linarith)
  have hqr1 := isQuadRegular_of_smooth_strongConvex hC_conv (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 5) hF_diff hgrad_diff hH_cont hgrad_lip hF_sc
  have hqr2 := isQuadRegular_of_lipschitzHessian hC_conv (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2) hdiam hF_diff hgrad_diff hF_sc hH_lip
  refine ⟨hC_conv, hqr1, hqr2, ?_⟩
  rintro ⟨L, hL⟩
  let t : ℝ := max 4 (2 * (|L| + 4))
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left 4 _)
  have ht_ge : 2 * (|L| + 4) ≤ t := le_max_right 4 _
  have hbound := hL (t • e₀) 0
  have hnorm_x : ‖t • e₀ - 0‖ = t := by
    rw [sub_zero, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg ht_pos.le]
  have hx0 : (t • e₀).ofLp 0 = t := by simp [e₀]
  have h00 : (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 := rfl
  have hgrad_diff_vec : gradient F (t • e₀) - gradient F 0 =
      (Real.exp t - 1 + 2 * t) • e₀ := by
    rw [hF_grad, hF_grad, hx0, h00, Real.exp_zero, one_smul, smul_zero, add_zero, smul_smul]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hgrad_norm : ‖gradient F (t • e₀) - gradient F 0‖ = Real.exp t - 1 + 2 * t := by
    rw [hgrad_diff_vec, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg]
    linarith [Real.add_one_le_exp t]
  have hexp_sq : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have hs := Real.sum_le_exp_of_nonneg ht_pos.le 3
    simpa [Finset.sum_range_succ, Nat.factorial, pow_two] using hs
  have hlt : L * t < Real.exp t - 1 + 2 * t := by
    have hL_le : L * t ≤ |L| * t := mul_le_mul_of_nonneg_right (le_abs_self L) ht_pos.le
    have hsq_ge : (|L| + 4) * t ≤ t ^ 2 / 2 := by nlinarith
    linarith
  rw [hnorm_x, hgrad_norm] at hbound
  linarith

end Witnesses

end Papers.arxiv_2309_02014
