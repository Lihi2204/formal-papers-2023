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

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import Papers.arxiv_2309_02014.Algorithms
public import Papers.arxiv_2309_02014.ExpectedSmoothness
public import Papers.arxiv_2309_02014.HessianDissimilarity
public import Papers.arxiv_2309_02014.LocalNeighborhood
public import Papers.arxiv_2309_02014.VectorBernstein

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Local SketchySVRG Lemmas: Hessian Stability, Local Bernstein, and Step Contraction

Formalizes Appendix A (`proofs_appendix.tex` under `\preprintfalse`, compiled lines 598–634
and 685–865: `lem:sksvrg_local_basic_lemmas` items 2–5 through
`lem:sksvrg_local_next_iterate_bound`; proof of `lem:sksvrg_local_basic_lemmas` in lines 635–684 is
`\ifpreprint`-only) from Zachary Frangella, Pratik Rathore, Shipu Zhao, and Madeleine Udell,
*PROMISE: Preconditioned Stochastic Optimization Methods by Incorporating Scalable Curvature
Estimates*, `arXiv:2309.02014` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `hessianMatrix_loewner_localNbhd`, `hessianMatrix_loewner_wStar_localNbhd`,
  `newton_error_localNbhd_sharp`, `newton_error_localNbhd_le`,
  `newton_error_wStar_localNbhd_sharp`, `grad_sub_wStar_weightedNorm_inv_le`,
  `grad_sub_wStar_weightedNorm_inv_wStar_le`, `inv_precond_approx_localNbhd`,
  `inv_precond_approx_wStar_localNbhd` (`lem:sksvrg_local_basic_lemmas`, items 2–5).
* `sksvrg_local_bernstein_bound`, `sksvrg_local_dist_norm`, `sksvrg_local_next_iterate_bound`.

## Source notes

* In `lem:sksvrg_local_next_iterate_bound` (compiled Appendix A, `proofs_appendix.tex:857-862`),
  `(1+ε₀)(1+4ε₀)ε₀+4ε₀` at `ε₀ = 1 / 6` evaluates to `107 / 108` rather than `1 / 3`. The lemma
  holds as stated via a sharper `∇²F(w_⋆)`-norm decomposition using half-radius local bounds,
  `β_g = 3 / 16`, and `b_g ≥ 911 τ_⋆^ν(N_{ε₀}(w_⋆)) log(16 (k + 1)² / δ)`.
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. Local Basic Lemmas (`lem:sksvrg_local_basic_lemmas`, Items 2–5) -/

section LocalBasicLemmas

variable {p : ℕ}

private lemma isSymm_cfcSqrt {H : Matrix (Fin p) (Fin p) ℝ} : (CFC.sqrt H).IsSymm := by
  simpa only [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq

private lemma cfcSqrt_mul_inv_self {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) :
    CFC.sqrt H * (CFC.sqrt H)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hH.isStrictlyPositive.isUnit_cfcSqrt H))

private lemma inv_cfcSqrt_mul_self {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * CFC.sqrt H = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hH.isStrictlyPositive.isUnit_cfcSqrt H))

private lemma inv_sqrt_mul_self_inv_sqrt {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * H * (CFC.sqrt H)⁻¹ = 1 := by
  simpa using hH.inv_sqrt_mul_add_mul_inv_sqrt (0 : Matrix (Fin p) (Fin 0) ℝ) 0

private lemma sqrt_mul_inv_mul_sqrt {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) :
    CFC.sqrt H * H⁻¹ * CFC.sqrt H = 1 := by
  have hinv : H⁻¹ = (CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  rw [hinv]
  calc CFC.sqrt H * ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) * CFC.sqrt H
      = (CFC.sqrt H * (CFC.sqrt H)⁻¹) * ((CFC.sqrt H)⁻¹ * CFC.sqrt H) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [cfcSqrt_mul_inv_self hH, inv_cfcSqrt_mul_self hH, Matrix.one_mul]

private lemma inv_sqrt_conj_mono_loc (H : Matrix (Fin p) (Fin p) ℝ)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hAB : A ≤ B) :
    (CFC.sqrt H)⁻¹ * A * (CFC.sqrt H)⁻¹ ≤ (CFC.sqrt H)⁻¹ * B * (CFC.sqrt H)⁻¹ := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp hAB).inv_sqrt_conj H

private lemma cfcSqrt_conj_mono_loc (H : Matrix (Fin p) (Fin p) ℝ)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hAB : A ≤ B) :
    CFC.sqrt H * A * CFC.sqrt H ≤ CFC.sqrt H * B * CFC.sqrt H := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  simpa only [conjTranspose_eq_transpose_of_trivial, isSymm_cfcSqrt.eq] using
    (Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same (CFC.sqrt H)

private lemma isSymm_inv_sqrt_conj_loc (H : Matrix (Fin p) (Fin p) ℝ)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsSymm) :
    ((CFC.sqrt H)⁻¹ * A * (CFC.sqrt H)⁻¹).IsSymm := by
  have hS : ((CFC.sqrt H)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, isSymm_cfcSqrt.eq]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS.eq, hA.eq, Matrix.mul_assoc]

private lemma smul_le_smul_of_posSemidef {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {a b : ℝ} (hab : a ≤ b) : a • A ≤ b • A :=
  Matrix.le_iff.mpr (by rw [← sub_smul]; exact hA.smul (sub_nonneg.mpr hab))

/-- Strong convexity lower bound `ν • 1 ≤ H_G(u)` on `EuclideanSpace ℝ (Fin p)`. -/
theorem hessian_smul_one_le {ν M : ℝ} {G : EuclideanSpace ℝ (Fin p) → ℝ}
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    (u : EuclideanSpace ℝ (Fin p)) :
    ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix G u :=
  smul_one_le_hessianMatrix_of_strongConvexOn hscG hHlipG.differentiable
    (hHlipG.differentiable_gradient u)

private lemma posDef_hessian_of_sc {ν M : ℝ} {G : EuclideanSpace ℝ (Fin p) → ℝ} (hν : 0 < ν)
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    (u : EuclideanSpace ℝ (Fin p)) : (Optimization.hessianMatrix G u).PosDef :=
  posDef_of_smul_one_le hν (hessian_smul_one_le hscG hHlipG u)

private lemma sandwich_of_norm_le {D : Matrix (Fin p) (Fin p) ℝ} (hD : D.IsSymm) {r : ℝ}
    (hr : ‖D‖ ≤ r) :
    -(r • (1 : Matrix (Fin p) (Fin p) ℝ)) ≤ D ∧ D ≤ r • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hq (x : Fin p → ℝ) : |x ⬝ᵥ D *ᵥ x| ≤ r * (x ⬝ᵥ x) := by
    set v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    have hv2 : ‖v‖ ^ 2 = x ⬝ᵥ x := by
      rw [← quadNormSq_one (v := v), quadNormSq_eq_dotProduct, one_mulVec]
    calc |x ⬝ᵥ D *ᵥ x| = |⟪v, D.toEuclideanLin v⟫_ℝ| := by
          rw [← quadNormSq_def, quadNormSq_eq_dotProduct D v]
      _ ≤ ‖v‖ * ‖D.toEuclideanLin v‖ := abs_real_inner_le_norm v _
      _ ≤ ‖v‖ * (r * ‖v‖) := mul_le_mul_of_nonneg_left
          ((Matrix.norm_toEuclideanLin_le D v).trans
            (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
          (norm_nonneg _)
      _ = r * (x ⬝ᵥ x) := by rw [← hv2]; ring
  have hpos {M : Matrix (Fin p) (Fin p) ℝ} (hMs : M.IsSymm) (hf : ∀ x, 0 ≤ x ⬝ᵥ M *ᵥ x) :
      M.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hMs)
      fun x ↦ by simpa only [star_trivial] using hf x
  refine ⟨Matrix.le_iff.mpr (hpos (hD.sub (Matrix.isSymm_one.smul r).neg) fun x ↦ ?_),
    Matrix.le_iff.mpr (hpos ((Matrix.isSymm_one.smul r).sub hD) fun x ↦ ?_)⟩ <;>
  · simp only [sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_neg,
      dotProduct_smul, smul_eq_mul]; linarith [(abs_le.mp (hq x)).1, (abs_le.mp (hq x)).2]

private lemma l2_opNorm_le_of_sandwich {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) {α : ℝ}
    (hα : 0 ≤ α) (hlo : -(α • (1 : Matrix (Fin p) (Fin p) ℝ)) ≤ B)
    (hhi : B ≤ α • (1 : Matrix (Fin p) (Fin p) ℝ)) : ‖B‖ ≤ α := by
  have hBh : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  rw [hBh.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hα]
  intro i; set v : Fin p → ℝ := ⇑(hBh.eigenvectorBasis i)
  have hv1 : v ⬝ᵥ v = 1 := by
    have h1 : ⟪hBh.eigenvectorBasis i, hBh.eigenvectorBasis i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hBh.eigenvectorBasis.orthonormal.1 i, one_pow]
    simpa only [v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h1
  have hBv : v ⬝ᵥ B *ᵥ v = hBh.eigenvalues i := by
    rw [hBh.mulVec_eigenvectorBasis i, dotProduct_smul, hv1, smul_eq_mul, mul_one]
  have hq1 := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg v
  have hq2 := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_neg, dotProduct_smul, smul_eq_mul, hv1, hBv] at hq1 hq2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma opNorm_one_sub_le_of_sandwich {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.IsSymm)
    {α : ℝ} (hα : 0 ≤ α) (hlo : (1 - α) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ X)
    (hhi : X ≤ (1 + α) • (1 : Matrix (Fin p) (Fin p) ℝ)) : ‖1 - X‖ ≤ α := by
  refine l2_opNorm_le_of_sandwich (Matrix.isSymm_one.sub hX) hα (Matrix.le_iff.mpr ?_)
    (Matrix.le_iff.mpr ?_)
  · have heq : (1 - X) - -(α • 1) = (1 + α) • 1 - X := by rw [add_smul, one_smul]; abel
    rw [heq]; exact Matrix.le_iff.mp hhi
  · have heq : α • 1 - (1 - X) = X - (1 - α) • 1 := by rw [sub_smul, one_smul]; abel
    rw [heq]; exact Matrix.le_iff.mp hlo

private lemma weightedNorm_conj_le {H A : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) {r : ℝ}
    (hnorm : ‖CFC.sqrt H * A * CFC.sqrt H‖ ≤ r) (u : EuclideanSpace ℝ (Fin p)) :
    Matrix.weightedNorm H (A.toEuclideanLin u) ≤ r * Matrix.weightedNorm H⁻¹ u := by
  rw [weightedNorm_eq_norm_sqrt hH.posSemidef, weightedNorm_inv_eq_norm_inv_sqrt hH]
  have heq : (CFC.sqrt H).toEuclideanLin (A.toEuclideanLin u) =
      (CFC.sqrt H * A * CFC.sqrt H).toEuclideanLin (((CFC.sqrt H)⁻¹).toEuclideanLin u) := by
    rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_assoc,
      Matrix.mul_assoc, cfcSqrt_mul_inv_self hH, Matrix.mul_one]
  rw [heq]
  exact (Matrix.norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

private lemma hessianMatrix_loewner_of_norm_sub_le {ν M α : ℝ} {G : EuclideanSpace ℝ (Fin p) → ℝ}
    (hα : 0 ≤ α) (hscG : StrongConvexOn univ ν G)
    (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    {u v : EuclideanSpace ℝ (Fin p)} (hdist : M * ‖v - u‖ ≤ α * ν) :
    (1 - α) • Optimization.hessianMatrix G u ≤ Optimization.hessianMatrix G v ∧
      Optimization.hessianMatrix G v ≤ (1 + α) • Optimization.hessianMatrix G u := by
  have hsym (w : EuclideanSpace ℝ (Fin p)) : (Optimization.hessianMatrix G w).IsSymm :=
    isSymm_hessianMatrix_of_differentiableAt (Filter.Eventually.of_forall hHlipG.differentiable)
      (hHlipG.differentiable_gradient w)
  have hnorm : ‖Optimization.hessianMatrix G v - Optimization.hessianMatrix G u‖ ≤ α * ν := by
    rw [norm_hessianMatrix_sub]; exact (hHlipG.lipschitz_hessian v u).trans hdist
  obtain ⟨hD_lo, hD_hi⟩ := sandwich_of_norm_le ((hsym v).sub (hsym u)) hnorm
  have hαν : (α • Optimization.hessianMatrix G u - (α * ν) • 1).PosSemidef := by
    rw [← smul_smul, ← smul_sub]
    exact (Matrix.le_iff.mp (hessian_smul_one_le hscG hHlipG u)).smul hα
  refine ⟨Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
  · have heq : Optimization.hessianMatrix G v - (1 - α) • Optimization.hessianMatrix G u =
        (Optimization.hessianMatrix G v - Optimization.hessianMatrix G u - -((α * ν) • 1)) +
          (α • Optimization.hessianMatrix G u - (α * ν) • 1) := by
      rw [sub_smul, one_smul]; abel
    rw [heq]; exact (Matrix.le_iff.mp hD_lo).add hαν
  · have heq : (1 + α) • Optimization.hessianMatrix G u - Optimization.hessianMatrix G v =
        (α • Optimization.hessianMatrix G u - (α * ν) • 1) +
          ((α * ν) • 1 - (Optimization.hessianMatrix G v - Optimization.hessianMatrix G u)) := by
      rw [add_smul, one_smul]; abel
    rw [heq]; exact hαν.add (Matrix.le_iff.mp hD_hi)

/-- **Local Hessian Loewner comparison (`lem:sksvrg_local_basic_lemmas`, item 2)**:
for `ν`-strongly convex `G` with `M`-Lipschitz Hessian and `w, w' ∈ localNbhd F wStar ν M ε₀`,
`(1 - ε₀) • H_G(w) ≤ H_G(w') ≤ (1 + ε₀) • H_G(w)`. -/
theorem hessianMatrix_loewner_localNbhd {F G : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w w' : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} (hν : 0 < ν) (hM : 0 < M) (hε : 0 ≤ ε₀)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    (hw : w ∈ localNbhd F wStar ν M ε₀) (hw' : w' ∈ localNbhd F wStar ν M ε₀) :
    (1 - ε₀) • Optimization.hessianMatrix G w ≤ Optimization.hessianMatrix G w' ∧
      Optimization.hessianMatrix G w' ≤ (1 + ε₀) • Optimization.hessianMatrix G w :=
  hessianMatrix_loewner_of_norm_sub_le hε hscG hHlipG
    ((mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_localNbhd hν hM hε hH hw' hw) hM.le).trans_eq
      (by field_simp [hM.ne']))

/-- **Half-radius local Hessian Loewner comparison at `wStar`**:
`(1 - ε₀ / 2) • H_G(wStar) ≤ H_G(w) ≤ (1 + ε₀ / 2) • H_G(wStar)` and symmetrically. -/
theorem hessianMatrix_loewner_wStar_localNbhd {F G : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} (hν : 0 < ν) (hM : 0 < M) (hε : 0 ≤ ε₀)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    (hw : w ∈ localNbhd F wStar ν M ε₀) :
    ((1 - ε₀ / 2) • Optimization.hessianMatrix G wStar ≤ Optimization.hessianMatrix G w ∧
      Optimization.hessianMatrix G w ≤ (1 + ε₀ / 2) • Optimization.hessianMatrix G wStar) ∧
    ((1 - ε₀ / 2) • Optimization.hessianMatrix G w ≤ Optimization.hessianMatrix G wStar ∧
      Optimization.hessianMatrix G wStar ≤
        (1 + ε₀ / 2) • Optimization.hessianMatrix G w) := by
  have h1 : M * ‖w - wStar‖ ≤ (ε₀ / 2) * ν :=
    (mul_le_mul_of_nonneg_left (norm_sub_wStar_le_of_mem_localNbhd hν hM hε hH hw) hM.le).trans_eq
      (by field_simp [hM.ne'])
  have h2 : M * ‖wStar - w‖ ≤ (ε₀ / 2) * ν := by simpa only [norm_sub_rev] using h1
  exact ⟨hessianMatrix_loewner_of_norm_sub_le (by positivity) hscG hHlipG h1,
    hessianMatrix_loewner_of_norm_sub_le (by positivity) hscG hHlipG h2⟩

private lemma intervalIntegrable_hessianLin {G : EuclideanSpace ℝ (Fin p) → ℝ} {M : ℝ}
    (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G) (wStar d : EuclideanSpace ℝ (Fin p)) :
    IntervalIntegrable
      (fun t : ℝ ↦ (Optimization.hessianMatrix G (wStar + t • d)).toEuclideanLin d)
      volume 0 1 := by
  have hcont : Continuous fun t : ℝ ↦ TauCeti.hessianOperator G (wStar + t • d) d :=
    (hHlipG.continuous_hessian.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  exact (hcont.intervalIntegrable 0 1).congr_ae <| Filter.Eventually.of_forall fun t ↦
    (toEuclideanLin_hessianMatrix (Filter.Eventually.of_forall hHlipG.differentiable)
      (hHlipG.differentiable_gradient _) d).symm

private lemma gradient_sub_eq_hessian_integral {G : EuclideanSpace ℝ (Fin p) → ℝ} {M : ℝ}
    (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G) (wStar w : EuclideanSpace ℝ (Fin p)) :
    gradient G w - gradient G wStar = ∫ t in (0 : ℝ)..1,
      (Optimization.hessianMatrix G (wStar + t • (w - wStar))).toEuclideanLin
        (w - wStar) := by
  rw [hHlipG.gradient_sub_eq_integral_hessian wStar w]
  exact intervalIntegral.integral_congr fun t _ ↦
    (toEuclideanLin_hessianMatrix (Filter.Eventually.of_forall hHlipG.differentiable)
      (hHlipG.differentiable_gradient _) (w - wStar)).symm

private lemma weightedNorm_inv_integral_matrix_le {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef)
    (B : ℝ → Matrix (Fin p) (Fin p) ℝ) (d : EuclideanSpace ℝ (Fin p)) {c : ℝ → ℝ}
    (hint : IntervalIntegrable (fun t ↦ (B t).toEuclideanLin d) volume 0 1)
    (hc_int : IntervalIntegrable c volume 0 1)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖(CFC.sqrt H)⁻¹ * B t * (CFC.sqrt H)⁻¹‖ ≤ c t) :
    Matrix.weightedNorm H⁻¹ (∫ t in (0 : ℝ)..1, (B t).toEuclideanLin d) ≤
      (∫ t in (0 : ℝ)..1, c t) * Matrix.weightedNorm H d := by
  set S := (CFC.sqrt H)⁻¹
  rw [weightedNorm_inv_eq_norm_inv_sqrt hH, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) S,
    intervalIntegral.integral_of_le zero_le_one,
    ← (Matrix.toEuclideanCLM (𝕜 := ℝ) S).integral_comp_comm hint.1,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hpt (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S ((B t).toEuclideanLin d)‖ ≤
        c t * Matrix.weightedNorm H d := by
    have hfac : Matrix.toEuclideanCLM (𝕜 := ℝ) S ((B t).toEuclideanLin d) =
        (S * B t * S).toEuclideanLin ((CFC.sqrt H).toEuclideanLin d) := by
      rw [Matrix.toEuclideanCLM_apply, ← Matrix.mul_toEuclideanLin_apply,
        ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_assoc, Matrix.mul_assoc,
        inv_cfcSqrt_mul_self hH, Matrix.mul_one]
    rw [hfac]; refine (Matrix.norm_toEuclideanLin_le _ _).trans ?_
    rw [← weightedNorm_eq_norm_sqrt hH.posSemidef]
    exact mul_le_mul_of_nonneg_right (hbound t ⟨ht.1.le, ht.2⟩) (Matrix.weightedNorm_nonneg _ _)
  exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hpt) (hc_int.mul_const _)).trans_eq
    (intervalIntegral.integral_mul_const _ _)

private lemma newton_error_of_loewner {G : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w z : EuclideanSpace ℝ (Fin p)} {ν M α : ℝ} (hν : 0 < ν)
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    (hgrad0 : gradient G wStar = 0)
    (hc_bound : ∃ c : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ c t) ∧ Continuous c ∧
      (∫ t in (0 : ℝ)..1, c t = α) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, M * ‖(wStar + t • (w - wStar)) - z‖ ≤ c t * ν) :
    Matrix.weightedNorm (Optimization.hessianMatrix G z)
        (w - wStar - (Optimization.hessianMatrix G z)⁻¹.toEuclideanLin (gradient G w)) ≤
      α * Matrix.weightedNorm (Optimization.hessianMatrix G z) (w - wStar) := by
  obtain ⟨c, hc_nn, hc_cont, hc_int, hc_dist⟩ := hc_bound
  set d := w - wStar; set Hz := Optimization.hessianMatrix G z; set S := (CFC.sqrt Hz)⁻¹
  have hHz_pd : Hz.PosDef := posDef_hessian_of_sc hν hscG hHlipG z
  have hint_γ := intervalIntegrable_hessianLin hHlipG wStar d
  have hlin_sub (A B : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
      (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
    change Matrix.toLpLin 2 2 (A - B) v = Matrix.toLpLin 2 2 A v - Matrix.toLpLin 2 2 B v
    rw [map_sub, LinearMap.sub_apply]
  have hdiff_vec : Hz.toEuclideanLin d - gradient G w = ∫ t in (0 : ℝ)..1,
      (Hz - Optimization.hessianMatrix G (wStar + t • d)).toEuclideanLin d := by
    have hgrad_int := gradient_sub_eq_hessian_integral hHlipG wStar w
    rw [hgrad0, sub_zero] at hgrad_int
    rw [show Hz.toEuclideanLin d = ∫ _t in (0 : ℝ)..1, Hz.toEuclideanLin d from by simp,
      hgrad_int, ← intervalIntegral.integral_sub
        (intervalIntegrable_const (c := Hz.toEuclideanLin d)) hint_γ]
    exact intervalIntegral.integral_congr fun t _ ↦ (hlin_sub Hz _ d).symm
  have hwn : Matrix.weightedNorm Hz (d - Hz⁻¹.toEuclideanLin (gradient G w)) =
      Matrix.weightedNorm Hz⁻¹ (Hz.toEuclideanLin d - gradient G w) := by
    have hinv_id : Hz⁻¹.toEuclideanLin (Hz.toEuclideanLin d) = d := by
      rw [← Matrix.mul_toEuclideanLin_apply,
        Matrix.nonsing_inv_mul Hz ((Matrix.isUnit_iff_isUnit_det Hz).mp hHz_pd.isUnit)]
      simp [Matrix.toEuclideanLin]
    have hmul : CFC.sqrt Hz * Hz⁻¹ = S := by
      rw [show Hz⁻¹ = S * S by
          rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self Hz hHz_pd.posSemidef.nonneg],
        ← Matrix.mul_assoc, cfcSqrt_mul_inv_self hHz_pd, Matrix.one_mul]
    rw [show d - Hz⁻¹.toEuclideanLin (gradient G w) =
        Hz⁻¹.toEuclideanLin (Hz.toEuclideanLin d - gradient G w) by rw [map_sub, hinv_id],
      weightedNorm_eq_norm_sqrt hHz_pd.posSemidef, weightedNorm_inv_eq_norm_inv_sqrt hHz_pd,
      ← Matrix.mul_toEuclideanLin_apply, hmul]
  have hint_B : IntervalIntegrable (fun t : ℝ ↦
      (Hz - Optimization.hessianMatrix G (wStar + t • d)).toEuclideanLin d) volume 0 1 :=
    ((intervalIntegrable_const (c := Hz.toEuclideanLin d)).sub hint_γ).congr_ae <|
      Filter.Eventually.of_forall fun t ↦ (hlin_sub Hz _ d).symm
  rw [hwn, hdiff_vec]
  refine (weightedNorm_inv_integral_matrix_le hHz_pd
    (fun t ↦ Hz - Optimization.hessianMatrix G (wStar + t • d)) d hint_B
    (hc_cont.intervalIntegrable 0 1) fun t ht ↦ ?_).trans_eq (by rw [hc_int])
  set Ht := Optimization.hessianMatrix G (wStar + t • d)
  have hloew := hessianMatrix_loewner_of_norm_sub_le (hc_nn t ht) hscG hHlipG (hc_dist t ht)
  have hsym_t := isSymm_hessianMatrix_of_differentiableAt
    (Filter.Eventually.of_forall hHlipG.differentiable)
    (hHlipG.differentiable_gradient (wStar + t • d))
  rw [show S * (Hz - Ht) * S = 1 - S * Ht * S by
    rw [Matrix.mul_sub, Matrix.sub_mul, inv_sqrt_mul_self_inv_sqrt hHz_pd]]
  refine opNorm_one_sub_le_of_sandwich (isSymm_inv_sqrt_conj_loc Hz hsym_t) (hc_nn t ht) ?_ ?_
  · have h1 := inv_sqrt_conj_mono_loc Hz hloew.1
    rwa [Matrix.mul_smul, Matrix.smul_mul, inv_sqrt_mul_self_inv_sqrt hHz_pd] at h1
  · have h2 := inv_sqrt_conj_mono_loc Hz hloew.2
    rwa [Matrix.mul_smul, Matrix.smul_mul, inv_sqrt_mul_self_inv_sqrt hHz_pd] at h2

/-- **Sharp exact-Newton error in local neighborhood (`lem:sksvrg_local_basic_lemmas`, item 3)**:
`‖w - wStar - H_G(w)⁻¹ ∇G(w)‖_{H_G(w)} ≤ (ε₀ / 4) ‖w - wStar‖_{H_G(w)}`. -/
theorem newton_error_localNbhd_sharp {F G : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} (hν : 0 < ν) (hM : 0 < M) (hε : 0 ≤ ε₀)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    (hgrad0 : gradient G wStar = 0) (hw : w ∈ localNbhd F wStar ν M ε₀) :
    Matrix.weightedNorm (Optimization.hessianMatrix G w)
        (w - wStar - (Optimization.hessianMatrix G w)⁻¹.toEuclideanLin (gradient G w)) ≤
      (ε₀ / 4) * Matrix.weightedNorm (Optimization.hessianMatrix G w) (w - wStar) := by
  have hnorm := norm_sub_wStar_le_of_mem_localNbhd hν hM hε hH hw
  refine newton_error_of_loewner hν hscG hHlipG hgrad0
    ⟨fun t ↦ (1 - t) * ε₀ / 2, fun t ht ↦ by positivity [sub_nonneg.mpr ht.2], by fun_prop,
      ?_, fun t ht ↦ ?_⟩
  · have hsub : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
      have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
        continuous_id'.intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      norm_num
    rw [show (fun t : ℝ ↦ (1 - t) * ε₀ / 2) = fun t ↦ (1 - t) * (ε₀ / 2) by ext; ring,
      intervalIntegral.integral_mul_const, hsub]; ring
  · have hsub : (wStar + t • (w - wStar)) - w = -((1 - t) • (w - wStar)) := by
      rw [sub_smul, one_smul]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    calc M * ((1 - t) * ‖w - wStar‖) ≤ M * ((1 - t) * (ε₀ * ν / (2 * M))) := by
          gcongr; exact sub_nonneg.mpr ht.2
      _ = ((1 - t) * ε₀ / 2) * ν := by field_simp [hM.ne']

/-- **Local exact-Newton error (`lem:sksvrg_local_basic_lemmas`, item 3)**:
`‖w - wStar - H_G(w)⁻¹ ∇G(w)‖_{H_G(w)} ≤ ε₀ ‖w - wStar‖_{H_G(w)}`. -/
theorem newton_error_localNbhd_le {F G : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} (hν : 0 < ν) (hM : 0 < M) (hε : 0 ≤ ε₀)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    (hgrad0 : gradient G wStar = 0) (hw : w ∈ localNbhd F wStar ν M ε₀) :
    Matrix.weightedNorm (Optimization.hessianMatrix G w)
        (w - wStar - (Optimization.hessianMatrix G w)⁻¹.toEuclideanLin (gradient G w)) ≤
      ε₀ * Matrix.weightedNorm (Optimization.hessianMatrix G w) (w - wStar) :=
  (newton_error_localNbhd_sharp hν hM hε hH hscG hHlipG hgrad0 hw).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Matrix.weightedNorm_nonneg _ _))

/-- **Sharp exact-Newton error at `wStar`**:
`‖w - wStar - H_G(wStar)⁻¹ ∇G(w)‖_{H_G(wStar)} ≤ (ε₀ / 4) ‖w - wStar‖_{H_G(wStar)}`. -/
theorem newton_error_wStar_localNbhd_sharp {F G : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} (hν : 0 < ν) (hM : 0 < M) (hε : 0 ≤ ε₀)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    (hgrad0 : gradient G wStar = 0) (hw : w ∈ localNbhd F wStar ν M ε₀) :
    Matrix.weightedNorm (Optimization.hessianMatrix G wStar)
        (w - wStar - (Optimization.hessianMatrix G wStar)⁻¹.toEuclideanLin (gradient G w)) ≤
      (ε₀ / 4) * Matrix.weightedNorm (Optimization.hessianMatrix G wStar) (w - wStar) := by
  have hnorm := norm_sub_wStar_le_of_mem_localNbhd hν hM hε hH hw
  refine newton_error_of_loewner hν hscG hHlipG hgrad0
    ⟨fun t ↦ t * ε₀ / 2, fun t ht ↦ by positivity [ht.1], by fun_prop, ?_, fun t ht ↦ ?_⟩
  · rw [show (fun t : ℝ ↦ t * ε₀ / 2) = fun t ↦ t * (ε₀ / 2) by ext; ring,
      intervalIntegral.integral_mul_const, integral_id]; norm_num; ring
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    calc M * (t * ‖w - wStar‖) ≤ M * (t * (ε₀ * ν / (2 * M))) := by gcongr; exact ht.1
      _ = (t * ε₀ / 2) * ν := by field_simp [hM.ne']

private lemma grad_sub_weightedNorm_inv_of_loewner {G : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w w' : EuclideanSpace ℝ (Fin p)} {ν M α : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    (hloew : ∀ t ∈ Icc (0 : ℝ) 1,
      Optimization.hessianMatrix G (wStar + t • (w - wStar)) ≤
        (1 + α) • Optimization.hessianMatrix G w') :
    Matrix.weightedNorm (Optimization.hessianMatrix G w')⁻¹ (gradient G w - gradient G wStar) ≤
      (1 + α) * Matrix.weightedNorm (Optimization.hessianMatrix G w') (w - wStar) := by
  set d := w - wStar; set H' := Optimization.hessianMatrix G w'; set S := (CFC.sqrt H')⁻¹
  have hH'_pd : H'.PosDef := posDef_hessian_of_sc hν hscG hHlipG w'
  rw [gradient_sub_eq_hessian_integral hHlipG wStar w]
  refine (weightedNorm_inv_integral_matrix_le hH'_pd (c := fun _ ↦ 1 + α)
    (fun t ↦ Optimization.hessianMatrix G (wStar + t • d)) d
    (intervalIntegrable_hessianLin hHlipG wStar d) intervalIntegrable_const fun t ht ↦ ?_).trans_eq
    (by simp)
  set Ht := Optimization.hessianMatrix G (wStar + t • d)
  have hHt_pd : Ht.PosDef := posDef_hessian_of_sc hν hscG hHlipG (wStar + t • d)
  have hconj_hi : S * Ht * S ≤ (1 + α) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul, inv_sqrt_mul_self_inv_sqrt hH'_pd] using
      inv_sqrt_conj_mono_loc H' (hloew t ht)
  have hconj_lo : -((1 + α) • (1 : Matrix (Fin p) (Fin p) ℝ)) ≤ S * Ht * S :=
    (Matrix.le_iff.mpr (by rw [zero_sub, neg_neg]; exact Matrix.PosSemidef.one.smul (by linarith)) :
        -((1 + α) • 1) ≤ (0 : Matrix (Fin p) (Fin p) ℝ)).trans
      (Matrix.le_iff.mpr (by rw [sub_zero]; exact hHt_pd.posSemidef.inv_sqrt_conj H'))
  exact l2_opNorm_le_of_sandwich (isSymm_inv_sqrt_conj_loc H' hHt_pd.isHermitian.isSymm)
    (by linarith) hconj_lo hconj_hi

/-- **Local gradient Lipschitzness in inverse Hessian norm (`lem:sksvrg_local_basic_lemmas`,
item 4)**: `‖∇G(w) - ∇G(wStar)‖_{H_G(w')⁻¹} ≤ (1 + ε₀) ‖w - wStar‖_{H_G(w')}`. -/
theorem grad_sub_wStar_weightedNorm_inv_le {F G : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w w' : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} (hν : 0 < ν) (hM : 0 < M) (hε : 0 ≤ ε₀)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    (hw : w ∈ localNbhd F wStar ν M ε₀) (hw' : w' ∈ localNbhd F wStar ν M ε₀) :
    Matrix.weightedNorm (Optimization.hessianMatrix G w')⁻¹ (gradient G w - gradient G wStar) ≤
      (1 + ε₀) * Matrix.weightedNorm (Optimization.hessianMatrix G w') (w - wStar) :=
  grad_sub_weightedNorm_inv_of_loewner hν hε hscG hHlipG fun _t ht ↦
    (hessianMatrix_loewner_localNbhd hν hM hε hH hscG hHlipG hw'
      ((convex_localNbhd wStar ν M ε₀ (posDef_of_smul_one_le hν hH).posSemidef).add_smul_sub_mem
        (self_mem_localNbhd (F := F) wStar hν.le hM.le hε) hw ht)).2

/-- **Half-radius gradient bound at `wStar`**:
`‖∇G(w) - ∇G(wStar)‖_{H_G(wStar)⁻¹} ≤ (1 + ε₀ / 2) ‖w - wStar‖_{H_G(wStar)}`. -/
theorem grad_sub_wStar_weightedNorm_inv_wStar_le {F G : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} (hν : 0 < ν) (hM : 0 < M) (hε : 0 ≤ ε₀)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hscG : StrongConvexOn univ ν G) (hHlipG : PaperLib.Optimization.HasLipschitzHessian M G)
    (hw : w ∈ localNbhd F wStar ν M ε₀) :
    Matrix.weightedNorm (Optimization.hessianMatrix G wStar)⁻¹ (gradient G w - gradient G wStar) ≤
      (1 + ε₀ / 2) *
        Matrix.weightedNorm (Optimization.hessianMatrix G wStar) (w - wStar) :=
  grad_sub_weightedNorm_inv_of_loewner hν (by positivity) hscG hHlipG fun _t ht ↦
    (hessianMatrix_loewner_wStar_localNbhd hν hM hε hH hscG hHlipG
      ((convex_localNbhd wStar ν M ε₀ (posDef_of_smul_one_le hν hH).posSemidef).add_smul_sub_mem
        (self_mem_localNbhd (F := F) wStar hν.le hM.le hε) hw ht)).1.2

private lemma conj_inv_sub_norm_of_loewner {H P : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef)
    (hP : P.PosDef) {a b r : ℝ} (hr : 0 ≤ r) (ha : 1 - r ≤ a) (hb : b ≤ 1 + r)
    (hlo : a • H⁻¹ ≤ P⁻¹) (hhi : P⁻¹ ≤ b • H⁻¹) :
    ‖CFC.sqrt H * (H⁻¹ - P⁻¹) * CFC.sqrt H‖ ≤ r := by
  have hsym : (CFC.sqrt H * P⁻¹ * CFC.sqrt H).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, isSymm_cfcSqrt.eq,
      hP.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hsand : CFC.sqrt H * (H⁻¹ - P⁻¹) * CFC.sqrt H = 1 - CFC.sqrt H * P⁻¹ * CFC.sqrt H := by
    rw [Matrix.mul_sub, Matrix.sub_mul, sqrt_mul_inv_mul_sqrt hH]
  rw [hsand]; refine opNorm_one_sub_le_of_sandwich hsym hr ?_ ?_
  · have h1 := cfcSqrt_conj_mono_loc H
      ((smul_le_smul_of_posSemidef hH.inv.posSemidef ha).trans hlo)
    rwa [Matrix.mul_smul, Matrix.smul_mul, sqrt_mul_inv_mul_sqrt hH] at h1
  · have h2 := cfcSqrt_conj_mono_loc H
      (hhi.trans (smul_le_smul_of_posSemidef hH.inv.posSemidef hb))
    rwa [Matrix.mul_smul, Matrix.smul_mul, sqrt_mul_inv_mul_sqrt hH] at h2

private lemma inv_precond_bounds_from_loewner {H₀ H P : Matrix (Fin p) (Fin p) ℝ} {ε₀ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hH₀ : H₀.PosDef) (hH : H.PosDef) (hP : P.PosDef)
    (happrox : IsSpectralApprox ε₀ P H₀) (hlo : a • H ≤ H₀) (hhi : H₀ ≤ b • H) :
    ((1 - ε₀) / b) • H⁻¹ ≤ P⁻¹ ∧ P⁻¹ ≤ ((1 + ε₀) / a) • H⁻¹ := by
  have hinv_P := happrox.inv_bounds hP
  have h1m : (1 - ε₀) • H₀⁻¹ ≤ P⁻¹ := Matrix.le_iff.mpr (by
    have hsm := (Matrix.le_iff.mp hinv_P.2).smul happrox.one_sub_pos.le
    rwa [smul_sub, smul_smul, mul_inv_cancel₀ happrox.one_sub_pos.ne', one_smul] at hsm)
  have h1p : P⁻¹ ≤ (1 + ε₀) • H₀⁻¹ := Matrix.le_iff.mpr (by
    have hsm := (Matrix.le_iff.mp hinv_P.1).smul happrox.one_add_pos.le
    rwa [smul_sub, smul_smul, mul_inv_cancel₀ happrox.one_add_pos.ne', one_smul] at hsm)
  have hH₀_lo : b⁻¹ • H⁻¹ ≤ H₀⁻¹ := by
    have h := hH₀.inv_le_inv hhi; rwa [inv_smul_posDef_real hH hb] at h
  have hH₀_hi : H₀⁻¹ ≤ a⁻¹ • H⁻¹ := by
    have h := (hH.smul ha).inv_le_inv hlo; rwa [inv_smul_posDef_real hH ha] at h
  refine ⟨le_trans (Matrix.le_iff.mpr ?_) h1m, h1p.trans (Matrix.le_iff.mpr ?_)⟩ <;>
  · rw [div_eq_mul_inv, mul_smul, ← smul_sub]
    first | exact (Matrix.le_iff.mp hH₀_lo).smul happrox.one_sub_pos.le
          | exact (Matrix.le_iff.mp hH₀_hi).smul happrox.one_add_pos.le

/-- **Inverse preconditioner uniform approximation (`lem:sksvrg_local_basic_lemmas`, item 5)**:
for `0 < ε₀ ≤ 1 / 6`, `w₀, w ∈ localNbhd F wStar ν M ε₀`, `P.PosDef`, and
`IsSpectralApprox ε₀ P (H_F w₀)`:
`(1 - 3 ε₀) • (H_F w)⁻¹ ≤ P⁻¹ ≤ (1 + 3 ε₀) • (H_F w)⁻¹` and
`‖(H_F w)^{1/2} ((H_F w)⁻¹ - P⁻¹) (H_F w)^{1/2}‖ ≤ 3 ε₀`. -/
theorem inv_precond_approx_localNbhd {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w₀ w : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hν : 0 < ν) (hM : 0 < M) (hε0 : 0 < ε₀) (hε6 : ε₀ ≤ 1 / 6)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hscF : StrongConvexOn univ ν F) (hHlipF : PaperLib.Optimization.HasLipschitzHessian M F)
    (hw₀ : w₀ ∈ localNbhd F wStar ν M ε₀) (hw : w ∈ localNbhd F wStar ν M ε₀)
    (hP : P.PosDef) (happrox : IsSpectralApprox ε₀ P (Optimization.hessianMatrix F w₀)) :
    (1 - 3 * ε₀) • (Optimization.hessianMatrix F w)⁻¹ ≤ P⁻¹ ∧
      P⁻¹ ≤ (1 + 3 * ε₀) • (Optimization.hessianMatrix F w)⁻¹ ∧
      ‖CFC.sqrt (Optimization.hessianMatrix F w) *
        ((Optimization.hessianMatrix F w)⁻¹ - P⁻¹) *
        CFC.sqrt (Optimization.hessianMatrix F w)‖ ≤ 3 * ε₀ := by
  have hHw := posDef_hessian_of_sc hν hscF hHlipF w
  have hloew := hessianMatrix_loewner_localNbhd hν hM hε0.le hH hscF hHlipF hw hw₀
  have h1mε : 0 < 1 - ε₀ := by linarith
  have h1pε : 0 < 1 + ε₀ := by linarith
  have hbounds := inv_precond_bounds_from_loewner h1mε h1pε (happrox.posDef hP) hHw hP happrox
    hloew.1 hloew.2
  have hlo_cmp : 1 - 3 * ε₀ ≤ (1 - ε₀) / (1 + ε₀) := by rw [le_div_iff₀ h1pε]; nlinarith
  have hhi_cmp : (1 + ε₀) / (1 - ε₀) ≤ 1 + 3 * ε₀ := by rw [div_le_iff₀ h1mε]; nlinarith
  exact ⟨(smul_le_smul_of_posSemidef hHw.inv.posSemidef hlo_cmp).trans hbounds.1,
    hbounds.2.trans (smul_le_smul_of_posSemidef hHw.inv.posSemidef hhi_cmp),
    conj_inv_sub_norm_of_loewner hHw hP (by linarith) hlo_cmp hhi_cmp hbounds.1 hbounds.2⟩

/-- **Sharp inverse preconditioner approximation at `wStar`**:
for `0 < ε₀ ≤ 1 / 6`, `w₀ ∈ localNbhd`, `P.PosDef`, and `IsSpectralApprox ε₀ P (H_F w₀)`:
`((1 - ε₀) / (1 + ε₀ / 2)) • H_*⁻¹ ≤ P⁻¹ ≤ ((1 + ε₀) / (1 - ε₀ / 2)) • H_*⁻¹`,
`(10 / 13) • H_*⁻¹ ≤ P⁻¹ ≤ (14 / 11) • H_*⁻¹`, and
`‖H_*^{1/2} (H_*⁻¹ - P⁻¹) H_*^{1/2}‖ ≤ 3 / 11`. -/
theorem inv_precond_approx_wStar_localNbhd {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {wStar w₀ : EuclideanSpace ℝ (Fin p)} {ν M ε₀ : ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hν : 0 < ν) (hM : 0 < M) (hε0 : 0 < ε₀) (hε6 : ε₀ ≤ 1 / 6)
    (hH : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix F wStar)
    (hscF : StrongConvexOn univ ν F) (hHlipF : PaperLib.Optimization.HasLipschitzHessian M F)
    (hw₀ : w₀ ∈ localNbhd F wStar ν M ε₀) (hP : P.PosDef)
    (happrox : IsSpectralApprox ε₀ P (Optimization.hessianMatrix F w₀)) :
    ((1 - ε₀) / (1 + ε₀ / 2)) • (Optimization.hessianMatrix F wStar)⁻¹ ≤ P⁻¹ ∧
      P⁻¹ ≤ ((1 + ε₀) / (1 - ε₀ / 2)) • (Optimization.hessianMatrix F wStar)⁻¹ ∧
      (10 / 13 : ℝ) • (Optimization.hessianMatrix F wStar)⁻¹ ≤ P⁻¹ ∧
      P⁻¹ ≤ (14 / 11 : ℝ) • (Optimization.hessianMatrix F wStar)⁻¹ ∧
      ‖CFC.sqrt (Optimization.hessianMatrix F wStar) *
        ((Optimization.hessianMatrix F wStar)⁻¹ - P⁻¹) *
        CFC.sqrt (Optimization.hessianMatrix F wStar)‖ ≤ 3 / 11 := by
  have hHstar : (Optimization.hessianMatrix F wStar).PosDef := posDef_of_smul_one_le hν hH
  have hloew := (hessianMatrix_loewner_wStar_localNbhd hν hM hε0.le hH hscF hHlipF hw₀).1
  have h1m2 : 0 < 1 - ε₀ / 2 := by linarith
  have h1p2 : 0 < 1 + ε₀ / 2 := by linarith
  have hbounds := inv_precond_bounds_from_loewner h1m2 h1p2 (happrox.posDef hP) hHstar hP happrox
    hloew.1 hloew.2
  have hlo_rat : (10 / 13 : ℝ) • (Optimization.hessianMatrix F wStar)⁻¹ ≤ P⁻¹ :=
    (smul_le_smul_of_posSemidef hHstar.inv.posSemidef
      (by rw [le_div_iff₀ h1p2]; linarith)).trans hbounds.1
  have hhi_rat : P⁻¹ ≤ (14 / 11 : ℝ) • (Optimization.hessianMatrix F wStar)⁻¹ :=
    hbounds.2.trans (smul_le_smul_of_posSemidef hHstar.inv.posSemidef
      (by rw [div_le_iff₀ h1m2]; linarith))
  exact ⟨hbounds.1, hbounds.2, hlo_rat, hhi_rat,
    conj_inv_sub_norm_of_loewner hHstar hP (by norm_num) (by linarith) (by linarith)
      hlo_rat hhi_rat⟩

end LocalBasicLemmas

/-! ### 2. Local Bernstein, Exact-Newton Distance, and Next-Iterate Contraction -/

section LocalConcentrationAndStep

private lemma strongConvexOn_avg {n p : ℕ} {ν : ℝ}
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hn : 0 < n) (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hsc_comp : ∀ i : Fin n, StrongConvexOn univ ν (F_comp i)) : StrongConvexOn univ ν F := by
  rw [strongConvexOn_iff_convex]
  have hconv_i : ∀ i : Fin n, ConvexOn ℝ univ (fun x ↦ F_comp i x - ν / 2 * ‖x‖ ^ 2) :=
    fun i ↦ strongConvexOn_iff_convex.mp (hsc_comp i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show (fun x : EuclideanSpace ℝ (Fin p) ↦ F x - ν / 2 * ‖x‖ ^ 2) =
      fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (F_comp i x - ν / 2 * ‖x‖ ^ 2) by
    ext x; rw [hF x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    (hconv_i i).2 (mem_univ x) (mem_univ y) ha hb hab) (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma loewner_le_const_mul_weightedNorm_sq {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {τ : ℝ} (hle : A ≤ τ • B)
    (x : EuclideanSpace ℝ (Fin p)) :
    Matrix.weightedNorm A x ^ 2 ≤ τ * Matrix.weightedNorm B x ^ 2 := by
  rw [← quadNormSq_eq_weightedNorm_sq hA, ← quadNormSq_eq_weightedNorm_sq hB]
  simpa [quadNormSq_smul_left] using quadNormSq_mono hle x

/-- Strong convexity and Hessian Lipschitzness transfer from components to the finite-sum average
`F x = (n : ℝ)⁻¹ * ∑ i, F_comp i x`. -/
theorem local_finite_sum_props {n p : ℕ} {ν M : ℝ}
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hn : 0 < n) (hM : 0 ≤ M) (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hsc_comp : ∀ i : Fin n, StrongConvexOn univ ν (F_comp i))
    (hHlip_comp : ∀ i : Fin n, PaperLib.Optimization.HasLipschitzHessian M (F_comp i)) :
    StrongConvexOn univ ν F ∧ PaperLib.Optimization.HasLipschitzHessian M F :=
  ⟨strongConvexOn_avg hn hF hsc_comp,
    (funext hF) ▸ PaperLib.Optimization.hasLipschitzHessian_avg hM hHlip_comp⟩

private lemma weightedNorm_le_sqrt_mul_of_loewner {p : ℕ} {A C : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) {r : ℝ} (hr : 0 ≤ r) (hle : A ≤ r • C)
    (u : EuclideanSpace ℝ (Fin p)) :
    Matrix.weightedNorm A u ≤ Real.sqrt r * Matrix.weightedNorm C u := by
  have hsq := loewner_le_const_mul_weightedNorm_sq hA hC hle u
  rw [show r * Matrix.weightedNorm C u ^ 2 = (Real.sqrt r * Matrix.weightedNorm C u) ^ 2 by
    rw [mul_pow, Real.sq_sqrt hr]] at hsq
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg r) (Matrix.weightedNorm_nonneg C u)) hsq

private lemma svrgGradEst_split {n p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hg_full : ∀ x, g_full x = gradient F x) (B : Finset (Fin n))
    (w_k wHat wStar : EuclideanSpace ℝ (Fin p)) :
    let d₁ := minibatchGrad g_comp B w_k - minibatchGrad g_comp B wStar - gradient F w_k
    let d₂ := minibatchGrad g_comp B wHat - minibatchGrad g_comp B wStar - gradient F wHat
    svrgGradEst g_comp g_full B w_k wHat = gradient F w_k + d₁ - d₂ := by
  rw [svrgGradEst_def, hg_full wHat]; abel

/-- **Local Bernstein bound (`lem:sksvrg_local_bernstein_bound`)**:
for `0 < ε₀ ≤ 1 / 6`, `0 < β_g < 1`, `0 < δ ≤ 1`, `1 ≤ τ` dominating `hessianDissim`,
`w, w' ∈ localNbhd F wStar ν M ε₀`, and `32 * τ * log(8 / δ) / β_g ^ 2 ≤ b_g`,
`‖minibatchGrad g_comp B w - minibatchGrad g_comp B wStar - gradient F w‖_{H_F(w')⁻¹} ≤
β_g * ‖w - wStar‖_{H_F(w')}` holds with probability at least `1 - δ`. -/
theorem sksvrg_local_bernstein_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 0 < n) (hb_pos : 0 < b_g) (e : Fin b_g ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {wStar w w' : EuclideanSpace ℝ (Fin p)} {ν M ε₀ β_g δ τ : ℝ}
    (hν : 0 < ν) (hM : 0 < M) (hε0 : 0 < ε₀) (hε6 : ε₀ ≤ 1 / 6) (hβ0 : 0 < β_g) (hβ1 : β_g < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ1 : 1 ≤ τ)
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hg_comp : ∀ i x, g_comp i x = gradient (F_comp i) x)
    (hsc_comp : ∀ i : Fin n, StrongConvexOn univ ν (F_comp i))
    (hHlip_comp : ∀ i : Fin n, PaperLib.Optimization.HasLipschitzHessian M (F_comp i))
    (hgrad0 : gradient F wStar = 0) (hτ : hessianDissim F_comp (localNbhd F wStar ν M ε₀) ≤ τ)
    (hw : w ∈ localNbhd F wStar ν M ε₀) (hw' : w' ∈ localNbhd F wStar ν M ε₀)
    (hbg : 32 * τ * Real.log (8 / δ) / β_g ^ 2 ≤ b_g) :
    1 - δ ≤ μ.real {ω | Matrix.weightedNorm (Optimization.hessianMatrix F w')⁻¹
        (minibatchGrad g_comp (permBatch e (π ω)) w -
          minibatchGrad g_comp (permBatch e (π ω)) wStar - gradient F w) ≤
        β_g * Matrix.weightedNorm (Optimization.hessianMatrix F w') (w - wStar)} := by
  have hμ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  obtain ⟨hscF, hHlipF⟩ := local_finite_sum_props hn hM.le hF hsc_comp hHlip_comp
  have hH_star := hessian_smul_one_le hscF hHlipF wStar
  set H' := Optimization.hessianMatrix F w'
  have hH'_pd : H'.PosDef := posDef_hessian_of_sc hν hscF hHlipF w'
  by_cases hww : w = wStar
  · subst hww
    have huniv : {ω : Ω | Matrix.weightedNorm H'⁻¹ (minibatchGrad g_comp (permBatch e (π ω)) w -
        minibatchGrad g_comp (permBatch e (π ω)) w - gradient F w) ≤
        β_g * Matrix.weightedNorm H' (w - w)} = Set.univ := by ext ω; simp [hgrad0]
    rw [huniv, probReal_univ]; linarith
  · have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
    have hwn_pos : 0 < Matrix.weightedNorm H' (w - wStar) := lt_iff_le_and_ne.mpr
      ⟨Matrix.weightedNorm_nonneg _ _, fun h ↦ hww (sub_eq_zero.mp
        ((Matrix.weightedNorm_eq_zero_iff_of_posDef hH'_pd).mp h.symm))⟩
    set R := 2 * (1 + ε₀) * τ * Matrix.weightedNorm H' (w - wStar)
    set ς := Real.sqrt (2 * (1 + ε₀) ^ 2 * τ) * Matrix.weightedNorm H' (w - wStar)
    let v : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦ g_comp i w - g_comp i wStar - gradient F w
    have hgrad_avg (x : EuclideanSpace ℝ (Fin p)) :
        gradient F x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (F_comp i) x := by
      rw [funext hF,
        PaperLib.Optimization.gradient_avg F_comp (fun i ↦ (hHlip_comp i).differentiable x)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hz_sum : ∑ i : Fin n, gradient (F_comp i) wStar = 0 := by
      have h2 := congrArg ((n : ℝ) • ·) (hgrad_avg wStar)
      rwa [hgrad0, smul_zero, smul_smul, mul_inv_cancel₀ hn_ne, one_smul, eq_comm] at h2
    have hv_sum : ∑ i : Fin n, v i = 0 := by
      have h1 : ∑ i : Fin n, (gradient (F_comp i) w - gradient (F_comp i) wStar) =
          (n : ℝ) • gradient F w := by
        rw [Finset.sum_sub_distrib, hz_sum, sub_zero, hgrad_avg w, smul_smul,
          mul_inv_cancel₀ hn_ne, one_smul]
      simp only [v, hg_comp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, h1, sub_self]
    have hHi_le (i : Fin n) : Optimization.hessianMatrix (F_comp i) w' ≤ τ • H' :=
      hessianMatrix_le_of_hessianDissim_le hn hF (fun j ↦ (hHlip_comp j).differentiable)
        (fun u _ j ↦ (hHlip_comp j).differentiable_gradient u)
        (fun u _ j ↦ (posDef_hessian_of_sc hν (hsc_comp j) (hHlip_comp j) u).posSemidef)
        (fun u _ ↦ posDef_hessian_of_sc hν hscF hHlipF u) hτ hw' i
    have hHinv_le (i : Fin n) : H'⁻¹ ≤ τ • (Optimization.hessianMatrix (F_comp i) w')⁻¹ := by
      have hinv := (posDef_hessian_of_sc hν (hsc_comp i) (hHlip_comp i) w').inv_le_inv (hHi_le i)
      rw [inv_smul_posDef_real hH'_pd hτ_pos] at hinv
      have hsm := (Matrix.le_iff.mp hinv).smul hτ_pos.le
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul] at hsm
      exact Matrix.le_iff.mpr hsm
    have hcomp_wn (i : Fin n) : Matrix.weightedNorm H'⁻¹ (g_comp i w - g_comp i wStar) ^ 2 ≤
        (1 + ε₀) ^ 2 * τ *
          Matrix.weightedNorm (Optimization.hessianMatrix (F_comp i) w') (w - wStar) ^ 2 := by
      have hHi_pd := posDef_hessian_of_sc hν (hsc_comp i) (hHlip_comp i) w'
      have h1 := loewner_le_const_mul_weightedNorm_sq hH'_pd.inv.posSemidef hHi_pd.inv.posSemidef
        (hHinv_le i) (g_comp i w - g_comp i wStar)
      have h2 := grad_sub_wStar_weightedNorm_inv_le hν hM hε0.le hH_star (hsc_comp i)
        (hHlip_comp i) hw hw'
      rw [hg_comp, hg_comp] at h1 ⊢
      have h2_sq := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) h2 2; rw [mul_pow] at h2_sq
      exact h1.trans ((mul_le_mul_of_nonneg_left h2_sq hτ_pos.le).trans_eq (by ring))
    have hv_bdd (i : Fin n) : Matrix.weightedNorm H'⁻¹ (v i) ≤ R := by
      have hHi_sq := loewner_le_const_mul_weightedNorm_sq
        (posDef_hessian_of_sc hν (hsc_comp i) (hHlip_comp i) w').posSemidef hH'_pd.posSemidef
        (hHi_le i) (w - wStar)
      have hterm1 : Matrix.weightedNorm H'⁻¹ (g_comp i w - g_comp i wStar) ≤
          (1 + ε₀) * τ * Matrix.weightedNorm H' (w - wStar) :=
        le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
          ((hcomp_wn i).trans (mul_le_mul_of_nonneg_left hHi_sq (by positivity))).trans_eq (by ring)
      have hterm2 : Matrix.weightedNorm H'⁻¹ (gradient F w) ≤
          (1 + ε₀) * τ * Matrix.weightedNorm H' (w - wStar) := by
        have hfg := grad_sub_wStar_weightedNorm_inv_le hν hM hε0.le hH_star hscF hHlipF hw hw'
        rw [hgrad0, sub_zero] at hfg; rw [mul_assoc (1 + ε₀) τ]
        exact hfg.trans (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (Matrix.weightedNorm_nonneg _ _) hτ1) (by positivity))
      calc Matrix.weightedNorm H'⁻¹ (v i)
          = Matrix.weightedNorm H'⁻¹ ((g_comp i w - g_comp i wStar) + (-gradient F w)) := by
            simp only [v, sub_eq_add_neg]
        _ ≤ Matrix.weightedNorm H'⁻¹ (g_comp i w - g_comp i wStar) +
              Matrix.weightedNorm H'⁻¹ (-gradient F w) :=
            Matrix.weightedNorm_add_le_of_posSemidef hH'_pd.inv.posSemidef _ _
        _ ≤ R := by rw [Matrix.weightedNorm_neg]; dsimp only [R]; linarith
    have hv_var : (n : ℝ)⁻¹ * ∑ i : Fin n, Matrix.weightedNorm H'⁻¹ (v i) ^ 2 ≤ ς ^ 2 := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      have hm_eq : ((Finset.univ : Finset (Fin n)).card : ℝ)⁻¹ •
          ∑ i : Fin n, (g_comp i w - g_comp i wStar) = gradient F w := by
        simp only [Finset.card_univ, Fintype.card_fin, hg_comp, Finset.sum_sub_distrib, smul_sub]
        rw [← hgrad_avg w, hz_sum, smul_zero, sub_zero]
      have hvar_le := weightedNorm_variance_le_second_moment_finset
        (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty) hH'_pd.inv.posSemidef
        (fun i ↦ g_comp i w - g_comp i wStar)
      simp only [Finset.card_univ, Fintype.card_fin] at hm_eq hvar_le
      rw [hm_eq] at hvar_le
      have hterm_H (i : Fin n) :
          Matrix.weightedNorm (Optimization.hessianMatrix (F_comp i) w') (w - wStar) ^ 2 =
            ⟪w - wStar,
              (Optimization.hessianMatrix (F_comp i) w').toEuclideanLin (w - wStar)⟫_ℝ := by
        rw [← quadNormSq_eq_weightedNorm_sq
          (posDef_hessian_of_sc hν (hsc_comp i) (hHlip_comp i) w').posSemidef, quadNormSq_def]
      have havg_H : (n : ℝ)⁻¹ * ∑ i : Fin n,
          Matrix.weightedNorm (Optimization.hessianMatrix (F_comp i) w') (w - wStar) ^ 2 =
          Matrix.weightedNorm H' (w - wStar) ^ 2 := by
        simp_rw [hterm_H]
        have hmat := hessianMatrix_avg_eq F_comp (fun i ↦ (hHlip_comp i).differentiable)
          (fun i ↦ (hHlip_comp i).differentiable_gradient w')
        rw [← funext hF] at hmat
        have hlin_avg : (n : ℝ)⁻¹ • ∑ i : Fin n,
            (Optimization.hessianMatrix (F_comp i) w').toEuclideanLin (w - wStar) =
            H'.toEuclideanLin (w - wStar) := by
          dsimp only [H']; rw [hmat]
          change (n : ℝ)⁻¹ • ∑ i : Fin n,
            (Matrix.toLpLin 2 2 (Optimization.hessianMatrix (F_comp i) w')) (w - wStar) =
            (Matrix.toLpLin 2 2 ((n : ℝ)⁻¹ • ∑ i : Fin n,
              Optimization.hessianMatrix (F_comp i) w')) (w - wStar)
          rw [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
        rw [← inner_sum, ← real_inner_smul_right, hlin_avg, ← quadNormSq_def,
          quadNormSq_eq_weightedNorm_sq hH'_pd.posSemidef]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, Matrix.weightedNorm H'⁻¹ (v i) ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              Matrix.weightedNorm H'⁻¹ (g_comp i w - g_comp i wStar) ^ 2 := hvar_le
        _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((1 + ε₀) ^ 2 * τ *
              Matrix.weightedNorm (Optimization.hessianMatrix (F_comp i) w') (w - wStar) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcomp_wn i) (by positivity)
        _ = (1 + ε₀) ^ 2 * τ * Matrix.weightedNorm H' (w - wStar) ^ 2 := by
            rw [← Finset.mul_sum, mul_left_comm, havg_H]
        _ ≤ 2 * (1 + ε₀) ^ 2 * τ * Matrix.weightedNorm H' (w - wStar) ^ 2 := by
            have hnn : 0 ≤ (1 + ε₀) ^ 2 * τ * Matrix.weightedNorm H' (w - wStar) ^ 2 := by
              positivity
            linarith
        _ = ς ^ 2 := by dsimp only [ς]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hbern := (weightedNorm_inv_bernstein_withoutReplacement hb_pos e hπ hH'_pd
      (by positivity) (by positivity) v hv_sum hv_bdd hv_var).2 hδ0 hδ1
    set L_val := τ * Real.log (8 / δ) / (b_g : ℝ)
    have hlog_nn : 0 ≤ Real.log (8 / δ) :=
      Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    have hL_nn : 0 ≤ L_val := by dsimp only [L_val]; positivity
    have hL_le : L_val ≤ β_g ^ 2 / 32 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hb_pos)]
      have h1 := (div_le_iff₀ (sq_pos_of_pos hβ0)).mp hbg; nlinarith
    have hL_le_lin : L_val ≤ β_g / 32 :=
      hL_le.trans (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))
    have ht1 : Real.sqrt (4 * ς ^ 2 * Real.log (8 / δ) / b_g) ≤
        (7 / 12) * β_g * Matrix.weightedNorm H' (w - wStar) := by
      have hsq_eq : 4 * ς ^ 2 * Real.log (8 / δ) / b_g =
          (8 * (1 + ε₀) ^ 2 * L_val) * Matrix.weightedNorm H' (w - wStar) ^ 2 := by
        dsimp only [ς, L_val]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hsq_le : 8 * (1 + ε₀) ^ 2 * L_val ≤ ((7 / 12) * β_g) ^ 2 :=
        (by gcongr; linarith : 8 * (1 + ε₀) ^ 2 * L_val ≤
          8 * (7 / 6 : ℝ) ^ 2 * (β_g ^ 2 / 32)).trans_eq (by ring)
      rw [hsq_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (Matrix.weightedNorm_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity)))
        (Matrix.weightedNorm_nonneg _ _)
    have ht2 : 4 * R * Real.log (8 / δ) / (3 * b_g) ≤
        (7 / 72) * β_g * Matrix.weightedNorm H' (w - wStar) :=
      calc 4 * R * Real.log (8 / δ) / (3 * b_g)
          = (8 / 3) * (1 + ε₀) * L_val * Matrix.weightedNorm H' (w - wStar) := by
            dsimp only [R, L_val]; ring
        _ ≤ (8 / 3) * (7 / 6 : ℝ) * (β_g / 32) * Matrix.weightedNorm H' (w - wStar) := by
            gcongr; linarith
        _ = (7 / 72) * β_g * Matrix.weightedNorm H' (w - wStar) := by ring
    have hmin_avg (ω : Ω) :
        miniBatchAvg v (permBatch e (π ω)) = minibatchGrad g_comp (permBatch e (π ω)) w -
          minibatchGrad g_comp (permBatch e (π ω)) wStar - gradient F w := by
      rw [miniBatchAvg_permBatch, minibatchGrad_permBatch, minibatchGrad_permBatch]
      simp only [v, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [inv_smul_smul₀ (show (b_g : ℝ) ≠ 0 by positivity)]
    refine hbern.trans (measureReal_mono fun ω hω ↦ ?_)
    change Matrix.weightedNorm H'⁻¹ (miniBatchAvg v (permBatch e (π ω))) ≤ _ at hω
    change Matrix.weightedNorm H'⁻¹ (minibatchGrad g_comp (permBatch e (π ω)) w -
        minibatchGrad g_comp (permBatch e (π ω)) wStar - gradient F w) ≤
      β_g * Matrix.weightedNorm H' (w - wStar)
    rw [← hmin_avg ω]
    have hsum_coeff : (7 / 12 : ℝ) * β_g * Matrix.weightedNorm H' (w - wStar) +
        (7 / 72 : ℝ) * β_g * Matrix.weightedNorm H' (w - wStar) ≤
        β_g * Matrix.weightedNorm H' (w - wStar) := by
      nlinarith [mul_nonneg hβ0.le (Matrix.weightedNorm_nonneg H' (w - wStar))]
    exact hω.trans (by linarith [add_le_add ht1 ht2])

private lemma two_bernstein_events_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 0 < n) (hb_pos : 0 < b_g) (e : Fin b_g ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {wStar w₁ w₂ w' : EuclideanSpace ℝ (Fin p)} {ν M ε₀ β_g δ τ : ℝ} (k : ℕ)
    (hν : 0 < ν) (hM : 0 < M) (hε0 : 0 < ε₀) (hε6 : ε₀ ≤ 1 / 6) (hβ0 : 0 < β_g) (hβ1 : β_g < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ1 : 1 ≤ τ)
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hg_comp : ∀ i x, g_comp i x = gradient (F_comp i) x)
    (hsc_comp : ∀ i : Fin n, StrongConvexOn univ ν (F_comp i))
    (hHlip_comp : ∀ i : Fin n, PaperLib.Optimization.HasLipschitzHessian M (F_comp i))
    (hgrad0 : gradient F wStar = 0) (hτ : hessianDissim F_comp (localNbhd F wStar ν M ε₀) ≤ τ)
    (hw₁ : w₁ ∈ localNbhd F wStar ν M ε₀) (hw₂ : w₂ ∈ localNbhd F wStar ν M ε₀)
    (hw' : w' ∈ localNbhd F wStar ν M ε₀)
    (hbg : 32 * τ * Real.log (16 * ((k : ℝ) + 1) ^ 2 / δ) / β_g ^ 2 ≤ b_g) :
    let H' := Optimization.hessianMatrix F w'
    1 - δ / ((k : ℝ) + 1) ^ 2 ≤ μ.real {ω |
      Matrix.weightedNorm H'⁻¹ (minibatchGrad g_comp (permBatch e (π ω)) w₁ -
        minibatchGrad g_comp (permBatch e (π ω)) wStar - gradient F w₁) ≤
        β_g * Matrix.weightedNorm H' (w₁ - wStar) ∧
      Matrix.weightedNorm H'⁻¹ (minibatchGrad g_comp (permBatch e (π ω)) w₂ -
        minibatchGrad g_comp (permBatch e (π ω)) wStar - gradient F w₂) ≤
        β_g * Matrix.weightedNorm H' (w₂ - wStar)} := by
  have hμ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  set δ' := δ / (2 * ((k : ℝ) + 1) ^ 2)
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hδ'1 : δ' ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hbg' : 32 * τ * Real.log (8 / δ') / β_g ^ 2 ≤ b_g := by
    rwa [show 8 / δ' = 16 * ((k : ℝ) + 1) ^ 2 / δ by
      dsimp only [δ']; field_simp [hδ0.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring]
  have hb1 := sksvrg_local_bernstein_bound hn hb_pos e hπ hν hM hε0 hε6 hβ0 hβ1 (by positivity)
    hδ'1 hτ1 hF hg_comp hsc_comp hHlip_comp hgrad0 hτ hw₁ hw' hbg'
  have hb2 := sksvrg_local_bernstein_bound hn hb_pos e hπ hν hM hε0 hε6 hβ0 hβ1 (by positivity)
    hδ'1 hτ1 hF hg_comp hsc_comp hHlip_comp hgrad0 hτ hw₂ hw' hbg'
  set H' := Optimization.hessianMatrix F w'
  set E₁ : Set Ω := {ω | Matrix.weightedNorm H'⁻¹ (minibatchGrad g_comp (permBatch e (π ω)) w₁ -
    minibatchGrad g_comp (permBatch e (π ω)) wStar - gradient F w₁) ≤
    β_g * Matrix.weightedNorm H' (w₁ - wStar)}
  set E₂ : Set Ω := {ω | Matrix.weightedNorm H'⁻¹ (minibatchGrad g_comp (permBatch e (π ω)) w₂ -
    minibatchGrad g_comp (permBatch e (π ω)) wStar - gradient F w₂) ≤
    β_g * Matrix.weightedNorm H' (w₂ - wStar)}
  have hE₁ : MeasurableSet E₁ := hπ.measurable_preimage
    {σ | Matrix.weightedNorm H'⁻¹ (minibatchGrad g_comp (permBatch e σ) w₁ -
      minibatchGrad g_comp (permBatch e σ) wStar - gradient F w₁) ≤
      β_g * Matrix.weightedNorm H' (w₁ - wStar)}
  have hE₂ : MeasurableSet E₂ := hπ.measurable_preimage
    {σ | Matrix.weightedNorm H'⁻¹ (minibatchGrad g_comp (permBatch e σ) w₂ -
      minibatchGrad g_comp (permBatch e σ) wStar - gradient F w₂) ≤
      β_g * Matrix.weightedNorm H' (w₂ - wStar)}
  have hc1 : μ.real E₁ᶜ ≤ δ' := by rw [measureReal_compl hE₁, probReal_univ] at *; linarith
  have hc2 : μ.real E₂ᶜ ≤ δ' := by rw [measureReal_compl hE₂, probReal_univ] at *; linarith
  have hun : μ.real (E₁ᶜ ∪ E₂ᶜ) ≤ δ' + δ' :=
    (measureReal_union_le E₁ᶜ E₂ᶜ).trans (add_le_add hc1 hc2)
  rw [← Set.compl_inter E₁ E₂, measureReal_compl (hE₁.inter hE₂), probReal_univ] at hun
  have heq : δ' + δ' = δ / ((k : ℝ) + 1) ^ 2 := by
    dsimp only [δ']; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
  change 1 - δ / ((k : ℝ) + 1) ^ 2 ≤ μ.real (E₁ ∩ E₂); linarith

/-- **Exact-Newton SVRG distance bound (`lem:sksvrg_local_dist_norm`)**:
with `p_k ω = H_F(w_k)⁻¹ v_k(ω)`, under `32 * τ * log(16 (k + 1)² / δ) / β_g² ≤ b_g`,
`‖(w_k - wStar) - p_k ω‖_{H_F(wStar)} ≤ (1 + ε₀) ((ε₀ + β_g) ‖Δ_k‖_{H_*} + β_g ‖Δ_0‖_{H_*})`
holds with probability at least `1 - δ / (k + 1)²`. -/
theorem sksvrg_local_dist_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 0 < n) (hb_pos : 0 < b_g) (e : Fin b_g ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {wStar w_k wHat : EuclideanSpace ℝ (Fin p)} {ν M ε₀ β_g δ τ : ℝ} (k : ℕ)
    (hν : 0 < ν) (hM : 0 < M) (hε0 : 0 < ε₀) (hε6 : ε₀ ≤ 1 / 6) (hβ0 : 0 < β_g) (hβ1 : β_g < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ1 : 1 ≤ τ)
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hg_comp : ∀ i x, g_comp i x = gradient (F_comp i) x)
    (hg_full : ∀ x, g_full x = gradient F x)
    (hsc_comp : ∀ i : Fin n, StrongConvexOn univ ν (F_comp i))
    (hHlip_comp : ∀ i : Fin n, PaperLib.Optimization.HasLipschitzHessian M (F_comp i))
    (hgrad0 : gradient F wStar = 0) (hτ : hessianDissim F_comp (localNbhd F wStar ν M ε₀) ≤ τ)
    (hw_k : w_k ∈ localNbhd F wStar ν M ε₀) (hwHat : wHat ∈ localNbhd F wStar ν M ε₀)
    (hbg : 32 * τ * Real.log (16 * ((k : ℝ) + 1) ^ 2 / δ) / β_g ^ 2 ≤ b_g) :
    let Hk := Optimization.hessianMatrix F w_k
    let Hstar := Optimization.hessianMatrix F wStar
    let p_k := fun ω ↦ Hk⁻¹.toEuclideanLin (svrgGradEst g_comp g_full (permBatch e (π ω)) w_k wHat)
    1 - δ / ((k : ℝ) + 1) ^ 2 ≤ μ.real {ω |
      Matrix.weightedNorm Hstar ((w_k - wStar) - p_k ω) ≤
        (1 + ε₀) * ((ε₀ + β_g) * Matrix.weightedNorm Hstar (w_k - wStar) +
          β_g * Matrix.weightedNorm Hstar (wHat - wStar))} := by
  have hμ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  obtain ⟨hscF, hHlipF⟩ := local_finite_sum_props hn hM.le hF hsc_comp hHlip_comp
  have hH_star_lo := hessian_smul_one_le hscF hHlipF wStar
  set Hk := Optimization.hessianMatrix F w_k; set Hstar := Optimization.hessianMatrix F wStar
  have hHk_pd : Hk.PosDef := posDef_hessian_of_sc hν hscF hHlipF w_k
  have hHstar_pd : Hstar.PosDef := posDef_of_smul_one_le hν hH_star_lo
  have hinter := two_bernstein_events_prob hn hb_pos e hπ k hν hM hε0 hε6 hβ0 hβ1 hδ0 hδ1 hτ1
    hF hg_comp hsc_comp hHlip_comp hgrad0 hτ hw_k hwHat hw_k hbg
  refine hinter.trans (measureReal_mono fun ω ⟨hω1, hω2⟩ ↦ ?_)
  set B := permBatch e (π ω)
  set d₁ := minibatchGrad g_comp B w_k - minibatchGrad g_comp B wStar - gradient F w_k
  set d₂ := minibatchGrad g_comp B wHat - minibatchGrad g_comp B wStar - gradient F wHat
  have hsplit : (w_k - wStar) - Hk⁻¹.toEuclideanLin (svrgGradEst g_comp g_full B w_k wHat) =
      ((w_k - wStar) - Hk⁻¹.toEuclideanLin (gradient F w_k)) +
        Hk⁻¹.toEuclideanLin (-d₁ + d₂) := by
    rw [svrgGradEst_split hg_full B w_k wHat wStar, map_add, map_sub, map_add, map_neg]; abel
  have hHk_conj (u : EuclideanSpace ℝ (Fin p)) :
      Matrix.weightedNorm Hk (Hk⁻¹.toEuclideanLin u) = Matrix.weightedNorm Hk⁻¹ u := by
    have hmul : CFC.sqrt Hk * Hk⁻¹ = (CFC.sqrt Hk)⁻¹ := by
      rw [show Hk⁻¹ = (CFC.sqrt Hk)⁻¹ * (CFC.sqrt Hk)⁻¹ by
          rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self Hk hHk_pd.posSemidef.nonneg],
        ← Matrix.mul_assoc, cfcSqrt_mul_inv_self hHk_pd, Matrix.one_mul]
    rw [weightedNorm_eq_norm_sqrt hHk_pd.posSemidef, weightedNorm_inv_eq_norm_inv_sqrt hHk_pd,
      ← Matrix.mul_toEuclideanLin_apply, hmul]
  have hnewt := newton_error_localNbhd_le hν hM hε0.le hH_star_lo hscF hHlipF hgrad0 hw_k
  have hHk_bound : Matrix.weightedNorm Hk
      ((w_k - wStar) - Hk⁻¹.toEuclideanLin (svrgGradEst g_comp g_full B w_k wHat)) ≤
      (ε₀ + β_g) * Matrix.weightedNorm Hk (w_k - wStar) +
        β_g * Matrix.weightedNorm Hk (wHat - wStar) := by
    have htri1 : Matrix.weightedNorm Hk
        ((w_k - wStar) - Hk⁻¹.toEuclideanLin (svrgGradEst g_comp g_full B w_k wHat)) ≤
        Matrix.weightedNorm Hk ((w_k - wStar) - Hk⁻¹.toEuclideanLin (gradient F w_k)) +
          Matrix.weightedNorm Hk⁻¹ (-d₁ + d₂) := by
      rw [hsplit, ← hHk_conj]; exact Matrix.weightedNorm_add_le_of_posSemidef hHk_pd.posSemidef _ _
    have htri2 := Matrix.weightedNorm_add_le_of_posSemidef hHk_pd.inv.posSemidef (-d₁) d₂
    rw [Matrix.weightedNorm_neg] at htri2; linarith
  have hwStar_mem := self_mem_localNbhd (F := F) wStar hν.le hM.le hε0.le
  have h1 := weightedNorm_le_sqrt_mul_of_loewner hHstar_pd.posSemidef hHk_pd.posSemidef
    (by linarith) (hessianMatrix_loewner_localNbhd hν hM hε0.le hH_star_lo hscF hHlipF
      hw_k hwStar_mem).2
    ((w_k - wStar) - Hk⁻¹.toEuclideanLin (svrgGradEst g_comp g_full B w_k wHat))
  have hloew2 := (hessianMatrix_loewner_localNbhd hν hM hε0.le hH_star_lo hscF hHlipF
    hwStar_mem hw_k).2
  have h2 := weightedNorm_le_sqrt_mul_of_loewner hHk_pd.posSemidef hHstar_pd.posSemidef
    (by linarith) hloew2 (w_k - wStar)
  have h3 := weightedNorm_le_sqrt_mul_of_loewner hHk_pd.posSemidef hHstar_pd.posSemidef
    (by linarith) hloew2 (wHat - wStar)
  have hsq : Real.sqrt (1 + ε₀) * Real.sqrt (1 + ε₀) = 1 + ε₀ :=
    Real.mul_self_sqrt (by linarith)
  calc Matrix.weightedNorm Hstar
        ((w_k - wStar) - Hk⁻¹.toEuclideanLin (svrgGradEst g_comp g_full B w_k wHat))
      ≤ Real.sqrt (1 + ε₀) * ((ε₀ + β_g) * Matrix.weightedNorm Hk (w_k - wStar) +
          β_g * Matrix.weightedNorm Hk (wHat - wStar)) :=
        h1.trans (mul_le_mul_of_nonneg_left hHk_bound (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt (1 + ε₀) * ((ε₀ + β_g) * (Real.sqrt (1 + ε₀) *
          Matrix.weightedNorm Hstar (w_k - wStar)) +
          β_g * (Real.sqrt (1 + ε₀) * Matrix.weightedNorm Hstar (wHat - wStar))) := by gcongr
    _ = (Real.sqrt (1 + ε₀) * Real.sqrt (1 + ε₀)) *
          ((ε₀ + β_g) * Matrix.weightedNorm Hstar (w_k - wStar) +
            β_g * Matrix.weightedNorm Hstar (wHat - wStar)) := by ring
    _ = (1 + ε₀) * ((ε₀ + β_g) * Matrix.weightedNorm Hstar (w_k - wStar) +
          β_g * Matrix.weightedNorm Hstar (wHat - wStar)) := by rw [hsq]

/-- **Local next-iterate contraction and neighborhood invariance
(`lem:sksvrg_local_next_iterate_bound`)**: with `P.PosDef`, `IsSpectralApprox ε₀ P (H_F w₀)`,
`w_k, wHat ∈ localNbhd F wStar ν M ε₀`, `η = 1`, and `911 * τ * log(16 (k + 1)² / δ) ≤ b_g`,
`‖w_{k+1} - wStar‖_{H_*} ≤ (7 / 12) ‖w_k - wStar‖_{H_*} + (1 / 4) ‖wHat - wStar‖_{H_*}` and
`w_{k+1} ∈ localNbhd F wStar ν M ε₀` hold with probability at least `1 - δ / (k + 1)²`. -/
theorem sksvrg_local_next_iterate_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 0 < n) (hb_pos : 0 < b_g) (e : Fin b_g ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {wStar w₀ w_k wHat : EuclideanSpace ℝ (Fin p)} {P : Matrix (Fin p) (Fin p) ℝ}
    {ν M ε₀ δ τ : ℝ} (k : ℕ) (hν : 0 < ν) (hM : 0 < M) (hε0 : 0 < ε₀) (hε6 : ε₀ ≤ 1 / 6)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ1 : 1 ≤ τ)
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hg_comp : ∀ i x, g_comp i x = gradient (F_comp i) x)
    (hg_full : ∀ x, g_full x = gradient F x)
    (hsc_comp : ∀ i : Fin n, StrongConvexOn univ ν (F_comp i))
    (hHlip_comp : ∀ i : Fin n, PaperLib.Optimization.HasLipschitzHessian M (F_comp i))
    (hgrad0 : gradient F wStar = 0) (hτ : hessianDissim F_comp (localNbhd F wStar ν M ε₀) ≤ τ)
    (hw₀ : w₀ ∈ localNbhd F wStar ν M ε₀) (hP : P.PosDef)
    (happrox : IsSpectralApprox ε₀ P (Optimization.hessianMatrix F w₀))
    (hw_k : w_k ∈ localNbhd F wStar ν M ε₀) (hwHat : wHat ∈ localNbhd F wStar ν M ε₀)
    (hbg : 911 * τ * Real.log (16 * ((k : ℝ) + 1) ^ 2 / δ) ≤ b_g) :
    let Hstar := Optimization.hessianMatrix F wStar
    let w_next := fun ω ↦ w_k - P⁻¹.toEuclideanLin
      (svrgGradEst g_comp g_full (permBatch e (π ω)) w_k wHat)
    1 - δ / ((k : ℝ) + 1) ^ 2 ≤ μ.real {ω |
      Matrix.weightedNorm Hstar (w_next ω - wStar) ≤
        (7 / 12 : ℝ) * Matrix.weightedNorm Hstar (w_k - wStar) +
          (1 / 4 : ℝ) * Matrix.weightedNorm Hstar (wHat - wStar) ∧
        w_next ω ∈ localNbhd F wStar ν M ε₀} := by
  have hμ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  obtain ⟨hscF, hHlipF⟩ := local_finite_sum_props hn hM.le hF hsc_comp hHlip_comp
  have hH_star_lo := hessian_smul_one_le hscF hHlipF wStar
  set Hstar := Optimization.hessianMatrix F wStar
  have hHstar_pd : Hstar.PosDef := posDef_of_smul_one_le hν hH_star_lo
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog_nn : 0 ≤ Real.log (16 * ((k : ℝ) + 1) ^ 2 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; nlinarith)
  have hbg' : 32 * τ * Real.log (16 * ((k : ℝ) + 1) ^ 2 / δ) / ((3 : ℝ) / 16) ^ 2 ≤ b_g := by
    have h1 : 32 * τ * Real.log (16 * ((k : ℝ) + 1) ^ 2 / δ) / ((3 : ℝ) / 16) ^ 2 =
        (8192 / 9 : ℝ) * (τ * Real.log (16 * ((k : ℝ) + 1) ^ 2 / δ)) := by ring
    have h2 : (8192 / 9 : ℝ) * (τ * Real.log (16 * ((k : ℝ) + 1) ^ 2 / δ)) ≤
        911 * τ * Real.log (16 * ((k : ℝ) + 1) ^ 2 / δ) := by
      have hmul : 0 ≤ τ * Real.log (16 * ((k : ℝ) + 1) ^ 2 / δ) := by positivity
      linarith
    exact (h1 ▸ h2).trans hbg
  have hinter := two_bernstein_events_prob hn hb_pos e hπ k hν hM hε0 hε6 (by norm_num)
    (by norm_num) hδ0 hδ1 hτ1 hF hg_comp hsc_comp hHlip_comp hgrad0 hτ hw_k hwHat
    (self_mem_localNbhd wStar hν.le hM.le hε0.le) hbg'
  obtain ⟨_, _, hP_lo, hP_hi, hP_diff_norm⟩ :=
    inv_precond_approx_wStar_localNbhd hν hM hε0 hε6 hH_star_lo hscF hHlipF hw₀ hP happrox
  have hP_lo' : (10 / 13 : ℝ) • Hstar⁻¹ ≤ P⁻¹ := hP_lo
  have hP_hi' : P⁻¹ ≤ (14 / 11 : ℝ) • Hstar⁻¹ := hP_hi
  have hP_conj_norm : ‖CFC.sqrt Hstar * P⁻¹ * CFC.sqrt Hstar‖ ≤ 14 / 11 := by
    have hsym_conj : (CFC.sqrt Hstar * P⁻¹ * CFC.sqrt Hstar).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, isSymm_cfcSqrt.eq,
        hP.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
    have hhi_conj : CFC.sqrt Hstar * P⁻¹ * CFC.sqrt Hstar ≤
        (14 / 11 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      simpa only [mul_smul_comm, smul_mul_assoc, sqrt_mul_inv_mul_sqrt hHstar_pd] using
        cfcSqrt_conj_mono_loc Hstar hP_hi'
    have hc0 : (10 / 13 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤
        CFC.sqrt Hstar * P⁻¹ * CFC.sqrt Hstar := by
      simpa only [mul_smul_comm, smul_mul_assoc, sqrt_mul_inv_mul_sqrt hHstar_pd] using
        cfcSqrt_conj_mono_loc Hstar hP_lo'
    have hlo_conj : -((14 / 11 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) ≤
        CFC.sqrt Hstar * P⁻¹ * CFC.sqrt Hstar := by
      rw [← neg_smul]
      exact (smul_le_smul_of_posSemidef Matrix.PosSemidef.one
        (by norm_num : -(14 / 11 : ℝ) ≤ 10 / 13)).trans hc0
    exact l2_opNorm_le_of_sandwich hsym_conj (by norm_num) hlo_conj hhi_conj
  have hterm1 : Matrix.weightedNorm Hstar
      ((w_k - wStar) - Hstar⁻¹.toEuclideanLin (gradient F w_k)) ≤
      (1 / 24 : ℝ) * Matrix.weightedNorm Hstar (w_k - wStar) :=
    (newton_error_wStar_localNbhd_sharp hν hM hε0.le hH_star_lo hscF hHlipF hgrad0 hw_k).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Matrix.weightedNorm_nonneg _ _))
  have hterm2 : Matrix.weightedNorm Hstar ((Hstar⁻¹ - P⁻¹).toEuclideanLin (gradient F w_k)) ≤
      (13 / 44 : ℝ) * Matrix.weightedNorm Hstar (w_k - wStar) := by
    have hg := grad_sub_wStar_weightedNorm_inv_wStar_le hν hM hε0.le hH_star_lo hscF hHlipF hw_k
    rw [hgrad0, sub_zero] at hg
    have hg13 : Matrix.weightedNorm Hstar⁻¹ (gradient F w_k) ≤
        (13 / 12 : ℝ) * Matrix.weightedNorm Hstar (w_k - wStar) :=
      hg.trans (mul_le_mul_of_nonneg_right (by linarith) (Matrix.weightedNorm_nonneg _ _))
    exact (weightedNorm_conj_le hHstar_pd hP_diff_norm (gradient F w_k)).trans
      ((mul_le_mul_of_nonneg_left hg13 (by norm_num)).trans_eq (by ring))
  refine hinter.trans (measureReal_mono fun ω ⟨hω1, hω2⟩ ↦ ?_)
  set B := permBatch e (π ω)
  set d₁ := minibatchGrad g_comp B w_k - minibatchGrad g_comp B wStar - gradient F w_k
  set d₂ := minibatchGrad g_comp B wHat - minibatchGrad g_comp B wStar - gradient F wHat
  have hlin_sub (u : EuclideanSpace ℝ (Fin p)) :
      (Hstar⁻¹ - P⁻¹).toEuclideanLin u = Hstar⁻¹.toEuclideanLin u - P⁻¹.toEuclideanLin u := by
    change Matrix.toLpLin 2 2 (Hstar⁻¹ - P⁻¹) u =
      Matrix.toLpLin 2 2 Hstar⁻¹ u - Matrix.toLpLin 2 2 P⁻¹ u
    rw [map_sub, LinearMap.sub_apply]
  have hsplit : (w_k - P⁻¹.toEuclideanLin (svrgGradEst g_comp g_full B w_k wHat)) - wStar =
      ((w_k - wStar) - Hstar⁻¹.toEuclideanLin (gradient F w_k)) +
        (Hstar⁻¹ - P⁻¹).toEuclideanLin (gradient F w_k) + P⁻¹.toEuclideanLin (-d₁ + d₂) := by
    rw [svrgGradEst_split hg_full B w_k wHat wStar, map_add, map_sub, map_add, map_neg, hlin_sub]
    abel
  have hterm3 : Matrix.weightedNorm Hstar (P⁻¹.toEuclideanLin (-d₁ + d₂)) ≤
      (21 / 88 : ℝ) * Matrix.weightedNorm Hstar (w_k - wStar) +
        (21 / 88 : ℝ) * Matrix.weightedNorm Hstar (wHat - wStar) := by
    have htri := Matrix.weightedNorm_add_le_of_posSemidef hHstar_pd.inv.posSemidef (-d₁) d₂
    rw [Matrix.weightedNorm_neg] at htri
    exact (weightedNorm_conj_le hHstar_pd hP_conj_norm (-d₁ + d₂)).trans
      ((mul_le_mul_of_nonneg_left (htri.trans (add_le_add hω1 hω2)) (by norm_num)).trans_eq
        (by ring))
  have hwn_le : Matrix.weightedNorm Hstar
      ((w_k - P⁻¹.toEuclideanLin (svrgGradEst g_comp g_full B w_k wHat)) - wStar) ≤
      (7 / 12 : ℝ) * Matrix.weightedNorm Hstar (w_k - wStar) +
        (1 / 4 : ℝ) * Matrix.weightedNorm Hstar (wHat - wStar) := by
    rw [hsplit]
    have htri := (Matrix.weightedNorm_add_le_of_posSemidef hHstar_pd.posSemidef
        (((w_k - wStar) - Hstar⁻¹.toEuclideanLin (gradient F w_k)) +
          (Hstar⁻¹ - P⁻¹).toEuclideanLin (gradient F w_k))
        (P⁻¹.toEuclideanLin (-d₁ + d₂))).trans
      (add_le_add (Matrix.weightedNorm_add_le_of_posSemidef hHstar_pd.posSemidef
        ((w_k - wStar) - Hstar⁻¹.toEuclideanLin (gradient F w_k))
        ((Hstar⁻¹ - P⁻¹).toEuclideanLin (gradient F w_k))) le_rfl)
    linarith [Matrix.weightedNorm_nonneg Hstar (w_k - wStar),
      Matrix.weightedNorm_nonneg Hstar (wHat - wStar)]
  refine ⟨hwn_le, ?_⟩; rw [mem_localNbhd_iff] at hw_k hwHat ⊢
  have hnn : 0 ≤ ε₀ * ν ^ ((3 : ℝ) / 2) / (2 * M) := by positivity
  linarith [add_le_add (mul_le_mul_of_nonneg_left hw_k (by norm_num : (0 : ℝ) ≤ 7 / 12))
    (mul_le_mul_of_nonneg_left hwHat (by norm_num : (0 : ℝ) ≤ 1 / 4))]

end LocalConcentrationAndStep

end Papers.arxiv_2309_02014

end
