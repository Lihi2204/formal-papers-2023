module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

import PaperLib.Probability.RandomMatrixUniversality.SchurResolvent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Resolvent.LeaveOneOut

/-!
# Resolvent Foundations, Weighted Function Space, and Leibniz Rule

Deterministic functional-analytic and matrix-resolvent foundations for inhomogeneous Erdős–Rényi
random graphs: weighted Banach space `WeightedContSpace`, parametric differentiation under the
integral sign, matrix resolvent `matResolvent`, Ward's identity, Schur `zeroRowCol` leave-one-out,
single-edge rank-2 diagonal stability, exponential Lipschitz bounds, and sharpness counterexamples.

## Main declarations

* `Papers.«arxiv-2312.02805».WeightedContSpace`, `WeightedContSpace.toBCF`,
  `WeightedContSpace.norm_le_iff`, `WeightedContSpace.norm_apply_le`, `analyticCauchySeq`,
  `limitNonAnalytic`, `analyticCauchySeq_analyticAt`, `analyticCauchySeq_tendsto`,
  `not_differentiableAt_limitNonAnalytic`.
* `Papers.«arxiv-2312.02805».leibniz_hasDerivAt`, `leibniz_contDiffOn`,
  `leibniz_not_contDiff_one_counterexample`.
* `Papers.«arxiv-2312.02805».matResolvent`, `differentiableOn_matResolvent`,
  `im_matResolvent_self_pos`, `l2_opNorm_matResolvent_le`, `matResolvent_normal`,
  `norm_matResolvent_apply_le`, `norm_normalized_trace_matResolvent_pow_le`,
  `resolventTransform_spectralMeasure_eq_normalized_trace`, `ward_identity`, `ward_offDiag_le`.
* `Papers.«arxiv-2312.02805».zeroRowCol`, `inv_matResolvent_self_eq`,
  `sum_norm_matResolvent_sub_zeroRowCol_le`, `sum_norm_matResolvent_sub_of_modify_entry_le`,
  `norm_exp_I_mul_sub_le`, `exp_I_mul_sub_neg_counterexample`, `norm_exp_sub_exp_le`.

## Source correspondence

From `main.tex` (`arXiv:2312.02805v1`): Eq. (4.1), Section 4.1 Lemmas 1.1–1.2,
Fact 1.5, Section 4.1 Schur/perturbation, Appendix Proposition 0.3, and Appendix Theorem 0.4,
together with counterexamples for off-diagonal resolvent imaginary parts, off-diagonal Ward
inequality, negative `a` in `exp(a i z)`, non-completeness of real-analytic weighted slices, and
`C¹` Leibniz without parameter continuity of `∂_x f`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator
  NNReal Real

namespace Papers.arxiv_2312_02805

/-! ### Section 1: Weighted Banach space `WeightedContSpace` and completeness counterexample -/

/-- Continuous functions `f : ℝ≥0 × ℝ≥0 → ℂ` with finite weighted supremum norm
`sup_{x, u ≥ 0} ‖f(x, u)‖ / √(1 + u)`. -/
structure WeightedContSpace where
  /-- Underlying function on `ℝ≥0 × ℝ≥0`. -/
  toFun : ℝ≥0 × ℝ≥0 → ℂ
  /-- Continuity of the underlying function on `ℝ≥0 × ℝ≥0`. -/
  continuous_toFun : Continuous toFun
  /-- Global `√(1 + u)` growth bound. -/
  bdd_weighted : ∃ C : ℝ, ∀ p : ℝ≥0 × ℝ≥0, ‖toFun p‖ ≤ C * Real.sqrt (1 + (p.2 : ℝ))

namespace WeightedContSpace

/-- Coercion of `WeightedContSpace` to functions `(ℝ≥0 × ℝ≥0) → ℂ`. -/
instance instFunLike : FunLike WeightedContSpace (ℝ≥0 × ℝ≥0) ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (g : WeightedContSpace) : g.toFun = ⇑g := by rfl
@[simp] theorem coe_mk (f : ℝ≥0 × ℝ≥0 → ℂ) (hc : Continuous f)
    (hb : ∃ C : ℝ, ∀ p : ℝ≥0 × ℝ≥0, ‖f p‖ ≤ C * Real.sqrt (1 + (p.2 : ℝ))) :
    ⇑(mk f hc hb) = f := by rfl

/-- Pointwise extensionality on `WeightedContSpace`. -/
@[ext] theorem ext {g₁ g₂ : WeightedContSpace} (h : ∀ p, g₁ p = g₂ p) : g₁ = g₂ :=
  DFunLike.ext g₁ g₂ h

private lemma sqrt_one_add_pos (u : ℝ≥0) : 0 < Real.sqrt (1 + (u : ℝ)) :=
  Real.sqrt_pos.mpr (by linarith [u.coe_nonneg])

private lemma continuous_sqrt_one_add :
    Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ Real.sqrt (1 + (p.2 : ℝ))) :=
  Real.continuous_sqrt.comp (continuous_const.add (NNReal.continuous_coe.comp continuous_snd))

/-- Rescaled bounded continuous function `p ↦ (√(1 + p.2))⁻¹ • g p`. -/
def toBCFFun (g : WeightedContSpace) : (ℝ≥0 × ℝ≥0) →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ (Real.sqrt (1 + (p.2 : ℝ)))⁻¹ • g p,
      (continuous_sqrt_one_add.inv₀ fun p ↦ (sqrt_one_add_pos p.2).ne').smul g.continuous_toFun⟩
    (2 * max 0 g.bdd_weighted.choose) fun p q ↦ by
      have hbd (r : ℝ≥0 × ℝ≥0) :
          ‖(Real.sqrt (1 + (r.2 : ℝ)))⁻¹ • g r‖ ≤ max 0 g.bdd_weighted.choose := by
        have hr := sqrt_one_add_pos r.2
        have hg : ‖g r‖ ≤ g.bdd_weighted.choose * Real.sqrt (1 + (r.2 : ℝ)) :=
          g.bdd_weighted.choose_spec r
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_comm]
        exact hg.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)
      rw [ContinuousMap.coe_mk, dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (hbd p) (hbd q)).trans_eq (by ring))

@[simp] theorem toBCFFun_apply (g : WeightedContSpace) (p : ℝ≥0 × ℝ≥0) :
    g.toBCFFun p = (Real.sqrt (1 + (p.2 : ℝ)))⁻¹ • g p := by rfl

/-- Inverse rescaling map from `(ℝ≥0 × ℝ≥0) →ᵇ ℂ` into `WeightedContSpace`. -/
def ofBCF (ψ : (ℝ≥0 × ℝ≥0) →ᵇ ℂ) : WeightedContSpace where
  toFun p := Real.sqrt (1 + (p.2 : ℝ)) • ψ p
  continuous_toFun := continuous_sqrt_one_add.smul ψ.continuous
  bdd_weighted := ⟨‖ψ‖, fun p ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm p) (Real.sqrt_nonneg _)⟩

@[simp] theorem ofBCF_apply (ψ : (ℝ≥0 × ℝ≥0) →ᵇ ℂ) (p : ℝ≥0 × ℝ≥0) :
    ofBCF ψ p = Real.sqrt (1 + (p.2 : ℝ)) • ψ p := by rfl

private lemma toBCFFun_injective : Function.Injective toBCFFun := fun _ _ h ↦ by
  ext p; exact smul_right_injective ℂ (inv_ne_zero (sqrt_one_add_pos p.2).ne')
    (congrArg (fun f : (ℝ≥0 × ℝ≥0) →ᵇ ℂ ↦ f p) h)

@[simp] theorem ofBCF_toBCFFun (g : WeightedContSpace) : ofBCF g.toBCFFun = g := by
  ext p
  rw [ofBCF_apply g.toBCFFun p, toBCFFun_apply g p, smul_smul,
    mul_inv_cancel₀ (sqrt_one_add_pos p.2).ne', one_smul]

@[simp] theorem toBCFFun_ofBCF (ψ : (ℝ≥0 × ℝ≥0) →ᵇ ℂ) : (ofBCF ψ).toBCFFun = ψ := by
  ext p; rw [toBCFFun_apply, ofBCF_apply, smul_smul, inv_mul_cancel₀ (sqrt_one_add_pos p.2).ne',
    one_smul]

instance instZero : Zero WeightedContSpace := ⟨⟨0, continuous_const, ⟨0, fun _ ↦ by simp⟩⟩⟩

instance instAdd : Add WeightedContSpace where
  add g₁ g₂ := ⟨fun p ↦ g₁ p + g₂ p, g₁.continuous_toFun.add g₂.continuous_toFun, by
    obtain ⟨C₁, h₁⟩ := g₁.bdd_weighted; obtain ⟨C₂, h₂⟩ := g₂.bdd_weighted
    exact ⟨C₁ + C₂, fun p ↦ (norm_add_le _ _).trans
      (by linarith [show ‖g₁ p‖ ≤ _ from h₁ p, show ‖g₂ p‖ ≤ _ from h₂ p])⟩⟩

instance instNeg : Neg WeightedContSpace where
  neg g := ⟨fun p ↦ -g p, g.continuous_toFun.neg,
    let ⟨C, hC⟩ := g.bdd_weighted; ⟨C, fun p ↦ by rw [norm_neg]; exact hC p⟩⟩

instance instSub : Sub WeightedContSpace where
  sub g₁ g₂ := ⟨fun p ↦ g₁ p - g₂ p, g₁.continuous_toFun.sub g₂.continuous_toFun, by
    obtain ⟨C₁, h₁⟩ := g₁.bdd_weighted; obtain ⟨C₂, h₂⟩ := g₂.bdd_weighted
    exact ⟨C₁ + C₂, fun p ↦ (norm_sub_le _ _).trans
      (by linarith [show ‖g₁ p‖ ≤ _ from h₁ p, show ‖g₂ p‖ ≤ _ from h₂ p])⟩⟩

instance instSMulComplex : SMul ℂ WeightedContSpace where
  smul c g := ⟨fun p ↦ c * g p, continuous_const.mul g.continuous_toFun, by
    obtain ⟨C, hC⟩ := g.bdd_weighted
    exact ⟨‖c‖ * C, fun p ↦ by
      rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg c)⟩⟩

instance instNorm : Norm WeightedContSpace := ⟨fun g ↦ ‖g.toBCFFun‖⟩
instance instDist : Dist WeightedContSpace := ⟨fun g₁ g₂ ↦ ‖g₁.toBCFFun - g₂.toBCFFun‖⟩

@[simp] theorem zero_apply (p : ℝ≥0 × ℝ≥0) : (0 : WeightedContSpace) p = 0 := by rfl
@[simp] theorem add_apply (g₁ g₂ : WeightedContSpace) (p : ℝ≥0 × ℝ≥0) :
    (g₁ + g₂) p = g₁ p + g₂ p := by rfl
@[simp] theorem neg_apply (g : WeightedContSpace) (p : ℝ≥0 × ℝ≥0) : (-g) p = -g p := by rfl
@[simp] theorem sub_apply (g₁ g₂ : WeightedContSpace) (p : ℝ≥0 × ℝ≥0) :
    (g₁ - g₂) p = g₁ p - g₂ p := by rfl
@[simp] theorem smul_apply (c : ℂ) (g : WeightedContSpace) (p : ℝ≥0 × ℝ≥0) :
    (c • g) p = c * g p := by rfl

private lemma toBCFFun_add (g₁ g₂ : WeightedContSpace) :
    (g₁ + g₂).toBCFFun = g₁.toBCFFun + g₂.toBCFFun := by ext p; simp [smul_add]

private lemma toBCFFun_neg (g : WeightedContSpace) :
    (-g).toBCFFun = -g.toBCFFun := by ext p; simp [smul_neg]

/-- Normed additive commutative group structure on `WeightedContSpace` induced by `toBCFFun`. -/
instance instNormedAddCommGroup : NormedAddCommGroup WeightedContSpace where
  add_assoc a b c := by ext p; simp [add_assoc]
  zero_add a := by ext p; simp
  add_zero a := by ext p; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext p; simp
  add_comm a b := by ext p; simp [add_comm]
  sub_eq_add_neg a b := by ext p; simp [sub_eq_add_neg]
  dist_self a := by change ‖a.toBCFFun - a.toBCFFun‖ = 0; simp
  dist_comm a b := by change ‖a.toBCFFun - b.toBCFFun‖ = _; exact norm_sub_rev _ _
  dist_triangle a b c := by
    change ‖a.toBCFFun - c.toBCFFun‖ ≤ _; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  eq_of_dist_eq_zero {a b} h := by
    change ‖a.toBCFFun - b.toBCFFun‖ = 0 at h
    exact toBCFFun_injective (sub_eq_zero.mp (norm_eq_zero.mp h))
  dist_eq a b := by
    change ‖a.toBCFFun - b.toBCFFun‖ = ‖(-a + b).toBCFFun‖
    rw [toBCFFun_add, toBCFFun_neg, neg_add_eq_sub, norm_sub_rev]

/-- Complex normed vector space structure on `WeightedContSpace`. -/
instance instNormedSpace : NormedSpace ℂ WeightedContSpace where
  one_smul a := by ext p; simp
  mul_smul c d a := by ext p; simp [mul_assoc]
  smul_zero c := by ext p; simp
  smul_add c a b := by ext p; simp [mul_add]
  add_smul c d a := by ext p; simp [add_mul]
  zero_smul a := by ext p; simp
  norm_smul_le c a := by
    have hsmul : (c • a).toBCFFun = c • a.toBCFFun := by
      ext p; simp only [toBCFFun_apply, smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Complex.real_smul]; ring
    change ‖(c • a).toBCFFun‖ ≤ ‖c‖ * ‖a.toBCFFun‖; rw [hsmul, norm_smul]

/-- Isometric linear equivalence between `WeightedContSpace` and `(ℝ≥0 × ℝ≥0) →ᵇ ℂ`. -/
def toBCF : WeightedContSpace ≃ₗᵢ[ℂ] ((ℝ≥0 × ℝ≥0) →ᵇ ℂ) where
  toFun := toBCFFun
  invFun := ofBCF
  left_inv := ofBCF_toBCFFun
  right_inv := toBCFFun_ofBCF
  map_add' := toBCFFun_add
  map_smul' c a := by
    ext p; simp only [toBCFFun_apply, smul_apply, RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Complex.real_smul]; ring
  norm_map' _ := rfl

theorem toBCF_def (g : WeightedContSpace) (p : ℝ≥0 × ℝ≥0) :
    toBCF g p = (Real.sqrt (1 + (p.2 : ℝ)))⁻¹ • g p := by rfl

@[simp] theorem toBCF_apply (g : WeightedContSpace) (p : ℝ≥0 × ℝ≥0) :
    toBCF g p = (Real.sqrt (1 + (p.2 : ℝ)))⁻¹ • g p := by rfl
@[simp] theorem toBCF_symm_apply (ψ : (ℝ≥0 × ℝ≥0) →ᵇ ℂ) (p : ℝ≥0 × ℝ≥0) :
    toBCF.symm ψ p = Real.sqrt (1 + (p.2 : ℝ)) • ψ p := by rfl

/-- Completeness of `WeightedContSpace` inherited via the linear isometry `toBCF`. -/
instance instCompleteSpace : CompleteSpace WeightedContSpace :=
  toBCF.toIsometryEquiv.completeSpace

/-- Characterization of upper bounds on the weighted supremum norm in `WeightedContSpace`. -/
theorem norm_le_iff {g : WeightedContSpace} {C : ℝ} (hC : 0 ≤ C) :
    ‖g‖ ≤ C ↔ ∀ p : ℝ≥0 × ℝ≥0, ‖g p‖ ≤ C * Real.sqrt (1 + (p.2 : ℝ)) := by
  change ‖g.toBCFFun‖ ≤ C ↔ _; rw [BoundedContinuousFunction.norm_le hC]
  refine forall_congr' fun p ↦ ?_; have hp := sqrt_one_add_pos p.2
  rw [toBCFFun_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_le_iff₀ hp,
    mul_comm]

/-- Pointwise `√(1 + u)` growth bound controlled by the `WeightedContSpace` norm. -/
theorem norm_apply_le (g : WeightedContSpace) (x u : ℝ≥0) :
    ‖g (x, u)‖ ≤ ‖g‖ * Real.sqrt (1 + (u : ℝ)) :=
  (norm_le_iff (norm_nonneg g)).mp le_rfl (x, u)

end WeightedContSpace

/-- Sequence `(x, y) ↦ √((y - 1)² + (n + 1)⁻²) / (1 + y)` of real-analytic elements in
`WeightedContSpace`. -/
def analyticCauchySeq (n : ℕ) : WeightedContSpace where
  toFun p := (Real.sqrt (((p.2 : ℝ) - 1) ^ 2 + ((n + 1 : ℝ))⁻¹ ^ 2) / (1 + (p.2 : ℝ)) : ℝ)
  continuous_toFun := Complex.continuous_ofReal.comp
    ((Real.continuous_sqrt.comp (((NNReal.continuous_coe.comp continuous_snd).sub
      continuous_const).pow 2 |>.add continuous_const)).div
      (continuous_const.add (NNReal.continuous_coe.comp continuous_snd))
      fun p ↦ by dsimp; linarith [p.2.coe_nonneg])
  bdd_weighted := ⟨2, fun p ↦ by
    have hy : 0 ≤ (p.2 : ℝ) := p.2.coe_nonneg
    have hn2 : ((n + 1 : ℝ))⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have hdiv : Real.sqrt (((p.2 : ℝ) - 1) ^ 2 + ((n + 1 : ℝ))⁻¹ ^ 2) / (1 + (p.2 : ℝ)) ≤ 2 :=
      (div_le_iff₀ (by linarith)).mpr (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith))]
    nlinarith [Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ 1 + (p.2 : ℝ))]⟩

theorem analyticCauchySeq_def (n : ℕ) (p : ℝ≥0 × ℝ≥0) :
    analyticCauchySeq n p =
      (Real.sqrt (((p.2 : ℝ) - 1) ^ 2 + ((n + 1 : ℝ))⁻¹ ^ 2) / (1 + (p.2 : ℝ)) : ℝ) := by rfl

/-- Limit element `(x, y) ↦ |y - 1| / (1 + y)` in `WeightedContSpace`. -/
def limitNonAnalytic : WeightedContSpace where
  toFun p := (|(p.2 : ℝ) - 1| / (1 + (p.2 : ℝ)) : ℝ)
  continuous_toFun := Complex.continuous_ofReal.comp
    (((NNReal.continuous_coe.comp continuous_snd).sub continuous_const).abs.div
      (continuous_const.add (NNReal.continuous_coe.comp continuous_snd))
      fun p ↦ by dsimp; linarith [p.2.coe_nonneg])
  bdd_weighted := ⟨1, fun p ↦ by
    have hy : 0 ≤ (p.2 : ℝ) := p.2.coe_nonneg
    have hdiv : |(p.2 : ℝ) - 1| / (1 + (p.2 : ℝ)) ≤ 1 :=
      (div_le_iff₀ (by linarith)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (by linarith))]
    nlinarith [Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ 1 + (p.2 : ℝ))]⟩

theorem limitNonAnalytic_def (p : ℝ≥0 × ℝ≥0) :
    limitNonAnalytic p = (|(p.2 : ℝ) - 1| / (1 + (p.2 : ℝ)) : ℝ) := by rfl

private lemma analyticAt_real_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have heq : Real.sqrt =ᶠ[𝓝 x] fun y ↦ (Complex.exp (Complex.log (y : ℂ) * (1 / 2 : ℂ))).re := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have h1 : (y : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = Complex.exp (Complex.log (y : ℂ) * (1 / 2 : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]; simp
    rw [← h1, ← Complex.ofReal_cpow hy.le, Complex.ofReal_re, Real.sqrt_eq_rpow]
  exact (((analyticAt_clog (Complex.ofReal_mem_slitPlane.mpr hx)).mul
    analyticAt_const).cexp).re_ofReal.congr heq.symm

/-- Every term of `analyticCauchySeq` extends to a real-analytic function at every `y ≥ 0`. -/
theorem analyticCauchySeq_analyticAt (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    AnalyticAt ℝ
      (fun t : ℝ ↦ (Real.sqrt ((t - 1) ^ 2 + ((n + 1 : ℝ))⁻¹ ^ 2) / (1 + t) : ℝ) : ℝ → ℂ) y := by
  have hpoly : AnalyticAt ℝ (fun t : ℝ ↦ (t - 1) ^ 2 + ((n + 1 : ℝ))⁻¹ ^ 2) y :=
    ((analyticAt_id.sub analyticAt_const).pow 2).add analyticAt_const
  have hsqrt : AnalyticAt ℝ (fun t : ℝ ↦ Real.sqrt ((t - 1) ^ 2 + ((n + 1 : ℝ))⁻¹ ^ 2)) y :=
    (analyticAt_real_sqrt (by positivity)).comp hpoly
  exact (Complex.ofRealCLM.analyticAt _).comp
    (hsqrt.div (analyticAt_const.add analyticAt_id) (by linarith))

/-- `analyticCauchySeq` converges in `WeightedContSpace` norm to `limitNonAnalytic`. -/
theorem analyticCauchySeq_tendsto :
    Tendsto analyticCauchySeq atTop (𝓝 limitNonAnalytic) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε; refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  have hle : ‖analyticCauchySeq n - limitNonAnalytic‖ ≤ ((n + 1 : ℝ))⁻¹ := by
    rw [WeightedContSpace.norm_le_iff (by positivity)]; intro p
    rw [WeightedContSpace.sub_apply, analyticCauchySeq_def, limitNonAnalytic_def,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div]
    set y : ℝ := (p.2 : ℝ); set c : ℝ := ((n + 1 : ℝ))⁻¹; have hc : 0 ≤ c := by positivity
    have hnn : 0 ≤ Real.sqrt ((y - 1) ^ 2 + c ^ 2) - |y - 1| := by
      linarith [show |y - 1| ≤ Real.sqrt ((y - 1) ^ 2 + c ^ 2) by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])]
    have hle' : Real.sqrt ((y - 1) ^ 2 + c ^ 2) - |y - 1| ≤ c := by
      linarith [Real.sqrt_le_iff.mpr ⟨by positivity,
        show (y - 1) ^ 2 + c ^ 2 ≤ (|y - 1| + c) ^ 2 by
          rw [add_sq, sq_abs]; nlinarith [abs_nonneg (y - 1)]⟩]
    have h1y : 1 ≤ 1 + y := by linarith [p.2.coe_nonneg]
    rw [abs_of_nonneg (div_nonneg hnn (by linarith))]
    exact ((div_le_div₀ hc hle' zero_lt_one h1y).trans_eq (div_one c)).trans
      (le_mul_of_one_le_right hc (Real.one_le_sqrt.mpr h1y))
  have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  exact hle.trans_lt ((inv_anti₀ (by positivity) h1).trans_lt (by simpa [one_div] using hN))

/-- The slice `y ↦ limitNonAnalytic (0, Real.toNNReal y)` is not differentiable at `y = 1`. -/
theorem not_differentiableAt_limitNonAnalytic :
    ¬ DifferentiableAt ℝ (fun y : ℝ ↦ limitNonAnalytic (0, Real.toNNReal y)) 1 := fun hdiff ↦ by
  have hprod : DifferentiableAt ℝ
      (fun y : ℝ ↦ (1 + y) * (limitNonAnalytic (0, Real.toNNReal y)).re) 1 :=
    (differentiableAt_const (1 : ℝ) |>.add differentiableAt_id).mul
      (Complex.reCLM.differentiableAt.comp 1 hdiff)
  have hev : (fun y : ℝ ↦ (1 + y) * (limitNonAnalytic (0, Real.toNNReal y)).re) =ᶠ[𝓝 (1 : ℝ)]
      fun y : ℝ ↦ |y - 1| := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with y hy
    rw [limitNonAnalytic_def, Complex.ofReal_re, Real.coe_toNNReal y (show 0 < y from hy).le,
      mul_div_cancel₀ _ (by linarith [show 0 < y from hy])]
  have habs : DifferentiableAt ℝ (fun y : ℝ ↦ |y - 1|) ((0 : ℝ) + 1) := by
    simpa using hprod.congr_of_eventuallyEq hev.symm
  exact not_differentiableAt_abs_zero (by
    simpa [Function.comp_def] using DifferentiableAt.comp (0 : ℝ) habs
      ((differentiableAt_id (𝕜 := ℝ)).add (differentiableAt_const (1 : ℝ))))

/-! ### Section 2: Parametric differentiation under the integral sign and `C¹` counterexample -/

/-- Differentiation under the integral sign on an open set `A ⊆ ℝ` under local integrable
domination of the partial derivative. -/
theorem leibniz_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set ℝ} (hA : IsOpen A) {f f' : ℝ → Ω → ℂ}
    (hf_int : ∀ x ∈ A, Integrable (f x) μ) (hf'_meas : ∀ x ∈ A, AEStronglyMeasurable (f' x) μ)
    (hdiff : ∀ᵐ ω ∂μ, ∀ x ∈ A, HasDerivAt (fun t ↦ f t ω) (f' x ω) x)
    (hdom : ∀ x ∈ A, ∃ U ∈ 𝓝 x, ∃ h : Ω → ℝ, Integrable h μ ∧
      ∀ᵐ ω ∂μ, ∀ t ∈ U, ‖f' t ω‖ ≤ h ω)
    {x : ℝ} (hx : x ∈ A) :
    Integrable (f' x) μ ∧ HasDerivAt (fun t ↦ ∫ ω, f t ω ∂μ) (∫ ω, f' x ω ∂μ) x := by
  obtain ⟨U, hU, h, hh_int, hbound⟩ := hdom x hx
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := f') (bound := h)
    (Filter.inter_mem hU (hA.mem_nhds hx))
    (by filter_upwards [hA.mem_nhds hx] with t ht using (hf_int t ht).aestronglyMeasurable)
    (hf_int x hx) (hf'_meas x hx)
    (by filter_upwards [hbound] with ω hω t ht using hω t ht.1) hh_int
    (by filter_upwards [hdiff] with ω hω t ht using hω t ht.2)

/-- Continuous differentiability (`ContDiffOn ℝ 1`) of a parametric integral on an open set `A`
when the partial derivative is also almost everywhere continuous in the parameter on `A`. -/
theorem leibniz_contDiffOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set ℝ} (hA : IsOpen A) {f f' : ℝ → Ω → ℂ}
    (hf_int : ∀ x ∈ A, Integrable (f x) μ) (hf'_meas : ∀ x ∈ A, AEStronglyMeasurable (f' x) μ)
    (hdiff : ∀ᵐ ω ∂μ, ∀ x ∈ A, HasDerivAt (fun t ↦ f t ω) (f' x ω) x)
    (hf'_cont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ f' t ω) A)
    (hdom : ∀ x ∈ A, ∃ U ∈ 𝓝 x, ∃ h : Ω → ℝ, Integrable h μ ∧
      ∀ᵐ ω ∂μ, ∀ t ∈ U, ‖f' t ω‖ ≤ h ω) :
    ContDiffOn ℝ 1 (fun t ↦ ∫ ω, f t ω ∂μ) A := by
  rw [contDiffOn_one_iff_derivWithin hA.uniqueDiffOn]
  refine ⟨fun x hx ↦ (leibniz_hasDerivAt hA hf_int hf'_meas hdiff hdom hx).2.differentiableAt
    |>.differentiableWithinAt, ContinuousOn.congr (f := fun x ↦ ∫ ω, f' x ω ∂μ) (fun x hx ↦ ?_)
      fun x hx ↦ by
        rw [derivWithin_of_isOpen hA hx,
          (leibniz_hasDerivAt hA hf_int hf'_meas hdiff hdom hx).2.deriv]⟩
  obtain ⟨U, hU, h, hh_int, hbound⟩ := hdom x hx
  exact (continuousAt_of_dominated (bound := h)
    (by filter_upwards [hA.mem_nhds hx] with t ht using hf'_meas t ht)
    (by filter_upwards [hU] with t ht; filter_upwards [hbound] with ω hω using hω t ht) hh_int
    (by filter_upwards [hf'_cont] with ω hω using (hω x hx).continuousAt (hA.mem_nhds hx)))
    |>.continuousWithinAt

/-- Counterexample showing `ContDiff ℝ 1` fails without parameter continuity of the partial
derivative: `f(x, ω) = x² sin(1/x)` on `(Unit, dirac ())` satisfies local integrable domination of
its derivative everywhere on `ℝ`, yet `x ↦ ∫ ω, f(x, ω)` is not continuously differentiable. -/
theorem leibniz_not_contDiff_one_counterexample :
    ∃ (f f' : ℝ → Unit → ℂ),
      (∀ x : ℝ, Integrable (f x) (Measure.dirac ())) ∧
      (∀ ω : Unit, Continuous (fun x ↦ f x ω)) ∧
      (∀ ω : Unit, ∀ x : ℝ, HasDerivAt (fun t ↦ f t ω) (f' x ω) x) ∧
      (∀ x : ℝ, ∃ U ∈ 𝓝 x, ∃ h : Unit → ℝ, Integrable h (Measure.dirac ()) ∧
        ∀ ω : Unit, ∀ t ∈ U, ‖f' t ω‖ ≤ h ω) ∧
      ¬ ContDiff ℝ 1 (fun x ↦ ∫ ω, f x ω ∂(Measure.dirac ())) := by
  let gR : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x ^ 2 * Real.sin x⁻¹
  let gR' : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 2 * x * Real.sin x⁻¹ - Real.cos x⁻¹
  have hgR_deriv (x : ℝ) : HasDerivAt gR (gR' x) x := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [gR, gR', ↓reduceIte, zero_add, sub_zero, smul_eq_mul]
      refine squeeze_zero_norm' ?_
        (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp only [ht, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
      calc |t|⁻¹ * (|t| ^ 2 * |Real.sin t⁻¹|) ≤ |t|⁻¹ * (|t| ^ 2 * 1) := by
            gcongr; exact Real.abs_sin_le_one _
        _ = |t| := by field_simp [abs_ne_zero.mpr ht]
    · simpa [gR', hx] using (((hasDerivAt_pow 2 x).mul
        ((Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx))).congr_deriv
        (by dsimp only [Function.comp_def]; field_simp [hx]; ring)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ne.mem_nhds hx] with t ht using by simp [gR, ht])
  let f : ℝ → Unit → ℂ := fun x _ ↦ (gR x : ℂ)
  let f' : ℝ → Unit → ℂ := fun x _ ↦ (gR' x : ℂ)
  refine ⟨f, f', fun _ ↦ integrable_dirac (by simp),
    fun _ ↦ Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hgR_deriv t).continuousAt),
    fun _ x ↦ (hgR_deriv x).ofReal_comp, fun x ↦ ?_, fun hc1 ↦ ?_⟩
  · refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
      fun _ ↦ 2 * (|x| + 1) + 1, integrable_dirac (by simp), fun _ t ht ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_abs : |t| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub t x]
    simp only [f', Complex.norm_real, Real.norm_eq_abs]
    by_cases ht0 : t = 0
    · simp only [gR', ht0, ↓reduceIte, abs_zero]; positivity
    · simp only [gR', ht0, ↓reduceIte]
      calc |2 * t * Real.sin t⁻¹ - Real.cos t⁻¹|
          ≤ |2 * t * Real.sin t⁻¹| + |Real.cos t⁻¹| := abs_sub _ _
        _ ≤ 2 * |t| * 1 + 1 := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
            gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
        _ ≤ 2 * (|x| + 1) + 1 := by linarith
  · have hcont : Continuous (deriv (fun x ↦ ∫ ω, f x ω ∂(Measure.dirac ()))) :=
      hc1.continuous_deriv le_rfl
    rw [show (fun x ↦ ∫ ω, f x ω ∂(Measure.dirac ())) = fun x ↦ (gR x : ℂ) by ext x; simp [f],
      show deriv (fun x : ℝ ↦ (gR x : ℂ)) = fun x ↦ (gR' x : ℂ) from
        funext fun x ↦ (hgR_deriv x).ofReal_comp.deriv] at hcont
    have hcontR : Continuous gR' := Complex.continuous_re.comp hcont
    let seq : ℕ → ℝ := fun n ↦ (2 * Real.pi * (n + 1 : ℝ))⁻¹
    have hseq : Tendsto seq atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity))
    have hconst : (fun n ↦ gR' (seq n)) = fun _ ↦ (-1 : ℝ) := by
      ext n; have hpos : (0 : ℝ) < seq n := by positivity
      simp only [gR', hpos.ne', ↓reduceIte, seq, inv_inv]
      rw [show 2 * Real.pi * (n + 1 : ℝ) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi,
        show ((2 * (n + 1) : ℕ) : ℝ) * Real.pi = 0 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_zero]; ring
    have hcontra := tendsto_nhds_unique (hconst ▸ tendsto_const_nhds)
      ((by simpa [gR'] using hcontR.tendsto 0 : Tendsto gR' (𝓝 0) (𝓝 0)).comp hseq)
    norm_num at hcontra

/-! ### Section 3: Matrix resolvent properties, spectral trace link, and Ward's identity -/

/-- Every real symmetric `N × N` matrix is Hermitian. -/
theorem isHermitian_of_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by ext i j; simp [Matrix.conjTranspose_apply, hA.apply i j]

/-- Resolvent `(A - z • 1)⁻¹` of a real `N × N` matrix `A` at spectral parameter `z : ℂ`. -/
def matResolvent {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (A.map Complex.ofReal - z • 1)⁻¹

theorem matResolvent_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (z : ℂ) :
    matResolvent A z = (A.map Complex.ofReal - z • 1)⁻¹ := by rfl

/-- Complexification `A.map Complex.ofReal` of a real symmetric matrix is Hermitian. -/
theorem isHermitian_map_ofReal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, hA.apply i j]

private lemma matResolvent_transpose {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (z : ℂ) : (matResolvent A z).transpose = matResolvent A z := by
  rw [matResolvent_def, Matrix.transpose_nonsing_inv]
  congr 1; ext i j; simp [Matrix.one_apply, eq_comm, hA.apply j i]

/-- Each entry `w ↦ matResolvent A w i j` of a real symmetric matrix resolvent is holomorphic on
the open upper half-plane `{w : ℂ | 0 < w.im}`. -/
theorem differentiableOn_matResolvent {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (i j : Fin N) :
    DifferentiableOn ℂ (fun w ↦ matResolvent A w i j) {w : ℂ | 0 < w.im} := by
  have hH := isHermitian_map_ofReal hA; intro z hz
  have hf : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∑ k : Fin N,
        (hH.eigenvectorUnitary.1 : Matrix (Fin N) (Fin N) ℂ) i k *
          ((hH.eigenvalues k : ℂ) - w)⁻¹ *
          star ((hH.eigenvectorUnitary.1 : Matrix (Fin N) (Fin N) ℂ) j k)) z :=
    DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_const _ |>.mul ((differentiableAt_const _ |>.sub differentiableAt_id).inv
        fun h0 ↦ by have him := congrArg Complex.im h0; simp at him
                    linarith [show 0 < z.im from hz])).mul (differentiableAt_const _)
  refine (hf.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
  have hw_im : w.im ≠ 0 := (show 0 < w.im from hw).ne'
  simpa [matResolvent_def] using
    hH.inv_sub_smul_one_apply (hH.notMem_spectrum_of_im_ne_zero (by simpa using hw_im)) i j

/-- Every diagonal resolvent entry of a real symmetric matrix maps the upper half-plane into
itself. -/
theorem im_matResolvent_self_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) : 0 < (matResolvent A z i i).im := by
  simpa [matResolvent_def] using
    (isHermitian_map_ofReal hA).im_inv_sub_smul_one_apply_self_pos (z := z) (by simpa using hz) i

/-- Counterexample showing off-diagonal resolvent entries of a real symmetric matrix need not have
positive imaginary part on the upper half-plane. -/
theorem matResolvent_offDiag_im_neg_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let z : ℂ := -1 + Complex.I
    A.IsSymm ∧ 0 < z.im ∧ (matResolvent A z 0 1).im < 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let z : ℂ := -1 + Complex.I
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, by simp, ?_⟩
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = j then (-1 + Complex.I) / (1 + 2 * Complex.I) else 1 / (1 + 2 * Complex.I)
  have hne : (1 + 2 * Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre
  have hdiag : (-(-1 + Complex.I)) * ((-1 + Complex.I) / (1 + 2 * Complex.I)) +
      1 * (1 / (1 + 2 * Complex.I)) = 1 := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hne]
    linear_combination -Complex.I_sq
  have hoff : (-(-1 + Complex.I)) * (1 / (1 + 2 * Complex.I)) +
      1 * ((-1 + Complex.I) / (1 + 2 * Complex.I)) = 0 := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_zero_iff]; exact Or.inl (by ring)
  have hmul : (A.map Complex.ofReal - z • 1) * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, A, R, z] using hdiag
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, A, R, z] using hoff
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, A, R, z, add_comm] using hoff
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, A, R, z, add_comm] using hdiag
  change (matResolvent A z 0 1).im < 0; rw [matResolvent_def, Matrix.inv_eq_right_inv hmul]
  simp only [R, Matrix.of_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, Complex.div_im,
    Complex.one_im, Complex.one_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, Complex.normSq_apply]
  norm_num

/-- Euclidean operator norm bound `‖matResolvent A z‖ ≤ z.im⁻¹` on the upper half-plane. -/
theorem l2_opNorm_matResolvent_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) : ‖matResolvent A z‖ ≤ z.im⁻¹ := by
  simpa [matResolvent_def, RCLike.im_eq_complex_im, abs_of_pos hz] using
    (isHermitian_map_ofReal hA).l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')

/-- The resolvent of a real symmetric matrix on the upper half-plane is normal. -/
theorem matResolvent_normal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) :
    matResolvent A z * (matResolvent A z)ᴴ = (matResolvent A z)ᴴ * matResolvent A z := by
  have hH := isHermitian_map_ofReal hA
  rw [matResolvent_def, hH.conjTranspose_inv_sub_smul_one,
    hH.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
      (hH.notMem_spectrum_of_im_ne_zero (by simpa using hz.ne')),
    hH.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
      (hH.notMem_spectrum_of_im_ne_zero (z := conj z) (by simp [hz.ne'])),
    ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2; ext k; exact mul_comm _ _

/-- Entrywise resolvent bound `‖matResolvent A z i j‖ ≤ z.im⁻¹` on the upper half-plane. -/
theorem norm_matResolvent_apply_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) (i j : Fin N) : ‖matResolvent A z i j‖ ≤ z.im⁻¹ :=
  (Matrix.norm_apply_le_l2_opNorm _ i j).trans (l2_opNorm_matResolvent_le hA hz)

/-- Normalized trace power bound `‖N⁻¹ * tr((matResolvent A z)^p)‖ ≤ (z.im⁻¹)^p`. -/
theorem norm_normalized_trace_matResolvent_pow_le {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im) (p : ℕ) :
    ‖((N : ℂ))⁻¹ * ((matResolvent A z) ^ p).trace‖ ≤ z.im⁻¹ ^ p := by
  have hH := isHermitian_map_ofReal hA
  have htr : ((matResolvent A z) ^ p).trace =
      ∑ k : Fin N, (((hH.eigenvalues k : ℂ) - z)⁻¹) ^ p := by
    rw [matResolvent_def, hH.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
        (hH.notMem_spectrum_of_im_ne_zero (by simpa using hz.ne')),
      ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, one_mul, Matrix.trace_diagonal]; rfl
  rw [htr, norm_mul, norm_inv, Complex.norm_natCast]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum : ‖∑ k : Fin N, (((hH.eigenvalues k : ℂ) - z)⁻¹) ^ p‖ ≤ (N : ℝ) * z.im⁻¹ ^ p :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ z.im⁻¹ ^ p) fun k _ ↦ by
      rw [norm_pow, norm_inv]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hz
        (by simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((hH.eigenvalues k : ℂ) - z))) p)
      |>.trans_eq (by simp))
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hN.ne'])

private lemma multiset_roots_prod_X_sub_C {α : Type*} (m : Multiset α) (f : α → ℂ) :
    (m.map fun x ↦ Polynomial.X - Polynomial.C (f x)).prod ≠ 0 ∧
      (m.map fun x ↦ Polynomial.X - Polynomial.C (f x)).prod.roots = m.map f := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨one_ne_zero, by simp⟩
  | cons a s ih =>
    have hne := mul_ne_zero (Polynomial.X_sub_C_ne_zero (f a)) ih.1
    refine ⟨by simpa using hne, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hne, Polynomial.roots_X_sub_C,
      ih.2, Multiset.map_cons, Multiset.singleton_add]

/-- The empirical spectral measure of a real symmetric matrix agrees with that of its complexified
matrix `A.map Complex.ofReal`. -/
theorem spectralMeasure_map_ofReal {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsSymm) :
    (A.map Complex.ofReal).spectralMeasure (isHermitian_map_ofReal hA) =
      A.spectralMeasure (isHermitian_of_isSymm hA) := by
  have hHR := isHermitian_of_isSymm hA; have hHC := isHermitian_map_ofReal hA
  rw [Matrix.spectralMeasure_def, Matrix.spectralMeasure_def]
  apply TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq
  apply Multiset.map_injective Complex.ofReal_injective
  have hc1 := hHC.roots_charpoly_eq_eigenvalues
  rw [RCLike.ofReal_eq_complex_ofReal, ← Multiset.map_map] at hc1
  have hmap : A.map Complex.ofReal = A.map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
  have hc2 : (A.map Complex.ofReal).charpoly.roots =
      Multiset.map Complex.ofReal (Finset.univ.val.map hHR.eigenvalues) := by
    rw [hmap, Matrix.charpoly_map, hHR.charpoly_eq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    change ((Finset.univ.val.map fun x : Fin N ↦
      Polynomial.X - Polynomial.C (Complex.ofReal (hHR.eigenvalues x))).prod).roots = _
    rw [(multiset_roots_prod_X_sub_C _ _).2, Multiset.map_map]; rfl
  exact hc1.symm.trans hc2

/-- Stieltjes/resolvent transform of the empirical spectral distribution of a real symmetric matrix
equals the normalized trace of `matResolvent A z` on the upper half-plane. -/
theorem resolventTransform_spectralMeasure_eq_normalized_trace {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (A.spectralMeasure (isHermitian_of_isSymm hA) : Measure ℝ) z =
      ((N : ℂ))⁻¹ * (matResolvent A z).trace := by
  have hHC := isHermitian_map_ofReal hA
  rw [← spectralMeasure_map_ofReal A hA,
    Matrix.resolventTransform_spectralMeasure _ hHC
      (hHC.notMem_spectrum_of_im_ne_zero (by simpa using hz.ne')),
    Fintype.card_fin, matResolvent_def]

/-- Full Ward identity for the `k`-th column of a real symmetric matrix resolvent. -/
theorem ward_identity {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) (k : Fin N) :
    ∑ l : Fin N, ‖matResolvent A z l k‖ ^ 2 = (matResolvent A z k k).im / z.im := by
  have hsym := matResolvent_transpose hA z
  have hrow := (isHermitian_map_ofReal hA).sum_norm_inv_sub_smul_one_apply_sq (z := z)
    (by simpa using hz.ne') k
  simp only [RCLike.im_eq_complex_im] at hrow; rw [matResolvent_def, ← hrow]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl : matResolvent A z l k = matResolvent A z k l := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym k) l
  rw [← matResolvent_def, hl, matResolvent_def]

/-- Off-diagonal Ward inequality obtained by omitting the diagonal `l = k` summand. -/
theorem ward_offDiag_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) (k : Fin N) :
    ∑ l ∈ Finset.univ.erase k, ‖matResolvent A z l k‖ ^ 2 ≤ (matResolvent A z k k).im / z.im := by
  rw [← ward_identity hA hz k, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  linarith [sq_nonneg ‖matResolvent A z k k‖]

/-- Counterexample showing the off-diagonal sum in Ward's identity is strictly less than
`Im(R_{kk}) / Im(z)`. -/
theorem ward_offDiag_eq_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let z : ℂ := Complex.I
    A.IsSymm ∧ 0 < z.im ∧
      ∑ l ∈ Finset.univ.erase (0 : Fin 2), ‖matResolvent A z l 0‖ ^ 2 ≠
        (matResolvent A z 0 0).im / z.im := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0; let z : ℂ := Complex.I
  refine ⟨by ext i j; simp, by simp, ?_⟩
  have hinv : matResolvent A z = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [matResolvent_def]; exact Matrix.inv_eq_right_inv
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [A, z, Matrix.mul_apply])
  change ∑ l ∈ Finset.univ.erase (0 : Fin 2), ‖matResolvent A z l 0‖ ^ 2 ≠
    (matResolvent A z 0 0).im / z.im
  rw [hinv]; simp [z, Fin.sum_univ_two]

/-! ### Section 4: Schur `zeroRowCol` leave-one-out and single-edge rank-2 perturbation -/

/-- Matrix obtained from `A` by replacing every entry in row `m` or column `m` with `0`. -/
def zeroRowCol {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = m ∨ j = m then 0 else A i j

theorem zeroRowCol_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m i j : Fin N) :
    zeroRowCol A m i j = if i = m ∨ j = m then 0 else A i j := by rfl

@[simp] theorem zeroRowCol_apply_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m j : Fin N) :
    zeroRowCol A m m j = 0 := by simp [zeroRowCol_def]
@[simp] theorem zeroRowCol_apply_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m i : Fin N) :
    zeroRowCol A m i m = 0 := by simp [zeroRowCol_def]
@[simp] theorem zeroRowCol_apply_of_ne {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {m i j : Fin N}
    (hi : i ≠ m) (hj : j ≠ m) : zeroRowCol A m i j = A i j := by simp [zeroRowCol_def, hi, hj]

/-- Zeroing row and column `m` preserves matrix symmetry. -/
theorem zeroRowCol_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (m : Fin N) :
    (zeroRowCol A m).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, zeroRowCol_def, or_comm]
  split_ifs with h <;> [rfl; exact hA.apply i j]

private lemma matResolvent_zeroRowCol_eq_bMinRes {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im) (m : Fin N) {k : Fin N} (hk : k ≠ m) (l : Fin N) :
    matResolvent (zeroRowCol A m) z k l = bMinRes (A.map Complex.ofReal) {m} z k l := by
  let M : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j ↦ if i = m ∧ j = m then -z⁻¹ else bMinRes (A.map Complex.ofReal) {m} z i j
  have hmul : ((zeroRowCol A m).map Complex.ofReal - z • 1) * M = 1 := by
    let B : Matrix {x : Fin N // x ∉ ({m} : Finset (Fin N))}
        {x : Fin N // x ∉ ({m} : Finset (Fin N))} ℂ :=
      (A.map Complex.ofReal).submatrix Subtype.val Subtype.val
    have hBR := Matrix.mul_nonsing_inv (B - z • 1) ((Matrix.isUnit_iff_isUnit_det _).mp
      (((isHermitian_map_ofReal hA).submatrix _).isUnit_sub_smul_one_of_im_ne_zero
        (by simpa using hz.ne')))
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    ext i j; rw [Matrix.mul_apply]
    by_cases him : i = m
    · subst him; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1.symm], add_zero]
      by_cases hjm : j = i
      · subst hjm; simp [M, hz0]
      · simp [M, hjm, Ne.symm hjm, minorRes_apply_of_mem_left _ _ _ (Finset.mem_singleton_self i)]
    · by_cases hjm : j = m
      · subst hjm; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          Finset.sum_eq_zero fun x hx ↦ by
            simp [M, (Finset.mem_erase.mp hx).1,
              minorRes_apply_of_mem_right _ _ _ _ (Finset.mem_singleton_self j)], add_zero]
        simp [him]
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
          show ((zeroRowCol A m).map Complex.ofReal - z • 1) i m * M m j = 0 by simp [him],
          zero_add]
        have hi' : i ∉ ({m} : Finset (Fin N)) := by simpa using him
        have hj' : j ∉ ({m} : Finset (Fin N)) := by simpa using hjm
        have hbij : ∑ x ∈ Finset.univ.erase m,
            ((zeroRowCol A m).map Complex.ofReal - z • 1) i x * M x j =
            ∑ x : {a : Fin N // a ∉ ({m} : Finset (Fin N))},
              (B - z • 1) ⟨i, hi'⟩ x * (B - z • 1)⁻¹ x ⟨j, hj'⟩ :=
          Finset.sum_bij (fun x hx ↦ ⟨x, by simpa using (Finset.mem_erase.mp hx).1⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨by simpa using b.2, Finset.mem_univ _⟩, rfl⟩)
            fun x hx ↦ by
              simp [him, (Finset.mem_erase.mp hx).1, hjm, M, bMinRes_def, B, Matrix.one_apply,
                Subtype.ext_iff]
        rw [hbij]
        simpa [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using
          congrFun (congrFun hBR ⟨i, hi'⟩) ⟨j, hj'⟩
  rw [matResolvent_def, Matrix.inv_eq_right_inv hmul]; simp [M, hk]

/-- Schur complement formula for `(matResolvent A z m m)⁻¹` when `A m m = 0`. -/
theorem inv_matResolvent_self_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) (m : Fin N) (hdiag : A m m = 0) :
    (matResolvent A z m m)⁻¹ =
      -(z + ∑ k ∈ Finset.univ.erase m, ∑ l ∈ Finset.univ.erase m,
        matResolvent (zeroRowCol A m) z k l * (A k m : ℂ) * (A l m : ℂ)) := by
  have hschur := inv_minorRes_self_eq (isHermitian_map_ofReal hA) ∅ hz (Finset.notMem_empty m)
  rw [bMinRes_empty, show Finset.univ.filter (fun x : Fin N ↦ x ∉ insert m (∅ : Finset (Fin N))) =
      Finset.univ.erase m by ext x; simp,
    Matrix.map_apply, hdiag, Complex.ofReal_zero, zero_sub] at hschur
  have hsum : (∑ k ∈ Finset.univ.erase m, ∑ l ∈ Finset.univ.erase m,
        (A.map Complex.ofReal) m k * bMinRes (A.map Complex.ofReal) (insert m ∅) z k l *
          (A.map Complex.ofReal) l m) =
      ∑ k ∈ Finset.univ.erase m, ∑ l ∈ Finset.univ.erase m,
        matResolvent (zeroRowCol A m) z k l * (A k m : ℂ) * (A l m : ℂ) :=
    Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [show (insert m ∅ : Finset (Fin N)) = {m} from rfl, ← matResolvent_zeroRowCol_eq_bMinRes
        hA hz m (Finset.mem_erase.mp hk).1 l]
      simp only [Matrix.map_apply, hA.apply m k]; ring
  rw [matResolvent_def, hschur, hsum]; ring

/-- Schur–Ward diagonal perturbation bound when zeroing out row and column `m`. -/
theorem sum_norm_matResolvent_sub_zeroRowCol_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im) (m : Fin N) :
    ∑ k ∈ Finset.univ.erase m,
        ‖matResolvent A z k k - matResolvent (zeroRowCol A m) z k k‖ ≤ 2 / z.im := by
  have hH := isHermitian_map_ofReal hA
  have hterm : ∀ k ∈ Finset.univ.erase m,
      ‖matResolvent A z k k - matResolvent (zeroRowCol A m) z k k‖ =
        ‖matResolvent A z k m‖ ^ 2 / ‖matResolvent A z m m‖ := fun k hk ↦ by
    have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
    have hmem : k ∉ insert m (∅ : Finset (Fin N)) := by simp [hkm]
    have hupd := minorRes_update hH ∅ hz (Finset.notMem_empty m) hmem hmem
    rw [bMinRes_empty, show (insert m ∅ : Finset (Fin N)) = {m} from rfl,
      ← matResolvent_zeroRowCol_eq_bMinRes hA hz m hkm k] at hupd
    have hsym : (A.map Complex.ofReal - z • 1)⁻¹ m k = (A.map Complex.ofReal - z • 1)⁻¹ k m := by
      simpa [matResolvent_def, Matrix.transpose_apply] using
        congrFun (congrFun (matResolvent_transpose hA z) k) m
    rw [hsym, ← sq] at hupd
    rw [show matResolvent A z k k - matResolvent (zeroRowCol A m) z k k =
        matResolvent A z k m ^ 2 / matResolvent A z m m by
      rw [matResolvent_def]; linear_combination hupd, norm_div, norm_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hpos_norm : 0 < ‖matResolvent A z m m‖ :=
    (im_matResolvent_self_pos hA hz m).trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  calc (∑ k ∈ Finset.univ.erase m, ‖matResolvent A z k m‖ ^ 2) / ‖matResolvent A z m m‖
      ≤ ((matResolvent A z m m).im / z.im) / ‖matResolvent A z m m‖ := by
        gcongr; exact ward_offDiag_le hA hz m
    _ = ((matResolvent A z m m).im / ‖matResolvent A z m m‖) / z.im := div_right_comm _ _ _
    _ ≤ 1 / z.im := by
        gcongr; exact (div_le_one₀ hpos_norm).mpr ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    _ ≤ 2 / z.im := by gcongr; norm_num

/-- Diagonal resolvent stability under modifying a single symmetric entry pair `{p, q}`: if real
symmetric matrices `A` and `B` agree outside `(p, q)` and `(q, p)`, the `ℓ¹` distance between their
resolvent diagonals is at most `8 / z.im`. -/
theorem sum_norm_matResolvent_sub_of_modify_entry_le {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (p q : Fin N)
    (hAB : ∀ i j : Fin N, ¬((i = p ∧ j = q) ∨ (i = q ∧ j = p)) → A i j = B i j)
    {z : ℂ} (hz : 0 < z.im) :
    ∑ k : Fin N, ‖matResolvent A z k k - matResolvent B z k k‖ ≤ 8 / z.im := by
  have hzero : zeroRowCol A p = zeroRowCol B p := by
    ext i j; simp only [zeroRowCol_def]; split_ifs with h
    · rfl
    · push Not at h; exact hAB i j fun h' ↦ h'.elim (fun hp ↦ h.1 hp.1) (fun hp ↦ h.2 hp.2)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  have hp_le : ‖matResolvent A z p p - matResolvent B z p p‖ ≤ 2 / z.im :=
    ((norm_sub_le _ _).trans (add_le_add (norm_matResolvent_apply_le hA hz p p)
      (norm_matResolvent_apply_le hB hz p p))).trans_eq (by ring)
  have hrest_le : ∑ k ∈ Finset.univ.erase p, ‖matResolvent A z k k - matResolvent B z k k‖ ≤
      4 / z.im := by
    refine ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq Finset.sum_add_distrib).trans
      ((add_le_add (sum_norm_matResolvent_sub_zeroRowCol_le hA hz p)
        (sum_norm_matResolvent_sub_zeroRowCol_le hB hz p)).trans_eq (by ring))
    rw [← hzero]; simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub
      (matResolvent A z k k) (matResolvent (zeroRowCol A p) z k k) (matResolvent B z k k)
  exact (add_le_add hp_le hrest_le).trans
    (by rw [show 2 / z.im + 4 / z.im = 6 / z.im by ring]; gcongr; norm_num)

/-! ### Section 5: Exponential Lipschitz bounds on the upper half-plane and `ℂ` -/

/-- Upper-half-plane Lipschitz bound `‖exp(a i z₁) - exp(a i z₂)‖ ≤ a * ‖z₁ - z₂‖` for `a ≥ 0`. -/
theorem norm_exp_I_mul_sub_le {a : ℝ} (ha : 0 ≤ a) {z₁ z₂ : ℂ}
    (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) :
    ‖Complex.exp ((a : ℂ) * Complex.I * z₁) - Complex.exp ((a : ℂ) * Complex.I * z₂)‖ ≤
      a * ‖z₁ - z₂‖ := by
  have hlip : LipschitzOnWith (Real.toNNReal a)
      (fun w : ℂ ↦ Complex.exp ((a : ℂ) * Complex.I * w)) {w : ℂ | 0 ≤ w.im} := by
    refine (convex_halfSpace_im_ge 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun w _ ↦ ((hasDerivAt_id w).const_mul ((a : ℂ) * Complex.I)).cexp.hasDerivWithinAt)
      fun w hw ↦ NNReal.coe_le_coe.mp ?_
    rw [coe_nnNorm, Real.coe_toNNReal a ha]
    simp only [id_eq, norm_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg ha, Complex.norm_I,
      Complex.norm_exp]
    rw [show ((a : ℂ) * Complex.I * w).re = -(a * w.im) by simp [Complex.mul_re], mul_comm]
    exact mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hw)))
  simpa [Real.coe_toNNReal a ha] using hlip.norm_sub_le hz₁.le hz₂.le

/-- Counterexample showing `0 ≤ a` cannot be dropped in `norm_exp_I_mul_sub_le`. -/
theorem exp_I_mul_sub_neg_counterexample :
    let a : ℝ := -1
    let z₁ : ℂ := Complex.I
    let z₂ : ℂ := 2 * Complex.I
    0 < z₁.im ∧ 0 < z₂.im ∧
      |a| * ‖z₁ - z₂‖ <
        ‖Complex.exp ((a : ℂ) * Complex.I * z₁) - Complex.exp ((a : ℂ) * Complex.I * z₂)‖ := by
  refine ⟨by simp, by simp, ?_⟩
  have h1 : ((-1 : ℝ) : ℂ) * Complex.I * Complex.I = (1 : ℝ) := by simp
  have h2 : ((-1 : ℝ) : ℂ) * Complex.I * (2 * Complex.I) = (2 : ℝ) := by
    rw [show ((-1 : ℝ) : ℂ) * Complex.I * (2 * Complex.I) = -(2 : ℂ) * (Complex.I * Complex.I) by
      push_cast; ring, Complex.I_mul_I]; norm_num
  rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs,
    show ‖(Complex.I : ℂ) - 2 * Complex.I‖ = 1 by
      rw [show (Complex.I : ℂ) - 2 * Complex.I = -Complex.I by ring, norm_neg, Complex.norm_I],
    abs_neg, abs_one, mul_one,
    abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by norm_num))), neg_sub]
  nlinarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num),
    show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]

/-- Global complex exponential difference inequality
`‖exp w₁ - exp w₂‖ ≤ ‖w₁ - w₂‖ * exp(‖w₁‖ + ‖w₂‖)`. -/
theorem norm_exp_sub_exp_le (w₁ w₂ : ℂ) :
    ‖Complex.exp w₁ - Complex.exp w₂‖ ≤ ‖w₁ - w₂‖ * Real.exp (‖w₁‖ + ‖w₂‖) := by
  let R : ℝ := ‖w₁‖ + ‖w₂‖
  have hlip : LipschitzOnWith (Real.toNNReal (Real.exp R)) Complex.exp
      (Metric.closedBall (0 : ℂ) R) := by
    refine (convex_closedBall (0 : ℂ) R).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun w _ ↦ (Complex.hasDerivAt_exp w).hasDerivWithinAt) fun w hw ↦ NNReal.coe_le_coe.mp ?_
    rw [coe_nnNorm, Real.coe_toNNReal _ (Real.exp_pos R).le, Complex.norm_exp]
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact Real.exp_le_exp.mpr (((le_abs_self _).trans (Complex.abs_re_le_norm w)).trans hw)
  have hbound := hlip.norm_sub_le (x := w₁) (y := w₂)
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg w₂])
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg w₁])
  rw [Real.coe_toNNReal _ (Real.exp_pos R).le] at hbound
  simpa [R, mul_comm] using hbound

end Papers.arxiv_2312_02805
