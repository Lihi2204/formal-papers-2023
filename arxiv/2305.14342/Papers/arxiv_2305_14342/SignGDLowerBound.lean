module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Zhiyuan Li, David Hall, Percy
   Liang, Tengyu Ma, "Sophia: A Scalable Stochastic Second-order Optimizer for Language Model
   Pre-training", arXiv:2305.14342 (v4), https://arxiv.org/abs/2305.14342v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14342.Defs
public import Mathlib.Analysis.Complex.Trigonometric

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# SignGD Lower Bound and Heterogeneous Convex Witnesses

Formalizes the `√(β / μ)` iteration-complexity lower bound for `SignGD` on ill-conditioned
two-dimensional quadratics and concrete intended-domain witnesses for Sophia's convex convergence
assumptions (including the non-quadratic `log cosh` plus quadratic family `heterogeneousToyLoss β`
with arbitrarily large condition number `β ≥ 1`) from `arXiv:2305.14342v4`, under standard Lean
axioms.

## Main declarations

* `gradient_signGDQuadratic2D`, `hessianMat_signGDQuadratic2D`, `signGD_lower_bound_pred`,
  `signGD_lower_bound`: derivatives and iteration lower bound for `SignGD`.
* `signGDQuadratic2D_sophia_assumptions`, `heterogeneousToyLoss`,
  `hessianMat_heterogeneousToyLoss`, `hessianMat_heterogeneousToyLoss_nonconstant`,
  `heterogeneous_logCosh_quadratic_witness`: intended-domain joint non-vacuity witnesses.

## Source correspondence

* `appendix.tex`: `gradient_signGDQuadratic2D`, `hessianMat_signGDQuadratic2D`,
  `signGD_lower_bound_pred`, `signGD_lower_bound`.
* `theoretical_analysis.tex`:
  `signGDQuadratic2D_sophia_assumptions`, `heterogeneousToyLoss`,
  `hessianMat_heterogeneousToyLoss`, `hessianMat_heterogeneousToyLoss_nonconstant`,
  `heterogeneous_logCosh_quadratic_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix Set
open scoped BigOperators ContDiff NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_14342

/-! ### Private Two-Dimensional Separable Calculus Helpers -/

section TwoDimSeparableHelpers

private def proj2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
private lemma proj2_apply (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) : proj2 i θ = θ.ofLp i := rfl

private lemma norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

private lemma abs_coord_le_norm (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |v.ofLp i| ≤ ‖v‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, norm_sq_fin_two]
  fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    [linarith [sq_nonneg (v.ofLp 1)]; linarith [sq_nonneg (v.ofLp 0)]]

private lemma contDiff_two_of_hasDerivAt {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x) (hφ'' : ∀ x : ℝ, HasDerivAt φ' (φ'' x) x)
    (hcont : Continuous φ'') : ContDiff ℝ 2 φ := by
  have hdφ : Differentiable ℝ φ := fun x ↦ (hφ' x).differentiableAt
  have hdφ' : Differentiable ℝ φ' := fun x ↦ (hφ'' x).differentiableAt
  have hc1 : ContDiff ℝ 1 φ' :=
    contDiff_one_iff_deriv.mpr ⟨hdφ', (funext fun x ↦ (hφ'' x).deriv) ▸ hcont⟩
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hdφ, fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  simpa [funext fun x ↦ (hφ' x).deriv] using hc1

private lemma contDiff_two_sep2D {φ₀ φ₀' φ₀'' φ₁ φ₁' φ₁'' : ℝ → ℝ}
    (hφ₀' : ∀ x, HasDerivAt φ₀ (φ₀' x) x) (hφ₀'' : ∀ x, HasDerivAt φ₀' (φ₀'' x) x)
    (hcont₀ : Continuous φ₀'') (hφ₁' : ∀ y, HasDerivAt φ₁ (φ₁' y) y)
    (hφ₁'' : ∀ y, HasDerivAt φ₁' (φ₁'' y) y) (hcont₁ : Continuous φ₁'') :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ₀ (z.ofLp 0) + φ₁ (z.ofLp 1)) :=
  ((contDiff_two_of_hasDerivAt hφ₀' hφ₀'' hcont₀).comp (proj2 0).contDiff).add
    ((contDiff_two_of_hasDerivAt hφ₁' hφ₁'' hcont₁).comp (proj2 1).contDiff)

private lemma hasFDerivAt_comp_proj2 {φ φ' : ℝ → ℝ} (i : Fin 2)
    (hφ' : ∀ x, HasDerivAt φ (φ' x) x) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z.ofLp i)) (φ' (θ.ofLp i) • proj2 i) θ := by
  convert (hφ' (θ.ofLp i)).comp_hasFDerivAt θ (proj2 i).hasFDerivAt using 1
  ext v; simp [proj2_apply]

private lemma hasFDerivAt_sep2D {φ₀ φ₀' φ₁ φ₁' : ℝ → ℝ}
    (hφ₀' : ∀ x, HasDerivAt φ₀ (φ₀' x) x) (hφ₁' : ∀ y, HasDerivAt φ₁ (φ₁' y) y)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ₀ (z.ofLp 0) + φ₁ (z.ofLp 1))
      (φ₀' (θ.ofLp 0) • proj2 0 + φ₁' (θ.ofLp 1) • proj2 1) θ :=
  (hasFDerivAt_comp_proj2 0 hφ₀' θ).add (hasFDerivAt_comp_proj2 1 hφ₁' θ)

private lemma gradient_sep2D {φ₀ φ₀' φ₁ φ₁' : ℝ → ℝ}
    (hφ₀' : ∀ x, HasDerivAt φ₀ (φ₀' x) x) (hφ₁' : ∀ y, HasDerivAt φ₁ (φ₁' y) y)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ₀ (z.ofLp 0) + φ₁ (z.ofLp 1)) θ =
      WithLp.toLp 2 ![φ₀' (θ.ofLp 0), φ₁' (θ.ofLp 1)] := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine (hasFDerivAt_sep2D hφ₀' hφ₁' θ).congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
    smul_apply, smul_eq_mul, proj2_apply]
  ring

private lemma hessianMat_sep2D {φ₀ φ₀' φ₀'' φ₁ φ₁' φ₁'' : ℝ → ℝ}
    (hφ₀' : ∀ x, HasDerivAt φ₀ (φ₀' x) x) (hφ₀'' : ∀ x, HasDerivAt φ₀' (φ₀'' x) x)
    (hφ₁' : ∀ y, HasDerivAt φ₁ (φ₁' y) y) (hφ₁'' : ∀ y, HasDerivAt φ₁' (φ₁'' y) y)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMat (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ₀ (z.ofLp 0) + φ₁ (z.ofLp 1)) θ =
      Matrix.diagonal ![φ₀'' (θ.ofLp 0), φ₁'' (θ.ofLp 1)] := by
  have hf1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ₀ (z.ofLp 0) + φ₁ (z.ofLp 1)) =
      fun z ↦ φ₀' (z.ofLp 0) • proj2 0 + φ₁' (z.ofLp 1) • proj2 1 :=
    funext fun z ↦ (hasFDerivAt_sep2D hφ₀' hφ₁' z).fderiv
  have hd := ((hasFDerivAt_comp_proj2 0 hφ₀'' θ).smul_const (proj2 0)).fun_add
    ((hasFDerivAt_comp_proj2 1 hφ₁'' θ).smul_const (proj2 1))
  ext i j; rw [Optimization.hessianMat_apply, hf1, hd.fderiv]
  fin_cases i <;> fin_cases j <;> simp [proj2_apply]

private lemma posDef_diagonal_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef := by
  have hsymm : (Matrix.diagonal ![a, b]).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rw [star_trivial, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hne with h0 | h1 <;>
    [nlinarith [mul_pos ha (sq_pos_of_ne_zero h0), sq_nonneg (v 1)];
     nlinarith [mul_pos hb (sq_pos_of_ne_zero h1), sq_nonneg (v 0)]]

private lemma inv_diagonal_fin_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] :=
  Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb])

private lemma hasSophiaMinPD_sep2D {φ₀ φ₀' φ₀'' φ₁ φ₁' φ₁'' : ℝ → ℝ}
    (hφ₀' : ∀ x, HasDerivAt φ₀ (φ₀' x) x) (hφ₀'' : ∀ x, HasDerivAt φ₀' (φ₀'' x) x)
    (hcont₀ : Continuous φ₀'') (hφ₁' : ∀ y, HasDerivAt φ₁ (φ₁' y) y)
    (hφ₁'' : ∀ y, HasDerivAt φ₁' (φ₁'' y) y) (hcont₁ : Continuous φ₁'')
    (h0₀ : φ₀' 0 = 0) (h0₁ : φ₁' 0 = 0)
    (hpos₀ : ∀ x, 0 < φ₀'' x) (hpos₁ : ∀ y, 0 < φ₁'' y) (hle : φ₀'' 0 ≤ φ₁'' 0) :
    HasSophiaMinPD
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ₀ (z.ofLp 0) + φ₁ (z.ofLp 1)) 0 (φ₀'' 0) := by
  let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ φ₀ (z.ofLp 0) + φ₁ (z.ofLp 1)
  have hc2 : ContDiff ℝ 2 L := contDiff_two_sep2D hφ₀' hφ₀'' hcont₀ hφ₁' hφ₁'' hcont₁
  have hhess : ∀ z, (Optimization.hessianMat L z).PosDef := fun z ↦ by
    rw [hessianMat_sep2D hφ₀' hφ₀'' hφ₁' hφ₁'' z]; exact posDef_diagonal_fin_two (hpos₀ _) (hpos₁ _)
  have hstrict := Optimization.strictConvexOn_univ_of_posDef_hessianMat hc2 hhess
  have hgrad0 : gradient L 0 = 0 := by
    rw [gradient_sep2D hφ₀' hφ₁' 0]; ext i; fin_cases i <;> simp [h0₀, h0₁]
  have hmin : IsMinOn L Set.univ 0 :=
    (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn
      hstrict.convexOn
      (fun z ↦ (hc2.differentiable (by norm_num) z).hasGradientAt) 0).mpr hgrad0
  refine ⟨hc2, hstrict, hmin, hpos₀ 0, fun v ↦ ?_, ⟨EuclideanSpace.single 0 1, by simp, ?_⟩⟩
  · rw [hessianMat_sep2D hφ₀' hφ₀'' hφ₁' hφ₁'' 0, norm_sq_fin_two]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v.ofLp 1)]
  · rw [hessianMat_sep2D hφ₀' hφ₀'' hφ₁' hφ₁'' 0]
    simp [dotProduct, Matrix.mulVec_diagonal, PiLp.single_apply]

private lemma hasHessianMultLipschitz_sep2D {φ₀ φ₀' φ₀'' φ₁ φ₁' φ₁'' : ℝ → ℝ} {R : ℝ}
    (hφ₀' : ∀ x, HasDerivAt φ₀ (φ₀' x) x) (hφ₀'' : ∀ x, HasDerivAt φ₀' (φ₀'' x) x)
    (hφ₁' : ∀ y, HasDerivAt φ₁ (φ₁' y) y) (hφ₁'' : ∀ y, HasDerivAt φ₁' (φ₁'' y) y)
    (hR : 0 < R) (hpos₀ : ∀ x, 0 < φ₀'' x) (hpos₁ : ∀ y, 0 < φ₁'' y)
    (hlip₀ : ∀ x x' : ℝ, |x - x'| ≤ R → φ₀'' x / φ₀'' x' ≤ 2)
    (hlip₁ : ∀ y y' : ℝ, |y - y'| ≤ R → φ₁'' y / φ₁'' y' ≤ 2) :
    HasHessianMultLipschitz
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ₀ (z.ofLp 0) + φ₁ (z.ofLp 1)) R := by
  refine ⟨hR, fun θ ↦ ?_, fun θ θ' hdist ↦ ?_⟩
  · rw [hessianMat_sep2D hφ₀' hφ₀'' hφ₁' hφ₁'' θ]
    exact (posDef_diagonal_fin_two (hpos₀ _) (hpos₁ _)).isUnit
  · rw [hessianMat_sep2D hφ₀' hφ₀'' hφ₁' hφ₁'' θ', hessianMat_sep2D hφ₀' hφ₀'' hφ₁' hφ₁'' θ,
      inv_diagonal_fin_two (hpos₀ _).ne' (hpos₁ _).ne', Matrix.diagonal_mul_diagonal,
      Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg zero_le_two]
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, inv_mul_eq_div]
      rw [abs_of_nonneg (div_nonneg (hpos₀ _).le (hpos₀ _).le)]
      exact hlip₀ _ _ ((abs_coord_le_norm (θ - θ') 0).trans hdist)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs,
        inv_mul_eq_div]
      rw [abs_of_nonneg (div_nonneg (hpos₁ _).le (hpos₁ _).le)]
      exact hlip₁ _ _ ((abs_coord_le_norm (θ - θ') 1).trans hdist)

private lemma isSophiaConvexTrajectory_canonical {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : ContDiff ℝ 2 L) (η ρ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    IsSophiaConvexTrajectory L η ρ (canonicalSophiaTrajectory L η ρ θ₀) := by
  rw [isSophiaConvexTrajectory_iff]; intro t
  set θt := canonicalSophiaTrajectory L η ρ θ₀ t
  have hH : (Optimization.hessianMat L θt).IsHermitian :=
    Optimization.isHermitian_hessianMat hL.contDiffAt
  refine ⟨canonicalEigenMat (Optimization.hessianMat L θt) hH,
    canonicalEigenVals (Optimization.hessianMat L θt) hH, isEigenDecomp_canonical hH, ?_⟩
  change sophiaNewtonStep L η ρ
    (if h' : (Optimization.hessianMat L θt).IsHermitian then
      canonicalEigenMat (Optimization.hessianMat L θt) h' else 1) θt = _
  split_ifs; rfl

end TwoDimSeparableHelpers

/-! ### Lower Bound for `SignGD` on Two-Dimensional Quadratics -/

section SignGDLowerBound

private lemma hasDerivAt_half_quad (c x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (c / 2) * s ^ 2) (c * x) x := by
  have heq : (c / 2) * ((2 : ℕ) * x ^ (2 - 1)) = c * x := by norm_num; ring
  exact heq ▸ (hasDerivAt_pow 2 x).const_mul (c / 2)

private lemma hasDerivAt_linear_mul (c x : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c x := by
  simpa using (hasDerivAt_id x).const_mul c

/-- Exact gradient of the two-dimensional quadratic objective `signGDQuadratic2D μ β`:
`∇ L_{μ,β}(θ) = (μ θ₀, β θ₁)`. -/
theorem gradient_signGDQuadratic2D (μ β : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    gradient (signGDQuadratic2D μ β) θ = WithLp.toLp 2 ![μ * θ.ofLp 0, β * θ.ofLp 1] := by
  rw [show signGDQuadratic2D μ β =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ (μ / 2) * (z.ofLp 0) ^ 2 + (β / 2) * (z.ofLp 1) ^ 2
    from funext (signGDQuadratic2D_def μ β)]
  exact gradient_sep2D (hasDerivAt_half_quad μ) (hasDerivAt_half_quad β) θ

/-- Exact Hessian matrix of `signGDQuadratic2D μ β`: constant diagonal `diag(μ, β)`. -/
theorem hessianMat_signGDQuadratic2D (μ β : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMat (signGDQuadratic2D μ β) θ = Matrix.diagonal ![μ, β] := by
  rw [show signGDQuadratic2D μ β =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ (μ / 2) * (z.ofLp 0) ^ 2 + (β / 2) * (z.ofLp 1) ^ 2
    from funext (signGDQuadratic2D_def μ β)]
  exact hessianMat_sep2D (hasDerivAt_half_quad μ) (hasDerivAt_linear_mul μ)
    (hasDerivAt_half_quad β) (hasDerivAt_linear_mul β) θ

private lemma real_sign_le_one (z : ℝ) : Real.sign z ≤ 1 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [Real.sign_of_neg hz]; norm_num
  · rw [Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos hz]

private lemma real_sign_eq_one_or_neg_one {z : ℝ} (hz : z ≠ 0) :
    Real.sign z = 1 ∨ Real.sign z = -1 := by
  rcases lt_or_gt_of_ne hz with hneg | hpos <;>
    [exact Or.inr (Real.sign_of_neg hneg); exact Or.inl (Real.sign_of_pos hpos)]

private lemma exists_coord_avoiding_multiples {M η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    ∃ y₀ : ℝ, 0 < y₀ ∧ y₀ ≤ M ∧ ∀ m : ℤ, y₀ ≠ (m : ℝ) * η := by
  by_cases hgrid : ∃ k : ℤ, M = (k : ℝ) * η
  · rcases hgrid with ⟨k, hk⟩
    have hk_pos : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left (hk ▸ hM) hη.le)
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk_pos
    refine ⟨((k : ℝ) - 1 / 2) * η, mul_pos (by linarith) hη, ?_, fun m hm ↦ ?_⟩
    · rw [hk]; exact mul_le_mul_of_nonneg_right (by linarith) hη.le
    · have heq : (k : ℝ) - 1 / 2 = (m : ℝ) := mul_right_cancel₀ hη.ne' hm
      have hint : 2 * k - 1 = 2 * m :=
        Int.cast_injective (by push_cast; linarith : ((2 * k - 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ))
      omega
  · push Not at hgrid; exact ⟨M, hM, le_rfl, hgrid⟩

private lemma signGDIterate_coord0_ge_of_eta_nonpos {μ β η x₀ : ℝ} (hμ : 0 < μ) (hη : η ≤ 0)
    (hx₀ : 0 < x₀) (t : ℕ) :
    x₀ ≤ (signGDIterate η (signGDQuadratic2D μ β) (WithLp.toLp 2 ![x₀, 0]) t).ofLp 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [signGDIterate_succ, signGDStep_apply, gradient_signGDQuadratic2D]
      simp only [Matrix.cons_val_zero]
      rw [Real.sign_of_pos (mul_pos hμ (lt_of_lt_of_le hx₀ ih)), mul_one]; linarith

private lemma signGDIterate_coord1_avoid_multiples {μ β η y₀ : ℝ} (hβ : 0 < β)
    (hy₀ : ∀ m : ℤ, y₀ ≠ (m : ℝ) * η) (t : ℕ) :
    ∀ m : ℤ, (signGDIterate η (signGDQuadratic2D μ β) (WithLp.toLp 2 ![0, y₀]) t).ofLp 1 ≠
      (m : ℝ) * η := by
  induction t with
  | zero => simpa using hy₀
  | succ t ih =>
      intro m hm
      set yt := (signGDIterate η (signGDQuadratic2D μ β) (WithLp.toLp 2 ![0, y₀]) t).ofLp 1
      rw [signGDIterate_succ, signGDStep_apply, gradient_signGDQuadratic2D] at hm
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hm
      rcases real_sign_eq_one_or_neg_one (mul_ne_zero hβ.ne' (by simpa using ih 0)) with hs | hs
      · rw [hs, mul_one] at hm; exact ih (m + 1) (by push_cast; linarith)
      · rw [hs] at hm; exact ih (m - 1) (by push_cast; linarith)

private lemma sub_signGDIterate_coord0_le {μ β η : ℝ} (hη : 0 ≤ η)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    θ₀.ofLp 0 - (signGDIterate η (signGDQuadratic2D μ β) θ₀ n).ofLp 0 ≤ (n : ℝ) * η := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [signGDIterate_succ, signGDStep_apply, gradient_signGDQuadratic2D]
      simp only [Matrix.cons_val_zero, Nat.cast_add, Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_left
        (real_sign_le_one (μ * (signGDIterate η (signGDQuadratic2D μ β) θ₀ n).ofLp 0)) hη]

private lemma signGDQuadratic2D_axis0 {μ β Δ : ℝ} (hμ : 0 < μ) (hΔ : 0 < Δ) :
    signGDQuadratic2D μ β (WithLp.toLp 2 ![Real.sqrt (2 * Δ / μ), 0]) = Δ := by
  rw [signGDQuadratic2D_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * Δ / μ)]
  field_simp [hμ.ne']; ring

private lemma sqrt_cond_mul_sqrt_eight_eps {μ β Δ ε : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hΔ : 0 < Δ) (hε : 0 < ε) :
    (1 / 2 : ℝ) * (Real.sqrt (Δ / ε) - Real.sqrt 2) * Real.sqrt (β / μ) * Real.sqrt (8 * ε / β) =
      Real.sqrt (2 * Δ / μ) - Real.sqrt (4 * ε / μ) := by
  have h1 : Real.sqrt (β / μ) * Real.sqrt (8 * ε / β) = 2 * Real.sqrt (2 * ε / μ) := by
    rw [← Real.sqrt_mul (by positivity),
      show (β / μ) * (8 * ε / β) = 2 ^ 2 * (2 * ε / μ) by field_simp [hβ.ne', hμ.ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have h2 : Real.sqrt (Δ / ε) * Real.sqrt (2 * ε / μ) = Real.sqrt (2 * Δ / μ) := by
    rw [← Real.sqrt_mul (by positivity),
      show (Δ / ε) * (2 * ε / μ) = 2 * Δ / μ by field_simp [hε.ne', hμ.ne']]
  have h3 : Real.sqrt 2 * Real.sqrt (2 * ε / μ) = Real.sqrt (4 * ε / μ) := by
    rw [← Real.sqrt_mul zero_le_two, show 2 * (2 * ε / μ) = 4 * ε / μ by ring]
  calc (1 / 2 : ℝ) * (Real.sqrt (Δ / ε) - Real.sqrt 2) * Real.sqrt (β / μ) * Real.sqrt (8 * ε / β)
      = (1 / 2 : ℝ) * (Real.sqrt (Δ / ε) - Real.sqrt 2) *
          (Real.sqrt (β / μ) * Real.sqrt (8 * ε / β)) := by ring
    _ = Real.sqrt (Δ / ε) * Real.sqrt (2 * ε / μ) -
          Real.sqrt 2 * Real.sqrt (2 * ε / μ) := by rw [h1]; ring
    _ = Real.sqrt (2 * Δ / μ) - Real.sqrt (4 * ε / μ) := by rw [h2, h3]

/-- Predecessor-step lower bound for `SignGD` on `signGDQuadratic2D μ β`: when `1 ≤ T` and every
initialization in the `Δ`-sublevel set reaches loss at most `ε` at steps `T - 1` and `T`,
`(1 / 2) (√(Δ / ε) - √2) √(β / μ) ≤ T - 1`. -/
theorem signGD_lower_bound_pred {μ β Δ ε : ℝ} (hμ : 0 < μ) (hβ : 0 < β)
    (hΔ : 0 < Δ) (hε : 0 < ε) (η : ℝ) {T : ℕ} (hT : 1 ≤ T)
    (hconv : ∀ θ₀ : EuclideanSpace ℝ (Fin 2),
      signGDQuadratic2D μ β θ₀ ≤ Δ →
        signGDQuadratic2D μ β (signGDIterate η (signGDQuadratic2D μ β) θ₀ (T - 1)) ≤ ε ∧
        signGDQuadratic2D μ β (signGDIterate η (signGDQuadratic2D μ β) θ₀ T) ≤ ε) :
    (1 / 2 : ℝ) * (Real.sqrt (Δ / ε) - Real.sqrt 2) * Real.sqrt (β / μ) ≤ ((T - 1 : ℕ) : ℝ) := by
  rcases le_or_gt Δ (2 * ε) with hsmall | hlarge
  · have hsqrt : Real.sqrt (Δ / ε) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt ((div_le_iff₀ hε).mpr (by linarith))
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hsqrt))
      (Real.sqrt_nonneg _)).trans (Nat.cast_nonneg _)
  · let x₀ : ℝ := Real.sqrt (2 * Δ / μ)
    have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr (by positivity)
    let θ'₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, 0]
    have hθ'₀_loss : signGDQuadratic2D μ β θ'₀ = Δ := signGDQuadratic2D_axis0 hμ hΔ
    have hη : 0 < η := by
      by_contra hη_not_pos
      have hxT_ge :=
        signGDIterate_coord0_ge_of_eta_nonpos (β := β) hμ (not_lt.mp hη_not_pos) hx₀_pos T
      have hsq_ge := pow_le_pow_left₀ hx₀_pos.le hxT_ge 2
      have hlossT_le := (hconv θ'₀ hθ'₀_loss.le).2; rw [signGDQuadratic2D_def] at hlossT_le
      have hx₀_sq : (μ / 2) * x₀ ^ 2 = Δ := by
        dsimp [x₀]; rw [Real.sq_sqrt (by positivity)]; field_simp [hμ.ne']
      have ht1 : 0 ≤ (β / 2) * ((signGDIterate η (signGDQuadratic2D μ β) θ'₀ T).ofLp 1) ^ 2 := by
        positivity
      nlinarith
    obtain ⟨y₀, hy₀_pos, hy₀_le, hy₀_avoid⟩ :=
      exists_coord_avoiding_multiples (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Δ / β)) hη
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y₀]
    have hθ₀_loss : signGDQuadratic2D μ β θ₀ ≤ Δ := by
      rw [signGDQuadratic2D_def]; simp only [θ₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hy_sq : y₀ ^ 2 ≤ 2 * Δ / β :=
        (pow_le_pow_left₀ hy₀_pos.le hy₀_le 2).trans_eq (Real.sq_sqrt (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hy_sq (by positivity : 0 ≤ β / 2)
      have hrhs : (β / 2) * (2 * Δ / β) = Δ := by field_simp [hβ.ne']
      linarith
    set y : ℕ → ℝ := fun t ↦ (signGDIterate η (signGDQuadratic2D μ β) θ₀ t).ofLp 1
    have hy_ne_zero : y (T - 1) ≠ 0 := by
      simpa [y] using signGDIterate_coord1_avoid_multiples (μ := μ) hβ hy₀_avoid (T - 1) 0
    have hy_step_abs : |y T - y (T - 1)| = η := by
      have hsucc : y T = y (T - 1) - η * Real.sign (β * y (T - 1)) := by
        dsimp [y]
        rw [← Nat.sub_add_cancel hT, signGDIterate_succ, signGDStep_apply,
          gradient_signGDQuadratic2D]
        simp
      rw [hsucc]
      rcases real_sign_eq_one_or_neg_one (mul_ne_zero hβ.ne' hy_ne_zero) with hs | hs <;>
        [rw [hs]; rw [hs]] <;> simp [abs_of_pos hη]
    have hη_le_sum : η ≤ |y T| + |y (T - 1)| := by
      rw [← hy_step_abs, sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have hη_sq_le : η ^ 2 ≤ 2 * (y T ^ 2 + y (T - 1) ^ 2) := by
      have h1 := pow_le_pow_left₀ hη.le hη_le_sum 2
      nlinarith [sq_abs (y T), sq_abs (y (T - 1)), sq_nonneg (|y T| - |y (T - 1)|)]
    have hyT1_loss : (β / 2) * y (T - 1) ^ 2 ≤ ε := by
      have h := (hconv θ₀ hθ₀_loss).1; rw [signGDQuadratic2D_def] at h
      linarith [show 0 ≤ (μ / 2) *
        ((signGDIterate η (signGDQuadratic2D μ β) θ₀ (T - 1)).ofLp 0) ^ 2 by positivity]
    have hyT_loss : (β / 2) * y T ^ 2 ≤ ε := by
      have h := (hconv θ₀ hθ₀_loss).2; rw [signGDQuadratic2D_def] at h
      linarith [show 0 ≤ (μ / 2) *
        ((signGDIterate η (signGDQuadratic2D μ β) θ₀ T).ofLp 0) ^ 2 by positivity]
    have hη_le_sqrt : η ≤ Real.sqrt (8 * ε / β) :=
      Real.le_sqrt_of_sq_le ((le_div_iff₀ hβ).mpr (by nlinarith))
    set xT1 := (signGDIterate η (signGDQuadratic2D μ β) θ'₀ (T - 1)).ofLp 0
    have hxT1_le : xT1 ≤ Real.sqrt (4 * ε / μ) := by
      have h := (hconv θ'₀ hθ'₀_loss.le).1; rw [signGDQuadratic2D_def] at h
      have h0 : (μ / 2) * xT1 ^ 2 ≤ ε := by
        linarith [show 0 ≤ (β / 2) *
          ((signGDIterate η (signGDQuadratic2D μ β) θ'₀ (T - 1)).ofLp 1) ^ 2 by positivity]
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hμ).mpr (by linarith))
    have hx_move : x₀ - xT1 ≤ ((T - 1 : ℕ) : ℝ) * η := by
      simpa [θ'₀, xT1] using sub_signGDIterate_coord0_le (μ := μ) (β := β) hη.le θ'₀ (T - 1)
    have hcomb : x₀ - Real.sqrt (4 * ε / μ) ≤ ((T - 1 : ℕ) : ℝ) * Real.sqrt (8 * ε / β) :=
      (by linarith : x₀ - Real.sqrt (4 * ε / μ) ≤ ((T - 1 : ℕ) : ℝ) * η).trans
        (mul_le_mul_of_nonneg_left hη_le_sqrt (Nat.cast_nonneg _))
    refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.mpr (by positivity : 0 < 8 * ε / β))
    rwa [sqrt_cond_mul_sqrt_eight_eps hμ hβ hΔ hε]

/-- Condition-number lower bound for `SignGD` on `signGDQuadratic2D μ β`: for any `μ, β, Δ, ε > 0`,
learning rate `η`, and horizon `T`, if `SignGD` reaches loss at most `ε` at steps `T - 1` and `T`
from every initialization with `L_{μ,β}(θ₀) ≤ Δ`, then
`(1 / 2) (√(Δ / ε) - √2) √(β / μ) ≤ T`. -/
theorem signGD_lower_bound {μ β Δ ε : ℝ} (hμ : 0 < μ) (hβ : 0 < β)
    (hΔ : 0 < Δ) (hε : 0 < ε) (η : ℝ) (T : ℕ)
    (hconv : ∀ θ₀ : EuclideanSpace ℝ (Fin 2),
      signGDQuadratic2D μ β θ₀ ≤ Δ →
        signGDQuadratic2D μ β (signGDIterate η (signGDQuadratic2D μ β) θ₀ (T - 1)) ≤ ε ∧
        signGDQuadratic2D μ β (signGDIterate η (signGDQuadratic2D μ β) θ₀ T) ≤ ε) :
    (1 / 2 : ℝ) * (Real.sqrt (Δ / ε) - Real.sqrt 2) * Real.sqrt (β / μ) ≤ (T : ℝ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rcases le_or_gt Δ (2 * ε) with hsmall | hlarge
    · have hsqrt : Real.sqrt (Δ / ε) ≤ Real.sqrt 2 :=
        Real.sqrt_le_sqrt ((div_le_iff₀ hε).mpr (by linarith))
      simpa using mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hsqrt)) (Real.sqrt_nonneg _)
    · have hθ'₀_loss := signGDQuadratic2D_axis0 (β := β) hμ hΔ
      have h0 := (hconv _ hθ'₀_loss.le).2
      rw [signGDIterate_zero, hθ'₀_loss] at h0; linarith
  · exact (signGD_lower_bound_pred hμ hβ hΔ hε η hT hconv).trans
      (Nat.cast_le.mpr (Nat.sub_le T 1))

end SignGDLowerBound

/-! ### Intended-Domain Non-Vacuity and Heterogeneous-Curvature Convex Witnesses -/

section HeterogeneousWitnesses

/-- Whenever `0 < μ ≤ β` and `0 < R`, the two-dimensional quadratic objective
`signGDQuadratic2D μ β` jointly satisfies `HasSophiaMinPD` (at `θ* = 0` with minimum eigenvalue `μ`)
and `HasHessianMultLipschitz` (for arbitrary radius `R > 0`). -/
theorem signGDQuadratic2D_sophia_assumptions {μ β R : ℝ} (hμ : 0 < μ) (hμβ : μ ≤ β) (hR : 0 < R) :
    HasSophiaMinPD (signGDQuadratic2D μ β) 0 μ ∧
      HasHessianMultLipschitz (signGDQuadratic2D μ β) R := by
  have hβ : 0 < β := lt_of_lt_of_le hμ hμβ
  rw [show signGDQuadratic2D μ β =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ (μ / 2) * (z.ofLp 0) ^ 2 + (β / 2) * (z.ofLp 1) ^ 2
    from funext (signGDQuadratic2D_def μ β)]
  refine ⟨hasSophiaMinPD_sep2D (hasDerivAt_half_quad μ) (hasDerivAt_linear_mul μ) continuous_const
      (hasDerivAt_half_quad β) (hasDerivAt_linear_mul β) continuous_const
      (by ring) (by ring) (fun _ ↦ hμ) (fun _ ↦ hβ) hμβ,
    hasHessianMultLipschitz_sep2D (hasDerivAt_half_quad μ) (hasDerivAt_linear_mul μ)
      (hasDerivAt_half_quad β) (hasDerivAt_linear_mul β) hR (fun _ ↦ hμ) (fun _ ↦ hβ)
      (fun _ _ _ ↦ by rw [div_self hμ.ne']; norm_num)
      (fun _ _ _ ↦ by rw [div_self hβ.ne']; norm_num)⟩

/-- Separable non-quadratic strictly convex loss on `ℝ²`:
`L_β(θ) = 9 log(cosh(θ₀ / 3)) + (β / 2) θ₁²`, combining non-constant `sech²` curvature along
coordinate `0` with curvature `β` along coordinate `1`. -/
def heterogeneousToyLoss (β : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  9 * Real.log (Real.cosh (θ.ofLp 0 / 3)) + (β / 2) * (θ.ofLp 1) ^ 2

/-- Definitional unfolding of `heterogeneousToyLoss`. -/
theorem heterogeneousToyLoss_def (β : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    heterogeneousToyLoss β θ =
      9 * Real.log (Real.cosh (θ.ofLp 0 / 3)) + (β / 2) * (θ.ofLp 1) ^ 2 := by rfl

@[simp]
theorem heterogeneousToyLoss_zero (β : ℝ) : heterogeneousToyLoss β 0 = 0 := by
  simp [heterogeneousToyLoss_def]

private def φLogCosh (x : ℝ) : ℝ := 9 * Real.log (Real.cosh (x / 3))
private def φLogCosh' (x : ℝ) : ℝ := 3 * Real.sinh (x / 3) / Real.cosh (x / 3)
private def φLogCosh'' (x : ℝ) : ℝ := (Real.cosh (x / 3))⁻¹ ^ 2

private lemma hasDerivAt_φLogCosh (x : ℝ) : HasDerivAt φLogCosh (φLogCosh' x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 3) (1 / 3) x := by
    simpa using (hasDerivAt_id x).div_const (3 : ℝ)
  have heq : (9 : ℝ) * ((Real.sinh (x / 3) * (1 / 3)) / Real.cosh (x / 3)) = φLogCosh' x := by
    dsimp only [φLogCosh']; ring
  exact heq ▸ (h1.cosh.log (Real.cosh_pos _).ne').const_mul (9 : ℝ)

private lemma hasDerivAt_φLogCosh' (x : ℝ) : HasDerivAt φLogCosh' (φLogCosh'' x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 3) (1 / 3) x := by
    simpa using (hasDerivAt_id x).div_const (3 : ℝ)
  have hd := (h1.sinh.div h1.cosh (Real.cosh_pos _).ne').const_mul (3 : ℝ)
  have hfn : (fun t : ℝ ↦ 3 * (Real.sinh (t / 3) / Real.cosh (t / 3))) = φLogCosh' := by
    ext t; dsimp only [φLogCosh']; ring
  have hder : 3 * (((Real.cosh (x / 3) * (1 / 3)) * Real.cosh (x / 3) -
      Real.sinh (x / 3) * (Real.sinh (x / 3) * (1 / 3))) / Real.cosh (x / 3) ^ 2) =
      φLogCosh'' x := by
    have hcs := Real.cosh_sq_sub_sinh_sq (x / 3)
    dsimp only [φLogCosh'']; field_simp [(Real.cosh_pos _).ne']; linarith
  exact hfn ▸ hder ▸ hd

private lemma continuous_φLogCosh'' : Continuous φLogCosh'' :=
  ((Real.continuous_cosh.comp (continuous_id.div_const 3)).inv₀
    fun _ ↦ (Real.cosh_pos _).ne').pow 2

private lemma cosh_div_cosh_le_exp_abs (u v : ℝ) :
    Real.cosh u / Real.cosh v ≤ Real.exp |u - v| := by
  rw [div_le_iff₀ (Real.cosh_pos v), Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp u ≤ Real.exp |u - v| * Real.exp v := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self (u - v)])
  have h2 : Real.exp (-u) ≤ Real.exp |u - v| * Real.exp (-v) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [abs_sub_comm u v, le_abs_self (v - u)])
  linarith

private lemma exp_two_thirds_lt_two : Real.exp ((2 : ℝ) / 3) < 2 := by
  have hpow : (Real.exp ((2 : ℝ) / 3)) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = 2 by norm_num,
      show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 3 ≠ 0)).mp hpow

/-- Exact Hessian matrix of `heterogeneousToyLoss β`:
`∇² L_β(θ) = diag((cosh(θ₀ / 3))⁻¹², β)`. -/
theorem hessianMat_heterogeneousToyLoss (β : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMat (heterogeneousToyLoss β) θ =
      Matrix.diagonal ![(Real.cosh (θ.ofLp 0 / 3))⁻¹ ^ 2, β] := by
  rw [show heterogeneousToyLoss β =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ φLogCosh (z.ofLp 0) + (β / 2) * (z.ofLp 1) ^ 2
    from funext (heterogeneousToyLoss_def β)]
  exact hessianMat_sep2D hasDerivAt_φLogCosh hasDerivAt_φLogCosh'
    (hasDerivAt_half_quad β) (hasDerivAt_linear_mul β) θ

/-- Non-constancy of the Hessian of `heterogeneousToyLoss β`, confirming that `heterogeneousToyLoss`
is genuinely non-quadratic for every `β : ℝ`. -/
theorem hessianMat_heterogeneousToyLoss_nonconstant (β : ℝ) :
    Optimization.hessianMat (heterogeneousToyLoss β) (WithLp.toLp 2 ![3, 0]) ≠
      Optimization.hessianMat (heterogeneousToyLoss β) 0 := by
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  rw [hessianMat_heterogeneousToyLoss, hessianMat_heterogeneousToyLoss] at h00
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, PiLp.zero_apply, zero_div,
    Real.cosh_zero, inv_one, one_pow] at h00
  rw [show (3 : ℝ) / 3 = 1 by norm_num] at h00
  have hcosh_gt : 1 < Real.cosh 1 := by
    rw [Real.cosh_eq, Real.exp_neg]; have hpos := Real.exp_pos 1
    have hdiff : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_pos (by linarith [Real.exp_one_gt_two])
    exact (lt_div_iff₀ two_pos).mpr (by field_simp [hpos.ne']; linarith)
  linarith [pow_lt_pow_left₀ (inv_lt_one_of_one_lt₀ hcosh_gt)
    (inv_nonneg.mpr (Real.cosh_pos 1).le) (by norm_num : 2 ≠ 0)]

/-- Intended-domain joint non-vacuity witness on `ℝ²`: for every condition-number parameter
`β ≥ 1` and every initial point `θ₀`, the non-quadratic objective `heterogeneousToyLoss β`
simultaneously satisfies `HasSophiaMinPD` (with `θ* = 0`, `μ = 1`), `HasHessianMultLipschitz`
(with `R = 1`), and `IsSophiaConvexTrajectory` (with `η = 1 / 2`, `ρ = 1 / (2 √2)`). -/
theorem heterogeneous_logCosh_quadratic_witness {β : ℝ} (hβ : 1 ≤ β)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    HasSophiaMinPD (heterogeneousToyLoss β) 0 1 ∧
      HasHessianMultLipschitz (heterogeneousToyLoss β) 1 ∧
      IsSophiaConvexTrajectory (heterogeneousToyLoss β) (1 / 2) (1 / (2 * Real.sqrt 2))
        (canonicalSophiaTrajectory (heterogeneousToyLoss β)
          (1 / 2) (1 / (2 * Real.sqrt 2)) θ₀) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le one_pos hβ
  have hL_eq : heterogeneousToyLoss β =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ φLogCosh (z.ofLp 0) + (β / 2) * (z.ofLp 1) ^ 2 :=
    funext (heterogeneousToyLoss_def β)
  have hφ''_pos : ∀ x : ℝ, 0 < φLogCosh'' x :=
    fun x ↦ sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _))
  have hφ''0 : φLogCosh'' 0 = 1 := by simp [φLogCosh'']
  have hminPD : HasSophiaMinPD (heterogeneousToyLoss β) 0 1 := by
    rw [hL_eq, ← hφ''0]
    exact hasSophiaMinPD_sep2D hasDerivAt_φLogCosh hasDerivAt_φLogCosh' continuous_φLogCosh''
      (hasDerivAt_half_quad β) (hasDerivAt_linear_mul β) continuous_const
      (by norm_num [φLogCosh']) (by ring) hφ''_pos (fun _ ↦ hβ_pos) (by rwa [hφ''0])
  have hmultLip : HasHessianMultLipschitz (heterogeneousToyLoss β) 1 := by
    rw [hL_eq]
    refine hasHessianMultLipschitz_sep2D hasDerivAt_φLogCosh hasDerivAt_φLogCosh'
      (hasDerivAt_half_quad β) (hasDerivAt_linear_mul β) one_pos hφ''_pos (fun _ ↦ hβ_pos)
      (fun x x' hxx' ↦ ?_) (fun _ _ _ ↦ by rw [div_self hβ_pos.ne']; norm_num)
    have hdiv : φLogCosh'' x / φLogCosh'' x' = (Real.cosh (x' / 3) / Real.cosh (x / 3)) ^ 2 := by
      simp only [φLogCosh'']; field_simp [(Real.cosh_pos _).ne']
    have hsq := pow_le_pow_left₀ (div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le)
      (cosh_div_cosh_le_exp_abs (x' / 3) (x / 3)) 2
    have hexp_bound : (Real.exp |x' / 3 - x / 3|) ^ 2 ≤ Real.exp ((2 : ℝ) / 3) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have habs : |x' - x| ≤ 1 := by simpa [abs_sub_comm] using hxx'
      rw [show x' / 3 - x / 3 = (x' - x) / 3 by ring, abs_div]; norm_num; linarith
    exact hdiv ▸ le_trans hsq (le_trans hexp_bound exp_two_thirds_lt_two.le)
  exact ⟨hminPD, hmultLip,
    isSophiaConvexTrajectory_canonical hminPD.contDiff (1 / 2) (1 / (2 * Real.sqrt 2)) θ₀⟩

end HeterogeneousWitnesses

end Papers.arxiv_2305_14342
