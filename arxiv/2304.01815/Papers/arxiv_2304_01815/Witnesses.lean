module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Dimitra Panagou,
   "Consolidated Control Barrier Functions: Synthesis and Online Verification via Adaptation
   under Input Constraints", arXiv:2304.01815, https://arxiv.org/abs/2304.01815. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01815.Defs
public import Papers.arxiv_2304_01815.InteriorPoint
public import Papers.arxiv_2304_01815.ControlBarrier
public import Papers.arxiv_2304_01815.AdaptationControl

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Joint Non-Vacuity Witnesses and 1D Potential-Well Analysis (`arXiv:2304.01815`)

Concrete non-degenerate joint non-vacuity witnesses (`witness_lemma1`, `witness_theorem1`,
`witness_safe_adaptation_and_control`) and the Section 5.1 potential-well escape analysis
(`witness_1d_potential_well`) for Black and Panagou (`arXiv:2304.01815`), under standard Lean
axioms.
-/

public section

open Filter Matrix PaperLib.Optimization.FirstOrder Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2304_01815

/-! ## 1. Separable 2D Calculus and Log-Barrier Helpers -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private lemma norm_sq_fin2 (v : E2) : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, sq]
private lemma inner_fin2 (u v : E2) : ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]
private lemma isMatrixLowerBound_one {p : ℕ} :
    IsMatrixLowerBound (1 : Matrix (Fin p) (Fin p) ℝ) 1 :=
  isMatrixLowerBound_iff.mpr fun _ ↦ by simp
private lemma matMulVec_hessOf_eq {p : ℕ} (Ψ : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (t : ℝ) (y v : EuclideanSpace ℝ (Fin p)) :
    matMulVec (hessOf Ψ t y) v = fderiv ℝ (fun z ↦ gradient (Ψ t) z) y v := by
  rw [show hessOf Ψ t y = Matrix.of fun i j ↦
      (fderiv ℝ (fun z ↦ gradient (Ψ t) z) y (EuclideanSpace.single j 1)).ofLp i by
    ext i j; simp [hessOf_apply], matMulVec_of_fderiv_eq]
private lemma hasGradientAt_fun_add {p : ℕ} {f g : EuclideanSpace ℝ (Fin p) → ℝ}
    {u v x : EuclideanSpace ℝ (Fin p)} (hf : HasGradientAt f u x) (hg : HasGradientAt g v x) :
    HasGradientAt (fun z ↦ f z + g z) (u + v) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL] at hf hg ⊢; have h := hf.fun_add hg
  rwa [show innerSL ℝ u + innerSL ℝ v = innerSL ℝ (u + v) by ext; simp] at h
private lemma hasGradientAt_sep2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ : ℝ} {y : E2}
    (h₀ : HasDerivAt f₀ d₀ (y.ofLp 0)) (h₁ : HasDerivAt f₁ d₁ (y.ofLp 1)) :
    HasGradientAt (fun z : E2 ↦ f₀ (z.ofLp 0) + f₁ (z.ofLp 1)) (WithLp.toLp 2 ![d₀, d₁]) y := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let p₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf := (h₀.comp_hasFDerivAt y p₀.hasFDerivAt).fun_add (h₁.comp_hasFDerivAt y p₁.hasFDerivAt)
  rwa [show d₀ • p₀ + d₁ • p₁ = innerSL ℝ (WithLp.toLp 2 ![d₀, d₁]) by
    ext; simp [p₀, p₁, inner_fin2]] at hf
private lemma tangent_le_of_deriv2_nonneg {I : Set ℝ} (hI : Convex ℝ I) {f f' f'' : ℝ → ℝ}
    (hf' : ∀ r ∈ I, HasDerivAt f (f' r) r) (hf'' : ∀ r ∈ I, HasDerivAt f' (f'' r) r)
    (hnn : ∀ r ∈ I, 0 ≤ f'' r) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    f x + f' x * (y - x) ≤ f y := by
  simpa [mul_comm] using (strongConvexOn_iff_tangent_le_of_hasGradientAt hI
    (fun r hr ↦ (hf' r hr).hasGradientAt')).mp
    (strongConvexOn_of_deriv2_ge hI hf' hf'' hnn) x hx y hy
private def IsConvexLogBarrier (S : Set E2) (b : E2 → ℝ) (g : E2 → E2) : Prop :=
  (∀ w ∈ S, HasGradientAt (fun z ↦ -Real.log (-b z)) (g w) w) ∧
  (∀ x ∈ S, ∀ y ∈ S, -Real.log (-b x) + ⟪g x, y - x⟫_ℝ ≤ -Real.log (-b y)) ∧
  (∀ w ∈ S, ∃ L : E2 →L[ℝ] E2, HasFDerivAt g L w ∧ ∀ v : E2, 0 ≤ ⟪v, L v⟫_ℝ)
private lemma isConvexLogBarrier_sep2 {I₀ I₁ : Set ℝ} {S : Set E2} (hI₀ : Convex ℝ I₀)
    (hI₁ : Convex ℝ I₁) (hS : ∀ w ∈ S, w.ofLp 0 ∈ I₀ ∧ w.ofLp 1 ∈ I₁) {c₀ : ℝ}
    {b₀ b₀' b₀'' b₁ b₁' b₁'' : ℝ → ℝ} (hb₀' : ∀ r ∈ I₀, HasDerivAt b₀ (b₀' r) r)
    (hb₀'' : ∀ r ∈ I₀, HasDerivAt b₀' (b₀'' r) r) (hb₀_nn : ∀ r ∈ I₀, 0 ≤ b₀'' r)
    (hb₁' : ∀ r ∈ I₁, HasDerivAt b₁ (b₁' r) r) (hb₁'' : ∀ r ∈ I₁, HasDerivAt b₁' (b₁'' r) r)
    (hb₁_nn : ∀ r ∈ I₁, 0 ≤ b₁'' r) (hneg : ∀ w ∈ S, c₀ + b₀ (w.ofLp 0) + b₁ (w.ofLp 1) < 0) :
    IsConvexLogBarrier S (fun w ↦ c₀ + b₀ (w.ofLp 0) + b₁ (w.ofLp 1))
      (fun w ↦ (-(c₀ + b₀ (w.ofLp 0) + b₁ (w.ofLp 1)))⁻¹ •
        WithLp.toLp 2 ![b₀' (w.ofLp 0), b₁' (w.ofLp 1)]) := by
  let b : E2 → ℝ := fun w ↦ c₀ + b₀ (w.ofLp 0) + b₁ (w.ofLp 1)
  let gb : E2 → E2 := fun w ↦ WithLp.toLp 2 ![b₀' (w.ofLp 0), b₁' (w.ofLp 1)]
  let g : E2 → E2 := fun w ↦ (-b w)⁻¹ • gb w
  have hb_grad : ∀ w ∈ S, HasGradientAt b (gb w) w := fun w hw ↦ by
    simpa [b, gb] using hasGradientAt_sep2 ((hb₀' _ (hS w hw).1).const_add c₀) (hb₁' _ (hS w hw).2)
  refine ⟨fun w hw ↦ ?_, fun x hx y hy ↦ ?_, fun w hw ↦ ?_⟩
  · have hpos : 0 < -b w := neg_pos.mpr (hneg w hw)
    have hlog := ((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt w
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hb_grad w hw)).fun_neg).fun_neg
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    rwa [show -((-b w)⁻¹ • -(innerSL ℝ (gb w))) = innerSL ℝ (g w) by ext; simp [g]] at hlog
  · have hpx : 0 < -b x := neg_pos.mpr (hneg x hx); have hpy : 0 < -b y := neg_pos.mpr (hneg y hy)
    have hb_tan : b x + ⟪gb x, y - x⟫_ℝ ≤ b y := by
      simp only [b, gb, inner_fin2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [tangent_le_of_deriv2_nonneg hI₀ hb₀' hb₀'' hb₀_nn (hS x hx).1 (hS y hy).1,
        tangent_le_of_deriv2_nonneg hI₁ hb₁' hb₁'' hb₁_nn (hS x hx).2 (hS y hy).2]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpy hpx)
    rw [Real.log_div hpy.ne' hpx.ne'] at hlog
    have hdiv : (-b y) / (-b x) - 1 ≤ -((-b x)⁻¹ * ⟪gb x, y - x⟫_ℝ) := by
      have hbx : b x ≠ 0 := neg_ne_zero.mp hpx.ne'
      rw [show (-b y) / (-b x) - 1 = (-b x)⁻¹ * (b x - b y) by field_simp [hbx]; ring, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpx.le)
    rw [show ⟪g x, y - x⟫_ℝ = (-b x)⁻¹ * ⟪gb x, y - x⟫_ℝ by simp [g, inner_smul_left]]; linarith
  · have hpos : 0 < -b w := neg_pos.mpr (hneg w hw)
    have hinv : HasFDerivAt (fun z ↦ (-b z)⁻¹) (((-b w) ^ 2)⁻¹ • innerSL ℝ (gb w)) w := by
      have h1 := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt w
        (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hb_grad w hw)).fun_neg
      rwa [smul_neg, neg_smul, neg_neg] at h1
    let p₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let e₀ : E2 := EuclideanSpace.single 0 1
    let p₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1; let e₁ : E2 := EuclideanSpace.single 1 1
    let D := (b₀'' (w.ofLp 0) • p₀).smulRight e₀ + (b₁'' (w.ofLp 1) • p₁).smulRight e₁
    have hgb : HasFDerivAt gb D w := by
      have h := (((hb₀'' _ (hS w hw).1).comp_hasFDerivAt w p₀.hasFDerivAt).smul_const e₀).fun_add
        (((hb₁'' _ (hS w hw).2).comp_hasFDerivAt w p₁.hasFDerivAt).smul_const e₁)
      rwa [show (fun i : E2 ↦ (b₀' ∘ ⇑p₀) i • e₀ + (b₁' ∘ ⇑p₁) i • e₁) = gb by
        funext z; ext i; fin_cases i <;> simp [gb, e₀, e₁, p₀, p₁]] at h
    refine ⟨_, hinv.smul hgb, fun v ↦ ?_⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_right, inner_smul_right, smul_eq_mul]
    have ht1 : 0 ≤ ((-b w) ^ 2)⁻¹ * ⟪gb w, v⟫_ℝ * ⟪v, gb w⟫_ℝ := by
      rw [real_inner_comm v (gb w), mul_assoc]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (mul_self_nonneg _)
    have ht2 : 0 ≤ (-b w)⁻¹ * ⟪v, D v⟫_ℝ := mul_nonneg (inv_nonneg.mpr hpos.le) (by
      rw [show ⟪v, D v⟫_ℝ = b₀'' (w.ofLp 0) * (v.ofLp 0) ^ 2 + b₁'' (w.ofLp 1) * (v.ofLp 1) ^ 2 by
        simp only [D, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
          inner_add_right, inner_smul_right, e₀, e₁, p₀, p₁, EuclideanSpace.inner_single_right]
        simp [sq]; ring]
      nlinarith [hb₀_nn _ (hS w hw).1, hb₁_nn _ (hS w hw).2, sq_nonneg (v.ofLp 0),
        sq_nonneg (v.ofLp 1)])
    change 0 ≤ (-b w)⁻¹ * ⟪v, D v⟫_ℝ + ((-b w) ^ 2)⁻¹ * ⟪gb w, v⟫_ℝ * ⟪v, gb w⟫_ℝ; linarith
private lemma isConvexLogBarrier_linear {S : Set E2} {b : E2 → ℝ} (c₀ a₀ a₁ : ℝ)
    (hb : ∀ w, b w = c₀ + a₀ * w.ofLp 0 + a₁ * w.ofLp 1) (hneg : ∀ w ∈ S, b w < 0) :
    IsConvexLogBarrier S b (fun w ↦ (-b w)⁻¹ • WithLp.toLp 2 ![a₀, a₁]) := by
  have hb_eq : b = fun w ↦ c₀ + a₀ * w.ofLp 0 + a₁ * w.ofLp 1 := funext hb; subst hb_eq
  exact isConvexLogBarrier_sep2 (b₀ := fun r ↦ a₀ * r) (b₀' := fun _ ↦ a₀) (b₀'' := fun _ ↦ 0)
    (b₁ := fun r ↦ a₁ * r) (b₁' := fun _ ↦ a₁) (b₁'' := fun _ ↦ 0) convex_univ convex_univ
    (fun _ _ ↦ ⟨trivial, trivial⟩) (fun r _ ↦ by convert (hasDerivAt_id' r).const_mul a₀; ring)
    (fun r _ ↦ hasDerivAt_const r a₀) (fun _ _ ↦ le_rfl)
    (fun r _ ↦ by convert (hasDerivAt_id' r).const_mul a₁; ring)
    (fun r _ ↦ hasDerivAt_const r a₁) (fun _ _ ↦ le_rfl) hneg
private lemma quad_plus_barriers_calculus {k : ℕ} {S : Set E2} (hopen : IsOpen S)
    (hconv : Convex ℝ S) {μ : ℝ} {w₀ v₀ : E2} {b : Fin k → E2 → ℝ} {gBar : Fin k → E2 → E2}
    (hb : ∀ j, IsConvexLogBarrier S (b j) (gBar j)) :
    let Φ : E2 → ℝ := fun w ↦ (μ / 2) * ‖w - w₀‖ ^ 2 + ⟪v₀, w⟫_ℝ + ∑ j, (-Real.log (-b j w))
    let gΦ : E2 → E2 := fun w ↦ μ • (w - w₀) + v₀ + ∑ j, gBar j w
    StrongConvexOn S μ Φ ∧ (∀ w ∈ S, HasGradientAt Φ (gΦ w) w) ∧ (∀ w ∈ S, gradient Φ w = gΦ w) ∧
    (∀ t : ℝ, ∀ w ∈ S, IsMatrixLowerBound (hessOf (fun _ ↦ Φ) t w) μ) := by
  dsimp only
  let Φ : E2 → ℝ := fun w ↦ (μ / 2) * ‖w - w₀‖ ^ 2 + ⟪v₀, w⟫_ℝ + ∑ j, (-Real.log (-b j w))
  let gΦ : E2 → E2 := fun w ↦ μ • (w - w₀) + v₀ + ∑ j, gBar j w
  have hΦ_grad : ∀ w ∈ S, HasGradientAt Φ (gΦ w) w := fun w hw ↦ by
    have hd (r c : ℝ) : HasDerivAt (fun x : ℝ ↦ (μ / 2) * (x - c) ^ 2) (μ * (r - c)) r := by
      convert (((hasDerivAt_id' r).sub_const c).fun_pow 2).const_mul (μ / 2) using 1; ring
    have hsep := hasGradientAt_sep2 (hd (w.ofLp 0) (w₀.ofLp 0)) (hd (w.ofLp 1) (w₀.ofLp 1))
    rw [show (fun z : E2 ↦ (μ / 2) * (z.ofLp 0 - w₀.ofLp 0) ^ 2 +
        (μ / 2) * (z.ofLp 1 - w₀.ofLp 1) ^ 2) = fun z ↦ (μ / 2) * ‖z - w₀‖ ^ 2 by
          funext z; rw [norm_sq_fin2]; simp; ring,
      show WithLp.toLp 2 ![μ * (w.ofLp 0 - w₀.ofLp 0), μ * (w.ofLp 1 - w₀.ofLp 1)] = μ • (w - w₀) by
        ext i; fin_cases i <;> simp] at hsep
    refine hasGradientAt_fun_add (hasGradientAt_fun_add hsep
      (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (innerSL ℝ v₀).hasFDerivAt))
      (hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_)
    have hfd := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mp ((hb j).1 w hw)
    rwa [show ∑ j : Fin k, innerSL ℝ (gBar j w) = innerSL ℝ (∑ j : Fin k, gBar j w) by
      ext; simp] at hfd
  refine ⟨(strongConvexOn_iff_tangent_le_of_hasGradientAt hconv hΦ_grad).mpr fun x hx y hy ↦ ?_,
    hΦ_grad, fun w hw ↦ (hΦ_grad w hw).gradient, fun t w hw ↦ ?_⟩
  · have hq : ((μ / 2) * ‖x - w₀‖ ^ 2 + ⟪v₀, x⟫_ℝ) + (⟪μ • (x - w₀), y - x⟫_ℝ + ⟪v₀, y - x⟫_ℝ) +
        (μ / 2) * ‖y - x‖ ^ 2 = (μ / 2) * ‖y - w₀‖ ^ 2 + ⟪v₀, y⟫_ℝ := by
      rw [show ‖y - w₀‖ ^ 2 = ‖x - w₀‖ ^ 2 + 2 * ⟪x - w₀, y - x⟫_ℝ + ‖y - x‖ ^ 2 by
        rw [show y - w₀ = (x - w₀) + (y - x) by abel, norm_add_sq_real],
        inner_smul_left, inner_sub_right v₀]; simp only [conj_trivial]; ring
    have hs : ∑ j : Fin k, (-Real.log (-b j x)) + ⟪∑ j : Fin k, gBar j x, y - x⟫_ℝ ≤
        ∑ j : Fin k, (-Real.log (-b j y)) := by
      rw [sum_inner, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ (hb j).2.1 x hx y hy
    simp only [Φ, gΦ, inner_add_left] at hs ⊢; linarith
  · have hev : (fun z ↦ gradient Φ z) =ᶠ[𝓝 w] gΦ := by
      filter_upwards [hopen.mem_nhds hw] with z hz; exact (hΦ_grad z hz).gradient
    choose L hL_fd hL_nn using fun j : Fin k ↦ (hb j).2.2 w hw
    have hgΦ_fd : HasFDerivAt gΦ (μ • ContinuousLinearMap.id ℝ _ + ∑ j : Fin k, L j) w :=
      ((((hasFDerivAt_id w).sub_const w₀).const_smul μ).add_const v₀).fun_add
        (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hL_fd j)
    rw [isMatrixLowerBound_iff]; intro v; rw [matMulVec_hessOf_eq, hev.fderiv_eq, hgΦ_fd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum,
      Finset.sum_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_sum]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hL_nn j v]

/-! ## 2. Joint Non-Vacuity Witness for Lemma 1 -/

/-- Joint non-vacuity witness for `feasible_optimization_solution` on `{y ∈ ℝ² | -1 < y₀ < 1}` with
`J(t, y) = ‖y‖²`, `s = 1`, `a = 2`, `P = I`, and stationary trajectory `z(t) = yHat(t) = 0`. -/
theorem witness_lemma1 :
    let J : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ ‖y‖ ^ 2
    let c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i _ y ↦ if i = 0 then -y.ofLp 0 - 1 else y.ofLp 0 - 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let yHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    SatisfiesBarrierStrongConvex J c 1 2 ∧ IsMatrixLowerBound P 1 ∧
    ∀ t ≥ (0 : ℝ), z t ∈ strictFeasibleSet c t ∧ z t ∈ feasibleSet c t ∧
      ‖z t - yHat t‖ ≤ (1 / 2) * ‖gradOf (logBarrierObj J c 1) 0 (z 0)‖ * Real.exp (-1 * t) := by
  dsimp only
  let J : ℝ → E2 → ℝ := fun _ y ↦ ‖y‖ ^ 2; let S : Set E2 := {y | y.ofLp 0 ∈ Ioo (-1 : ℝ) 1}
  let c : Fin 2 → ℝ → E2 → ℝ := fun i _ y ↦ if i = 0 then -y.ofLp 0 - 1 else y.ofLp 0 - 1
  let Ψ := logBarrierObj J c 1; let gBar : Fin 2 → E2 → E2 :=
    fun i y ↦ (-c i 0 y)⁻¹ • WithLp.toLp 2 ![if i = 0 then (-1 : ℝ) else 1, 0]
  have hsf : ∀ t, strictFeasibleSet c t = S := fun t ↦ by
    ext y; simp only [mem_strictFeasibleSet_iff, S, mem_ofPred_eq, mem_Ioo, c]
    exact ⟨fun h ↦ ⟨by have h0 := h 0; simp at h0; linarith, by simpa using h 1⟩,
      fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> simp <;> linarith⟩
  have hconv : Convex ℝ S :=
    (convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  have hb : ∀ j : Fin 2, IsConvexLogBarrier S (c j 0) (gBar j) := fun j ↦ by
    fin_cases j <;>
      [exact isConvexLogBarrier_linear (-1) (-1) 0 (fun _ ↦ by simp [c]; ring)
        (fun _ h ↦ by simp [c]; linarith [h.1]);
       exact isConvexLogBarrier_linear (-1) 1 0 (fun _ ↦ by simp [c]; ring)
        (fun _ h ↦ by simp [c]; linarith [h.2])]
  have hcalc := quad_plus_barriers_calculus (S := S)
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous)
    hconv (μ := 2) (w₀ := 0) (v₀ := 0) hb
  have hΨ_eq : ∀ t, Ψ t = fun y ↦ (2 / 2 : ℝ) * ‖y - 0‖ ^ 2 + ⟪(0 : E2), y⟫_ℝ +
      ∑ j : Fin 2, (-Real.log (-c j 0 y)) := fun t ↦ funext fun y ↦ by
    simp only [Ψ, logBarrierObj_apply, J, c, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, div_one, one_mul, sub_zero, inner_zero_left]; ring
  have h0S : (0 : E2) ∈ S := by simp [S]
  have hgrad0 : ∀ t, gradOf Ψ t 0 = 0 := fun t ↦ by
    rw [gradOf_def, hΨ_eq t, hcalc.2.2.1 0 h0S]
    ext i; fin_cases i <;> simp [gBar, c, Fin.sum_univ_two]
  have hmix0 : ∀ t, mixedGradT Ψ t 0 = 0 := fun t ↦ by
    rw [mixedGradT_def, show (fun τ ↦ gradient (Ψ τ) 0) = fun _ ↦ 0 from
      funext fun τ ↦ by simpa [gradOf_def] using hgrad0 τ, deriv_const]
  have h_sc : ∀ t ≥ (0 : ℝ), StrongConvexOn (strictFeasibleSet c t) 2 (Ψ t) :=
    fun t _ ↦ by rw [hsf t, hΨ_eq t]; exact hcalc.1
  have h_grad : ∀ t ≥ (0 : ℝ), ∀ y ∈ strictFeasibleSet c t, HasGradientAt (Ψ t) (gradOf Ψ t y) y :=
    fun t _ y hy ↦ by
      rw [gradOf_def, hΨ_eq t, hcalc.2.2.1 y (hsf t ▸ hy)]; exact hcalc.2.1 y (hsf t ▸ hy)
  have h_hess : ∀ t ≥ (0 : ℝ), ∀ y ∈ strictFeasibleSet c t, IsMatrixLowerBound (hessOf Ψ t y) 2 :=
    fun t _ y hy ↦ by rw [funext hΨ_eq]; exact hcalc.2.2.2 t y (hsf t ▸ hy)
  exact ⟨satisfiesBarrierStrongConvex_iff.mpr ⟨by norm_num, by norm_num, h_hess⟩,
    isMatrixLowerBound_one,
    feasible_optimization_solution (P := 1) (s := 1) (a := 2) (b := 1) (by norm_num) (by norm_num)
      (by norm_num) isMatrixLowerBound_one (continuous_snd.norm.pow 2).continuousOn (fun i ↦ by
        have hc := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_snd (X := ℝ))
        fin_cases i <;> [exact (hc.neg.sub continuous_const).continuousOn;
          exact (hc.sub continuous_const).continuousOn])
      h_sc h_grad h_hess continuousOn_const (hsf 0 ▸ h0S) (fun t ht ↦ ⟨hsf t ▸ h0S, fun y hy ↦ by
        have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt (hsf t ▸ hconv)
          (h_grad t ht)).mp (h_sc t ht) 0 (hsf t ▸ h0S) y hy
        rw [hgrad0 t, inner_zero_left] at htan; change Ψ t 0 ≤ Ψ t y
        nlinarith [sq_nonneg ‖y - 0‖]⟩)
      (fun t _ _ ↦ by
        rw [funext hgrad0, deriv_const, matMulVec_zero, hmix0 t, add_zero]
        exact hasDerivAt_const t 0)
      (fun t _ _ ↦ by
        rw [deriv_const, predictorCorrectorRhs_apply, hgrad0 t, hmix0 t]; simp [matMulVec_zero])⟩

/-! ## 3. Joint Non-Vacuity Witness for Theorem 1 -/

/-- Joint non-vacuity witness for `IsTimeVaryingCBF` and `cbf_invariance_of_isTimeVaryingCBF` on a
time-varying 2D control-affine system with moving trajectory `x(t) = (t, 1)` and `u(t) = 1`. -/
theorem witness_theorem1 :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![1], ![0]]
    let uMax : Fin 1 → ℝ := fun _ ↦ 1
    let h : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ x.ofLp 0 + x.ofLp 1 - (1 / 2) * t
    let xTraj : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 1]
    let uTraj : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    IsTimeVaryingCBF h f g (inputBox uMax) 0 ∧
    (∀ t : ℝ, HasDerivAt xTraj (f (xTraj t) + matMulVec (g (xTraj t)) (uTraj t)) t) ∧
    ∀ t ≥ (0 : ℝ), xTraj t ∈ constraintSafeSet h t := by
  dsimp only
  let f : E2 → E2 := fun _ ↦ 0; let uMax : Fin 1 → ℝ := fun _ ↦ 1
  let g : E2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![1], ![0]]
  let h : ℝ → E2 → ℝ := fun t x ↦ x.ofLp 0 + x.ofLp 1 - (1 / 2) * t
  let xTraj : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![t, 1]
  let uTraj : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  have hcbfDeriv_eq : ∀ t x u, cbfDeriv h f g t x u = -(1 / 2 : ℝ) + u.ofLp 0 := fun t x u ↦ by
    have hgrad : gradient (h t) x = WithLp.toLp 2 ![1, 1] := by
      have hsep := hasGradientAt_sep2 (hasDerivAt_id' (x.ofLp 0))
        ((hasDerivAt_id' (x.ofLp 1)).sub_const ((1 / 2 : ℝ) * t))
      rw [show (fun z : E2 ↦ z.ofLp 0 + (z.ofLp 1 - (1 / 2) * t)) = h t from
        funext fun z ↦ by simp [h, add_sub_assoc]] at hsep; exact hsep.gradient
    have hdt : deriv (fun τ ↦ h τ x) t = -(1 / 2 : ℝ) := by
      have hd := (hasDerivAt_const t (x.ofLp 0 + x.ofLp 1)).fun_sub
        ((hasDerivAt_id' t).const_mul (1 / 2 : ℝ))
      simpa only [h, zero_sub, mul_one] using hd.deriv
    rw [cbfDeriv_apply, hdt, hgrad, inner_fin2]; simp [f, g, matMulVec_apply]
  have hu1 : WithLp.toLp 2 ![1] ∈ inputBox uMax :=
    mem_inputBox_iff.mpr fun j ↦ by fin_cases j; norm_num [uMax]
  have hh_c2 : ∀ t ≥ (0 : ℝ), ∀ x : E2, ContDiffAt ℝ 2 (Function.uncurry h) (t, x) := by
    let L : ℝ × E2 →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ E2) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ E2) -
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ E2)
    have h_eq : Function.uncurry h = L := funext fun ⟨t, x⟩ ↦ by simp [L, h]
    intro t _ x
    rw [h_eq]
    exact (L.contDiff (n := 2)).contDiffAt
  have hCBF : IsTimeVaryingCBF h f g (inputBox uMax) 0 :=
    isTimeVaryingCBF_iff.mpr ⟨inputBox_nonempty (fun _ ↦ by norm_num [uMax]),
      inputBox_isCompact uMax, hh_c2,
      id, ODE.isExtendedClassK_id, LipschitzWith.id.locallyLipschitz,
      fun t _ x hx ↦ by
        have hle : (1 / 2 : ℝ) ≤ sSup ((fun u ↦ cbfDeriv h f g t x u) '' inputBox uMax) :=
          le_csSup ⟨1 / 2, by rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [hcbfDeriv_eq]
                              linarith [(mem_inputBox_iff.mp hu 0).2]⟩
            ⟨WithLp.toLp 2 ![1], hu1, by dsimp only; rw [hcbfDeriv_eq]; norm_num⟩
        have := mem_constraintSafeSet_iff.mp hx; simp only [id_eq]; linarith⟩
  have hx_ode : ∀ t : ℝ, HasDerivAt xTraj (f (xTraj t) + matMulVec (g (xTraj t)) (uTraj t)) t :=
    fun t ↦ by
      let e₀ : ℝ →L[ℝ] E2 := (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      have hd : HasDerivAt (fun τ : ℝ ↦ e₀ τ + WithLp.toLp 2 ![0, 1]) (e₀ 1) t := by
        simpa using e₀.hasDerivAt.add_const (WithLp.toLp 2 ![0, 1] : E2)
      rwa [show (fun τ : ℝ ↦ e₀ τ + WithLp.toLp 2 ![0, 1]) = xTraj by
          funext τ; ext i; fin_cases i <;> simp [e₀, xTraj],
        show e₀ 1 = f (xTraj t) + matMulVec (g (xTraj t)) (uTraj t) by
          ext i; fin_cases i <;> simp [e₀, f, g, uTraj, matMulVec_apply]] at hd
  rcases cbf_invariance_of_isTimeVaryingCBF hCBF with ⟨_, _, _, α, hα, _, _, hinv⟩
  refine ⟨hCBF, hx_ode, hinv xTraj uTraj (by rw [mem_constraintSafeSet_iff]; simp [h, xTraj])
    (fun t _ ↦ hx_ode t)
    fun t ht ↦ mem_cbfControlSet_iff.mpr ⟨hu1, by
      rw [hcbfDeriv_eq]; have := hα.nonneg_of_nonneg (show 0 ≤ h t (xTraj t) by
        simp only [h, xTraj, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
      simp only [uTraj, Matrix.cons_val_zero]; linarith⟩⟩

/-! ## 4. Joint Non-Vacuity Witness for Theorems 2 & 3 and Remark 1 -/

section WitnessSafeAdaptationAndControl

private noncomputable def w3Phi (r s : ℝ) : ℝ := Real.exp (-r * s)
private def w3H (i : Fin 2) (_ : ℝ) (x : E2) : ℝ := x.ofLp i
private def w3F (_ : E2) : E2 := 0
private def w3G (_ : E2) : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
private def w3UMax (_ : Fin 1) : ℝ := 2
private def w3MuF (_ : ℝ) : E2 := 0
private def w3NuF (_ : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := 0
private noncomputable def w3X0 : E2 := WithLp.toLp 2 ![2, 2]
private noncomputable def w3W0 : E2 := WithLp.toLp 2 ![1, 1]
private def w3Sq : Set E2 :=
  {w | w.ofLp 0 ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ w.ofLp 1 ∈ Ioo (1 / 2 : ℝ) (3 / 2)}
local notation "w3B" => weightConstraint w3Phi w3H w3F w3G id w3UMax (1 / 2) (3 / 2)
  w3MuF w3NuF (1 / 10) (3 / 10)
private noncomputable def w3V0 : E2 :=
  gradient (fun w ↦ ∑ j : Fin 5, Real.log (-w3B j 0 w w3X0)) w3W0
private noncomputable def w3J (_ : ℝ) (w _ : E2) : ℝ := (1 / 2 : ℝ) * ‖w - w3W0‖ ^ 2 + ⟪w3V0, w⟫_ℝ
local notation "w3Obj" => weightBarrierObj w3J w3Phi w3H w3F w3G id w3UMax (1 / 2) (3 / 2)
  w3MuF w3NuF (1 / 10) (3 / 10) 1
local notation "w3Hc" => consolidatedCBF w3Phi w3H
local notation "w3SF" => weightStrictFeasibleSet w3Phi w3H w3F w3G id w3UMax (1 / 2) (3 / 2)
  w3MuF w3NuF (1 / 10) (3 / 10) (fun _ ↦ w3X0)
local notation "w3CS" => ccbfControlSet w3Hc w3F w3G (adaptationMu w3Obj w3F 1)
  (adaptationNu w3Obj w3G) (inputBox w3UMax) id

private lemma w3_exp2 : 2 * Real.exp (-2 : ℝ) < 3 / 10 := by
  have h2 : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 2)]; linarith
private lemma w3Sq_open : IsOpen w3Sq :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
private lemma w3B_box (t w x) :
    w3B ⟨0, by omega⟩ t w x = 1 / 2 - w.ofLp 0 ∧ w3B ⟨1, by omega⟩ t w x = 1 / 2 - w.ofLp 1 ∧
    w3B ⟨2, by omega⟩ t w x = w.ofLp 0 - 3 / 2 ∧ w3B ⟨3, by omega⟩ t w x = w.ofLp 1 - 3 / 2 :=
  ⟨weightConstraint_lower (i := (0 : Fin 2)) .., weightConstraint_lower (i := (1 : Fin 2)) ..,
   weightConstraint_upper (i := (0 : Fin 2)) .., weightConstraint_upper (i := (1 : Fin 2)) ..⟩
private lemma w3_lieControl (t : ℝ) :
    lieControl w3H w3G t w3X0 0 0 = 1 ∧ lieControl w3H w3G t w3X0 1 0 = 0 := by
  have hg (i : Fin 2) : gradient (w3H i t) w3X0 = EuclideanSpace.single i 1 := by
    have hp : HasFDerivAt (w3H i t) (innerSL ℝ (EuclideanSpace.single i 1)) w3X0 := by
      rw [show innerSL ℝ (EuclideanSpace.single i 1) = EuclideanSpace.proj (𝕜 := ℝ) i by
        ext; simp [EuclideanSpace.inner_single_left]]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hp).gradient
  constructor <;> (rw [lieControl_apply, hg, inner_fin2]; simp [w3G])
private lemma w3_gain0 (t : ℝ) (w : E2) :
    (ccbfFilterGain w3Phi w3H w3G w3NuF t w w3X0).ofLp 0 =
      -(w.ofLp 0) * Real.exp (-2 * w.ofLp 0) := by
  have hphi : (phiGradH w3Phi w3H t w w3X0).ofLp 0 = -(w.ofLp 0) * Real.exp (-2 * w.ofLp 0) := by
    rw [phiGradH_apply, show w3H 0 t w3X0 = 2 by simp [w3H, w3X0]]
    have hd := ((hasDerivAt_id' (2 : ℝ)).fun_neg.mul_const (w.ofLp 0)).exp
    rw [show Real.exp (-2 * w.ofLp 0) * (-1 * w.ofLp 0) = -(w.ofLp 0) * Real.exp (-2 * w.ofLp 0)
      by ring] at hd; exact hd.deriv
  rw [ccbfFilterGain_apply, PiLp.add_apply, matMulVec_apply, matMulVec_apply]
  simp only [Fin.sum_univ_two, Matrix.transpose_apply, w3NuF, Matrix.zero_apply, zero_mul,
    add_zero, (w3_lieControl t).1, (w3_lieControl t).2, one_mul, hphi]
private lemma w3_H_x0 (t : ℝ) (w : E2) :
    w3Hc t w w3X0 = 1 - Real.exp (-2 * w.ofLp 0) - Real.exp (-2 * w.ofLp 1) := by
  simp only [consolidatedCBF_apply, Fin.sum_univ_two, w3Phi, w3H, w3X0,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring
private lemma w3_b4_all (t : ℝ) (w : E2) :
    w3B ⟨4, by omega⟩ t w w3X0 = -3 / 5 + Real.exp (-2 * w.ofLp 0) + Real.exp (-2 * w.ofLp 1) -
      2 * |w.ofLp 0| * Real.exp (-2 * w.ofLp 0) := by
  rw [show (⟨4, by omega⟩ : Fin 5) = ⟨2 * 2, by omega⟩ from rfl, weightConstraint_ccbf,
    ccbfFilterDrift_apply, Fin.sum_univ_one, w3_gain0,
    funext fun τ ↦ w3_H_x0 τ w, deriv_const, w3_H_x0]
  simp only [w3F, w3MuF, w3UMax, id_eq, inner_zero_right, abs_neg, abs_mul,
    abs_of_pos (Real.exp_pos (-2 * w.ofLp 0))]; ring
private lemma w3_b4_sq (t : ℝ) {w : E2} (hw : w ∈ w3Sq) : w3B ⟨4, by omega⟩ t w w3X0 =
    -3 / 5 + (1 - 2 * w.ofLp 0) * Real.exp (-2 * w.ofLp 0) + Real.exp (-2 * w.ofLp 1) := by
  rw [w3_b4_all, abs_of_pos (by linarith [hw.1.1])]; ring
private lemma w3_b4_neg (t : ℝ) {w : E2} (hw : w ∈ w3Sq) : w3B ⟨4, by omega⟩ t w w3X0 < 0 := by
  rw [w3_b4_sq t hw]
  have h0 := mul_neg_of_neg_of_pos (show 1 - 2 * w.ofLp 0 < 0 by linarith [hw.1.1])
    (Real.exp_pos (-2 * w.ofLp 0))
  have he1 : Real.exp (-1 : ℝ) < 2 / 5 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
  linarith [(Real.exp_lt_exp.mpr (show -2 * w.ofLp 1 < -1 by linarith [hw.2.1])).trans he1]
private lemma w3_sf_eq (t : ℝ) : w3SF t = w3Sq := by
  ext w; rw [mem_weightStrictFeasibleSet_iff]; rcases w3B_box t w w3X0 with ⟨b0, b1, b2, b3⟩
  refine ⟨fun hw ↦ ⟨⟨by linarith [hw ⟨0, by omega⟩], by linarith [hw ⟨2, by omega⟩]⟩,
      ⟨by linarith [hw ⟨1, by omega⟩], by linarith [hw ⟨3, by omega⟩]⟩⟩,
    fun hw j ↦ by fin_cases j <;> [linarith [hw.1.1]; linarith [hw.2.1]; linarith [hw.1.2];
      linarith [hw.2.2]; exact w3_b4_neg t hw]⟩
private lemma w3_barrier_props (j : Fin 5) :
    ∃ gj : E2 → E2, IsConvexLogBarrier w3Sq (fun z ↦ w3B j 0 z w3X0) gj := by
  have hb := fun w ↦ w3B_box 0 w w3X0
  fin_cases j
  · exact ⟨_, isConvexLogBarrier_linear (1 / 2) (-1) 0 (fun w ↦ by rw [(hb w).1]; ring)
      fun w h ↦ by rw [(hb w).1]; linarith [h.1.1]⟩
  · exact ⟨_, isConvexLogBarrier_linear (1 / 2) 0 (-1) (fun w ↦ by rw [(hb w).2.1]; ring)
      fun w h ↦ by rw [(hb w).2.1]; linarith [h.2.1]⟩
  · exact ⟨_, isConvexLogBarrier_linear (-(3 / 2)) 1 0 (fun w ↦ by rw [(hb w).2.2.1]; ring)
      fun w h ↦ by rw [(hb w).2.2.1]; linarith [h.1.2]⟩
  · exact ⟨_, isConvexLogBarrier_linear (-(3 / 2)) 0 1 (fun w ↦ by rw [(hb w).2.2.2]; ring)
      fun w h ↦ by rw [(hb w).2.2.2]; linarith [h.2.2]⟩
  · have hexp (r : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (-2 * Real.exp (-2 * r)) r := by
      convert ((hasDerivAt_id' r).const_mul (-2 : ℝ)).exp using 1; ring
    have h4 := isConvexLogBarrier_sep2 (c₀ := -3 / 5)
      (b₀ := fun r ↦ (1 - 2 * r) * Real.exp (-2 * r))
      (b₀' := fun r ↦ (4 * r - 4) * Real.exp (-2 * r))
      (b₀'' := fun r ↦ (12 - 8 * r) * Real.exp (-2 * r)) (b₁'' := fun r ↦ 4 * Real.exp (-2 * r))
      (convex_Ioo (1 / 2 : ℝ) (3 / 2)) (convex_Ioo _ _) (fun _ hw ↦ hw)
      (fun r _ ↦ by convert (((hasDerivAt_id' r).const_mul 2).const_sub 1).fun_mul (hexp r)
                      using 1; ring)
      (fun r _ ↦ by convert (((hasDerivAt_id' r).const_mul 4).sub_const 4).fun_mul (hexp r)
                      using 1; ring)
      (fun r hr ↦ mul_nonneg (by linarith [hr.2]) (Real.exp_pos _).le) (fun r _ ↦ hexp r)
      (fun r _ ↦ by convert (hexp r).const_mul (-2 : ℝ) using 1; ring)
      (fun r _ ↦ mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (fun w hw ↦ by rw [← w3_b4_sq 0 hw]; exact w3_b4_neg 0 hw)
    refine ⟨_, fun w hw ↦ (h4.1 w hw).congr_of_eventuallyEq ?_, fun x hx y hy ↦ by
      dsimp only; rw [w3_b4_sq 0 hx, w3_b4_sq 0 hy]; exact h4.2.1 x hx y hy, h4.2.2⟩
    filter_upwards [w3Sq_open.mem_nhds hw] with z hz; rw [w3_b4_sq 0 hz]
private lemma w3_obj_calculus :
    (∀ t ≥ (0 : ℝ), (w3SF t).Nonempty) ∧
    (∀ t ≥ (0 : ℝ), StrongConvexOn (w3SF t) 1 (fun w ↦ w3Obj t w w3X0)) ∧
    (∀ t ≥ (0 : ℝ), ∀ w ∈ w3SF t,
      HasGradientAt (fun v ↦ w3Obj t v w3X0) (gradOf (fun τ v ↦ w3Obj τ v w3X0) t w) w) ∧
    (∀ t ≥ (0 : ℝ), ∀ w ∈ w3SF t, IsMatrixLowerBound (hessOf (fun τ v ↦ w3Obj τ v w3X0) t w) 1) ∧
    (∀ t : ℝ, gradient (fun v ↦ w3Obj t v w3X0) w3W0 = 0) ∧ w3W0 ∈ w3SF 0 := by
  have hconv : Convex ℝ w3Sq := ((convex_Ioo (1 / 2 : ℝ) (3 / 2)).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap)
  have hw0 : w3W0 ∈ w3Sq := by simp [w3Sq, w3W0]; norm_num
  choose gBar hb using w3_barrier_props
  have hcalc := quad_plus_barriers_calculus w3Sq_open hconv (μ := 1) (w₀ := w3W0) (v₀ := w3V0) hb
  have hΦ_eq : ∀ t, (fun w ↦ w3Obj t w w3X0) = fun w ↦ (1 / 2 : ℝ) * ‖w - w3W0‖ ^ 2 +
      ⟪w3V0, w⟫_ℝ + ∑ j : Fin 5, (-Real.log (-w3B j 0 w w3X0)) := fun t ↦ funext fun w ↦ by
    simp only [weightBarrierObj_apply, w3J, div_one, one_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl (g := fun j : Fin 5 ↦ Real.log (-w3B j 0 w w3X0)) fun j _ ↦ by
      rcases w3B_box t w w3X0 with ⟨b0, b1, b2, b3⟩; rcases w3B_box 0 w w3X0 with ⟨c0, c1, c2, c3⟩
      fin_cases j <;> simp only [b0, b1, b2, b3, c0, c1, c2, c3, w3_b4_all]]; ring
  have hv0_eq : w3V0 = -(∑ j : Fin 5, gBar j w3W0) := by
    have hfd := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mp ((hb j).1 w3W0 hw0)).fun_neg
    rw [show (fun z ↦ -(∑ j : Fin 5, -Real.log (-w3B j 0 z w3X0))) =
        fun z ↦ ∑ j : Fin 5, Real.log (-w3B j 0 z w3X0) by funext z; simp,
      show -(∑ j : Fin 5, innerSL ℝ (gBar j w3W0)) = innerSL ℝ (-(∑ j : Fin 5, gBar j w3W0)) by
        ext; simp] at hfd
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd).gradient
  refine ⟨fun t _ ↦ by rw [w3_sf_eq]; exact ⟨w3W0, hw0⟩,
    fun t _ ↦ by rw [w3_sf_eq, hΦ_eq t]; exact hcalc.1, fun t _ w hw ↦ by
      rw [gradOf_def, hΦ_eq t, hcalc.2.2.1 w (w3_sf_eq t ▸ hw)]
      exact hcalc.2.1 w (w3_sf_eq t ▸ hw),
    fun t _ w hw ↦ by rw [funext hΦ_eq]; exact hcalc.2.2.2 t w (w3_sf_eq t ▸ hw),
    fun t ↦ by rw [hΦ_eq t, hcalc.2.2.1 w3W0 hw0]; simp [hv0_eq], by rw [w3_sf_eq]; exact hw0⟩
private lemma w3_b_cont (j : Fin 5) :
    ContinuousOn (fun p : ℝ × E2 ↦ w3B j p.1 p.2 w3X0) (Ici 0 ×ˢ univ) := by
  have c0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_snd (X := ℝ))
  have c1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_snd (X := ℝ))
  have hb := fun p : ℝ × E2 ↦ w3B_box p.1 p.2 w3X0
  fin_cases j <;>
    [exact (continuous_const.sub c0).continuousOn.congr fun p _ ↦ (hb p).1;
     exact (continuous_const.sub c1).continuousOn.congr fun p _ ↦ (hb p).2.1;
     exact (c0.sub continuous_const).continuousOn.congr fun p _ ↦ (hb p).2.2.1;
     exact (c1.sub continuous_const).continuousOn.congr fun p _ ↦ (hb p).2.2.2;
     exact (((continuous_const.add (Real.continuous_exp.comp (continuous_const.mul c0))).add
       (Real.continuous_exp.comp (continuous_const.mul c1))).sub ((continuous_const.mul c0.abs).mul
         (Real.continuous_exp.comp (continuous_const.mul c0)))).continuousOn.congr
       fun p _ ↦ w3_b4_all p.1 p.2]
private lemma w3_J_cont : ContinuousOn (fun p : ℝ × E2 ↦ w3J p.1 p.2 w3X0) (Ici 0 ×ˢ univ) := by
  have h1 : Continuous (fun p : ℝ × E2 ↦ (1 / 2 : ℝ) * ‖p.2 - w3W0‖ ^ 2) :=
    continuous_const.mul ((continuous_snd.sub continuous_const).norm.pow 2)
  have h2 : Continuous (fun p : ℝ × E2 ↦ ⟪w3V0, p.2⟫_ℝ) := continuous_const.inner continuous_snd
  exact (h1.add h2).continuousOn
private lemma w3_mu_zero (t : ℝ) : adaptationMu w3Obj w3F 1 t w3W0 w3X0 = 0 := by
  have hg0 := w3_obj_calculus.2.2.2.2.1
  rw [adaptationMu_apply, hg0 t, funext hg0, deriv_const, show w3F w3X0 = 0 from rfl]
  simp [matMulVec_zero]
private lemma w3_diff :
    (∀ t ≥ (0 : ℝ), ∀ i : Fin 2, DifferentiableAt ℝ (fun r ↦ w3Phi r (w3W0.ofLp i))
      (w3H i t w3X0)) ∧
    (∀ t ≥ (0 : ℝ), ∀ i : Fin 2, DifferentiableAt ℝ (fun s ↦ w3Phi (w3H i t w3X0) s)
      (w3W0.ofLp i)) ∧ (∀ t ≥ (0 : ℝ), ∀ i : Fin 2, DifferentiableAt ℝ (w3H i t) w3X0) :=
  ⟨fun _ _ _ ↦ (differentiableAt_id.neg.mul_const _).exp,
   fun _ _ _ ↦ ((differentiableAt_const _).mul differentiableAt_id).exp,
   fun _ _ i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt⟩
private lemma w3_filter :
    SatisfiesFilterError w3Hc w3G (inputBox w3UMax) (fun _ ↦ w3X0) (fun _ ↦ w3W0)
      (fun t ↦ adaptationMu w3Obj w3F 1 t w3W0 w3X0) w3MuF
      (fun t ↦ adaptationNu w3Obj w3G t w3W0 w3X0) w3NuF (1 / 10) (3 / 10) := by
  have hu : ∀ k : Fin 1, 0 ≤ w3UMax k := fun _ ↦ by norm_num [w3UMax]
  rw [satisfiesFilterError_iff]
  refine ⟨inputBox_nonempty hu, inputBox_isCompact w3UMax, by norm_num, by norm_num,
    fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · rw [w3_mu_zero t, show w3MuF t = 0 from rfl, sub_self, inner_zero_right]; norm_num
  · let vS := matMulVec (w3G w3X0)ᵀ (gradient (fun y ↦ w3Hc t w3W0 y) w3X0) +
      matMulVec (adaptationNu w3Obj w3G t w3W0 w3X0)ᵀ (gradient (fun v ↦ w3Hc t v w3X0) w3W0)
    have hS_eq : ∀ u, ⟪gradient (fun y ↦ w3Hc t w3W0 y) w3X0, matMulVec (w3G w3X0) u⟫_ℝ +
        ⟪gradient (fun v ↦ w3Hc t v w3X0) w3W0,
          matMulVec (adaptationNu w3Obj w3G t w3W0 w3X0) u⟫_ℝ = ⟪vS, u⟫_ℝ := fun u ↦ by
      simp only [vS, inner_add_left, inner_matMulVec]
    rw [funext hS_eq, sSup_inner_inputBox_eq hu,
      ← sSup_ccbfFilterGain_eq (φ := w3Phi) (h := w3H) (g := w3G) (νf := w3NuF) hu
        (w3_diff.1 t ht) (w3_diff.2.1 t ht) (w3_diff.2.2 t ht)]
    simp only [Fin.sum_univ_one, w3_gain0, show w3W0.ofLp 0 = 1 from rfl, w3UMax, neg_mul,
      one_mul, mul_one, abs_neg, abs_of_pos (Real.exp_pos (-2 : ℝ))]
    linarith [w3_exp2, abs_nonneg (vS.ofLp 0)]
private lemma w3_derivs (t : ℝ) :
    HasDerivAt (fun τ ↦ gradOf (fun σ v ↦ w3Obj σ v w3X0) τ w3W0)
      (matMulVec (hessOf (fun σ v ↦ w3Obj σ v w3X0) t w3W0) (deriv (fun _ : ℝ ↦ w3W0) t) +
        mixedGradT (fun σ v ↦ w3Obj σ v w3X0) t w3W0) t ∧
    HasDerivAt (fun τ ↦ gradient (fun v ↦ w3Obj τ v w3X0) w3W0)
      (deriv (fun τ ↦ gradient (fun v ↦ w3Obj τ v w3X0) w3W0) t +
        matMulVec (mixedGradX w3Obj t w3W0 w3X0) (w3F w3X0 + matMulVec (w3G w3X0) 0)) t ∧
    deriv (fun _ : ℝ ↦ w3W0) t =
      adaptationLaw (adaptationMu w3Obj w3F 1) (adaptationNu w3Obj w3G) t w3W0 w3X0 0 := by
  have hg0 := w3_obj_calculus.2.2.2.2.1
  refine ⟨?_, ?_, by rw [deriv_const, adaptationLaw_apply, w3_mu_zero, matMulVec_zero, add_zero]⟩
  · rw [show (fun τ ↦ gradOf (fun σ v ↦ w3Obj σ v w3X0) τ w3W0) = fun _ ↦ 0 from
        funext fun τ ↦ by rw [gradOf_def, hg0 τ], deriv_const, matMulVec_zero,
      mixedGradT_def, funext hg0, deriv_const, add_zero]; exact hasDerivAt_const t 0
  · rw [funext hg0, deriv_const, show w3F w3X0 = 0 from rfl]; simp only [matMulVec_zero, add_zero]
    exact hasDerivAt_const t 0
private lemma w3_adapt :
    ∀ t ≥ (0 : ℝ), w3W0 ∈ w3SF t ∧ (∀ i : Fin 2, (1 / 2 : ℝ) < w3W0.ofLp i ∧ w3W0.ofLp i < 3 / 2) ∧
      (w3CS t w3W0 w3X0).Nonempty := by
  rcases w3_obj_calculus with ⟨hne, h_sc, h_grad, h_hess, _, hw0⟩
  have ha := safe_adaptation (s := 1) (a := 1) (b_gain := 1) (P := 1) (uTraj := fun _ ↦ 0)
    (by norm_num) (by norm_num) (by norm_num) isMatrixLowerBound_one (fun _ ↦ by norm_num [w3UMax])
    w3_J_cont w3_b_cont hne h_sc h_grad h_hess continuousOn_const hw0
    (fun t _ _ ↦ (w3_derivs t).1) (fun t _ _ ↦ (w3_derivs t).2.1) (fun t _ _ ↦ (w3_derivs t).2.2)
    w3_diff.1 w3_diff.2.1 w3_diff.2.2 w3_filter
  exact fun t ht ↦ ⟨(ha t ht).1, (ha t ht).2.1, (ha t ht).2.2.2⟩
private lemma w3_ctrl :
    (∀ t ≥ (0 : ℝ), ∃! uStar, IsCCBFQPOpt (w3CS t w3W0 w3X0) 0 uStar) ∧
    (∀ t ≥ (0 : ℝ), w3X0 ∈ ccbfSafeSet w3Hc t w3W0) ∧
    (∀ t ≥ (0 : ℝ), w3X0 ∈ completeConstraintSet w3H t) := by
  rcases w3_obj_calculus with ⟨hne, h_sc, h_grad, h_hess, _, hw0⟩
  have hHc t : w3Hc t w3W0 w3X0 = w3Hc 0 w3W0 w3X0 := by rw [w3_H_x0, w3_H_x0]
  have hHp : 0 < w3Hc 0 w3W0 w3X0 := by
    rw [w3_H_x0]
    simp only [w3W0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    linarith [w3_exp2]
  have hd0 t : ccbfDeriv w3Hc w3F w3G t w3W0 (adaptationLaw (adaptationMu w3Obj w3F 1)
      (adaptationNu w3Obj w3G) t w3W0 w3X0 0) w3X0 0 = 0 := by
    rw [ccbfDeriv_apply, adaptationLaw_apply, w3_mu_zero, funext hHc, deriv_const,
      show w3F w3X0 = 0 from rfl]; simp [matMulVec_zero]
  exact safe_control (s := 1) (a := 1) (b_gain := 1) (P := 1) (u₀ := fun _ _ ↦ 0)
    (uTraj := fun _ ↦ 0) (by norm_num) (by norm_num) (by norm_num) isMatrixLowerBound_one
    (fun _ ↦ by norm_num [w3UMax]) (by norm_num) ODE.isExtendedClassK_id isClassLL_exp
    (fun r hr s hs ↦ by
      dsimp only [w3Phi]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith))
    w3_J_cont w3_b_cont hne h_sc h_grad h_hess continuousOn_const hw0
    (fun t _ _ ↦ (w3_derivs t).1) (fun t _ _ ↦ (w3_derivs t).2.1) (fun t _ _ ↦ (w3_derivs t).2.2)
    w3_diff.1 w3_diff.2.1 w3_diff.2.2 w3_filter
    (mem_ccbfSafeSet_iff.mpr hHp.le) (continuousOn_const.congr fun t _ ↦ hHc t)
    (fun t _ ↦ by rw [funext hHc, hd0 t]; exact hasDerivAt_const t _)
    (fun t _ ↦ isCCBFQPOpt_iff.mpr ⟨mem_ccbfControlSet_iff.mpr
      ⟨mem_inputBox_iff.mpr fun j ↦ by fin_cases j; norm_num [w3UMax], by
        rw [hd0 t, hHc, zero_add, id_eq]; exact hHp.le⟩,
      fun u _ ↦ by simp only [ccbfQPObj_apply, sub_self, norm_zero, sq, mul_zero]; positivity⟩)

/-- Joint non-vacuity witness for `safe_adaptation` and `safe_control` on a non-degenerate 2D
mixed-relative-degree system (`lieControl h g 0 x₀ 0 0 = 1`, `lieControl h g 0 x₀ 1 0 = 0`),
establishing strict weight feasibility, unique C-CBF-QP optimality, and safe-set invariance. -/
theorem witness_safe_adaptation_and_control :
    let h : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun i _ x ↦ x.ofLp i
    let φ : ℝ → ℝ → ℝ := fun r s ↦ Real.exp (-r * s); let H := consolidatedCBF φ h
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![1], ![0]]
    let uMax : Fin 1 → ℝ := fun _ ↦ 2; let μf : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let νf : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let v₀ : EuclideanSpace ℝ (Fin 2) := gradient (fun w ↦ ∑ j : Fin 5, Real.log
      (-weightConstraint φ h f g id uMax (1 / 2) (3 / 2) μf νf (1 / 10) (3 / 10) j 0 w x₀)) w₀
    let J : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ w _ ↦ (1 / 2 : ℝ) * ‖w - w₀‖ ^ 2 + ⟪v₀, w⟫_ℝ
    let Φ := weightBarrierObj J φ h f g id uMax (1 / 2) (3 / 2) μf νf (1 / 10) (3 / 10) 1
    let μ := adaptationMu Φ f 1; let ν := adaptationNu Φ g
    (lieControl h g 0 x₀ 0 0 = 1 ∧ lieControl h g 0 x₀ 1 0 = 0) ∧
    (∀ t ≥ (0 : ℝ), w₀ ∈ weightStrictFeasibleSet φ h f g id uMax (1 / 2) (3 / 2) μf νf (1 / 10)
        (3 / 10) (fun _ ↦ x₀) t ∧ (∀ i : Fin 2, (1 / 2 : ℝ) < w₀.ofLp i ∧ w₀.ofLp i < 3 / 2) ∧
      (ccbfControlSet H f g μ ν (inputBox uMax) id t w₀ x₀).Nonempty) ∧
    (∀ t ≥ (0 : ℝ), ∃! uStar,
      IsCCBFQPOpt (ccbfControlSet H f g μ ν (inputBox uMax) id t w₀ x₀) 0 uStar) ∧
    (∀ t ≥ (0 : ℝ), x₀ ∈ ccbfSafeSet H t w₀) ∧ (∀ t ≥ (0 : ℝ), x₀ ∈ completeConstraintSet h t) :=
  ⟨w3_lieControl 0, w3_adapt, w3_ctrl⟩

end WitnessSafeAdaptationAndControl

/-! ## 5. Section 5.1 One-Dimensional Nonlinear System Potential-Well Property -/

/-- Exact equilibrium, control singularities, and bidirectional infinite potential-well escape for
`ẋ = x (exp(k x²) - 1) + (4 - x²) u` under `u ∈ [-1, 1]` with `p = (-1 + √17) / 2` and
`k = log 2 / p²`. -/
theorem witness_1d_potential_well :
    let p : ℝ := (-1 + Real.sqrt 17) / 2; let k : ℝ := Real.log 2 / p ^ 2
    let f₁ : ℝ → ℝ := fun x ↦ x * (Real.exp (k * x ^ 2) - 1); let g₁ : ℝ → ℝ := fun x ↦ 4 - x ^ 2
    (p ^ 2 + p = 4 ∧ 0 < p ∧ p < 2) ∧ f₁ 0 = 0 ∧ (g₁ 2 = 0 ∧ g₁ (-2) = 0) ∧
    (∀ x ∈ Ioo p 2, ∀ u ∈ Icc (-1 : ℝ) 1, 0 < f₁ x + g₁ x * u) ∧
    (∀ x ∈ Ioo (-2 : ℝ) (-p), ∀ u ∈ Icc (-1 : ℝ) 1, f₁ x + g₁ x * u < 0) := by
  dsimp only
  let p : ℝ := (-1 + Real.sqrt 17) / 2; let k : ℝ := Real.log 2 / p ^ 2
  let f₁ : ℝ → ℝ := fun x ↦ x * (Real.exp (k * x ^ 2) - 1); let g₁ : ℝ → ℝ := fun x ↦ 4 - x ^ 2
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  have hp_eq : p ^ 2 + p = 4 := by dsimp only [p]; nlinarith [hsq]
  have hp_pos : 0 < p := by dsimp only [p]; nlinarith [hsq, hnn]
  have hpos_well : ∀ x ∈ Ioo p 2, ∀ u ∈ Icc (-1 : ℝ) 1, 0 < f₁ x + g₁ x * u := fun x hx u hu ↦ by
    have hkx : Real.log 2 < k * x ^ 2 := by
      rw [← div_mul_cancel₀ (Real.log 2) (sq_pos_of_pos hp_pos).ne']
      exact mul_lt_mul_of_pos_left (by nlinarith [hx.1])
        (div_pos (Real.log_pos (by norm_num)) (sq_pos_of_pos hp_pos))
    have hexp : 2 < Real.exp (k * x ^ 2) := by
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hkx
    have : 0 < 4 - x ^ 2 := by nlinarith [hp_pos.trans hx.1, hx.2]
    have : x < f₁ x := by simp only [f₁]; nlinarith [hp_pos.trans hx.1]
    have : -(4 - x ^ 2) ≤ g₁ x * u := by simp only [g₁]; nlinarith [hu.1]
    nlinarith [hx.1]
  refine ⟨⟨hp_eq, hp_pos, by nlinarith [hsq, hnn]⟩, by simp,
    ⟨by norm_num [g₁], by norm_num [g₁]⟩, hpos_well, fun x hx u hu ↦ ?_⟩
  have := hpos_well (-x) ⟨by linarith [show x < -p from hx.2], by linarith [hx.1]⟩ (-u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have : f₁ (-x) + g₁ (-x) * (-u) = -(f₁ x + g₁ x * u) := by simp only [f₁, g₁, neg_sq]; ring
  linarith

end Papers.arxiv_2304_01815
