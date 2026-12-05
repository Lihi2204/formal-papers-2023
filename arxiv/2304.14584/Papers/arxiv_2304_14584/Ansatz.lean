module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Antwan D. Clark, "Analysing the
   impact of bottom friction on shallow water waves over idealised bottom topographies",
   arXiv:2304.14584 (v1), https://arxiv.org/abs/2304.14584, DOI:
   https://doi.org/10.1080/03091929.2023.2204430. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14584.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Adomian Polynomial Invariance and Ansatz Connection (Section 2)

Formalizes Lemma 1 (`ADM:PartialDerivativeCoeffLemma`, `main.tex:137-178`, Appendix A
`main.tex:1073-1124`) and Theorem 1 (`thm:ADM_Ansatz_Connection`, `main.tex:184-254`) of Chang Liu
and Antwan D. Clark, *Analysing the impact of bottom friction on shallow water waves over
idealised bottom topographies* (`arXiv:2304.14584v1`, `main.tex`)
under standard Lean axioms.

* `admSeq_poly_of_initial`: Adomian components preserve affine `(u_n, v_n)` and quadratic `h_n`
  with continuous time-dependent coefficients over `idealTopography D₀ L l`.
* `lemma1_partialDeriv_coeff`, `lemma1_partialDeriv_coeff_all`: Lemma 1
  (`PartialDeriv_x_Cond`–`PartialDeriv_mixedxy_Cond`).
* `thm1_adm_ansatz_connection_on`, `thm1_adm_ansatz_connection`: Theorem 1
  (`PartialCondition_u`–`hLinearCondition`), `ContDiff` regularity, vanishing partials, and
  ansatz form on a time domain `T : Set ℝ` and globally on `ℝ`.
* `partialSum_poly_of_initial`, `partialSum_tendsto_of_summable`: polynomial invariance,
  vanishing higher spatial partials, and pointwise convergence of `partialSum` (`eq:partial_sum`).
* `lemma1_nonvacuous`, `thm1_nonvacuous`: non-vacuity checks on parabolic topographies.
-/

public section

namespace Papers.arxiv_2304_14584

open Filter MeasureTheory
open scoped Topology

/-! ### 1. Spatial polynomial calculus and interval-integral helpers -/

private lemma dx_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ) (x y : ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun a ↦ f i a y) x) :
    dx (fun a b ↦ ∑ i ∈ s, f i a b) x y = ∑ i ∈ s, dx (f i) x y := by
  simp only [dx_apply]; exact deriv_fun_sum hf

private lemma differentiableAt_affine_x (a₀ ax ay x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ a₀ + ax * s + ay * y) x :=
  ((differentiableAt_const a₀).add ((differentiableAt_id (𝕜 := ℝ)).const_mul ax)).add
    (differentiableAt_const (ay * y))

private lemma differentiableAt_quad_x (c₀ cx cy cxx cyy cxy x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ c₀ + cx * s + cy * y +
      (1 / 2) * cxx * s ^ 2 + (1 / 2) * cyy * y ^ 2 + cxy * s * y) x :=
  (((((differentiableAt_const c₀).add ((differentiableAt_id (𝕜 := ℝ)).const_mul cx)).add
    (differentiableAt_const (cy * y))).add (((differentiableAt_id (𝕜 := ℝ)).pow 2).const_mul
      ((1 / 2) * cxx))).add (differentiableAt_const ((1 / 2) * cyy * y ^ 2))).add
    (((differentiableAt_id (𝕜 := ℝ)).const_mul cxy).mul_const y)

private lemma dx_affine_mul_quad (a₀ ax ay c₀ cx cy cxx cyy cxy x y : ℝ) :
    dx (fun s t ↦ (a₀ + ax * s + ay * t) * (c₀ + cx * s + cy * t +
      (1 / 2) * cxx * s ^ 2 + (1 / 2) * cyy * t ^ 2 + cxy * s * t)) x y =
      (ax * c₀ + a₀ * cx) + (2 * ax * cx + a₀ * cxx) * x +
        (ax * cy + ay * cx + a₀ * cxy) * y + (1 / 2) * (3 * ax * cxx) * x ^ 2 +
        (1 / 2) * (ax * cyy + 2 * ay * cxy) * y ^ 2 + (2 * ax * cxy + ay * cxx) * x * y := by
  rw [dx_mul (f := fun s t ↦ a₀ + ax * s + ay * t) (g := fun s t ↦ c₀ + cx * s + cy * t +
      (1 / 2) * cxx * s ^ 2 + (1 / 2) * cyy * t ^ 2 + cxy * s * t)
    (differentiableAt_affine_x a₀ ax ay x y) (differentiableAt_quad_x c₀ cx cy cxx cyy cxy x y),
    dx_affine, dx_quad]; ring

private lemma dy_affine_mul_quad (a₀ ax ay c₀ cx cy cxx cyy cxy x y : ℝ) :
    dy (fun s t ↦ (a₀ + ax * s + ay * t) * (c₀ + cx * s + cy * t +
      (1 / 2) * cxx * s ^ 2 + (1 / 2) * cyy * t ^ 2 + cxy * s * t)) x y =
      (ay * c₀ + a₀ * cy) + (ay * cx + ax * cy + a₀ * cxy) * x +
        (2 * ay * cy + a₀ * cyy) * y + (1 / 2) * (ay * cxx + 2 * ax * cxy) * x ^ 2 +
        (1 / 2) * (3 * ay * cyy) * y ^ 2 + (2 * ay * cxy + ax * cyy) * x * y := by
  have hsw : dy (fun s t ↦ (a₀ + ax * s + ay * t) * (c₀ + cx * s + cy * t +
      (1 / 2) * cxx * s ^ 2 + (1 / 2) * cyy * t ^ 2 + cxy * s * t)) x y =
      dx (fun t s ↦ (a₀ + ay * t + ax * s) * (c₀ + cy * t + cx * s +
        (1 / 2) * cyy * t ^ 2 + (1 / 2) * cxx * s ^ 2 + cxy * t * s)) y x := by
    simp only [dy_apply, dx_apply]; congr 1; ext t; ring
  rw [hsw, dx_affine_mul_quad]; ring

private lemma partials_affine_eq_zero {f : ℝ → ℝ → ℝ} {a₀ ax ay : ℝ}
    (hf : ∀ x y, f x y = a₀ + ax * x + ay * y) (x y : ℝ) :
    dx (dx f) x y = 0 ∧ dy (dy f) x y = 0 ∧ dx (dy f) x y = 0 := by
  have hfun : f = fun a b ↦ a₀ + ax * a + ay * b := funext fun a ↦ funext fun b ↦ hf a b
  have hdx : dx f = fun _ _ ↦ ax := by ext a b; rw [hfun, dx_affine]
  have hdy : dy f = fun _ _ ↦ ay := by ext a b; rw [hfun, dy_affine]
  exact ⟨by rw [hdx, dx_const], by rw [hdy, dy_const], by rw [hdy, dx_const]⟩

private lemma partials_quad_eq_zero {f : ℝ → ℝ → ℝ} {c₀ cx cy cxx cyy cxy : ℝ}
    (hf : ∀ x y, f x y = c₀ + cx * x + cy * y +
      (1 / 2) * cxx * x ^ 2 + (1 / 2) * cyy * y ^ 2 + cxy * x * y) (x y : ℝ) :
    dx (dx (dx f)) x y = 0 ∧ dy (dy (dy f)) x y = 0 ∧
      dx (dx (dy f)) x y = 0 ∧ dx (dy (dy f)) x y = 0 := by
  have hfun : f = fun a b ↦ c₀ + cx * a + cy * b +
      (1 / 2) * cxx * a ^ 2 + (1 / 2) * cyy * b ^ 2 + cxy * a * b :=
    funext fun a ↦ funext fun b ↦ hf a b
  have hx := partials_affine_eq_zero (f := dx f) (fun a b ↦ by rw [hfun, dx_quad]) x y
  have hy := partials_affine_eq_zero (f := dy f) (fun a b ↦ by rw [hfun, dy_quad]) x y
  exact ⟨hx.1, hy.2.1, hy.1, hy.2.2⟩

private lemma continuous_neg_integral {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t ↦ -∫ s in (0 : ℝ)..t, f s) :=
  (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0).neg

private lemma ii_mul {f : ℝ → ℝ} (c t : ℝ) (hf : Continuous f) :
    IntervalIntegrable (fun s ↦ f s * c) volume 0 t :=
  (hf.mul continuous_const).intervalIntegrable 0 t

private lemma integral_affine_basis {a₀ a₁ a₂ : ℝ → ℝ}
    (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (ha₂ : Continuous a₂) (x y t : ℝ) :
    -∫ s in (0 : ℝ)..t, (a₀ s + a₁ s * x + a₂ s * y) =
      (-∫ s in (0 : ℝ)..t, a₀ s) + (-∫ s in (0 : ℝ)..t, a₁ s) * x +
        (-∫ s in (0 : ℝ)..t, a₂ s) * y := by
  rw [intervalIntegral.integral_add ((ha₀.intervalIntegrable 0 t).add (ii_mul x t ha₁))
      (ii_mul y t ha₂),
    intervalIntegral.integral_add (ha₀.intervalIntegrable 0 t) (ii_mul x t ha₁),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]; ring

private lemma integral_quad_basis {c₀ c₁ c₂ c₃ c₄ c₅ : ℝ → ℝ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hc₃ : Continuous c₃) (hc₄ : Continuous c₄) (hc₅ : Continuous c₅) (x y t : ℝ) :
    -∫ s in (0 : ℝ)..t, (c₀ s + c₁ s * x + c₂ s * y +
      (1 / 2) * c₃ s * x ^ 2 + (1 / 2) * c₄ s * y ^ 2 + c₅ s * x * y) =
      (-∫ s in (0 : ℝ)..t, c₀ s) + (-∫ s in (0 : ℝ)..t, c₁ s) * x +
        (-∫ s in (0 : ℝ)..t, c₂ s) * y + (1 / 2) * (-∫ s in (0 : ℝ)..t, c₃ s) * x ^ 2 +
        (1 / 2) * (-∫ s in (0 : ℝ)..t, c₄ s) * y ^ 2 + (-∫ s in (0 : ℝ)..t, c₅ s) * x * y := by
  have hfun : (fun s ↦ c₀ s + c₁ s * x + c₂ s * y +
      (1 / 2) * c₃ s * x ^ 2 + (1 / 2) * c₄ s * y ^ 2 + c₅ s * x * y) = fun s ↦
      (c₀ s + c₁ s * x + c₂ s * y) + c₃ s * ((1 / 2) * x ^ 2) +
        c₄ s * ((1 / 2) * y ^ 2) + c₅ s * (x * y) := by ext s; ring
  have i₀ : IntervalIntegrable (fun s ↦ c₀ s + c₁ s * x + c₂ s * y) volume 0 t :=
    ((hc₀.add (hc₁.mul continuous_const)).add (hc₂.mul continuous_const)).intervalIntegrable 0 t
  rw [hfun, intervalIntegral.integral_add ((i₀.add (ii_mul _ t hc₃)).add (ii_mul _ t hc₄))
      (ii_mul _ t hc₅),
    intervalIntegral.integral_add (i₀.add (ii_mul _ t hc₃)) (ii_mul _ t hc₄),
    intervalIntegral.integral_add i₀ (ii_mul _ t hc₃), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  linarith [integral_affine_basis hc₀ hc₁ hc₂ x y t]

private lemma adomianPoly_affine_const {f g : ℕ → ℝ → ℝ → ℝ → ℝ}
    {f₀ fx fy g₀ : ℕ → ℝ → ℝ} {n : ℕ}
    (hf : ∀ k ≤ n, ∀ x y t, f k x y t = f₀ k t + fx k t * x + fy k t * y)
    (hg : ∀ k ≤ n, ∀ x y t, g k x y t = g₀ k t) (x y t : ℝ) :
    adomianPoly f g n x y t =
      (∑ j ∈ Finset.range (n + 1), f₀ j t * g₀ (n - j) t) +
      (∑ j ∈ Finset.range (n + 1), fx j t * g₀ (n - j) t) * x +
      (∑ j ∈ Finset.range (n + 1), fy j t * g₀ (n - j) t) * y := by
  rw [adomianPoly_apply, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hf j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x y t,
    hg (n - j) (Nat.sub_le n j) x y t]; ring

private lemma vel_step_affine (F cf tauBar : ℝ)
    {uSeq vSeq w other : ℕ → ℝ → ℝ → ℝ → ℝ} (wNext dh : ℝ → ℝ → ℝ → ℝ)
    {U₀ Ux Uy V₀ Vx Vy W₀ Wx Wy : ℕ → ℝ → ℝ} {O₀ Ox Oy dh₀ dhx dhy : ℝ → ℝ} {n : ℕ}
    (cU₀ : ∀ k, Continuous (U₀ k)) (cUx : ∀ k, Continuous (Ux k)) (cUy : ∀ k, Continuous (Uy k))
    (cV₀ : ∀ k, Continuous (V₀ k)) (cVx : ∀ k, Continuous (Vx k)) (cVy : ∀ k, Continuous (Vy k))
    (cW₀ : Continuous (W₀ n)) (cWx : ∀ k, Continuous (Wx k)) (cWy : ∀ k, Continuous (Wy k))
    (cO₀ : Continuous O₀) (cOx : Continuous Ox) (cOy : Continuous Oy)
    (cdh₀ : Continuous dh₀) (cdhx : Continuous dhx) (cdhy : Continuous dhy)
    (hU : ∀ k ≤ n, ∀ x y t, uSeq k x y t = U₀ k t + Ux k t * x + Uy k t * y)
    (hV : ∀ k ≤ n, ∀ x y t, vSeq k x y t = V₀ k t + Vx k t * x + Vy k t * y)
    (hW : ∀ k ≤ n, ∀ x y t, w k x y t = W₀ k t + Wx k t * x + Wy k t * y)
    (hO : ∀ x y t, other n x y t = O₀ t + Ox t * x + Oy t * y)
    (hdh : ∀ x y s, dh x y s = dh₀ s + dhx s * x + dhy s * y)
    (hstep : ∀ x y t, wNext x y t = -∫ s in (0 : ℝ)..t,
      (adomianPoly uSeq (fun k a b r ↦ dx (fun x' y' ↦ w k x' y' r) a b) n x y s +
        adomianPoly vSeq (fun k a b r ↦ dy (fun x' y' ↦ w k x' y' r) a b) n x y s +
        (1 / F ^ 2) * dh x y s + cf * other n x y s + tauBar * w n x y s)) :
    ∃ a₀ ax ay : ℝ → ℝ, Continuous a₀ ∧ Continuous ax ∧ Continuous ay ∧
      ∀ x y t, wNext x y t = a₀ t + ax t * x + ay t * y := by
  let mk : (ℕ → ℝ → ℝ) → (ℕ → ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ :=
    fun c₁ c₂ d o l s ↦ (∑ j ∈ Finset.range (n + 1), c₁ j s * Wx (n - j) s) +
      (∑ j ∈ Finset.range (n + 1), c₂ j s * Wy (n - j) s) +
      (1 / F ^ 2) * d s + cf * o s + tauBar * l s
  have cmk : ∀ {c₁ c₂ d o l}, (∀ k, Continuous (c₁ k)) → (∀ k, Continuous (c₂ k)) →
      Continuous d → Continuous o → Continuous l → Continuous (mk c₁ c₂ d o l) :=
    fun h₁ h₂ hd ho hl ↦ ((((continuous_finsetSum _ fun j _ ↦ (h₁ j).mul (cWx (n - j))).add
      (continuous_finsetSum _ fun j _ ↦ (h₂ j).mul (cWy (n - j)))).add
      (continuous_const.mul hd)).add (continuous_const.mul ho)).add (continuous_const.mul hl)
  have ca₀ := cmk cU₀ cV₀ cdh₀ cO₀ cW₀
  have cax := cmk cUx cVx cdhx cOx (cWx n)
  have cay := cmk cUy cVy cdhy cOy (cWy n)
  have hdx_w : ∀ k ≤ n, ∀ x y t, dx (fun x' y' ↦ w k x' y' t) x y = Wx k t := fun k hk x y t ↦ by
    rw [show (fun x' y' ↦ w k x' y' t) = fun x' y' ↦ W₀ k t + Wx k t * x' + Wy k t * y' from
      funext fun x' ↦ funext fun y' ↦ hW k hk x' y' t, dx_affine]
  have hdy_w : ∀ k ≤ n, ∀ x y t, dy (fun x' y' ↦ w k x' y' t) x y = Wy k t := fun k hk x y t ↦ by
    rw [show (fun x' y' ↦ w k x' y' t) = fun x' y' ↦ W₀ k t + Wx k t * x' + Wy k t * y' from
      funext fun x' ↦ funext fun y' ↦ hW k hk x' y' t, dy_affine]
  refine ⟨fun t ↦ -∫ s in (0 : ℝ)..t, mk U₀ V₀ dh₀ O₀ (W₀ n) s,
    fun t ↦ -∫ s in (0 : ℝ)..t, mk Ux Vx dhx Ox (Wx n) s,
    fun t ↦ -∫ s in (0 : ℝ)..t, mk Uy Vy dhy Oy (Wy n) s,
    continuous_neg_integral ca₀, continuous_neg_integral cax, continuous_neg_integral cay,
    fun x y t ↦ ?_⟩
  rw [hstep x y t, ← integral_affine_basis ca₀ cax cay x y t]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [adomianPoly_affine_const hU (g₀ := Wx) hdx_w x y s,
    adomianPoly_affine_const hV (g₀ := Wy) hdy_w x y s, hdh x y s, hO x y s, hW n le_rfl x y s]
  dsimp only [mk]; ring

private lemma dx_adomianPoly_affine_quad {f q : ℕ → ℝ → ℝ → ℝ → ℝ}
    {f₀ fx fy q₀ qx qy qxx qyy qxy : ℕ → ℝ → ℝ} {n : ℕ}
    (hf₀ : ∀ k, Continuous (f₀ k)) (hfx : ∀ k, Continuous (fx k)) (hfy : ∀ k, Continuous (fy k))
    (hq₀ : ∀ k, Continuous (q₀ k)) (hqx : ∀ k, Continuous (qx k)) (hqy : ∀ k, Continuous (qy k))
    (hqxx : ∀ k, Continuous (qxx k)) (hqyy : ∀ k, Continuous (qyy k))
    (hqxy : ∀ k, Continuous (qxy k))
    (hf : ∀ k ≤ n, ∀ x y t, f k x y t = f₀ k t + fx k t * x + fy k t * y)
    (hq : ∀ k ≤ n, ∀ x y t, q k x y t = q₀ k t + qx k t * x + qy k t * y +
      (1 / 2) * qxx k t * x ^ 2 + (1 / 2) * qyy k t * y ^ 2 + qxy k t * x * y) :
    ∃ c₀ cx cy cxx cyy cxy : ℝ → ℝ, Continuous c₀ ∧ Continuous cx ∧ Continuous cy ∧
      Continuous cxx ∧ Continuous cyy ∧ Continuous cxy ∧
      ∀ x y s, dx (fun x' y' ↦ adomianPoly f q n x' y' s) x y = c₀ s + cx s * x + cy s * y +
        (1 / 2) * cxx s * x ^ 2 + (1 / 2) * cyy s * y ^ 2 + cxy s * x * y := by
  let d₀ : ℕ → ℝ → ℝ := fun j s ↦ fx j s * q₀ (n - j) s + f₀ j s * qx (n - j) s
  let dx' : ℕ → ℝ → ℝ := fun j s ↦ 2 * fx j s * qx (n - j) s + f₀ j s * qxx (n - j) s
  let dy' : ℕ → ℝ → ℝ := fun j s ↦
    fx j s * qy (n - j) s + fy j s * qx (n - j) s + f₀ j s * qxy (n - j) s
  let dxx : ℕ → ℝ → ℝ := fun j s ↦ 3 * fx j s * qxx (n - j) s
  let dyy : ℕ → ℝ → ℝ := fun j s ↦ fx j s * qyy (n - j) s + 2 * fy j s * qxy (n - j) s
  let dxy : ℕ → ℝ → ℝ := fun j s ↦ 2 * fx j s * qxy (n - j) s + fy j s * qxx (n - j) s
  refine ⟨fun s ↦ ∑ j ∈ Finset.range (n + 1), d₀ j s,
    fun s ↦ ∑ j ∈ Finset.range (n + 1), dx' j s, fun s ↦ ∑ j ∈ Finset.range (n + 1), dy' j s,
    fun s ↦ ∑ j ∈ Finset.range (n + 1), dxx j s, fun s ↦ ∑ j ∈ Finset.range (n + 1), dyy j s,
    fun s ↦ ∑ j ∈ Finset.range (n + 1), dxy j s,
    continuous_finsetSum _ fun j _ ↦ ((hfx j).mul (hq₀ (n - j))).add ((hf₀ j).mul (hqx (n - j))),
    continuous_finsetSum _ fun j _ ↦
      ((continuous_const.mul (hfx j)).mul (hqx (n - j))).add ((hf₀ j).mul (hqxx (n - j))),
    continuous_finsetSum _ fun j _ ↦ (((hfx j).mul (hqy (n - j))).add
      ((hfy j).mul (hqx (n - j)))).add ((hf₀ j).mul (hqxy (n - j))),
    continuous_finsetSum _ fun j _ ↦ (continuous_const.mul (hfx j)).mul (hqxx (n - j)),
    continuous_finsetSum _ fun j _ ↦
      ((hfx j).mul (hqyy (n - j))).add ((continuous_const.mul (hfy j)).mul (hqxy (n - j))),
    continuous_finsetSum _ fun j _ ↦
      ((continuous_const.mul (hfx j)).mul (hqxy (n - j))).add ((hfy j).mul (hqxx (n - j))),
    fun x y s ↦ ?_⟩
  have hfg : ∀ j ∈ Finset.range (n + 1), (fun a b ↦ f j a b s * q (n - j) a b s) = fun a b ↦
      (f₀ j s + fx j s * a + fy j s * b) * (q₀ (n - j) s + qx (n - j) s * a + qy (n - j) s * b +
        (1 / 2) * qxx (n - j) s * a ^ 2 + (1 / 2) * qyy (n - j) s * b ^ 2 +
        qxy (n - j) s * a * b) := fun j hj ↦ funext fun a ↦ funext fun b ↦ by
    rw [hf j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) a b s,
      hq (n - j) (Nat.sub_le n j) a b s]
  have hdiff : ∀ j ∈ Finset.range (n + 1),
      DifferentiableAt ℝ (fun a ↦ f j a y s * q (n - j) a y s) x := fun j hj ↦ by
    rw [funext fun a ↦ congrFun (congrFun (hfg j hj) a) y]
    exact (differentiableAt_affine_x _ _ _ x y).mul (differentiableAt_quad_x _ _ _ _ _ _ x y)
  rw [funext fun x' ↦ funext fun y' ↦ adomianPoly_apply f q n x' y' s, dx_sum _ _ x y hdiff]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hfg j hj, dx_affine_mul_quad]

private lemma dy_adomianPoly_affine_quad {f q : ℕ → ℝ → ℝ → ℝ → ℝ}
    {f₀ fx fy q₀ qx qy qxx qyy qxy : ℕ → ℝ → ℝ} {n : ℕ}
    (hf₀ : ∀ k, Continuous (f₀ k)) (hfx : ∀ k, Continuous (fx k)) (hfy : ∀ k, Continuous (fy k))
    (hq₀ : ∀ k, Continuous (q₀ k)) (hqx : ∀ k, Continuous (qx k)) (hqy : ∀ k, Continuous (qy k))
    (hqxx : ∀ k, Continuous (qxx k)) (hqyy : ∀ k, Continuous (qyy k))
    (hqxy : ∀ k, Continuous (qxy k))
    (hf : ∀ k ≤ n, ∀ x y t, f k x y t = f₀ k t + fx k t * x + fy k t * y)
    (hq : ∀ k ≤ n, ∀ x y t, q k x y t = q₀ k t + qx k t * x + qy k t * y +
      (1 / 2) * qxx k t * x ^ 2 + (1 / 2) * qyy k t * y ^ 2 + qxy k t * x * y) :
    ∃ c₀ cx cy cxx cyy cxy : ℝ → ℝ, Continuous c₀ ∧ Continuous cx ∧ Continuous cy ∧
      Continuous cxx ∧ Continuous cyy ∧ Continuous cxy ∧
      ∀ x y s, dy (fun x' y' ↦ adomianPoly f q n x' y' s) x y = c₀ s + cx s * x + cy s * y +
        (1 / 2) * cxx s * x ^ 2 + (1 / 2) * cyy s * y ^ 2 + cxy s * x * y := by
  obtain ⟨d₀, dy', dx', dyy, dxx, dxy, h0, h1, h2, h3, h4, h5, hdx⟩ :=
    dx_adomianPoly_affine_quad (f := fun k a b r ↦ f k b a r) (q := fun k a b r ↦ q k b a r)
      hf₀ hfy hfx hq₀ hqy hqx hqyy hqxx hqxy
      (fun k hk x y t ↦ by rw [hf k hk y x t]; ring)
      (fun k hk x y t ↦ by rw [hq k hk y x t]; ring)
  refine ⟨d₀, dx', dy', dxx, dyy, dxy, h0, h2, h1, h4, h3, h5, fun x y s ↦ ?_⟩
  rw [show dy (fun x' y' ↦ adomianPoly f q n x' y' s) x y =
      dx (fun y' x' ↦ adomianPoly (fun k a b r ↦ f k b a r)
        (fun k a b r ↦ q k b a r) n y' x' s) y x by
    simp only [dy_apply, dx_apply, adomianPoly_apply], hdx y x s]; ring

/-! ### 2. Structural induction: polynomial invariance of the Adomian sequence -/

/-- If `u₀, v₀` are spatially affine and `h₀` is spatially quadratic, then every component
`(uSeq n, vSeq n, hSeq n)` of an Adomian sequence for `idealTopography D₀ L l` remains spatially
affine in `(uSeq n, vSeq n)` and spatially quadratic in `hSeq n` with continuous time-dependent
coefficients. -/
theorem admSeq_poly_of_initial
    (F fBar tauBar D₀ L l : ℝ) {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (idealTopography D₀ L l) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ∃ a₀ ax ay : ℝ, ∀ x y, u₀ x y = a₀ + ax * x + ay * y)
    (hv₀ : ∃ b₀ bx by_ : ℝ, ∀ x y, v₀ x y = b₀ + bx * x + by_ * y)
    (hh₀ : ∃ c₀ cx cy cxx cyy cxy : ℝ, ∀ x y,
      h₀ x y = c₀ + cx * x + cy * y +
        (1 / 2) * cxx * x ^ 2 + (1 / 2) * cyy * y ^ 2 + cxy * x * y)
    (n : ℕ) :
    ∃ u₀t uxt uyt v₀t vxt vyt h₀t hxt hyt hxxt hyyt hxyt : ℝ → ℝ,
      Continuous u₀t ∧ Continuous uxt ∧ Continuous uyt ∧
      Continuous v₀t ∧ Continuous vxt ∧ Continuous vyt ∧
      Continuous h₀t ∧ Continuous hxt ∧ Continuous hyt ∧
      Continuous hxxt ∧ Continuous hyyt ∧ Continuous hxyt ∧
      (∀ x y t,
        uSeq n x y t = u₀t t + uxt t * x + uyt t * y ∧
        vSeq n x y t = v₀t t + vxt t * x + vyt t * y ∧
        hSeq n x y t = h₀t t + hxt t * x + hyt t * y +
          (1 / 2) * hxxt t * x ^ 2 + (1 / 2) * hyyt t * y ^ 2 + hxyt t * x * y) := by
  obtain ⟨a₀, ax, ay, hu₀_eq⟩ := hu₀
  obtain ⟨b₀, bx, by_, hv₀_eq⟩ := hv₀
  obtain ⟨c₀, cx, cy, cxx, cyy, cxy, hh₀_eq⟩ := hh₀
  rw [isADMSeq_iff] at hadm
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      refine ⟨fun _ ↦ a₀, fun _ ↦ ax, fun _ ↦ ay, fun _ ↦ b₀, fun _ ↦ bx, fun _ ↦ by_,
        fun _ ↦ c₀, fun _ ↦ cx, fun _ ↦ cy, fun _ ↦ cxx, fun _ ↦ cyy, fun _ ↦ cxy,
        continuous_const, continuous_const, continuous_const, continuous_const,
        continuous_const, continuous_const, continuous_const, continuous_const,
        continuous_const, continuous_const, continuous_const, continuous_const, fun x y t ↦ ?_⟩
      obtain ⟨hu, hv, hh⟩ := hadm.1 x y t; rw [hu, hv, hh]
      exact ⟨hu₀_eq x y, hv₀_eq x y, hh₀_eq x y⟩
    | succ n =>
      have h_all : ∀ k : ℕ, ∃ u₀t uxt uyt v₀t vxt vyt h₀t hxt hyt hxxt hyyt hxyt : ℝ → ℝ,
          Continuous u₀t ∧ Continuous uxt ∧ Continuous uyt ∧ Continuous v₀t ∧ Continuous vxt ∧
          Continuous vyt ∧ Continuous h₀t ∧ Continuous hxt ∧ Continuous hyt ∧ Continuous hxxt ∧
          Continuous hyyt ∧ Continuous hxyt ∧ (k ≤ n → ∀ x y t,
            uSeq k x y t = u₀t t + uxt t * x + uyt t * y ∧
            vSeq k x y t = v₀t t + vxt t * x + vyt t * y ∧
            hSeq k x y t = h₀t t + hxt t * x + hyt t * y +
              (1 / 2) * hxxt t * x ^ 2 + (1 / 2) * hyyt t * y ^ 2 + hxyt t * x * y) := fun k ↦ by
        by_cases hk : k ≤ n
        · obtain ⟨a, b, c, d, e, f, g, i, j, p, q, r, ca, cb, cc, cd, ce, cf, cg, ci, cj,
            cp, cq, cr, heq⟩ := ih k (Nat.lt_succ_of_le hk)
          exact ⟨a, b, c, d, e, f, g, i, j, p, q, r,
            ca, cb, cc, cd, ce, cf, cg, ci, cj, cp, cq, cr, fun _ ↦ heq⟩
        · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, continuous_const, continuous_const,
            continuous_const, continuous_const, continuous_const, continuous_const,
            continuous_const, continuous_const, continuous_const, continuous_const,
            continuous_const, continuous_const, fun hkn ↦ absurd hkn hk⟩
      choose U₀ Ux Uy V₀ Vx Vy H₀ Hx Hy Hxx Hyy Hxy
        cU₀ cUx cUy cV₀ cVx cVy cH₀ cHx cHy cHxx cHyy cHxy hform using h_all
      have hU : ∀ k ≤ n, ∀ x y t, uSeq k x y t = U₀ k t + Ux k t * x + Uy k t * y :=
        fun k hk x y t ↦ (hform k hk x y t).1
      have hV : ∀ k ≤ n, ∀ x y t, vSeq k x y t = V₀ k t + Vx k t * x + Vy k t * y :=
        fun k hk x y t ↦ (hform k hk x y t).2.1
      have hH : ∀ k ≤ n, ∀ x y t, hSeq k x y t = H₀ k t + Hx k t * x + Hy k t * y +
          (1 / 2) * Hxx k t * x ^ 2 + (1 / 2) * Hyy k t * y ^ 2 + Hxy k t * x * y :=
        fun k hk x y t ↦ (hform k hk x y t).2.2
      have hH_fun : ∀ s, (fun x' y' ↦ hSeq n x' y' s) = fun x' y' ↦ H₀ n s + Hx n s * x' +
          Hy n s * y' + (1 / 2) * Hxx n s * x' ^ 2 + (1 / 2) * Hyy n s * y' ^ 2 +
          Hxy n s * x' * y' := fun s ↦ funext fun x' ↦ funext fun y' ↦ hH n le_rfl x' y' s
      obtain ⟨u₀t, uxt, uyt, cu₀t, cuxt, cuyt, hu_poly⟩ := vel_step_affine F (-fBar) tauBar
        (uSeq (n + 1)) (fun x y s ↦ dx (fun x' y' ↦ hSeq n x' y' s) x y) cU₀ cUx cUy cV₀ cVx cVy
        (cU₀ n) cUx cUy (cV₀ n) (cVx n) (cVy n) (cHx n) (cHxx n) (cHxy n)
        hU hV hU (hV n le_rfl) (fun x y s ↦ by rw [hH_fun s, dx_quad]) fun x y t ↦ by
          rw [(hadm.2 n x y t).1]; congr 1
          exact intervalIntegral.integral_congr fun s _ ↦ by ring
      obtain ⟨v₀t, vxt, vyt, cv₀t, cvxt, cvyt, hv_poly⟩ := vel_step_affine F fBar tauBar
        (vSeq (n + 1)) (fun x y s ↦ dy (fun x' y' ↦ hSeq n x' y' s) x y) cU₀ cUx cUy cV₀ cVx cVy
        (cV₀ n) cVx cVy (cU₀ n) (cUx n) (cUy n) (cHy n) (cHxy n) (cHyy n)
        hU hV hV (hU n le_rfl) (fun x y s ↦ by rw [hH_fun s, dy_quad])
        fun x y t ↦ (hadm.2 n x y t).2.1
      obtain ⟨p₀, px, py, pxx, pyy, pxy, cp₀, cpx, cpy, cpxx, cpyy, cpxy, hp⟩ :=
        dx_adomianPoly_affine_quad cU₀ cUx cUy cH₀ cHx cHy cHxx cHyy cHxy hU hH
      obtain ⟨q₀, qx, qy, qxx, qyy, qxy, cq₀, cqx, cqy, cqxx, cqyy, cqxy, hq⟩ :=
        dy_adomianPoly_affine_quad cV₀ cVx cVy cH₀ cHx cHy cHxx cHyy cHxy hV hH
      let Dxx : ℝ := -2 * D₀ / L ^ 2; let Dyy : ℝ := -2 * D₀ / l ^ 2
      let ah₀ : ℝ → ℝ := fun s ↦ p₀ s + q₀ s + Ux n s * D₀ + Vy n s * D₀
      let ahx : ℝ → ℝ := fun s ↦ px s + qx s + U₀ n s * Dxx
      let ahy : ℝ → ℝ := fun s ↦ py s + qy s + V₀ n s * Dyy
      let ahxx : ℝ → ℝ := fun s ↦ pxx s + qxx s + 3 * Ux n s * Dxx + Vy n s * Dxx
      let ahyy : ℝ → ℝ := fun s ↦ pyy s + qyy s + Ux n s * Dyy + 3 * Vy n s * Dyy
      let ahxy : ℝ → ℝ := fun s ↦ pxy s + qxy s + Uy n s * Dxx + Vx n s * Dyy
      have cah₀ : Continuous ah₀ := by fun_prop
      have cahx : Continuous ahx := by fun_prop
      have cahy : Continuous ahy := by fun_prop
      have cahxx : Continuous ahxx := by fun_prop
      have cahyy : Continuous ahyy := by fun_prop
      have cahxy : Continuous ahxy := by fun_prop
      refine ⟨u₀t, uxt, uyt, v₀t, vxt, vyt, fun t ↦ -∫ s in (0 : ℝ)..t, ah₀ s,
        fun t ↦ -∫ s in (0 : ℝ)..t, ahx s, fun t ↦ -∫ s in (0 : ℝ)..t, ahy s,
        fun t ↦ -∫ s in (0 : ℝ)..t, ahxx s, fun t ↦ -∫ s in (0 : ℝ)..t, ahyy s,
        fun t ↦ -∫ s in (0 : ℝ)..t, ahxy s, cu₀t, cuxt, cuyt, cv₀t, cvxt, cvyt,
        continuous_neg_integral cah₀, continuous_neg_integral cahx, continuous_neg_integral cahy,
        continuous_neg_integral cahxx, continuous_neg_integral cahyy,
        continuous_neg_integral cahxy, fun x y t ↦ ?_⟩
      refine ⟨hu_poly x y t, hv_poly x y t, ?_⟩
      rw [(hadm.2 n x y t).2.2, ← integral_quad_basis cah₀ cahx cahy cahxx cahyy cahxy x y t]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hD : ∀ x' y', idealTopography D₀ L l x' y' = D₀ + 0 * x' + 0 * y' +
          (1 / 2) * Dxx * x' ^ 2 + (1 / 2) * Dyy * y' ^ 2 + 0 * x' * y' :=
        fun x' y' ↦ by rw [idealTopography_apply]; dsimp [Dxx, Dyy]; ring
      have mkD : ∀ {f : ℝ → ℝ → ℝ} {a₀ ax ay : ℝ}, (∀ x' y', f x' y' = a₀ + ax * x' + ay * y') →
          (fun x' y' ↦ f x' y' * idealTopography D₀ L l x' y') = fun x' y' ↦
            (a₀ + ax * x' + ay * y') * (D₀ + 0 * x' + 0 * y' +
              (1 / 2) * Dxx * x' ^ 2 + (1 / 2) * Dyy * y' ^ 2 + 0 * x' * y') :=
        fun hf ↦ funext fun x' ↦ funext fun y' ↦ by rw [hf x' y', hD]
      rw [hp x y s, hq x y s, mkD (hU n le_rfl · · s), mkD (hV n le_rfl · · s),
        dx_affine_mul_quad, dy_affine_mul_quad]
      dsimp only [ah₀, ahx, ahy, ahxx, ahyy, ahxy]; ring

/-! ### 3. Lemma 1 (`ADM:PartialDerivativeCoeffLemma`) -/

/-- All components `(uSeq n, vSeq n, hSeq n)` (`n : ℕ`) of an Adomian sequence over
`idealTopography D₀ L l` inherit vanishing second spatial partials on `(uSeq n, vSeq n)` and
vanishing third spatial partials on `hSeq n` from `PartialDerivIC_x_Cond`–
`PartialDerivIC_mixedxy_Cond`. -/
theorem lemma1_partialDeriv_coeff_all
    (F fBar tauBar D₀ L l : ℝ) {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (idealTopography D₀ L l) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ContDiff ℝ 2 (Function.uncurry u₀)) (hv₀ : ContDiff ℝ 2 (Function.uncurry v₀))
    (hh₀ : ContDiff ℝ 3 (Function.uncurry h₀))
    (hu₀xx : ∀ x y, dx (dx u₀) x y = 0) (hv₀xx : ∀ x y, dx (dx v₀) x y = 0)
    (hh₀xxx : ∀ x y, dx (dx (dx h₀)) x y = 0)
    (hu₀yy : ∀ x y, dy (dy u₀) x y = 0) (hv₀yy : ∀ x y, dy (dy v₀) x y = 0)
    (hh₀yyy : ∀ x y, dy (dy (dy h₀)) x y = 0)
    (hu₀xy : ∀ x y, dx (dy u₀) x y = 0) (hv₀xy : ∀ x y, dx (dy v₀) x y = 0)
    (hh₀xxy : ∀ x y, dx (dx (dy h₀)) x y = 0) (hh₀xyy : ∀ x y, dx (dy (dy h₀)) x y = 0) :
    ∀ n : ℕ, ∀ x y t : ℝ,
      dx (dx (fun a b ↦ uSeq n a b t)) x y = 0 ∧ dx (dx (fun a b ↦ vSeq n a b t)) x y = 0 ∧
      dx (dx (dx (fun a b ↦ hSeq n a b t))) x y = 0 ∧
      dy (dy (fun a b ↦ uSeq n a b t)) x y = 0 ∧ dy (dy (fun a b ↦ vSeq n a b t)) x y = 0 ∧
      dy (dy (dy (fun a b ↦ hSeq n a b t))) x y = 0 ∧
      dx (dy (fun a b ↦ uSeq n a b t)) x y = 0 ∧ dx (dy (fun a b ↦ vSeq n a b t)) x y = 0 ∧
      dx (dx (dy (fun a b ↦ hSeq n a b t))) x y = 0 ∧
      dx (dy (dy (fun a b ↦ hSeq n a b t))) x y = 0 := by
  intro n x y t
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hpoly⟩ := admSeq_poly_of_initial F fBar tauBar D₀ L l hadm
    (eq_affine_of_second_partials_eq_zero hu₀ hu₀xx hu₀yy hu₀xy)
    (eq_affine_of_second_partials_eq_zero hv₀ hv₀xx hv₀yy hv₀xy)
    (eq_quadratic_of_third_partials_eq_zero hh₀ hh₀xxx hh₀yyy hh₀xxy hh₀xyy) n
  have pu := partials_affine_eq_zero (fun a b ↦ (hpoly a b t).1) x y
  have pv := partials_affine_eq_zero (fun a b ↦ (hpoly a b t).2.1) x y
  have ph := partials_quad_eq_zero (fun a b ↦ (hpoly a b t).2.2) x y
  exact ⟨pu.1, pv.1, ph.1, pu.2.1, pv.2.1, ph.2.1, pu.2.2, pv.2.2, ph.2.2.1, ph.2.2.2⟩

/-- Lemma 1 (`ADM:PartialDerivativeCoeffLemma`, `PartialDeriv_x_Cond`–
`PartialDeriv_mixedxy_Cond`): for every positive order `n : ℕ` (`0 < n`), the Adomian components
`uSeq n`, `vSeq n`, `hSeq n` satisfy the vanishing second- and third-order spatial partial
derivative conditions. -/
theorem lemma1_partialDeriv_coeff
    (F fBar tauBar D₀ L l : ℝ) {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (idealTopography D₀ L l) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ContDiff ℝ 2 (Function.uncurry u₀)) (hv₀ : ContDiff ℝ 2 (Function.uncurry v₀))
    (hh₀ : ContDiff ℝ 3 (Function.uncurry h₀))
    (hu₀xx : ∀ x y, dx (dx u₀) x y = 0) (hv₀xx : ∀ x y, dx (dx v₀) x y = 0)
    (hh₀xxx : ∀ x y, dx (dx (dx h₀)) x y = 0)
    (hu₀yy : ∀ x y, dy (dy u₀) x y = 0) (hv₀yy : ∀ x y, dy (dy v₀) x y = 0)
    (hh₀yyy : ∀ x y, dy (dy (dy h₀)) x y = 0)
    (hu₀xy : ∀ x y, dx (dy u₀) x y = 0) (hv₀xy : ∀ x y, dx (dy v₀) x y = 0)
    (hh₀xxy : ∀ x y, dx (dx (dy h₀)) x y = 0) (hh₀xyy : ∀ x y, dx (dy (dy h₀)) x y = 0) :
    ∀ n : ℕ, 0 < n → ∀ x y t : ℝ,
      dx (dx (fun a b ↦ uSeq n a b t)) x y = 0 ∧ dx (dx (fun a b ↦ vSeq n a b t)) x y = 0 ∧
      dx (dx (dx (fun a b ↦ hSeq n a b t))) x y = 0 ∧
      dy (dy (fun a b ↦ uSeq n a b t)) x y = 0 ∧ dy (dy (fun a b ↦ vSeq n a b t)) x y = 0 ∧
      dy (dy (dy (fun a b ↦ hSeq n a b t))) x y = 0 ∧
      dx (dy (fun a b ↦ uSeq n a b t)) x y = 0 ∧ dx (dy (fun a b ↦ vSeq n a b t)) x y = 0 ∧
      dx (dx (dy (fun a b ↦ hSeq n a b t))) x y = 0 ∧
      dx (dy (dy (fun a b ↦ hSeq n a b t))) x y = 0 :=
  fun n _ ↦ lemma1_partialDeriv_coeff_all F fBar tauBar D₀ L l hadm hu₀ hv₀ hh₀
    hu₀xx hv₀xx hh₀xxx hu₀yy hv₀yy hh₀yyy hu₀xy hv₀xy hh₀xxy hh₀xyy n

/-! ### 4. Theorem 1 (`thm:ADM_Ansatz_Connection`) and partial sums (`eq:partial_sum`) -/

/-- Restricted Theorem 1 (`thm:ADM_Ansatz_Connection` on a time domain `T : Set ℝ`): under
`PartialDerivIC_x_Cond`–`PartialDerivIC_mixedxy_Cond` and pointwise summability of the Adomian
series on `T`, at every `t ∈ T` the summed fields `(u, v, h)` are `C²`/`C³` in `(x, y)`, satisfy
the vanishing higher spatial partial derivative conditions, and admit the spatially
affine/quadratic ansatz representation. -/
theorem thm1_adm_ansatz_connection_on
    (F fBar tauBar D₀ L l : ℝ) {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ} (T : Set ℝ)
    (hadm : IsADMSeq F fBar tauBar (idealTopography D₀ L l) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ContDiff ℝ 2 (Function.uncurry u₀)) (hv₀ : ContDiff ℝ 2 (Function.uncurry v₀))
    (hh₀ : ContDiff ℝ 3 (Function.uncurry h₀))
    (hu₀xx : ∀ x y, dx (dx u₀) x y = 0) (hv₀xx : ∀ x y, dx (dx v₀) x y = 0)
    (hh₀xxx : ∀ x y, dx (dx (dx h₀)) x y = 0)
    (hu₀yy : ∀ x y, dy (dy u₀) x y = 0) (hv₀yy : ∀ x y, dy (dy v₀) x y = 0)
    (hh₀yyy : ∀ x y, dy (dy (dy h₀)) x y = 0)
    (hu₀xy : ∀ x y, dx (dy u₀) x y = 0) (hv₀xy : ∀ x y, dx (dy v₀) x y = 0)
    (hh₀xxy : ∀ x y, dx (dx (dy h₀)) x y = 0) (hh₀xyy : ∀ x y, dx (dy (dy h₀)) x y = 0)
    (hsu : ∀ x y t, t ∈ T → Summable (fun n ↦ uSeq n x y t))
    (hsv : ∀ x y t, t ∈ T → Summable (fun n ↦ vSeq n x y t))
    (hsh : ∀ x y t, t ∈ T → Summable (fun n ↦ hSeq n x y t)) :
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, uSeq n x y t
    let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, vSeq n x y t
    let h : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, hSeq n x y t
    (∀ t ∈ T,
      ContDiff ℝ 2 (Function.uncurry fun a b ↦ u a b t) ∧
      ContDiff ℝ 2 (Function.uncurry fun a b ↦ v a b t) ∧
      ContDiff ℝ 3 (Function.uncurry fun a b ↦ h a b t)) ∧
    (∀ x y t, t ∈ T →
      dx (dx (fun a b ↦ u a b t)) x y = 0 ∧ dy (dy (fun a b ↦ u a b t)) x y = 0 ∧
      dx (dy (fun a b ↦ u a b t)) x y = 0) ∧
    (∀ x y t, t ∈ T →
      dx (dx (fun a b ↦ v a b t)) x y = 0 ∧ dy (dy (fun a b ↦ v a b t)) x y = 0 ∧
      dx (dy (fun a b ↦ v a b t)) x y = 0) ∧
    (∀ x y t, t ∈ T →
      dx (dx (dx (fun a b ↦ h a b t))) x y = 0 ∧
      dx (dx (dy (fun a b ↦ h a b t))) x y = 0 ∧
      dx (dy (dy (fun a b ↦ h a b t))) x y = 0 ∧ dy (dy (dy (fun a b ↦ h a b t))) x y = 0) ∧
    (∃ u₀t uxt uyt v₀t vxt vyt h₀t hxt hyt hxxt hyyt hxyt : ℝ → ℝ, ∀ x y t, t ∈ T →
      u x y t = u₀t t + uxt t * x + uyt t * y ∧ v x y t = v₀t t + vxt t * x + vyt t * y ∧
      h x y t = h₀t t + hxt t * x + hyt t * y +
        (1 / 2) * hxxt t * x ^ 2 + (1 / 2) * hyyt t * y ^ 2 + hxyt t * x * y) := by
  have hpoly : ∀ n : ℕ, ∃ u₀t uxt uyt v₀t vxt vyt h₀t hxt hyt hxxt hyyt hxyt : ℝ → ℝ,
      ∀ x y t, uSeq n x y t = u₀t t + uxt t * x + uyt t * y ∧
        vSeq n x y t = v₀t t + vxt t * x + vyt t * y ∧
        hSeq n x y t = h₀t t + hxt t * x + hyt t * y +
          (1 / 2) * hxxt t * x ^ 2 + (1 / 2) * hyyt t * y ^ 2 + hxyt t * x * y := fun n ↦ by
    obtain ⟨u₀t, uxt, uyt, v₀t, vxt, vyt, h₀t, hxt, hyt, hxxt, hyyt, hxyt,
      _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ := admSeq_poly_of_initial F fBar tauBar D₀ L l hadm
      (eq_affine_of_second_partials_eq_zero hu₀ hu₀xx hu₀yy hu₀xy)
      (eq_affine_of_second_partials_eq_zero hv₀ hv₀xx hv₀yy hv₀xy)
      (eq_quadratic_of_third_partials_eq_zero hh₀ hh₀xxx hh₀yyy hh₀xxy hh₀xyy) n
    exact ⟨u₀t, uxt, uyt, v₀t, vxt, vyt, h₀t, hxt, hyt, hxxt, hyyt, hxyt, heq⟩
  choose U₀ Ux Uy V₀ Vx Vy H₀ Hx Hy Hxx Hyy Hxy hcomp using hpoly
  have sm : ∀ {f : ℕ → ℝ → ℝ → ℝ → ℝ} {a₀ ax ay : ℕ → ℝ → ℝ},
      (∀ x y t, t ∈ T → Summable (fun n ↦ f n x y t)) →
      (∀ n x y t, f n x y t = a₀ n t + ax n t * x + ay n t * y) →
      (∀ t ∈ T, Summable (fun n ↦ a₀ n t)) ∧ (∀ t ∈ T, Summable (fun n ↦ ax n t)) ∧
        (∀ t ∈ T, Summable (fun n ↦ ay n t)) := fun hs hf ↦
    ⟨fun t ht ↦ by convert hs 0 0 t ht using 1; ext n; linarith [hf n 0 0 t],
     fun t ht ↦ by
       convert (hs 1 0 t ht).sub (hs 0 0 t ht) using 1; ext n
       linarith [hf n 0 0 t, hf n 1 0 t],
     fun t ht ↦ by
       convert (hs 0 1 t ht).sub (hs 0 0 t ht) using 1; ext n
       linarith [hf n 0 0 t, hf n 0 1 t]⟩
  obtain ⟨sU₀, sUx, sUy⟩ := sm hsu fun n x y t ↦ (hcomp n x y t).1
  obtain ⟨sV₀, sVx, sVy⟩ := sm hsv fun n x y t ↦ (hcomp n x y t).2.1
  have sH₀ : ∀ t ∈ T, Summable (fun n ↦ H₀ n t) :=
    fun t ht ↦ by convert hsh 0 0 t ht using 1; ext n; linarith [(hcomp n 0 0 t).2.2]
  have sHx : ∀ t ∈ T, Summable (fun n ↦ Hx n t) := fun t ht ↦ by
    convert ((hsh 1 0 t ht).sub (hsh (-1) 0 t ht)).mul_left (1 / 2) using 1; ext n
    linarith [(hcomp n 1 0 t).2.2, (hcomp n (-1) 0 t).2.2]
  have sHy : ∀ t ∈ T, Summable (fun n ↦ Hy n t) := fun t ht ↦ by
    convert ((hsh 0 1 t ht).sub (hsh 0 (-1) t ht)).mul_left (1 / 2) using 1; ext n
    linarith [(hcomp n 0 1 t).2.2, (hcomp n 0 (-1) t).2.2]
  have sHxx : ∀ t ∈ T, Summable (fun n ↦ Hxx n t) := fun t ht ↦ by
    convert ((hsh 1 0 t ht).add (hsh (-1) 0 t ht)).sub ((hsh 0 0 t ht).mul_left 2) using 1; ext n
    linarith [(hcomp n 0 0 t).2.2, (hcomp n 1 0 t).2.2, (hcomp n (-1) 0 t).2.2]
  have sHyy : ∀ t ∈ T, Summable (fun n ↦ Hyy n t) := fun t ht ↦ by
    convert ((hsh 0 1 t ht).add (hsh 0 (-1) t ht)).sub ((hsh 0 0 t ht).mul_left 2) using 1; ext n
    linarith [(hcomp n 0 0 t).2.2, (hcomp n 0 1 t).2.2, (hcomp n 0 (-1) t).2.2]
  have sHxy : ∀ t ∈ T, Summable (fun n ↦ Hxy n t) := fun t ht ↦ by
    convert (((hsh 1 1 t ht).sub (hsh 1 0 t ht)).sub (hsh 0 1 t ht)).add (hsh 0 0 t ht) using 1
    ext n
    linarith [(hcomp n 0 0 t).2.2, (hcomp n 1 0 t).2.2,
      (hcomp n 0 1 t).2.2, (hcomp n 1 1 t).2.2]
  have hlin : ∀ {f : ℕ → ℝ → ℝ → ℝ → ℝ} {a₀ ax ay : ℕ → ℝ → ℝ},
      (∀ t ∈ T, Summable (fun n ↦ a₀ n t)) → (∀ t ∈ T, Summable (fun n ↦ ax n t)) →
      (∀ t ∈ T, Summable (fun n ↦ ay n t)) →
      (∀ n x y t, f n x y t = a₀ n t + ax n t * x + ay n t * y) → ∀ x y t, t ∈ T →
      (∑' n, f n x y t) = (∑' n, a₀ n t) + (∑' n, ax n t) * x + (∑' n, ay n t) * y :=
    fun {f a₀ ax ay} h0 hx hy hf x y t ht ↦ by
      have heq : (fun n ↦ f n x y t) = fun n ↦ a₀ n t + ax n t * x + ay n t * y :=
        funext fun n ↦ hf n x y t
      rw [heq, ((h0 t ht).add ((hx t ht).mul_right x)).tsum_add ((hy t ht).mul_right y),
        (h0 t ht).tsum_add ((hx t ht).mul_right x), tsum_mul_right, tsum_mul_right]
  have hansatz : ∀ x y t, t ∈ T →
      (∑' n, uSeq n x y t) = (∑' n, U₀ n t) + (∑' n, Ux n t) * x + (∑' n, Uy n t) * y ∧
      (∑' n, vSeq n x y t) = (∑' n, V₀ n t) + (∑' n, Vx n t) * x + (∑' n, Vy n t) * y ∧
      (∑' n, hSeq n x y t) = (∑' n, H₀ n t) + (∑' n, Hx n t) * x + (∑' n, Hy n t) * y +
        (1 / 2) * (∑' n, Hxx n t) * x ^ 2 + (1 / 2) * (∑' n, Hyy n t) * y ^ 2 +
        (∑' n, Hxy n t) * x * y := fun x y t ht ↦ by
    refine ⟨hlin sU₀ sUx sUy (fun n a b r ↦ (hcomp n a b r).1) x y t ht,
      hlin sV₀ sVx sVy (fun n a b r ↦ (hcomp n a b r).2.1) x y t ht, ?_⟩
    have heq : (fun n ↦ hSeq n x y t) = fun n ↦ H₀ n t + Hx n t * x + Hy n t * y +
        Hxx n t * ((1 / 2) * x ^ 2) + Hyy n t * ((1 / 2) * y ^ 2) + Hxy n t * (x * y) :=
      funext fun n ↦ by rw [(hcomp n x y t).2.2]; ring
    have s1 := (sH₀ t ht).add ((sHx t ht).mul_right x)
    have s2 := s1.add ((sHy t ht).mul_right y)
    have s3 := s2.add ((sHxx t ht).mul_right ((1 / 2) * x ^ 2))
    have s4 := s3.add ((sHyy t ht).mul_right ((1 / 2) * y ^ 2))
    rw [heq, s4.tsum_add ((sHxy t ht).mul_right (x * y)),
      s3.tsum_add ((sHyy t ht).mul_right ((1 / 2) * y ^ 2)),
      s2.tsum_add ((sHxx t ht).mul_right ((1 / 2) * x ^ 2)),
      s1.tsum_add ((sHy t ht).mul_right y), (sH₀ t ht).tsum_add ((sHx t ht).mul_right x)]
    simp only [tsum_mul_right]; ring
  refine ⟨fun t ht ↦ ?_,
    fun x y t ht ↦ partials_affine_eq_zero (fun a b ↦ (hansatz a b t ht).1) x y,
    fun x y t ht ↦ partials_affine_eq_zero (fun a b ↦ (hansatz a b t ht).2.1) x y,
    fun x y t ht ↦ ?_, _, _, _, _, _, _, _, _, _, _, _, _, hansatz⟩
  · have hu_fun : (Function.uncurry fun a b ↦ ∑' n, uSeq n a b t) = Function.uncurry
        fun a b ↦ (∑' n, U₀ n t) + (∑' n, Ux n t) * a + (∑' n, Uy n t) * b := by
      ext ⟨a, b⟩; exact (hansatz a b t ht).1
    have hv_fun : (Function.uncurry fun a b ↦ ∑' n, vSeq n a b t) = Function.uncurry
        fun a b ↦ (∑' n, V₀ n t) + (∑' n, Vx n t) * a + (∑' n, Vy n t) * b := by
      ext ⟨a, b⟩; exact (hansatz a b t ht).2.1
    have hh_fun : (Function.uncurry fun a b ↦ ∑' n, hSeq n a b t) = Function.uncurry
        fun a b ↦ (∑' n, H₀ n t) + (∑' n, Hx n t) * a + (∑' n, Hy n t) * b +
          (1 / 2) * (∑' n, Hxx n t) * a ^ 2 + (1 / 2) * (∑' n, Hyy n t) * b ^ 2 +
          (∑' n, Hxy n t) * a * b := by
      ext ⟨a, b⟩; exact (hansatz a b t ht).2.2
    exact ⟨by rw [hu_fun]; exact contDiff_affine _ _ _,
      by rw [hv_fun]; exact contDiff_affine _ _ _,
      by rw [hh_fun]; exact contDiff_quad _ _ _ _ _ _⟩
  · have ph := partials_quad_eq_zero (fun a b ↦ (hansatz a b t ht).2.2) x y
    exact ⟨ph.1, ph.2.2.1, ph.2.2.2, ph.2.1⟩

/-- Theorem 1 (`thm:ADM_Ansatz_Connection`, `PartialCondition_u`–`hLinearCondition`): under
`PartialDerivIC_x_Cond`–`PartialDerivIC_mixedxy_Cond` and pointwise summability of the Adomian
series, the summed fields `(u, v, h)` satisfy the vanishing higher spatial partial derivative
conditions and admit the spatially affine/quadratic ansatz representation. -/
theorem thm1_adm_ansatz_connection
    (F fBar tauBar D₀ L l : ℝ) {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (idealTopography D₀ L l) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ContDiff ℝ 2 (Function.uncurry u₀)) (hv₀ : ContDiff ℝ 2 (Function.uncurry v₀))
    (hh₀ : ContDiff ℝ 3 (Function.uncurry h₀))
    (hu₀xx : ∀ x y, dx (dx u₀) x y = 0) (hv₀xx : ∀ x y, dx (dx v₀) x y = 0)
    (hh₀xxx : ∀ x y, dx (dx (dx h₀)) x y = 0)
    (hu₀yy : ∀ x y, dy (dy u₀) x y = 0) (hv₀yy : ∀ x y, dy (dy v₀) x y = 0)
    (hh₀yyy : ∀ x y, dy (dy (dy h₀)) x y = 0)
    (hu₀xy : ∀ x y, dx (dy u₀) x y = 0) (hv₀xy : ∀ x y, dx (dy v₀) x y = 0)
    (hh₀xxy : ∀ x y, dx (dx (dy h₀)) x y = 0) (hh₀xyy : ∀ x y, dx (dy (dy h₀)) x y = 0)
    (hsu : ∀ x y t, Summable (fun n ↦ uSeq n x y t))
    (hsv : ∀ x y t, Summable (fun n ↦ vSeq n x y t))
    (hsh : ∀ x y t, Summable (fun n ↦ hSeq n x y t)) :
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, uSeq n x y t
    let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, vSeq n x y t
    let h : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, hSeq n x y t
    (∀ x y t, dx (dx (fun a b ↦ u a b t)) x y = 0 ∧ dy (dy (fun a b ↦ u a b t)) x y = 0 ∧
      dx (dy (fun a b ↦ u a b t)) x y = 0) ∧
    (∀ x y t, dx (dx (fun a b ↦ v a b t)) x y = 0 ∧ dy (dy (fun a b ↦ v a b t)) x y = 0 ∧
      dx (dy (fun a b ↦ v a b t)) x y = 0) ∧
    (∀ x y t, dx (dx (dx (fun a b ↦ h a b t))) x y = 0 ∧
      dx (dx (dy (fun a b ↦ h a b t))) x y = 0 ∧
      dx (dy (dy (fun a b ↦ h a b t))) x y = 0 ∧ dy (dy (dy (fun a b ↦ h a b t))) x y = 0) ∧
    (∃ u₀t uxt uyt v₀t vxt vyt h₀t hxt hyt hxxt hyyt hxyt : ℝ → ℝ, ∀ x y t,
      u x y t = u₀t t + uxt t * x + uyt t * y ∧ v x y t = v₀t t + vxt t * x + vyt t * y ∧
      h x y t = h₀t t + hxt t * x + hyt t * y +
        (1 / 2) * hxxt t * x ^ 2 + (1 / 2) * hyyt t * y ^ 2 + hxyt t * x * y) := by
  obtain ⟨_, hu, hv, hh, u₀t, uxt, uyt, v₀t, vxt, vyt, h₀t, hxt, hyt, hxxt, hyyt, hxyt, hans⟩ :=
    thm1_adm_ansatz_connection_on F fBar tauBar D₀ L l Set.univ hadm hu₀ hv₀ hh₀
      hu₀xx hv₀xx hh₀xxx hu₀yy hv₀yy hh₀yyy hu₀xy hv₀xy hh₀xxy hh₀xyy
      (fun x y t _ ↦ hsu x y t) (fun x y t _ ↦ hsv x y t) (fun x y t _ ↦ hsh x y t)
  exact ⟨fun x y t ↦ hu x y t (Set.mem_univ t),
    fun x y t ↦ hv x y t (Set.mem_univ t),
    fun x y t ↦ hh x y t (Set.mem_univ t),
    u₀t, uxt, uyt, v₀t, vxt, vyt, h₀t, hxt, hyt, hxxt, hyyt, hxyt,
    fun x y t ↦ hans x y t (Set.mem_univ t)⟩

/-- Under Lemma 1's initial conditions, for every truncation order `N : ℕ` the partial sums
`partialSum uSeq N` and `partialSum vSeq N` have vanishing second spatial partials,
`partialSum hSeq N` has vanishing third spatial partials, and `(partialSum uSeq N, partialSum
vSeq N, partialSum hSeq N)` admit the affine/quadratic ansatz form with continuous time-dependent
coefficients. -/
theorem partialSum_poly_of_initial
    (F fBar tauBar D₀ L l : ℝ) {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (idealTopography D₀ L l) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ContDiff ℝ 2 (Function.uncurry u₀)) (hv₀ : ContDiff ℝ 2 (Function.uncurry v₀))
    (hh₀ : ContDiff ℝ 3 (Function.uncurry h₀))
    (hu₀xx : ∀ x y, dx (dx u₀) x y = 0) (hv₀xx : ∀ x y, dx (dx v₀) x y = 0)
    (hh₀xxx : ∀ x y, dx (dx (dx h₀)) x y = 0)
    (hu₀yy : ∀ x y, dy (dy u₀) x y = 0) (hv₀yy : ∀ x y, dy (dy v₀) x y = 0)
    (hh₀yyy : ∀ x y, dy (dy (dy h₀)) x y = 0)
    (hu₀xy : ∀ x y, dx (dy u₀) x y = 0) (hv₀xy : ∀ x y, dx (dy v₀) x y = 0)
    (hh₀xxy : ∀ x y, dx (dx (dy h₀)) x y = 0) (hh₀xyy : ∀ x y, dx (dy (dy h₀)) x y = 0)
    (N : ℕ) :
    (∀ x y t,
      dx (dx (fun a b ↦ partialSum uSeq N a b t)) x y = 0 ∧
      dy (dy (fun a b ↦ partialSum uSeq N a b t)) x y = 0 ∧
      dx (dy (fun a b ↦ partialSum uSeq N a b t)) x y = 0) ∧
    (∀ x y t,
      dx (dx (fun a b ↦ partialSum vSeq N a b t)) x y = 0 ∧
      dy (dy (fun a b ↦ partialSum vSeq N a b t)) x y = 0 ∧
      dx (dy (fun a b ↦ partialSum vSeq N a b t)) x y = 0) ∧
    (∀ x y t,
      dx (dx (dx (fun a b ↦ partialSum hSeq N a b t))) x y = 0 ∧
      dx (dx (dy (fun a b ↦ partialSum hSeq N a b t))) x y = 0 ∧
      dx (dy (dy (fun a b ↦ partialSum hSeq N a b t))) x y = 0 ∧
      dy (dy (dy (fun a b ↦ partialSum hSeq N a b t))) x y = 0) ∧
    (∃ u₀t uxt uyt v₀t vxt vyt h₀t hxt hyt hxxt hyyt hxyt : ℝ → ℝ,
      Continuous u₀t ∧ Continuous uxt ∧ Continuous uyt ∧
      Continuous v₀t ∧ Continuous vxt ∧ Continuous vyt ∧
      Continuous h₀t ∧ Continuous hxt ∧ Continuous hyt ∧
      Continuous hxxt ∧ Continuous hyyt ∧ Continuous hxyt ∧
      (∀ x y t,
        partialSum uSeq N x y t = u₀t t + uxt t * x + uyt t * y ∧
        partialSum vSeq N x y t = v₀t t + vxt t * x + vyt t * y ∧
        partialSum hSeq N x y t = h₀t t + hxt t * x + hyt t * y +
          (1 / 2) * hxxt t * x ^ 2 + (1 / 2) * hyyt t * y ^ 2 + hxyt t * x * y)) := by
  have hpoly : ∀ n : ℕ, ∃ u₀t uxt uyt v₀t vxt vyt h₀t hxt hyt hxxt hyyt hxyt : ℝ → ℝ,
      Continuous u₀t ∧ Continuous uxt ∧ Continuous uyt ∧
      Continuous v₀t ∧ Continuous vxt ∧ Continuous vyt ∧
      Continuous h₀t ∧ Continuous hxt ∧ Continuous hyt ∧
      Continuous hxxt ∧ Continuous hyyt ∧ Continuous hxyt ∧
      (∀ x y t, uSeq n x y t = u₀t t + uxt t * x + uyt t * y ∧
        vSeq n x y t = v₀t t + vxt t * x + vyt t * y ∧
        hSeq n x y t = h₀t t + hxt t * x + hyt t * y +
          (1 / 2) * hxxt t * x ^ 2 + (1 / 2) * hyyt t * y ^ 2 + hxyt t * x * y) := fun n ↦
    admSeq_poly_of_initial F fBar tauBar D₀ L l hadm
      (eq_affine_of_second_partials_eq_zero hu₀ hu₀xx hu₀yy hu₀xy)
      (eq_affine_of_second_partials_eq_zero hv₀ hv₀xx hv₀yy hv₀xy)
      (eq_quadratic_of_third_partials_eq_zero hh₀ hh₀xxx hh₀yyy hh₀xxy hh₀xyy) n
  choose U₀ Ux Uy V₀ Vx Vy H₀ Hx Hy Hxx Hyy Hxy
    cU₀ cUx cUy cV₀ cVx cVy cH₀ cHx cHy cHxx cHyy cHxy hcomp using hpoly
  let S : (ℕ → ℝ → ℝ) → ℝ → ℝ := fun c t ↦ ∑ n ∈ Finset.range (N + 1), c n t
  have cS : ∀ {c : ℕ → ℝ → ℝ}, (∀ n, Continuous (c n)) → Continuous (S c) :=
    fun hc ↦ continuous_finsetSum _ fun n _ ↦ hc n
  have hS : ∀ x y t,
      partialSum uSeq N x y t = S U₀ t + S Ux t * x + S Uy t * y ∧
      partialSum vSeq N x y t = S V₀ t + S Vx t * x + S Vy t * y ∧
      partialSum hSeq N x y t = S H₀ t + S Hx t * x + S Hy t * y +
        (1 / 2) * S Hxx t * x ^ 2 + (1 / 2) * S Hyy t * y ^ 2 + S Hxy t * x * y := fun x y t ↦ by
    have hsum_aff : ∀ {f : ℕ → ℝ → ℝ → ℝ → ℝ} {a₀ ax ay : ℕ → ℝ → ℝ},
        (∀ n, f n x y t = a₀ n t + ax n t * x + ay n t * y) →
        partialSum f N x y t = S a₀ t + S ax t * x + S ay t * y := fun hf ↦ by
      simp only [partialSum_apply, S, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ hf n
    refine ⟨hsum_aff fun n ↦ (hcomp n x y t).1, hsum_aff fun n ↦ (hcomp n x y t).2.1, ?_⟩
    simp only [partialSum_apply, S, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(hcomp n x y t).2.2]
  refine ⟨fun x y t ↦ partials_affine_eq_zero (fun a b ↦ (hS a b t).1) x y,
    fun x y t ↦ partials_affine_eq_zero (fun a b ↦ (hS a b t).2.1) x y,
    fun x y t ↦ ?_,
    S U₀, S Ux, S Uy, S V₀, S Vx, S Vy, S H₀, S Hx, S Hy, S Hxx, S Hyy, S Hxy,
    cS cU₀, cS cUx, cS cUy, cS cV₀, cS cVx, cS cVy, cS cH₀, cS cHx, cS cHy,
    cS cHxx, cS cHyy, cS cHxy, hS⟩
  have ph := partials_quad_eq_zero (fun a b ↦ (hS a b t).2.2) x y
  exact ⟨ph.1, ph.2.2.1, ph.2.2.2, ph.2.1⟩

/-- Pointwise convergence of the Adomian partial sums `partialSum fSeq N x y t` (`eq:partial_sum`)
to the series sum `∑' n, fSeq n x y t` under pointwise summability. -/
theorem partialSum_tendsto_of_summable
    {fSeq : ℕ → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : Summable (fun n ↦ fSeq n x y t)) :
    Tendsto (fun N ↦ partialSum fSeq N x y t) atTop (𝓝 (∑' n, fSeq n x y t)) := by
  simp only [partialSum_apply]
  exact hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-! ### 5. Non-vacuity checks -/

private lemma ic_of_affine (f : ℝ → ℝ → ℝ) (a₀ ax ay : ℝ)
    (hf : ∀ x y, f x y = a₀ + ax * x + ay * y) :
    ContDiff ℝ 2 (Function.uncurry f) ∧
      (∀ x y, dx (dx f) x y = 0) ∧ (∀ x y, dy (dy f) x y = 0) ∧
      (∀ x y, dx (dy f) x y = 0) := by
  have hfun : Function.uncurry f = Function.uncurry (fun x y : ℝ ↦ a₀ + ax * x + ay * y) := by
    ext ⟨x, y⟩; exact hf x y
  have hp := fun x y ↦ partials_affine_eq_zero hf x y
  exact ⟨by rw [hfun]; exact contDiff_affine a₀ ax ay,
    fun x y ↦ (hp x y).1, fun x y ↦ (hp x y).2.1, fun x y ↦ (hp x y).2.2⟩

private lemma ic_of_quad (f : ℝ → ℝ → ℝ) (c₀ cx cy cxx cyy cxy : ℝ)
    (hf : ∀ x y, f x y = c₀ + cx * x + cy * y +
      (1 / 2) * cxx * x ^ 2 + (1 / 2) * cyy * y ^ 2 + cxy * x * y) :
    ContDiff ℝ 3 (Function.uncurry f) ∧
      (∀ x y, dx (dx (dx f)) x y = 0) ∧ (∀ x y, dy (dy (dy f)) x y = 0) ∧
      (∀ x y, dx (dx (dy f)) x y = 0) ∧ (∀ x y, dx (dy (dy f)) x y = 0) := by
  have hfun : Function.uncurry f = Function.uncurry (fun x y : ℝ ↦ c₀ + cx * x + cy * y +
      (1 / 2) * cxx * x ^ 2 + (1 / 2) * cyy * y ^ 2 + cxy * x * y) := by
    ext ⟨x, y⟩; exact hf x y
  have hp := fun x y ↦ partials_quad_eq_zero hf x y
  exact ⟨by rw [hfun]; exact contDiff_quad c₀ cx cy cxx cyy cxy,
    fun x y ↦ (hp x y).1, fun x y ↦ (hp x y).2.1,
    fun x y ↦ (hp x y).2.2.1, fun x y ↦ (hp x y).2.2.2⟩

/-- Non-vacuity witness for Lemma 1 (`lemma1_partialDeriv_coeff`) with `D₀ = 1, L = 1, l = 1`
and non-zero linear/quadratic initial data. -/
theorem lemma1_nonvacuous :
    ∃ (F fBar tauBar D₀ L l : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
      (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ),
      D₀ = 1 ∧ L = 1 ∧ l = 1 ∧
      IsADMSeq F fBar tauBar (idealTopography D₀ L l) u₀ v₀ h₀ uSeq vSeq hSeq ∧
      ContDiff ℝ 2 (Function.uncurry u₀) ∧ ContDiff ℝ 2 (Function.uncurry v₀) ∧
      ContDiff ℝ 3 (Function.uncurry h₀) ∧
      (∀ x y, dx (dx u₀) x y = 0) ∧ (∀ x y, dx (dx v₀) x y = 0) ∧
      (∀ x y, dx (dx (dx h₀)) x y = 0) ∧
      (∀ x y, dy (dy u₀) x y = 0) ∧ (∀ x y, dy (dy v₀) x y = 0) ∧
      (∀ x y, dy (dy (dy h₀)) x y = 0) ∧
      (∀ x y, dx (dy u₀) x y = 0) ∧ (∀ x y, dx (dy v₀) x y = 0) ∧
      (∀ x y, dx (dx (dy h₀)) x y = 0) ∧ (∀ x y, dx (dy (dy h₀)) x y = 0) := by
  let u₀ : ℝ → ℝ → ℝ := fun x y ↦ x + 2 * y
  let v₀ : ℝ → ℝ → ℝ := fun x _ ↦ 1 - x
  let h₀ : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 + x * y + y
  obtain ⟨hcu, uxx, uyy, uxy⟩ := ic_of_affine u₀ 0 1 2 fun x y ↦ by dsimp [u₀]; ring
  obtain ⟨hcv, vxx, vyy, vxy⟩ := ic_of_affine v₀ 1 (-1) 0 fun x y ↦ by dsimp [v₀]; ring
  obtain ⟨hch, hxxx, hyyy, hxxy, hxyy⟩ :=
    ic_of_quad h₀ 0 0 1 2 0 1 fun x y ↦ by dsimp [h₀]; ring
  exact ⟨1, 1, 1, 1, 1, 1, u₀, v₀, h₀,
    fun n ↦ (admSeq 1 1 1 (idealTopography 1 1 1) u₀ v₀ h₀ n).1,
    fun n ↦ (admSeq 1 1 1 (idealTopography 1 1 1) u₀ v₀ h₀ n).2.1,
    fun n ↦ (admSeq 1 1 1 (idealTopography 1 1 1) u₀ v₀ h₀ n).2.2,
    rfl, rfl, rfl, isADMSeq_admSeq 1 1 1 (idealTopography 1 1 1) u₀ v₀ h₀,
    hcu, hcv, hch, uxx, vxx, hxxx, uyy, vyy, hyyy, uxy, vxy, hxxy, hxyy⟩

private lemma adomianPoly_eq_zero_of_pos {f g : ℕ → ℝ → ℝ → ℝ → ℝ} {k : ℕ}
    (hf : ∀ i, 0 < i → ∀ a b s, f i a b s = 0)
    (hg : ∀ i, 0 < i → ∀ a b s, g i a b s = 0) (a b s : ℝ) :
    adomianPoly f g (k + 1) a b s = 0 := by
  rw [adomianPoly_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.sub_zero, hg (k + 1) (Nat.succ_pos k) a b s, mul_zero]
  · rw [hf j hj a b s, zero_mul]

/-- Non-vacuity witness for Theorem 1 (`thm1_adm_ansatz_connection`) with strictly nonzero
parameters (`D₀ = 1, L = 1, l = 1, F = 1 / 2, fBar = 3, tauBar = 5`) over parabolic
topography. -/
theorem thm1_nonvacuous :
    ∃ (F fBar tauBar D₀ L l : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
      (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ),
      D₀ = 1 ∧ L = 1 ∧ l = 1 ∧ F = 1 / 2 ∧ fBar = 3 ∧ tauBar = 5 ∧
      IsADMSeq F fBar tauBar (idealTopography D₀ L l) u₀ v₀ h₀ uSeq vSeq hSeq ∧
      ContDiff ℝ 2 (Function.uncurry u₀) ∧ ContDiff ℝ 2 (Function.uncurry v₀) ∧
      ContDiff ℝ 3 (Function.uncurry h₀) ∧
      (∀ x y, dx (dx u₀) x y = 0) ∧ (∀ x y, dx (dx v₀) x y = 0) ∧
      (∀ x y, dx (dx (dx h₀)) x y = 0) ∧
      (∀ x y, dy (dy u₀) x y = 0) ∧ (∀ x y, dy (dy v₀) x y = 0) ∧
      (∀ x y, dy (dy (dy h₀)) x y = 0) ∧
      (∀ x y, dx (dy u₀) x y = 0) ∧ (∀ x y, dx (dy v₀) x y = 0) ∧
      (∀ x y, dx (dx (dy h₀)) x y = 0) ∧ (∀ x y, dx (dy (dy h₀)) x y = 0) ∧
      (∀ x y t, Summable (fun n ↦ uSeq n x y t)) ∧
      (∀ x y t, Summable (fun n ↦ vSeq n x y t)) ∧
      (∀ x y t, Summable (fun n ↦ hSeq n x y t)) := by
  let u₀ : ℝ → ℝ → ℝ := fun x y ↦ -x - y
  let v₀ : ℝ → ℝ → ℝ := fun x y ↦ x - y
  let h₀ : ℝ → ℝ → ℝ := fun x y ↦ -1 + x ^ 2 + y ^ 2
  let uSeq : ℕ → ℝ → ℝ → ℝ → ℝ := fun n x y _ ↦ if n = 0 then u₀ x y else 0
  let vSeq : ℕ → ℝ → ℝ → ℝ → ℝ := fun n x y _ ↦ if n = 0 then v₀ x y else 0
  let hSeq : ℕ → ℝ → ℝ → ℝ → ℝ := fun n x y _ ↦ if n = 0 then h₀ x y else 0
  obtain ⟨hcu, uxx, uyy, uxy⟩ := ic_of_affine u₀ 0 (-1) (-1) fun x y ↦ by dsimp [u₀]; ring
  obtain ⟨hcv, vxx, vyy, vxy⟩ := ic_of_affine v₀ 0 1 (-1) fun x y ↦ by dsimp [v₀]; ring
  obtain ⟨hch, hxxx, hyyy, hxxy, hxyy⟩ :=
    ic_of_quad h₀ (-1) 0 0 2 2 0 fun x y ↦ by dsimp [h₀]; ring
  have hadm : IsADMSeq (1 / 2) 3 5 (idealTopography 1 1 1) u₀ v₀ h₀ uSeq vSeq hSeq := by
    rw [isADMSeq_iff]; refine ⟨fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩, fun n x y t ↦ ?_⟩
    have hz_int : ∀ f : ℝ → ℝ, (∀ s, f s = 0) → (0 : ℝ) = -∫ s in (0 : ℝ)..t, f s := fun f hf ↦ by
      simp only [hf, intervalIntegral.integral_zero, neg_zero]
    cases n with
    | zero =>
      have fu : ∀ s, (fun a b ↦ uSeq 0 a b s) = fun a b ↦ 0 + (-1) * a + (-1) * b :=
        fun _ ↦ funext fun a ↦ funext fun b ↦ by dsimp [uSeq, u₀]; ring
      have fv : ∀ s, (fun a b ↦ vSeq 0 a b s) = fun a b ↦ 0 + 1 * a + (-1) * b :=
        fun _ ↦ funext fun a ↦ funext fun b ↦ by dsimp [vSeq, v₀]; ring
      have fh : ∀ s, (fun a b ↦ hSeq 0 a b s) = fun a b ↦
          (-1) + 0 * a + 0 * b + (1 / 2) * 2 * a ^ 2 + (1 / 2) * 2 * b ^ 2 + 0 * a * b :=
        fun _ ↦ funext fun a ↦ funext fun b ↦ by dsimp [hSeq, h₀]; ring
      have fD : (fun a b ↦ idealTopography 1 1 1 a b) = fun a b ↦ 1 + 0 * a + 0 * b +
          (1 / 2) * (-2) * a ^ 2 + (1 / 2) * (-2) * b ^ 2 + 0 * a * b :=
        funext fun a ↦ funext fun b ↦ by rw [idealTopography_apply]; ring
      have mk : ∀ {p q p' q' : ℝ → ℝ → ℝ}, p = p' → q = q' →
          (fun a b ↦ p a b * q a b) = fun a b ↦ p' a b * q' a b := fun hp hq ↦ by rw [hp, hq]
      have adm0 : ∀ {p q : ℕ → ℝ → ℝ → ℝ → ℝ} {p' q' : ℝ → ℝ → ℝ} {s},
          (fun a b ↦ p 0 a b s) = p' → (fun a b ↦ q 0 a b s) = q' →
          (fun a b ↦ adomianPoly p q 0 a b s) = fun a b ↦ p' a b * q' a b :=
        fun hp hq ↦ funext fun a ↦ funext fun b ↦ by
          rw [adomianPoly_zero]; exact congrArg₂ (· * ·) (congrFun (congrFun hp a) b)
            (congrFun (congrFun hq a) b)
      refine ⟨?_, ?_, ?_⟩
      · change 0 = _; refine hz_int _ fun s ↦ ?_
        rw [adomianPoly_zero, adomianPoly_zero, fu s, dx_affine, dy_affine, fh s, dx_quad]
        change u₀ x y * (-1) + v₀ x y * (-1) + (1 / (1 / 2) ^ 2) * (0 + 2 * x + 0 * y) -
          3 * v₀ x y + 5 * u₀ x y = 0; dsimp [u₀, v₀]; ring
      · change 0 = _; refine hz_int _ fun s ↦ ?_
        rw [adomianPoly_zero, adomianPoly_zero, fv s, dx_affine, dy_affine, fh s, dy_quad]
        change u₀ x y * 1 + v₀ x y * (-1) + (1 / (1 / 2) ^ 2) * (0 + 0 * x + 2 * y) +
          3 * u₀ x y + 5 * v₀ x y = 0; dsimp [u₀, v₀]; ring
      · change 0 = _; refine hz_int _ fun s ↦ ?_
        rw [adm0 (fu s) (fh s), adm0 (fv s) (fh s), mk (fu s) fD, mk (fv s) fD,
          dx_affine_mul_quad, dy_affine_mul_quad, dx_affine_mul_quad, dy_affine_mul_quad]; ring
    | succ k =>
      have h_z : ∀ (g : ℕ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ),
          (g = fun n x y _ ↦ if n = 0 then f x y else 0) →
          ∀ i, 0 < i → ∀ a b s : ℝ, g i a b s = 0 := fun _ _ hg _ hi _ _ _ ↦ by
        rw [hg]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hi)
      have hu0 := h_z uSeq u₀ rfl; have hv0 := h_z vSeq v₀ rfl; have hh0 := h_z hSeq h₀ rfl
      have hk := Nat.succ_pos k
      have dz : ∀ g : ℝ → ℝ → ℝ, (∀ a b, g a b = 0) → ∀ a b, dx g a b = 0 := fun g hg a b ↦ by
        rw [show g = fun _ _ ↦ 0 from funext fun u ↦ funext fun v ↦ hg u v, dx_const]
      have dz' : ∀ g : ℝ → ℝ → ℝ, (∀ a b, g a b = 0) → ∀ a b, dy g a b = 0 := fun g hg a b ↦ by
        rw [show g = fun _ _ ↦ 0 from funext fun u ↦ funext fun v ↦ hg u v, dy_const]
      refine ⟨?_, ?_, ?_⟩
      · change 0 = _; refine hz_int _ fun s ↦ ?_
        rw [adomianPoly_eq_zero_of_pos hu0 (fun i hi a b s ↦ dz _ (hu0 i hi · · s) a b) x y s,
          adomianPoly_eq_zero_of_pos hv0 (fun i hi a b s ↦ dz' _ (hu0 i hi · · s) a b) x y s,
          dz _ (hh0 (k + 1) hk · · s) x y, hv0 (k + 1) hk x y s, hu0 (k + 1) hk x y s]; ring
      · change 0 = _; refine hz_int _ fun s ↦ ?_
        rw [adomianPoly_eq_zero_of_pos hu0 (fun i hi a b s ↦ dz _ (hv0 i hi · · s) a b) x y s,
          adomianPoly_eq_zero_of_pos hv0 (fun i hi a b s ↦ dz' _ (hv0 i hi · · s) a b) x y s,
          dz' _ (hh0 (k + 1) hk · · s) x y, hu0 (k + 1) hk x y s, hv0 (k + 1) hk x y s]; ring
      · change 0 = _; refine hz_int _ fun s ↦ ?_
        rw [dz _ fun a b ↦ adomianPoly_eq_zero_of_pos hu0 hh0 a b s,
          dz' _ fun a b ↦ adomianPoly_eq_zero_of_pos hv0 hh0 a b s,
          dz _ fun a b ↦ by rw [hu0 (k + 1) hk a b s, zero_mul],
          dz' _ fun a b ↦ by rw [hv0 (k + 1) hk a b s, zero_mul]]; ring
  have sz : ∀ (f : ℝ → ℝ → ℝ) (x y t : ℝ), Summable (fun n ↦ if n = 0 then f x y else 0) :=
    fun _ _ _ _ ↦ summable_of_ne_finset_zero (s := {0}) fun _ hn ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_singleton.not.mp hn)
  exact ⟨1 / 2, 3, 5, 1, 1, 1, u₀, v₀, h₀, uSeq, vSeq, hSeq,
    rfl, rfl, rfl, rfl, rfl, rfl, hadm,
    hcu, hcv, hch, uxx, vxx, hxxx, uyy, vyy, hyyy, uxy, vxy, hxxy, hxyy, sz u₀, sz v₀, sz h₀⟩

end Papers.arxiv_2304_14584
