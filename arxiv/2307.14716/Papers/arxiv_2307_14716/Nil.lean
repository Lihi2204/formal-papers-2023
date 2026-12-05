module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Moya, "Vertically invariant minimal
   surfaces in unimodular semidirect products", arXiv:2307.14716 (v1),
   https://arxiv.org/abs/2307.14716. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14716.Geometry
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Vertically Invariant Minimal Surfaces in `\mathrm{Nil}_3`

This module formalizes Section 5 of David Moya, *Vertically invariant minimal surfaces in
unimodular semidirect products* (`arXiv:2307.14716v1`), classifying and explicitly integrating
all vertically invariant minimal surfaces in the three-dimensional Heisenberg group
`\mathrm{Nil}_3 \cong \mathbb{R}^2 \rtimes_A \mathbb{R}` with
`A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_14716.IsNilMinimalCurve`: the minimal horizontal-curve ODE system
  `(sistema24)` in `\mathrm{Nil}_3`, proven equivalent to `IsVerticallyInvariantCmc nilMatrix 0`.
* `Papers.arxiv_2307_14716.isNilMinimalCurve_sol1`,
  `Papers.arxiv_2307_14716.isNilMinimalCurve_sol2`,
  `Papers.arxiv_2307_14716.constant_angle_classification_nil`: classification of constant-angle
  solutions (Proposition 2, `(sol1)`, `(sol2)`).
* `Papers.arxiv_2307_14716.theta_ne_mul_pi_div_two_of_isNilMinimalCurve`,
  `Papers.arxiv_2307_14716.strictMono_or_strictAnti_xy_of_nonconstant_nilMinimalCurve`,
  `Papers.arxiv_2307_14716.existsUnique_global_nilMinimalCurve`,
  `Papers.arxiv_2307_14716.theta_mem_Ioo_of_isNilMinimalCurve`: non-attainment of
  `\frac{k\pi}{2}`, axis-graph monotonicity, global existence, and quadrant invariance
  (Proposition 3 `\label{prop2}` & Remark 4).
* `Papers.arxiv_2307_14716.nilFirstIntegral`,
  `Papers.arxiv_2307_14716.IsNilFirstIntegralSystem`: the first integral
  `J(t) = (1 + y(t)^2)\tan^2\theta(t)` and equivalent first-order system `(sistemanilbis)`.
* `Papers.arxiv_2307_14716.nilDiffMap`, `Papers.arxiv_2307_14716.nilDiffInv`,
  `Papers.arxiv_2307_14716.nilExplicitY`, `Papers.arxiv_2307_14716.nilExplicitX`,
  `Papers.arxiv_2307_14716.nilExplicitTheta`,
  `Papers.arxiv_2307_14716.nilMinimalCurve_eq_nilExplicit_of_mem_Ioo`: diffeomorphism `f`,
  explicit integration `(yt)`–`(xt)`, and completeness of the explicit family.
* `Papers.arxiv_2307_14716.nilToSemidirectMulEquiv`,
  `Papers.arxiv_2307_14716.nilToSemidirectDiffeomorph`,
  `Papers.arxiv_2307_14716.heisenbergToSemidirect`,
  `Papers.arxiv_2307_14716.heisenbergToSemidirect_inner_eq`,
  `Papers.arxiv_2307_14716.verticallyInvariantSurface_nil_sol1`,
  `Papers.arxiv_2307_14716.nilFirstIntegral_cot_erratum_ne`: isomorphism `\Xi`, FMP graphs,
  vertical plane `(sol1)`, and Remark 5(3) asymptotics and `\cot\theta` discrepancy.
-/

public section

open Bundle Filter Manifold Real Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2307_14716

open TauCeti

/-! ### Minimal ODE system `(sistema24)` -/

section MinimalOde

/-- A horizontal curve `(x, y)` with tangent angle `θ` solves the minimal surface ODE system
`(sistema24)` in `\mathrm{Nil}_3` on `s : Set ℝ` if `x'(t) = \cos\theta(t)`,
`y'(t) = \sin\theta(t)`, and `\theta'(t) = \frac{-y(t)\cos\theta(t)\sin^2\theta(t)}{1 + y(t)^2}`
at every `t ∈ s`. -/
def IsNilMinimalCurve (x y θ : ℝ → ℝ) (s : Set ℝ := Set.univ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt x (Real.cos (θ t)) t ∧
    HasDerivAt y (Real.sin (θ t)) t ∧
    HasDerivAt θ (-y t * Real.cos (θ t) * Real.sin (θ t) ^ 2 / (1 + y t ^ 2)) t

@[simp] theorem isNilMinimalCurve_iff (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsNilMinimalCurve x y θ s ↔
      ∀ t ∈ s,
        HasDerivAt x (Real.cos (θ t)) t ∧
        HasDerivAt y (Real.sin (θ t)) t ∧
        HasDerivAt θ (-y t * Real.cos (θ t) * Real.sin (θ t) ^ 2 / (1 + y t ^ 2)) t :=
  Iff.rfl

/-- Equivalence between `IsNilMinimalCurve` and zero mean curvature (`H = 0`) in
`SemidirectR2R nilMatrix` (`(sistema24)`). -/
theorem isNilMinimalCurve_iff_isVerticallyInvariantCmc (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsNilMinimalCurve x y θ s ↔ IsVerticallyInvariantCmc nilMatrix 0 x y θ s := by
  rw [isNilMinimalCurve_iff, isVerticallyInvariantCmc_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hden : 2 * (1 + y t ^ 2 * Real.sin (θ t) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  have hy : 1 + y t ^ 2 ≠ 0 := by positivity
  constructor
  · intro hθ
    refine ⟨-y t * Real.cos (θ t) * Real.sin (θ t) ^ 2 / (1 + y t ^ 2), hθ, ?_⟩
    rw [meanCurvatureValue_nilMatrix, div_eq_zero_iff]
    left
    field_simp [hy]
    ring
  · rintro ⟨θ', hθ', hH⟩
    rw [meanCurvatureValue_nilMatrix, div_eq_zero_iff] at hH
    have hnum : -(y t * Real.cos (θ t) * Real.sin (θ t) ^ 2 + (1 + y t ^ 2) * θ') = 0 :=
      hH.resolve_right hden
    have hθ'_eq : θ' = -y t * Real.cos (θ t) * Real.sin (θ t) ^ 2 / (1 + y t ^ 2) := by
      field_simp [hy]
      linarith
    rwa [hθ'_eq] at hθ'

end MinimalOde

/-! ### Constant-angle solutions (Proposition 2) -/

section ConstantAngle

/-- Any constant angle `θ₀` with `\cos\theta_0 \sin^2\theta_0 = 0` yields a linear minimal
generating curve `(x₀ + \cos\theta_0 (t - t₀), y₀ + \sin\theta_0 (t - t₀), \theta_0)`. -/
theorem isNilMinimalCurve_const_angle {x₀ y₀ θ₀ : ℝ}
    (htrig : Real.cos θ₀ * Real.sin θ₀ ^ 2 = 0) (t₀ : ℝ) :
    IsNilMinimalCurve (fun t ↦ x₀ + Real.cos θ₀ * (t - t₀))
      (fun t ↦ y₀ + Real.sin θ₀ * (t - t₀)) (fun _ ↦ θ₀) Set.univ := by
  intro t _
  refine ⟨?_, ?_, ?_⟩
  · simpa using ((hasDerivAt_id t).sub_const t₀ |>.const_mul (Real.cos θ₀)).const_add x₀
  · simpa using ((hasDerivAt_id t).sub_const t₀ |>.const_mul (Real.sin θ₀)).const_add y₀
  · have hzero : -(y₀ + Real.sin θ₀ * (t - t₀)) * Real.cos θ₀ * Real.sin θ₀ ^ 2 /
        (1 + (y₀ + Real.sin θ₀ * (t - t₀)) ^ 2) = 0 := by
      rw [show -(y₀ + Real.sin θ₀ * (t - t₀)) * Real.cos θ₀ * Real.sin θ₀ ^ 2 =
        -(y₀ + Real.sin θ₀ * (t - t₀)) * (Real.cos θ₀ * Real.sin θ₀ ^ 2) by ring, htrig]
      ring
    rw [hzero]
    exact hasDerivAt_const t θ₀

/-- First family of constant-angle minimal generating curves `(sol1)`:
`(x(t), y(t), \theta(t)) = (t + x₀, y₀, 0)`. -/
theorem isNilMinimalCurve_sol1 (x₀ y₀ : ℝ) :
    IsNilMinimalCurve (fun t ↦ t + x₀) (fun _ ↦ y₀) (fun _ ↦ 0) Set.univ := by
  have h := isNilMinimalCurve_const_angle (x₀ := x₀) (y₀ := y₀) (θ₀ := 0) (by simp) 0
  have hx : (fun t ↦ t + x₀) = fun t ↦ x₀ + Real.cos 0 * (t - 0) :=
    funext fun t ↦ by simp [add_comm]
  have hy : (fun _ : ℝ ↦ y₀) = fun t ↦ y₀ + Real.sin 0 * (t - 0) :=
    funext fun t ↦ by simp
  rwa [hx, hy]

/-- Second family of constant-angle minimal generating curves `(sol2)`:
`(x(t), y(t), \theta(t)) = (x₀, t + y₀, \pi / 2)`. -/
theorem isNilMinimalCurve_sol2 (x₀ y₀ : ℝ) :
    IsNilMinimalCurve (fun _ ↦ x₀) (fun t ↦ t + y₀) (fun _ ↦ Real.pi / 2) Set.univ := by
  have h := isNilMinimalCurve_const_angle (x₀ := x₀) (y₀ := y₀) (θ₀ := Real.pi / 2) (by simp) 0
  have hx : (fun _ : ℝ ↦ x₀) = fun t ↦ x₀ + Real.cos (Real.pi / 2) * (t - 0) :=
    funext fun t ↦ by simp
  have hy : (fun t ↦ t + y₀) = fun t ↦ y₀ + Real.sin (Real.pi / 2) * (t - 0) :=
    funext fun t ↦ by simp [add_comm]
  rwa [hx, hy]

/-- Proposition 2: Every constant-angle solution `(x, y, \theta_0)` of
`(sistema24)` on `\mathbb{R}` has `\theta_0 \in \pi\mathbb{Z} \cup (\frac{\pi}{2} +
\pi\mathbb{Z})`, and `(x, y)` is linear with velocity `(\cos\theta_0, \sin\theta_0)`. -/
theorem constant_angle_classification_nil {x y : ℝ → ℝ} {θ₀ : ℝ}
    (hsol : IsNilMinimalCurve x y (fun _ ↦ θ₀) Set.univ) :
    (∃ k : ℤ, θ₀ = k * Real.pi ∨ θ₀ = Real.pi / 2 + k * Real.pi) ∧
      (∀ t : ℝ, x t = x 0 + Real.cos θ₀ * t ∧ y t = y 0 + Real.sin θ₀ * t) := by
  have hxy : ∀ t : ℝ, x t = x 0 + Real.cos θ₀ * t ∧ y t = y 0 + Real.sin θ₀ * t := by
    intro t
    have hx_const : ∀ s : ℝ, HasDerivAt (fun r ↦ x r - Real.cos θ₀ * r) 0 s := fun s ↦ by
      have h := (hsol s trivial).1.sub ((hasDerivAt_id s).const_mul (Real.cos θ₀))
      rw [mul_one, sub_self] at h
      exact h
    have hy_const : ∀ s : ℝ, HasDerivAt (fun r ↦ y r - Real.sin θ₀ * r) 0 s := fun s ↦ by
      have h := (hsol s trivial).2.1.sub ((hasDerivAt_id s).const_mul (Real.sin θ₀))
      rw [mul_one, sub_self] at h
      exact h
    have hx0 := is_const_of_deriv_eq_zero (fun s ↦ (hx_const s).differentiableAt)
      (fun s ↦ (hx_const s).deriv) t 0
    have hy0 := is_const_of_deriv_eq_zero (fun s ↦ (hy_const s).differentiableAt)
      (fun s ↦ (hy_const s).deriv) t 0
    simp only [mul_zero, sub_zero] at hx0 hy0
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, hxy⟩
  have htrig_all : ∀ t : ℝ, y t * Real.cos θ₀ * Real.sin θ₀ ^ 2 = 0 := by
    intro t
    have hd := (hsol t trivial).2.2.unique (hasDerivAt_const t θ₀)
    have hy : 1 + y t ^ 2 ≠ 0 := by positivity
    rw [div_eq_zero_iff] at hd
    linarith [hd.resolve_right hy]
  have hcs : Real.cos θ₀ = 0 ∨ Real.sin θ₀ = 0 := by
    by_contra hne
    push Not at hne
    rcases hne with ⟨hcos, hsin⟩
    have hy0 : ∀ t : ℝ, y t = 0 := fun t ↦ by
      have h := htrig_all t
      have hpow : Real.sin θ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hsin
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hpow)).resolve_right hcos
    have hsin0 : Real.sin θ₀ = 0 := by
      have hy_fun : y = fun _ ↦ 0 := funext hy0
      have hd := (hsol 0 trivial).2.1
      rw [hy_fun] at hd
      exact hd.unique (hasDerivAt_const 0 0)
    exact hsin hsin0
  rcases hcs with hcos | hsin
  · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    refine ⟨k, Or.inr ?_⟩
    linarith
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    exact ⟨k, Or.inl hk.symm⟩

end ConstantAngle

/-! ### Non-attainment of `\frac{k\pi}{2}` for nonconstant `\theta` (Proposition 3) -/

section NonAttainment

private def nilOdeField (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos p.2.2, Real.sin p.2.2, -p.2.1 * Real.cos p.2.2 * Real.sin p.2.2 ^ 2 / (1 + p.2.1 ^ 2))

private theorem hasDerivAt_nilRatFun (y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -u / (1 + u ^ 2)) ((y ^ 2 - 1) / (1 + y ^ 2) ^ 2) y := by
  have hden : 1 + y ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) y := (hasDerivAt_id y).neg
  have h2 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_id y).pow 2).const_add 1
  convert h1.div h2 hden using 1
  field_simp [hden]
  ring

private theorem lipschitzWith_nilRatFun :
    LipschitzWith 1 (fun u : ℝ ↦ -u / (1 + u ^ 2)) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun y ↦ (hasDerivAt_nilRatFun y).differentiableAt) fun y ↦ ?_
  rw [(hasDerivAt_nilRatFun y).deriv, ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm,
    Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + y ^ 2) ^ 2),
    div_le_one (by positivity), abs_le]
  constructor <;> nlinarith [sq_nonneg y]

private theorem abs_nilRatFun_le_one (y : ℝ) : |-y / (1 + y ^ 2)| ≤ 1 := by
  have hpos : 0 < 1 + y ^ 2 := by positivity
  rw [abs_div, abs_neg, abs_of_pos hpos, div_le_one hpos]
  nlinarith [sq_nonneg (|y| - 1), sq_abs y]

private theorem hasDerivAt_nilTrigFun (θ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cos u * Real.sin u ^ 2)
      (-Real.sin θ ^ 3 + 2 * Real.cos θ ^ 2 * Real.sin θ) θ := by
  have h1 : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin u ^ 2) (2 * Real.sin θ ^ 1 * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).pow 2
  convert h1.mul h2 using 1
  ring

private theorem lipschitzWith_nilTrigFun :
    LipschitzWith 3 (fun u : ℝ ↦ Real.cos u * Real.sin u ^ 2) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun θ ↦ (hasDerivAt_nilTrigFun θ).differentiableAt) fun θ ↦ ?_
  rw [(hasDerivAt_nilTrigFun θ).deriv, ← NNReal.coe_le_coe, NNReal.coe_ofNat, coe_nnNorm,
    Real.norm_eq_abs]
  have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  calc
    |-Real.sin θ ^ 3 + 2 * Real.cos θ ^ 2 * Real.sin θ|
      ≤ |-Real.sin θ ^ 3| + |2 * Real.cos θ ^ 2 * Real.sin θ| := abs_add_le _ _
    _ = |Real.sin θ| ^ 3 + 2 * |Real.cos θ| ^ 2 * |Real.sin θ| := by
        simp [abs_neg, abs_mul, abs_pow]
    _ ≤ 1 ^ 3 + 2 * 1 ^ 2 * 1 := by gcongr
    _ = 3 := by norm_num

private theorem lipschitzWith_nilOdeField : LipschitzWith 4 nilOdeField := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  have hdy : dist p.2.1 q.2.1 ≤ dist p q := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hdθ : dist p.2.2 q.2.2 ≤ dist p q := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hcos : dist (Real.cos p.2.2) (Real.cos q.2.2) ≤ 4 * dist p q := by
    calc
      dist (Real.cos p.2.2) (Real.cos q.2.2) ≤ 1 * dist p.2.2 q.2.2 :=
        Real.lipschitzWith_cos.dist_le_mul p.2.2 q.2.2
      _ ≤ 4 * dist p q := by linarith [dist_nonneg (x := p.2.2) (y := q.2.2)]
  have hsin : dist (Real.sin p.2.2) (Real.sin q.2.2) ≤ 4 * dist p q := by
    calc
      dist (Real.sin p.2.2) (Real.sin q.2.2) ≤ 1 * dist p.2.2 q.2.2 :=
        Real.lipschitzWith_sin.dist_le_mul p.2.2 q.2.2
      _ ≤ 4 * dist p q := by linarith [dist_nonneg (x := p.2.2) (y := q.2.2)]
  have hthird : dist (-p.2.1 * Real.cos p.2.2 * Real.sin p.2.2 ^ 2 / (1 + p.2.1 ^ 2))
      (-q.2.1 * Real.cos q.2.2 * Real.sin q.2.2 ^ 2 / (1 + q.2.1 ^ 2)) ≤ 4 * dist p q := by
    rw [Real.dist_eq] at hdy hdθ ⊢
    set g : ℝ → ℝ := fun u ↦ -u / (1 + u ^ 2)
    set h : ℝ → ℝ := fun u ↦ Real.cos u * Real.sin u ^ 2
    have heq1 : -p.2.1 * Real.cos p.2.2 * Real.sin p.2.2 ^ 2 / (1 + p.2.1 ^ 2) =
        g p.2.1 * h p.2.2 := by simp only [g, h]; ring
    have heq2 : -q.2.1 * Real.cos q.2.2 * Real.sin q.2.2 ^ 2 / (1 + q.2.1 ^ 2) =
        g q.2.1 * h q.2.2 := by simp only [g, h]; ring
    rw [heq1, heq2]
    have hg_lip : |g p.2.1 - g q.2.1| ≤ |p.2.1 - q.2.1| := by
      simpa [Real.dist_eq] using lipschitzWith_nilRatFun.dist_le_mul p.2.1 q.2.1
    have hh_lip : |h p.2.2 - h q.2.2| ≤ 3 * |p.2.2 - q.2.2| := by
      simpa [Real.dist_eq] using lipschitzWith_nilTrigFun.dist_le_mul p.2.2 q.2.2
    have hh_bound : |h p.2.2| ≤ 1 := by
      simp only [h, abs_mul, abs_pow]
      have h1 : |Real.cos p.2.2| ≤ 1 := Real.abs_cos_le_one p.2.2
      have h2 : |Real.sin p.2.2| ^ 2 ≤ 1 ^ 2 := by gcongr; exact Real.abs_sin_le_one p.2.2
      nlinarith [abs_nonneg (Real.cos p.2.2), sq_nonneg |Real.sin p.2.2|]
    have hg_bound : |g q.2.1| ≤ 1 := abs_nilRatFun_le_one q.2.1
    calc
      |g p.2.1 * h p.2.2 - g q.2.1 * h q.2.2|
        = |(g p.2.1 - g q.2.1) * h p.2.2 + g q.2.1 * (h p.2.2 - h q.2.2)| := by ring_nf
      _ ≤ |(g p.2.1 - g q.2.1) * h p.2.2| + |g q.2.1 * (h p.2.2 - h q.2.2)| := abs_add_le _ _
      _ = |g p.2.1 - g q.2.1| * |h p.2.2| + |g q.2.1| * |h p.2.2 - h q.2.2| := by
          rw [abs_mul (g p.2.1 - g q.2.1), abs_mul (g q.2.1)]
      _ ≤ |p.2.1 - q.2.1| * 1 + 1 * (3 * |p.2.2 - q.2.2|) := by gcongr
      _ ≤ dist p q + 3 * dist p q := by linarith
      _ = 4 * dist p q := by ring
  simpa [nilOdeField, Prod.dist_eq] using max_le hcos (max_le hsin hthird)

private theorem cos_mul_sin_sq_int_mul_pi_div_two (k : ℤ) :
    Real.cos ((k : ℝ) * (Real.pi / 2)) * Real.sin ((k : ℝ) * (Real.pi / 2)) ^ 2 = 0 := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hsin : Real.sin (((m + m : ℤ) : ℝ) * (Real.pi / 2)) = 0 := by
      rw [Real.sin_eq_zero_iff]
      refine ⟨m, ?_⟩
      push_cast
      ring
    rw [hsin]
    ring
  · have hcos : Real.cos (((2 * m + 1 : ℤ) : ℝ) * (Real.pi / 2)) = 0 := by
      rw [Real.cos_eq_zero_iff]
      refine ⟨m, ?_⟩
      push_cast
      ring
    rw [hcos]
    ring

/-- Proposition 3: If `(x, y, \theta)` solves `(sistema24)` on `\mathbb{R}` and
`\theta` is not constant, then `\theta(t) \neq \frac{k\pi}{2}` for every `t \in \mathbb{R}` and
`k \in \mathbb{Z}`. -/
theorem theta_ne_mul_pi_div_two_of_isNilMinimalCurve {x y θ : ℝ → ℝ}
    (hsol : IsNilMinimalCurve x y θ Set.univ) (hnc : ¬∃ θ₀, ∀ t, θ t = θ₀)
    (t : ℝ) (k : ℤ) :
    θ t ≠ k * (Real.pi / 2) := by
  intro ht₀
  set θ₀ : ℝ := (k : ℝ) * (Real.pi / 2)
  have hconst_sol := isNilMinimalCurve_const_angle (x₀ := x t) (y₀ := y t) (θ₀ := θ₀)
    (cos_mul_sin_sq_int_mul_pi_div_two k) t
  let f : ℝ → ℝ × ℝ × ℝ := fun s ↦ (x s, y s, θ s)
  let g : ℝ → ℝ × ℝ × ℝ := fun s ↦
    (x t + Real.cos θ₀ * (s - t), y t + Real.sin θ₀ * (s - t), θ₀)
  have hf_eq_g : f = g := by
    refine ODE_solution_unique_univ (K := 4) (v := fun _ ↦ nilOdeField)
      (s := fun _ ↦ Set.univ) (t₀ := t)
      (fun _ ↦ lipschitzWith_nilOdeField.lipschitzOnWith)
      (fun s ↦ ⟨(hsol s trivial).1.prodMk ((hsol s trivial).2.1.prodMk (hsol s trivial).2.2),
        trivial⟩)
      (fun s ↦ ⟨(hconst_sol s trivial).1.prodMk
        ((hconst_sol s trivial).2.1.prodMk (hconst_sol s trivial).2.2), trivial⟩) ?_
    simp [f, g, ht₀, θ₀]
  refine hnc ⟨θ₀, fun s ↦ ?_⟩
  exact congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (congrFun hf_eq_g s)

private theorem mono_of_deriv_ne_zero {f g : ℝ → ℝ} (hg : Continuous g) (hne : ∀ t, g t ≠ 0)
    (hd : ∀ t, HasDerivAt f (g t) t) : StrictMono f ∨ StrictAnti f := by
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · refine Or.inr (strictAnti_of_deriv_neg fun t ↦ ?_)
    rw [(hd t).deriv]
    exact lt_of_not_ge fun ht ↦ absurd (intermediate_value_uIcc hg.continuousOn
      (Set.mem_uIcc.mpr (Or.inl ⟨h0.le, ht⟩))) (fun ⟨c, _, hc⟩ ↦ hne c hc)
  · refine Or.inl (strictMono_of_deriv_pos fun t ↦ ?_)
    rw [(hd t).deriv]
    exact lt_of_not_ge fun ht ↦ absurd (intermediate_value_uIcc hg.continuousOn
      (Set.mem_uIcc.mpr (Or.inr ⟨ht, h0.le⟩))) (fun ⟨c, _, hc⟩ ↦ hne c hc)

/-- Remark 4 after Proposition 3 (`main.tex:397-398`): for any solution of `(sistema24)` with
nonconstant `\theta`, `x` and `y` are each strictly monotone, so the generating curve is a graph
over both coordinate axes. -/
theorem strictMono_or_strictAnti_xy_of_nonconstant_nilMinimalCurve {x y θ : ℝ → ℝ}
    (hsol : IsNilMinimalCurve x y θ Set.univ) (hnc : ¬∃ θ₀, ∀ t, θ t = θ₀) :
    (StrictMono x ∨ StrictAnti x) ∧ (StrictMono y ∨ StrictAnti y) := by
  have hθ : Continuous θ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hsol t trivial).2.2.continuousAt
  refine ⟨mono_of_deriv_ne_zero (Real.continuous_cos.comp hθ) (fun t h ↦ ?_)
      (fun t ↦ (hsol t trivial).1),
    mono_of_deriv_ne_zero (Real.continuous_sin.comp hθ) (fun t h ↦ ?_)
      (fun t ↦ (hsol t trivial).2.1)⟩
  · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
    exact theta_ne_mul_pi_div_two_of_isNilMinimalCurve hsol hnc t (2 * k + 1)
      (by rw [hk]; push_cast; ring)
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    exact theta_ne_mul_pi_div_two_of_isNilMinimalCurve hsol hnc t (2 * k)
      (by rw [← hk]; push_cast; ring)

private theorem norm_nilOdeField_le_one (q : ℝ × ℝ × ℝ) : ‖nilOdeField q‖ ≤ 1 := by
  simp only [nilOdeField, Prod.norm_def, Real.norm_eq_abs]
  refine max_le (Real.abs_cos_le_one _) (max_le (Real.abs_sin_le_one _) ?_)
  rw [show -q.2.1 * Real.cos q.2.2 * Real.sin q.2.2 ^ 2 / (1 + q.2.1 ^ 2) =
    (-q.2.1 / (1 + q.2.1 ^ 2)) * Real.cos q.2.2 * Real.sin q.2.2 ^ 2 by ring,
    abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin q.2.2))]
  calc |-q.2.1 / (1 + q.2.1 ^ 2)| * |Real.cos q.2.2| * Real.sin q.2.2 ^ 2
      ≤ 1 * 1 * 1 := by
        gcongr <;> first | exact abs_nilRatFun_le_one _ |
          exact Real.abs_cos_le_one _ | exact Real.sin_sq_le_one _
    _ = 1 := by norm_num

/-- Remark 4 after Proposition 3 (`main.tex:399-400`): by Picard-Lindelöf and the uniform bound on
`(sistema24)`, every initial condition admits a unique global solution on `\mathbb{R}`. -/
theorem existsUnique_global_nilMinimalCurve (t₀ x₀ y₀ θ₀ : ℝ) :
    ∃! p : ℝ → ℝ × ℝ × ℝ, p t₀ = (x₀, y₀, θ₀) ∧
      IsNilMinimalCurve (fun t ↦ (p t).1) (fun t ↦ (p t).2.1) (fun t ↦ (p t).2.2) Set.univ := by
  have hloc : ∀ n : ℕ, ∃ α : ℝ → ℝ × ℝ × ℝ, α t₀ = (x₀, y₀, θ₀) ∧
      ∀ t ∈ Ioo (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1 : ℝ)), HasDerivAt α (nilOdeField (α t)) t := by
    intro n
    have ht₀ : t₀ ∈ Icc (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1 : ℝ)) := ⟨by linarith, by linarith⟩
    obtain ⟨α, hα0, hαd⟩ := (IsPicardLindelof.of_time_independent (tmin := t₀ - (n + 1 : ℝ))
      (tmax := t₀ + (n + 1 : ℝ)) (t₀ := ⟨t₀, ht₀⟩) (x₀ := (x₀, y₀, θ₀)) (a := n + 1) (r := 0)
      (L := 1) (K := 4) (fun q _ ↦ norm_nilOdeField_le_one q)
      lipschitzWith_nilOdeField.lipschitzOnWith
      (by simp [max_self])).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα0, fun t ht ↦ (hαd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α hα0 hαd using hloc
  have hagree : ∀ (m n : ℕ) (t : ℝ), t ∈ Ioo (t₀ - (m + 1 : ℝ)) (t₀ + (m + 1 : ℝ)) →
      t ∈ Ioo (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1 : ℝ)) → α m t = α n t := by
    have h : ∀ {m n : ℕ}, m ≤ n → ∀ t ∈ Ioo (t₀ - (m + 1 : ℝ)) (t₀ + (m + 1 : ℝ)),
        α m t = α n t := fun {m n} hmn t ht ↦ by
      have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      exact ODE_solution_unique_of_mem_Ioo (K := 4) (v := fun _ ↦ nilOdeField)
        (s := fun _ ↦ Set.univ) (fun _ _ ↦ lipschitzWith_nilOdeField.lipschitzOnWith)
        ⟨by linarith, by linarith⟩ (fun r hr ↦ ⟨hαd m r hr, trivial⟩)
        (fun r hr ↦ ⟨hαd n r ⟨by linarith [hr.1], by linarith [hr.2]⟩, trivial⟩)
        ((hα0 m).trans (hα0 n).symm) ht
    exact fun m n t hm hn ↦ (le_total m n).elim (fun hle ↦ h hle t hm)
      (fun hle ↦ (h hle t hn).symm)
  have hball : ∀ s : ℝ, s ∈ Ioo (t₀ - (⌊|s - t₀|⌋₊ + 1 : ℝ)) (t₀ + (⌊|s - t₀|⌋₊ + 1 : ℝ)) :=
    fun s ↦ let h := abs_sub_lt_iff.mp (Nat.lt_floor_add_one |s - t₀|); ⟨by linarith, by linarith⟩
  let p : ℝ → ℝ × ℝ × ℝ := fun t ↦ α ⌊|t - t₀|⌋₊ t
  have hpd : ∀ t, HasDerivAt p (nilOdeField (p t)) t := fun t ↦
    (hαd ⌊|t - t₀|⌋₊ t (hball t)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioo_mem_nhds (hball t).1 (hball t).2) fun s hs ↦ hagree _ ⌊|t - t₀|⌋₊ s (hball s) hs)
  refine ⟨p, ⟨by simp [p, hα0 0], fun t _ ↦
    ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hpd t),
     (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
       ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hpd t)),
     (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
       ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hpd t))⟩⟩,
    fun q ⟨hq0, hq⟩ ↦ ODE_solution_unique_univ (K := 4) (v := fun _ ↦ nilOdeField)
      (s := fun _ ↦ Set.univ) (fun _ ↦ lipschitzWith_nilOdeField.lipschitzOnWith)
      (fun t ↦ ⟨(hq t trivial).1.prodMk ((hq t trivial).2.1.prodMk (hq t trivial).2.2), trivial⟩)
      (fun t ↦ ⟨hpd t, trivial⟩) (hq0.trans (by simp [p, hα0 0]))⟩

end NonAttainment

/-! ### First integral `J(t) = (1 + y(t)^2) \tan^2\theta(t)` and system `(sistemanilbis)` -/

section FirstIntegral

/-- The first integral `J(y, \theta) = (1 + y^2) \tan^2\theta` of `(sistema24)`. -/
def nilFirstIntegral (y θ : ℝ) : ℝ :=
  (1 + y ^ 2) * Real.tan θ ^ 2

theorem nilFirstIntegral_def (y θ : ℝ) :
    nilFirstIntegral y θ = (1 + y ^ 2) * Real.tan θ ^ 2 := by
  unfold nilFirstIntegral; rfl

/-- Along any solution of `(sistema24)` with `\cos\theta \neq 0`, the derivative of
`t \mapsto (1 + y(t)^2)\tan^2\theta(t)` vanishes identically. -/
theorem hasDerivAt_nilFirstIntegral_zero {x y θ : ℝ → ℝ} {t : ℝ}
    (ht : HasDerivAt x (Real.cos (θ t)) t ∧ HasDerivAt y (Real.sin (θ t)) t ∧
      HasDerivAt θ (-y t * Real.cos (θ t) * Real.sin (θ t) ^ 2 / (1 + y t ^ 2)) t)
    (hcos : Real.cos (θ t) ≠ 0) :
    HasDerivAt (fun s ↦ nilFirstIntegral (y s) (θ s)) 0 t := by
  have hy1 : HasDerivAt (fun s ↦ 1 + y s ^ 2) (2 * y t ^ 1 * Real.sin (θ t)) t :=
    (ht.2.1.pow 2).const_add 1
  have htan : HasDerivAt (fun s ↦ Real.tan (θ s))
      (1 / Real.cos (θ t) ^ 2 * (-y t * Real.cos (θ t) * Real.sin (θ t) ^ 2 / (1 + y t ^ 2))) t :=
    (Real.hasDerivAt_tan hcos).comp t ht.2.2
  have htan2 : HasDerivAt (fun s ↦ Real.tan (θ s) ^ 2)
      (2 * Real.tan (θ t) ^ 1 *
        (1 / Real.cos (θ t) ^ 2 *
          (-y t * Real.cos (θ t) * Real.sin (θ t) ^ 2 / (1 + y t ^ 2)))) t :=
    htan.pow 2
  have hprod := hy1.mul htan2
  have hy_ne : 1 + y t ^ 2 ≠ 0 := by positivity
  convert hprod using 1
  · rfl
  · rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos, hy_ne]
    ring

/-- `J(t) = (1 + y(t)^2) \tan^2\theta(t)` is constant along any solution of `(sistema24)` on
`\mathbb{R}` with `\cos\theta(t) \neq 0` everywhere, yielding
`(1 + y^2)\sin^2\theta = a\cos^2\theta` with `a = J(0) \ge 0`. -/
theorem nilFirstIntegral_const {x y θ : ℝ → ℝ}
    (hsol : IsNilMinimalCurve x y θ Set.univ) (hcos : ∀ t : ℝ, Real.cos (θ t) ≠ 0) (t : ℝ) :
    nilFirstIntegral (y t) (θ t) = nilFirstIntegral (y 0) (θ 0) ∧
      (1 + y t ^ 2) * Real.sin (θ t) ^ 2 = nilFirstIntegral (y 0) (θ 0) * Real.cos (θ t) ^ 2 := by
  have hconst : nilFirstIntegral (y t) (θ t) = nilFirstIntegral (y 0) (θ 0) :=
    is_const_of_deriv_eq_zero
      (fun s ↦ (hasDerivAt_nilFirstIntegral_zero (hsol s trivial) (hcos s)).differentiableAt)
      (fun s ↦ (hasDerivAt_nilFirstIntegral_zero (hsol s trivial) (hcos s)).deriv) t 0
  refine ⟨hconst, ?_⟩
  have h := congrArg (fun r ↦ r * Real.cos (θ t) ^ 2) hconst
  rw [nilFirstIntegral_def, Real.tan_eq_sin_div_cos] at h
  have hc : Real.cos (θ t) ≠ 0 := hcos t
  calc
    (1 + y t ^ 2) * Real.sin (θ t) ^ 2
      = (1 + y t ^ 2) * (Real.sin (θ t) / Real.cos (θ t)) ^ 2 * Real.cos (θ t) ^ 2 := by
          field_simp [hc]
    _ = nilFirstIntegral (y 0) (θ 0) * Real.cos (θ t) ^ 2 := h

/-- Equivalent first-order reduced ODE system `(sistemanilbis)`:
`x'(t) = \cos\theta(t)`, `y'(t) = \sin\theta(t)`, and
`(1 + y(t)^2) \frac{y'(t)^2}{1 - y'(t)^2} = a`. -/
def IsNilFirstIntegralSystem (a : ℝ) (x y θ : ℝ → ℝ) (s : Set ℝ := Set.univ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt x (Real.cos (θ t)) t ∧
    HasDerivAt y (Real.sin (θ t)) t ∧
    (1 + y t ^ 2) * Real.sin (θ t) ^ 2 / (1 - Real.sin (θ t) ^ 2) = a

@[simp] theorem isNilFirstIntegralSystem_iff (a : ℝ) (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsNilFirstIntegralSystem a x y θ s ↔
      ∀ t ∈ s,
        HasDerivAt x (Real.cos (θ t)) t ∧
        HasDerivAt y (Real.sin (θ t)) t ∧
        (1 + y t ^ 2) * Real.sin (θ t) ^ 2 / (1 - Real.sin (θ t) ^ 2) = a :=
  Iff.rfl

/-- Any solution of `(sistema24)` on `\mathbb{R}` with `\cos\theta(t) \neq 0` satisfies
`(sistemanilbis)` with `a = J(0) \ge 0`. -/
theorem isNilMinimalCurve_imp_isNilFirstIntegralSystem {x y θ : ℝ → ℝ}
    (hsol : IsNilMinimalCurve x y θ Set.univ) (hcos : ∀ t : ℝ, Real.cos (θ t) ≠ 0) :
    IsNilFirstIntegralSystem (nilFirstIntegral (y 0) (θ 0)) x y θ Set.univ := by
  intro t _
  refine ⟨(hsol t trivial).1, (hsol t trivial).2.1, ?_⟩
  have h1 := (nilFirstIntegral_const hsol hcos t).2
  have hcs : 1 - Real.sin (θ t) ^ 2 = Real.cos (θ t) ^ 2 := by
    linear_combination -Real.cos_sq_add_sin_sq (θ t)
  rw [hcs, h1]
  have hc : Real.cos (θ t) ^ 2 ≠ 0 := pow_ne_zero 2 (hcos t)
  exact mul_div_cancel_right₀ _ hc

/-- Converse equivalence `(sistemanilbis) → (sistema24)` for `a > 0` (`main.tex:410–417`):
any differentiable solution `(x, y, \theta)` of `(sistemanilbis)` with `a > 0` solves
`(sistema24)` (`IsNilMinimalCurve`). -/
theorem isNilFirstIntegralSystem_imp_isNilMinimalCurve {a : ℝ} (ha : 0 < a) {x y θ : ℝ → ℝ}
    (hθ : Differentiable ℝ θ) (hsys : IsNilFirstIntegralSystem a x y θ Set.univ) :
    IsNilMinimalCurve x y θ Set.univ := by
  intro t _
  obtain ⟨hx, hy, hint⟩ := hsys t trivial
  have hcos_sq_ne : ∀ s : ℝ, Real.cos (θ s) ^ 2 ≠ 0 := fun s h0 ↦ by
    have hs := (hsys s trivial).2.2
    have hcs : 1 - Real.sin (θ s) ^ 2 = Real.cos (θ s) ^ 2 := by
      linear_combination -Real.cos_sq_add_sin_sq (θ s)
    rw [hcs, h0, div_zero] at hs
    linarith
  have hsin_ne : Real.sin (θ t) ≠ 0 := fun h0 ↦ by
    have hcs : 1 - Real.sin (θ t) ^ 2 = Real.cos (θ t) ^ 2 := by
      linear_combination -Real.cos_sq_add_sin_sq (θ t)
    rw [hcs] at hint
    have hmul : (1 + y t ^ 2) * Real.sin (θ t) ^ 2 = a * Real.cos (θ t) ^ 2 := by
      rwa [div_eq_iff (hcos_sq_ne t)] at hint
    rw [h0] at hmul
    have hcos_pos : 0 < Real.cos (θ t) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (hcos_sq_ne t).symm
    nlinarith
  have hconst_eq : ∀ s : ℝ, (1 + y s ^ 2) * Real.sin (θ s) ^ 2 - a * Real.cos (θ s) ^ 2 = 0 :=
    fun s ↦ by
    have hs := (hsys s trivial).2.2
    have hcs : 1 - Real.sin (θ s) ^ 2 = Real.cos (θ s) ^ 2 := by
      linear_combination -Real.cos_sq_add_sin_sq (θ s)
    rw [hcs] at hs
    rw [div_eq_iff (hcos_sq_ne s)] at hs
    linarith
  let F : ℝ → ℝ := fun s ↦ (1 + y s ^ 2) * Real.sin (θ s) ^ 2 - a * Real.cos (θ s) ^ 2
  have hF0 : F = fun _ ↦ 0 := funext hconst_eq
  have hθt : HasDerivAt θ (deriv θ t) t := (hθ t).hasDerivAt
  have hF_deriv : HasDerivAt F
      (2 * y t * Real.sin (θ t) ^ 3 +
        2 * Real.sin (θ t) * Real.cos (θ t) * (1 + y t ^ 2 + a) * deriv θ t) t := by
    have hy1 : HasDerivAt (fun s ↦ 1 + y s ^ 2) (2 * y t ^ 1 * Real.sin (θ t)) t :=
      (hy.pow 2).const_add 1
    have hsin2 : HasDerivAt (fun s ↦ Real.sin (θ s) ^ 2)
        (2 * Real.sin (θ t) ^ 1 * (Real.cos (θ t) * deriv θ t)) t :=
      ((Real.hasDerivAt_sin (θ t)).comp t hθt).pow 2
    have hcos2 : HasDerivAt (fun s ↦ Real.cos (θ s) ^ 2)
        (2 * Real.cos (θ t) ^ 1 * (-Real.sin (θ t) * deriv θ t)) t :=
      ((Real.hasDerivAt_cos (θ t)).comp t hθt).pow 2
    convert (hy1.mul hsin2).sub (hcos2.const_mul a) using 1
    ring
  have hderiv_zero :
      2 * y t * Real.sin (θ t) ^ 3 +
        2 * Real.sin (θ t) * Real.cos (θ t) * (1 + y t ^ 2 + a) * deriv θ t = 0 := by
    have h0 := (hF_deriv.congr_of_eventuallyEq (Eventually.of_forall (fun s ↦ (hconst_eq s).symm ▸
      rfl))).unique (hasDerivAt_const t (0 : ℝ))
    exact h0
  have h_identity : (1 + y t ^ 2 + a) * Real.cos (θ t) ^ 2 = 1 + y t ^ 2 := by
    have h0 := hconst_eq t
    have htrig := Real.cos_sq_add_sin_sq (θ t)
    linear_combination -h0 + (1 + y t ^ 2) * htrig
  have hcos_ne : Real.cos (θ t) ≠ 0 := fun h0 ↦ hcos_sq_ne t (by simp [h0])
  have hfac_ne : 1 + y t ^ 2 + a ≠ 0 := by positivity
  have hθ'_eq : deriv θ t = -y t * Real.cos (θ t) * Real.sin (θ t) ^ 2 / (1 + y t ^ 2) := by
    have hmul : 2 * Real.sin (θ t) *
        (y t * Real.sin (θ t) ^ 2 + Real.cos (θ t) * (1 + y t ^ 2 + a) * deriv θ t) = 0 := by
      linarith
    have hinner := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hsin_ne)
    have hθ_step : deriv θ t =
        -y t * Real.sin (θ t) ^ 2 / (Real.cos (θ t) * (1 + y t ^ 2 + a)) := by
      rw [eq_div_iff (mul_ne_zero hcos_ne hfac_ne)]; linarith
    have hy_ne : 1 + y t ^ 2 ≠ 0 := by positivity
    rw [hθ_step, div_eq_div_iff (mul_ne_zero hcos_ne hfac_ne) hy_ne]
    calc (-y t * Real.sin (θ t) ^ 2) * (1 + y t ^ 2)
        = (-y t * Real.sin (θ t) ^ 2) * ((1 + y t ^ 2 + a) * Real.cos (θ t) ^ 2) := by
          rw [h_identity]
      _ = (-y t * Real.cos (θ t) * Real.sin (θ t) ^ 2) *
            (Real.cos (θ t) * (1 + y t ^ 2 + a)) := by ring
  refine ⟨hx, hy, ?_⟩
  rwa [← hθ'_eq]

end FirstIntegral

/-! ### Explicit integration `(yt)` and `(xt)` -/

section ExplicitIntegration

/-- The smooth strictly increasing function `f : \mathbb{R} \to \mathbb{R}` defined for `a \ge 0` by
`f(u) = \frac{1}{2}(1 + a)\ln(u + \sqrt{1 + a + u^2}) + \frac{1}{2} u \sqrt{1 + a + u^2}`. -/
def nilDiffMap (a u : ℝ) : ℝ :=
  (1 / 2) * (1 + a) * Real.log (u + Real.sqrt (1 + a + u ^ 2)) +
    (1 / 2) * u * Real.sqrt (1 + a + u ^ 2)

theorem nilDiffMap_def (a u : ℝ) :
    nilDiffMap a u =
      (1 / 2) * (1 + a) * Real.log (u + Real.sqrt (1 + a + u ^ 2)) +
        (1 / 2) * u * Real.sqrt (1 + a + u ^ 2) := by
  unfold nilDiffMap; rfl

private theorem add_sqrt_one_add_pos {a : ℝ} (ha : 0 < 1 + a) (u : ℝ) :
    0 < u + Real.sqrt (1 + a + u ^ 2) := by
  have hpos : 0 < 1 + a + u ^ 2 := by positivity
  have hsub : 0 < Real.sqrt (1 + a + u ^ 2) - u := by
    by_cases hu : u ≤ 0
    · have hsq : 0 < Real.sqrt (1 + a + u ^ 2) := Real.sqrt_pos.mpr hpos
      linarith
    · push Not at hu
      have hlt : u < Real.sqrt (1 + a + u ^ 2) := by
        calc
          u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu.le).symm
          _ < Real.sqrt (1 + a + u ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
      linarith
  have hprod : (Real.sqrt (1 + a + u ^ 2) - u) * (u + Real.sqrt (1 + a + u ^ 2)) = 1 + a := by
    calc
      (Real.sqrt (1 + a + u ^ 2) - u) * (u + Real.sqrt (1 + a + u ^ 2))
        = Real.sqrt (1 + a + u ^ 2) ^ 2 - u ^ 2 := by ring
      _ = (1 + a + u ^ 2) - u ^ 2 := by rw [Real.sq_sqrt hpos.le]
      _ = 1 + a := by ring
  nlinarith

/-- Derivative of `nilDiffMap a` at `u` when `1 + a > 0`:
`(nilDiffMap a)'(u) = \sqrt{1 + a + u^2}`. -/
theorem hasDerivAt_nilDiffMap {a : ℝ} (ha : 0 < 1 + a) (u : ℝ) :
    HasDerivAt (nilDiffMap a) (Real.sqrt (1 + a + u ^ 2)) u := by
  have hpos : 0 < 1 + a + u ^ 2 := by positivity
  set R : ℝ → ℝ := fun v ↦ Real.sqrt (1 + a + v ^ 2)
  change HasDerivAt (nilDiffMap a) (R u) u
  have hR_ne : R u ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hR_sq : R u ^ 2 = 1 + a + u ^ 2 := Real.sq_sqrt hpos.le
  have hR : HasDerivAt R ((1 * u + u * 1) / (2 * R u)) u := by
    have h := (((hasDerivAt_id u).mul (hasDerivAt_id u)).const_add (1 + a)).sqrt
      (by nlinarith : 1 + a + u * u ≠ 0)
    convert h using 1
    · ext v
      simp [R, sq]
    · simp [R, sq]
  have hsum_pos : u + R u ≠ 0 := (add_sqrt_one_add_pos ha u).ne'
  have hsum : HasDerivAt (fun v ↦ v + R v) (1 + (1 * u + u * 1) / (2 * R u)) u :=
    (hasDerivAt_id u).add hR
  have hlog : HasDerivAt (fun v ↦ Real.log (v + R v))
      ((1 + (1 * u + u * 1) / (2 * R u)) / (u + R u)) u :=
    hsum.log hsum_pos
  have hmul : HasDerivAt (fun v ↦ v * R v) (1 * R u + u * ((1 * u + u * 1) / (2 * R u))) u :=
    (hasDerivAt_id u).mul hR
  have hcomb := (hlog.const_mul ((1 / 2) * (1 + a))).add (hmul.const_mul (1 / 2))
  convert hcomb using 1
  · ext v
    simp [nilDiffMap, R, mul_assoc]
  · field_simp [hR_ne, hsum_pos]
    ring_nf
    rw [show R u ^ 3 = R u * R u ^ 2 by ring, hR_sq]
    ring

/-- `nilDiffMap a` is strictly increasing whenever `1 + a > 0` (in particular for `a \ge 0`). -/
theorem strictMono_nilDiffMap {a : ℝ} (ha : 0 < 1 + a) : StrictMono (nilDiffMap a) := by
  intro u v huv
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (nilDiffMap a)
    (fun w ↦ Real.sqrt (1 + a + w ^ 2)) huv
    (fun w _ ↦ (hasDerivAt_nilDiffMap ha w).continuousAt.continuousWithinAt)
    (fun w _ ↦ hasDerivAt_nilDiffMap ha w)
  have hpos : 0 < Real.sqrt (1 + a + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hc, div_pos_iff_of_pos_right (sub_pos.mpr huv)] at hpos
  linarith

private theorem nilDiffMap_linear_lower {a : ℝ} (ha : 0 < 1 + a) {u : ℝ} (hu : 0 ≤ u) :
    nilDiffMap a 0 + Real.sqrt (1 + a) * u ≤ nilDiffMap a u := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (nilDiffMap a)
      (fun v ↦ Real.sqrt (1 + a + v ^ 2)) hpos
      (fun v _ ↦ (hasDerivAt_nilDiffMap ha v).continuousAt.continuousWithinAt)
      (fun v _ ↦ hasDerivAt_nilDiffMap ha v)
    rw [sub_zero, eq_div_iff hpos.ne'] at hc
    have hge : Real.sqrt (1 + a) ≤ Real.sqrt (1 + a + c ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
    nlinarith

private theorem nilDiffMap_linear_upper {a : ℝ} (ha : 0 < 1 + a) {u : ℝ} (hu : u ≤ 0) :
    nilDiffMap a u ≤ nilDiffMap a 0 + Real.sqrt (1 + a) * u := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hneg : u < 0 := lt_of_le_of_ne hu hu0
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (nilDiffMap a)
      (fun v ↦ Real.sqrt (1 + a + v ^ 2)) hneg
      (fun v _ ↦ (hasDerivAt_nilDiffMap ha v).continuousAt.continuousWithinAt)
      (fun v _ ↦ hasDerivAt_nilDiffMap ha v)
    have hne : 0 - u ≠ 0 := by linarith
    rw [eq_div_iff hne] at hc
    have hge : Real.sqrt (1 + a) ≤ Real.sqrt (1 + a + c ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
    nlinarith

/-- `nilDiffMap a u \to +\infty` as `u \to +\infty`. -/
theorem tendsto_nilDiffMap_atTop {a : ℝ} (ha : 0 < 1 + a) :
    Tendsto (nilDiffMap a) atTop atTop := by
  have hlin : Tendsto (fun u : ℝ ↦ nilDiffMap a 0 + Real.sqrt (1 + a) * u) atTop atTop :=
    tendsto_atTop_add_const_left atTop (nilDiffMap a 0)
      (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr ha))
  exact tendsto_atTop_mono' atTop
    (eventually_ge_atTop 0 |>.mono fun u hu ↦ nilDiffMap_linear_lower ha hu) hlin

/-- `nilDiffMap a u \to -\infty` as `u \to -\infty`. -/
theorem tendsto_nilDiffMap_atBot {a : ℝ} (ha : 0 < 1 + a) :
    Tendsto (nilDiffMap a) atBot atBot := by
  have hlin : Tendsto (fun u : ℝ ↦ nilDiffMap a 0 + Real.sqrt (1 + a) * u) atBot atBot :=
    tendsto_atBot_add_const_left atBot (nilDiffMap a 0)
      (tendsto_id.const_mul_atBot (Real.sqrt_pos.mpr ha))
  exact tendsto_atBot_mono' atBot
    (eventually_le_atBot 0 |>.mono fun u hu ↦ nilDiffMap_linear_upper ha hu) hlin

/-- `nilDiffMap a` is surjective onto `\mathbb{R}` whenever `1 + a > 0`. -/
theorem surjective_nilDiffMap {a : ℝ} (ha : 0 < 1 + a) : Function.Surjective (nilDiffMap a) := by
  have hcont : Continuous (nilDiffMap a) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_nilDiffMap ha u).continuousAt
  exact hcont.surjective (tendsto_nilDiffMap_atTop ha) (tendsto_nilDiffMap_atBot ha)

/-- Order isomorphism `f : \mathbb{R} \simeq_o \mathbb{R}` associated to `nilDiffMap a` for
`0 < 1 + a`. -/
def nilDiffOrderIso {a : ℝ} (ha : 0 < 1 + a) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (nilDiffMap a) (strictMono_nilDiffMap ha)
    (surjective_nilDiffMap ha)

/-- Inverse function `f^{-1} : \mathbb{R} \to \mathbb{R}` of `nilDiffMap a` (defined for `a \ge 0`,
and extended by `0` outside). -/
def nilDiffInv (a s : ℝ) : ℝ :=
  if ha : 0 ≤ a then (nilDiffOrderIso (by linarith : 0 < 1 + a)).symm s else 0

@[simp] theorem nilDiffMap_nilDiffInv {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    nilDiffMap a (nilDiffInv a s) = s := by
  simp only [nilDiffInv, ha, ↓reduceDIte]
  exact (nilDiffOrderIso (by linarith : 0 < 1 + a)).apply_symm_apply s

@[simp] theorem nilDiffInv_nilDiffMap {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    nilDiffInv a (nilDiffMap a u) = u := by
  simp only [nilDiffInv, ha, ↓reduceDIte]
  exact (nilDiffOrderIso (by linarith : 0 < 1 + a)).symm_apply_apply u

/-- Derivative of `nilDiffInv a`: `(f^{-1})'(s) = (1 + a + (f^{-1}(s))^2)^{-1/2}`. -/
theorem hasDerivAt_nilDiffInv {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    HasDerivAt (nilDiffInv a) (Real.sqrt (1 + a + nilDiffInv a s ^ 2))⁻¹ s := by
  have ha' : 0 < 1 + a := by linarith
  have hcont : ContinuousAt (nilDiffInv a) s := by
    have heq : nilDiffInv a = ⇑(nilDiffOrderIso ha').symm := funext fun r ↦ by
      simp only [nilDiffInv, ha, ↓reduceDIte]
    rw [heq]
    exact (nilDiffOrderIso ha').symm.continuous.continuousAt
  refine HasDerivAt.of_local_left_inverse hcont (hasDerivAt_nilDiffMap ha' (nilDiffInv a s))
    ?_ (Eventually.of_forall fun r ↦ nilDiffMap_nilDiffInv ha r)
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Explicit `y`-coordinate `(yt)` of the minimal generating curve with parameter `a > 0` and
integration constant `c₁`: `y(t) = f^{-1}(\sqrt{a}\,t + c_1)`. -/
def nilExplicitY (a c₁ t : ℝ) : ℝ :=
  nilDiffInv a (Real.sqrt a * t + c₁)

theorem nilExplicitY_def (a c₁ t : ℝ) :
    nilExplicitY a c₁ t = nilDiffInv a (Real.sqrt a * t + c₁) := by unfold nilExplicitY; rfl

/-- Explicit `x`-coordinate `(xt)` of the minimal generating curve with parameters `a > 0`, `c₁`,
and `c₂`: `x(t) = c_2 + \frac{1}{2\sqrt{a}}(\mathrm{arsinh}(y(t)) + y(t)\sqrt{1 + y(t)^2})`.
-/
def nilExplicitX (a c₁ c₂ t : ℝ) : ℝ :=
  c₂ + (1 / (2 * Real.sqrt a)) *
    (Real.arsinh (nilExplicitY a c₁ t) +
      nilExplicitY a c₁ t * Real.sqrt (1 + nilExplicitY a c₁ t ^ 2))

/-- Explicit tangent angle `\theta(t) = \arctan(\sqrt{a} / \sqrt{1 + y(t)^2}) \in (0, \pi / 2)`
along `(yt)`–`(xt)`. -/
def nilExplicitTheta (a c₁ t : ℝ) : ℝ :=
  Real.arctan (Real.sqrt a / Real.sqrt (1 + nilExplicitY a c₁ t ^ 2))

theorem nilExplicitTheta_mem_Ioo {a : ℝ} (ha : 0 < a) (c₁ t : ℝ) :
    nilExplicitTheta a c₁ t ∈ Set.Ioo 0 (Real.pi / 2) := by
  refine ⟨Real.arctan_pos.mpr ?_, Real.arctan_lt_pi_div_two _⟩
  exact div_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr (by positivity))

private theorem sin_nilExplicitTheta {a : ℝ} (ha : 0 < a) (c₁ t : ℝ) :
    Real.sin (nilExplicitTheta a c₁ t) =
      Real.sqrt a / Real.sqrt (1 + a + nilExplicitY a c₁ t ^ 2) := by
  set y := nilExplicitY a c₁ t
  change Real.sin (Real.arctan (Real.sqrt a / Real.sqrt (1 + y ^ 2))) =
    Real.sqrt a / Real.sqrt (1 + a + y ^ 2)
  have hy_pos : 0 < 1 + y ^ 2 := by positivity
  have hay_pos : 0 < 1 + a + y ^ 2 := by positivity
  have h1 : 1 + (Real.sqrt a / Real.sqrt (1 + y ^ 2)) ^ 2 =
      (1 + a + y ^ 2) / (1 + y ^ 2) := by
    rw [div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hy_pos.le]
    field_simp [hy_pos.ne']
    ring
  rw [Real.sin_arctan, h1, Real.sqrt_div hay_pos.le]
  have hsy : Real.sqrt (1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
  have hsay : Real.sqrt (1 + a + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hay_pos).ne'
  field_simp [hsy, hsay]

private theorem cos_nilExplicitTheta {a : ℝ} (ha : 0 < a) (c₁ t : ℝ) :
    Real.cos (nilExplicitTheta a c₁ t) =
      Real.sqrt (1 + nilExplicitY a c₁ t ^ 2) / Real.sqrt (1 + a + nilExplicitY a c₁ t ^ 2) := by
  set y := nilExplicitY a c₁ t
  change Real.cos (Real.arctan (Real.sqrt a / Real.sqrt (1 + y ^ 2))) =
    Real.sqrt (1 + y ^ 2) / Real.sqrt (1 + a + y ^ 2)
  have hy_pos : 0 < 1 + y ^ 2 := by positivity
  have hay_pos : 0 < 1 + a + y ^ 2 := by positivity
  have h1 : 1 + (Real.sqrt a / Real.sqrt (1 + y ^ 2)) ^ 2 =
      (1 + a + y ^ 2) / (1 + y ^ 2) := by
    rw [div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hy_pos.le]
    field_simp [hy_pos.ne']
    ring
  rw [Real.cos_arctan, h1, Real.sqrt_div hay_pos.le]
  have hsy : Real.sqrt (1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
  have hsay : Real.sqrt (1 + a + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hay_pos).ne'
  field_simp [hsy, hsay]

theorem hasDerivAt_nilExplicitY {a : ℝ} (ha : 0 < a) (c₁ t : ℝ) :
    HasDerivAt (nilExplicitY a c₁) (Real.sin (nilExplicitTheta a c₁ t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt a * s + c₁) (Real.sqrt a) t := by
    simpa using ((hasDerivAt_id t).const_mul (Real.sqrt a)).add_const c₁
  have hcomp := (hasDerivAt_nilDiffInv ha.le (Real.sqrt a * t + c₁)).comp t hlin
  convert hcomp using 1
  · rfl
  · rw [sin_nilExplicitTheta ha c₁ t, div_eq_inv_mul]
    unfold nilExplicitY
    rw [mul_comm]

theorem hasDerivAt_nilExplicitX {a : ℝ} (ha : 0 < a) (c₁ c₂ t : ℝ) :
    HasDerivAt (nilExplicitX a c₁ c₂) (Real.cos (nilExplicitTheta a c₁ t)) t := by
  set y : ℝ → ℝ := nilExplicitY a c₁
  have hy : HasDerivAt y (Real.sin (nilExplicitTheta a c₁ t)) t :=
    hasDerivAt_nilExplicitY ha c₁ t
  have hpos : 0 < 1 + y t ^ 2 := by positivity
  have hsq_ne : Real.sqrt (1 + y t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq_sq : Real.sqrt (1 + y t ^ 2) ^ 2 = 1 + y t ^ 2 := Real.sq_sqrt hpos.le
  have harsinh : HasDerivAt (fun s ↦ Real.arsinh (y s))
      ((Real.sqrt (1 + y t ^ 2))⁻¹ * Real.sin (nilExplicitTheta a c₁ t)) t :=
    hy.arsinh
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (1 + y s ^ 2))
      ((2 * y t ^ 1 * Real.sin (nilExplicitTheta a c₁ t)) / (2 * Real.sqrt (1 + y t ^ 2))) t :=
    ((hy.pow 2).const_add 1).sqrt hpos.ne'
  have hprod : HasDerivAt (fun s ↦ y s * Real.sqrt (1 + y s ^ 2))
      (Real.sin (nilExplicitTheta a c₁ t) * Real.sqrt (1 + y t ^ 2) +
        y t * ((2 * y t ^ 1 * Real.sin (nilExplicitTheta a c₁ t)) /
          (2 * Real.sqrt (1 + y t ^ 2)))) t :=
    hy.mul hsqrt
  have htotal := ((harsinh.add hprod).const_mul (1 / (2 * Real.sqrt a))).const_add c₂
  convert htotal using 1
  · rfl
  · rw [cos_nilExplicitTheta ha c₁ t, sin_nilExplicitTheta ha c₁ t]
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsay : Real.sqrt (1 + a + y t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsa, hsq_ne, hsay]
    linarith [hsq_sq]

theorem hasDerivAt_nilExplicitTheta {a : ℝ} (ha : 0 < a) (c₁ t : ℝ) :
    HasDerivAt (nilExplicitTheta a c₁)
      (-nilExplicitY a c₁ t * Real.cos (nilExplicitTheta a c₁ t) *
        Real.sin (nilExplicitTheta a c₁ t) ^ 2 / (1 + nilExplicitY a c₁ t ^ 2)) t := by
  set y : ℝ → ℝ := nilExplicitY a c₁
  have hy : HasDerivAt y (Real.sin (nilExplicitTheta a c₁ t)) t :=
    hasDerivAt_nilExplicitY ha c₁ t
  have hpos : 0 < 1 + y t ^ 2 := by positivity
  have hsq_ne : Real.sqrt (1 + y t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq_sq : Real.sqrt (1 + y t ^ 2) ^ 2 = 1 + y t ^ 2 := Real.sq_sqrt hpos.le
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (1 + y s ^ 2))
      ((2 * y t ^ 1 * Real.sin (nilExplicitTheta a c₁ t)) / (2 * Real.sqrt (1 + y t ^ 2))) t :=
    ((hy.pow 2).const_add 1).sqrt hpos.ne'
  have hdiv : HasDerivAt (fun s ↦ Real.sqrt a * (Real.sqrt (1 + y s ^ 2))⁻¹)
      (Real.sqrt a * (-((2 * y t ^ 1 * Real.sin (nilExplicitTheta a c₁ t)) /
        (2 * Real.sqrt (1 + y t ^ 2))) / Real.sqrt (1 + y t ^ 2) ^ 2)) t :=
    (hsqrt.inv hsq_ne).const_mul (Real.sqrt a)
  have harctan := hdiv.arctan
  convert harctan using 1
  · ext s
    simp [nilExplicitTheta, div_eq_mul_inv, y]
  · rw [cos_nilExplicitTheta ha c₁ t, sin_nilExplicitTheta ha c₁ t]
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsay : Real.sqrt (1 + a + y t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsay_sq : Real.sqrt (1 + a + y t ^ 2) ^ 2 = 1 + a + y t ^ 2 := Real.sq_sqrt (by positivity)
    have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    dsimp only [y] at hsq_sq hsay_sq
    rw [hsq_sq]
    field_simp [hsa, hsq_ne, hsay, hpos.ne']
    rw [hsq_sq, hsay_sq, ha_sq]
    ring

/-- Main explicit integration theorem: for every `a > 0` and `c₁, c₂ \in \mathbb{R}`, the curve
`(nilExplicitX a c₁ c₂, nilExplicitY a c₁, nilExplicitTheta a c₁)` solves both `(sistema24)`
and `(sistemanilbis)` on `\mathbb{R}` with first integral `a`. -/
theorem isNilMinimalCurve_nilExplicit {a : ℝ} (ha : 0 < a) (c₁ c₂ : ℝ) :
    IsNilMinimalCurve (nilExplicitX a c₁ c₂) (nilExplicitY a c₁) (nilExplicitTheta a c₁) Set.univ ∧
      IsNilFirstIntegralSystem a (nilExplicitX a c₁ c₂) (nilExplicitY a c₁)
        (nilExplicitTheta a c₁) Set.univ := by
  have hmin : IsNilMinimalCurve (nilExplicitX a c₁ c₂) (nilExplicitY a c₁)
      (nilExplicitTheta a c₁) Set.univ := fun t _ ↦
    ⟨hasDerivAt_nilExplicitX ha c₁ c₂ t, hasDerivAt_nilExplicitY ha c₁ t,
      hasDerivAt_nilExplicitTheta ha c₁ t⟩
  refine ⟨hmin, fun t _ ↦ ⟨(hmin t trivial).1, (hmin t trivial).2.1, ?_⟩⟩
  rw [sin_nilExplicitTheta ha c₁ t]
  set y := nilExplicitY a c₁ t
  have hay_pos : 0 < 1 + a + y ^ 2 := by positivity
  have hsay_sq : Real.sqrt (1 + a + y ^ 2) ^ 2 = 1 + a + y ^ 2 := Real.sq_sqrt hay_pos.le
  have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hy_ne : 1 + y ^ 2 ≠ 0 := by positivity
  change (1 + y ^ 2) * (Real.sqrt a / Real.sqrt (1 + a + y ^ 2)) ^ 2 /
    (1 - (Real.sqrt a / Real.sqrt (1 + a + y ^ 2)) ^ 2) = a
  rw [div_pow, ha_sq, hsay_sq]
  have hsub : 1 - a / (1 + a + y ^ 2) = (1 + y ^ 2) / (1 + a + y ^ 2) := by
    field_simp [hay_pos.ne']
    ring
  rw [hsub]
  field_simp [hay_pos.ne', hy_ne]

/-- Every nonconstant-angle minimal generating curve with `\theta(0) \in (k\pi/2, (k+1)\pi/2)`
remains in that open quadrant interval for all `t \in \mathbb{R}`. -/
theorem theta_mem_Ioo_of_isNilMinimalCurve {x y θ : ℝ → ℝ}
    (hsol : IsNilMinimalCurve x y θ Set.univ) (hnc : ¬∃ θ₀, ∀ t, θ t = θ₀) {k : ℤ}
    (h0 : θ 0 ∈ Set.Ioo (k * (Real.pi / 2)) ((k + 1) * (Real.pi / 2))) (t : ℝ) :
    θ t ∈ Set.Ioo (k * (Real.pi / 2)) ((k + 1) * (Real.pi / 2)) := by
  have hc : ContinuousOn θ (uIcc 0 t) :=
    fun s _ ↦ (hsol s trivial).2.2.continuousAt.continuousWithinAt
  refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
  · obtain ⟨c, _, h⟩ := intermediate_value_uIcc hc (Set.mem_uIcc.mpr (Or.inr ⟨hle, h0.1.le⟩))
    exact theta_ne_mul_pi_div_two_of_isNilMinimalCurve hsol hnc c k h
  · obtain ⟨c, _, h⟩ := intermediate_value_uIcc hc (Set.mem_uIcc.mpr (Or.inl ⟨h0.2.le, hge⟩))
    exact theta_ne_mul_pi_div_two_of_isNilMinimalCurve hsol hnc c (k + 1) (by push_cast; exact h)

/-- Completeness of `(yt)`–`(xt)`: every solution of `(sistema24)` on `\mathbb{R}` with
`\theta(0) \in (0, \pi / 2)` agrees globally with `(nilExplicitX, nilExplicitY, nilExplicitTheta)`.
-/
theorem nilMinimalCurve_eq_nilExplicit_of_mem_Ioo {x y θ : ℝ → ℝ}
    (hsol : IsNilMinimalCurve x y θ Set.univ) (h0 : θ 0 ∈ Set.Ioo 0 (Real.pi / 2)) :
    let a := nilFirstIntegral (y 0) (θ 0)
    let c₁ := nilDiffMap a (y 0)
    let c₂ := x 0 - (1 / (2 * Real.sqrt a)) *
      (Real.arsinh (y 0) + y 0 * Real.sqrt (1 + y 0 ^ 2))
    x = nilExplicitX a c₁ c₂ ∧ y = nilExplicitY a c₁ ∧ θ = nilExplicitTheta a c₁ := by
  dsimp only; set a := nilFirstIntegral (y 0) (θ 0); set c₁ := nilDiffMap a (y 0)
  set c₂ := x 0 - (1 / (2 * Real.sqrt a)) * (Real.arsinh (y 0) + y 0 * Real.sqrt (1 + y 0 ^ 2))
  have ha_eq : a = (1 + y 0 ^ 2) * Real.tan (θ 0) ^ 2 := nilFirstIntegral_def (y 0) (θ 0)
  have htan : 0 < Real.tan (θ 0) := Real.tan_pos_of_pos_of_lt_pi_div_two h0.1 h0.2
  have ha : 0 < a := by rw [ha_eq]; positivity
  have hexp := (isNilMinimalCurve_nilExplicit ha c₁ c₂).1
  have hy0 : nilExplicitY a c₁ 0 = y 0 := by simp [nilExplicitY, c₁, nilDiffInv_nilDiffMap ha.le]
  have hx0 : nilExplicitX a c₁ c₂ 0 = x 0 := by simp only [nilExplicitX, hy0, c₂]; ring
  have hθ0 : nilExplicitTheta a c₁ 0 = θ 0 := by
    have hy1 : 0 < 1 + y 0 ^ 2 := by positivity
    rw [nilExplicitTheta, hy0, ha_eq, Real.sqrt_mul hy1.le, Real.sqrt_sq htan.le,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hy1).ne',
      Real.arctan_tan (by linarith [Real.pi_pos, h0.1]) h0.2]
  have heq : (fun t ↦ (x t, y t, θ t)) =
      fun t ↦ (nilExplicitX a c₁ c₂ t, nilExplicitY a c₁ t, nilExplicitTheta a c₁ t) :=
    ODE_solution_unique_univ (K := 4) (v := fun _ ↦ nilOdeField) (s := fun _ ↦ Set.univ)
      (t₀ := 0) (fun _ ↦ lipschitzWith_nilOdeField.lipschitzOnWith)
      (fun t ↦ ⟨(hsol t trivial).1.prodMk ((hsol t trivial).2.1.prodMk (hsol t trivial).2.2),
        trivial⟩)
      (fun t ↦ ⟨(hexp t trivial).1.prodMk ((hexp t trivial).2.1.prodMk (hexp t trivial).2.2),
        trivial⟩) (by simp [hx0, hy0, hθ0])
  exact ⟨funext fun t ↦ congrArg Prod.fst (congrFun heq t),
    funext fun t ↦ congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (congrFun heq t),
    funext fun t ↦ congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (congrFun heq t)⟩

/-- Discrete reflection symmetry `(x, y, \theta) \mapsto (x, -y, -\theta)` of `(sistema24)`. -/
theorem isNilMinimalCurve_neg_y_neg_theta {x y θ : ℝ → ℝ} {s : Set ℝ}
    (hsol : IsNilMinimalCurve x y θ s) :
    IsNilMinimalCurve x (fun t ↦ -y t) (fun t ↦ -θ t) s := fun t ht ↦ by
  obtain ⟨hx, hy, hθ⟩ := hsol t ht
  refine ⟨by simpa [Real.cos_neg] using hx, ?_, ?_⟩
  · convert hy.neg using 1; rw [Real.sin_neg]
  · convert hθ.neg using 1; dsimp only; rw [Real.cos_neg, Real.sin_neg]; ring

/-- Discrete central symmetry `(x, y, \theta) \mapsto (-x, -y, \theta + \pi)` of `(sistema24)`. -/
theorem isNilMinimalCurve_neg_xy_add_pi {x y θ : ℝ → ℝ} {s : Set ℝ}
    (hsol : IsNilMinimalCurve x y θ s) :
    IsNilMinimalCurve (fun t ↦ -x t) (fun t ↦ -y t) (fun t ↦ θ t + Real.pi) s :=
  fun t ht ↦ by
  obtain ⟨hx, hy, hθ⟩ := hsol t ht
  refine ⟨?_, ?_, ?_⟩
  · convert hx.neg using 1; dsimp only; rw [Real.cos_add_pi]
  · convert hy.neg using 1; dsimp only; rw [Real.sin_add_pi]
  · convert hθ.add_const Real.pi using 1; dsimp only; rw [Real.cos_add_pi, Real.sin_add_pi]; ring

/-- Discrete reflection symmetry `(x, y, \theta) \mapsto (-x, y, \pi - \theta)` of `(sistema24)`.
-/
theorem isNilMinimalCurve_neg_x_pi_sub_theta {x y θ : ℝ → ℝ} {s : Set ℝ}
    (hsol : IsNilMinimalCurve x y θ s) :
    IsNilMinimalCurve (fun t ↦ -x t) y (fun t ↦ Real.pi - θ t) s := fun t ht ↦ by
  obtain ⟨hx, hy, hθ⟩ := hsol t ht
  refine ⟨?_, by simpa [Real.sin_pi_sub] using hy, ?_⟩
  · convert hx.neg using 1; dsimp only; rw [Real.cos_pi_sub]
  · convert (hasDerivAt_const t Real.pi).sub hθ using 1
    dsimp only; rw [Real.cos_pi_sub, Real.sin_pi_sub]; ring

/-- Periodicity symmetry `(x, y, \theta) \mapsto (x, y, \theta + 2m\pi)` of `(sistema24)`. -/
theorem isNilMinimalCurve_add_two_mul_pi {x y θ : ℝ → ℝ} {s : Set ℝ}
    (hsol : IsNilMinimalCurve x y θ s) (m : ℤ) :
    IsNilMinimalCurve x y (fun t ↦ θ t + 2 * m * Real.pi) s := fun t ht ↦ by
  obtain ⟨hx, hy, hθ⟩ := hsol t ht
  have hcos : Real.cos (θ t + 2 * m * Real.pi) = Real.cos (θ t) := by
    rw [show θ t + 2 * m * Real.pi = θ t + m * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin (θ t + 2 * m * Real.pi) = Real.sin (θ t) := by
    rw [show θ t + 2 * m * Real.pi = θ t + m * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  refine ⟨hcos ▸ hx, hsin ▸ hy, ?_⟩
  rw [hcos, hsin]
  exact hθ.add_const _

/-- Discrete-symmetry reduction (`main.tex:402`): every solution `(x, y, \theta)` of
`(sistema24)` on `\mathbb{R}` with nonconstant `\theta` reduces via `(x', y', \theta')` of the
form `(\pm x, \pm y, \pm\theta + k\pi)` to a global solution with `\theta'(t) \in (0, \pi / 2)`
for all `t \in \mathbb{R}`, and hence coincides with `(nilExplicitX a c₁ c₂, nilExplicitY a c₁,
nilExplicitTheta a c₁)`. -/
theorem nonconstant_nilMinimalCurve_reduces_to_Ioo {x y θ : ℝ → ℝ}
    (hsol : IsNilMinimalCurve x y θ Set.univ) (hnc : ¬∃ θ₀, ∀ t, θ t = θ₀) :
    ∃ (sx sy sθ : ℝ) (k : ℤ) (a c₁ c₂ : ℝ),
      (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧ (sθ = 1 ∨ sθ = -1) ∧ 0 < a ∧
        let x' : ℝ → ℝ := fun t ↦ sx * x t
        let y' : ℝ → ℝ := fun t ↦ sy * y t
        let θ' : ℝ → ℝ := fun t ↦ sθ * θ t + k * Real.pi
        IsNilMinimalCurve x' y' θ' Set.univ ∧
          (∀ t, θ' t ∈ Set.Ioo 0 (Real.pi / 2)) ∧
          x' = nilExplicitX a c₁ c₂ ∧ y' = nilExplicitY a c₁ ∧
          θ' = nilExplicitTheta a c₁ := by
  have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  set m : ℤ := ⌊θ 0 / (2 * Real.pi)⌋
  have hm_le : (m : ℝ) * (2 * Real.pi) ≤ θ 0 := by
    have := Int.floor_le (θ 0 / (2 * Real.pi))
    exact (le_div_iff₀ (by positivity)).mp this
  have hm_lt : θ 0 < ((m : ℝ) + 1) * (2 * Real.pi) := by
    have := Int.lt_floor_add_one (θ 0 / (2 * Real.pi))
    exact (div_lt_iff₀ (by positivity)).mp this
  set θ₁ : ℝ := θ 0 - 2 * m * Real.pi
  have hθ₁_ge : 0 ≤ θ₁ := by dsimp only [θ₁]; linarith
  have hθ₁_lt : θ₁ < 2 * Real.pi := by dsimp only [θ₁]; linarith
  have hne : ∀ q : ℤ, θ 0 ≠ q * (Real.pi / 2) :=
    fun q ↦ theta_ne_mul_pi_div_two_of_isNilMinimalCurve hsol hnc 0 q
  have hθ₁_ne0 : θ₁ ≠ 0 := fun h ↦
    hne (4 * m) (by dsimp only [θ₁] at h; push_cast; linarith)
  have hθ₁_ne1 : θ₁ ≠ Real.pi / 2 := fun h ↦
    hne (4 * m + 1) (by dsimp only [θ₁] at h; push_cast; linarith)
  have hθ₁_ne2 : θ₁ ≠ Real.pi := fun h ↦
    hne (4 * m + 2) (by dsimp only [θ₁] at h; push_cast; linarith)
  have hθ₁_ne3 : θ₁ ≠ 3 * (Real.pi / 2) := fun h ↦
    hne (4 * m + 3) (by dsimp only [θ₁] at h; push_cast; linarith)
  have finish : ∀ (sx sy sθ : ℝ) (k : ℤ),
      (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) → (sθ = 1 ∨ sθ = -1) →
      IsNilMinimalCurve (fun t ↦ sx * x t) (fun t ↦ sy * y t)
        (fun t ↦ sθ * θ t + k * Real.pi) Set.univ →
      sθ * θ 0 + k * Real.pi ∈ Set.Ioo 0 (Real.pi / 2) →
      ∃ (sx' sy' sθ' : ℝ) (k' : ℤ) (a c₁ c₂ : ℝ),
        (sx' = 1 ∨ sx' = -1) ∧ (sy' = 1 ∨ sy' = -1) ∧ (sθ' = 1 ∨ sθ' = -1) ∧ 0 < a ∧
          let x' : ℝ → ℝ := fun t ↦ sx' * x t
          let y' : ℝ → ℝ := fun t ↦ sy' * y t
          let θ' : ℝ → ℝ := fun t ↦ sθ' * θ t + k' * Real.pi
          IsNilMinimalCurve x' y' θ' Set.univ ∧
            (∀ t, θ' t ∈ Set.Ioo 0 (Real.pi / 2)) ∧
            x' = nilExplicitX a c₁ c₂ ∧ y' = nilExplicitY a c₁ ∧
            θ' = nilExplicitTheta a c₁ := by
    intro sx sy sθ k hsx hsy hsθ hsol' h0'
    let x' : ℝ → ℝ := fun t ↦ sx * x t
    let y' : ℝ → ℝ := fun t ↦ sy * y t
    let θ' : ℝ → ℝ := fun t ↦ sθ * θ t + k * Real.pi
    have hnc' : ¬∃ c, ∀ t, θ' t = c := fun ⟨c, hc⟩ ↦ hnc ⟨sθ * (c - k * Real.pi), fun t ↦ by
      have ht := hc t
      rcases hsθ with h1 | h1 <;> simp only [θ', h1] at ht ⊢ <;> linarith⟩
    have hmem : ∀ t, θ' t ∈ Set.Ioo 0 (Real.pi / 2) := fun t ↦ by
      simpa using theta_mem_Ioo_of_isNilMinimalCurve hsol' hnc' (k := 0)
        (by simpa using h0') t
    have ha_def := nilFirstIntegral_def (y' 0) (θ' 0)
    have htan : 0 < Real.tan (θ' 0) := Real.tan_pos_of_pos_of_lt_pi_div_two h0'.1 h0'.2
    have ha : 0 < nilFirstIntegral (y' 0) (θ' 0) := by rw [ha_def]; positivity
    obtain ⟨hx_eq, hy_eq, hθ_eq⟩ := nilMinimalCurve_eq_nilExplicit_of_mem_Ioo hsol' h0'
    exact ⟨sx, sy, sθ, k, nilFirstIntegral (y' 0) (θ' 0),
      nilDiffMap (nilFirstIntegral (y' 0) (θ' 0)) (y' 0),
      x' 0 - (1 / (2 * Real.sqrt (nilFirstIntegral (y' 0) (θ' 0)))) *
        (Real.arsinh (y' 0) + y' 0 * Real.sqrt (1 + y' 0 ^ 2)),
      hsx, hsy, hsθ, ha, hsol', hmem, hx_eq, hy_eq, hθ_eq⟩
  rcases lt_or_gt_of_ne hθ₁_ne2 with hlt_pi | hgt_pi
  · rcases lt_or_gt_of_ne hθ₁_ne1 with hlt_pi2 | hgt_pi2
    · refine finish 1 1 1 (-2 * m) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) ?_ ?_
      · convert isNilMinimalCurve_add_two_mul_pi hsol (-m) using 1 <;>
          ext t <;> push_cast <;> ring
      · exact ⟨lt_of_le_of_ne hθ₁_ge hθ₁_ne0.symm |>.trans_eq (by push_cast; ring),
          hlt_pi2.trans_eq' (by push_cast; ring)⟩
    · refine finish (-1) 1 (-1) (2 * m + 1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) ?_ ?_
      · have h1 := isNilMinimalCurve_neg_x_pi_sub_theta
          (isNilMinimalCurve_add_two_mul_pi hsol (-m))
        convert h1 using 1 <;> ext t <;> push_cast <;> ring
      · constructor <;> push_cast <;> dsimp only [θ₁] at hlt_pi hgt_pi2 <;> linarith
  · rcases lt_or_gt_of_ne hθ₁_ne3 with hlt_3pi2 | hgt_3pi2
    · refine finish (-1) (-1) 1 (-2 * m - 1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) ?_ ?_
      · have h1 := isNilMinimalCurve_neg_xy_add_pi
          (isNilMinimalCurve_add_two_mul_pi hsol (-m - 1))
        convert h1 using 1 <;> ext t <;> push_cast <;> ring
      · constructor <;> push_cast <;> dsimp only [θ₁] at hgt_pi hlt_3pi2 <;> linarith
    · refine finish 1 (-1) (-1) (2 * m + 2) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) ?_ ?_
      · have h1 := isNilMinimalCurve_neg_y_neg_theta hsol
        have h2 := isNilMinimalCurve_add_two_mul_pi h1 (m + 1)
        convert h2 using 1 <;> ext t <;> push_cast <;> ring
      · constructor <;> push_cast <;> dsimp only [θ₁] at hgt_3pi2 hθ₁_lt <;> linarith

end ExplicitIntegration

/-! ### Heisenberg isomorphism `\Xi`, Figueroa–Mercuri–Pedrosa graphs & asymptotic limits
(Remark 5) -/

section HeisenbergComparison

private theorem aop_nilMatrix_aop_eq_zero (u : E2) :
    SemidirectR2R.Aop nilMatrix (SemidirectR2R.Aop nilMatrix u) = 0 := by
  ext i
  fin_cases i <;> simp [SemidirectR2R.Aop_apply]

private theorem expOp_nilMatrix_aop (t : ℝ) (u : E2) :
    SemidirectR2R.expOp nilMatrix t (SemidirectR2R.Aop nilMatrix u) =
      SemidirectR2R.Aop nilMatrix u := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ SemidirectR2R.expOp nilMatrix r (SemidirectR2R.Aop nilMatrix u))
        0 s := fun s ↦ by
    have h := SemidirectR2R.hasDerivAt_expOp_apply nilMatrix (SemidirectR2R.Aop nilMatrix u) s
    rwa [aop_nilMatrix_aop_eq_zero u, map_zero] at h
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  simpa using hconst

private theorem expOp_nilMatrix_apply (t : ℝ) (u : E2) :
    SemidirectR2R.expOp nilMatrix t u = WithLp.toLp 2 ![u 0 + t * u 1, u 1] := by
  let g : ℝ → E2 := fun s ↦ WithLp.toLp 2 ![u 0 + s * u 1, u 1]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (SemidirectR2R.Aop nilMatrix u) s := fun s ↦ by
    have h0 : HasDerivAt (fun r : ℝ ↦ u 0 + r * u 1) (u 1) s := by
      simpa using ((hasDerivAt_id s).mul_const (u 1)).const_add (u 0)
    have h1 : HasDerivAt (fun _ : ℝ ↦ u 1) 0 s := hasDerivAt_const s (u 1)
    have hpair : HasDerivAt (fun r : ℝ ↦ (u 0 + r * u 1, u 1)) (u 1, 0) s := h0.prodMk h1
    let L : ℝ × ℝ →L[ℝ] E2 :=
      (LinearMap.mk
        (AddHom.mk (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2])
          (fun _ _ ↦ by ext i; fin_cases i <;> simp))
        (fun _ _ ↦ by ext i; fin_cases i <;> simp)).toContinuousLinearMap
    convert L.hasFDerivAt.comp_hasDerivAt s hpair using 1
    · ext r i
      fin_cases i <;> rfl
    · ext i
      fin_cases i <;> simp [L, SemidirectR2R.Aop_apply]
  have hdiff_deriv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ SemidirectR2R.expOp nilMatrix r u - g r) 0 s := fun s ↦ by
    have hf := SemidirectR2R.hasDerivAt_expOp_apply nilMatrix u s
    rw [expOp_nilMatrix_aop s u] at hf
    have hsub := hf.sub (hg_deriv s)
    rw [sub_self] at hsub
    exact hsub
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hdiff_deriv s).differentiableAt) (fun s ↦ (hdiff_deriv s).deriv) t 0
  have h0 : SemidirectR2R.expOp nilMatrix 0 u - g 0 = 0 := by
    ext i
    fin_cases i <;> simp [g]
  rw [h0, sub_eq_zero] at hconst
  exact hconst

private theorem semidirect_nil_mul_mk (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    SemidirectR2R.mk (A := nilMatrix) x₁ y₁ z₁ * SemidirectR2R.mk (A := nilMatrix) x₂ y₂ z₂ =
      SemidirectR2R.mk (A := nilMatrix) (x₁ + x₂ + z₁ * y₂) (y₁ + y₂) (z₁ + z₂) := by
  apply SemidirectR2R.ext
  · rw [← SemidirectR2R.horiz_apply_zero, SemidirectR2R.horiz_mul]
    simp [expOp_nilMatrix_apply]
    ring
  · rw [← SemidirectR2R.horiz_apply_one, SemidirectR2R.horiz_mul]
    simp [expOp_nilMatrix_apply]
  · simp

/-- Coordinate-reordering map `TauCeti.Nil → TauCeti.SemidirectR2R nilMatrix` sending `(x, y, z)` to
`(z, y, x)`. -/
def nilToSemidirect (p : TauCeti.Nil) : TauCeti.SemidirectR2R nilMatrix :=
  SemidirectR2R.mk p.z p.y p.x

@[simp] theorem x_nilToSemidirect (p : TauCeti.Nil) : (nilToSemidirect p).x = p.z := by
  simp [nilToSemidirect]

@[simp] theorem y_nilToSemidirect (p : TauCeti.Nil) : (nilToSemidirect p).y = p.y := by
  simp [nilToSemidirect]

@[simp] theorem z_nilToSemidirect (p : TauCeti.Nil) : (nilToSemidirect p).z = p.x := by
  simp [nilToSemidirect]

/-- Group isomorphism `TauCeti.Nil ≃* TauCeti.SemidirectR2R nilMatrix`. -/
def nilToSemidirectMulEquiv : TauCeti.Nil ≃* TauCeti.SemidirectR2R nilMatrix where
  toFun := nilToSemidirect
  invFun q := TauCeti.Nil.mk q.z q.y q.x
  left_inv p := by ext <;> simp [nilToSemidirect]
  right_inv q := by ext <;> simp [nilToSemidirect]
  map_mul' p q := by
    simp only [nilToSemidirect, TauCeti.Nil.x_mul, TauCeti.Nil.y_mul, TauCeti.Nil.z_mul,
      semidirect_nil_mul_mk]

private def nilToSemidirectCLM : (ℝ × ℝ × ℝ) ≃L[ℝ] E3 where
  toLinearEquiv :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v.2.2, v.2.1, v.1]
      invFun := fun w ↦ (w 2, w 1, w 0)
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem nilToSemidirectCLM_apply (v : ℝ × ℝ × ℝ) :
    nilToSemidirectCLM v = WithLp.toLp 2 ![v.2.2, v.2.1, v.1] := rfl

private theorem nilToSemidirectCLM_symm_apply (w : E3) :
    nilToSemidirectCLM.symm w = (w 2, w 1, w 0) := rfl

private def semidirectToNil (q : TauCeti.SemidirectR2R nilMatrix) : TauCeti.Nil :=
  TauCeti.Nil.mk q.z q.y q.x

private theorem nilToSemidirect_eq_comp :
    nilToSemidirect =
      (SemidirectR2R.toVecDiffeomorph nilMatrix).symm ∘
        nilToSemidirectCLM ∘ TauCeti.Nil.toProdDiffeomorph := by
  funext p
  apply (SemidirectR2R.toVec nilMatrix).injective
  simp only [Function.comp_apply, SemidirectR2R.coe_toVecDiffeomorph_symm,
    Equiv.apply_symm_apply, TauCeti.Nil.coe_toProdDiffeomorph, nilToSemidirectCLM_apply,
    TauCeti.Nil.fst_toProd, TauCeti.Nil.fst_snd_toProd, TauCeti.Nil.snd_snd_toProd,
    nilToSemidirect, SemidirectR2R.toVec_mk]

private theorem semidirectToNil_eq_comp :
    semidirectToNil =
      TauCeti.Nil.toProdDiffeomorph.symm ∘
        nilToSemidirectCLM.symm ∘ SemidirectR2R.toVecDiffeomorph nilMatrix := by
  funext q
  have hvec : SemidirectR2R.toVec nilMatrix q = WithLp.toLp 2 ![q.x, q.y, q.z] := by
    rw [← SemidirectR2R.mk_x_y_z q, SemidirectR2R.toVec_mk]
    simp
  apply TauCeti.Nil.toProd.injective
  simp only [Function.comp_apply, TauCeti.Nil.coe_toProdDiffeomorph_symm,
    Equiv.apply_symm_apply, SemidirectR2R.coe_toVecDiffeomorph, hvec,
    nilToSemidirectCLM_symm_apply, semidirectToNil, TauCeti.Nil.toProd_mk]
  rfl

/-- Smooth diffeomorphism between Thurston's model geometry `TauCeti.Nil` and the semidirect
product `TauCeti.SemidirectR2R nilMatrix`. -/
def nilToSemidirectDiffeomorph :
    TauCeti.Nil ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), J3⟯ TauCeti.SemidirectR2R nilMatrix where
  toFun := nilToSemidirect
  invFun := semidirectToNil
  left_inv p := by ext <;> simp [semidirectToNil]
  right_inv q := by ext <;> simp [semidirectToNil]
  contMDiff_toFun := by
    change ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J3 ∞ nilToSemidirect
    rw [nilToSemidirect_eq_comp]
    exact (SemidirectR2R.toVecDiffeomorph nilMatrix).symm.contMDiff.comp
      (nilToSemidirectCLM.contDiff.contMDiff.comp TauCeti.Nil.toProdDiffeomorph.contMDiff)
  contMDiff_invFun := by
    change ContMDiff J3 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ semidirectToNil
    rw [semidirectToNil_eq_comp]
    exact TauCeti.Nil.toProdDiffeomorph.symm.contMDiff.comp
      (nilToSemidirectCLM.symm.contDiff.contMDiff.comp
        (SemidirectR2R.toVecDiffeomorph nilMatrix).contMDiff)

/-- The map `\Xi : \mathrm{Nil}_3 \to \mathbb{R}^2 \rtimes_A \mathbb{R}` from symmetric
Heisenberg coordinates `(x, y, z)` to `SemidirectR2R nilMatrix` given by
`\Xi(x, y, z) = (z + \frac{xy}{2}, y, x)` (Remark 5). -/
def heisenbergToSemidirect (p : ℝ × ℝ × ℝ) : TauCeti.SemidirectR2R nilMatrix :=
  SemidirectR2R.mk (p.2.2 + p.1 * p.2.1 / 2) p.2.1 p.1

theorem heisenbergToSemidirect_def (x y z : ℝ) :
    heisenbergToSemidirect (x, y, z) = SemidirectR2R.mk (z + x * y / 2) y x := by
  simp [heisenbergToSemidirect]

/-- `\Xi` is a group homomorphism from the symmetric Heisenberg product
`(x_1, y_1, z_1) * (x_2, y_2, z_2) =
(x_1 + x_2, y_1 + y_2, z_1 + z_2 + \frac{1}{2}(x_1 y_2 - x_2 y_1))`
to `SemidirectR2R nilMatrix`. -/
theorem heisenbergToSemidirect_mul (p q : ℝ × ℝ × ℝ) :
    heisenbergToSemidirect
        (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + (p.1 * q.2.1 - q.1 * p.2.1) / 2) =
      heisenbergToSemidirect p * heisenbergToSemidirect q := by
  simp only [heisenbergToSemidirect, semidirect_nil_mul_mk]
  congr 1
  ring

/-- The left-invariant vector field `E_1 = \partial_x - \frac{y}{2}\partial_z` of symmetric
Heisenberg space `\mathrm{Nil}_3` (Remark 5). -/
def heisenbergFrameE1 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (1, 0, -p.2.1 / 2)

/-- The left-invariant vector field `E_2 = \partial_y + \frac{x}{2}\partial_z` of symmetric
Heisenberg space `\mathrm{Nil}_3` (Remark 5). -/
def heisenbergFrameE2 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (0, 1, p.1 / 2)

/-- The left-invariant vector field `E_3 = \partial_z` of symmetric Heisenberg space
`\mathrm{Nil}_3` (Remark 5). -/
def heisenbergFrameE3 : ℝ × ℝ × ℝ := (0, 0, 1)

/-- The coordinate differential `d\Xi_p(v) = (v_3 + \frac{1}{2}(y v_1 + x v_2), v_2, v_1)` of
`\Xi` at `p = (x, y, z)` in the global chart `SemidirectR2R.toVec nilMatrix`. -/
def dheisenbergToSemidirect (p v : ℝ × ℝ × ℝ) : E3 :=
  WithLp.toLp 2 ![v.2.2 + (p.2.1 * v.1 + p.1 * v.2.1) / 2, v.2.1, v.1]

/-- Metric preservation of `\Xi`: pulling back the left-invariant Riemannian inner product of
`TauCeti.SemidirectR2R nilMatrix` at `q = \Xi(x, y, z)` along `d\Xi_p` yields the left-invariant
Heisenberg inner product `v_1 w_1 + v_2 w_2 + (v_3 + \frac{y v_1 - x v_2}{2})
(w_3 + \frac{y w_1 - x w_2}{2})`. -/
theorem heisenbergToSemidirect_inner_eq (p v w : ℝ × ℝ × ℝ) :
    inner ℝ
        ((tangentSpaceCastModel J3 (heisenbergToSemidirect p)).symm
          (dheisenbergToSemidirect p v))
        ((tangentSpaceCastModel J3 (heisenbergToSemidirect p)).symm
          (dheisenbergToSemidirect p w)) =
      v.1 * w.1 + v.2.1 * w.2.1 +
        (v.2.2 + (p.2.1 * v.1 - p.1 * v.2.1) / 2) *
          (w.2.2 + (p.2.1 * w.1 - p.1 * w.2.1) / 2) := by
  rw [SemidirectR2R.inner_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, SemidirectR2R.vert_eq_z]
  have hz : (heisenbergToSemidirect p).z = p.1 := by simp [heisenbergToSemidirect]
  have hhv : SemidirectR2R.horizCLM (dheisenbergToSemidirect p v) =
      WithLp.toLp 2 ![v.2.2 + (p.2.1 * v.1 + p.1 * v.2.1) / 2, v.2.1] := by
    ext i; fin_cases i <;> simp [dheisenbergToSemidirect]
  have hhw : SemidirectR2R.horizCLM (dheisenbergToSemidirect p w) =
      WithLp.toLp 2 ![w.2.2 + (p.2.1 * w.1 + p.1 * w.2.1) / 2, w.2.1] := by
    ext i; fin_cases i <;> simp [dheisenbergToSemidirect]
  rw [hz, hhv, hhw, expOp_nilMatrix_apply, expOp_nilMatrix_apply]
  simp [SemidirectR2R.vertCLM_apply, dheisenbergToSemidirect,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

/-- The left-invariant frame `{E_1, E_2, E_3}` of `\mathrm{Nil}_3` pushes forward under `d\Xi_p`
to an orthonormal frame in `TauCeti.SemidirectR2R nilMatrix` at every point `p \in \mathbb{R}^3`. -/
theorem heisenbergToSemidirect_frame_orthonormal (p : ℝ × ℝ × ℝ) :
    let e₁ := (tangentSpaceCastModel J3 (heisenbergToSemidirect p)).symm
      (dheisenbergToSemidirect p (heisenbergFrameE1 p))
    let e₂ := (tangentSpaceCastModel J3 (heisenbergToSemidirect p)).symm
      (dheisenbergToSemidirect p (heisenbergFrameE2 p))
    let e₃ := (tangentSpaceCastModel J3 (heisenbergToSemidirect p)).symm
      (dheisenbergToSemidirect p heisenbergFrameE3)
    inner ℝ e₁ e₁ = 1 ∧ inner ℝ e₂ e₂ = 1 ∧ inner ℝ e₃ e₃ = 1 ∧
      inner ℝ e₁ e₂ = 0 ∧ inner ℝ e₁ e₃ = 0 ∧ inner ℝ e₂ e₃ = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [heisenbergToSemidirect_inner_eq]
      simp only [heisenbergFrameE1, heisenbergFrameE2, heisenbergFrameE3]
      ring

/-- The Figueroa–Mercuri–Pedrosa Theorem 6 minimal graph height function
`z(x, y) = \frac{xy}{2} -
c \left[\frac{y\sqrt{1 + y^2}}{2} + \frac{1}{2}\ln(y + \sqrt{1 + y^2})\right]`. -/
def fmpMinimalGraphZ (c x y : ℝ) : ℝ :=
  x * y / 2 -
    c * (y * Real.sqrt (1 + y ^ 2) / 2 + (1 / 2) * Real.log (y + Real.sqrt (1 + y ^ 2)))

/-- Under `\Xi`, the Figueroa–Mercuri–Pedrosa minimal graph `(s, u, z(s, u))` coincides with the
vertically invariant surface `verticallyInvariantParam nilMatrix x_{gen} y_{gen} u s` generated by
`x_{gen}(u) = -c(\frac{u\sqrt{1 + u^2}}{2} + \frac{1}{2}\ln(u + \sqrt{1 + u^2}))`,
`y_{gen}(u) = u`. -/
theorem heisenbergToSemidirect_fmpMinimalGraph (c u s : ℝ) :
    heisenbergToSemidirect (s, u, fmpMinimalGraphZ c s u) =
      verticallyInvariantParam nilMatrix
        (fun v ↦ -c * (v * Real.sqrt (1 + v ^ 2) / 2 +
          (1 / 2) * Real.log (v + Real.sqrt (1 + v ^ 2))))
        (fun v ↦ v) u s := by
  rw [verticallyInvariantParam_apply, verticalTranslation_apply, semidirect_nil_mul_mk]
  simp only [heisenbergToSemidirect, fmpMinimalGraphZ]
  congr 1 <;> ring

/-- Reparametrizing `u = nilExplicitY a c₁ t` with `c = -(\sqrt{a})^{-1} \ne 0` (`a > 0`) gives
`(nilExplicitX a c₁ 0 t, nilExplicitY a c₁ t)`. -/
theorem fmpGenerator_reparam_eq_nilExplicitX {a : ℝ} (ha : 0 < a) (c₁ t : ℝ) :
    -(Real.sqrt a)⁻¹ ≠ 0 ∧
      -(-(Real.sqrt a)⁻¹) * (nilExplicitY a c₁ t * Real.sqrt (1 + nilExplicitY a c₁ t ^ 2) / 2 +
          (1 / 2) * Real.log (nilExplicitY a c₁ t + Real.sqrt (1 + nilExplicitY a c₁ t ^ 2))) =
        nilExplicitX a c₁ 0 t := by
  refine ⟨neg_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr ha).ne'), ?_⟩
  set y := nilExplicitY a c₁ t
  have hlog : Real.log (y + Real.sqrt (1 + y ^ 2)) = Real.arsinh y := by
    rw [← Real.exp_arsinh y, Real.log_exp]
  rw [hlog, nilExplicitX]; simp only [y]; ring

/-- Remark 5(3), small-`a` limit: `(1 + y^2)\tan^2\theta = a` with `\theta \in (0, \pi / 2)`
implies `0 < \tan\theta \le \sqrt{a}`, so `\theta \to 0` uniformly in `y` as `a \to 0^+`. -/
theorem tan_le_sqrt_of_firstIntegral {a y θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hint : (1 + y ^ 2) * Real.tan θ ^ 2 = a) :
    0 < Real.tan θ ∧ Real.tan θ ≤ Real.sqrt a := by
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hsq : Real.tan θ ^ 2 ≤ a := by
    have hy : 1 ≤ 1 + y ^ 2 := by linarith [sq_nonneg y]
    nlinarith [sq_nonneg (Real.tan θ)]
  exact ⟨htan_pos, by rw [← Real.sqrt_sq htan_pos.le]; exact Real.sqrt_le_sqrt hsq⟩

/-- Remark 5(3), large-`a` limit: if `(1 + y^2)\tan^2\theta = a` with `\theta \in (0, \pi / 2)`,
`a > 0`, and `|y| \le M`, then `0 < (\tan\theta)^{-1} \le \sqrt{(1 + M^2) / a}`, so
`\theta \to \pi / 2` locally uniformly in `y` as `a \to +\infty` (converging to `(sol2)`). -/
theorem inv_tan_le_sqrt_of_firstIntegral {a y θ M : ℝ} (ha : 0 < a)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hyM : |y| ≤ M)
    (hint : (1 + y ^ 2) * Real.tan θ ^ 2 = a) :
    0 < (Real.tan θ)⁻¹ ∧ (Real.tan θ)⁻¹ ≤ Real.sqrt ((1 + M ^ 2) / a) := by
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  refine ⟨inv_pos.mpr htan_pos, ?_⟩
  have hy_sq : y ^ 2 ≤ M ^ 2 := by
    have hM0 : 0 ≤ M := (abs_nonneg y).trans hyM
    nlinarith [sq_abs y, abs_nonneg y]
  have hinv_sq : ((Real.tan θ)⁻¹) ^ 2 ≤ (1 + M ^ 2) / a := by
    rw [inv_pow, inv_le_comm₀ (pow_pos htan_pos 2) (div_pos (by positivity) ha),
      inv_div, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos htan_pos 2]
  rw [← Real.sqrt_sq (inv_nonneg.mpr htan_pos.le)]
  exact Real.sqrt_le_sqrt hinv_sq

/-- Remark 5(2): `(sol1)` generates a vertical plane `\{p \in \mathrm{Nil}_3 \mid p.y = y_0\}`. -/
theorem verticallyInvariantSurface_nil_sol1 (x₀ y₀ : ℝ) :
    verticallyInvariantSurface nilMatrix (fun t ↦ t + x₀) (fun _ ↦ y₀) =
      {p : SemidirectR2R nilMatrix | p.y = y₀} := by
  ext p; rw [mem_verticallyInvariantSurface_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨t, s, h⟩ ↦ ?_, fun hp ↦ ⟨p.x - x₀ - p.z * y₀, p.z, ?_⟩⟩
  · rw [← h, verticallyInvariantParam_apply, verticalTranslation_mk, expOp_nilMatrix_apply,
      ← SemidirectR2R.horiz_apply_one, SemidirectR2R.horiz_mkHorizVert]; rfl
  · rw [verticallyInvariantParam_apply, verticalTranslation_mk, expOp_nilMatrix_apply]
    apply SemidirectR2R.ext
    · rw [← SemidirectR2R.horiz_apply_zero, SemidirectR2R.horiz_mkHorizVert]; simp; ring
    · rw [← SemidirectR2R.horiz_apply_one, SemidirectR2R.horiz_mkHorizVert]; simpa using hp.symm
    · rw [SemidirectR2R.z_mkHorizVert, add_zero]

/-- Remark 5(3) discrepancy (`main.tex:493`): the first integral is `(1 + y^2)\tan^2\theta = a`
rather than `(1 + y^2)\cot\theta = a`, so for `y = 0` as `a \to +\infty`, `\theta \to \pi/2`
(`(sol2)`) rather than `0` (`(sol1)`). -/
theorem nilFirstIntegral_cot_erratum_ne :
    (1 + (0 : ℝ) ^ 2) * Real.tan (Real.arctan 2) ^ 2 = 4 ∧
      (1 + (0 : ℝ) ^ 2) * (Real.tan (Real.arctan 2))⁻¹ = 1 / 2 ∧
      (1 + (0 : ℝ) ^ 2) * (Real.tan (Real.arctan 2))⁻¹ ≠ 4 ∧
      (∀ θ : ℝ → ℝ, (∀ᶠ a in atTop, θ a ∈ Set.Ioo 0 (Real.pi / 2) ∧
          (1 + (0 : ℝ) ^ 2) * Real.tan (θ a) ^ 2 = a) →
        Tendsto θ atTop (𝓝 (Real.pi / 2)) ∧ ¬Tendsto θ atTop (𝓝 0)) := by
  refine ⟨by rw [Real.tan_arctan]; norm_num, by rw [Real.tan_arctan]; norm_num,
    by rw [Real.tan_arctan]; norm_num, fun θ hθ ↦ ?_⟩
  have hev : θ =ᶠ[atTop] fun a ↦ Real.arctan (Real.sqrt a) := by
    filter_upwards [hθ, eventually_gt_atTop (0 : ℝ)] with a ⟨hmem, hint⟩ _
    rw [← Real.arctan_tan (by linarith [Real.pi_pos, hmem.1] : -(Real.pi / 2) < θ a) hmem.2,
      ← Real.sqrt_sq (Real.tan_pos_of_pos_of_lt_pi_div_two hmem.1 hmem.2).le,
      (by simpa using hint : Real.tan (θ a) ^ 2 = a)]
  have htend : Tendsto θ atTop (𝓝 (Real.pi / 2)) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      Real.tendsto_sqrt_atTop).congr' hev.symm
  exact ⟨htend, fun h0 ↦ by have := tendsto_nhds_unique htend h0; linarith [Real.pi_pos]⟩

end HeisenbergComparison

end Papers.arxiv_2307_14716
