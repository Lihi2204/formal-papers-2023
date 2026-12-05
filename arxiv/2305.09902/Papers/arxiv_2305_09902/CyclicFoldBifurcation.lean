module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Budd, Rachel Kuske, "Dynamic tipping
   and cyclic folds, in a one-dimensional non-smooth dynamical system linked to climate models",
   arXiv:2305.09902, https://arxiv.org/abs/2305.09902v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09902.CyclicFolds
public import Mathlib.Analysis.Convex.Function
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Poincaré Return Map, Cyclic Fold Bifurcation, and Lemma B(i)

Formalization of the Poincaré return map analysis, exact cyclic fold threshold `cyclicFoldMu`,
stability/divergence dichotomy, and Lemma B(i) of Budd and Kuske (`arXiv:2305.09902v1`) for the
periodically forced non-smooth scalar ODE without slow drift (`ε = 0`):
`dx/dt = 2 |x| - μ + A cos(ω t)`.

## Main results

* **Poincaré return map & symmetries**: `poincareMap`, `nonSmoothSol_add_period`,
  `nonSmoothSol_add_nat_mul_period`, `continuous_poincareMap`, `strictMono_poincareMap`,
  `strictAnti_poincareMap_mu`, `convexOn_poincareMap`, `strict_convex_across_zero_poincareMap`,
  and `poincareMap_involution`.
* **Asymptotics & exact cyclic fold threshold**: `poincareMap_sub_id_tendsto_atTop_atBot`,
  `poincareMap_sub_id_tendsto_atTop_atTop`, `exists_periodic_iff_poincareMap_zero_nonpos`,
  `cyclicFoldMu_eq`, `cyclicFoldMu_pos`, `cyclicFoldMu_lt_grazingMu`, `grazingMu_lt_self`, and
  `cyclicFoldMu_lt_self`.
* **Bifurcation dynamics & Lemma B(i)**: `tendsto_nonSmoothSol_atTop_of_lt_cyclicFoldMu`,
  `exists_stable_periodic_orbit_of_gt_cyclicFoldMu`,
  `semi_stable_periodic_orbit_at_cyclicFoldMu`, `periodic_orbit_sign_changing`, and `lemmaB_i`.

## Source correspondence

* `final1D.tex`, Section 1.2 & Section 3.1–3.2: Lemma B(i), Poincaré return map and cyclic fold
  threshold `\mu_c(A, \omega)`.
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology

private lemma vf_lip_le (μ A ω s y₁ y₂ : ℝ) (hy : y₂ ≤ y₁) :
    nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) s y₁ -
      nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) s y₂ ≤ 2 * (y₁ - y₂) := by
  have h := norm_nonSmoothVF_sub_le (fun _ ↦ μ) (oscForcing A ω) s y₁ y₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy)] at h
  exact (le_abs_self _).trans h

private lemma vf_lip_abs (μ A ω s y₁ y₂ : ℝ) :
    |nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) s y₁ -
      nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) s y₂| ≤ 2 * |y₁ - y₂| := by
  simpa only [Real.norm_eq_abs] using norm_nonSmoothVF_sub_le (fun _ ↦ μ) (oscForcing A ω) s y₁ y₂

private lemma hasDerivAt_mul_exp (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  ((Real.hasDerivAt_exp (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)).congr_deriv
    (by ring)

/-! ### 1. Poincaré Return Map, Convexity, and Involution Symmetry -/

/-- Period-`(2π / ω)` Poincaré return map `P_μ(z) = x(2π / ω; z)` for the forced non-smooth ODE
without drift. -/
noncomputable def poincareMap (μ A ω z : ℝ) : ℝ :=
  nonSmoothSol μ 0 A ω z (2 * Real.pi / ω)

theorem poincareMap_def (μ A ω : ℝ) :
    poincareMap μ A ω = fun z ↦ nonSmoothSol μ 0 A ω z (2 * Real.pi / ω) := by rfl

@[simp, grind =]
theorem poincareMap_apply (μ A ω z : ℝ) :
    poincareMap μ A ω z = nonSmoothSol μ 0 A ω z (2 * Real.pi / ω) := by rfl

/-- Time-shift property of `nonSmoothSol` by one period `2π / ω` (`ω ≠ 0`). -/
theorem nonSmoothSol_add_period {ω : ℝ} (hω : ω ≠ 0) (μ A x₀ t : ℝ) :
    nonSmoothSol μ 0 A ω x₀ (t + 2 * Real.pi / ω) =
      nonSmoothSol μ 0 A ω (poincareMap μ A ω x₀) t := by
  refine eq_nonSmoothSol_of_hasDerivAt (x₀ := poincareMap μ A ω x₀)
    (γ := fun r ↦ nonSmoothSol μ 0 A ω x₀ (r + 2 * Real.pi / ω))
    (by simp only [zero_add, poincareMap_apply]) (fun s ↦ ?_) t
  have hm : HasDerivAt (fun r : ℝ ↦ r + 2 * Real.pi / ω) 1 s := by
    simpa using (hasDerivAt_id s).add_const (2 * Real.pi / ω)
  have hd := (hasDerivAt_nonSmoothSol μ 0 A ω x₀ (s + 2 * Real.pi / ω)).comp s hm
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [nonSmoothVF_apply, driftParam_apply, zero_mul, sub_zero, mul_one]
  rw [periodic_oscForcing A hω s]

/-- Multi-period shift property `x(t + n * (2π / ω); x₀) = x(t; P^[n](x₀))`. -/
theorem nonSmoothSol_add_nat_mul_period {ω : ℝ} (hω : ω ≠ 0) (μ A x₀ : ℝ) (n : ℕ) (t : ℝ) :
    nonSmoothSol μ 0 A ω x₀ (t + (n : ℝ) * (2 * Real.pi / ω)) =
      nonSmoothSol μ 0 A ω ((poincareMap μ A ω)^[n] x₀) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul,
      show t + ((n : ℝ) * (2 * Real.pi / ω) + 2 * Real.pi / ω) =
        (t + 2 * Real.pi / ω) + (n : ℝ) * (2 * Real.pi / ω) by ring,
      ih, nonSmoothSol_add_period hω, Function.iterate_succ_apply']

/-- Fixed points of `poincareMap μ A ω` generate global `(2π / ω)`-periodic solutions. -/
theorem isNonautPeriodicODESol_of_poincareMap_fixed {μ A ω z : ℝ} (hω : ω ≠ 0)
    (hz : poincareMap μ A ω z = z) :
    ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) (nonSmoothSol μ 0 A ω z) := by
  rw [ODE.isNonautPeriodicODESol_iff]
  exact ⟨fun t ↦ by rw [nonSmoothSol_add_period hω, hz],
    fun t ↦ hasDerivAt_nonSmoothSol_constMu μ A ω z t⟩

/-- Existence of a `(2π / ω)`-periodic solution is equivalent to existence of a fixed point of
`poincareMap μ A ω`. -/
theorem exists_isNonautPeriodicODESol_iff_exists_fixed_poincareMap {μ A ω : ℝ} (hω : ω ≠ 0) :
    (∃ x : ℝ → ℝ, ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x) ↔
    ∃ z : ℝ, poincareMap μ A ω z = z := by
  constructor
  · rintro ⟨x, hx⟩
    rw [ODE.isNonautPeriodicODESol_iff] at hx
    have heq : ∀ t : ℝ, x t = nonSmoothSol μ 0 A ω (x 0) t := fun t ↦
      eq_nonSmoothSol_of_hasDerivAt rfl (fun s ↦ by
        rw [driftParam_def]; simpa only [zero_mul, sub_zero] using hx.2 s) t
    refine ⟨x 0, ?_⟩
    rw [poincareMap_apply, ← heq]; simpa only [zero_add] using hx.1 0
  · rintro ⟨z, hz⟩
    exact ⟨nonSmoothSol μ 0 A ω z, isNonautPeriodicODESol_of_poincareMap_fixed hω hz⟩

/-- Grönwall Lipschitz bound for `nonSmoothSol` with respect to initial state `x₀`. -/
theorem abs_nonSmoothSol_sub_le (μ A ω x₀ y₀ t : ℝ) :
    |nonSmoothSol μ 0 A ω x₀ t - nonSmoothSol μ 0 A ω y₀ t| ≤
      |x₀ - y₀| * Real.exp (2 * |t|) := by
  let a := min (0 : ℝ) t
  let b := max (0 : ℝ) t
  have ha0 : 0 ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hat : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hF_cont : ContinuousOn (uncurry (nonSmoothVF (driftParam μ 0) (oscForcing A ω)))
      (Icc a b ×ˢ univ) :=
    (continuous_uncurry_nonSmoothVF
      (by rw [driftParam_def]; fun_prop) (by rw [oscForcing_def]; fun_prop)).continuousOn
  have hF_lip : ∀ τ ∈ Icc a b, ∀ x y,
      ‖nonSmoothVF (driftParam μ 0) (oscForcing A ω) τ x -
        nonSmoothVF (driftParam μ 0) (oscForcing A ω) τ y‖ ≤ 2 * ‖x - y‖ :=
    fun τ _ x y ↦ norm_nonSmoothVF_sub_le _ _ τ x y
  have hdist := ODE.dist_nonautFlow_self_le ha0 hat hF_cont hF_lip x₀ y₀
  rw [← ODE.nonautFlowGlobal_eq_nonautFlow ha0 hat hF_cont hF_lip x₀,
    ← ODE.nonautFlowGlobal_eq_nonautFlow ha0 hat hF_cont hF_lip y₀] at hdist
  simpa only [nonSmoothSol_def, Real.dist_eq, sub_zero] using hdist

/-- Continuity of the Poincaré return map `z ↦ poincareMap μ A ω z`. -/
theorem continuous_poincareMap (μ A ω : ℝ) : Continuous (poincareMap μ A ω) := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  let C : ℝ := Real.exp (2 * |2 * Real.pi / ω|)
  have hC : 0 < C := Real.exp_pos _
  refine ⟨ε / C, div_pos hε hC, fun z hz ↦ ?_⟩
  rw [Real.dist_eq, poincareMap_apply, poincareMap_apply]
  rw [Real.dist_eq] at hz
  calc |nonSmoothSol μ 0 A ω z (2 * Real.pi / ω) - nonSmoothSol μ 0 A ω z₀ (2 * Real.pi / ω)|
      ≤ |z - z₀| * C := abs_nonSmoothSol_sub_le μ A ω z z₀ (2 * Real.pi / ω)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hz hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- Strict monotonicity of `poincareMap μ A ω` in initial state `z` for `0 < ω`. -/
theorem strictMono_poincareMap {μ A ω : ℝ} (hω : 0 < ω) : StrictMono (poincareMap μ A ω) := by
  intro z₁ z₂ hz
  let T : ℝ := 2 * Real.pi / ω
  exact ODE.ode_comparison_lt_of_lt (a := 0) (b := T) (K := 2)
    (F := nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) (by norm_num)
    (continuous_nonSmoothSol μ 0 A ω z₁).continuousOn
    (continuous_nonSmoothSol μ 0 A ω z₂).continuousOn
    (fun s _ ↦ hasDerivAt_nonSmoothSol_constMu μ A ω z₁ s)
    (fun s _ ↦ hasDerivAt_nonSmoothSol_constMu μ A ω z₂ s)
    (fun s _ y₁ y₂ ↦ vf_lip_abs μ A ω s y₁ y₂)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (by simpa only [nonSmoothSol_zero_time] using hz) T ⟨(div_pos (by positivity) hω).le, le_rfl⟩

/-- Strict anti-monotonicity of `poincareMap μ A ω z` in `μ` for `0 < ω`. -/
theorem strictAnti_poincareMap_mu {A ω z μ₁ μ₂ : ℝ} (hω : 0 < ω) (hμ : μ₁ < μ₂) :
    poincareMap μ₂ A ω z < poincareMap μ₁ A ω z := by
  let T : ℝ := 2 * Real.pi / ω
  exact ODE.ode_comparison_lt_of_le_of_strict (a := 0) (b := T) (K := 2)
    (F := nonSmoothVF (fun _ ↦ μ₁) (oscForcing A ω)) (by norm_num)
    (continuous_nonSmoothSol μ₂ 0 A ω z).continuousOn
    (continuous_nonSmoothSol μ₁ 0 A ω z).continuousOn
    (fun s _ ↦ hasDerivAt_nonSmoothSol_constMu μ₂ A ω z s)
    (fun s _ ↦ hasDerivAt_nonSmoothSol_constMu μ₁ A ω z s)
    (fun s _ y₁ y₂ ↦ vf_lip_abs μ₁ A ω s y₁ y₂)
    (fun s _ ↦ by simp only [nonSmoothVF_apply]; linarith) (fun _ _ ↦ le_rfl)
    (by simp only [nonSmoothSol_zero_time, le_rfl]) T ⟨div_pos (by positivity) hω, le_rfl⟩

/-- Convexity of the Poincaré return map `poincareMap μ A ω` on `ℝ` (`0 ≤ ω`). -/
theorem convexOn_poincareMap {μ A ω : ℝ} (hω : 0 ≤ ω) :
    ConvexOn ℝ univ (poincareMap μ A ω) := by
  rw [convexOn_iff_forall_pos]
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  let T : ℝ := 2 * Real.pi / ω
  let x₁ := nonSmoothSol μ 0 A ω z₁
  let x₂ := nonSmoothSol μ 0 A ω z₂
  let φ : ℝ → ℝ := fun t ↦ a * x₁ t + b * x₂ t
  let φ' : ℝ → ℝ := fun t ↦
    a * nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) t (x₁ t) +
      b * nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) t (x₂ t)
  have hφ_d : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    ((hasDerivAt_nonSmoothSol_constMu μ A ω z₁ t).const_mul a).add
      ((hasDerivAt_nonSmoothSol_constMu μ A ω z₂ t).const_mul b)
  have hφ_super : ∀ t : ℝ, nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) t (φ t) ≤ φ' t := fun t ↦ by
    simp only [φ, φ', nonSmoothVF_apply]
    have habs : |a * x₁ t + b * x₂ t| ≤ a * |x₁ t| + b * |x₂ t| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb])
    have hmu : a * (-μ + oscForcing A ω t) + b * (-μ + oscForcing A ω t) =
        -μ + oscForcing A ω t := by rw [← add_mul, hab, one_mul]
    nlinarith
  exact ODE.ode_comparison_le_of_le (a := 0) (b := T) (K := 2)
    (F := nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) (by norm_num)
    (continuous_nonSmoothSol μ 0 A ω (a * z₁ + b * z₂)).continuousOn
    (continuous_iff_continuousAt.mpr fun t ↦ (hφ_d t).continuousAt).continuousOn
    (fun t _ ↦ hasDerivAt_nonSmoothSol_constMu μ A ω (a * z₁ + b * z₂) t)
    (fun t _ ↦ hφ_d t) (fun t _ y₁ y₂ hy ↦ vf_lip_le μ A ω t y₁ y₂ hy)
    (fun _ _ ↦ le_rfl) (fun t _ ↦ hφ_super t)
    (by simp only [x₁, x₂, nonSmoothSol_zero_time, φ, le_rfl])
    T ⟨div_nonneg (by positivity) hω, le_rfl⟩

/-- Strict convexity across `0`: whenever `z₁ < 0 < z₂` and `0 < a, 0 < b, a + b = 1`,
`P_μ(a z₁ + b z₂) < a P_μ(z₁) + b P_μ(z₂)` strictly (`0 < ω`). -/
theorem strict_convex_across_zero_poincareMap {μ A ω z₁ z₂ a b : ℝ} (hω : 0 < ω)
    (hz₁ : z₁ < 0) (hz₂ : 0 < z₂) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    poincareMap μ A ω (a * z₁ + b * z₂) <
      a * poincareMap μ A ω z₁ + b * poincareMap μ A ω z₂ := by
  let T : ℝ := 2 * Real.pi / ω
  have hT : 0 < T := div_pos (by positivity) hω
  let x₁ := nonSmoothSol μ 0 A ω z₁
  let x₂ := nonSmoothSol μ 0 A ω z₂
  let x := nonSmoothSol μ 0 A ω (a * z₁ + b * z₂)
  let φ : ℝ → ℝ := fun t ↦ a * x₁ t + b * x₂ t
  let φ' : ℝ → ℝ := fun t ↦
    a * nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) t (x₁ t) +
      b * nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) t (x₂ t)
  have hφ_d : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    ((hasDerivAt_nonSmoothSol_constMu μ A ω z₁ t).const_mul a).add
      ((hasDerivAt_nonSmoothSol_constMu μ A ω z₂ t).const_mul b)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (hφ_d t).continuousAt
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_nonSmoothSol μ 0 A ω z₁).continuousAt.eventually
      (Iio_mem_nhds (show nonSmoothSol μ 0 A ω z₁ 0 < 0 by
        simpa only [nonSmoothSol_zero_time] using hz₁)))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_nonSmoothSol μ 0 A ω z₂).continuousAt.eventually
      (Ioi_mem_nhds (show 0 < nonSmoothSol μ 0 A ω z₂ 0 by
        simpa only [nonSmoothSol_zero_time] using hz₂)))
  let δ : ℝ := min (min δ₁ δ₂ / 2) (T / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hstrict_Ioo : ∀ t ∈ Ioo 0 δ,
      nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) t (φ t) < φ' t := fun t ht ↦ by
    have hd1 : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le ((min_le_left _ _).trans (by linarith [min_le_left δ₁ δ₂]))
    have hd2 : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le ((min_le_left _ _).trans (by linarith [min_le_right δ₁ δ₂]))
    have habs_lt : |a * x₁ t + b * x₂ t| < a * |x₁ t| + b * |x₂ t| := by
      have hx₁ : x₁ t < 0 := hball₁ hd1
      have hx₂ : 0 < x₂ t := hball₂ hd2
      rw [abs_of_neg hx₁, abs_of_pos hx₂, abs_lt]
      constructor <;> nlinarith
    simp only [φ, φ', nonSmoothVF_apply]
    have hmu : a * (-μ + oscForcing A ω t) + b * (-μ + oscForcing A ω t) =
        -μ + oscForcing A ω t := by rw [← add_mul, hab, one_mul]
    nlinarith
  let G : ℝ → ℝ → ℝ := fun t y ↦
    nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) t y +
      (φ' t - nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) t (φ t))
  have hx_lt_δ : x δ < φ δ := ODE.ode_comparison_lt_of_le_of_strict (a := 0) (b := δ) (K := 2)
    (F := G) (by norm_num) (continuous_nonSmoothSol μ 0 A ω _).continuousOn hφ_cont.continuousOn
    (fun t _ ↦ hasDerivAt_nonSmoothSol_constMu μ A ω (a * z₁ + b * z₂) t)
    (fun t _ ↦ hφ_d t)
    (fun t _ y₁ y₂ ↦ by simpa only [G, add_sub_add_right_eq_sub] using vf_lip_abs μ A ω t y₁ y₂)
    (fun t ht ↦ by dsimp only [G]; linarith [hstrict_Ioo t ht])
    (fun t _ ↦ by dsimp only [G]; linarith)
    (by simp only [φ, x₁, x₂, nonSmoothSol_zero_time, le_rfl]) δ ⟨hδ_pos, le_rfl⟩
  exact ODE.ode_comparison_lt_of_lt (a := δ) (b := T) (K := 2)
    (F := nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) (by norm_num)
    (continuous_nonSmoothSol μ 0 A ω _).continuousOn hφ_cont.continuousOn
    (fun t _ ↦ hasDerivAt_nonSmoothSol_constMu μ A ω (a * z₁ + b * z₂) t)
    (fun t _ ↦ hφ_d t) (fun t _ y₁ y₂ ↦ vf_lip_abs μ A ω t y₁ y₂) (fun _ _ ↦ le_rfl)
    (fun t _ ↦ by
      have habs : |a * x₁ t + b * x₂ t| ≤ a * |x₁ t| + b * |x₂ t| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb])
      have hmu : a * (-μ + oscForcing A ω t) + b * (-μ + oscForcing A ω t) =
          -μ + oscForcing A ω t := by rw [← add_mul, hab, one_mul]
      simp only [φ, φ', nonSmoothVF_apply]; nlinarith)
    hx_lt_δ T ⟨((min_le_right _ _).trans_lt (by linarith)).le, le_rfl⟩

/-- Time-reversal involution symmetry of the Poincaré map (`ω ≠ 0`):
`poincareMap μ A ω (-poincareMap μ A ω z) = -z`. -/
theorem poincareMap_involution {ω : ℝ} (hω : ω ≠ 0) (μ A z : ℝ) :
    poincareMap μ A ω (-poincareMap μ A ω z) = -z := by
  let T : ℝ := 2 * Real.pi / ω
  let x := nonSmoothSol μ 0 A ω z
  let y : ℝ → ℝ := fun t ↦ -x (T - t)
  have hy_d : ∀ t : ℝ,
      HasDerivAt y (nonSmoothVF (driftParam μ 0) (oscForcing A ω) t (y t)) t := fun t ↦ by
    have hm : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
      ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    refine ((hasDerivAt_nonSmoothSol μ 0 A ω z (T - t)).comp t hm).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    have hcos : oscForcing A ω (T - t) = oscForcing A ω t := by
      simp only [oscForcing_apply, T]
      rw [show ω * (2 * Real.pi / ω - t) = 2 * Real.pi - ω * t by field_simp [hω],
        Real.cos_two_pi_sub]
    simp only [nonSmoothVF_apply, driftParam_apply, zero_mul, sub_zero, y, abs_neg]; linarith [hcos]
  have heq := eq_nonSmoothSol_of_hasDerivAt (x₀ := -poincareMap μ A ω z)
    (by simp only [y, sub_zero, poincareMap_apply, x, T]) hy_d T
  rw [poincareMap_apply, ← heq]; simp only [y, sub_self, x, nonSmoothSol_zero_time]

/-! ### 2. Asymptotics, Fixed-Point Criterion, and Exact `cyclicFoldMu` -/

/-- Asymptotic behavior of `P_μ(z) - z` as `z → -∞` (`0 < ω`):
`Tendsto (fun z ↦ poincareMap μ A ω z - z) atBot atTop`. -/
theorem poincareMap_sub_id_tendsto_atTop_atBot {ω : ℝ} (hω : 0 < ω) (μ A : ℝ) :
    Tendsto (fun z ↦ poincareMap μ A ω z - z) atBot atTop := by
  let T : ℝ := 2 * Real.pi / ω
  have hT_pos : 0 < T := div_pos (by positivity) hω
  let MQ : ℝ := |A| * (|ω| + 2) / (4 + ω ^ 2)
  have hQ_bound : ∀ t : ℝ, Qminus A ω t ≤ MQ := fun t ↦ by
    refine (le_abs_self _).trans ?_
    rw [Qminus_apply, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 + ω ^ 2),
      div_mul_eq_mul_div]
    dsimp only [MQ]
    refine div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ 4 + ω ^ 2)
    calc |A| * |ω * Real.sin (ω * t) + 2 * Real.cos (ω * t)|
        ≤ |A| * (|ω * Real.sin (ω * t)| + |2 * Real.cos (ω * t)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg A)
      _ ≤ |A| * (|ω| * 1 + 2 * 1) := mul_le_mul_of_nonneg_left (add_le_add
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg ω))
          (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num)))
          (abs_nonneg A)
      _ = |A| * (|ω| + 2) := by ring
  let z₀ : ℝ := -μ / 2 + Qminus A ω 0 - Real.exp (2 * T) * (|-μ / 2| + MQ + 1)
  have hlin_neg : ∀ z ≤ z₀,
      poincareMap μ A ω z = -μ / 2 + (z + μ / 2 - Qminus A ω 0) * Real.exp (-2 * T) +
        Qminus A ω T := fun z hz ↦ by
    let Cm : ℝ := z + μ / 2 - Qminus A ω 0
    have hCm_le : Cm ≤ -Real.exp (2 * T) * (|-μ / 2| + MQ + 1) := by
      dsimp only [Cm, z₀] at *; linarith
    have hMQ_nn : 0 ≤ MQ :=
      div_nonneg (mul_nonneg (abs_nonneg A) (by linarith [abs_nonneg ω])) (by positivity)
    have hCm_neg : Cm ≤ 0 := hCm_le.trans (by
      have : 0 ≤ Real.exp (2 * T) * (|-μ / 2| + MQ + 1) :=
        mul_nonneg (Real.exp_pos _).le (by positivity)
      linarith)
    have hnonpos : ∀ t ∈ Icc 0 T, pieceNeg μ A ω 0 Cm t ≤ 0 := fun t ht ↦ by
      simp only [pieceNeg_apply, zero_div, sub_zero]
      have hmul_le := mul_le_mul_of_nonpos_left
        (show Real.exp (-2 * T) ≤ Real.exp (-2 * t) from
          Real.exp_le_exp.mpr (by linarith [ht.2]))
        hCm_neg
      have h1 := mul_le_mul_of_nonneg_right hCm_le (Real.exp_pos (-2 * T)).le
      have hcan : Real.exp (2 * T) * Real.exp (-2 * T) = 1 := by rw [← Real.exp_add]; simp
      have h2 : -Real.exp (2 * T) * (|-μ / 2| + MQ + 1) * Real.exp (-2 * T) =
          -(|-μ / 2| + MQ + 1) := by
        calc -Real.exp (2 * T) * (|-μ / 2| + MQ + 1) * Real.exp (-2 * T)
            = -(Real.exp (2 * T) * Real.exp (-2 * T)) * (|-μ / 2| + MQ + 1) := by ring
          _ = -(|-μ / 2| + MQ + 1) := by rw [hcan]; ring
      linarith [hmul_le, h1, h2, le_abs_self (-μ / 2), hQ_bound t]
    have hsol_d : ∀ t ∈ Icc 0 T, HasDerivWithinAt (pieceNeg μ A ω 0 Cm)
        (nonSmoothVF (driftParam μ 0) (oscForcing A ω) t (pieceNeg μ A ω 0 Cm t)) (Icc 0 T) t :=
      fun t ht ↦ ((hasDerivAt_pieceNeg μ A ω 0 Cm t).congr_deriv (by
        simp only [nonSmoothVF_apply, driftParam_apply, zero_mul, sub_zero]
        rw [abs_of_nonpos (hnonpos t ht)]; ring)).hasDerivWithinAt
    have heqOn := eqOn_nonSmoothSol_of_hasDerivWithinAt (x₀ := z) hT_pos.le
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_pieceNeg μ A ω 0 Cm s).continuousAt).continuousOn
      (by simp only [pieceNeg_apply, zero_div, sub_zero, mul_zero, Real.exp_zero, mul_one, Cm];
          ring)
      hsol_d
    rw [poincareMap_apply, ← heqOn ⟨hT_pos.le, le_rfl⟩]
    simp only [pieceNeg_apply, zero_div, sub_zero, Cm, T]
  let c₀ : ℝ := -μ / 2 + (μ / 2 - Qminus A ω 0) * Real.exp (-2 * T) + Qminus A ω T
  let k : ℝ := Real.exp (-2 * T) - 1
  have hk_neg : k < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hev : (fun z ↦ poincareMap μ A ω z - z) =ᶠ[atBot] fun z ↦ k * z + c₀ := by
    filter_upwards [eventually_le_atBot z₀] with z hz
    rw [hlin_neg z hz]; dsimp only [k, c₀]; ring
  refine (tendsto_congr' hev).mpr (Tendsto.atTop_add ?_ tendsto_const_nhds)
  rw [tendsto_atTop]; intro M; rw [eventually_atBot]
  refine ⟨min 0 (M / k), fun z hz ↦ ?_⟩
  have h1 := mul_le_mul_of_nonpos_left (hz.trans (min_le_right _ _)) hk_neg.le
  rwa [mul_div_cancel₀ M hk_neg.ne] at h1

/-- Asymptotic behavior of `P_μ(z) - z` as `z → +∞` (`0 < ω`):
`Tendsto (fun z ↦ poincareMap μ A ω z - z) atTop atTop`. -/
theorem poincareMap_sub_id_tendsto_atTop_atTop {ω : ℝ} (hω : 0 < ω) (μ A : ℝ) :
    Tendsto (fun z ↦ poincareMap μ A ω z - z) atTop atTop := by
  let T : ℝ := 2 * Real.pi / ω
  have hT_pos : 0 < T := div_pos (by positivity) hω
  let M : ℝ := |μ| + |A|
  have hlin_pos : ∀ z ≥ M / 2 + 1,
      M / 2 + (z - M / 2) * Real.exp (2 * T) ≤ poincareMap μ A ω z := fun z hz ↦ by
    let y : ℝ → ℝ := fun t ↦ M / 2 + (z - M / 2) * Real.exp (2 * t)
    have hy_nonneg : ∀ t ≥ 0, 0 ≤ y t := fun t ht ↦ by
      have hexp1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
      have hM : 0 ≤ M := add_nonneg (abs_nonneg μ) (abs_nonneg A)
      dsimp only [y]; nlinarith
    have hy_d : ∀ t : ℝ, HasDerivAt y (2 * y t - M) t := fun t ↦
      ((hasDerivAt_mul_exp 2 t).const_mul (z - M / 2)).const_add (M / 2) |>.congr_deriv
        (by dsimp only [y]; ring)
    have hy_sub : ∀ t ∈ Ioo 0 T,
        2 * y t - M ≤ nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) t (y t) := fun t ht ↦ by
      rw [nonSmoothVF_apply, abs_of_nonneg (hy_nonneg t ht.1.le)]
      dsimp only [M]
      linarith [le_abs_self μ, neg_abs_le (oscForcing A ω t), abs_oscForcing_le A ω t]
    have hcomp := ODE.ode_comparison_le_of_le (a := 0) (b := T) (K := 2)
      (F := nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) (by norm_num)
      (continuous_iff_continuousAt.mpr fun s ↦ (hy_d s).continuousAt).continuousOn
      (continuous_nonSmoothSol μ 0 A ω z).continuousOn
      (fun t _ ↦ hy_d t) (fun t _ ↦ hasDerivAt_nonSmoothSol_constMu μ A ω z t)
      (fun t _ y₁ y₂ hy ↦ vf_lip_le μ A ω t y₁ y₂ hy) hy_sub (fun _ _ ↦ le_rfl)
      (by simp [y]) T ⟨hT_pos.le, le_rfl⟩
    simpa only [poincareMap_apply, y] using hcomp
  let k : ℝ := Real.exp (2 * T) - 1
  have hk_pos : 0 < k := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  refine tendsto_atTop_mono' atTop (f₁ := fun z ↦ k * z - k * (M / 2)) ?_
    ((tendsto_id.const_mul_atTop hk_pos).atTop_add tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop (M / 2 + 1)] with z hz
  have h := hlin_pos z hz; dsimp only [k]; linarith

/-- Fixed-point criterion (`0 < ω`): `poincareMap μ A ω` has a fixed point if and only if
`poincareMap μ A ω 0 ≤ 0`. -/
theorem exists_fixed_poincareMap_iff_zero_nonpos {ω : ℝ} (hω : 0 < ω) (μ A : ℝ) :
    (∃ z : ℝ, poincareMap μ A ω z = z) ↔ poincareMap μ A ω 0 ≤ 0 := by
  constructor
  · rintro ⟨z, hz⟩
    have hz_neg : poincareMap μ A ω (-z) = -z := by
      have hinv := poincareMap_involution hω.ne' μ A z; rwa [hz] at hinv
    have hconv := (convexOn_iff_forall_pos.mp (convexOn_poincareMap (μ := μ) (A := A) hω.le)).2
      (mem_univ z) (mem_univ (-z)) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h0 : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (-z) = 0 := by simp only [smul_eq_mul]; ring
    rw [h0, hz, hz_neg] at hconv
    simpa only [smul_eq_mul, ← mul_add, add_neg_cancel, mul_zero] using hconv
  · intro h0
    obtain ⟨B, hB⟩ := eventually_atBot.mp
      ((tendsto_atTop.mp (poincareMap_sub_id_tendsto_atTop_atBot hω μ A)) 1)
    let z_neg : ℝ := min 0 B
    have hg0 : poincareMap μ A ω 0 - 0 ≤ 0 := by linarith
    have hg_pos : 0 ≤ poincareMap μ A ω z_neg - z_neg := by
      linarith [hB z_neg (min_le_right 0 B)]
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc' (min_le_left 0 B)
      ((continuous_poincareMap μ A ω).sub continuous_id).continuousOn ⟨hg0, hg_pos⟩
    exact ⟨z, sub_eq_zero.mp hz⟩

/-- Periodic-orbit existence criterion (`0 < ω`): the forced non-smooth ODE admits a global
`(2π / ω)`-periodic solution if and only if `poincareMap μ A ω 0 ≤ 0`. -/
theorem exists_periodic_iff_poincareMap_zero_nonpos {ω : ℝ} (hω : 0 < ω) (μ A : ℝ) :
    (∃ x : ℝ → ℝ, ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x) ↔
    poincareMap μ A ω 0 ≤ 0 :=
  (exists_isNonautPeriodicODESol_iff_exists_fixed_poincareMap hω.ne').trans
    (exists_fixed_poincareMap_iff_zero_nonpos hω μ A)

/-- Exact closed form of the cyclic fold threshold for `0 < A` and `0 < ω`:
`cyclicFoldMu A ω = (4 A / (4 + ω²)) * cosh(π / ω) / sinh(π / ω)`. -/
theorem cyclicFoldMu_eq {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    cyclicFoldMu A ω =
      (4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) / Real.sinh (Real.pi / ω) := by
  let μ_cf : ℝ := (4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) / Real.sinh (Real.pi / ω)
  have hP0 : poincareMap μ_cf A ω 0 = 0 := by
    rw [poincareMap_apply]; exact (symmetric_periodic_sol_at_cf hA hω).1
  have hS_eq : {μ : ℝ | ∃ x : ℝ → ℝ, ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x} = Ici μ_cf := by
    ext μ; change (∃ x, _) ↔ μ_cf ≤ μ
    rw [exists_periodic_iff_poincareMap_zero_nonpos hω μ A]
    constructor
    · intro hle; by_contra! hlt
      linarith [strictAnti_poincareMap_mu (A := A) (z := 0) hω hlt, hP0]
    · intro hge
      exact hge.eq_or_lt.elim (fun h ↦ h ▸ hP0.le) fun hlt ↦
        (strictAnti_poincareMap_mu (A := A) (z := 0) hω hlt).le.trans hP0.le
  rw [cyclicFoldMu_def, hS_eq, csInf_Ici]

/-- Strict positivity `0 < cyclicFoldMu A ω` for `0 < A` and `ω ≠ 0`. -/
theorem cyclicFoldMu_pos {A ω : ℝ} (hA : 0 < A) (hω : ω ≠ 0) : 0 < cyclicFoldMu A ω := by
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · rw [← cyclicFoldMu_neg_omega, cyclicFoldMu_eq hA (neg_pos.mpr hneg)]
    exact div_pos (mul_pos (div_pos (by positivity) (by positivity)) (Real.cosh_pos _))
      (Real.sinh_pos_iff.mpr (div_pos Real.pi_pos (neg_pos.mpr hneg)))
  · rw [cyclicFoldMu_eq hA hpos]
    exact div_pos (mul_pos (div_pos (by positivity) (by positivity)) (Real.cosh_pos _))
      (Real.sinh_pos_iff.mpr (div_pos Real.pi_pos hpos))

private lemma symmetric_mu_lt_grazingMu {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    (4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) / Real.sinh (Real.pi / ω) <
      grazingMu A ω := by
  have hu_pos : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  have hsinh_pos : 0 < Real.sinh (Real.pi / ω) := Real.sinh_pos_iff.mpr hu_pos
  have h4ω : 0 < 4 + ω ^ 2 := by positivity
  have hu_lt_sinh : Real.pi / ω < Real.sinh (Real.pi / ω) := by
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope Real.sinh hu_pos Real.continuous_sinh.continuousOn
      (fun s _ ↦ (Real.hasDerivAt_sinh s).differentiableAt.differentiableWithinAt)
    rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero] at hmv
    have hcosh_gt : 1 < Real.cosh c := by
      have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc.1
      have hsq : 1 < Real.cosh c ^ 2 := by rw [Real.cosh_sq']; nlinarith [sq_pos_of_pos hsc]
      nlinarith [Real.cosh_pos c]
    exact (one_lt_div hu_pos).mp (hmv ▸ hcosh_gt)
  have hpi_gt_2 : 2 < Real.pi := by
    have hsin : Real.sin (Real.pi / 6) < Real.pi / 6 := Real.sin_lt (by positivity)
    rw [Real.sin_pi_div_six] at hsin; linarith
  have h2_lt_ωsinh : 2 < ω * Real.sinh (Real.pi / ω) := by
    have h1 := mul_lt_mul' hpi_gt_2.le hu_lt_sinh hu_pos.le Real.pi_pos
    have hm := mul_lt_mul_of_pos_left h1 hω
    have hl : ω * (2 * (Real.pi / ω)) = Real.pi * 2 := by field_simp [hω.ne']
    have hr : ω * (Real.pi * Real.sinh (Real.pi / ω)) =
        Real.pi * (ω * Real.sinh (Real.pi / ω)) := by ring
    exact lt_of_mul_lt_mul_left (by linarith) Real.pi_pos.le
  have hcosh_sq : 4 * Real.cosh (Real.pi / ω) ^ 2 <
      (4 + ω ^ 2) * Real.sinh (Real.pi / ω) ^ 2 := by
    rw [Real.cosh_sq']; nlinarith [show 4 < (ω * Real.sinh (Real.pi / ω)) ^ 2 by nlinarith]
  have h2cosh : 2 * Real.cosh (Real.pi / ω) <
      Real.sqrt (4 + ω ^ 2) * Real.sinh (Real.pi / ω) := by
    have hsq_lt : (2 * Real.cosh (Real.pi / ω)) ^ 2 <
        (Real.sqrt (4 + ω ^ 2) * Real.sinh (Real.pi / ω)) ^ 2 := by
      calc (2 * Real.cosh (Real.pi / ω)) ^ 2 = 4 * Real.cosh (Real.pi / ω) ^ 2 := by ring
        _ < (4 + ω ^ 2) * Real.sinh (Real.pi / ω) ^ 2 := hcosh_sq
        _ = (Real.sqrt (4 + ω ^ 2) * Real.sinh (Real.pi / ω)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt h4ω.le]
    have h_abs := sq_lt_sq.mp hsq_lt
    rwa [abs_of_pos (mul_pos two_pos (Real.cosh_pos _)),
      abs_of_pos (mul_pos (Real.sqrt_pos.mpr h4ω) hsinh_pos)] at h_abs
  rw [grazingMu_eq_two_mul_div_sqrt, div_lt_div_iff₀ hsinh_pos (Real.sqrt_pos.mpr h4ω)]
  have hsqrt_ne : Real.sqrt (4 + ω ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h4ω).ne'
  calc 4 * A / (4 + ω ^ 2) * Real.cosh (Real.pi / ω) * Real.sqrt (4 + ω ^ 2)
      = (A / Real.sqrt (4 + ω ^ 2)) * (2 * (2 * Real.cosh (Real.pi / ω))) := by
          field_simp [hsqrt_ne]; rw [Real.sq_sqrt h4ω.le]; ring
    _ < (A / Real.sqrt (4 + ω ^ 2)) * (2 * (Real.sqrt (4 + ω ^ 2) * Real.sinh (Real.pi / ω))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2cosh zero_lt_two)
            (div_pos hA (Real.sqrt_pos.mpr h4ω))
    _ = 2 * A * Real.sinh (Real.pi / ω) := by field_simp [hsqrt_ne]

/-- Strict inequality `cyclicFoldMu A ω < grazingMu A ω` for `0 < A` and `ω ≠ 0`. -/
theorem cyclicFoldMu_lt_grazingMu {A ω : ℝ} (hA : 0 < A) (hω : ω ≠ 0) :
    cyclicFoldMu A ω < grazingMu A ω := by
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · rw [← cyclicFoldMu_neg_omega, ← grazingMu_neg_omega, cyclicFoldMu_eq hA (neg_pos.mpr hneg)]
    exact symmetric_mu_lt_grazingMu hA (neg_pos.mpr hneg)
  · rw [cyclicFoldMu_eq hA hpos]
    exact symmetric_mu_lt_grazingMu hA hpos

/-- Strict inequality `grazingMu A ω < A` for `0 < A` and `ω ≠ 0`. -/
theorem grazingMu_lt_self {A ω : ℝ} (hA : 0 < A) (hω : ω ≠ 0) : grazingMu A ω < A := by
  rw [grazingMu_apply]
  have hrt : 1 < Real.sqrt (1 + ω ^ 2 / 4) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + ω ^ 2 / 4) :=
          Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_ne_zero hω])
  exact div_lt_self hA hrt

/-- Strict inequality `cyclicFoldMu A ω < A` for `0 < A` and `ω ≠ 0`. -/
theorem cyclicFoldMu_lt_self {A ω : ℝ} (hA : 0 < A) (hω : ω ≠ 0) : cyclicFoldMu A ω < A :=
  (cyclicFoldMu_lt_grazingMu hA hω).trans (grazingMu_lt_self hA hω)

/-! ### 3. Bifurcation Dynamics, Stability Dichotomy, and Lemma B(i) -/

/-- For `μ < cyclicFoldMu A ω` (`0 < A, 0 < ω`), `z < poincareMap μ A ω z` for every `z ∈ ℝ`. -/
theorem poincareMap_gt_id_of_lt_cyclicFoldMu {A ω μ : ℝ} (hA : 0 < A) (hω : 0 < ω)
    (hμ : μ < cyclicFoldMu A ω) (z : ℝ) : z < poincareMap μ A ω z := by
  have hμ' := hμ.trans_eq (cyclicFoldMu_eq hA hω)
  have hP0_pos : 0 < poincareMap μ A ω 0 := by
    have hP_cf : poincareMap ((4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) /
        Real.sinh (Real.pi / ω)) A ω 0 = 0 := by
      rw [poincareMap_apply]; exact (symmetric_periodic_sol_at_cf hA hω).1
    linarith [strictAnti_poincareMap_mu (A := A) (z := 0) hω hμ']
  have hno_fix : ∀ w : ℝ, poincareMap μ A ω w ≠ w := fun w hw ↦ by
    linarith [(exists_fixed_poincareMap_iff_zero_nonpos hω μ A).mp ⟨w, hw⟩]
  by_contra! hle
  have hlt : poincareMap μ A ω z - z < 0 :=
    lt_of_le_of_ne (sub_nonpos.mpr hle) (sub_ne_zero.mpr (hno_fix z))
  have hg0 : 0 ≤ poincareMap μ A ω 0 - 0 := by linarith
  have hcont : Continuous (fun w ↦ poincareMap μ A ω w - w) :=
    (continuous_poincareMap μ A ω).sub continuous_id
  rcases le_or_gt z 0 with hz | hz
  · obtain ⟨w, _, hw⟩ := intermediate_value_Icc hz hcont.continuousOn ⟨hlt.le, hg0⟩
    exact hno_fix w (sub_eq_zero.mp hw)
  · obtain ⟨w, _, hw⟩ := intermediate_value_Icc' hz.le hcont.continuousOn ⟨hlt.le, hg0⟩
    exact hno_fix w (sub_eq_zero.mp hw)

private lemma tendsto_iterate_atTop_of_lt {P : ℝ → ℝ} (hP : Continuous P) {a x₀ : ℝ}
    (hx₀ : a < x₀) (hgt : ∀ x, a < x → x < P x) :
    Tendsto (fun n : ℕ ↦ P^[n] x₀) atTop atTop := by
  let u : ℕ → ℝ := fun n ↦ P^[n] x₀
  have hu_ge : ∀ n : ℕ, a < u n := fun n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n ih => dsimp only [u]; rw [Function.iterate_succ_apply']; exact ih.trans (hgt _ ih)
  have hu_mono : StrictMono u := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [u]; rw [Function.iterate_succ_apply']; exact hgt _ (hu_ge n)
  by_contra hnot
  have hbdd : BddAbove (Set.range u) := by
    by_contra hub; rw [not_bddAbove_iff] at hub
    refine hnot (tendsto_atTop.mpr fun M ↦ ?_)
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hub M
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN.le.trans (hu_mono.monotone hn)⟩
  have hconv : Tendsto u atTop (𝓝 (⨆ n, u n)) := tendsto_atTop_ciSup hu_mono.monotone hbdd
  have hp_conv : Tendsto (fun n ↦ P (u n)) atTop (𝓝 (P (⨆ n, u n))) :=
    hP.continuousAt.tendsto.comp hconv
  have heq : (fun n ↦ P (u n)) = fun n ↦ u (n + 1) := by
    ext n; dsimp only [u]; rw [Function.iterate_succ_apply']
  rw [heq] at hp_conv
  have hfix := tendsto_nhds_unique hp_conv (hconv.comp (tendsto_add_atTop_nat 1))
  exact (hgt (⨆ n, u n) ((hu_ge 0).trans_le (le_ciSup hbdd 0))).ne' hfix

private lemma floor_period_decomp {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) :
    let n : ℕ := ⌊t / T⌋₊
    let s : ℝ := t - (n : ℝ) * T
    s ∈ Ico 0 T ∧ t = s + (n : ℝ) * T := by
  intro n s
  have hfl := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have hlt := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  exact ⟨⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩, by dsimp only [s]; ring⟩

private lemma tendsto_nonSmoothSol_atTop_of_iterate_atTop {μ A ω x₀ : ℝ} (hω : 0 < ω)
    (hiter : Tendsto (fun n : ℕ ↦ (poincareMap μ A ω)^[n] x₀) atTop atTop) :
    Tendsto (nonSmoothSol μ 0 A ω x₀) atTop atTop := by
  let T : ℝ := 2 * Real.pi / ω
  have hT_pos : 0 < T := div_pos (by positivity) hω
  have hstep_lb : ∀ z : ℝ, ∀ s ∈ Ico 0 T, z - (|μ| + |A|) * T ≤ nonSmoothSol μ 0 A ω z s := by
    intro z s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp only [nonSmoothSol_zero_time]
      linarith [mul_nonneg (add_nonneg (abs_nonneg μ) (abs_nonneg A)) hT_pos.le]
    · obtain ⟨c, _, hmv⟩ := exists_deriv_eq_slope (nonSmoothSol μ 0 A ω z) hs_pos
        (continuous_nonSmoothSol μ 0 A ω z).continuousOn
        (fun r _ ↦ (hasDerivAt_nonSmoothSol μ 0 A ω z r).differentiableAt.differentiableWithinAt)
      have hd_lb : -(|μ| + |A|) ≤ deriv (nonSmoothSol μ 0 A ω z) c := by
        rw [(hasDerivAt_nonSmoothSol_constMu μ A ω z c).deriv, nonSmoothVF_apply]
        linarith [le_abs_self μ, neg_abs_le (oscForcing A ω c), abs_oscForcing_le A ω c,
          abs_nonneg (nonSmoothSol μ 0 A ω z c)]
      rw [hmv, nonSmoothSol_zero_time, sub_zero, le_div_iff₀ hs_pos] at hd_lb
      have hmul := mul_le_mul_of_nonpos_left hs.2.le
        (show -(|μ| + |A|) ≤ 0 by linarith [abs_nonneg μ, abs_nonneg A])
      linarith
  rw [tendsto_atTop]; intro M
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hiter (M + (|μ| + |A|) * T))
  refine eventually_atTop.mpr ⟨(N : ℝ) * T, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg N) hT_pos.le) ht
  obtain ⟨hs_Ico, ht_eq⟩ := floor_period_decomp hT_pos ht_nn
  rw [ht_eq, nonSmoothSol_add_nat_mul_period hω.ne']
  linarith [hstep_lb ((poincareMap μ A ω)^[⌊t / T⌋₊] x₀) _ hs_Ico,
    hN ⌊t / T⌋₊ (Nat.le_floor ((le_div_iff₀ hT_pos).mpr ht))]

private lemma tendsto_diff_zero_of_iterate_tendsto {μ A ω x₀ z_s : ℝ} (hω : 0 < ω)
    (hz_s : poincareMap μ A ω z_s = z_s)
    (hiter : Tendsto (fun n : ℕ ↦ (poincareMap μ A ω)^[n] x₀) atTop (𝓝 z_s)) :
    Tendsto (fun t ↦ nonSmoothSol μ 0 A ω x₀ t - nonSmoothSol μ 0 A ω z_s t) atTop (𝓝 0) := by
  let T : ℝ := 2 * Real.pi / ω
  have hT_pos : 0 < T := div_pos (by positivity) hω
  let C : ℝ := Real.exp (2 * T)
  have hC_pos : 0 < C := Real.exp_pos _
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hiter (ε / C) (div_pos hε hC_pos)
  refine ⟨(N : ℝ) * T, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg N) hT_pos.le) ht
  obtain ⟨hs_Ico, ht_eq⟩ := floor_period_decomp hT_pos ht_nn
  have hz_iter : ∀ m : ℕ, (poincareMap μ A ω)^[m] z_s = z_s := fun m ↦ by
    induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, hz_s]
  rw [Real.dist_eq, sub_zero, ht_eq, nonSmoothSol_add_nat_mul_period hω.ne',
    nonSmoothSol_add_nat_mul_period hω.ne', hz_iter _]
  have hgr := abs_nonSmoothSol_sub_le μ A ω
    ((poincareMap μ A ω)^[⌊t / T⌋₊] x₀) z_s (t - ⌊t / T⌋₊ * T)
  rw [abs_of_nonneg hs_Ico.1] at hgr
  have hexp_s : Real.exp (2 * (t - ⌊t / T⌋₊ * T)) ≤ C :=
    Real.exp_le_exp.mpr (by linarith [hs_Ico.2])
  have hun_lt : |(poincareMap μ A ω)^[⌊t / T⌋₊] x₀ - z_s| < ε / C := by
    simpa only [Real.dist_eq] using hN ⌊t / T⌋₊ (Nat.le_floor ((le_div_iff₀ hT_pos).mpr ht))
  calc |nonSmoothSol μ 0 A ω ((poincareMap μ A ω)^[⌊t / T⌋₊] x₀) _ - nonSmoothSol μ 0 A ω z_s _|
      ≤ |(poincareMap μ A ω)^[⌊t / T⌋₊] x₀ - z_s| * Real.exp (2 * (t - ⌊t / T⌋₊ * T)) := hgr
    _ ≤ |(poincareMap μ A ω)^[⌊t / T⌋₊] x₀ - z_s| * C :=
        mul_le_mul_of_nonneg_left hexp_s (abs_nonneg _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hun_lt hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-- For `μ < cyclicFoldMu A ω` (`0 < A, ω ≠ 0`), no `(2π / ω)`-periodic solution exists and
every trajectory `nonSmoothSol μ 0 A ω x₀` diverges to `+∞` as `t → +∞`. -/
theorem tendsto_nonSmoothSol_atTop_of_lt_cyclicFoldMu {A ω μ : ℝ} (hA : 0 < A) (hω : ω ≠ 0)
    (hμ : μ < cyclicFoldMu A ω) :
    (¬ ∃ x : ℝ → ℝ, ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x) ∧
    (∀ x₀ : ℝ, Tendsto (nonSmoothSol μ 0 A ω x₀) atTop atTop) := by
  have hno_per : ¬ ∃ x : ℝ → ℝ, ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x := fun ⟨x, hx⟩ ↦ by
    have hbdd : BddBelow {ν : ℝ | ∃ y : ℝ → ℝ, ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
        (nonSmoothVF (fun _ ↦ ν) (oscForcing A ω)) y} := ⟨-|A|, fun ν ⟨_, hy⟩ ↦ by
      by_contra! hlt; exact not_periodic_of_lt_neg_abs hω hlt hy⟩
    have hle : cyclicFoldMu A ω ≤ μ := by rw [cyclicFoldMu_def]; exact csInf_le hbdd ⟨x, hx⟩
    linarith
  refine ⟨hno_per, fun x₀ ↦ ?_⟩
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · have hω' : 0 < -ω := neg_pos.mpr hneg
    have hsol := tendsto_nonSmoothSol_atTop_of_iterate_atTop hω'
      (tendsto_iterate_atTop_of_lt (continuous_poincareMap μ A (-ω)) (by linarith : x₀ - 1 < x₀)
        fun z _ ↦ poincareMap_gt_id_of_lt_cyclicFoldMu hA hω' (by rwa [cyclicFoldMu_neg_omega]) z)
    rwa [show nonSmoothSol μ 0 A ω x₀ = nonSmoothSol μ 0 A (-ω) x₀ from
      funext fun t ↦ (nonSmoothSol_neg_omega μ 0 A ω x₀ t).symm]
  · exact tendsto_nonSmoothSol_atTop_of_iterate_atTop hpos
      (tendsto_iterate_atTop_of_lt (continuous_poincareMap μ A ω) (by linarith : x₀ - 1 < x₀)
        fun z _ ↦ poincareMap_gt_id_of_lt_cyclicFoldMu hA hpos hμ z)

private lemma convex_contraction_of_window {μ A ω z_s w₀ : ℝ} (hω : 0 < ω)
    (hz_s : poincareMap μ A ω z_s = z_s) (hz_lt : z_s < w₀) (hw₀ : poincareMap μ A ω w₀ < w₀) :
    let θ := (poincareMap μ A ω w₀ - z_s) / (w₀ - z_s)
    0 < θ ∧ θ < 1 ∧
      ∀ w ≤ w₀, poincareMap μ A ω w ≤ w₀ ∧ |poincareMap μ A ω w - z_s| ≤ θ * |w - z_s| := by
  intro θ
  have hmono := strictMono_poincareMap (μ := μ) (A := A) hω
  have hconv := (convexOn_iff_forall_pos.mp (convexOn_poincareMap (μ := μ) (A := A) hω.le)).2
  have hθ_pos : 0 < θ := div_pos (by linarith [hmono hz_lt, hz_s]) (sub_pos.mpr hz_lt)
  have hθ_lt : θ < 1 := (div_lt_one (sub_pos.mpr hz_lt)).mpr (by linarith)
  refine ⟨hθ_pos, hθ_lt, fun w hw ↦ ⟨(hmono.monotone hw).trans hw₀.le, ?_⟩⟩
  rcases lt_trichotomy w z_s with hlt | rfl | hgt
  · have hPw : poincareMap μ A ω w < z_s := by rw [← hz_s]; exact hmono hlt
    have hden : w₀ - w ≠ 0 := by linarith
    have ha_pos : 0 < (w₀ - z_s) / (w₀ - w) := div_pos (sub_pos.mpr hz_lt) (by linarith)
    have hb_pos : 0 < (z_s - w) / (w₀ - w) := div_pos (sub_pos.mpr hlt) (by linarith)
    have hc := hconv (mem_univ w) (mem_univ w₀) ha_pos hb_pos (by field_simp [hden]; ring)
    rw [show ((w₀ - z_s) / (w₀ - w)) • w + ((z_s - w) / (w₀ - w)) • w₀ = z_s by
        simp only [smul_eq_mul]; field_simp [hden]; ring, hz_s] at hc
    simp only [smul_eq_mul] at hc
    have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ w₀ - w by linarith)
    rw [show (((w₀ - z_s) / (w₀ - w) * poincareMap μ A ω w +
        (z_s - w) / (w₀ - w) * poincareMap μ A ω w₀) * (w₀ - w)) =
        (w₀ - z_s) * poincareMap μ A ω w + (z_s - w) * poincareMap μ A ω w₀ by
      field_simp [hden]] at hmul
    have h2 : (w₀ - z_s) * (z_s - poincareMap μ A ω w) ≤
        (z_s - w) * (poincareMap μ A ω w₀ - z_s) := by linarith
    rw [← le_div_iff₀' (sub_pos.mpr hz_lt)] at h2
    rw [abs_of_neg (sub_neg.mpr hPw), neg_sub, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    dsimp only [θ]; linarith [show (z_s - w) * (poincareMap μ A ω w₀ - z_s) / (w₀ - z_s) =
      (poincareMap μ A ω w₀ - z_s) / (w₀ - z_s) * (z_s - w) by ring]
  · rw [hz_s, sub_self, abs_zero, mul_zero]
  · have hPw : z_s < poincareMap μ A ω w := by rw [← hz_s]; exact hmono hgt
    rcases hw.eq_or_lt with rfl | hw_lt
    · rw [abs_of_pos (sub_pos.mpr hPw), abs_of_pos (sub_pos.mpr hgt)]
      dsimp only [θ]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hz_lt.ne')]
    · have hden := sub_ne_zero.mpr hz_lt.ne'
      have hc := hconv (mem_univ z_s) (mem_univ w₀)
        (div_pos (sub_pos.mpr hw_lt) (sub_pos.mpr hz_lt))
        (div_pos (sub_pos.mpr hgt) (sub_pos.mpr hz_lt)) (by field_simp [hden]; ring)
      rw [show ((w₀ - w) / (w₀ - z_s)) • z_s + ((w - z_s) / (w₀ - z_s)) • w₀ = w by
          simp only [smul_eq_mul]; field_simp [hden]; ring, hz_s] at hc
      simp only [smul_eq_mul] at hc
      have hrhs : (w₀ - w) / (w₀ - z_s) * z_s +
          (w - z_s) / (w₀ - z_s) * poincareMap μ A ω w₀ - z_s =
          θ * (w - z_s) := by dsimp only [θ]; field_simp [hden]; ring
      rw [abs_of_pos (sub_pos.mpr hPw), abs_of_pos (sub_pos.mpr hgt)]; linarith

/-- Stable and unstable periodic-orbit structure for `cyclicFoldMu A ω < μ` (`0 < A, 0 < ω`). -/
theorem exists_stable_periodic_orbit_of_gt_cyclicFoldMu {A ω μ : ℝ} (hA : 0 < A) (hω : 0 < ω)
    (hμ : cyclicFoldMu A ω < μ) :
    ∃ z_s : ℝ, z_s < 0 ∧
      poincareMap μ A ω z_s = z_s ∧
      poincareMap μ A ω (-z_s) = -z_s ∧
      (∀ z : ℝ, poincareMap μ A ω z = z → z = z_s ∨ z = -z_s) ∧
      (∃ θ ∈ Ioo (0 : ℝ) 1, ∀ w ≤ 0, |poincareMap μ A ω w - z_s| ≤ θ * |w - z_s|) ∧
      (∀ x₀ < -z_s,
        Tendsto (fun t ↦ nonSmoothSol μ 0 A ω x₀ t - nonSmoothSol μ 0 A ω z_s t)
          atTop (𝓝 0)) ∧
      (∀ x₀ > -z_s, Tendsto (nonSmoothSol μ 0 A ω x₀) atTop atTop) := by
  have hμ' : (4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) / Real.sinh (Real.pi / ω) < μ := by
    rwa [← cyclicFoldMu_eq hA hω]
  have hP0_neg : poincareMap μ A ω 0 < 0 := by
    have hP_cf : poincareMap ((4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) /
        Real.sinh (Real.pi / ω)) A ω 0 = 0 := by
      rw [poincareMap_apply]; exact (symmetric_periodic_sol_at_cf hA hω).1
    linarith [strictAnti_poincareMap_mu (A := A) (z := 0) hω hμ']
  obtain ⟨B, hB⟩ := eventually_atBot.mp
    ((tendsto_atTop.mp (poincareMap_sub_id_tendsto_atTop_atBot hω μ A)) 1)
  let z_neg : ℝ := min (-1) B
  have hz_neg_lt : z_neg < 0 := (min_le_left _ _).trans_lt (by norm_num)
  let g : ℝ → ℝ := fun z ↦ poincareMap μ A ω z - z
  have hg_neg : 0 ≤ g z_neg := by simp only [g]; linarith [hB z_neg (min_le_right _ _)]
  have hg0 : g 0 ≤ 0 := by simp only [g]; linarith
  have hg_cont : Continuous g := (continuous_poincareMap μ A ω).sub continuous_id
  obtain ⟨z_s, hz_mem, hz_eq⟩ := intermediate_value_Icc' hz_neg_lt.le
    hg_cont.continuousOn ⟨hg0, hg_neg⟩
  have hz_fix : poincareMap μ A ω z_s = z_s := sub_eq_zero.mp hz_eq
  have hz_s_neg : z_s < 0 := lt_of_le_of_ne hz_mem.2 fun h0 ↦ by rw [h0] at hz_fix; linarith
  have hpos_fix : poincareMap μ A ω (-z_s) = -z_s := by
    have hinv := poincareMap_involution hω.ne' μ A z_s; rwa [hz_fix] at hinv
  have hbetween : ∀ w ∈ Ioo z_s (-z_s), poincareMap μ A ω w < w := fun w hw ↦ by
    let b : ℝ := (w - z_s) / (-z_s - z_s); let a : ℝ := 1 - b
    have hden : 0 < -z_s - z_s := by linarith
    have hsc := strict_convex_across_zero_poincareMap (μ := μ) (A := A) (z₁ := z_s) (z₂ := -z_s)
      (a := a) (b := b) hω hz_s_neg (neg_pos.mpr hz_s_neg)
      (sub_pos.mpr ((div_lt_one hden).mpr (by linarith [hw.2])))
      (div_pos (by linarith [hw.1]) hden) (by dsimp only [a]; ring)
    have hsum : a * z_s + b * (-z_s) = w := by
      dsimp only [a, b]; field_simp [hden.ne', hz_s_neg.ne]; ring
    rw [hz_fix, hpos_fix, hsum] at hsc
    exact hsc
  have habove : ∀ w : ℝ, -z_s < w → w < poincareMap μ A ω w := fun w hw ↦ by
    let b : ℝ := (-z_s - z_s) / (w - z_s); let a : ℝ := 1 - b
    have hden : 0 < w - z_s := by linarith
    have hb : 0 < b := div_pos (by linarith) hden
    have hsc := strict_convex_across_zero_poincareMap (μ := μ) (A := A) (z₁ := z_s) (z₂ := w)
      (a := a) (b := b) hω hz_s_neg (by linarith)
      (sub_pos.mpr ((div_lt_one hden).mpr (by linarith))) hb (by dsimp only [a]; ring)
    have hsum : a * z_s + b * w = -z_s := by dsimp only [a, b]; field_simp [hden.ne']; ring
    rw [hz_fix, hsum, hpos_fix] at hsc
    exact lt_of_mul_lt_mul_left (by linarith [hsum] : b * w < b * poincareMap μ A ω w) hb.le
  have hbelow : ∀ w : ℝ, w < z_s → w < poincareMap μ A ω w := fun w hw ↦ by
    let a : ℝ := (-z_s - z_s) / (-z_s - w); let b : ℝ := 1 - a
    have hden : 0 < -z_s - w := by linarith
    have ha : 0 < a := div_pos (by linarith) hden
    have hsc := strict_convex_across_zero_poincareMap (μ := μ) (A := A) (z₁ := w) (z₂ := -z_s)
      (a := a) (b := b) hω (hw.trans hz_s_neg) (neg_pos.mpr hz_s_neg) ha
      (sub_pos.mpr ((div_lt_one hden).mpr (by linarith))) (by dsimp only [b]; ring)
    have hsum : a * w + b * (-z_s) = z_s := by dsimp only [b, a]; field_simp [hden.ne']; ring
    rw [hpos_fix, hsum] at hsc
    exact lt_of_mul_lt_mul_left (by linarith [hsum] : a * w < a * poincareMap μ A ω w) ha.le
  have huniq : ∀ z : ℝ, poincareMap μ A ω z = z → z = z_s ∨ z = -z_s := fun z hz ↦ by
    rcases lt_trichotomy z z_s with h1 | rfl | h2
    · exact absurd hz (hbelow z h1).ne'
    · exact Or.inl rfl
    · rcases lt_trichotomy z (-z_s) with h3 | rfl | h4
      · exact absurd hz (hbetween z ⟨h2, h3⟩).ne
      · exact Or.inr rfl
      · exact absurd hz (habove z h4).ne'
  refine ⟨z_s, hz_s_neg, hz_fix, hpos_fix, huniq, ?_, ?_, fun x₀ hx₀ ↦
      tendsto_nonSmoothSol_atTop_of_iterate_atTop hω
        (tendsto_iterate_atTop_of_lt (continuous_poincareMap μ A ω) hx₀ habove)⟩
  · obtain ⟨hθ0, hθ1, hcontr⟩ := convex_contraction_of_window hω hz_fix hz_s_neg hP0_neg
    exact ⟨(poincareMap μ A ω 0 - z_s) / (0 - z_s), ⟨hθ0, hθ1⟩, fun w hw ↦ (hcontr w hw).2⟩
  · intro x₀ hx₀
    let w₀ : ℝ := max 0 x₀
    have hw₀_lt : w₀ < -z_s := max_lt (neg_pos.mpr hz_s_neg) hx₀
    have hPw₀ : poincareMap μ A ω w₀ < w₀ :=
      (le_max_left 0 x₀).eq_or_lt.elim
        (fun h ↦ by dsimp only [w₀]; rw [← h]; exact hP0_neg)
        fun hpos ↦ hbetween w₀ ⟨hz_s_neg.trans hpos, hw₀_lt⟩
    obtain ⟨hθ0, hθ1, hcontr⟩ :=
      convex_contraction_of_window hω hz_fix (hz_s_neg.trans_le (le_max_left 0 x₀)) hPw₀
    let θ := (poincareMap μ A ω w₀ - z_s) / (w₀ - z_s)
    have hbound : ∀ n : ℕ, |(poincareMap μ A ω)^[n] x₀ - z_s| ≤ θ ^ n * |x₀ - z_s| := fun n ↦ by
      have hind : (poincareMap μ A ω)^[n] x₀ ≤ w₀ ∧
          |(poincareMap μ A ω)^[n] x₀ - z_s| ≤ θ ^ n * |x₀ - z_s| := by
        induction n with
        | zero =>
          refine ⟨le_max_right _ _, ?_⟩
          simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, le_refl]
        | succ n ih =>
          obtain ⟨hstep_le, hstep_abs⟩ := hcontr _ ih.1
          rw [Function.iterate_succ_apply']
          refine ⟨hstep_le, hstep_abs.trans ?_⟩
          rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih.2 hθ0.le
      exact hind.2
    have hiter_z : Tendsto (fun n : ℕ ↦ (poincareMap μ A ω)^[n] x₀) atTop (𝓝 z_s) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const |x₀ - z_s|
      rw [zero_mul] at hpow
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa only [Real.norm_eq_abs] using hbound n) hpow
    exact tendsto_diff_zero_of_iterate_tendsto hω hz_fix hiter_z

/-- Semi-stable cyclic fold orbit at `μ = cyclicFoldMu A ω` (`0 < A, 0 < ω`). -/
theorem semi_stable_periodic_orbit_at_cyclicFoldMu {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    let μ := cyclicFoldMu A ω
    poincareMap μ A ω 0 = 0 ∧
      (∀ z : ℝ, poincareMap μ A ω z = z → z = 0) ∧
      (∀ w < 0, w < poincareMap μ A ω w ∧ poincareMap μ A ω w < 0) ∧
      (∀ w > 0, w < poincareMap μ A ω w) ∧
      (∀ x₀ ≤ 0, Tendsto (fun t ↦ nonSmoothSol μ 0 A ω x₀ t - nonSmoothSol μ 0 A ω 0 t)
        atTop (𝓝 0)) ∧
      (∀ x₀ > 0, Tendsto (nonSmoothSol μ 0 A ω x₀) atTop atTop) := by
  intro μ
  have hP0 : poincareMap μ A ω 0 = 0 := by
    dsimp only [μ]; rw [cyclicFoldMu_eq hA hω, poincareMap_apply]
    exact (symmetric_periodic_sol_at_cf hA hω).1
  have huniq : ∀ z : ℝ, poincareMap μ A ω z = z → z = 0 := fun z hz ↦ by
    by_contra hne
    have hneg_fix : poincareMap μ A ω (-z) = -z := by
      have hinv := poincareMap_involution hω.ne' μ A z; rwa [hz] at hinv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsc := strict_convex_across_zero_poincareMap (μ := μ) (A := A) hω hlt
        (neg_pos.mpr hlt) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      rw [show (1 / 2 : ℝ) * z + (1 / 2 : ℝ) * (-z) = 0 by ring, hP0, hz, hneg_fix] at hsc
      linarith
    · have hsc := strict_convex_across_zero_poincareMap (μ := μ) (A := A) hω
        (neg_neg_of_pos hgt) hgt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      rw [show (1 / 2 : ℝ) * (-z) + (1 / 2 : ℝ) * z = 0 by ring, hP0, hneg_fix, hz] at hsc
      linarith
  have hmono := strictMono_poincareMap (μ := μ) (A := A) hω
  have hcont : Continuous (fun z ↦ poincareMap μ A ω z - z) :=
    (continuous_poincareMap μ A ω).sub continuous_id
  have hbelow : ∀ w < 0, w < poincareMap μ A ω w ∧ poincareMap μ A ω w < 0 := fun w hw ↦ by
    refine ⟨?_, by rw [← hP0]; exact hmono hw⟩
    by_contra! hle
    have hlt : poincareMap μ A ω w - w < 0 :=
      lt_of_le_of_ne (sub_nonpos.mpr hle) (sub_ne_zero.mpr fun heq ↦ hw.ne (huniq w heq))
    obtain ⟨B, hB⟩ := eventually_atBot.mp
      ((tendsto_atTop.mp (poincareMap_sub_id_tendsto_atTop_atBot hω μ A)) 1)
    let z_neg : ℝ := min (w - 1) B
    have hz_le : z_neg ≤ w := (min_le_left (w - 1) B).trans (by linarith)
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' hz_le
      hcont.continuousOn ⟨hlt.le, by linarith [hB z_neg (min_le_right _ _)]⟩
    linarith [huniq z (sub_eq_zero.mp hz_eq), hz_mem.2]
  have habove : ∀ w > 0, w < poincareMap μ A ω w := fun w hw ↦ by
    by_contra! hle
    have hlt : poincareMap μ A ω w - w < 0 :=
      lt_of_le_of_ne (sub_nonpos.mpr hle) (sub_ne_zero.mpr fun heq ↦ hw.ne' (huniq w heq))
    obtain ⟨B, hB⟩ := eventually_atTop.mp
      ((tendsto_atTop.mp (poincareMap_sub_id_tendsto_atTop_atTop hω μ A)) 1)
    let z_pos : ℝ := max (w + 1) B
    have hw_le : w ≤ z_pos := (by linarith : w ≤ w + 1).trans (le_max_left (w + 1) B)
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hw_le
      hcont.continuousOn ⟨hlt.le, by linarith [hB z_pos (le_max_right _ _)]⟩
    linarith [huniq z (sub_eq_zero.mp hz_eq), hz_mem.1]
  refine ⟨hP0, huniq, hbelow, habove, ?_, fun x₀ hx₀ ↦
      tendsto_nonSmoothSol_atTop_of_iterate_atTop hω
        (tendsto_iterate_atTop_of_lt (continuous_poincareMap μ A ω) hx₀ habove)⟩
  intro x₀ hx₀
  rcases hx₀.eq_or_lt with rfl | hx₀_neg
  · simp only [sub_self, tendsto_const_nhds]
  · let u : ℕ → ℝ := fun n ↦ (poincareMap μ A ω)^[n] x₀
    have hu_neg : ∀ n : ℕ, u n < 0 := fun n ↦ by
      induction n with
      | zero => exact hx₀_neg
      | succ n ih => dsimp only [u]; rw [Function.iterate_succ_apply']; exact (hbelow _ ih).2
    have hu_mono : StrictMono u := strictMono_nat_of_lt_succ fun n ↦ by
      dsimp only [u]; rw [Function.iterate_succ_apply']; exact (hbelow _ (hu_neg n)).1
    have hbdd : BddAbove (Set.range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hu_neg n).le⟩
    have hconv : Tendsto u atTop (𝓝 (⨆ n, u n)) := tendsto_atTop_ciSup hu_mono.monotone hbdd
    have hp_conv : Tendsto (fun n ↦ poincareMap μ A ω (u n)) atTop
        (𝓝 (poincareMap μ A ω (⨆ n, u n))) :=
      (continuous_poincareMap μ A ω).continuousAt.tendsto.comp hconv
    have heq : (fun n ↦ poincareMap μ A ω (u n)) = fun n ↦ u (n + 1) := by
      ext n; dsimp only [u]; rw [Function.iterate_succ_apply']
    rw [heq] at hp_conv
    have hsup0 : ⨆ n, u n = 0 :=
      huniq _ (tendsto_nhds_unique hp_conv (hconv.comp (tendsto_add_atTop_nat 1)))
    rw [hsup0] at hconv
    exact tendsto_diff_zero_of_iterate_tendsto hω hP0 hconv

private lemma eq_negPeriodicOrbit_of_nonpos {A ω μ : ℝ} (hω : ω ≠ 0) {x : ℝ → ℝ}
    (hx : ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x) (hnonpos : ∀ t : ℝ, x t ≤ 0) :
    x = negPeriodicOrbit μ A ω := by
  let g : ℝ → ℝ := fun s ↦ (x s - negPeriodicOrbit μ A ω s) * Real.exp (2 * s)
  have hg_d : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hx_d : HasDerivAt x (-2 * x s - μ + oscForcing A ω s) s := by
      refine ((ODE.isNonautPeriodicODESol_iff.mp hx).2 s).congr_deriv ?_
      rw [nonSmoothVF_apply, abs_of_nonpos (hnonpos s)]; ring
    exact ((hx_d.sub (hasDerivAt_negPeriodicOrbit μ A ω s)).mul
      (hasDerivAt_mul_exp 2 s)).congr_deriv (by simp only [Pi.sub_apply]; ring)
  let T : ℝ := 2 * Real.pi / ω
  have hg_const := is_const_of_deriv_eq_zero (fun s ↦ (hg_d s).differentiableAt)
    (fun s ↦ (hg_d s).deriv) T 0
  have hxT : x T = x 0 := by
    simpa only [zero_add] using (ODE.isNonautPeriodicODESol_iff.mp hx).1 0
  have hnegT : negPeriodicOrbit μ A ω T = negPeriodicOrbit μ A ω 0 := by
    simpa only [zero_add] using periodic_negPeriodicOrbit μ A hω 0
  dsimp only [g] at hg_const
  rw [hxT, hnegT, mul_zero, Real.exp_zero, mul_one] at hg_const
  have h2T : 2 * T ≠ 0 := mul_ne_zero two_ne_zero (div_ne_zero (by positivity) hω)
  have hexp_ne : Real.exp (2 * T) - 1 ≠ 0 := fun h0 ↦
    h2T (Real.exp_injective ((sub_eq_zero.mp h0).trans Real.exp_zero.symm))
  have hdiff0 : x 0 - negPeriodicOrbit μ A ω 0 = 0 :=
    (mul_eq_zero.mp
      (by linarith : (x 0 - negPeriodicOrbit μ A ω 0) * (Real.exp (2 * T) - 1) = 0)).resolve_right
      hexp_ne
  ext t
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hg_d s).differentiableAt)
    (fun s ↦ (hg_d s).deriv) t 0
  dsimp only [g] at hc; rw [hdiff0, zero_mul] at hc
  linarith [(mul_eq_zero.mp hc).resolve_right (Real.exp_ne_zero _)]

/-- Sign-changing property for periodic orbits below grazing (`cyclicFoldMu A ω ≤ μ`,
`μ < grazingMu A ω`, `0 < A`, `ω ≠ 0`): every `(2π / ω)`-periodic solution takes both strictly
positive and strictly negative values. -/
theorem periodic_orbit_sign_changing {A ω μ : ℝ} (_hA : 0 < A) (hω : ω ≠ 0)
    (_hμ_ge : cyclicFoldMu A ω ≤ μ) (hμ_lt : μ < grazingMu A ω) {x : ℝ → ℝ}
    (hx : ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x) :
    (∃ t₁ : ℝ, 0 < x t₁) ∧ (∃ t₂ : ℝ, x t₂ < 0) := by
  let t_g : ℝ := Real.arctan (ω / 2) / ω
  have htg_pos : 0 < negPeriodicOrbit μ A ω t_g := by
    rw [negPeriodicOrbit_eq_cos]
    have harg : ω * t_g - Real.arctan (ω / 2) = 0 := by dsimp only [t_g]; field_simp [hω]; ring
    rw [harg, Real.cos_zero, mul_one]
    have hlt2 := grazingMu_eq_two_mul_div_sqrt A ω ▸ hμ_lt
    linarith [show (2 * A / Real.sqrt (4 + ω ^ 2)) / 2 = A / Real.sqrt (4 + ω ^ 2) by ring]
  have hnot_nonpos : ¬ ∀ t : ℝ, x t ≤ 0 := fun hnonpos ↦ by
    linarith [congrFun (eq_negPeriodicOrbit_of_nonpos hω hx hnonpos) t_g, hnonpos t_g]
  have hnot_nonneg : ¬ ∀ t : ℝ, 0 ≤ x t := fun hnonneg ↦ by
    let y : ℝ → ℝ := fun t ↦ -x (2 * Real.pi / ω - t)
    have hy_per : ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
        (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) y := by
      rw [ODE.isNonautPeriodicODESol_iff]
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · dsimp only [y]
        have hper := (ODE.isNonautPeriodicODESol_iff.mp hx).1
          (2 * Real.pi / ω - (t + 2 * Real.pi / ω))
        rw [show 2 * Real.pi / ω - (t + 2 * Real.pi / ω) + 2 * Real.pi / ω =
          2 * Real.pi / ω - t by ring] at hper
        rw [← hper]
      · have hm : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi / ω - s) (-1) t :=
          ((hasDerivAt_const t (2 * Real.pi / ω)).sub (hasDerivAt_id t)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
        have hd := ((ODE.isNonautPeriodicODESol_iff.mp hx).2 (2 * Real.pi / ω - t)).comp t hm
        refine (hd.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        have hcos : oscForcing A ω (2 * Real.pi / ω - t) = oscForcing A ω t := by
          simp only [oscForcing_apply]
          rw [show ω * (2 * Real.pi / ω - t) = 2 * Real.pi - ω * t by field_simp [hω],
            Real.cos_two_pi_sub]
        simp only [nonSmoothVF_apply, y, abs_neg]; linarith [hcos]
    have hy_nonpos : ∀ t : ℝ, y t ≤ 0 := fun t ↦ neg_nonpos.mpr (hnonneg _)
    linarith [congrFun (eq_negPeriodicOrbit_of_nonpos hω hy_per hy_nonpos) t_g, hy_nonpos t_g]
  push Not at hnot_nonpos hnot_nonneg
  exact ⟨hnot_nonpos, hnot_nonneg⟩

/-- **Lemma B(i)** (`final1D.tex`, p. 6): full existence, stability, sign-changing, and divergence
dichotomy for `dx/dt = 2|x| - μ + A cos(ω t)` with `0 < A` and `ω ≠ 0`. -/
theorem lemmaB_i {A ω : ℝ} (hA : 0 < A) (hω : ω ≠ 0) :
    (0 < cyclicFoldMu A ω ∧ cyclicFoldMu A ω < grazingMu A ω ∧ grazingMu A ω < A) ∧
    (∀ μ : ℝ, cyclicFoldMu A ω ≤ μ →
      ∃ x_s : ℝ → ℝ,
        ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
          (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x_s ∧
        (μ < grazingMu A ω → (∃ t₁ : ℝ, 0 < x_s t₁) ∧ (∃ t₂ : ℝ, x_s t₂ < 0)) ∧
        (grazingMu A ω ≤ μ → x_s = negPeriodicOrbit μ A ω) ∧
        (cyclicFoldMu A ω < μ →
          x_s 0 < 0 ∧
          (∀ x₀ < -x_s 0,
            Tendsto (fun t ↦ nonSmoothSol μ 0 A ω x₀ t - x_s t) atTop (𝓝 0))) ∧
        (μ = cyclicFoldMu A ω →
          x_s 0 = 0 ∧
          (∀ x₀ ≤ 0,
            Tendsto (fun t ↦ nonSmoothSol μ 0 A ω x₀ t - x_s t) atTop (𝓝 0)))) ∧
    (∀ μ : ℝ, μ < cyclicFoldMu A ω →
      (¬ ∃ x : ℝ → ℝ, ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
        (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x) ∧
      (∀ x₀ : ℝ, Tendsto (nonSmoothSol μ 0 A ω x₀) atTop atTop)) := by
  refine ⟨⟨cyclicFoldMu_pos hA hω, cyclicFoldMu_lt_grazingMu hA hω, grazingMu_lt_self hA hω⟩,
    ?_, fun μ hμ ↦ tendsto_nonSmoothSol_atTop_of_lt_cyclicFoldMu hA hω hμ⟩
  intro μ hμ
  have hpos_branch : ∀ {ω' : ℝ}, 0 < ω' → cyclicFoldMu A ω' ≤ μ →
      ∃ x_s : ℝ → ℝ,
        ODE.IsNonautPeriodicODESol (2 * Real.pi / ω')
          (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω')) x_s ∧
        (μ < grazingMu A ω' → (∃ t₁ : ℝ, 0 < x_s t₁) ∧ (∃ t₂ : ℝ, x_s t₂ < 0)) ∧
        (grazingMu A ω' ≤ μ → x_s = negPeriodicOrbit μ A ω') ∧
        (cyclicFoldMu A ω' < μ →
          x_s 0 < 0 ∧
          (∀ x₀ < -x_s 0,
            Tendsto (fun t ↦ nonSmoothSol μ 0 A ω' x₀ t - x_s t) atTop (𝓝 0))) ∧
        (μ = cyclicFoldMu A ω' →
          x_s 0 = 0 ∧
          (∀ x₀ ≤ 0,
            Tendsto (fun t ↦ nonSmoothSol μ 0 A ω' x₀ t - x_s t) atTop (𝓝 0))) := by
    intro ω' hω' hμ'
    rcases hμ'.eq_or_lt with rfl | hgt
    · have hss := semi_stable_periodic_orbit_at_cyclicFoldMu hA hω'
      have hx_per := isNonautPeriodicODESol_of_poincareMap_fixed hω'.ne' hss.1
      refine ⟨nonSmoothSol (cyclicFoldMu A ω') 0 A ω' 0, hx_per,
        fun hlt ↦ periodic_orbit_sign_changing hA hω'.ne' le_rfl hlt hx_per,
        fun hge ↦ absurd hge (cyclicFoldMu_lt_grazingMu hA hω'.ne').not_ge,
        fun hlt ↦ absurd hlt (lt_irrefl _),
        fun _ ↦ ⟨nonSmoothSol_zero_time _ _ _ _ _, hss.2.2.2.2.1⟩⟩
    · obtain ⟨z_s, hz_s_neg, hz_fix, _, huniq, _, hconv, _⟩ :=
        exists_stable_periodic_orbit_of_gt_cyclicFoldMu hA hω' hgt
      let x_s := nonSmoothSol μ 0 A ω' z_s
      have hx_per := isNonautPeriodicODESol_of_poincareMap_fixed hω'.ne' hz_fix
      have hgraz_eq : grazingMu A ω' ≤ μ → x_s = negPeriodicOrbit μ A ω' := fun hge ↦ by
        have hneg_per := isNonautPeriodicODESol_negPeriodicOrbit hA hω'.ne' hge
        have hneg_fix : poincareMap μ A ω' (negPeriodicOrbit μ A ω' 0) =
            negPeriodicOrbit μ A ω' 0 := by
          have heq : ∀ t, negPeriodicOrbit μ A ω' t =
              nonSmoothSol μ 0 A ω' (negPeriodicOrbit μ A ω' 0) t := fun t ↦
            eq_nonSmoothSol_of_hasDerivAt rfl (fun s ↦ by
              rw [driftParam_def]; simpa only [zero_mul, sub_zero] using
                (ODE.isNonautPeriodicODESol_iff.mp hneg_per).2 s) t
          rw [poincareMap_apply, ← heq]
          simpa only [zero_add] using periodic_negPeriodicOrbit μ A hω'.ne' 0
        have hz_eq_neg : negPeriodicOrbit μ A ω' 0 = z_s :=
          (huniq _ hneg_fix).elim id fun h2 ↦
            absurd (negPeriodicOrbit_nonpos hA ω' hge 0) (by linarith)
        ext t
        exact (eq_nonSmoothSol_of_hasDerivAt hz_eq_neg (fun s ↦ by
          rw [driftParam_def]; simpa only [zero_mul, sub_zero] using
            (ODE.isNonautPeriodicODESol_iff.mp hneg_per).2 s) t).symm
      refine ⟨x_s, hx_per, fun hlt ↦ periodic_orbit_sign_changing hA hω'.ne' hgt.le hlt hx_per,
        hgraz_eq, fun _ ↦ ⟨by simpa only [x_s, nonSmoothSol_zero_time] using hz_s_neg,
          by simpa only [x_s, nonSmoothSol_zero_time] using hconv⟩,
        fun heq ↦ absurd heq hgt.ne'⟩
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · obtain ⟨x_s, hx_per, hsc, hgraz, hgt, heq⟩ :=
      hpos_branch (neg_pos.mpr hneg) (by rwa [cyclicFoldMu_neg_omega])
    refine ⟨x_s, (isNonautPeriodicODESol_neg_omega_iff μ A ω x_s).mp hx_per,
      fun hlt ↦ hsc (by rwa [grazingMu_neg_omega]),
      fun hge ↦ by
        rw [show negPeriodicOrbit μ A ω = negPeriodicOrbit μ A (-ω) from
          funext fun t ↦ (negPeriodicOrbit_neg_omega μ A ω t).symm]
        exact hgraz (by rwa [grazingMu_neg_omega]),
      fun hlt ↦ ?_, fun hEq ↦ ?_⟩
    · obtain ⟨hx0, hconv⟩ := hgt (by rwa [cyclicFoldMu_neg_omega])
      exact ⟨hx0, fun x₀ hx₀ ↦ by
        have hfun : nonSmoothSol μ 0 A ω x₀ = nonSmoothSol μ 0 A (-ω) x₀ :=
          funext fun t ↦ (nonSmoothSol_neg_omega μ 0 A ω x₀ t).symm
        rw [hfun]; exact hconv x₀ hx₀⟩
    · obtain ⟨hx0, hconv⟩ := heq (by rwa [cyclicFoldMu_neg_omega])
      exact ⟨hx0, fun x₀ hx₀ ↦ by
        have hfun : nonSmoothSol μ 0 A ω x₀ = nonSmoothSol μ 0 A (-ω) x₀ :=
          funext fun t ↦ (nonSmoothSol_neg_omega μ 0 A ω x₀ t).symm
        rw [hfun]; exact hconv x₀ hx₀⟩
  · exact hpos_branch hpos hμ

end Papers.arxiv_2305_09902
