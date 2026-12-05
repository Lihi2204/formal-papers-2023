module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01041.SingularIVP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.Regularity

/-!
# Unstable-Manifold Geometry, Parametric Trajectories, and Coupled Lane–Emden IVPs

Unstable-manifold tangency, parametric projected-Vessiot unstable trajectories, coupled radial
Lane–Emden singular initial value problems, and non-vacuity / sharpness witnesses building on
`Papers/arxiv_2301_01041/SingularIVP.lean` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_01041.deriv_deriv_semilinearSecondOrderIVP`,
  `Papers.arxiv_2301_01041.fderiv_projectedVessiot_prolongedTangent`,
  `Papers.arxiv_2301_01041.exists_parametric_trajectories_semilinearSecondOrderIVP`: second
  derivative at a proper impasse point, `g'(y)`-eigenvector tangency of the prolonged graph, and
  existence of two smooth backward-asymptotic parametric projected-Vessiot trajectories on
  `(-∞, 0]`.
* `Papers.arxiv_2301_01041.exists_unique_contDiffOn_coupledLaneEmdenIVP`,
  `Papers.arxiv_2301_01041.exists_unique_smooth_coupledLaneEmdenIVP`: open-neighborhood and global
  smooth existence, `C²`-germ uniqueness, and initial curvature `u''(0) = N⁻¹ • h(0, u₀)` for
  coupled radial Lane–Emden systems.
* `Papers.arxiv_2301_01041.singularFirstOrderIVP_planar_witness`,
  `Papers.arxiv_2301_01041.semilinearSecondOrderIVP_laneEmden_witness`,
  `Papers.arxiv_2301_01041.not_unique_semilinearSecondOrderIVP_same_sign`,
  `Papers.arxiv_2301_01041.not_exists_laneEmden_nonzero_deriv`,
  `Papers.arxiv_2301_01041.not_unique_singularFirstOrderIVP_unstable`: non-vacuity and
  hypothesis-sharpness witnesses.

## Source correspondence

* `main.tex`, Section 2, unstable-manifold discussion (lines
  343–353): `deriv_deriv_semilinearSecondOrderIVP`, `fderiv_projectedVessiot_prolongedTangent`,
  `exists_parametric_trajectories_semilinearSecondOrderIVP`.
* `main.tex`, Section 3.1 (lines 391–411 and 437–472):
  `exists_unique_contDiffOn_coupledLaneEmdenIVP`, `exists_unique_smooth_coupledLaneEmdenIVP`,
  `not_exists_laneEmden_nonzero_deriv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01041

open Filter Metric NormedSpace Set Topology
open scoped ContDiff NNReal

/-! ### 1. Unstable-Manifold Tangency and Parametric Projected-Vessiot Trajectories -/

section UnstableManifoldGeometry

private lemma deriv_triple_slots {f : ℝ × ℝ × ℝ → ℝ} {y u₀ u₁ : ℝ}
    (hf : DifferentiableAt ℝ f (y, u₀, u₁)) :
    let L := fderiv ℝ f (y, u₀, u₁)
    deriv (fun x ↦ f (x, u₀, u₁)) y = L (1, 0, 0) ∧
      deriv (fun v ↦ f (y, v, u₁)) u₀ = L (0, 1, 0) ∧
      deriv (fun w ↦ f (y, u₀, w)) u₁ = L (0, 0, 1) := by
  intro L
  have hd1 : HasDerivAt (fun x : ℝ ↦ (x, u₀, u₁)) (1, 0, 0) y :=
    HasDerivAt.prodMk (hasDerivAt_id y)
      (HasDerivAt.prodMk (hasDerivAt_const y u₀) (hasDerivAt_const y u₁))
  have hd2 : HasDerivAt (fun v : ℝ ↦ (y, v, u₁)) (0, 1, 0) u₀ :=
    HasDerivAt.prodMk (hasDerivAt_const u₀ y)
      (HasDerivAt.prodMk (hasDerivAt_id u₀) (hasDerivAt_const u₀ u₁))
  have hd3 : HasDerivAt (fun w : ℝ ↦ (y, u₀, w)) (0, 0, 1) u₁ :=
    HasDerivAt.prodMk (hasDerivAt_const u₁ y)
      (HasDerivAt.prodMk (hasDerivAt_const u₁ u₀) (hasDerivAt_id u₁))
  exact ⟨(hf.hasFDerivAt.comp_hasDerivAt y hd1).deriv,
    (hf.hasFDerivAt.comp_hasDerivAt u₀ hd2).deriv,
    (hf.hasFDerivAt.comp_hasDerivAt u₁ hd3).deriv⟩

/-- **Second derivative and prolonged tangent vector at a proper impasse point.** For any `C³`
solution `u` of `g(x) * u''(x) = f(x, u(x), u'(x))` near `y` with `g(y) = 0`, `u(y) = u₀`,
`u'(y) = u₁`, and `g'(y) ≠ ∂_{u'} f(y, u₀, u₁)`, we have
`u''(y) = (∂_x f(y, u₀, u₁) + u₁ * ∂_u f(y, u₀, u₁)) / (g'(y) - ∂_{u'} f(y, u₀, u₁))` and
`deriv (fun x ↦ (x, u x, deriv u x)) y = (1, u₁, deriv (deriv u) y)`. -/
theorem deriv_deriv_semilinearSecondOrderIVP {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    {y u₀ u₁ : ℝ}
    (hg : DifferentiableAt ℝ g y) (hf : DifferentiableAt ℝ f (y, u₀, u₁))
    (hu : ContDiffAt ℝ 3 u y) (hgy : g y = 0) (huy : u y = u₀) (hduy : deriv u y = u₁)
    (hne : deriv g y - deriv (fun w ↦ f (y, u₀, w)) u₁ ≠ 0)
    (hode : ∀ᶠ x in 𝓝 y, g x * deriv (deriv u) x = f (x, u x, deriv u x)) :
    deriv (deriv u) y =
      (deriv (fun x ↦ f (x, u₀, u₁)) y + u₁ * deriv (fun v ↦ f (y, v, u₁)) u₀) /
        (deriv g y - deriv (fun w ↦ f (y, u₀, w)) u₁) ∧
      deriv (fun x ↦ (x, u x, deriv u x)) y = (1, u₁, deriv (deriv u) y) := by
  have hu_d : HasDerivAt u u₁ y := hduy ▸ (hu.differentiableAt (by norm_num)).hasDerivAt
  have hdu_c2 : ContDiffAt ℝ 2 (deriv u) y := hu.derivWithin (m := 2) (by norm_num)
  have hdu_d : HasDerivAt (deriv u) (deriv (deriv u) y) y :=
    (hdu_c2.differentiableAt (by norm_num)).hasDerivAt
  have hddu_d : DifferentiableAt ℝ (deriv (deriv u)) y :=
    (hdu_c2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hprol : HasDerivAt (fun x ↦ (x, u x, deriv u x)) (1, u₁, deriv (deriv u) y) y :=
    HasDerivAt.prodMk (hasDerivAt_id y) (HasDerivAt.prodMk hu_d hdu_d)
  have hlhs : HasDerivAt (fun x ↦ g x * deriv (deriv u) x)
      (deriv g y * deriv (deriv u) y) y := by
    simpa [hgy] using hg.hasDerivAt.fun_mul hddu_d.hasDerivAt
  let L := fderiv ℝ f (y, u₀, u₁)
  have hf_d : HasFDerivAt f L (y, u y, deriv u y) := by rw [huy, hduy]; exact hf.hasFDerivAt
  have hrhs : HasDerivAt (fun x ↦ f (x, u x, deriv u x))
      (L (1, u₁, deriv (deriv u) y)) y := hf_d.comp_hasDerivAt y hprol
  have heq : deriv g y * deriv (deriv u) y = L (1, u₁, deriv (deriv u) y) := by
    rw [← hlhs.deriv, ← hrhs.deriv]; exact Filter.EventuallyEq.deriv_eq hode
  obtain ⟨hfx, hfu, hfw⟩ := deriv_triple_slots hf
  have hdecomp : (1, u₁, deriv (deriv u) y) =
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + u₁ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        deriv (deriv u) y • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hdecomp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hfx, ← hfu,
    ← hfw] at heq
  refine ⟨eq_div_of_mul_eq hne ?_, hprol.deriv⟩
  linarith

/-- **Eigenvector tangency of the prolonged solution curve.** At the proper impasse point
`(y, u₀, u₁)` (`g(y) = 0`, `f(y, u₀, u₁) = 0`), the prolonged tangent vector
`deriv (fun x ↦ (x, u x, deriv u x)) y` of a `C³` solution `u` is an eigenvector of the Jacobian of
the projected Vessiot vector field `p ↦ (g p.1, g p.1 * p.2.2, f p)` for eigenvalue `g'(y)`. -/
theorem fderiv_projectedVessiot_prolongedTangent {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    {y u₀ u₁ : ℝ}
    (hg : DifferentiableAt ℝ g y) (hf : DifferentiableAt ℝ f (y, u₀, u₁))
    (hu : ContDiffAt ℝ 3 u y) (hgy : g y = 0) (huy : u y = u₀) (hduy : deriv u y = u₁)
    (hne : deriv g y - deriv (fun w ↦ f (y, u₀, w)) u₁ ≠ 0)
    (hode : ∀ᶠ x in 𝓝 y, g x * deriv (deriv u) x = f (x, u x, deriv u x)) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ (g p.1, g p.1 * p.2.2, f p)) (y, u₀, u₁)
        (deriv (fun x ↦ (x, u x, deriv u x)) y) =
      deriv g y • deriv (fun x ↦ (x, u x, deriv u x)) y := by
  obtain ⟨hddu, hprol⟩ :=
    deriv_deriv_semilinearSecondOrderIVP hg hf hu hgy huy hduy hne hode
  let Y : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (g p.1, g p.1 * p.2.2, f p)
  have hg1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ g p.1)
      (deriv g y • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (y, u₀, u₁) :=
    hg.hasDerivAt.comp_hasFDerivAt (y, u₀, u₁) (hasFDerivAt_fst (𝕜 := ℝ))
  have hp22 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (y, u₀, u₁) :=
    (hasFDerivAt_snd (𝕜 := ℝ)).comp (y, u₀, u₁) (hasFDerivAt_snd (𝕜 := ℝ))
  have hg_mul : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ g p.1 * p.2.2)
      (u₁ • (deriv g y • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (y, u₀, u₁) := by
    refine (hg1.mul hp22).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [hgy]
  have hY : HasFDerivAt Y
      (ContinuousLinearMap.prod (deriv g y • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
        (ContinuousLinearMap.prod
          (u₁ • (deriv g y • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))
          (fderiv ℝ f (y, u₀, u₁)))) (y, u₀, u₁) :=
    hg1.prodMk (hg_mul.prodMk hf.hasFDerivAt)
  rw [hY.fderiv, hprol]
  let L := fderiv ℝ f (y, u₀, u₁)
  obtain ⟨hfx, hfu, hfw⟩ := deriv_triple_slots hf
  have hL_val : L (1, u₁, deriv (deriv u) y) = deriv g y * deriv (deriv u) y := by
    have hdecomp : (1, u₁, deriv (deriv u) y) =
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + u₁ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          deriv (deriv u) y • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hfx, ← hfu,
      ← hfw]
    have hmul : deriv (deriv u) y * (deriv g y - deriv (fun w ↦ f (y, u₀, w)) u₁) =
        deriv (fun x ↦ f (x, u₀, u₁)) y + u₁ * deriv (fun v ↦ f (y, v, u₁)) u₀ := by
      rw [hddu, div_mul_cancel₀ _ hne]
    linear_combination -hmul
  ext
  · simp
  · simp [mul_comm]
  · simpa [L] using hL_val

/-- **Parametric projected-Vessiot unstable trajectories on `(-∞, 0]`.** When `0 < g'(y)` at a
proper impasse point `(y, u₀, u₁)` (`g(y) = 0`), for a smooth solution `u` on `(y - r, y + r)` there
exist smooth curves `Γ_pos, Γ_neg : ℝ → ℝ × ℝ × ℝ` solving the autonomous projected Vessiot system
`deriv Γ s = (g (Γ s).1, g (Γ s).1 * (Γ s).2.2, f (Γ s))` for all `s ∈ (-∞, 0]`, lying on the
prolonged graph `(x, u(x), u'(x))` with `(Γ_pos s).1 > y` and `(Γ_neg s).1 < y` on `(-∞, 0]`, and
converging to `(y, u₀, u₁)` as `s → -∞`. -/
theorem exists_parametric_trajectories_semilinearSecondOrderIVP {g : ℝ → ℝ}
    {f : ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {Ug : Set ℝ} {y u₀ u₁ r : ℝ}
    (hUg : IsOpen Ug) (hy : y ∈ Ug) (hg : ContDiffOn ℝ ∞ g Ug)
    (hr : 0 < r) (hu : ContDiff ℝ ∞ u)
    (hgy : g y = 0) (hδ : 0 < deriv g y) (huy : u y = u₀) (hduy : deriv u y = u₁)
    (hode : ∀ x ∈ Ioo (y - r) (y + r), g x * deriv (deriv u) x = f (x, u x, deriv u x)) :
    ∃ Γ_pos Γ_neg : ℝ → ℝ × ℝ × ℝ,
      ContDiff ℝ ∞ Γ_pos ∧ ContDiff ℝ ∞ Γ_neg ∧
      (∀ s ∈ Iic (0 : ℝ),
        deriv Γ_pos s = (g (Γ_pos s).1, g (Γ_pos s).1 * (Γ_pos s).2.2, f (Γ_pos s)) ∧
        Γ_pos s = ((Γ_pos s).1, u (Γ_pos s).1, deriv u (Γ_pos s).1) ∧
        y < (Γ_pos s).1 ∧ (Γ_pos s).1 < y + r) ∧
      (∀ s ∈ Iic (0 : ℝ),
        deriv Γ_neg s = (g (Γ_neg s).1, g (Γ_neg s).1 * (Γ_neg s).2.2, f (Γ_neg s)) ∧
        Γ_neg s = ((Γ_neg s).1, u (Γ_neg s).1, deriv u (Γ_neg s).1) ∧
        y - r < (Γ_neg s).1 ∧ (Γ_neg s).1 < y) ∧
      Tendsto Γ_pos atBot (𝓝 (y, u₀, u₁)) ∧
      Tendsto Γ_neg atBot (𝓝 (y, u₀, u₁)) := by
  obtain ⟨g₁, rg₀, hrg₀, hg₁_smooth, hg₁_y, hg_fac⟩ :=
    exists_smooth_hadamard_factor_scalar hg (hUg.mem_nhds hy) hgy
  let δ := deriv g y
  have hg₁_half : ∀ᶠ t in 𝓝 (0 : ℝ), δ / 2 ≤ g₁ (y + t) :=
    (hg₁_smooth.continuous.comp (continuous_const.add continuous_id)).continuousAt.eventually
      (Ici_mem_nhds (by simp [hg₁_y, δ]; linarith))
  obtain ⟨rg₁, hrg₁, hg₁_ge⟩ := Metric.eventually_nhds_iff.mp hg₁_half
  let r₁ := min (r / 2) (min (rg₀ / 2) (rg₁ / 2))
  have hr₁ : 0 < r₁ := lt_min (half_pos hr) (lt_min (half_pos hrg₀) (half_pos hrg₁))
  have hr₁_lt_r : r₁ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hg_on_r₁ (t : ℝ) (ht : t ∈ Ioo (-r₁) r₁) :
      g (y + t) = t * g₁ (y + t) ∧ δ / 2 ≤ g₁ (y + t) := by
    have ht_rg₀ : y + t ∈ Ioo (y - rg₀) (y + rg₀) := by
      have : r₁ < rg₀ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrg₀)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_rg₁ : dist t 0 < rg₁ := by
      have : r₁ < rg₁ :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hrg₁)
      rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨by simpa using hg_fac (y + t) ht_rg₀, hg₁_ge ht_rg₁⟩
  have hK_sub : Icc (-(r₁ / 2)) (r₁ / 2) ⊆ Ioo (-r₁) r₁ := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ψ, hψ_smooth, hψ_range, hψ_one, hψ_cpt, hψ_supp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hK_sub
  let g_cut : ℝ → ℝ := fun t ↦ ψ t * (t * g₁ (y + t))
  have hg_cut_smooth : ContDiff ℝ ∞ g_cut :=
    hψ_smooth.mul (contDiff_id.mul (hg₁_smooth.comp (contDiff_const.add contDiff_id)))
  have hg_cut_cpt : HasCompactSupport g_cut := hψ_cpt.mul_right
  obtain ⟨K_lip, hK_lip⟩ := hg_cut_smooth.lipschitzWith_of_hasCompactSupport hg_cut_cpt (by simp)
  have hg_cut_zero : g_cut 0 = 0 := by simp [g_cut]
  have hg_cut_eq (t : ℝ) (ht : t ∈ Icc (-(r₁ / 2)) (r₁ / 2)) : g_cut t = g (y + t) := by
    obtain ⟨hg_t, -⟩ := hg_on_r₁ t (hK_sub ht)
    have hψt : ψ t = 1 :=
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset (hψ_one ht)))
    simp [g_cut, hψt, hg_t]
  have hg_cut_sign (t : ℝ) : 0 ≤ t * g_cut t := by
    by_cases hts : t ∈ Ioo (-r₁) r₁
    · obtain ⟨-, hg₁_t⟩ := hg_on_r₁ t hts
      have hψ0 : 0 ≤ ψ t := (hψ_range ⟨t, rfl⟩).1
      calc (0 : ℝ) ≤ ψ t * (t ^ 2 * g₁ (y + t)) :=
            mul_nonneg hψ0 (mul_nonneg (sq_nonneg t) (by linarith))
        _ = t * g_cut t := by dsimp [g_cut]; ring
    · simp [g_cut, image_eq_zero_of_notMem_tsupport (fun hm ↦ hts (hψ_supp hm))]
  have hτ_smooth (x₀ : ℝ) : ContDiff ℝ ∞ (ODE.globalSolution g_cut hK_lip x₀) := by
    rw [← contDiffOn_univ]
    simpa using TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (n := (⊤ : ℕ∞))
      uniqueDiffOn_univ hg_cut_smooth.contDiffOn (mapsTo_univ _ _)
      fun s _ ↦ (ODE.hasDerivAt_globalSolution g_cut hK_lip x₀ s).hasDerivWithinAt
  have hτ_ne_zero {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (s : ℝ) :
      ODE.globalSolution g_cut hK_lip x₀ s ≠ 0 := by
    intro hs0
    let η : ℝ → ℝ := fun τ ↦ ODE.globalSolution g_cut hK_lip x₀ (τ + s)
    have hη_ode (τ : ℝ) : HasDerivAt η (g_cut (η τ)) τ := by
      have hd := (ODE.hasDerivAt_globalSolution g_cut hK_lip x₀ (τ + s)).comp τ
        ((hasDerivAt_id τ).add_const s)
      exact hd.congr_deriv (mul_one _)
    have hzero_ode (τ : ℝ) : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (g_cut 0) τ := by
      simpa [hg_cut_zero] using hasDerivAt_const τ (0 : ℝ)
    have h0_eq : (fun _ : ℝ ↦ (0 : ℝ)) = ODE.globalSolution g_cut hK_lip 0 :=
      ODE.eq_globalSolution g_cut hK_lip hzero_ode
    have hη_eq : η = ODE.globalSolution g_cut hK_lip 0 := by
      simpa [η, hs0] using ODE.eq_globalSolution g_cut hK_lip hη_ode
    exact hx₀ (by simpa [η] using congrFun (hη_eq.trans h0_eq.symm) (-s))
  have hbranch (σ : ℝ) (hσ_sq : σ ^ 2 = 1) :
      let t₀ := r₁ / 4
      let τ := ODE.globalSolution g_cut hK_lip (σ * t₀)
      (∀ s ∈ Iic (0 : ℝ), 0 < σ * τ s ∧ σ * τ s ≤ t₀ ∧ τ s ∈ Icc (-(r₁ / 2)) (r₁ / 2)) ∧
        Tendsto τ atBot (𝓝 0) := by
    intro t₀ τ
    have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
    have ht₀_lt : t₀ < r₁ / 2 := by dsimp [t₀]; linarith
    have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ_sq; norm_num at hσ_sq
    have hx₀_ne : σ * t₀ ≠ 0 := mul_ne_zero hσ_ne ht₀.ne'
    have hpos (s : ℝ) : 0 < σ * τ s := by
      by_contra hle; push Not at hle
      have hne_s : σ * τ s ≠ 0 := mul_ne_zero hσ_ne (hτ_ne_zero hx₀_ne s)
      have h0_val : σ * τ 0 = t₀ := by
        simp only [τ, ODE.globalSolution_zero, ← mul_assoc, ← sq, hσ_sq, one_mul]
      obtain ⟨c, -, hc⟩ := isPreconnected_univ.intermediate_value trivial trivial
        (continuous_const.mul (ODE.continuous_globalSolution_apply g_cut hK_lip _)).continuousOn
        (⟨(lt_of_le_of_ne hle hne_s).le, h0_val ▸ ht₀.le⟩ : (0 : ℝ) ∈ Icc (σ * τ s) (σ * τ 0))
      exact mul_ne_zero hσ_ne (hτ_ne_zero hx₀_ne c) hc
    have hmono : Monotone (fun s ↦ σ * τ s) := by
      refine monotone_of_deriv_nonneg
        (differentiable_const _ |>.mul ((hτ_smooth (σ * t₀)).differentiable (by simp))) fun s ↦ ?_
      rw [((ODE.hasDerivAt_globalSolution g_cut hK_lip (σ * t₀) s).const_mul σ).deriv]
      have hprod : 0 ≤ (σ * τ s) * (σ * g_cut (τ s)) := by
        calc (0 : ℝ) ≤ τ s * g_cut (τ s) := hg_cut_sign (τ s)
          _ = σ ^ 2 * (τ s * g_cut (τ s)) := by rw [hσ_sq, one_mul]
          _ = (σ * τ s) * (σ * g_cut (τ s)) := by ring
      exact nonneg_of_mul_nonneg_right hprod (hpos s)
    have hle_t₀ (s : ℝ) (hs : s ∈ Iic (0 : ℝ)) : σ * τ s ≤ t₀ := by
      simpa [τ, ← mul_assoc, ← sq, hσ_sq] using hmono hs
    have hmem_Icc (s : ℝ) (hs : s ∈ Iic (0 : ℝ)) : τ s ∈ Icc (-(r₁ / 2)) (r₁ / 2) := by
      have habs : |τ s| ≤ t₀ := by
        have h1 : |σ| = 1 :=
          (sq_eq_one_iff.mp hσ_sq).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
        calc |τ s| = |σ| * |τ s| := by rw [h1, one_mul]
          _ = |σ * τ s| := (abs_mul σ (τ s)).symm
          _ = σ * τ s := abs_of_pos (hpos s)
          _ ≤ t₀ := hle_t₀ s hs
      have hb := abs_le.mp habs
      exact ⟨by linarith [hb.1, ht₀_lt], by linarith [hb.2, ht₀_lt]⟩
    let q : ℝ → ℝ := fun s ↦ Real.exp (-(δ / 2) * s) * (σ * τ s)
    have hq_mono : MonotoneOn q (Iic 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
        ((Continuous.mul (by fun_prop)
          (continuous_const.mul (hτ_smooth (σ * t₀)).continuous)).continuousOn)
        ((Differentiable.mul (by fun_prop)
          (differentiable_const _ |>.mul
            ((hτ_smooth (σ * t₀)).differentiable (by simp)))).differentiableOn)
        fun s hs ↦ ?_
      have hτs_mem := hmem_Icc s (interior_subset hs)
      obtain ⟨hg_t, hg₁_t⟩ := hg_on_r₁ (τ s) (hK_sub hτs_mem)
      have hd_exp : HasDerivAt (fun r ↦ Real.exp (-(δ / 2) * r))
          (-(δ / 2) * Real.exp (-(δ / 2) * s)) s := by
        have hd_lin : HasDerivAt (fun r : ℝ ↦ -(δ / 2) * r) (-(δ / 2)) s := by
          simpa using (hasDerivAt_id s).const_mul (-(δ / 2))
        exact ((Real.hasDerivAt_exp (-(δ / 2) * s)).comp s hd_lin).congr_deriv (by ring)
      have hd_στ : HasDerivAt (fun r ↦ σ * τ r) (σ * g_cut (τ s)) s :=
        (ODE.hasDerivAt_globalSolution g_cut hK_lip (σ * t₀) s).const_mul σ
      rw [(hd_exp.fun_mul hd_στ).deriv, hg_cut_eq (τ s) hτs_mem, hg_t]
      have hfactor : -(δ / 2) * Real.exp (-(δ / 2) * s) * (σ * τ s) +
          Real.exp (-(δ / 2) * s) * (σ * (τ s * g₁ (y + τ s))) =
          Real.exp (-(δ / 2) * s) * (σ * τ s) * (g₁ (y + τ s) - δ / 2) := by ring
      rw [hfactor]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hpos s).le) (sub_nonneg.mpr hg₁_t)
    have hστ_tendsto : Tendsto (fun s ↦ σ * τ s) atBot (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun s ↦ (hpos s).le)
        (g := fun s ↦ t₀ * Real.exp ((δ / 2) * s)) ?_ ?_
      · filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
        have hqs : q s ≤ q 0 := hq_mono hs (mem_Iic.mpr le_rfl) hs
        dsimp only [q] at hqs
        have hq0 : Real.exp (-(δ / 2) * 0) * (σ * τ 0) = t₀ := by
          simp [τ, ← mul_assoc, ← sq, hσ_sq]
        rw [hq0] at hqs
        calc σ * τ s = Real.exp ((δ / 2) * s) * (Real.exp (-(δ / 2) * s) * (σ * τ s)) := by
              rw [← mul_assoc, ← Real.exp_add, show (δ / 2) * s + -(δ / 2) * s = 0 by ring,
                Real.exp_zero, one_mul]
          _ ≤ Real.exp ((δ / 2) * s) * t₀ := mul_le_mul_of_nonneg_left hqs (Real.exp_pos _).le
          _ = t₀ * Real.exp ((δ / 2) * s) := mul_comm _ _
      · simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atBot (half_pos hδ))).const_mul t₀
    have hτ_tendsto : Tendsto τ atBot (𝓝 0) := by
      simpa only [← mul_assoc, ← sq, hσ_sq, one_mul, mul_zero] using hστ_tendsto.const_mul σ
    exact ⟨fun s hs ↦ ⟨hpos s, hle_t₀ s hs, hmem_Icc s hs⟩, hτ_tendsto⟩
  obtain ⟨h_pos, hτ_pos_lim⟩ := hbranch 1 (by norm_num)
  obtain ⟨h_neg, hτ_neg_lim⟩ := hbranch (-1) (by norm_num)
  let mkΓ (x₀ : ℝ) : ℝ → ℝ × ℝ × ℝ :=
    fun s ↦ let xs := y + ODE.globalSolution g_cut hK_lip x₀ s; (xs, u xs, deriv u xs)
  have hΓ_smooth (x₀ : ℝ) : ContDiff ℝ ∞ (mkΓ x₀) := by
    have hx_sm : ContDiff ℝ ∞ (fun s ↦ y + ODE.globalSolution g_cut hK_lip x₀ s) :=
      contDiff_const.add (hτ_smooth x₀)
    exact hx_sm.prodMk ((hu.comp hx_sm).prodMk ((hu.iterate_deriv 1).comp hx_sm))
  have hΓ_deriv {x₀ : ℝ} (s : ℝ)
      (hmem : ODE.globalSolution g_cut hK_lip x₀ s ∈ Icc (-(r₁ / 2)) (r₁ / 2)) :
      deriv (mkΓ x₀) s = (g (mkΓ x₀ s).1, g (mkΓ x₀ s).1 * (mkΓ x₀ s).2.2, f (mkΓ x₀ s)) := by
    let τ := ODE.globalSolution g_cut hK_lip x₀
    let xs := y + τ s
    have hxs_Ioo : xs ∈ Ioo (y - r) (y + r) :=
      ⟨by linarith [hmem.1, hr₁_lt_r, hr₁], by linarith [hmem.2, hr₁_lt_r, hr₁]⟩
    have hd_τ : HasDerivAt τ (g xs) s := by
      rw [← hg_cut_eq (τ s) hmem]; exact ODE.hasDerivAt_globalSolution g_cut hK_lip x₀ s
    have hd_x : HasDerivAt (fun q ↦ y + τ q) (g xs) s := hd_τ.const_add y
    have hd_u : HasDerivAt (fun q ↦ u (y + τ q)) (deriv u xs * g xs) s :=
      ((hu.differentiable (by simp) xs).hasDerivAt).comp s hd_x
    have hdu_c : HasDerivAt (deriv u ∘ fun q ↦ y + τ q) (deriv (deriv u) xs * g xs) s :=
      (((hu.iterate_deriv 1).differentiable (by simp) xs).hasDerivAt).comp s hd_x
    have hd_du : HasDerivAt (fun q ↦ deriv u (y + τ q)) (deriv (deriv u) xs * g xs) s := hdu_c
    rw [(HasDerivAt.prodMk hd_x (HasDerivAt.prodMk hd_u hd_du)).deriv]
    simp only [mkΓ, xs, τ, mul_comm (deriv u _), mul_comm (deriv (deriv u) _), hode _ hxs_Ioo]
  have hΓ_tendsto {x₀ : ℝ} (hτ0 : Tendsto (ODE.globalSolution g_cut hK_lip x₀) atBot (𝓝 0)) :
      Tendsto (mkΓ x₀) atBot (𝓝 (y, u₀, u₁)) := by
    have hx_lim : Tendsto (fun s ↦ y + ODE.globalSolution g_cut hK_lip x₀ s) atBot (𝓝 y) := by
      simpa using hτ0.const_add y
    exact hx_lim.prodMk_nhds
      ((huy ▸ (hu.continuous.tendsto y).comp hx_lim).prodMk_nhds
        (hduy ▸ ((hu.iterate_deriv 1).continuous.tendsto y).comp hx_lim))
  refine ⟨mkΓ (1 * (r₁ / 4)), mkΓ ((-1) * (r₁ / 4)), hΓ_smooth _, hΓ_smooth _, ?_, ?_,
    hΓ_tendsto hτ_pos_lim, hΓ_tendsto hτ_neg_lim⟩
  · intro s hs; obtain ⟨hgt, hle, hmem⟩ := h_pos s hs
    refine ⟨hΓ_deriv s hmem, rfl, ?_, ?_⟩ <;> simp only [mkΓ] <;> linarith [hr₁_lt_r, hr₁]
  · intro s hs; obtain ⟨hgt, hle, hmem⟩ := h_neg s hs
    refine ⟨hΓ_deriv s hmem, rfl, ?_, ?_⟩ <;> simp only [mkΓ] <;> linarith [hr₁_lt_r, hr₁]

end UnstableManifoldGeometry

/-! ### 2. Coupled Radial Lane–Emden Singular Initial Value Problems -/

section CoupledLaneEmden

/-- **Open-neighborhood smooth existence, `C²`-germ uniqueness, and initial curvature for coupled
radial Lane–Emden systems.** On any finite-dimensional real normed space `E` (in particular
`E = Fin d → ℝ`), for `N > 1` and `h : ℝ × E → E` smooth on an open neighborhood `Uh` of `(0, u₀)`,
there exist `r > 0` and a globally smooth function `u : ℝ → E` solving
`x • u''(x) + (N - 1) • u'(x) = x • h(x, u(x))` on `(-r, r)` with `u(0) = u₀`, `u'(0) = 0`, and
`u''(0) = N⁻¹ • h(0, u₀)`, whose germ at `0` is unique among all `C²` solutions. -/
theorem exists_unique_contDiffOn_coupledLaneEmdenIVP {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {N : ℝ} {h : ℝ × E → E} {Uh : Set (ℝ × E)}
    {u₀ : E} (hN : 1 < N) (hUh : IsOpen Uh) (hu₀ : (0, u₀) ∈ Uh) (hh : ContDiffOn ℝ ∞ h Uh) :
    ∃ r > 0, ∃ u : ℝ → E,
      ContDiff ℝ ∞ u ∧
      ContDiffOn ℝ ∞ u (Ioo (-r) r) ∧
      u 0 = u₀ ∧
      deriv u 0 = 0 ∧
      deriv (deriv u) 0 = N⁻¹ • h (0, u₀) ∧
      (∀ x ∈ Ioo (-r) r,
        x • deriv (deriv u) x + (N - 1) • deriv u x = x • h (x, u x)) ∧
      (∀ u' : ℝ → E, ContDiffAt ℝ 2 u' 0 → u' 0 = u₀ → deriv u' 0 = 0 →
        (∀ᶠ x in 𝓝 (0 : ℝ),
          x • deriv (deriv u') x + (N - 1) • deriv u' x = x • h (x, u' x)) →
        u' =ᶠ[𝓝 (0 : ℝ)] u) := by
  let proj₁₂ : ℝ × E × E → ℝ × E := fun p ↦ (p.1, p.2.1)
  have hproj_smooth : ContDiff ℝ ∞ proj₁₂ :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  let Uf : Set (ℝ × E × E) := proj₁₂ ⁻¹' Uh
  have hUf : IsOpen Uf := hUh.preimage hproj_smooth.continuous
  have h0_Uf : ((0 : ℝ), u₀, (0 : E)) ∈ Uf := hu₀
  let f : ℝ × E × E → E := fun p ↦ p.1 • h (proj₁₂ p) - (N - 1) • p.2.2
  have hf_smooth : ContDiffOn ℝ ∞ f Uf :=
    (contDiff_fst.contDiffOn.smul (hh.comp hproj_smooth.contDiffOn (Subset.refl _))).sub
      ((contDiff_snd.comp contDiff_snd).const_smul (N - 1)).contDiffOn
  have hf0 : f (0, u₀, 0) = 0 := by simp [f]
  have hΓ₂ : (fderiv ℝ (fun w : E ↦ f (0, u₀, w)) 0).IsHurwitzStable := by
    have hfeq : fderiv ℝ (fun w : E ↦ f (0, u₀, w)) 0 =
        (-(N - 1)) • ContinuousLinearMap.id ℝ E := by
      have hd : HasFDerivAt (fun w : E ↦ f (0, u₀, w))
          ((-(N - 1)) • ContinuousLinearMap.id ℝ E) 0 := by
        have hd0 := ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_smul (N - 1)).neg
        refine (hd0.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [f])).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ ?_)
        change -((N - 1) • v) = (-(N - 1)) • v; rw [neg_smul]
      exact hd.fderiv
    rw [hfeq]; exact isHurwitzStable_smul_id_of_neg (by linarith)
  have hδ : 0 < deriv (id : ℝ → ℝ) 0 := by simp
  obtain ⟨r, hr, u, hu_sm, hu_on, hu0, hdu0, hu_ode, hu_uniq⟩ :=
    exists_unique_contDiffOn_vectorSecondOrderIVP isOpen_univ (mem_univ 0) hUf h0_Uf
      contDiff_id.contDiffOn hf_smooth rfl hf0 hδ hΓ₂
  have hIoo : Ioo ((0 : ℝ) - r) ((0 : ℝ) + r) = Ioo (-r) r := by simp
  rw [hIoo] at hu_on hu_ode
  have hu_le_ode (x : ℝ) (hx : x ∈ Ioo (-r) r) :
      x • deriv (deriv u) x + (N - 1) • deriv u x = x • h (x, u x) := by
    have h0 := hu_ode x hx; dsimp only [id, f, proj₁₂] at h0; rw [h0, sub_add_cancel]
  have hddu0 : deriv (deriv u) 0 = N⁻¹ • h (0, u₀) := by
    have hd_lhs1 : HasDerivAt (fun x ↦ x • deriv (deriv u) x) (deriv (deriv u) 0) 0 := by
      have hd3 : DifferentiableAt ℝ (deriv (deriv u)) 0 :=
        ((hu_sm.iterate_deriv 2).differentiable (by simp) 0)
      simpa using (hasDerivAt_id (0 : ℝ)).fun_smul hd3.hasDerivAt
    have hd_lhs2 : HasDerivAt (fun x ↦ (N - 1) • deriv u x)
        ((N - 1) • deriv (deriv u) 0) 0 :=
      (((hu_sm.iterate_deriv 1).differentiable (by simp) 0).hasDerivAt).const_smul (N - 1)
    have hd_lhs := hd_lhs1.add hd_lhs2
    have hh_cont : DifferentiableAt ℝ (fun x ↦ h (x, u x)) 0 := by
      have hh0 : DifferentiableAt ℝ h (0, u 0) := by
        rw [hu0]; exact (hh.contDiffAt (hUh.mem_nhds hu₀)).differentiableAt (by simp)
      exact hh0.comp 0 (differentiableAt_id.prodMk (hu_sm.differentiable (by simp) 0))
    have hd_rhs : HasDerivAt (fun x ↦ x • h (x, u x)) (h (0, u₀)) 0 := by
      simpa [hu0] using (hasDerivAt_id (0 : ℝ)).fun_smul hh_cont.hasDerivAt
    have heq_nhds : (fun x ↦ x • deriv (deriv u) x + (N - 1) • deriv u x) =ᶠ[𝓝 (0 : ℝ)]
        (fun x ↦ x • h (x, u x)) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr) hu_le_ode
    have hderiv_eq : deriv (deriv u) 0 + (N - 1) • deriv (deriv u) 0 = h (0, u₀) := by
      rw [← hd_lhs.deriv, ← hd_rhs.deriv]; exact heq_nhds.deriv_eq
    have hN_smul : N • deriv (deriv u) 0 = h (0, u₀) := by
      calc N • deriv (deriv u) 0
          = ((1 : ℝ) + (N - 1)) • deriv (deriv u) 0 := by ring_nf
        _ = deriv (deriv u) 0 + (N - 1) • deriv (deriv u) 0 := by rw [add_smul, one_smul]
        _ = h (0, u₀) := hderiv_eq
    calc deriv (deriv u) 0 = N⁻¹ • (N • deriv (deriv u) 0) := by
          rw [inv_smul_smul₀ (by linarith : (0 : ℝ) < N).ne']
      _ = N⁻¹ • h (0, u₀) := by rw [hN_smul]
  refine ⟨r, hr, u, hu_sm, hu_on, hu0, hdu0, hddu0, hu_le_ode, ?_⟩
  intro u' hu'2 hu'0 hdu'0 hu'ode
  refine hu_uniq u' hu'2 hu'0 hdu'0 ?_
  filter_upwards [hu'ode] with x hx; dsimp only [id, f, proj₁₂]; exact eq_sub_of_add_eq hx

/-- **Global smooth coupled radial Lane–Emden existence and `C²`-germ uniqueness.** -/
theorem exists_unique_smooth_coupledLaneEmdenIVP {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {N : ℝ} {h : ℝ × E → E} {u₀ : E}
    (hN : 1 < N) (hh : ContDiff ℝ ∞ h) :
    ∃ r > 0, ∃ u : ℝ → E,
      ContDiff ℝ ∞ u ∧
      ContDiffOn ℝ ∞ u (Ioo (-r) r) ∧
      u 0 = u₀ ∧
      deriv u 0 = 0 ∧
      deriv (deriv u) 0 = N⁻¹ • h (0, u₀) ∧
      (∀ x ∈ Ioo (-r) r,
        x • deriv (deriv u) x + (N - 1) • deriv u x = x • h (x, u x)) ∧
      (∀ u' : ℝ → E, ContDiffAt ℝ 2 u' 0 → u' 0 = u₀ → deriv u' 0 = 0 →
        (∀ᶠ x in 𝓝 (0 : ℝ),
          x • deriv (deriv u') x + (N - 1) • deriv u' x = x • h (x, u' x)) →
        u' =ᶠ[𝓝 (0 : ℝ)] u) :=
  exists_unique_contDiffOn_coupledLaneEmdenIVP hN isOpen_univ (mem_univ (0, u₀)) hh.contDiffOn

end CoupledLaneEmden

/-! ### 3. Non-Vacuity Witnesses and Hypothesis-Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- **Planar coupled Hurwitz singular IVP non-vacuity witness.** On `ℝ × ℝ`, the coupled singular
system `x • u'(x) = (x - u₁(x) + u₂(x), -2 u₂(x))` with `u(0) = (0, 0)` satisfies all hypotheses
of `exists_unique_smooth_singularFirstOrderIVP` and has unique smooth solution
`u(x) = (x / 2, 0)`. -/
theorem singularFirstOrderIVP_planar_witness :
    let F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ (p.1 - p.2.1 + p.2.2, -2 * p.2.2)
    ContDiff ℝ ∞ (id : ℝ → ℝ) ∧
      ContDiff ℝ ∞ F ∧
      (id : ℝ → ℝ) 0 = 0 ∧
      F (0, (0, 0)) = 0 ∧
      0 < deriv (id : ℝ → ℝ) 0 ∧
      (fderiv ℝ (fun u : ℝ × ℝ ↦ F (0, u)) (0, 0)).IsHurwitzStable ∧
      (∀ x : ℝ, (x : ℝ) • deriv (fun t : ℝ ↦ (t / 2, (0 : ℝ))) x = F (x, (x / 2, 0))) := by
  intro F
  have hF_smooth : ContDiff ℝ ∞ F :=
    ((contDiff_fst.sub (contDiff_fst.comp contDiff_snd)).add
      (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  let Γ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.prod
    ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hF_fderiv : fderiv ℝ (fun u : ℝ × ℝ ↦ F (0, u)) (0, 0) = Γ := by
    have hf1 : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst
    have hf2 : HasFDerivAt (fun u : ℝ × ℝ ↦ u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd
    have hd1 : HasFDerivAt (fun u : ℝ × ℝ ↦ (0 : ℝ) - u.1 + u.2)
        ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((0 : ℝ), (0 : ℝ)) :=
      (((hasFDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ))).sub hf1).add hf2).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    have hd2 : HasFDerivAt (fun u : ℝ × ℝ ↦ -2 * u.2)
        (((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((0 : ℝ), (0 : ℝ)) :=
      (hf2.const_mul (-2)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
    exact (hd1.prodMk hd2).fderiv
  have hΓ_hurw : (fderiv ℝ (fun u : ℝ × ℝ ↦ F (0, u)) (0, 0)).IsHurwitzStable := by
    rw [hF_fderiv]
    exact isHurwitzStable_blockUpperTriangular zero_lt_one
      (isHurwitzStable_smul_id_of_neg (by norm_num))
  refine ⟨contDiff_id, hF_smooth, rfl, by simp [F], by simp, hΓ_hurw, fun x ↦ ?_⟩
  have hd : HasDerivAt (fun t : ℝ ↦ (t / 2, (0 : ℝ))) (1 / 2, 0) x :=
    HasDerivAt.prodMk ((hasDerivAt_id x).div_const 2) (hasDerivAt_const x 0)
  rw [hd.deriv]; ext <;> simp [F]; ring

/-- **Lane–Emden (`N = 3`, `n = 1`) non-vacuity witness for semi-linear second-order singular
initial value problems.** All hypotheses of `exists_unique_smooth_semilinearSecondOrderIVP` hold for
`x * u''(x) = -x * u(x) - 2 * u'(x)` with `u(0) = 1` and `u'(0) = 0`. -/
theorem semilinearSecondOrderIVP_laneEmden_witness :
    let f : ℝ × ℝ × ℝ → ℝ := fun p ↦ -p.1 * p.2.1 - 2 * p.2.2
    ContDiff ℝ ∞ (id : ℝ → ℝ) ∧
      ContDiff ℝ ∞ f ∧
      (id : ℝ → ℝ) 0 = 0 ∧
      f (0, 1, 0) = 0 ∧
      deriv (id : ℝ → ℝ) 0 ≠ 0 ∧
      deriv (fun w : ℝ ↦ f (0, 1, w)) 0 ≠ 0 ∧
      deriv (id : ℝ → ℝ) 0 * deriv (fun w : ℝ ↦ f (0, 1, w)) 0 < 0 ∧
      ∃ r > 0, ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u 0 = 1 ∧ deriv u 0 = 0 ∧
        ∀ x ∈ Ioo (-r) r, x * deriv (deriv u) x = f (x, u x, deriv u x) := by
  intro f
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_fst.neg.mul (contDiff_fst.comp contDiff_snd)).sub
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  have hfw : deriv (fun w : ℝ ↦ f (0, 1, w)) 0 = -2 :=
    (by simpa [f] using ((hasDerivAt_id (0 : ℝ)).const_mul (-2)) :
      HasDerivAt (fun w : ℝ ↦ f (0, 1, w)) (-2) 0).deriv
  have hδ : deriv (id : ℝ → ℝ) 0 ≠ 0 := by simp
  have hγ : deriv (fun w : ℝ ↦ f (0, 1, w)) 0 ≠ 0 := by rw [hfw]; norm_num
  have hopp : deriv (id : ℝ → ℝ) 0 * deriv (fun w : ℝ ↦ f (0, 1, w)) 0 < 0 := by
    rw [deriv_id, hfw]; norm_num
  obtain ⟨r, hr, u, hu_sm, -, hu0, hdu0, hu_ode, -⟩ :=
    exists_unique_smooth_semilinearSecondOrderIVP contDiff_id hf rfl (by simp [f]) hδ hγ hopp
  exact ⟨contDiff_id, hf, rfl, by simp [f], hδ, hγ, hopp, r, hr, u, hu_sm, hu0, hdu0,
    fun x hx ↦ hu_ode x (by simpa using hx)⟩

/-- **Sharpness of the opposite-sign condition (`g'(y) * ∂_{u'} f(y, u₀, u₁) < 0`).** For
`x * u''(x) = u'(x)` with `u(0) = 0`, `u'(0) = 0`, we have `g(0) = 0`, `f(0, 0, 0) = 0`,
`g'(0) = 1 ≠ 0`, and `∂_{u'} f(0, 0, 0) = 1 ≠ 0` of the **same** sign (`g'(0) * ∂_{u'} f = 1 > 0`).
Every quadratic `u_c(x) = c * x²` is a global smooth solution, so germ uniqueness at `0` fails. -/
theorem not_unique_semilinearSecondOrderIVP_same_sign :
    let g : ℝ → ℝ := id
    let f : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.2
    g 0 = 0 ∧ f (0, 0, 0) = 0 ∧
      0 < deriv g 0 * deriv (fun w ↦ f (0, 0, w)) 0 ∧
      (∀ c : ℝ,
        let u : ℝ → ℝ := fun x ↦ c * x ^ 2
        ContDiff ℝ ∞ u ∧ u 0 = 0 ∧ deriv u 0 = 0 ∧
          ∀ x : ℝ, g x * deriv (deriv u) x = f (x, u x, deriv u x)) ∧
      ¬ ((fun x : ℝ ↦ x ^ 2) =ᶠ[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (0 : ℝ))) := by
  intro g f
  have hopp_pos : 0 < deriv g 0 * deriv (fun w ↦ f (0, 0, w)) 0 := by simp [g, f]
  refine ⟨rfl, rfl, hopp_pos, fun c ↦ ?_, ?_⟩
  · intro u
    have hdu (x : ℝ) : deriv u x = 2 * c * x := by
      have hd : HasDerivAt u (c * (2 * x ^ 1)) x := (hasDerivAt_pow 2 x).const_mul c
      rw [hd.deriv]; ring
    have hddu (x : ℝ) : deriv (deriv u) x = 2 * c := by
      rw [funext hdu]; exact ((hasDerivAt_id x).const_mul (2 * c)).deriv.trans (mul_one _)
    refine ⟨contDiff_const.mul (contDiff_id.pow 2), by simp [u], by simp [hdu], fun x ↦ ?_⟩
    rw [hdu, hddu]; simp [g, f]; ring
  · intro heq
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp heq
    have hpt : (δ / 2) ^ 2 = 0 := hball (y := δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    nlinarith [half_pos hδ]

/-- **Non-existence at improper impasse points (`u'(0) ≠ 0`) for generalised Lane–Emden
equations.** When `N > 1` and `u₁ ≠ 0`, the initial point `(0, u₀, u₁)` violates
`f(0, u₀, u₁) = 0` (`f(0, u₀, u₁) = -(N - 1) * u₁ ≠ 0`), and no function `u : ℝ → ℝ` with
`deriv u 0 = u₁` can satisfy `x * u''(x) + (N - 1) * u'(x) = x * h(x, u(x))` on a neighborhood
of `0`. -/
theorem not_exists_laneEmden_nonzero_deriv {N u₁ : ℝ} (hN : 1 < N) (hu₁ : u₁ ≠ 0)
    (h : ℝ × ℝ → ℝ) :
    ¬ ∃ u : ℝ → ℝ, deriv u 0 = u₁ ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), x * deriv (deriv u) x + (N - 1) * deriv u x = x * h (x, u x) := by
  rintro ⟨u, hdu0, hode⟩
  have h0 : (0 : ℝ) * deriv (deriv u) 0 + (N - 1) * deriv u 0 = 0 * h (0, u 0) :=
    hode.self_of_nhds
  rw [hdu0, zero_mul, zero_add, zero_mul] at h0
  exact mul_ne_zero (sub_ne_zero.mpr hN.ne') hu₁ h0

/-- **Sharpness of Hurwitz stability in first-order singular systems.** For `x * u'(x) = u(x)` at
`y = 0` (`g(0) = 0`, `g'(0) = 1 > 0`, `F(x, u) = u`, `D_u F(0, 0) = id` with positive eigenvalue
`+1`), every linear function `u_c(x) = c * x` solves the singular IVP with `u_c(0) = 0`, violating
germ uniqueness. -/
theorem not_unique_singularFirstOrderIVP_unstable :
    ¬ (ContinuousLinearMap.id ℝ ℝ).IsHurwitzStable ∧
      (∀ c : ℝ, ContDiff ℝ ∞ (fun x : ℝ ↦ c * x) ∧ (fun x : ℝ ↦ c * x) 0 = 0 ∧
        ∀ x : ℝ, x • deriv (fun t : ℝ ↦ c * t) x = c * x) ∧
      ¬ ((fun x : ℝ ↦ x) =ᶠ[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (0 : ℝ))) := by
  refine ⟨ContinuousLinearMap.not_isHurwitzStable_id, fun c ↦ ⟨contDiff_const.mul contDiff_id,
    by simp, fun x ↦ ?_⟩, ?_⟩
  · have hd : deriv (fun t : ℝ ↦ c * t) x = c :=
      ((hasDerivAt_id x).const_mul c).deriv.trans (mul_one c)
    rw [hd, smul_eq_mul, mul_comm]
  · intro heq
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp heq
    have hpt : δ / 2 = 0 := hball (y := δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    linarith [half_pos hδ]

end WitnessesAndSharpness

end Papers.arxiv_2301_01041
