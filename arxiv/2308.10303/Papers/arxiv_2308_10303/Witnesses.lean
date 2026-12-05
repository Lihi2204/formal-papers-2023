module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushik Mohanta, Jagmohan Tyagi, "Improved
   Hardy inequalities on Riemannian Manifolds", arXiv:2308.10303,
   https://arxiv.org/abs/2308.10303v1, DOI: https://doi.org/10.1080/17476933.2023.2247998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10303.CriticalBall
public import Papers.arxiv_2308_10303.HalfSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Joint Non-Vacuity Witnesses

This module verifies that the hypotheses of the main results of `arXiv:2308.10303v1` hold
jointly on concrete non-degenerate Euclidean domains with strictly positive remainder potentials
$V > 0$:

* `witness_theorem1_theorem2_corollary6`: $\mathbb{H}^3$ with $p = 2, \alpha = -2, \beta = 0$,
  $\rho(x) = \varphi(x) = x_3$, and $V(x) = C(2) x_3^{-2} > 0$.
* `witness_subquadratic_halfSpace`: $\mathbb{H}^3$ with subquadratic $p = 3/2, \alpha = -2$,
  $\beta = 0$, $\rho(x) = \varphi(x) = x_3$, and $V(x) = \frac{3}{2} C(3/2) x_3^{-3/2} > 0$,
  explicitly witnessing `WeakSubquadraticWeight`.
* `witness_corollary4`: $B_1(0) \setminus \{0\}$ and $B_1(0)$ in $\mathbb{R}^3$ with
  $p = 2, d = -1, \alpha = \beta = 0$, $\varphi(x) = 2 - \|x\|^2$, and
  $V(x) = 4 C(2) / (2 - \|x\|^2) > 0$.
* `witness_corollary5`: $B_1(0) \subset \mathbb{R}^2$ with $p = N = 2, \alpha = -2, \beta = 0$,
  $\rho(x) = \varphi(x) = -\log\|x\|$, and $V(x) = C(2) / (\|x\|^2 (-\log\|x\|)^2) > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_10303

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff Distributions ENNReal Manifold Topology

/-- Joint non-vacuity witness for **Theorems 1 and 2** and **Corollary 7** on
`ℍ^3` with `p = 2`, `α = -2`, `β = 0`, `ρ(x) = φ(x) = x_3`, and strictly positive remainder
potential `V(x) = C(2) x_3^{-2} > 0`. -/
theorem witness_theorem1_theorem2_corollary6 :
    let Ω := halfSpace 3 (by omega)
    let ρ := lastCoord 3 (by omega)
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ hardyConstantC 2 * (ρ x)⁻¹ ^ 2
    IsOpen Ω ∧
    (∀ x ∈ Ω, 0 < ρ x) ∧
    (∀ x ∈ Ω, 0 < V x) ∧
    WeakSuperharmonicWeight (𝓡 3) Ω 2 (-2) 0 ρ ∧
    IsWeaklyPHarmonic Ω 2 ρ ∧
    WeakRemainderSubsolution (𝓡 3) Ω 2 (-2) 0 ρ V ρ ∧
    (∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, IsCc1On (𝓡 3) Ω u →
      (1 / 4 : ℝ) * ∫ x in Ω, |u x| ^ (2 : ℝ) / ρ x ^ (4 : ℝ) ∂volume +
        ∫ x in Ω, V x * |u x| ^ (2 : ℝ) * ρ x ^ (-2 : ℝ) ∂volume ≤
      ∫ x in Ω, ‖gradient u x‖ ^ (2 : ℝ) * ρ x ^ (-2 : ℝ) ∂volume) := by
  dsimp only
  set Ω := halfSpace 3 (by omega)
  set ρ := lastCoord 3 (by omega)
  set V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ hardyConstantC 2 * (ρ x)⁻¹ ^ 2
  have hΩ : IsOpen Ω := isOpen_halfSpace 3 (by omega)
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦ (mem_halfSpace_iff 3 (by omega) x).mp hx
  have hV_pos : ∀ x ∈ Ω, 0 < V x := fun x hx ↦
    mul_pos (hardyConstantC_pos (by norm_num)) (sq_pos_of_pos (inv_pos.mpr (hρ_pos x hx)))
  have hsup : WeakSuperharmonicWeight (𝓡 3) Ω 2 (-2) 0 ρ :=
    weakSuperharmonicWeight_halfSpace (by omega) (by norm_num) (by norm_num)
  have hharm : IsWeaklyPHarmonic Ω 2 ρ := by
    refine isWeaklyPHarmonic_of_pLaplaceBeltrami_eq_zero hΩ ?_ (fun x _ ↦
      pLaplaceBeltrami_lastCoord_eq_zero 3 (by omega) 2 x)
    have hconst : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖gradient ρ x‖ ^ ((2 : ℝ) - 2) • gradient ρ x) = fun _ ↦ lastBasisVec 3 (by omega) := by
      ext x
      rw [gradient_lastCoord_eq, sub_self, Real.rpow_zero, one_smul]
    rw [hconst]
    exact contDiffOn_const
  have hode_raw := weakRemainderSubsolution_halfSpace_of_weaklyPHarmonic (N := 3) (by omega)
    (p := 2) (α := -2) (β := 0) (by norm_num) (contDiff_lastCoord 3 (by omega)).contDiffOn
    hρ_pos hharm
  have hn : ‖lastBasisVec 3 (by omega)‖ = 1 := by
    rw [lastBasisVec_def]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 ⟨2, by omega⟩
  have hode : WeakRemainderSubsolution (𝓡 3) Ω 2 (-2) 0 ρ V ρ := by
    rw [weakRemainderSubsolution_iff] at hode_raw ⊢
    intro ξ hξ hξ_nn
    have h1 := hode_raw ξ hξ hξ_nn
    refine le_trans (le_of_eq ?_) h1
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [gradient_lastCoord_eq, real_inner_self_eq_norm_sq, hn, one_pow, sub_self,
      Real.rpow_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    simp only [V]; ring
  refine ⟨hΩ, hρ_pos, hV_pos, hsup, hharm, hode, fun u hu ↦ ?_⟩
  have hcor := corollary6_halfSpace_cc1 (N := 3) (by omega) (p := 2) (α := -2) (β := 0)
    (by norm_num) (by norm_num) (fun h ↦ by linarith) (contDiff_lastCoord 3 (by omega)).contDiffOn
    hρ_pos hharm
    (fun x _ ↦ by rw [gradient_lastCoord_eq, real_inner_self_eq_norm_sq, hn]; norm_num) hu
  have hcoeff : (|(2 : ℝ) - 1 + 0| / 2) ^ (2 : ℝ) = 1 / 4 := by norm_num
  have hexp : (2 : ℝ) - (-2 : ℝ) = 4 := by norm_num
  have hrem_eq : (-hardyConstantC 2 * ((2 : ℝ) - 1 + -2 + 0)) *
        ∫ x in Ω, (inner ℝ (gradient ρ x) (lastBasisVec 3 (by omega)) *
          ‖gradient ρ x‖ ^ ((2 : ℝ) - 2) / ρ x ^ ((2 : ℝ) - 1)) *
          ρ x ^ ((-2 : ℝ) - 1) * |u x| ^ (2 : ℝ) ∂volume =
      ∫ x in Ω, V x * |u x| ^ (2 : ℝ) * ρ x ^ (-2 : ℝ) ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hxpos : 0 < ρ x := hρ_pos x hx
    rw [gradient_lastCoord_eq, real_inner_self_eq_norm_sq, hn, one_pow, sub_self,
      Real.rpow_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show (-2 : ℝ) - 1 = -1 + -2 by ring, Real.rpow_add hxpos, Real.rpow_neg_one]
    simp only [V]; ring
  rw [hcoeff, hexp, hrem_eq] at hcor
  exact hcor

/-- Joint non-vacuity witness for **Theorem 2** (subquadratic branch `1 < p < 2`) and
**Corollary 7** on `ℍ^3` with `p = 3/2`, `α = -2`, `β = 0`, `ρ(x) = φ(x) = x_3`,
and strictly positive remainder potential `V(x) = (3/2) C(3/2) x_3^{-3/2} > 0`, explicitly
witnessing `WeakSubquadraticWeight`. -/
theorem witness_subquadratic_halfSpace :
    let Ω := halfSpace 3 (by omega)
    let ρ := lastCoord 3 (by omega)
    let V : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ (3 / 2 : ℝ) * hardyConstantC (3 / 2) * ρ x ^ (-3 / 2 : ℝ)
    IsOpen Ω ∧
    (∀ x ∈ Ω, 0 < ρ x) ∧
    (∀ x ∈ Ω, 0 < V x) ∧
    WeakSuperharmonicWeight (𝓡 3) Ω (3 / 2) (-2) 0 ρ ∧
    WeakSubquadraticWeight (𝓡 3) Ω (3 / 2) (-2) 0 ρ ∧
    IsWeaklyPHarmonic Ω (3 / 2) ρ ∧
    WeakRemainderSubsolution (𝓡 3) Ω (3 / 2) (-2) 0 ρ V ρ ∧
    (∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, IsCc1On (𝓡 3) Ω u →
      ((1 / 3 : ℝ) ^ (3 / 2 : ℝ)) * ∫ x in Ω, |u x| ^ (3 / 2 : ℝ) / ρ x ^ (7 / 2 : ℝ) ∂volume +
        ∫ x in Ω, V x * |u x| ^ (3 / 2 : ℝ) * ρ x ^ (-2 : ℝ) ∂volume ≤
      ∫ x in Ω, ‖gradient u x‖ ^ (3 / 2 : ℝ) * ρ x ^ (-2 : ℝ) ∂volume) := by
  dsimp only
  set Ω := halfSpace 3 (by omega)
  set ρ := lastCoord 3 (by omega)
  set V : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ (3 / 2 : ℝ) * hardyConstantC (3 / 2) * ρ x ^ (-3 / 2 : ℝ)
  have hΩ : IsOpen Ω := isOpen_halfSpace 3 (by omega)
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦ (mem_halfSpace_iff 3 (by omega) x).mp hx
  have hV_pos : ∀ x ∈ Ω, 0 < V x := fun x hx ↦
    mul_pos (mul_pos (by norm_num) (hardyConstantC_pos (by norm_num)))
      (Real.rpow_pos_of_pos (hρ_pos x hx) _)
  have hsup : WeakSuperharmonicWeight (𝓡 3) Ω (3 / 2) (-2) 0 ρ :=
    weakSuperharmonicWeight_halfSpace (by omega) (by norm_num) (by norm_num)
  have hsub : WeakSubquadraticWeight (𝓡 3) Ω (3 / 2) (-2) 0 ρ :=
    weakSubquadraticWeight_halfSpace (by omega) (by norm_num) (by norm_num)
  have hn : ‖lastBasisVec 3 (by omega)‖ = 1 := by
    rw [lastBasisVec_def]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 ⟨2, by omega⟩
  have hharm : IsWeaklyPHarmonic Ω (3 / 2) ρ := by
    refine isWeaklyPHarmonic_of_pLaplaceBeltrami_eq_zero hΩ ?_ (fun x _ ↦
      pLaplaceBeltrami_lastCoord_eq_zero 3 (by omega) (3 / 2) x)
    have hconst : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖gradient ρ x‖ ^ ((3 / 2 : ℝ) - 2) • gradient ρ x) = fun _ ↦ lastBasisVec 3 (by omega) := by
      ext x
      rw [gradient_lastCoord_eq, hn, Real.one_rpow, one_smul]
    rw [hconst]
    exact contDiffOn_const
  have hode_raw := weakRemainderSubsolution_halfSpace_of_weaklyPHarmonic (N := 3) (by omega)
    (p := 3 / 2) (α := -2) (β := 0) (by norm_num) (contDiff_lastCoord 3 (by omega)).contDiffOn
    hρ_pos hharm
  have hode : WeakRemainderSubsolution (𝓡 3) Ω (3 / 2) (-2) 0 ρ V ρ := by
    rw [weakRemainderSubsolution_iff] at hode_raw ⊢
    intro ξ hξ hξ_nn
    have h1 := hode_raw ξ hξ hξ_nn
    refine le_trans (le_of_eq ?_) h1
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hxpos : 0 < ρ x := hρ_pos x hx
    rw [gradient_lastCoord_eq, real_inner_self_eq_norm_sq, hn, one_pow, Real.one_rpow, mul_one,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    have hrp : ρ x ^ (-3 / 2 : ℝ) = (ρ x ^ (1 / 2 : ℝ))⁻¹ * (ρ x)⁻¹ := by
      rw [← Real.rpow_neg hxpos.le, ← Real.rpow_neg_one, ← Real.rpow_add hxpos]
      congr 1; norm_num
    change V x / hardyConstantC (3 / 2) * ξ x * ρ x ^ (-2 : ℝ) =
      -hardyConstantC (3 / 2) * (1 / 2 + -2 + 0) * (1 / ρ x ^ (1 / 2 : ℝ)) * (ρ x)⁻¹ /
        hardyConstantC (3 / 2) * ξ x * ρ x ^ (-2 : ℝ)
    simp only [V, hrp, one_div]
    ring
  refine ⟨hΩ, hρ_pos, hV_pos, hsup, hsub, hharm, hode, fun u hu ↦ ?_⟩
  have hcor := corollary6_halfSpace_cc1 (N := 3) (by omega) (p := 3 / 2) (α := -2) (β := 0)
    (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (contDiff_lastCoord 3 (by omega)).contDiffOn hρ_pos hharm
    (fun x _ ↦ by rw [gradient_lastCoord_eq, real_inner_self_eq_norm_sq, hn]; norm_num) hu
  have hcoeff : (|(3 / 2 : ℝ) - 1 + 0| / (3 / 2)) ^ (3 / 2 : ℝ) = (1 / 3 : ℝ) ^ (3 / 2 : ℝ) := by
    congr 1; norm_num
  have hexp : (3 / 2 : ℝ) - (-2 : ℝ) = 7 / 2 := by norm_num
  have hrem_eq : (-hardyConstantC (3 / 2) * ((3 / 2 : ℝ) - 1 + -2 + 0)) *
        ∫ x in Ω, (inner ℝ (gradient ρ x) (lastBasisVec 3 (by omega)) *
          ‖gradient ρ x‖ ^ ((3 / 2 : ℝ) - 2) / ρ x ^ ((3 / 2 : ℝ) - 1)) *
          ρ x ^ ((-2 : ℝ) - 1) * |u x| ^ (3 / 2 : ℝ) ∂volume =
      ∫ x in Ω, V x * |u x| ^ (3 / 2 : ℝ) * ρ x ^ (-2 : ℝ) ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hxpos : 0 < ρ x := hρ_pos x hx
    rw [gradient_lastCoord_eq, real_inner_self_eq_norm_sq, hn, one_pow, Real.one_rpow, mul_one,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    have hrp : (ρ x ^ (1 / 2 : ℝ))⁻¹ * ρ x ^ ((-2 : ℝ) - 1) =
        ρ x ^ (-3 / 2 : ℝ) * ρ x ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg hxpos.le, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      congr 1; norm_num
    rw [one_div (ρ x ^ (1 / 2 : ℝ))]
    simp only [V]
    calc -hardyConstantC (3 / 2) * (1 / 2 + -2 + 0) *
            ((ρ x ^ (1 / 2 : ℝ))⁻¹ * ρ x ^ ((-2 : ℝ) - 1) * |u x| ^ (3 / 2 : ℝ))
        = (3 / 2 : ℝ) * hardyConstantC (3 / 2) *
            ((ρ x ^ (1 / 2 : ℝ))⁻¹ * ρ x ^ ((-2 : ℝ) - 1)) * |u x| ^ (3 / 2 : ℝ) := by ring
      _ = (3 / 2 : ℝ) * hardyConstantC (3 / 2) *
            (ρ x ^ (-3 / 2 : ℝ) * ρ x ^ (-2 : ℝ)) * |u x| ^ (3 / 2 : ℝ) := by rw [hrp]
      _ = _ := by ring
  rw [hcoeff, hexp, hrem_eq] at hcor
  exact hcor

/-- Joint non-vacuity witness for **Corollary 5** (`\label{cor2}`, both Case (ii) on
`B_1(0) \ {0}` and Case (i) on `B_1(0)`) in `ℝ^3` with `p = 2`, `d = -1`, `α = β = 0`,
`φ(x) = 2 - ‖x‖^2 > 0`, and strictly positive remainder potential
`V(x) = 4 C(2) / (2 - ‖x‖^2) > 0`. -/
theorem witness_corollary4 :
    let Ω₀ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1 \ {0}
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 - ‖x‖ ^ 2
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 4 * hardyConstantC 2 / (2 - ‖x‖ ^ 2)
    (∀ x ∈ Ω₀, 0 < φ x) ∧
    (∀ x ∈ Ω₀, 0 < V x) ∧
    WeakSuperharmonicWeight (𝓡 3) Ω₀ 2 0 0 (fun x ↦ ‖x‖ ^ (-1 : ℝ)) ∧
    WeakRemainderSubsolution (𝓡 3) Ω₀ 2 0 0 (fun x ↦ ‖x‖ ^ (-1 : ℝ)) V φ ∧
    (∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, IsCc1On (𝓡 3) (Metric.ball 0 1) u →
      ENNReal.ofReal (1 / 4 : ℝ) *
          ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ENNReal.ofReal (|u x| ^ (2 : ℝ) / ‖x‖ ^ (2 : ℝ)) ∂volume +
        ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ENNReal.ofReal (V x * |u x| ^ (2 : ℝ)) ∂volume ≤
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ)) ∂volume) := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  set Ω₀ : Set (EuclideanSpace ℝ (Fin 3)) := Ω \ {0}
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 - ‖x‖ ^ 2
  let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 4 * hardyConstantC 2 / (2 - ‖x‖ ^ 2)
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hΩ₀ : IsOpen Ω₀ := hΩ.sdiff isClosed_singleton
  have h0_not : (0 : EuclideanSpace ℝ (Fin 3)) ∉ Ω₀ := fun h ↦ h.2 rfl
  have hφ_pos : ∀ x ∈ Ω₀, 0 < φ x := fun x hx ↦ by
    have hlt : ‖x‖ < 1 := by simpa only [Ω, Metric.mem_ball, dist_zero_right] using hx.1
    change 0 < 2 - ‖x‖ ^ 2
    nlinarith [norm_nonneg x]
  have hV_pos : ∀ x ∈ Ω₀, 0 < V x := fun x hx ↦
    div_pos (mul_pos (by norm_num) (hardyConstantC_pos (by norm_num))) (hφ_pos x hx)
  have hsup : WeakSuperharmonicWeight (𝓡 3) Ω₀ 2 0 0 (fun x ↦ ‖x‖ ^ (-1 : ℝ)) :=
    weakSuperharmonicWeight_norm_rpow hΩ₀ h0_not (p := 2) (α := 0) (β := 0) (d := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnsq_fd : ∀ x : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hc) fun h hh ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hh
    have heq : ‖x + h‖ ^ 2 - ‖x‖ ^ 2 - ((2 : ℝ) • innerSL ℝ x) h = ‖h‖ ^ 2 := by
      rw [norm_add_sq_real, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    rw [heq, Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  have hφ_cd : ContDiff ℝ 1 φ := by
    have hnsq_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun x ↦ (hnsq_fd x).differentiableAt, ?_⟩
      have heq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) =
          fun x ↦ (2 : ℝ) • innerSL ℝ x := funext fun x ↦ (hnsq_fd x).fderiv
      rw [heq]
      exact (continuous_const (y := (2 : ℝ))).smul
        (innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] _).continuous
    exact contDiff_const.sub hnsq_cd
  have hgrad_φ : ∀ x : EuclideanSpace ℝ (Fin 3), gradient φ x = (-2 : ℝ) • x := fun x ↦ by
    have hfd : HasFDerivAt φ ((-2 : ℝ) • innerSL ℝ x) x := by
      have h1 := (hasFDerivAt_const (2 : ℝ) x).sub (hnsq_fd x)
      convert h1 using 1
      ext v
      simp only [sub_apply, zero_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    rw [gradient, hfd.fderiv]
    apply ext_inner_right ℝ; intro v
    rw [InnerProductSpace.toDual_symm_apply]
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  have hXφ_eq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖gradient φ x‖ ^ ((2 : ℝ) - 2) • gradient φ x) = fun x ↦ (-2 : ℝ) • x := by
    ext x; rw [hgrad_φ, sub_self, Real.rpow_zero, one_smul]
  have hΔ_φ : ∀ x : EuclideanSpace ℝ (Fin 3), pLaplaceBeltrami (𝓡 3) 2 φ x = -6 := fun x ↦ by
    have hfield : pGradientField (𝓡 3) 2 φ =
        fun y : EuclideanSpace ℝ (Fin 3) ↦ ((-2 : ℝ) • y : TangentSpace (𝓡 3) y) := by
      ext y; rw [pGradientField_euclidean_eq, hgrad_φ, sub_self, Real.rpow_zero, one_smul]
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (-2 : ℝ) • y)
        ((-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      (hasFDerivAt_id x).const_smul (-2 : ℝ)
    rw [pLaplaceBeltrami_apply, hfield,
      divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin 3)) hfd.differentiableAt,
      hfd.fderiv, ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul,
      ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin]
    norm_num
  have hode : WeakRemainderSubsolution (𝓡 3) Ω₀ 2 0 0 (fun x ↦ ‖x‖ ^ (-1 : ℝ)) V φ := by
    refine weakRemainderSubsolution_norm_rpow_of_pde hΩ₀ h0_not (p := 2) (α := 0) (β := 0) (d := -1)
      (by norm_num) hφ_cd.contDiffOn hφ_pos
      (by rw [hXφ_eq]; exact (contDiff_id.const_smul (-2 : ℝ)).contDiffOn)
      (fun x hx ↦ continuousAt_const.div (hφ_cd.continuous.continuousAt) (hφ_pos x hx).ne')
      fun x hx ↦ ?_
    have hCne : hardyConstantC 2 ≠ 0 := hardyConstantC_ne_zero (by norm_num)
    have hxne : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx.2).ne'
    have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hxne
    rw [hΔ_φ, hgrad_φ, sub_self, Real.rpow_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h1 : (-1 : ℝ) * (2 - 1 + 0 + 0) / ‖x‖ ^ 2 * 1 * (-2 * ‖x‖ ^ 2) = 2 := by
      field_simp [hxne, hsq]; ring
    have h2 : V x / hardyConstantC 2 * φ x = 4 := by
      have hφne : (2 : ℝ) - ‖x‖ ^ 2 ≠ 0 := (hφ_pos x hx).ne'
      simp only [V, φ]; field_simp [hCne, hφne]
    linarith
  refine ⟨hφ_pos, hV_pos, hsup, hode, fun u hu ↦ ?_⟩
  have hcor := corollary4_euclidean_cc1 (N := 3) (by omega) hΩ (p := 2) (d := -1) (α := 0) (β := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h ↦ by linarith)
    (fun x hx ↦ (hV_pos x hx).le)
    (fun x hx ↦ continuousAt_const.div hφ_cd.continuous.continuousAt (hφ_pos x hx).ne')
    hφ_cd.contDiffOn hφ_pos hode hu
  simpa only [zero_mul, sub_zero, Real.rpow_zero, mul_one,
    show (|(-1 : ℝ) * ((2 : ℝ) - 1 + 0)| / 2) ^ (2 : ℝ) = 1 / 4 by norm_num] using hcor

/-- Joint non-vacuity witness for **Corollary 6** (`\label{cor3}`, both punctured and full unit
ball) in `ℝ^2` with `p = N = 2`, `α = -2`, `β = 0`, `ρ(x) = φ(x) = -log ‖x‖ > 0`, and strictly
positive remainder potential `V(x) = C(2) / (‖x‖^2 (-log ‖x‖)^2) > 0`. -/
theorem witness_corollary5 :
    let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1 \ {0}
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -Real.log ‖x‖
    let V : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ hardyConstantC 2 / (‖x‖ ^ 2 * (-Real.log ‖x‖) ^ 2)
    (∀ x ∈ Ω₀, 0 < ρ x) ∧
    (∀ x ∈ Ω₀, 0 < V x) ∧
    WeakSuperharmonicWeight (𝓡 2) Ω₀ 2 (-2) 0 ρ ∧
    WeakRemainderSubsolution (𝓡 2) Ω₀ 2 (-2) 0 ρ V ρ ∧
    (∀ u : EuclideanSpace ℝ (Fin 2) → ℝ, IsCc1On (𝓡 2) (Metric.ball 0 1) u →
      ENNReal.ofReal (1 / 4 : ℝ) *
          ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ENNReal.ofReal (|u x| ^ (2 : ℝ) / (‖x‖ ^ (2 : ℝ) * |Real.log ‖x‖| ^ (4 : ℝ))) ∂volume +
        ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ENNReal.ofReal (V x * |u x| ^ (2 : ℝ) * |Real.log ‖x‖| ^ (-2 : ℝ)) ∂volume ≤
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ) * |Real.log ‖x‖| ^ (-2 : ℝ)) ∂volume) := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  set Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := Ω \ {0}
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -Real.log ‖x‖
  let V : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ hardyConstantC 2 / (‖x‖ ^ 2 * (-Real.log ‖x‖) ^ 2)
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hΩ₀ : IsOpen Ω₀ := hΩ.sdiff isClosed_singleton
  have hρ_pos : ∀ x ∈ Ω₀, 0 < ρ x := fun x hx ↦
    neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hx.2)
      (by simpa only [Ω, Metric.mem_ball, dist_zero_right] using hx.1))
  have hV_pos : ∀ x ∈ Ω₀, 0 < V x := fun x hx ↦
    div_pos (hardyConstantC_pos (by norm_num))
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hx.2)) (sq_pos_of_pos (hρ_pos x hx)))
  have hsup : WeakSuperharmonicWeight (𝓡 2) Ω₀ 2 (-2) 0 ρ := by
    simpa only [Nat.cast_ofNat] using
      weakSuperharmonicWeight_neg_log_norm (N := 2) hΩ₀ Subset.rfl (α := -2) (β := 0)
        (by norm_num) (by norm_num)
  have hρ_cd : ContDiffOn ℝ 1 ρ Ω₀ := fun x hx ↦ (contDiffAt_neg_log_norm hx.2).contDiffWithinAt
  have hXρ_cd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖gradient ρ x‖ ^ ((2 : ℝ) - 2) • gradient ρ x) Ω₀ := by
    intro x hx
    have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖gradient ρ y‖ ^ ((2 : ℝ) - 2) • gradient ρ y) =ᶠ[𝓝 x]
        fun y : EuclideanSpace ℝ (Fin 2) ↦ -(‖y‖ ^ (-2 : ℝ)) • y :=
      Filter.eventually_of_mem (hΩ₀.mem_nhds hx) fun y hy ↦ by
        dsimp only
        rw [sub_self, Real.rpow_zero, one_smul, gradient_neg_log_norm_eq hy.2]
    have hcd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(‖y‖ ^ (-2 : ℝ)) • y) x :=
      (contDiffAt_norm_rpow_ne_zero (-2 : ℝ) hx.2).neg.smul contDiffAt_id
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  have hV_cont : ∀ x ∈ Ω₀, ContinuousAt V x := fun x hx ↦
    continuousAt_const.div
      ((continuous_norm.continuousAt.pow 2).mul ((contDiffAt_neg_log_norm hx.2).continuousAt.pow 2))
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hx.2)) (sq_pos_of_pos (hρ_pos x hx))).ne'
  have hode : WeakRemainderSubsolution (𝓡 2) Ω₀ 2 (-2) 0 ρ V ρ := by
    have h := weakRemainderSubsolution_neg_log_norm_of_pde (N := 2) (by omega) hΩ₀ Subset.rfl
      (α := -2) (β := 0) hρ_cd hρ_pos (by simpa only [Nat.cast_ofNat] using hXρ_cd) hV_cont
      fun x hx ↦ ?_
    · simpa only [Nat.cast_ofNat] using h
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
      have hlogneg : Real.log ‖x‖ < 0 := Real.log_neg hxpos
        (by simpa only [Ω, Metric.mem_ball, dist_zero_right] using hx.1)
      have hCne : hardyConstantC 2 ≠ 0 := hardyConstantC_ne_zero (by norm_num)
      have hΔ0 : pLaplaceBeltrami (𝓡 2) ((2 : ℕ) : ℝ) ρ x = 0 :=
        pLaplaceBeltrami_neg_log_norm_eq_zero hx.2
      rw [hΔ0, gradient_neg_log_norm_eq hx.2, Nat.cast_ofNat, sub_self, Real.rpow_zero,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_smul, inner_neg_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq,
        show ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ 2 = 1 by
          rw [← Real.rpow_natCast ‖x‖ 2, show (2 : ℕ) = (2 : ℝ) by norm_num,
            ← Real.rpow_add hxpos]; norm_num]
      have h1 : (((2 : ℝ) - 1 + -2 + 0) * 1 / (‖x‖ ^ 2 * Real.log ‖x‖)) * -(1 : ℝ) +
          V x / hardyConstantC 2 * ρ x = 0 := by
        have hnx2 : ‖x‖ ^ 2 ≠ 0 := by positivity
        have hln : Real.log ‖x‖ ≠ 0 := hlogneg.ne
        simp only [V, ρ]
        field_simp [hCne, hnx2, hln]
        ring
      linarith
  refine ⟨hρ_pos, hV_pos, hsup, hode, fun u hu ↦ ?_⟩
  have hcor := corollary5_critical_ball_cc1 (N := 2) (by omega) (α := -2) (β := 0)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx ↦ (hV_pos x hx).le) hV_cont hρ_cd hρ_pos
    (by simpa only [Nat.cast_ofNat] using hode) hu
  simpa only [Nat.cast_ofNat,
    show (|(2 : ℝ) - 1 + 0| / 2) ^ (2 : ℝ) = 1 / 4 by norm_num,
    show (2 : ℝ) - (-2 : ℝ) = 4 by norm_num] using hcor

end Papers.arxiv_2308_10303
