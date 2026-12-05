module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.RealDegree
public import Papers.arxiv_2307_09599.PolarReduction
public import Papers.arxiv_2307_09599.TwoZoneUniqueness

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# First-Order Averaging Theorem for Two-Zone and Radial Crossing Systems

This module proves Theorem 3 (`\label{aver-theo-2}`, `main.tex:170-178`) of Abreu and Martins
(`arXiv:2307.09599`) under standard Lean axioms and specializes it to the $\theta$-reparametrized
discontinuous Liénard radial system:

1. **`first_order_averaging_two_zone_crossing` (`\label{aver-theo-2}`)**:
   using one-dimensional Brouwer degree homotopy invariance
   `Dynamics.brouwerDegree1D_homotopy_invariant` and the solution property
   `Dynamics.mem_image_of_brouwerDegree1D_ne_zero` on the scaled Poincaré displacement map
   $z \mapsto (\rho_2(T; z) - z)/(\varepsilon T)$, together with the second-order Poincaré error
   bound and Gronwall uniqueness from `TwoZoneFlow.lean`.
2. **`IsCrossingRadialSol` and `first_order_averaging_crossing_periodic_radial`**:
   existence and local uniqueness of a $2\pi$-periodic crossing radial solution $\rho(\theta)$
   near every simple positive zero $a > 0$ of the averaged function $F_0(r)$.
3. **`exists_crossingRadialSol_of_forall_pos`**:
   simultaneous persistence of $k$ distinct nested $2\pi$-periodic crossing radial solutions
   from $k$ distinct simple positive zeros $0 < a_1 < \dots < a_k$ of $F_0$.

## Main declarations

* `Papers.«arxiv-2307.09599».first_order_averaging_two_zone_crossing`.
* `Papers.«arxiv-2307.09599».IsCrossingRadialSol`,
  `Papers.«arxiv-2307.09599».isCrossingRadialSol_def`,
  `Papers.«arxiv-2307.09599».isCrossingRadialSol_iff`.
* `Papers.«arxiv-2307.09599».first_order_averaging_crossing_periodic_radial`,
  `Papers.«arxiv-2307.09599».exists_crossingRadialSol_of_forall_pos`.

## Source correspondence

* `main.tex`:
  - Theorem 3 (`\label{aver-theo-2}`, `main.tex:170-178`):
    `first_order_averaging_two_zone_crossing`, `IsCrossingRadialSol`,
    `first_order_averaging_crossing_periodic_radial`, `exists_crossingRadialSol_of_forall_pos`.

-/

public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_09599

/-! ### 1. Theorem 3 (`\label{aver-theo-2}`): General Two-Zone Crossing Averaging -/

/-- **Theorem 3 (`\label{aver-theo-2}`, First-order averaging for two-zone crossing systems,
Llibre–Mereu–Novaes 2015, `main.tex:170-178`)**: For a $T$-periodic two-zone system
$\dot{\rho} = G_j(\varepsilon, \theta, \rho) = \varepsilon F_j(\theta, \rho) +
\varepsilon^2 R_j(\varepsilon, \theta, \rho)$ on $[0, \tau] \cup [\tau, T]$ ($0 < \tau < T$), if the
averaged function $F_0(z) = \frac{1}{T}\bigl(\int_0^\tau F_1(\theta, z)\,d\theta +
\int_\tau^T F_2(\theta, z)\,d\theta\bigr)$ has a simple zero $F_0(a) = 0$ with $F_0'(a) \neq 0$,
then for every sufficiently small $\delta > 0$ and all sufficiently small $|\varepsilon| \neq 0$,
there exists a unique $T$-periodic crossing solution $\rho$ remaining in $[a - \delta, a + \delta]$.
-/
theorem first_order_averaging_two_zone_crossing
    {G₁ G₂ : ℝ → ℝ → ℝ → ℝ} {F₁ F₂ dF₁ dF₂ : ℝ → ℝ → ℝ} {R₁ R₂ : ℝ → ℝ → ℝ → ℝ}
    {τ T a δmax εdom : ℝ}
    (hτ : 0 < τ) (hτT : τ < T) (hδmax : 0 < δmax) (hεdom : 0 < εdom)
    (hG₁_eq : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      G₁ ε θ r = ε * F₁ θ r + ε ^ 2 * R₁ ε θ r)
    (hG₂_eq : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      G₂ ε θ r = ε * F₂ θ r + ε ^ 2 * R₂ ε θ r)
    (hG₁_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ G₁ ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hG₂_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ G₂ ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hF₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F₁ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hF₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F₂ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hdF₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dF₁ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hdF₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dF₂ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hF₁_deriv : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo (a - δmax) (a + δmax),
      HasDerivAt (F₁ θ) (dF₁ θ r) r)
    (hF₂_deriv : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo (a - δmax) (a + δmax),
      HasDerivAt (F₂ θ) (dF₂ θ r) r)
    (hR₁_bd_unif : ∃ MR₁ ≥ 0, ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T →
      r ∈ Set.Icc (a - δmax) (a + δmax) → |R₁ ε θ r| ≤ MR₁)
    (hR₂_bd_unif : ∃ MR₂ ≥ 0, ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T →
      r ∈ Set.Icc (a - δmax) (a + δmax) → |R₂ ε θ r| ≤ MR₂)
    (hR₁_lip_unif : ∃ KR₁ ≥ 0, ∀ ε θ, |ε| < εdom → θ ∈ Set.Icc 0 T →
      ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax), ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax),
        |R₁ ε θ r₁ - R₁ ε θ r₂| ≤ KR₁ * |r₁ - r₂|)
    (hR₂_lip_unif : ∃ KR₂ ≥ 0, ∀ ε θ, |ε| < εdom → θ ∈ Set.Icc 0 T →
      ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax), ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax),
        |R₂ ε θ r₁ - R₂ ε θ r₂| ≤ KR₂ * |r₁ - r₂|)
    (hF₀_zero : (1 / T) * ((∫ θ in (0 : ℝ)..τ, F₁ θ a) + (∫ θ in τ..T, F₂ θ a)) = 0)
    (hF₀_deriv_ne : (1 / T) * ((∫ θ in (0 : ℝ)..τ, dF₁ θ a) + (∫ θ in τ..T, dF₂ θ a)) ≠ 0) :
    ∃ δ₀ ∈ Set.Ioo 0 (δmax / 2), ∀ δ ∈ Set.Ioc 0 δ₀, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∃ ρ : ℝ → ℝ, IsTwoZonePeriodicSol G₁ G₂ τ T ε ρ ∧
          |ρ 0 - a| < δ ∧ ∀ θ : ℝ, ρ θ ∈ Set.Ioo (a - δ) (a + δ)) ∧
        (∀ ρ₁ ρ₂ : ℝ → ℝ, IsTwoZonePeriodicSol G₁ G₂ τ T ε ρ₁ →
          IsTwoZonePeriodicSol G₁ G₂ τ T ε ρ₂ →
          (∀ θ : ℝ, ρ₁ θ ∈ Set.Icc (a - δ) (a + δ)) →
          (∀ θ : ℝ, ρ₂ θ ∈ Set.Icc (a - δ) (a + δ)) → ρ₁ = ρ₂) := by
  have hcomp : IsCompact (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨MF₁, hMF₁⟩ := hcomp.exists_bound_of_continuousOn hF₁_cont
  obtain ⟨MF₂, hMF₂⟩ := hcomp.exists_bound_of_continuousOn hF₂_cont
  obtain ⟨Md₁, hMd₁⟩ := hcomp.exists_bound_of_continuousOn hdF₁_cont
  obtain ⟨Md₂, hMd₂⟩ := hcomp.exists_bound_of_continuousOn hdF₂_cont
  obtain ⟨MR₁, hMR₁_nn, hMR₁⟩ := hR₁_bd_unif
  obtain ⟨MR₂, hMR₂_nn, hMR₂⟩ := hR₂_bd_unif
  obtain ⟨KR₁, hKR₁_nn, hKR₁⟩ := hR₁_lip_unif
  obtain ⟨KR₂, hKR₂_nn, hKR₂⟩ := hR₂_lip_unif
  let MF := max (max MF₁ MF₂) 0
  let MdF := max (max Md₁ Md₂) 0
  let MR := max MR₁ MR₂
  let KR := max KR₁ KR₂
  have hF₁_bd : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax), |F₁ θ r| ≤ MF := by
    intro θ hθ r hr
    have h := hMF₁ (θ, r) ⟨hθ, hr⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hF₂_bd : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax), |F₂ θ r| ≤ MF := by
    intro θ hθ r hr
    have h := hMF₂ (θ, r) ⟨hθ, hr⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hdF₁_bd : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax), |dF₁ θ r| ≤ MdF := by
    intro θ hθ r hr
    have h := hMd₁ (θ, r) ⟨hθ, hr⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hdF₂_bd : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax), |dF₂ θ r| ≤ MdF := by
    intro θ hθ r hr
    have h := hMd₂ (θ, r) ⟨hθ, hr⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hMdF_nn : 0 ≤ MdF := le_max_right _ _
  have hlip_of_deriv : ∀ (F dF : ℝ → ℝ),
      ContinuousOn F (Set.Icc (a - δmax) (a + δmax)) →
      ContinuousOn dF (Set.Icc (a - δmax) (a + δmax)) →
      (∀ r ∈ Set.Ioo (a - δmax) (a + δmax), HasDerivAt F (dF r) r) →
      (∀ r ∈ Set.Icc (a - δmax) (a + δmax), |dF r| ≤ MdF) →
      ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax), ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax),
        |F r₁ - F r₂| ≤ MdF * |r₁ - r₂| := by
    intro F dF hFc hdFc hFd hdbd
    have hle_bd : ∀ {x y : ℝ}, x ∈ Set.Icc (a - δmax) (a + δmax) →
        y ∈ Set.Icc (a - δmax) (a + δmax) → x ≤ y → |F y - F x| ≤ MdF * |y - x| := by
      intro x y hx hy hxy
      have hint : IntervalIntegrable dF volume x y :=
        (hdFc.mono (Set.Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy
      have hftc : F y - F x = ∫ r in x..y, dF r :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
          (hFc.mono (Set.Icc_subset_Icc hx.1 hy.2))
          (fun (r : ℝ) (hr : r ∈ Set.Ioo x y) ↦ by
            obtain ⟨hr1, hr2⟩ := hr
            exact hFd r ⟨hx.1.trans_lt hr1, lt_of_lt_of_le hr2 hy.2⟩) hint).symm
      rw [hftc, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := MdF) fun r hr ↦ ?_).trans_eq
        rfl
      rw [Real.norm_eq_abs]
      exact hdbd r
        (Set.Icc_subset_Icc hx.1 hy.2 (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hxy ▸ hr)))
    intro r₁ hr₁ r₂ hr₂
    rcases le_total r₂ r₁ with hle | hle
    · exact hle_bd hr₂ hr₁ hle
    · rw [abs_sub_comm, abs_sub_comm r₁ r₂]
      exact hle_bd hr₁ hr₂ hle
  have hF₁_lip : ∀ θ ∈ Set.Icc 0 T, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |F₁ θ r₁ - F₁ θ r₂| ≤ MdF * |r₁ - r₂| :=
    fun θ hθ ↦ hlip_of_deriv (F₁ θ) (dF₁ θ)
      (hF₁_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨hθ, hr⟩)
      (hdF₁_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨hθ, hr⟩)
      (hF₁_deriv θ hθ) (hdF₁_bd θ hθ)
  have hF₂_lip : ∀ θ ∈ Set.Icc 0 T, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |F₂ θ r₁ - F₂ θ r₂| ≤ MdF * |r₁ - r₂| :=
    fun θ hθ ↦ hlip_of_deriv (F₂ θ) (dF₂ θ)
      (hF₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨hθ, hr⟩)
      (hdF₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨hθ, hr⟩)
      (hF₂_deriv θ hθ) (hdF₂_bd θ hθ)
  have hT : 0 < T := hτ.trans hτT
  have hMF_nn : 0 ≤ MF := le_max_right _ _
  have hMR_nn : 0 ≤ MR := le_trans hMR₁_nn (le_max_left _ _)
  have hKR_nn : 0 ≤ KR := le_trans hKR₁_nn (le_max_left _ _)
  have hR₁_bd : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      |R₁ ε θ r| ≤ MR := fun ε θ r hε hθ hr ↦ (hMR₁ ε θ r hε hθ hr).trans (le_max_left _ _)
  have hR₂_bd : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      |R₂ ε θ r| ≤ MR := fun ε θ r hε hθ hr ↦ (hMR₂ ε θ r hε hθ hr).trans (le_max_right _ _)
  have hR₁_lip : ∀ ε θ, |ε| < εdom → θ ∈ Set.Icc 0 T → ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |R₁ ε θ r₁ - R₁ ε θ r₂| ≤ KR * |r₁ - r₂| :=
    fun ε θ hε hθ r₁ hr₁ r₂ hr₂ ↦
      (hKR₁ ε θ hε hθ r₁ hr₁ r₂ hr₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hR₂_lip : ∀ ε θ, |ε| < εdom → θ ∈ Set.Icc 0 T → ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |R₂ ε θ r₁ - R₂ ε θ r₂| ≤ KR * |r₁ - r₂| :=
    fun ε θ hε hθ r₁ hr₁ r₂ hr₂ ↦
      (hKR₂ ε θ hε hθ r₁ hr₁ r₂ hr₂).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  let F₀ : ℝ → ℝ := fun z ↦ (1 / T) * ((∫ θ in (0 : ℝ)..τ, F₁ θ z) + (∫ θ in τ..T, F₂ θ z))
  let CG : ℝ := MF + εdom * MR
  let KG : ℝ := MdF + εdom * KR
  have hCG_nn : 0 ≤ CG := by positivity
  have hKG_nn : 0 ≤ KG := by positivity
  have hG₁_norm : ∀ {ε θ r}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      r ∈ Set.Icc (a - δmax) (a + δmax) → |G₁ ε θ r| ≤ |ε| * CG :=
    fun hε hθ hr ↦ twoZone_G_norm_le hεdom hG₁_eq hF₁_bd hR₁_bd hε hθ hr
  have hG₂_norm : ∀ {ε θ r}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      r ∈ Set.Icc (a - δmax) (a + δmax) → |G₂ ε θ r| ≤ |ε| * CG :=
    fun hε hθ hr ↦ twoZone_G_norm_le hεdom hG₂_eq hF₂_bd hR₂_bd hε hθ hr
  have hG₁_lip : ∀ {ε θ}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG)) (G₁ ε θ) (Set.Icc (a - δmax) (a + δmax)) :=
    fun hε hθ ↦ twoZone_G_lip hεdom hMdF_nn hKR_nn hG₁_eq hF₁_lip hR₁_lip hε hθ
  have hG₂_lip : ∀ {ε θ}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG)) (G₂ ε θ) (Set.Icc (a - δmax) (a + δmax)) :=
    fun hε hθ ↦ twoZone_G_lip hεdom hMdF_nn hKR_nn hG₂_eq hF₂_lip hR₂_lip hε hθ
  have hF₀_deriv : HasDerivAt F₀
      ((1 / T) * ((∫ θ in (0 : ℝ)..τ, dF₁ θ a) + (∫ θ in τ..T, dF₂ θ a))) a :=
    hasDerivAt_twoZoneAvg hτ hτT hδmax hF₁_cont hF₂_cont hdF₁_cont hdF₂_cont
      hF₁_deriv hF₂_deriv hdF₁_bd hdF₂_bd
  obtain ⟨δu, hδu_mem, εu, hεu_pos, huniq⟩ := unique_twoZone_periodic_sol
    hτ hτT hδmax hεdom hMdF_nn hKR_nn hMdF_nn hG₁_eq hG₂_eq hG₁_cont hG₂_cont
    hdF₁_cont hdF₂_cont hF₁_deriv hF₂_deriv hF₁_lip hF₂_lip hR₁_lip hR₂_lip
    hdF₁_bd hdF₂_bd hF₀_deriv_ne
  refine ⟨δu, hδu_mem, fun δ hδ ↦ ?_⟩
  have hδ_lt_half : δ < δmax / 2 := hδ.2.trans_lt hδu_mem.2
  have hF₀_lip : LipschitzOnWith (Real.toNNReal MdF) F₀
      (Set.Icc (a - δmax) (a + δmax)) := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hMdF_nn]
    have hi1 : IntervalIntegrable (fun θ ↦ F₁ θ z₁) volume 0 τ :=
      (hF₁_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (θ : ℝ) (hθ : θ ∈ Set.Icc 0 τ) ↦
          ⟨⟨hθ.1, hθ.2.trans hτT.le⟩, hz₁⟩).intervalIntegrable_of_Icc hτ.le
    have hi2 : IntervalIntegrable (fun θ ↦ F₁ θ z₂) volume 0 τ :=
      (hF₁_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (θ : ℝ) (hθ : θ ∈ Set.Icc 0 τ) ↦
          ⟨⟨hθ.1, hθ.2.trans hτT.le⟩, hz₂⟩).intervalIntegrable_of_Icc hτ.le
    have hj1 : IntervalIntegrable (fun θ ↦ F₂ θ z₁) volume τ T :=
      (hF₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (θ : ℝ) (hθ : θ ∈ Set.Icc τ T) ↦
          ⟨⟨hτ.le.trans hθ.1, hθ.2⟩, hz₁⟩).intervalIntegrable_of_Icc hτT.le
    have hj2 : IntervalIntegrable (fun θ ↦ F₂ θ z₂) volume τ T :=
      (hF₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (θ : ℝ) (hθ : θ ∈ Set.Icc τ T) ↦
          ⟨⟨hτ.le.trans hθ.1, hθ.2⟩, hz₂⟩).intervalIntegrable_of_Icc hτT.le
    have hb1 : ‖∫ θ in (0 : ℝ)..τ, (F₁ θ z₁ - F₁ θ z₂)‖ ≤
        (MdF * |z₁ - z₂|) * |τ - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
        rw [Set.uIoc_of_le hτ.le] at hθ; rw [Real.norm_eq_abs]
        exact hF₁_lip θ ⟨hθ.1.le, hθ.2.trans hτT.le⟩ z₁ hz₁ z₂ hz₂
    have hb2 : ‖∫ θ in τ..T, (F₂ θ z₁ - F₂ θ z₂)‖ ≤
        (MdF * |z₁ - z₂|) * |T - τ| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
        rw [Set.uIoc_of_le hτT.le] at hθ; rw [Real.norm_eq_abs]
        exact hF₂_lip θ ⟨hτ.le.trans hθ.1.le, hθ.2⟩ z₁ hz₁ z₂ hz₂
    dsimp only [F₀]
    rw [← mul_sub, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hT.le)]
    have hsum : (∫ θ in (0 : ℝ)..τ, F₁ θ z₁) + (∫ θ in τ..T, F₂ θ z₁) -
        ((∫ θ in (0 : ℝ)..τ, F₁ θ z₂) + (∫ θ in τ..T, F₂ θ z₂)) =
        (∫ θ in (0 : ℝ)..τ, (F₁ θ z₁ - F₁ θ z₂)) +
          (∫ θ in τ..T, (F₂ θ z₁ - F₂ θ z₂)) := by
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_sub hj1 hj2]; ring
    rw [hsum]
    have htri := abs_add_le (∫ θ in (0 : ℝ)..τ, (F₁ θ z₁ - F₁ θ z₂))
      (∫ θ in τ..T, (F₂ θ z₁ - F₂ θ z₂))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ.le] at hb1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτT.le)] at hb2
    have hTne : T ≠ 0 := hT.ne'
    have h1T : 0 ≤ 1 / T := one_div_nonneg.mpr hT.le
    calc
      (1 / T) * |(∫ θ in (0 : ℝ)..τ, (F₁ θ z₁ - F₁ θ z₂)) +
          (∫ θ in τ..T, (F₂ θ z₁ - F₂ θ z₂))|
        ≤ (1 / T) * (MdF * |z₁ - z₂| * τ + MdF * |z₁ - z₂| * (T - τ)) := by
          gcongr; linarith
      _ = MdF * |z₁ - z₂| := by field_simp [hTne]; ring
  have hnhds : Set.Ioo (a - δmax) (a + δmax) ∈ nhds a :=
    Ioo_mem_nhds (by linarith [hδmax]) (by linarith [hδmax])
  have hF₀_a : F₀ a = 0 := hF₀_zero
  obtain ⟨r₀, hr₀_pos, hcl_sub, _, huniq₀, _⟩ :=
    Dynamics.exists_Ioo_subset_and_brouwerDegree_ne_zero_of_hasDerivAt
      hnhds (hF₀_lip.continuousOn.mono Set.Ioo_subset_Icc_self)
      hF₀_a hF₀_deriv hF₀_deriv_ne
  rw [closure_Ioo (by linarith)] at hcl_sub huniq₀
  let r := min r₀ (δ / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (half_pos hδ.1)
  have hr_r₀ : r ≤ r₀ := min_le_left _ _
  have hr_half : r ≤ δ / 2 := min_le_right _ _
  have hr_dmax : r < δmax / 2 := by linarith
  have hIcc_r_sub : Set.Icc (a - r) (a + r) ⊆ Set.Icc (a - δmax) (a + δmax) :=
    fun z hz ↦ ⟨by linarith [hz.1, hδmax], by linarith [hz.2, hδmax]⟩
  have hdeg₀ : Dynamics.brouwerDegree1D F₀ (Set.Ioo (a - r) (a + r)) 0 ≠ 0 :=
    Dynamics.brouwerDegree_Ioo_ne_zero_of_hasDerivAt ⟨by linarith, by linarith⟩
      (hF₀_lip.continuousOn.mono hIcc_r_sub) hF₀_a
      (fun z hz ↦ huniq₀ z ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)
      hF₀_deriv hF₀_deriv_ne
  let m₀ := min |F₀ (a - r)| |F₀ (a + r)|
  have hm₀_pos : 0 < m₀ := lt_min
    (abs_pos.mpr (huniq₀ (a - r) ⟨⟨by linarith, by linarith⟩, by simp [hr_pos.ne']⟩))
    (abs_pos.mpr (huniq₀ (a + r) ⟨⟨by linarith, by linarith⟩, by simp [hr_pos.ne']⟩))
  let Cerr := 2 * MdF * CG * T + MR
  have hCerr_nn : 0 ≤ Cerr := by positivity
  let ε₀ := min (min εu εdom) (min (δmax / (4 * (CG * T + 1)))
    (min (m₀ / (2 * (Cerr + 1))) (δ / (4 * (CG * T + 1)))))
  refine ⟨ε₀, lt_min (lt_min hεu_pos hεdom)
    (lt_min (by positivity)
      (lt_min (by positivity)
        (by have := hδ.1; positivity))),
    fun ε hε_ne hε ↦ ?_⟩
  have hε_u : |ε| < εu := (lt_of_lt_of_le hε (min_le_left _ _)).trans_le (min_le_left _ _)
  have hε_dom : |ε| < εdom := (lt_of_lt_of_le hε (min_le_left _ _)).trans_le (min_le_right _ _)
  have hε_step : |ε| * CG * T ≤ δmax / 4 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (CG * T + 1))).mp
      ((lt_of_lt_of_le hε (min_le_right _ _)).trans_le (min_le_left _ _))
    nlinarith [abs_nonneg ε]
  have hε_err : Cerr * |ε| < m₀ / 2 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Cerr + 1))).mp
      (((lt_of_lt_of_le hε (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
        (min_le_left _ _))
    nlinarith [abs_nonneg ε]
  have hε_box : 2 * (|ε| * CG * T) < δ / 2 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (CG * T + 1))).mp
      (((lt_of_lt_of_le hε (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
        (min_le_right _ _))
    nlinarith [abs_nonneg ε]
  let SolProp : ℝ → Prop := fun z ↦ ∃ (ρ₁ ρ₂ : ℝ → ℝ), ρ₁ 0 = z ∧
    ContinuousOn ρ₁ (Set.Icc 0 τ) ∧
    (∀ θ ∈ Set.Ioo 0 τ, HasDerivAt ρ₁ (G₁ ε θ (ρ₁ θ)) θ) ∧
    (∀ θ ∈ Set.Icc 0 τ, |ρ₁ θ - z| ≤ |ε| * CG * T) ∧ ρ₂ τ = ρ₁ τ ∧
    ContinuousOn ρ₂ (Set.Icc τ T) ∧
    (∀ θ ∈ Set.Ioo τ T, HasDerivAt ρ₂ (G₂ ε θ (ρ₂ θ)) θ) ∧
    (∀ θ ∈ Set.Icc τ T, |ρ₂ θ - ρ₁ τ| ≤ |ε| * CG * T)
  have hSol : ∀ z ∈ Set.Icc (a - r) (a + r), SolProp z := fun z hz ↦
    exists_twoZone_of_init hτ hτT hδmax hCG_nn hKG_nn hG₁_cont hG₂_cont hG₁_norm hG₂_norm
      hG₁_lip hG₂_lip hε_dom ⟨by linarith [hz.1], by linarith [hz.2]⟩ hε_step
  classical
  let Pend : ℝ → ℝ := fun z ↦
    if hz : SolProp z then (Classical.choose (Classical.choose_spec hz)) T else z
  let Pε : ℝ → ℝ := fun z ↦ (Pend z - z) / (ε * T)
  have hP_cont : ContinuousOn Pε (Set.Icc (a - r) (a + r)) := by
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ continuousOn_id) _
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (Real.exp (2 * (|ε| * KG * T))))
      fun z₁ hz₁ z₂ hz₂ ↦ ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (Real.exp_nonneg _)]
    simp only [Pend, hSol z₁ hz₁, hSol z₂ hz₂, ↓reduceDIte]
    have hs1 := Classical.choose_spec (Classical.choose_spec (hSol z₁ hz₁))
    have hs2 := Classical.choose_spec (Classical.choose_spec (hSol z₂ hz₂))
    refine (twoZone_init_lip hτ hτT hKG_nn hG₁_cont hG₂_cont hG₁_lip hG₂_lip
      hε_dom hs1.1 hs2.1 hs1.2.1 hs2.2.1 hs1.2.2.1 hs2.2.2.1
      (fun θ hθ ↦ ⟨by linarith [hz₁.1, (abs_le.mp (hs1.2.2.2.1 θ hθ)).1, hε_step, hδmax],
        by linarith [hz₁.2, (abs_le.mp (hs1.2.2.2.1 θ hθ)).2, hε_step, hδmax]⟩)
      (fun θ hθ ↦ ⟨by linarith [hz₂.1, (abs_le.mp (hs2.2.2.2.1 θ hθ)).1, hε_step, hδmax],
        by linarith [hz₂.2, (abs_le.mp (hs2.2.2.2.1 θ hθ)).2, hε_step, hδmax]⟩)
      hs1.2.2.2.2.1 hs2.2.2.2.2.1 hs1.2.2.2.2.2.1 hs2.2.2.2.2.2.1
      hs1.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.1
      (fun θ hθ ↦ ⟨by linarith [hz₁.1, (abs_le.mp (hs1.2.2.2.1 τ ⟨hτ.le, le_rfl⟩)).1,
        (abs_le.mp (hs1.2.2.2.2.2.2.2 θ hθ)).1, hε_step], by linarith [hz₁.2,
        (abs_le.mp (hs1.2.2.2.1 τ ⟨hτ.le, le_rfl⟩)).2,
        (abs_le.mp (hs1.2.2.2.2.2.2.2 θ hθ)).2, hε_step]⟩)
      (fun θ hθ ↦ ⟨by linarith [hz₂.1, (abs_le.mp (hs2.2.2.2.1 τ ⟨hτ.le, le_rfl⟩)).1,
        (abs_le.mp (hs2.2.2.2.2.2.2.2 θ hθ)).1, hε_step], by linarith [hz₂.2,
        (abs_le.mp (hs2.2.2.2.1 τ ⟨hτ.le, le_rfl⟩)).2,
        (abs_le.mp (hs2.2.2.2.2.2.2.2 θ hθ)).2, hε_step]⟩)
      ).2 T ⟨hτT.le, le_rfl⟩
  have hP_err : ∀ z ∈ Set.Icc (a - r) (a + r), |Pε z - F₀ z| < m₀ := by
    intro z hz
    have hsp := Classical.choose_spec (Classical.choose_spec (hSol z hz))
    have hbd := poincare_error_bound hτ hτT hδmax hMdF_nn hCG_nn
      hG₁_eq hG₂_eq hG₁_cont hG₂_cont hF₁_cont hF₂_cont hR₁_bd hR₂_bd hF₁_lip hF₂_lip
      hε_dom ⟨by linarith [hz.1], by linarith [hz.2]⟩ hε_step
      hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
      hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2
    have hεT_pos : 0 < |ε| * T := mul_pos hε_ne hT
    have heq : Pε z - F₀ z = ((Pend z - z) - ε * T * F₀ z) / (ε * T) := by
      dsimp only [Pε]; field_simp [abs_pos.mp hε_ne, hT.ne']
    rw [heq, abs_div, abs_mul, abs_of_pos hT]
    have hPend_eq : Pend z = (Classical.choose (Classical.choose_spec (hSol z hz))) T := by
      simp only [Pend, hSol z hz, ↓reduceDIte]
    rw [hPend_eq]
    have hdiv_le : |(Classical.choose (Classical.choose_spec (hSol z hz))) T - z -
        ε * T * F₀ z| / (|ε| * T) ≤ Cerr * |ε| := by
      rw [div_le_iff₀ hεT_pos]
      calc
        |(Classical.choose (Classical.choose_spec (hSol z hz))) T - z - ε * T * F₀ z|
          ≤ T * Cerr * ε ^ 2 := hbd
        _ = Cerr * |ε| * (|ε| * T) := by rw [← sq_abs, sq]; ring
    linarith
  let V := Set.Ioo (a - r) (a + r)
  have hclV : closure V = Set.Icc (a - r) (a + r) := closure_Ioo (by linarith)
  let H : ℝ → ℝ → ℝ := fun t z ↦ (1 - t) * F₀ z + t * Pε z
  have hH_cont : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure V) := by
    rw [hclV]
    exact ((continuousOn_const.sub continuousOn_fst).mul
      ((hF₀_lip.continuousOn.mono hIcc_r_sub).comp continuousOn_snd
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 1 ×ˢ Set.Icc (a - r) (a + r)) ↦ hp.2)).add
      (continuousOn_fst.mul (hP_cont.comp continuousOn_snd
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 1 ×ˢ Set.Icc (a - r) (a + r)) ↦ hp.2))
  have hdegP : Dynamics.brouwerDegree1D Pε V 0 ≠ 0 := by
    have hhom := Dynamics.brouwerDegree1D_homotopy_invariant (y := fun _ : ℝ ↦ (0 : ℝ))
      isOpen_Ioo (Metric.isBounded_Ioo _ _)
      hH_cont continuousOn_const (fun t ht ⟨z, hz_fr, hHz⟩ ↦ ?_) ⟨zero_le_one, le_rfl⟩
    · have hH1 : H 1 = Pε := by funext z; simp [H]
      have hH0 : H 0 = F₀ := by funext z; simp [H]
      rw [hH1, hH0] at hhom; exact hhom ▸ hdeg₀
    · rw [frontier_Ioo (by linarith)] at hz_fr
      have hz_cl : z ∈ Set.Icc (a - r) (a + r) := by
        rcases hz_fr with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      have hm_le : m₀ ≤ |F₀ z| := by
        rcases hz_fr with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
      have hdiff : |H t z - F₀ z| ≤ |Pε z - F₀ z| := by
        have hrew : H t z - F₀ z = t * (Pε z - F₀ z) := by dsimp [H]; ring
        rw [hrew, abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2
      have hne0 : H t z ≠ 0 := by
        intro h0; rw [h0, zero_sub, abs_neg] at hdiff; linarith [hP_err z hz_cl]
      exact hne0 hHz
  obtain ⟨z, hzV, hPz⟩ := Dynamics.mem_image_of_brouwerDegree1D_ne_zero
    (Metric.isBounded_Ioo _ _) (by rw [hclV]; exact hP_cont) hdegP
  have hPend_fix : Pend z = z := by
    have hdiv : (Pend z - z) / (ε * T) = 0 := hPz
    have hmul : ε * T ≠ 0 := mul_ne_zero (abs_pos.mp hε_ne) hT.ne'
    linarith [(div_eq_zero_iff.mp hdiv).resolve_right hmul]
  have hz_Icc : z ∈ Set.Icc (a - r) (a + r) := ⟨hzV.1.le, hzV.2.le⟩
  have hsp := Classical.choose_spec (Classical.choose_spec (hSol z hz_Icc))
  have hPend_eq : Pend z = (Classical.choose (Classical.choose_spec (hSol z hz_Icc))) T := by
    simp only [Pend, hSol z hz_Icc, ↓reduceDIte]
  obtain ⟨ρ, hρ_sol, hρ_0, hρ_bd⟩ := build_periodic_of_fixed hτ hτT hCG_nn
    hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
    hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2 (hPend_eq.symm.trans hPend_fix)
  refine ⟨⟨ρ, hρ_sol, ?_, fun θ ↦ ?_⟩, fun ρ₁ ρ₂ hs₁ hs₂ hm₁ hm₂ ↦
    huniq ε hε_ne hε_u ρ₁ ρ₂ hs₁ hs₂ (fun θ ↦ ⟨by linarith [(hm₁ θ).1, hδ.2],
      by linarith [(hm₁ θ).2, hδ.2]⟩) (fun θ ↦ ⟨by linarith [(hm₂ θ).1, hδ.2],
      by linarith [(hm₂ θ).2, hδ.2]⟩)⟩
  · rw [hρ_0, abs_lt]; exact ⟨by linarith [hzV.1], by linarith [hzV.2]⟩
  · have h1 := abs_le.mp (hρ_bd θ)
    exact ⟨by linarith [hzV.1, h1.1], by linarith [hzV.2, h1.2]⟩

/-! ### 2. Crossing Radial Periodic Solutions for the Liénard System -/

/-- A continuous $2\pi$-periodic function $\rho : \mathbb{R} \to \mathbb{R}$ is a crossing radial
solution of the $\theta$-reparametrized Liénard system when $\frac{d\rho}{d\theta} =
\mathrm{thetaReparamRHS}(f, g, \varepsilon, \rho(\theta), \theta)$ holds on both $(0, \pi)$ and
$(\pi, 2\pi)$. -/
@[expose] def IsCrossingRadialSol (f g : ℝ[X]) (ε : ℝ) (ρ : ℝ → ℝ) : Prop :=
  Continuous ρ ∧
    (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt ρ (thetaReparamRHS f g ε (ρ θ) θ) θ) ∧
    (∀ θ ∈ Set.Ioo Real.pi (2 * Real.pi), HasDerivAt ρ (thetaReparamRHS f g ε (ρ θ) θ) θ) ∧
    (∀ θ : ℝ, ρ (θ + 2 * Real.pi) = ρ θ)

theorem isCrossingRadialSol_def (f g : ℝ[X]) (ε : ℝ) (ρ : ℝ → ℝ) :
    IsCrossingRadialSol f g ε ρ =
      (Continuous ρ ∧
        (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt ρ (thetaReparamRHS f g ε (ρ θ) θ) θ) ∧
        (∀ θ ∈ Set.Ioo Real.pi (2 * Real.pi), HasDerivAt ρ (thetaReparamRHS f g ε (ρ θ) θ) θ) ∧
        (∀ θ : ℝ, ρ (θ + 2 * Real.pi) = ρ θ)) := rfl

@[simp]
theorem isCrossingRadialSol_iff {f g : ℝ[X]} {ε : ℝ} {ρ : ℝ → ℝ} :
    IsCrossingRadialSol f g ε ρ ↔
      Continuous ρ ∧
        (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt ρ (thetaReparamRHS f g ε (ρ θ) θ) θ) ∧
        (∀ θ ∈ Set.Ioo Real.pi (2 * Real.pi), HasDerivAt ρ (thetaReparamRHS f g ε (ρ θ) θ) θ) ∧
        (∀ θ : ℝ, ρ (θ + 2 * Real.pi) = ρ θ) := Iff.rfl

/-- **Radial specialization of Theorem 3 (`\label{aver-theo-2}`)**: At every simple positive zero
$a > 0$ of $F_0$ (`averagedFunc f g a = 0` with `HasDerivAt (averagedFunc f g) f' a` and
`f' ≠ 0`), for every sufficiently small $\delta > 0$ and all sufficiently small
$|\varepsilon| \neq 0$, there exists a unique $2\pi$-periodic crossing radial solution $\rho$ of
$\frac{dr}{d\theta} = \mathrm{thetaReparamRHS}(f, g, \varepsilon, r, \theta)$ remaining in
$(a - \delta, a + \delta)$. -/
theorem first_order_averaging_crossing_periodic_radial {f g : ℝ[X]} {a f' : ℝ}
    (ha_pos : 0 < a) (hfa : averagedFunc f g a = 0)
    (hd : HasDerivAt (averagedFunc f g) f' a) (hf' : f' ≠ 0) :
    ∃ δ₀ ∈ Set.Ioo 0 (a / 2), ∀ δ ∈ Set.Ioc 0 δ₀, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∃ ρ : ℝ → ℝ, IsCrossingRadialSol f g ε ρ ∧
          |ρ 0 - a| < δ ∧ ∀ θ : ℝ, ρ θ ∈ Set.Ioo (a - δ) (a + δ)) ∧
        (∀ ρ₁ ρ₂ : ℝ → ℝ, IsCrossingRadialSol f g ε ρ₁ →
          IsCrossingRadialSol f g ε ρ₂ →
          (∀ θ : ℝ, ρ₁ θ ∈ Set.Icc (a - δ) (a + δ)) →
          (∀ θ : ℝ, ρ₂ θ ∈ Set.Icc (a - δ) (a + δ)) → ρ₁ = ρ₂) := by
  let δmax := a / 2
  have hδmax : 0 < δmax := half_pos ha_pos
  have hrmin : 0 < a - δmax := by dsimp [δmax]; linarith
  have hrmax : a - δmax < a + δmax := by dsimp [δmax]; linarith
  obtain ⟨εdom, hεdom, hang_all⟩ := exists_angular_strictly_neg_and_den_ne_zero f g hrmin hrmax
  let A₁ : ℝ → ℝ → ℝ := fun r θ ↦
    f.eval (r * Real.cos θ) * (r * Real.sin θ) + g.eval (r * Real.cos θ)
  let A₂ : ℝ → ℝ → ℝ := fun r θ ↦
    f.eval (r * Real.cos θ) * (r * Real.sin θ) - g.eval (r * Real.cos θ)
  let G₁ : ℝ → ℝ → ℝ → ℝ := fun ε θ r ↦
    (-ε * Real.sin θ * A₁ r θ) / (-1 - (ε / r) * Real.cos θ * A₁ r θ)
  let G₂ : ℝ → ℝ → ℝ → ℝ := fun ε θ r ↦
    (-ε * Real.sin θ * A₂ r θ) / (-1 - (ε / r) * Real.cos θ * A₂ r θ)
  let F₁ : ℝ → ℝ → ℝ := fun θ r ↦ Real.sin θ * A₁ r θ
  let F₂ : ℝ → ℝ → ℝ := fun θ r ↦ Real.sin θ * A₂ r θ
  let R₁ : ℝ → ℝ → ℝ → ℝ := fun ε θ r ↦
    -(Real.sin θ * Real.cos θ * (A₁ r θ) ^ 2) / (r + ε * Real.cos θ * A₁ r θ)
  let R₂ : ℝ → ℝ → ℝ → ℝ := fun ε θ r ↦
    -(Real.sin θ * Real.cos θ * (A₂ r θ) ^ 2) / (r + ε * Real.cos θ * A₂ r θ)
  let dA₁ : ℝ → ℝ → ℝ := fun r θ ↦
    (f.derivative.eval (r * Real.cos θ) * Real.cos θ) * (r * Real.sin θ) +
      f.eval (r * Real.cos θ) * Real.sin θ + g.derivative.eval (r * Real.cos θ) * Real.cos θ
  let dA₂ : ℝ → ℝ → ℝ := fun r θ ↦
    (f.derivative.eval (r * Real.cos θ) * Real.cos θ) * (r * Real.sin θ) +
      f.eval (r * Real.cos θ) * Real.sin θ - g.derivative.eval (r * Real.cos θ) * Real.cos θ
  let dF₁ : ℝ → ℝ → ℝ := fun θ r ↦ Real.sin θ * dA₁ r θ
  let dF₂ : ℝ → ℝ → ℝ := fun θ r ↦ Real.sin θ * dA₂ r θ
  have hA₁_cont : Continuous (fun p : ℝ × ℝ ↦ A₁ p.2 p.1) :=
    ((f.continuous.comp (continuous_snd.mul (Real.continuous_cos.comp continuous_fst))).mul
      (continuous_snd.mul (Real.continuous_sin.comp continuous_fst))).add
      (g.continuous.comp (continuous_snd.mul (Real.continuous_cos.comp continuous_fst)))
  have hA₂_cont : Continuous (fun p : ℝ × ℝ ↦ A₂ p.2 p.1) :=
    ((f.continuous.comp (continuous_snd.mul (Real.continuous_cos.comp continuous_fst))).mul
      (continuous_snd.mul (Real.continuous_sin.comp continuous_fst))).sub
      (g.continuous.comp (continuous_snd.mul (Real.continuous_cos.comp continuous_fst)))
  have hdA₁_cont : Continuous (fun p : ℝ × ℝ ↦ dA₁ p.2 p.1) :=
    ((((f.derivative.continuous.comp
      (continuous_snd.mul (Real.continuous_cos.comp continuous_fst))).mul
      (Real.continuous_cos.comp continuous_fst)).mul
      (continuous_snd.mul (Real.continuous_sin.comp continuous_fst))).add
      ((f.continuous.comp (continuous_snd.mul (Real.continuous_cos.comp continuous_fst))).mul
        (Real.continuous_sin.comp continuous_fst))).add
      ((g.derivative.continuous.comp
        (continuous_snd.mul (Real.continuous_cos.comp continuous_fst))).mul
        (Real.continuous_cos.comp continuous_fst))
  have hdA₂_cont : Continuous (fun p : ℝ × ℝ ↦ dA₂ p.2 p.1) :=
    ((((f.derivative.continuous.comp
      (continuous_snd.mul (Real.continuous_cos.comp continuous_fst))).mul
      (Real.continuous_cos.comp continuous_fst)).mul
      (continuous_snd.mul (Real.continuous_sin.comp continuous_fst))).add
      ((f.continuous.comp (continuous_snd.mul (Real.continuous_cos.comp continuous_fst))).mul
        (Real.continuous_sin.comp continuous_fst))).sub
      ((g.derivative.continuous.comp
        (continuous_snd.mul (Real.continuous_cos.comp continuous_fst))).mul
        (Real.continuous_cos.comp continuous_fst))
  have hA₁_deriv : ∀ θ r : ℝ, HasDerivAt (fun x ↦ A₁ x θ) (dA₁ r θ) r := by
    intro θ r
    have h1 : HasDerivAt (fun x ↦ x * Real.cos θ) (1 * Real.cos θ) r :=
      (hasDerivAt_id r).mul_const _
    have h2 : HasDerivAt (fun x ↦ x * Real.sin θ) (1 * Real.sin θ) r :=
      (hasDerivAt_id r).mul_const _
    have hf1 := (f.hasDerivAt (r * Real.cos θ)).comp r h1
    have hg1 := (g.hasDerivAt (r * Real.cos θ)).comp r h1
    convert (hf1.mul h2).add hg1 using 1
    · funext x; dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, A₁]
    · dsimp only [Function.comp_apply, dA₁]; ring
  have hA₂_deriv : ∀ θ r : ℝ, HasDerivAt (fun x ↦ A₂ x θ) (dA₂ r θ) r := by
    intro θ r
    have h1 : HasDerivAt (fun x ↦ x * Real.cos θ) (1 * Real.cos θ) r :=
      (hasDerivAt_id r).mul_const _
    have h2 : HasDerivAt (fun x ↦ x * Real.sin θ) (1 * Real.sin θ) r :=
      (hasDerivAt_id r).mul_const _
    have hf1 := (f.hasDerivAt (r * Real.cos θ)).comp r h1
    have hg1 := (g.hasDerivAt (r * Real.cos θ)).comp r h1
    convert (hf1.mul h2).sub hg1 using 1
    · funext x; dsimp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, A₂]
    · dsimp only [Function.comp_apply, dA₂]; ring
  have hbox : IsCompact (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨MA₁, hMA₁⟩ := hbox.exists_bound_of_continuousOn hA₁_cont.continuousOn
  obtain ⟨MA₂, hMA₂⟩ := hbox.exists_bound_of_continuousOn hA₂_cont.continuousOn
  obtain ⟨MdA₁, hMdA₁⟩ := hbox.exists_bound_of_continuousOn hdA₁_cont.continuousOn
  obtain ⟨MdA₂, hMdA₂⟩ := hbox.exists_bound_of_continuousOn hdA₂_cont.continuousOn
  let MA := max (max MA₁ MA₂) 0
  let MdA := max (max MdA₁ MdA₂) 0
  let ε₁ := min εdom ((a - δmax) / (2 * (MA + 1)))
  have hε₁ : 0 < ε₁ := lt_min hεdom (by positivity)
  have hden1_low : ∀ ε θ r, |ε| < ε₁ → θ ∈ Set.Icc 0 (2 * Real.pi) →
      r ∈ Set.Icc (a - δmax) (a + δmax) → (a - δmax) / 2 ≤ r + ε * Real.cos θ * A₁ r θ := by
    intro ε θ r hε hθ hr
    have hA : |A₁ r θ| ≤ MA := by
      have h := hMA₁ (θ, r) ⟨hθ, hr⟩; rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hε' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (MA + 1))).mp
      ((lt_of_lt_of_le hε (min_le_right _ _)))
    have hprod : |ε * Real.cos θ * A₁ r θ| ≤ (a - δmax) / 2 := by
      rw [abs_mul, abs_mul]
      have h1 : |ε| * |Real.cos θ| * |A₁ r θ| ≤ |ε| * 1 * MA :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
          hA (abs_nonneg _) (by positivity)
      have h2 : |ε| * 1 * MA ≤ |ε| * (MA + 1) := by nlinarith [abs_nonneg ε]
      linarith
    linarith [hr.1, (abs_le.mp hprod).1]
  have hden2_low : ∀ ε θ r, |ε| < ε₁ → θ ∈ Set.Icc 0 (2 * Real.pi) →
      r ∈ Set.Icc (a - δmax) (a + δmax) → (a - δmax) / 2 ≤ r + ε * Real.cos θ * A₂ r θ := by
    intro ε θ r hε hθ hr
    have hA : |A₂ r θ| ≤ MA := by
      have h := hMA₂ (θ, r) ⟨hθ, hr⟩; rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
    have hε' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (MA + 1))).mp
      ((lt_of_lt_of_le hε (min_le_right _ _)))
    have hprod : |ε * Real.cos θ * A₂ r θ| ≤ (a - δmax) / 2 := by
      rw [abs_mul, abs_mul]
      have h1 : |ε| * |Real.cos θ| * |A₂ r θ| ≤ |ε| * 1 * MA :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
          hA (abs_nonneg _) (by positivity)
      have h2 : |ε| * 1 * MA ≤ |ε| * (MA + 1) := by nlinarith [abs_nonneg ε]
      linarith
    linarith [hr.1, (abs_le.mp hprod).1]
  have hG₁_eq : ∀ ε θ r, |ε| < ε₁ → θ ∈ Set.Icc 0 (2 * Real.pi) →
      r ∈ Set.Icc (a - δmax) (a + δmax) → G₁ ε θ r = ε * F₁ θ r + ε ^ 2 * R₁ ε θ r := by
    intro ε θ r hε hθ hr
    have hr_ne : r ≠ 0 := by linarith [hr.1]
    have hd_ne : r + ε * Real.cos θ * A₁ r θ ≠ 0 := by linarith [hden1_low ε θ r hε hθ hr]
    have hang_ne : -1 - (ε / r) * Real.cos θ * A₁ r θ ≠ 0 := by
      intro h0; apply hd_ne
      have hm := congrArg (fun x : ℝ ↦ -r * x) h0
      have hid : -r * (-1 - (ε / r) * Real.cos θ * A₁ r θ) =
          r + ε * Real.cos θ * A₁ r θ := by
        calc
          -r * (-1 - (ε / r) * Real.cos θ * A₁ r θ)
              = r + (r * (ε / r)) * Real.cos θ * A₁ r θ := by ring
          _ = r + ε * Real.cos θ * A₁ r θ := by rw [mul_div_cancel₀ _ hr_ne]
      linarith
    have hd3 : -r - ε * A₁ r θ * Real.cos θ ≠ 0 := by intro h0; apply hd_ne; linarith
    have hd4 : r + ε * A₁ r θ * Real.cos θ ≠ 0 := by intro h0; apply hd_ne; linarith
    dsimp only [G₁, F₁, R₁]
    field_simp [hr_ne, hd_ne, hang_ne, hd3, hd4]; ring
  have hG₂_eq : ∀ ε θ r, |ε| < ε₁ → θ ∈ Set.Icc 0 (2 * Real.pi) →
      r ∈ Set.Icc (a - δmax) (a + δmax) → G₂ ε θ r = ε * F₂ θ r + ε ^ 2 * R₂ ε θ r := by
    intro ε θ r hε hθ hr
    have hr_ne : r ≠ 0 := by linarith [hr.1]
    have hd_ne : r + ε * Real.cos θ * A₂ r θ ≠ 0 := by linarith [hden2_low ε θ r hε hθ hr]
    have hang_ne : -1 - (ε / r) * Real.cos θ * A₂ r θ ≠ 0 := by
      intro h0; apply hd_ne
      have hm := congrArg (fun x : ℝ ↦ -r * x) h0
      have hid : -r * (-1 - (ε / r) * Real.cos θ * A₂ r θ) =
          r + ε * Real.cos θ * A₂ r θ := by
        calc
          -r * (-1 - (ε / r) * Real.cos θ * A₂ r θ)
              = r + (r * (ε / r)) * Real.cos θ * A₂ r θ := by ring
          _ = r + ε * Real.cos θ * A₂ r θ := by rw [mul_div_cancel₀ _ hr_ne]
      linarith
    have hd3 : -r - ε * A₂ r θ * Real.cos θ ≠ 0 := by intro h0; apply hd_ne; linarith
    have hd4 : r + ε * A₂ r θ * Real.cos θ ≠ 0 := by intro h0; apply hd_ne; linarith
    dsimp only [G₂, F₂, R₂]
    field_simp [hr_ne, hd_ne, hang_ne, hd3, hd4]; ring
  have hR₁_cont : ∀ ε, |ε| < ε₁ → ContinuousOn (fun p : ℝ × ℝ ↦ R₁ ε p.1 p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) := by
    intro ε hε
    refine ContinuousOn.div ?_ ?_ fun p hp ↦ by linarith [hden1_low ε p.1 p.2 hε hp.1 hp.2]
    · exact (((Real.continuous_sin.comp continuous_fst).mul
        (Real.continuous_cos.comp continuous_fst)).mul (hA₁_cont.pow 2)).neg.continuousOn
    · exact (continuous_snd.add ((continuous_const.mul
        (Real.continuous_cos.comp continuous_fst)).mul hA₁_cont)).continuousOn
  have hR₂_cont : ∀ ε, |ε| < ε₁ → ContinuousOn (fun p : ℝ × ℝ ↦ R₂ ε p.1 p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) := by
    intro ε hε
    refine ContinuousOn.div ?_ ?_ fun p hp ↦ by linarith [hden2_low ε p.1 p.2 hε hp.1 hp.2]
    · exact (((Real.continuous_sin.comp continuous_fst).mul
        (Real.continuous_cos.comp continuous_fst)).mul (hA₂_cont.pow 2)).neg.continuousOn
    · exact (continuous_snd.add ((continuous_const.mul
        (Real.continuous_cos.comp continuous_fst)).mul hA₂_cont)).continuousOn
  have hG₁_cont : ∀ ε, |ε| < ε₁ → ContinuousOn (fun p : ℝ × ℝ ↦ G₁ ε p.1 p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) := by
    intro ε hε
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ ε * F₁ p.1 p.2)
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
      (continuous_const.mul ((Real.continuous_sin.comp continuous_fst).mul hA₁_cont)).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ ε ^ 2 * R₁ ε p.1 p.2)
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
      ContinuousOn.mul continuousOn_const (hR₁_cont ε hε)
    exact (h1.add h2).congr fun p hp ↦ hG₁_eq ε p.1 p.2 hε hp.1 hp.2
  have hG₂_cont : ∀ ε, |ε| < ε₁ → ContinuousOn (fun p : ℝ × ℝ ↦ G₂ ε p.1 p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) := by
    intro ε hε
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ ε * F₂ p.1 p.2)
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
      (continuous_const.mul ((Real.continuous_sin.comp continuous_fst).mul hA₂_cont)).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ ε ^ 2 * R₂ ε p.1 p.2)
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
      ContinuousOn.mul continuousOn_const (hR₂_cont ε hε)
    exact (h1.add h2).congr fun p hp ↦ hG₂_eq ε p.1 p.2 hε hp.1 hp.2
  have hA₁_lip : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |A₁ r₁ θ - A₁ r₂ θ| ≤ MdA * |r₁ - r₂| := by
    intro θ hθ r₁ hr₁ r₂ hr₂
    have hint : IntervalIntegrable (fun x ↦ dA₁ x θ) volume r₂ r₁ :=
      (hdA₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable r₂ r₁
    have hftc : A₁ r₁ θ - A₁ r₂ θ = ∫ x in r₂..r₁, dA₁ x θ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hA₁_deriv θ x) hint).symm
    rw [hftc, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := MdA) fun x hx ↦ ?_).trans_eq
      rfl
    rw [Real.norm_eq_abs]
    have h := hMdA₁ (θ, x) ⟨hθ, Set.uIcc_subset_Icc hr₂ hr₁ (Set.Ioc_subset_Icc_self hx)⟩
    rw [Real.norm_eq_abs] at h; dsimp only at h
    exact h.trans ((le_max_left MdA₁ MdA₂).trans (le_max_left (max MdA₁ MdA₂) 0))
  have hA₂_lip : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |A₂ r₁ θ - A₂ r₂ θ| ≤ MdA * |r₁ - r₂| := by
    intro θ hθ r₁ hr₁ r₂ hr₂
    have hint : IntervalIntegrable (fun x ↦ dA₂ x θ) volume r₂ r₁ :=
      (hdA₂_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable r₂ r₁
    have hftc : A₂ r₁ θ - A₂ r₂ θ = ∫ x in r₂..r₁, dA₂ x θ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hA₂_deriv θ x) hint).symm
    rw [hftc, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := MdA) fun x hx ↦ ?_).trans_eq
      rfl
    rw [Real.norm_eq_abs]
    have h := hMdA₂ (θ, x) ⟨hθ, Set.uIcc_subset_Icc hr₂ hr₁ (Set.Ioc_subset_Icc_self hx)⟩
    rw [Real.norm_eq_abs] at h; dsimp only at h
    exact h.trans ((le_max_right MdA₁ MdA₂).trans (le_max_left (max MdA₁ MdA₂) 0))
  let dmin := (a - δmax) / 2
  have hdmin : 0 < dmin := half_pos hrmin
  have hR₁_bd : ∃ MR₁ ≥ 0, ∀ ε θ r, |ε| < ε₁ → θ ∈ Set.Icc 0 (2 * Real.pi) →
      r ∈ Set.Icc (a - δmax) (a + δmax) → |R₁ ε θ r| ≤ MR₁ := by
    refine ⟨MA ^ 2 / dmin, by positivity, fun ε θ r hε hθ hr ↦ ?_⟩
    have hA : |A₁ r θ| ≤ MA := by
      have h := hMA₁ (θ, r) ⟨hθ, hr⟩; rw [Real.norm_eq_abs] at h; dsimp only at h
      exact h.trans ((le_max_left MA₁ MA₂).trans (le_max_left (max MA₁ MA₂) 0))
    have hd : dmin ≤ |r + ε * Real.cos θ * A₁ r θ| :=
      (hden1_low ε θ r hε hθ hr).trans (le_abs_self _)
    dsimp only [R₁]
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_pow]
    have hnum : |Real.sin θ| * |Real.cos θ| * |A₁ r θ| ^ 2 ≤ 1 * 1 * MA ^ 2 := by
      have h1 : |Real.sin θ| * |Real.cos θ| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one
      exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) hA 2) (sq_nonneg _) (by norm_num)
    exact (div_le_div₀ (by positivity) (hnum.trans_eq (by ring)) hdmin hd)
  have hR₂_bd : ∃ MR₂ ≥ 0, ∀ ε θ r, |ε| < ε₁ → θ ∈ Set.Icc 0 (2 * Real.pi) →
      r ∈ Set.Icc (a - δmax) (a + δmax) → |R₂ ε θ r| ≤ MR₂ := by
    refine ⟨MA ^ 2 / dmin, by positivity, fun ε θ r hε hθ hr ↦ ?_⟩
    have hA : |A₂ r θ| ≤ MA := by
      have h := hMA₂ (θ, r) ⟨hθ, hr⟩; rw [Real.norm_eq_abs] at h; dsimp only at h
      exact h.trans ((le_max_right MA₁ MA₂).trans (le_max_left (max MA₁ MA₂) 0))
    have hd : dmin ≤ |r + ε * Real.cos θ * A₂ r θ| :=
      (hden2_low ε θ r hε hθ hr).trans (le_abs_self _)
    dsimp only [R₂]
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_pow]
    have hnum : |Real.sin θ| * |Real.cos θ| * |A₂ r θ| ^ 2 ≤ 1 * 1 * MA ^ 2 := by
      have h1 : |Real.sin θ| * |Real.cos θ| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one
      exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) hA 2) (sq_nonneg _) (by norm_num)
    exact (div_le_div₀ (by positivity) (hnum.trans_eq (by ring)) hdmin hd)
  have hR_lip_gen : ∀ (A : ℝ → ℝ → ℝ),
      (∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ r ∈ Set.Icc (a - δmax) (a + δmax), |A r θ| ≤ MA) →
      (∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
        ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |A r₁ θ - A r₂ θ| ≤ MdA * |r₁ - r₂|) →
      (∀ ε θ r, |ε| < ε₁ → θ ∈ Set.Icc 0 (2 * Real.pi) →
        r ∈ Set.Icc (a - δmax) (a + δmax) → dmin ≤ r + ε * Real.cos θ * A r θ) →
      ∃ KR ≥ 0, ∀ ε θ, |ε| < ε₁ → θ ∈ Set.Icc 0 (2 * Real.pi) →
        ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax), ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax),
          |-(Real.sin θ * Real.cos θ * (A r₁ θ) ^ 2) / (r₁ + ε * Real.cos θ * A r₁ θ) -
            -(Real.sin θ * Real.cos θ * (A r₂ θ) ^ 2) / (r₂ + ε * Real.cos θ * A r₂ θ)| ≤
            KR * |r₁ - r₂| := by
    intro A hAb hAl hdl
    refine ⟨(2 * MA * MdA * (a + δmax + ε₁ * MA) + MA ^ 2 * (1 + ε₁ * MdA)) / dmin ^ 2,
      by positivity, fun ε θ hε hθ r₁ hr₁ r₂ hr₂ ↦ ?_⟩
    set D₁ := r₁ + ε * Real.cos θ * A r₁ θ
    set D₂ := r₂ + ε * Real.cos θ * A r₂ θ
    have hD₁ : dmin ≤ D₁ := hdl ε θ r₁ hε hθ hr₁
    have hD₂ : dmin ≤ D₂ := hdl ε θ r₂ hε hθ hr₂
    have hD₁_ne : D₁ ≠ 0 := by linarith
    have hD₂_ne : D₂ ≠ 0 := by linarith
    have hA₁b : |A r₁ θ| ≤ MA := hAb θ hθ r₁ hr₁
    have hA₂b : |A r₂ θ| ≤ MA := hAb θ hθ r₂ hr₂
    have hAd : |A r₁ θ - A r₂ θ| ≤ MdA * |r₁ - r₂| := hAl θ hθ r₁ hr₁ r₂ hr₂
    have hD₂_ub : |D₂| ≤ a + δmax + ε₁ * MA := by
      have h1 : |r₂| ≤ a + δmax := abs_le.mpr ⟨by linarith [hr₂.1], hr₂.2⟩
      have h2 : |ε * Real.cos θ * A r₂ θ| ≤ ε₁ * MA := by
        rw [abs_mul, abs_mul]
        calc
          |ε| * |Real.cos θ| * |A r₂ θ| ≤ ε₁ * 1 * MA :=
            mul_le_mul (mul_le_mul hε.le (Real.abs_cos_le_one θ) (abs_nonneg _) hε₁.le)
              hA₂b (abs_nonneg _) (by positivity)
          _ = ε₁ * MA := by ring
      calc
        |D₂| ≤ |r₂| + |ε * Real.cos θ * A r₂ θ| := abs_add_le _ _
        _ ≤ a + δmax + ε₁ * MA := add_le_add h1 h2
    have hDd : |D₂ - D₁| ≤ (1 + ε₁ * MdA) * |r₁ - r₂| := by
      have hrew : D₂ - D₁ = (r₂ - r₁) + ε * Real.cos θ * (A r₂ θ - A r₁ θ) := by
        dsimp [D₁, D₂]; ring
      rw [hrew]
      have h1 : |ε * Real.cos θ * (A r₂ θ - A r₁ θ)| ≤ ε₁ * (MdA * |r₁ - r₂|) := by
        rw [abs_mul, abs_mul, abs_sub_comm (A r₂ θ)]
        calc
          |ε| * |Real.cos θ| * |A r₁ θ - A r₂ θ| ≤ ε₁ * 1 * (MdA * |r₁ - r₂|) :=
            mul_le_mul (mul_le_mul hε.le (Real.abs_cos_le_one θ) (abs_nonneg _) hε₁.le)
              hAd (abs_nonneg _) (by positivity)
          _ = ε₁ * (MdA * |r₁ - r₂|) := by ring
      calc
        |(r₂ - r₁) + ε * Real.cos θ * (A r₂ θ - A r₁ θ)|
          ≤ |r₂ - r₁| + |ε * Real.cos θ * (A r₂ θ - A r₁ θ)| := abs_add_le _ _
        _ ≤ |r₁ - r₂| + ε₁ * (MdA * |r₁ - r₂|) := by rw [abs_sub_comm]; linarith
        _ = (1 + ε₁ * MdA) * |r₁ - r₂| := by ring
    have hAsq : |(A r₁ θ) ^ 2 - (A r₂ θ) ^ 2| ≤ 2 * MA * MdA * |r₁ - r₂| := by
      have hrew : (A r₁ θ) ^ 2 - (A r₂ θ) ^ 2 = (A r₁ θ + A r₂ θ) * (A r₁ θ - A r₂ θ) := by ring
      rw [hrew, abs_mul]
      have hsum : |A r₁ θ + A r₂ θ| ≤ 2 * MA := by linarith [abs_add_le (A r₁ θ) (A r₂ θ)]
      calc
        |A r₁ θ + A r₂ θ| * |A r₁ θ - A r₂ θ| ≤ (2 * MA) * (MdA * |r₁ - r₂|) :=
          mul_le_mul hsum hAd (abs_nonneg _) (by positivity)
        _ = 2 * MA * MdA * |r₁ - r₂| := by ring
    have hquot : -(Real.sin θ * Real.cos θ * (A r₁ θ) ^ 2) / D₁ -
        -(Real.sin θ * Real.cos θ * (A r₂ θ) ^ 2) / D₂ =
        -(Real.sin θ * Real.cos θ) * (((A r₁ θ) ^ 2 - (A r₂ θ) ^ 2) * D₂ +
          (A r₂ θ) ^ 2 * (D₂ - D₁)) / (D₁ * D₂) := by
      field_simp [hD₁_ne, hD₂_ne]; ring
    rw [hquot, abs_div, abs_mul, abs_neg, abs_mul]
    have hnum_le : |Real.sin θ| * |Real.cos θ| *
        |((A r₁ θ) ^ 2 - (A r₂ θ) ^ 2) * D₂ + (A r₂ θ) ^ 2 * (D₂ - D₁)| ≤
        (2 * MA * MdA * (a + δmax + ε₁ * MA) + MA ^ 2 * (1 + ε₁ * MdA)) * |r₁ - r₂| := by
      have hsc : |Real.sin θ| * |Real.cos θ| ≤ 1 :=
        (mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one)
          |>.trans_eq (one_mul 1)
      have hbr : |((A r₁ θ) ^ 2 - (A r₂ θ) ^ 2) * D₂ + (A r₂ θ) ^ 2 * (D₂ - D₁)| ≤
          (2 * MA * MdA * (a + δmax + ε₁ * MA) + MA ^ 2 * (1 + ε₁ * MdA)) * |r₁ - r₂| := by
        calc
          |((A r₁ θ) ^ 2 - (A r₂ θ) ^ 2) * D₂ + (A r₂ θ) ^ 2 * (D₂ - D₁)|
            ≤ |((A r₁ θ) ^ 2 - (A r₂ θ) ^ 2) * D₂| + |(A r₂ θ) ^ 2 * (D₂ - D₁)| := abs_add_le _ _
          _ = |(A r₁ θ) ^ 2 - (A r₂ θ) ^ 2| * |D₂| + |A r₂ θ| ^ 2 * |D₂ - D₁| := by
              rw [abs_mul, abs_mul, abs_pow]
          _ ≤ (2 * MA * MdA * |r₁ - r₂|) * (a + δmax + ε₁ * MA) +
              MA ^ 2 * ((1 + ε₁ * MdA) * |r₁ - r₂|) :=
              add_le_add (mul_le_mul hAsq hD₂_ub (abs_nonneg _) (by positivity))
                (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hA₂b 2) hDd (abs_nonneg _)
                  (sq_nonneg MA))
          _ = (2 * MA * MdA * (a + δmax + ε₁ * MA) + MA ^ 2 * (1 + ε₁ * MdA)) * |r₁ - r₂| := by
              ring
      calc
        |Real.sin θ| * |Real.cos θ| *
            |((A r₁ θ) ^ 2 - (A r₂ θ) ^ 2) * D₂ + (A r₂ θ) ^ 2 * (D₂ - D₁)|
          ≤ 1 * ((2 * MA * MdA * (a + δmax + ε₁ * MA) + MA ^ 2 * (1 + ε₁ * MdA)) * |r₁ - r₂|) :=
            mul_le_mul hsc hbr (abs_nonneg _) zero_le_one
        _ = (2 * MA * MdA * (a + δmax + ε₁ * MA) + MA ^ 2 * (1 + ε₁ * MdA)) * |r₁ - r₂| := by
            ring
    have hden_ge : dmin ^ 2 ≤ |D₁ * D₂| := by
      rw [abs_mul, sq]
      exact mul_le_mul (hD₁.trans (le_abs_self _)) (hD₂.trans (le_abs_self _)) hdmin.le
        (abs_nonneg _)
    calc
      |Real.sin θ| * |Real.cos θ| *
          |((A r₁ θ) ^ 2 - (A r₂ θ) ^ 2) * D₂ + (A r₂ θ) ^ 2 * (D₂ - D₁)| / |D₁ * D₂|
        ≤ ((2 * MA * MdA * (a + δmax + ε₁ * MA) + MA ^ 2 * (1 + ε₁ * MdA)) * |r₁ - r₂|) /
            dmin ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hdmin) hden_ge
      _ = (2 * MA * MdA * (a + δmax + ε₁ * MA) + MA ^ 2 * (1 + ε₁ * MdA)) / dmin ^ 2 *
            |r₁ - r₂| := by ring
  have hR₁_lip := hR_lip_gen A₁
    (fun θ hθ r hr ↦ by
      have h := hMA₁ (θ, r) ⟨hθ, hr⟩; rw [Real.norm_eq_abs] at h; dsimp only at h
      exact h.trans ((le_max_left MA₁ MA₂).trans (le_max_left (max MA₁ MA₂) 0)))
    hA₁_lip hden1_low
  have hR₂_lip := hR_lip_gen A₂
    (fun θ hθ r hr ↦ by
      have h := hMA₂ (θ, r) ⟨hθ, hr⟩; rw [Real.norm_eq_abs] at h; dsimp only at h
      exact h.trans ((le_max_right MA₁ MA₂).trans (le_max_left (max MA₁ MA₂) 0)))
    hA₂_lip hden2_low
  have hF₀_eq_avg : ∀ z > 0, (1 / (2 * Real.pi)) *
      ((∫ θ in (0 : ℝ)..Real.pi, F₁ θ z) + (∫ θ in Real.pi..(2 * Real.pi), F₂ θ z)) =
      averagedFunc f g z := by
    intro z hz
    rw [averagedFunc_def]
    congr 1
    have hc1 : Continuous (fun θ ↦ F₁ θ z) :=
      Real.continuous_sin.mul (hA₁_cont.comp (continuous_id.prodMk continuous_const))
    have hc2 : Continuous (fun θ ↦ F₂ θ z) :=
      Real.continuous_sin.mul (hA₂_cont.comp (continuous_id.prodMk continuous_const))
    have h1 : (∫ θ in (0 : ℝ)..Real.pi, F₁ θ z) =
        ∫ θ in (0 : ℝ)..Real.pi, firstOrderAvgIntegrand f g z θ := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      by_cases hpi : θ = Real.pi
      · subst hpi; simp [F₁, firstOrderAvgIntegrand_apply]
      · rw [firstOrderAvgIntegrand_apply,
          polarPerturbation_eq_upper_of_pos hz ⟨hθ.1, lt_of_le_of_ne hθ.2 hpi⟩]
    have h2 : (∫ θ in Real.pi..(2 * Real.pi), F₂ θ z) =
        ∫ θ in Real.pi..(2 * Real.pi), firstOrderAvgIntegrand f g z θ := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      by_cases h2pi : θ = 2 * Real.pi
      · subst h2pi; simp [F₂, firstOrderAvgIntegrand_apply]
      · rw [firstOrderAvgIntegrand_apply,
          polarPerturbation_eq_lower_of_pos hz ⟨hθ.1, lt_of_le_of_ne hθ.2 h2pi⟩]
    have hint1 : IntervalIntegrable (firstOrderAvgIntegrand f g z) volume 0 Real.pi := by
      refine ⟨?_, by
        rw [Set.Ioc_eq_empty_of_le Real.pi_pos.le]
        exact MeasureTheory.integrableOn_empty⟩
      refine (hc1.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
        (fun θ hθ ↦ ?_) measurableSet_Ioc
      by_cases hpi : θ = Real.pi
      · subst hpi; simp [F₁, firstOrderAvgIntegrand_apply]
      · rw [firstOrderAvgIntegrand_apply,
          polarPerturbation_eq_upper_of_pos hz ⟨hθ.1, lt_of_le_of_ne hθ.2 hpi⟩]
    have hint2 :
        IntervalIntegrable (firstOrderAvgIntegrand f g z) volume Real.pi (2 * Real.pi) := by
      refine ⟨?_, by
        rw [Set.Ioc_eq_empty_of_le (by linarith [Real.pi_pos])]
        exact MeasureTheory.integrableOn_empty⟩
      refine (hc2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
        (fun θ hθ ↦ ?_) measurableSet_Ioc
      by_cases h2pi : θ = 2 * Real.pi
      · subst h2pi; simp [F₂, firstOrderAvgIntegrand_apply]
      · rw [firstOrderAvgIntegrand_apply,
          polarPerturbation_eq_lower_of_pos hz ⟨hθ.1, lt_of_le_of_ne hθ.2 h2pi⟩]
    rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hd_eq : HasDerivAt (fun z ↦ (1 / (2 * Real.pi)) *
      ((∫ θ in (0 : ℝ)..Real.pi, F₁ θ z) + (∫ θ in Real.pi..(2 * Real.pi), F₂ θ z))) f' a :=
    hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ha_pos] with z hz using hF₀_eq_avg z hz)
  have hF₁_c : ContinuousOn (fun p : ℝ × ℝ ↦ F₁ p.1 p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
    ((Real.continuous_sin.comp continuous_fst).mul hA₁_cont).continuousOn
  have hF₂_c : ContinuousOn (fun p : ℝ × ℝ ↦ F₂ p.1 p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
    ((Real.continuous_sin.comp continuous_fst).mul hA₂_cont).continuousOn
  have hdF₁_c : ContinuousOn (fun p : ℝ × ℝ ↦ dF₁ p.1 p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
    ((Real.continuous_sin.comp continuous_fst).mul hdA₁_cont).continuousOn
  have hdF₂_c : ContinuousOn (fun p : ℝ × ℝ ↦ dF₂ p.1 p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
    ((Real.continuous_sin.comp continuous_fst).mul hdA₂_cont).continuousOn
  have hd_formula : HasDerivAt (fun z ↦ (1 / (2 * Real.pi)) *
      ((∫ θ in (0 : ℝ)..Real.pi, F₁ θ z) + (∫ θ in Real.pi..(2 * Real.pi), F₂ θ z)))
      ((1 / (2 * Real.pi)) * ((∫ θ in (0 : ℝ)..Real.pi, dF₁ θ a) +
        (∫ θ in Real.pi..(2 * Real.pi), dF₂ θ a))) a := by
    have hball : Metric.ball a δmax ∈ nhds a := Metric.ball_mem_nhds a hδmax
    have ha_mem : a ∈ Set.Icc (a - δmax) (a + δmax) :=
      ⟨by linarith [hδmax], by linarith [hδmax]⟩
    have hpi2 : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    have h1 : HasDerivAt (fun z ↦ ∫ θ in (0 : ℝ)..Real.pi, F₁ θ z)
        (∫ θ in (0 : ℝ)..Real.pi, dF₁ θ a) a := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun z θ ↦ F₁ θ z) (F' := fun z θ ↦ dF₁ θ z) (x₀ := a) (a := 0) (b := Real.pi)
        (s := Metric.ball a δmax) (bound := fun _ ↦ MdA) hball ?_ ?_ ?_ ?_ ?_ ?_).2
      · filter_upwards [hball] with z hz
        rw [Real.ball_eq_Ioo] at hz; rw [Set.uIoc_of_le Real.pi_pos.le]
        exact (hF₁_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun (θ : ℝ) (hθ : θ ∈ Set.Ioc 0 Real.pi) ↦
            ⟨⟨hθ.1.le, hθ.2.trans hpi2⟩, ⟨hz.1.le, hz.2.le⟩⟩).aestronglyMeasurable
          measurableSet_Ioc
      · exact (hF₁_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) ↦
            ⟨⟨hθ.1, hθ.2.trans hpi2⟩, ha_mem⟩).intervalIntegrable_of_Icc Real.pi_pos.le
      · rw [Set.uIoc_of_le Real.pi_pos.le]
        exact (hdF₁_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun (θ : ℝ) (hθ : θ ∈ Set.Ioc 0 Real.pi) ↦
            ⟨⟨hθ.1.le, hθ.2.trans hpi2⟩, ha_mem⟩).aestronglyMeasurable measurableSet_Ioc
      · refine Filter.Eventually.of_forall fun θ hθ z hz ↦ ?_
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ; rw [Real.ball_eq_Ioo] at hz; rw [Real.norm_eq_abs]
        have h := hMdA₁ (θ, z) ⟨⟨hθ.1.le, hθ.2.trans hpi2⟩, ⟨hz.1.le, hz.2.le⟩⟩
        rw [Real.norm_eq_abs] at h; dsimp only at h
        have hA : |dA₁ z θ| ≤ MdA :=
          h.trans ((le_max_left MdA₁ MdA₂).trans (le_max_left (max MdA₁ MdA₂) 0))
        dsimp only [dF₁]; rw [abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one θ) hA (abs_nonneg _) zero_le_one).trans_eq
          (one_mul MdA)
      · exact intervalIntegrable_const
      · refine Filter.Eventually.of_forall fun θ _ z _ ↦ (hA₁_deriv θ z).const_mul (Real.sin θ)
    have h2 : HasDerivAt (fun z ↦ ∫ θ in Real.pi..(2 * Real.pi), F₂ θ z)
        (∫ θ in Real.pi..(2 * Real.pi), dF₂ θ a) a := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun z θ ↦ F₂ θ z) (F' := fun z θ ↦ dF₂ θ z) (x₀ := a)
        (a := Real.pi) (b := 2 * Real.pi)
        (s := Metric.ball a δmax) (bound := fun _ ↦ MdA) hball ?_ ?_ ?_ ?_ ?_ ?_).2
      · filter_upwards [hball] with z hz
        rw [Real.ball_eq_Ioo] at hz; rw [Set.uIoc_of_le hpi2]
        exact (hF₂_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun (θ : ℝ) (hθ : θ ∈ Set.Ioc Real.pi (2 * Real.pi)) ↦
            ⟨⟨Real.pi_pos.le.trans hθ.1.le, hθ.2⟩, ⟨hz.1.le, hz.2.le⟩⟩).aestronglyMeasurable
          measurableSet_Ioc
      · exact (hF₂_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun (θ : ℝ) (hθ : θ ∈ Set.Icc Real.pi (2 * Real.pi)) ↦
            ⟨⟨Real.pi_pos.le.trans hθ.1, hθ.2⟩, ha_mem⟩).intervalIntegrable_of_Icc hpi2
      · rw [Set.uIoc_of_le hpi2]
        exact (hdF₂_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun (θ : ℝ) (hθ : θ ∈ Set.Ioc Real.pi (2 * Real.pi)) ↦
            ⟨⟨Real.pi_pos.le.trans hθ.1.le, hθ.2⟩, ha_mem⟩).aestronglyMeasurable measurableSet_Ioc
      · refine Filter.Eventually.of_forall fun θ hθ z hz ↦ ?_
        rw [Set.uIoc_of_le hpi2] at hθ; rw [Real.ball_eq_Ioo] at hz; rw [Real.norm_eq_abs]
        have h := hMdA₂ (θ, z) ⟨⟨Real.pi_pos.le.trans hθ.1.le, hθ.2⟩, ⟨hz.1.le, hz.2.le⟩⟩
        rw [Real.norm_eq_abs] at h; dsimp only at h
        have hA : |dA₂ z θ| ≤ MdA :=
          h.trans ((le_max_right MdA₁ MdA₂).trans (le_max_left (max MdA₁ MdA₂) 0))
        dsimp only [dF₂]; rw [abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one θ) hA (abs_nonneg _) zero_le_one).trans_eq
          (one_mul MdA)
      · exact intervalIntegrable_const
      · refine Filter.Eventually.of_forall fun θ _ z _ ↦ (hA₂_deriv θ z).const_mul (Real.sin θ)
    exact (h1.add h2).const_mul (1 / (2 * Real.pi))
  have hf'_eq := hd_eq.unique hd_formula
  obtain ⟨δ₀, hδ₀_mem, hmain⟩ := first_order_averaging_two_zone_crossing
    Real.pi_pos (by linarith [Real.pi_pos]) hδmax hε₁ hG₁_eq hG₂_eq hG₁_cont hG₂_cont
    hF₁_c hF₂_c hdF₁_c hdF₂_c
    (fun θ _ r _ ↦ (hA₁_deriv θ r).const_mul (Real.sin θ))
    (fun θ _ r _ ↦ (hA₂_deriv θ r).const_mul (Real.sin θ))
    hR₁_bd hR₂_bd hR₁_lip hR₂_lip
    ((hF₀_eq_avg a ha_pos).trans hfa) (hf'_eq ▸ hf')
  have hδ₀_half : δ₀ < a / 2 := by
    have : δ₀ < δmax / 2 := hδ₀_mem.2; dsimp [δmax] at this; linarith
  refine ⟨δ₀, ⟨hδ₀_mem.1, hδ₀_half⟩, fun δ hδ ↦ ?_⟩
  obtain ⟨ε₀, hε₀_pos, hε_main⟩ := hmain δ hδ
  have hδ_lt : δ < a / 2 := hδ.2.trans_lt hδ₀_half
  have hG₁_rad : ∀ {ε θ r}, θ ∈ Set.Ioo (0 : ℝ) Real.pi → r ∈ Set.Ioo (a - δ) (a + δ) →
      G₁ ε θ r = thetaReparamRHS f g ε r θ := by
    intro ε θ r hθ hr
    have hr_pos : 0 < r := by linarith [hr.1, hδ_lt]
    dsimp only [G₁]
    rw [thetaReparamRHS_apply, polarRadialRHS_apply, polarAngularRHS_apply,
      polarPerturbation_eq_upper_of_pos hr_pos hθ]
  have hG₂_rad : ∀ {ε θ r}, θ ∈ Set.Ioo Real.pi (2 * Real.pi) → r ∈ Set.Ioo (a - δ) (a + δ) →
      G₂ ε θ r = thetaReparamRHS f g ε r θ := by
    intro ε θ r hθ hr
    have hr_pos : 0 < r := by linarith [hr.1, hδ_lt]
    dsimp only [G₂]
    rw [thetaReparamRHS_apply, polarRadialRHS_apply, polarAngularRHS_apply,
      polarPerturbation_eq_lower_of_pos hr_pos hθ]
  refine ⟨ε₀, hε₀_pos, fun ε hε_ne hε ↦ ?_⟩
  obtain ⟨⟨ρ, hρ_tz, hρ_0, hρ_mem⟩, huniq_tz⟩ := hε_main ε hε_ne hε
  refine ⟨⟨ρ, ⟨hρ_tz.1, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, hρ_tz.2.2.2⟩, hρ_0, hρ_mem⟩,
    fun ρ₁ ρ₂ hr₁ hr₂ hm₁ hm₂ ↦ ?_⟩
  · have h := hρ_tz.2.1 θ hθ; rwa [hG₁_rad hθ (hρ_mem θ)] at h
  · have h := hρ_tz.2.2.1 θ hθ; rwa [hG₂_rad hθ (hρ_mem θ)] at h
  · have hG₁_rad_Icc : ∀ {θ r}, θ ∈ Set.Ioo (0 : ℝ) Real.pi → r ∈ Set.Icc (a - δ) (a + δ) →
        G₁ ε θ r = thetaReparamRHS f g ε r θ := by
      intro θ r hθ hr
      have hr_pos : 0 < r := by linarith [hr.1, hδ_lt]
      dsimp only [G₁]
      rw [thetaReparamRHS_apply, polarRadialRHS_apply, polarAngularRHS_apply,
        polarPerturbation_eq_upper_of_pos hr_pos hθ]
    have hG₂_rad_Icc : ∀ {θ r}, θ ∈ Set.Ioo Real.pi (2 * Real.pi) →
        r ∈ Set.Icc (a - δ) (a + δ) → G₂ ε θ r = thetaReparamRHS f g ε r θ := by
      intro θ r hθ hr
      have hr_pos : 0 < r := by linarith [hr.1, hδ_lt]
      dsimp only [G₂]
      rw [thetaReparamRHS_apply, polarRadialRHS_apply, polarAngularRHS_apply,
        polarPerturbation_eq_lower_of_pos hr_pos hθ]
    refine huniq_tz ρ₁ ρ₂
      ⟨hr₁.1, fun θ hθ ↦ by rw [hG₁_rad_Icc hθ (hm₁ θ)]; exact hr₁.2.1 θ hθ,
        fun θ hθ ↦ by rw [hG₂_rad_Icc hθ (hm₁ θ)]; exact hr₁.2.2.1 θ hθ, hr₁.2.2.2⟩
      ⟨hr₂.1, fun θ hθ ↦ by rw [hG₁_rad_Icc hθ (hm₂ θ)]; exact hr₂.2.1 θ hθ,
        fun θ hθ ↦ by rw [hG₂_rad_Icc hθ (hm₂ θ)]; exact hr₂.2.2.1 θ hθ, hr₂.2.2.2⟩
      hm₁ hm₂

/-- **Multi-root radial persistence (`\label{aver-theo-2}` applied to $k$ simple positive zeros)**:
Given $k$ distinct simple positive zeros $a : \mathrm{Fin}\,k \to \mathbb{R}$ of $F_0$
($a_i > 0$, $F_0(a_i) = 0$, $F_0'(a_i) \neq 0$, and $a$ injective), for every sufficiently small
$\delta > 0$ and all sufficiently small $|\varepsilon| \neq 0$, there exist $k$ pairwise disjoint
$2\pi$-periodic crossing radial solutions $\rho_0, \dots, \rho_{k-1}$ with
$\rho_i(\theta) \in (a_i - \delta, a_i + \delta)$. -/
theorem exists_crossingRadialSol_of_forall_pos {f g : ℝ[X]} {k : ℕ}
    {a f' : Fin k → ℝ} (ha_inj : Function.Injective a)
    (ha_pos : ∀ i : Fin k, 0 < a i)
    (hfa : ∀ i : Fin k, averagedFunc f g (a i) = 0)
    (hd : ∀ i : Fin k, HasDerivAt (averagedFunc f g) (f' i) (a i))
    (hf' : ∀ i : Fin k, f' i ≠ 0) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioc 0 δ₀, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        ∃ ρ : Fin k → ℝ → ℝ,
          (∀ i : Fin k, IsCrossingRadialSol f g ε (ρ i) ∧
            ∀ θ : ℝ, ρ i θ ∈ Set.Ioo (a i - δ) (a i + δ)) ∧
          ∀ i j : Fin k, i ≠ j → ∀ θ₁ θ₂ : ℝ, ρ i θ₁ ≠ ρ j θ₂ := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, zero_lt_one, fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ ?_⟩⟩
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hne_k : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have hex : ∀ i : Fin k, ∃ δi > 0, ∀ δ ∈ Set.Ioc 0 δi, ∃ εi > 0,
      ∀ ε : ℝ, 0 < |ε| → |ε| < εi →
        ∃ ρ : ℝ → ℝ, IsCrossingRadialSol f g ε ρ ∧ ∀ θ : ℝ, ρ θ ∈ Set.Ioo (a i - δ) (a i + δ) := by
    intro i
    obtain ⟨δi, hδi_mem, hi⟩ :=
      first_order_averaging_crossing_periodic_radial (ha_pos i) (hfa i) (hd i) (hf' i)
    refine ⟨δi, hδi_mem.1, fun δ hδ ↦ ?_⟩
    obtain ⟨εi, hεi, hsol⟩ := hi δ hδ
    exact ⟨εi, hεi, fun ε hε_ne hε ↦ by
      obtain ⟨⟨ρ, hr1, _, hr3⟩, _⟩ := hsol ε hε_ne hε
      exact ⟨ρ, hr1, hr3⟩⟩
  choose δi hδi_pos hδi_spec using hex
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
  let δmin := Finset.univ.inf' huniv δi
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hδi_pos i
  let offDiag := (Finset.univ : Finset (Fin k)).offDiag
  by_cases hoff : offDiag.Nonempty
  · let sep := offDiag.inf' hoff fun p ↦ |a p.1 - a p.2| / 3
    have hsep_pos : 0 < sep := (Finset.lt_inf'_iff hoff).mpr fun p hp ↦ by
      rw [Finset.mem_offDiag] at hp
      have hne : a p.1 ≠ a p.2 := fun heq ↦ hp.2.2 (ha_inj heq)
      have := abs_pos.mpr (sub_ne_zero.mpr hne)
      positivity
    refine ⟨min δmin sep, lt_min hδmin_pos hsep_pos, fun δ hδ ↦ ?_⟩
    have hex_ε : ∀ i : Fin k, ∃ εi > 0,
        ∀ ε : ℝ, 0 < |ε| → |ε| < εi →
          ∃ ρ : ℝ → ℝ, IsCrossingRadialSol f g ε ρ ∧ ∀ θ : ℝ, ρ θ ∈ Set.Ioo (a i - δ) (a i + δ) :=
      fun i ↦ hδi_spec i δ ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans
        (Finset.inf'_le δi (Finset.mem_univ i)))⟩
    choose εi hεi_pos hεi_spec using hex_ε
    let ε₀ := Finset.univ.inf' huniv εi
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hεi_pos i
    refine ⟨ε₀, hε₀_pos, fun ε hε_ne hε ↦ ?_⟩
    have hex_ρ : ∀ i : Fin k, ∃ ρ : ℝ → ℝ,
        IsCrossingRadialSol f g ε ρ ∧ ∀ θ : ℝ, ρ θ ∈ Set.Ioo (a i - δ) (a i + δ) :=
      fun i ↦ hεi_spec i ε hε_ne (hε.trans_le (Finset.inf'_le εi (Finset.mem_univ i)))
    choose ρ hρ_spec using hex_ρ
    refine ⟨ρ, hρ_spec, fun i j hij θ₁ θ₂ heq ↦ ?_⟩
    have hp : (i, j) ∈ offDiag := Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩
    have hsep_ij : sep ≤ |a i - a j| / 3 := Finset.inf'_le _ hp
    have hδ_sep : δ ≤ |a i - a j| / 3 := hδ.2.trans ((min_le_right _ _).trans hsep_ij)
    have h1 := (hρ_spec i).2 θ₁
    have h2 := (hρ_spec j).2 θ₂
    rcases lt_or_gt_of_ne (fun h ↦ hij (ha_inj h)) with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hδ_sep
      linarith [h1.2, h2.1]
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hδ_sep
      linarith [h1.1, h2.2]
  · refine ⟨δmin, hδmin_pos, fun δ hδ ↦ ?_⟩
    have hex_ε : ∀ i : Fin k, ∃ εi > 0,
        ∀ ε : ℝ, 0 < |ε| → |ε| < εi →
          ∃ ρ : ℝ → ℝ, IsCrossingRadialSol f g ε ρ ∧ ∀ θ : ℝ, ρ θ ∈ Set.Ioo (a i - δ) (a i + δ) :=
      fun i ↦ hδi_spec i δ ⟨hδ.1, hδ.2.trans (Finset.inf'_le δi (Finset.mem_univ i))⟩
    choose εi hεi_pos hεi_spec using hex_ε
    let ε₀ := Finset.univ.inf' huniv εi
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hεi_pos i
    refine ⟨ε₀, hε₀_pos, fun ε hε_ne hε ↦ ?_⟩
    have hex_ρ : ∀ i : Fin k, ∃ ρ : ℝ → ℝ,
        IsCrossingRadialSol f g ε ρ ∧ ∀ θ : ℝ, ρ θ ∈ Set.Ioo (a i - δ) (a i + δ) :=
      fun i ↦ hεi_spec i ε hε_ne (hε.trans_le (Finset.inf'_le εi (Finset.mem_univ i)))
    choose ρ hρ_spec using hex_ρ
    refine ⟨ρ, hρ_spec, fun i j hij _ _ _ ↦ ?_⟩
    exact hoff ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩⟩

end Papers.arxiv_2307_09599
