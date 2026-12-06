

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, François Glineur, "Exact
   convergence rate of the last iterate in subgradient methods", arXiv:2307.11134v1,
   https://arxiv.org/abs/2307.11134v1. Original paper copyright (c) 2023 Moslem Zamani, François
   Glineur, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient

import Papers.arxiv_2307_11134.ConstantStepTightness
import Papers.arxiv_2307_11134.OptimalSchedule
import Papers.arxiv_2307_11134.TwoStepBound

/-!
# Absence of a Universal Optimal Step-Size Schedule for Projected Subgradient Methods

Formalization of Section 5.3 (lines 721–731) of Zamani and Glineur (`arXiv:2307.11134v1`), proving
that no horizon-independent step-size sequence `h : ℕ → ℝ` can achieve the optimal last-iterate
projected subgradient convergence rate `B * R / √(N + 1)` across all horizons `N : ℕ` whenever
`0 < B`, `0 < R`, and the ambient complete real inner product space has dimension at least `3`.

## Main declarations

- **Universal optimal rate predicate and boundary / horizon-dependent witnesses**:
  `Papers.arxiv_2307_11134.AchievesUniversalOptimalSubgradRateOn`,
  `Papers.arxiv_2307_11134.achievesUniversalOptimalSubgradRateOn_def`,
  `Papers.arxiv_2307_11134.achievesUniversalOptimalSubgradRateOn_iff`,
  `Papers.arxiv_2307_11134.achievesUniversalOptimalSubgradRateOn_zero_left`,
  `Papers.arxiv_2307_11134.achievesUniversalOptimalSubgradRateOn_zero_right`,
  `Papers.arxiv_2307_11134.exists_horizon_dependent_optimal_step_schedule`.
- **One-step rigidity on `EuclideanSpace ℝ (Fin 3)`**:
  `Papers.arxiv_2307_11134.eq_inv_two_mul_sqrt_two_of_oneStep_optimal_fin3`.
- **Impossibility of universal step-size schedules**:
  `Papers.arxiv_2307_11134.not_exists_universal_optimal_step_fin3_unit`,
  `Papers.arxiv_2307_11134.not_achievesUniversalOptimalSubgradRateOn_of_linearIsometry`,
  `Papers.arxiv_2307_11134.not_achievesUniversalOptimalSubgradRateOn_fin3`,
  `Papers.arxiv_2307_11134.not_achievesUniversalOptimalSubgradRateOn_euclidean`,
  `Papers.arxiv_2307_11134.exists_achievesUniversalOptimalSubgradRateOn_iff`.

## Source correspondence

Read against Section 5.3 (lines 652–731) of
`subgradient-last-arxiv.tex`
(Moslem Zamani and François Glineur, *Exact convergence rate of the last iterate in subgradient
methods*, arXiv:2307.11134v1):
- Target optimal last-iterate rate Eq. (5.2) (Theorem 5.1) vs universal schedule over all `N`:
  `Papers.arxiv_2307_11134.AchievesUniversalOptimalSubgradRateOn`,
  `Papers.arxiv_2307_11134.achievesUniversalOptimalSubgradRateOn_zero_left`,
  `Papers.arxiv_2307_11134.achievesUniversalOptimalSubgradRateOn_zero_right`,
  `Papers.arxiv_2307_11134.exists_horizon_dependent_optimal_step_schedule`.
- Exact `N = 1` rigidity `h_1 = 1 / (2 * √2)` from Theorem 3.4 (line 721):
  `Papers.arxiv_2307_11134.eq_inv_two_mul_sqrt_two_of_oneStep_optimal_fin3`.
- Contradiction across `N ∈ {1, 2}` from Lemma 5.2 and `H(h_2) > 0.5785 > 0.5775 > 1 / √3`
  (lines 721–730), rescaling in `(B, R)`, and isometric Hilbert-space transfer:
  `Papers.arxiv_2307_11134.not_exists_universal_optimal_step_fin3_unit`,
  `Papers.arxiv_2307_11134.not_achievesUniversalOptimalSubgradRateOn_of_linearIsometry`,
  `Papers.arxiv_2307_11134.not_achievesUniversalOptimalSubgradRateOn_fin3`,
  `Papers.arxiv_2307_11134.not_achievesUniversalOptimalSubgradRateOn_euclidean`,
  `Papers.arxiv_2307_11134.exists_achievesUniversalOptimalSubgradRateOn_iff`.
-/

public section

open Set BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2307_11134

/-! ### 1. Universal optimal last-iterate rate predicate and positive boundary witnesses -/

section PredicateAndWitnesses

/-- Universal optimal last-iterate projected subgradient rate property on a complete real inner
product space `H`: a single horizon-independent step-size sequence `h : ℕ → ℝ` guarantees
`f (x (N + 1)) - f xStar ≤ B * R / √(N + 1)` across every horizon `N : ℕ`, every closed convex
subset `X : Set H`, every subdifferentiable objective `f : H → ℝ` on `X` with `B`-bounded
subgradients on `X`, every constrained minimizer `xStar ∈ X` of `f` on `X`, and every `N`-step
projected subgradient trajectory `(x, g)` starting within `‖x 1 - xStar‖ ≤ R`. -/
@[expose] def AchievesUniversalOptimalSubgradRateOn (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (B R : ℝ) (h : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (X : Set H) (f : H → ℝ) (xStar : H) (x g : ℕ → H),
    IsClosed X → Convex ℝ X → IsSubdifferentiableOn X f → HasBoundedSubgradOn X f B →
      xStar ∈ X → IsMinOn f X xStar → ‖x 1 - xStar‖ ≤ R → IsProjSubgradTraj X f N h x g →
      f (x (N + 1)) - f xStar ≤ B * R / Real.sqrt ((N : ℝ) + 1)

/-- Definitional unfolding of `AchievesUniversalOptimalSubgradRateOn`. -/
theorem achievesUniversalOptimalSubgradRateOn_def (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (B R : ℝ) (h : ℕ → ℝ) :
    AchievesUniversalOptimalSubgradRateOn H B R h =
      ∀ (N : ℕ) (X : Set H) (f : H → ℝ) (xStar : H) (x g : ℕ → H),
        IsClosed X → Convex ℝ X → IsSubdifferentiableOn X f → HasBoundedSubgradOn X f B →
          xStar ∈ X → IsMinOn f X xStar → ‖x 1 - xStar‖ ≤ R → IsProjSubgradTraj X f N h x g →
          f (x (N + 1)) - f xStar ≤ B * R / Real.sqrt ((N : ℝ) + 1) := rfl

/-- Logical equivalence unfolding `AchievesUniversalOptimalSubgradRateOn`. -/
@[simp, grind =]
theorem achievesUniversalOptimalSubgradRateOn_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B R : ℝ} {h : ℕ → ℝ} :
    AchievesUniversalOptimalSubgradRateOn H B R h ↔
      ∀ (N : ℕ) (X : Set H) (f : H → ℝ) (xStar : H) (x g : ℕ → H),
        IsClosed X → Convex ℝ X → IsSubdifferentiableOn X f → HasBoundedSubgradOn X f B →
          xStar ∈ X → IsMinOn f X xStar → ‖x 1 - xStar‖ ≤ R → IsProjSubgradTraj X f N h x g →
          f (x (N + 1)) - f xStar ≤ B * R / Real.sqrt ((N : ℝ) + 1) := Iff.rfl

/-- Degenerate `B = 0` boundary witness: on every complete real inner product space `H`, any
step-size sequence `h : ℕ → ℝ` satisfies `AchievesUniversalOptimalSubgradRateOn H 0 R h` (showing
sharpness of `0 < B` in the universal impossibility theorem). -/
theorem achievesUniversalOptimalSubgradRateOn_zero_left (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (R : ℝ) (h : ℕ → ℝ) :
    AchievesUniversalOptimalSubgradRateOn H 0 R h := by
  rw [achievesUniversalOptimalSubgradRateOn_iff]
  intro N X f xStar x g hclosed hconv hsub hb hxStar _ _ htraj
  have hx_last : x (N + 1) ∈ X := htraj.mem_of_le hclosed hconv (by simp)
  rw [hb.eq_of_zero hsub hx_last hxStar, sub_self, zero_mul, zero_div]

/-- Degenerate `R = 0` boundary witness: on every complete real inner product space `H`, the zero
step-size sequence `0 : ℕ → ℝ` satisfies `AchievesUniversalOptimalSubgradRateOn H B 0 0` (showing
sharpness of `0 < R` in the universal impossibility theorem). -/
theorem achievesUniversalOptimalSubgradRateOn_zero_right (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (B : ℝ) :
    AchievesUniversalOptimalSubgradRateOn H B 0 0 := by
  rw [achievesUniversalOptimalSubgradRateOn_iff]
  intro N X f xStar x g _ _ _ _ _ _ hR htraj
  have hx1 : x 1 = xStar := sub_eq_zero.mp (norm_le_zero_iff.mp hR)
  have hx_last : x (N + 1) = x 1 :=
    htraj.eq_init_of_forall_step_eq_zero (fun _ _ ↦ rfl) (by simp)
  rw [hx_last, hx1, mul_zero, zero_div, sub_self]

/-- Horizon-dependent positive counterpart: when the quantifier order is `∀ N, ∃ h` rather than
`∃ h, ∀ N`, every complete real inner product space `H` admits at each horizon `N : ℕ` a step-size
schedule (witnessed by `optSubgradStep B R N`) achieving `B * R / √(N + 1)`. -/
theorem exists_horizon_dependent_optimal_step_schedule (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (B R : ℝ) (N : ℕ) :
    ∃ h : ℕ → ℝ, ∀ (X : Set H) (f : H → ℝ) (xStar : H) (x g : ℕ → H),
      IsClosed X → Convex ℝ X → IsSubdifferentiableOn X f → HasBoundedSubgradOn X f B →
        xStar ∈ X → IsMinOn f X xStar → ‖x 1 - xStar‖ ≤ R → IsProjSubgradTraj X f N h x g →
        f (x (N + 1)) - f xStar ≤ B * R / Real.sqrt ((N : ℝ) + 1) :=
  ⟨optSubgradStep B R N, fun _ _ _ _ _ hclosed hconv hsub hb hxStar _ hR htraj ↦
    last_iterate_sub_le_optSubgradStep hclosed hconv hsub hb hxStar htraj hR⟩

end PredicateAndWitnesses

/-! ### 2. Exact `N = 1` step-size rigidity on `EuclideanSpace ℝ (Fin 3)` -/

section OneStepRigidity

private lemma inner_single_one_fin3 (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    ⟪EuclideanSpace.single i (1 : ℝ), y⟫_ℝ = y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, EuclideanSpace.single, Pi.single_apply]

private lemma maxAffineFun_eq_and_active_univ {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype ι] [Nonempty ι] (θ : ι → ℝ) (ξ z : ι → H)
    {x : H} {i : ι}
    (hle : ∀ j, θ j + ⟪ξ j, x - z j⟫_ℝ ≤ θ i + ⟪ξ i, x - z i⟫_ℝ) :
    TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty θ ξ z x = θ i + ⟪ξ i, x - z i⟫_ℝ ∧
      i ∈ TauCeti.activeMaxAffineSet Finset.univ Finset.univ_nonempty θ ξ z x :=
  maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty θ ξ z (Finset.mem_univ i)
    fun j _ ↦ hle j

/-- **Exact one-step rigidity on `EuclideanSpace ℝ (Fin 3)`**: any step-size sequence `h : ℕ → ℝ`
that guarantees `f (x 2) - f xStar ≤ 1 / √2` across all unconstrained convex `1`-bounded-subgradient
problems on `EuclideanSpace ℝ (Fin 3)` with `‖x 1 - xStar‖ ≤ 1` must satisfy
`h 1 = 1 / (2 * √2)`. -/
theorem eq_inv_two_mul_sqrt_two_of_oneStep_optimal_fin3 {h : ℕ → ℝ}
    (hopt : ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (xStar : EuclideanSpace ℝ (Fin 3))
      (x g : ℕ → EuclideanSpace ℝ (Fin 3)),
      ConvexOn ℝ Set.univ f → IsSubdifferentiableOn Set.univ f →
        HasBoundedSubgradOn Set.univ f 1 → IsMinOn f Set.univ xStar → ‖x 1 - xStar‖ ≤ 1 →
        IsProjSubgradTraj Set.univ f 1 h x g → f (x 2) - f xStar ≤ 1 / Real.sqrt 2) :
    h 1 = 1 / (2 * Real.sqrt 2) := by
  rcases le_or_gt (h 1) 0 with hh1_le | hh1_pos
  · exfalso
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let ξ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e₀, 0]
    let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
      TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty 0 ξ 0
    have hξ_norm : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ‖ξ j‖ ≤ (1 : ℝ) := fun j _ ↦ by
      fin_cases j <;> simp [ξ, e₀]
    have h0_act := maxAffineFun_eq_and_active_univ 0 ξ 0
      (x := (0 : EuclideanSpace ℝ (Fin 3))) (i := 1) fun j ↦ by
        fin_cases j <;> simp [ξ]
    have hf0 : f 0 = 0 := by
      simpa [f, ξ] using h0_act.1
    have hmin : IsMinOn f Set.univ 0 := by
      rw [isMinOn_iff_zero_mem_subdiffOn (mem_univ 0)]
      simpa [f, ξ] using mem_subdiffOn_maxAffineFun_of_mem_activeMaxAffineSet
        Finset.univ_nonempty 0 ξ 0 (mem_univ 0) h0_act.2
    let x₂ : EuclideanSpace ℝ (Fin 3) := e₀ - h 1 • e₀
    let x : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ if k = 1 then e₀ else x₂
    let g : ℕ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ e₀
    have hx1_act := maxAffineFun_eq_and_active_univ 0 ξ 0 (x := e₀) (i := 0) fun j ↦ by
      fin_cases j <;> simp [ξ, e₀]
    have hx2_act := maxAffineFun_eq_and_active_univ 0 ξ 0 (x := x₂) (i := 0) fun j ↦ by
      have hcoord : x₂ 0 = 1 - h 1 := by simp [x₂, e₀, EuclideanSpace.single]
      fin_cases j <;> simp [ξ, e₀, inner_single_one_fin3, hcoord]
      linarith
    have htraj : IsProjSubgradTraj Set.univ f 1 h x g := by
      refine isProjSubgradTraj_iff.mpr ⟨mem_univ _, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · obtain rfl : k = 1 := by have := Finset.mem_Icc.mp hk; omega
        simpa [f, x, g, ξ] using mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet
          Finset.univ_nonempty 0 ξ 0 hx1_act.2
      · obtain rfl : k = 1 := by have := Finset.mem_Icc.mp hk; omega
        simp [x, g, x₂]
    have hx1_dist : ‖x 1 - 0‖ ≤ 1 := by simp [x, e₀]
    have hbound := hopt f 0 x g
      (TauCeti.convexOn_maxAffineFun Finset.univ_nonempty 0 ξ 0)
      (isSubdifferentiableOn_maxAffineFun Finset.univ_nonempty 0 ξ 0 Set.univ)
      (hasBoundedSubgradOn_univ_maxAffineFun Finset.univ_nonempty 0 ξ 0 zero_le_one hξ_norm)
      hmin hx1_dist htraj
    have hfx2 : f (x 2) = 1 - h 1 := by
      have hcoord : x₂ 0 = 1 - h 1 := by simp [x₂, e₀, EuclideanSpace.single]
      have hx2_eq : x 2 = x₂ := by simp [x]
      rw [hx2_eq]
      simpa [f, ξ, e₀, inner_single_one_fin3, hcoord] using hx2_act.1
    have hinv_lt_one : 1 / Real.sqrt 2 < 1 := by
      have hsqrt2_gt : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      exact (div_lt_one (zero_lt_one.trans hsqrt2_gt)).mpr hsqrt2_gt
    linarith
  · obtain ⟨f, xStar, x, g, hf_conv, hf_sub, hf_bnd, hmin, hx1, htraj₀, hgap⟩ :=
      exists_oneStep_tight_fin3 hh1_pos
    have htraj : IsProjSubgradTraj Set.univ f 1 h x g := by
      obtain ⟨hx1_mem, hsub_mem, hstep₀⟩ := isProjSubgradTraj_iff.mp htraj₀
      refine isProjSubgradTraj_iff.mpr ⟨hx1_mem, hsub_mem, fun k hk ↦ ?_⟩
      obtain rfl : k = 1 := by have := Finset.mem_Icc.mp hk; omega
      have hs := hstep₀ 1 hk
      rwa [constNormStep_apply, mul_one, div_one] at hs
    have hle_sqrt2 : constStepLastRate 1 (h 1) ≤ 1 / Real.sqrt 2 := by
      rw [← hgap]
      exact hopt f xStar x g hf_conv hf_sub hf_bnd hmin hx1 htraj
    have hmin_rate :
        1 / Real.sqrt 2 = Real.sqrt (1 - 2 * ((1 : ℕ) : ℝ) / (stdRecipStepSeq (1 + 1)) ^ 2) := by
      rw [← constStepLastRate_optConstStep_one, constStepLastRate_optConstStep]
    rw [hmin_rate] at hle_sqrt2
    have heq_opt : h 1 = optConstStep 1 :=
      (constStepLastRate_eq_min_iff_eq_optConstStep le_rfl hh1_pos).mp hle_sqrt2
    rwa [optConstStep_one] at heq_opt

end OneStepRigidity

/-! ### 3. Impossibility of a universal step-size sequence -/

section UniversalImpossibility

/-- **Sharp `N ∈ {1, 2}` unconstrained impossibility on `EuclideanSpace ℝ (Fin 3)`**: there exists
no step-size sequence `h : ℕ → ℝ` (even unrestricted in sign and tested solely on `X = Set.univ`
with `B = 1`, `R = 1`, and `N ∈ {1, 2}`) attaining `f (x (N + 1)) - f xStar ≤ 1 / √(N + 1)` across
both `N = 1` and `N = 2`. -/
theorem not_exists_universal_optimal_step_fin3_unit :
    ¬ ∃ h : ℕ → ℝ, ∀ N ∈ ({1, 2} : Set ℕ),
      ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (xStar : EuclideanSpace ℝ (Fin 3))
        (x g : ℕ → EuclideanSpace ℝ (Fin 3)),
        ConvexOn ℝ Set.univ f → IsSubdifferentiableOn Set.univ f →
          HasBoundedSubgradOn Set.univ f 1 → IsMinOn f Set.univ xStar →
          ‖x 1 - xStar‖ ≤ 1 → IsProjSubgradTraj Set.univ f N h x g →
          f (x (N + 1)) - f xStar ≤ 1 / Real.sqrt ((N : ℝ) + 1) := by
  rintro ⟨h, hh⟩
  have hh1 : h 1 = 1 / (2 * Real.sqrt 2) :=
    eq_inv_two_mul_sqrt_two_of_oneStep_optimal_fin3
      fun f xStar x g hconv hsub hb hmin hdist htraj ↦ by
        have h1 := hh 1 (by simp) f xStar x g hconv hsub hb hmin hdist htraj
        rwa [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] at h1
  obtain ⟨f, xStar, x, g, hconv, hsub, hb, hmin, hdist, htraj, _, hgt⟩ :=
    exists_twoStep_sub_gt_inv_sqrt_three_fin3 hh1
  have hle := hh 2 (by simp) f xStar x g hconv hsub hb hmin hdist htraj
  rw [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] at hle
  linarith

private noncomputable def coordProjFin3 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ι : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] H) (y : H) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ ⟪ι (EuclideanSpace.single i 1), y⟫_ℝ

private lemma euclid_fin3_eq_sum_single (u : EuclideanSpace ℝ (Fin 3)) :
    u = ∑ i : Fin 3, u i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_three, EuclideanSpace.single]

private lemma inner_isometry_eq_coordProjFin3 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ι : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] H)
    (u : EuclideanSpace ℝ (Fin 3)) (y : H) :
    ⟪ι u, y⟫_ℝ = ⟪u, coordProjFin3 ι y⟫_ℝ := by
  conv_lhs => rw [euclid_fin3_eq_sum_single u]
  rw [map_sum, sum_inner]
  simp only [map_smul, real_inner_smul_left]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [coordProjFin3, dotProduct, Fin.sum_univ_three, mul_comm]

private lemma coordProjFin3_apply_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ι : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] H)
    (u : EuclideanSpace ℝ (Fin 3)) :
    coordProjFin3 ι (ι u) = u := by
  ext i
  change ⟪ι (EuclideanSpace.single i 1), ι u⟫_ℝ = u i
  rw [ι.inner_map_map, inner_single_one_fin3]

private lemma coordProjFin3_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] H) (y₁ y₂ : H) :
    coordProjFin3 ι (y₁ + y₂) = coordProjFin3 ι y₁ + coordProjFin3 ι y₂ := by
  ext i
  exact inner_add_right (ι (EuclideanSpace.single i 1)) y₁ y₂

private lemma coordProjFin3_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] H) (y₁ y₂ : H) :
    coordProjFin3 ι (y₁ - y₂) = coordProjFin3 ι y₁ - coordProjFin3 ι y₂ := by
  ext i
  exact inner_sub_right (ι (EuclideanSpace.single i 1)) y₁ y₂

private lemma coordProjFin3_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] H) (a : ℝ) (y : H) :
    coordProjFin3 ι (a • y) = a • coordProjFin3 ι y := by
  ext i
  exact real_inner_smul_right (ι (EuclideanSpace.single i 1)) y a

/-- **Hilbert-space universal step-size impossibility via `LinearIsometry`**: on any complete real
inner product space `H` admitting an ℝ-linear isometric embedding
`ι : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] H` (equivalently, of dimension at least `3`), for all `0 < B`,
`0 < R`, and every `h : ℕ → ℝ`, `¬ AchievesUniversalOptimalSubgradRateOn H B R h`. -/
theorem not_achievesUniversalOptimalSubgradRateOn_of_linearIsometry {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] H) {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (h : ℕ → ℝ) :
    ¬ AchievesUniversalOptimalSubgradRateOn H B R h := by
  intro hH
  apply not_exists_universal_optimal_step_fin3_unit
  refine ⟨fun k ↦ (B / R) * h k, fun N _ f₀ xStar₀ x₀ g₀ _ hsub₀ hb₀ hmin₀ hdist₀ htraj₀ ↦ ?_⟩
  have hBR_pos : 0 < B * R := mul_pos hB hR
  set π : H → EuclideanSpace ℝ (Fin 3) := coordProjFin3 ι
  let f : H → ℝ := fun y ↦ B * R * f₀ ((1 / R) • π y)
  have hlift_subgrad : ∀ (y : H) {u : EuclideanSpace ℝ (Fin 3)},
      u ∈ hilbertSubdiff f₀ ((1 / R) • π y) → B • ι u ∈ hilbertSubdiff f y := by
    intro y u hu
    refine mem_hilbertSubdiff_iff.mpr fun z ↦ ?_
    have hu_le := mem_hilbertSubdiff_iff.mp hu ((1 / R) • π z)
    have hinner : ⟪B • ι u, z - y⟫_ℝ = B * R * ⟪u, (1 / R) • π z - (1 / R) • π y⟫_ℝ := by
      dsimp [π]
      rw [real_inner_smul_left, inner_isometry_eq_coordProjFin3, ← smul_sub,
        real_inner_smul_right, coordProjFin3_sub]
      field_simp [hR.ne']
    dsimp [f]
    nlinarith
  have hsub : IsSubdifferentiableOn Set.univ f :=
    isSubdifferentiableOn_iff.mpr fun y _ ↦ by
      obtain ⟨u, hu⟩ := isSubdifferentiableOn_iff.mp hsub₀ ((1 / R) • π y) (mem_univ _)
      exact ⟨B • ι u, hlift_subgrad y hu⟩
  have hb : HasBoundedSubgradOn Set.univ f B :=
    hasBoundedSubgradOn_iff.mpr fun y _ ξ hξ ↦ by
      set d : H := ξ - ι (π ξ)
      have hπd : π d = 0 := by
        dsimp [d, π]
        rw [coordProjFin3_sub, coordProjFin3_apply_isometry, sub_self]
      have hfd : f (y + d) = f y := by
        dsimp [f, π]
        rw [coordProjFin3_add, show coordProjFin3 ι d = 0 from hπd, add_zero]
      have hξd_le : ⟪ξ, d⟫_ℝ ≤ 0 := by
        have hstep := mem_hilbertSubdiff_iff.mp hξ (y + d)
        rw [add_sub_cancel_left, hfd] at hstep
        linarith
      have hd_sq : ‖d‖ ^ 2 = ⟪ξ, d⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, show d = ξ - ι (π ξ) from rfl, inner_sub_left,
          inner_isometry_eq_coordProjFin3, show coordProjFin3 ι d = 0 from hπd,
          inner_zero_right, sub_zero]
      have hd_zero : d = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hd_sq ▸ hξd_le) (sq_nonneg ‖d‖)))
      have hξ_eq : ξ = ι (π ξ) := sub_eq_zero.mp hd_zero
      have hπξ_mem : (1 / B) • π ξ ∈ hilbertSubdiff f₀ ((1 / R) • π y) := by
        refine mem_hilbertSubdiff_iff.mpr fun v ↦ ?_
        set z : H := y + R • ι (v - (1 / R) • π y)
        have hπz : (1 / R) • π z = v := by
          dsimp [z, π]
          rw [coordProjFin3_add, coordProjFin3_smul, coordProjFin3_apply_isometry, smul_add,
            smul_smul, one_div_mul_cancel hR.ne', one_smul, add_sub_cancel]
        have hstep := mem_hilbertSubdiff_iff.mp hξ z
        have hinner : ⟪ξ, z - y⟫_ℝ = B * R * ⟪(1 / B) • π ξ, v - (1 / R) • π y⟫_ℝ := by
          dsimp [z]
          rw [add_sub_cancel_left, real_inner_smul_right, real_inner_comm,
            inner_isometry_eq_coordProjFin3, real_inner_smul_left, real_inner_comm]
          change R * ⟪π ξ, v - (1 / R) • π y⟫_ℝ =
            B * R * ((1 / B) * ⟪π ξ, v - (1 / R) • π y⟫_ℝ)
          field_simp [hB.ne']
        dsimp [f] at hstep
        rw [hπz, hinner] at hstep
        nlinarith
      have hnorm_le : ‖(1 / B) • π ξ‖ ≤ 1 :=
        hasBoundedSubgradOn_iff.mp hb₀ _ (mem_univ _) _ hπξ_mem
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hnorm_le
      rw [hξ_eq, ι.norm_map]
      have hmul := mul_le_mul_of_nonneg_left hnorm_le hB.le
      rwa [← mul_assoc, mul_one_div_cancel hB.ne', one_mul, mul_one] at hmul
  let xStar : H := R • ι xStar₀
  have hπ_scale : ∀ u : EuclideanSpace ℝ (Fin 3), (1 / R) • π (R • ι u) = u := fun u ↦ by
    dsimp [π]
    rw [coordProjFin3_smul, coordProjFin3_apply_isometry, smul_smul, one_div_mul_cancel hR.ne',
      one_smul]
  have hmin : IsMinOn f Set.univ xStar := fun z _ ↦ by
    dsimp [f, xStar]
    rw [hπ_scale]
    exact mul_le_mul_of_nonneg_left (hmin₀ (mem_univ _)) hBR_pos.le
  let x : ℕ → H := fun k ↦ R • ι (x₀ k)
  let g : ℕ → H := fun k ↦ B • ι (g₀ k)
  have hx1_dist : ‖x 1 - xStar‖ ≤ R := by
    dsimp [x, xStar]
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hR.le, ι.norm_map]
    nlinarith
  have htraj : IsProjSubgradTraj Set.univ f N h x g := by
    obtain ⟨_, hsub_traj, hstep_traj⟩ := isProjSubgradTraj_iff.mp htraj₀
    refine isProjSubgradTraj_iff.mpr ⟨mem_univ _, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · dsimp [x, g]
      have hg₀ := hsub_traj k hk
      rw [← hπ_scale (x₀ k)] at hg₀
      exact hlift_subgrad (R • ι (x₀ k)) hg₀
    · have hs₀ := hstep_traj k hk
      rw [projSubgradStep_univ] at hs₀ ⊢
      dsimp [x, g]
      rw [hs₀, map_sub, map_smul, smul_sub, smul_smul, smul_smul]
      congr 2
      field_simp [hR.ne']
  have hrate := achievesUniversalOptimalSubgradRateOn_iff.mp hH N Set.univ f xStar x g
    isClosed_univ convex_univ hsub hb (mem_univ xStar) hmin hx1_dist htraj
  have hgap : f (x (N + 1)) - f xStar = B * R * (f₀ (x₀ (N + 1)) - f₀ xStar₀) := by
    dsimp [f, x, xStar]
    rw [hπ_scale, hπ_scale]
    ring
  rw [hgap, ← mul_one_div (B * R)] at hrate
  exact le_of_mul_le_mul_left hrate hBR_pos

/-- **Impossibility of a universal step-size sequence on `EuclideanSpace ℝ (Fin 3)`**: for all
`0 < B`, `0 < R`, and every `h : ℕ → ℝ`,
`¬ AchievesUniversalOptimalSubgradRateOn (EuclideanSpace ℝ (Fin 3)) B R h`. -/
theorem not_achievesUniversalOptimalSubgradRateOn_fin3 {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (h : ℕ → ℝ) :
    ¬ AchievesUniversalOptimalSubgradRateOn (EuclideanSpace ℝ (Fin 3)) B R h :=
  not_achievesUniversalOptimalSubgradRateOn_of_linearIsometry LinearIsometry.id hB hR h

private noncomputable def castLELinearIsometry {d : ℕ} (hd : 3 ≤ d) :
    EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.isometryOfInner
    { toFun := fun u ↦ ∑ i : Fin 3, u i • EuclideanSpace.single (Fin.castLE hd i) (1 : ℝ)
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.smul_sum, smul_smul] }
    fun u v ↦ by
      have hsingle : ∀ i j : Fin 3,
          ⟪EuclideanSpace.single (Fin.castLE hd i) (1 : ℝ),
            EuclideanSpace.single (Fin.castLE hd j) (1 : ℝ)⟫_ℝ = if i = j then 1 else 0 := by
        intro i j
        rw [EuclideanSpace.inner_single_left]
        simp [EuclideanSpace.single, PiLp.single_apply, (Fin.castLE_injective hd).eq_iff]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, hsingle]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three, mul_comm]

/-- **Impossibility of a universal step-size sequence on `EuclideanSpace ℝ (Fin d)` (`3 ≤ d`)**:
for every dimension `3 ≤ d`, all `0 < B`, `0 < R`, and every `h : ℕ → ℝ`,
`¬ AchievesUniversalOptimalSubgradRateOn (EuclideanSpace ℝ (Fin d)) B R h`. -/
theorem not_achievesUniversalOptimalSubgradRateOn_euclidean {d : ℕ} (hd : 3 ≤ d) {B R : ℝ}
    (hB : 0 < B) (hR : 0 < R) (h : ℕ → ℝ) :
    ¬ AchievesUniversalOptimalSubgradRateOn (EuclideanSpace ℝ (Fin d)) B R h :=
  not_achievesUniversalOptimalSubgradRateOn_of_linearIsometry (castLELinearIsometry hd) hB hR h

/-- **Complete boundary characterization**: on any complete real inner product space `H` admitting
an ℝ-linear isometric embedding of `EuclideanSpace ℝ (Fin 3)`, for `0 ≤ B` and `0 ≤ R`, a
universal optimal step-size sequence exists if and only if `B = 0` or `R = 0`. -/
theorem exists_achievesUniversalOptimalSubgradRateOn_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] H)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) :
    (∃ h : ℕ → ℝ, AchievesUniversalOptimalSubgradRateOn H B R h) ↔ B = 0 ∨ R = 0 := by
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    exact not_achievesUniversalOptimalSubgradRateOn_of_linearIsometry ι
      (lt_of_le_of_ne hB hne.1.symm) (lt_of_le_of_ne hR hne.2.symm) h hh
  · rintro (rfl | rfl)
    · exact ⟨0, achievesUniversalOptimalSubgradRateOn_zero_left H R 0⟩
    · exact ⟨0, achievesUniversalOptimalSubgradRateOn_zero_right H B⟩

end UniversalImpossibility

end Papers.arxiv_2307_11134
