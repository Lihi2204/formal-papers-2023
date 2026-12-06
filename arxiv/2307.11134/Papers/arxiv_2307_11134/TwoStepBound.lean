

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

/-!
# Two-Step Lower-Bound Constructions for Unconstrained Subgradient Methods

Piecewise linear / max-affine hard instances on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 3)` for two iterations (`N = 2`) of the projected subgradient method
with initial step size `h 1 = 1 / (2 * √2)`, together with the sharp numerical lower bound
`twoStepWorstRate h > 5785 / 10000 > 5775 / 10000 > 1 / √3` precluding any horizon-independent
step-size schedule from attaining `1 / √(N + 1)` across both `N = 1` and `N = 2`.

## Main declarations

- **Two-step worst-case profile**: `Papers.arxiv_2307_11134.twoStepWorstRate`,
  `Papers.arxiv_2307_11134.twoStepWorstRate_def`, `Papers.arxiv_2307_11134.twoStepWorstRate_zero`,
  `Papers.arxiv_2307_11134.twoStepWorstRate_of_le`,
  `Papers.arxiv_2307_11134.twoStepWorstRate_of_gt`.
- **Two-step hard instances**: `Papers.arxiv_2307_11134.exists_twoStep_short_instance`,
  `Papers.arxiv_2307_11134.exists_twoStep_long_instance`,
  `Papers.arxiv_2307_11134.exists_twoStep_instance_fin3`.
- **Sharp numerical lower bounds**: `Papers.arxiv_2307_11134.twoStepWorstRate_gt_5785`,
  `Papers.arxiv_2307_11134.inv_sqrt_three_lt_5775`,
  `Papers.arxiv_2307_11134.inv_sqrt_three_lt_twoStepWorstRate`,
  `Papers.arxiv_2307_11134.exists_twoStep_sub_gt_inv_sqrt_three_fin3`.

## Source correspondence

Read against Section 5.3 (lines 652–732) of
`subgradient-last-arxiv.tex`:
- Lemma 5.2 part (i) (lines 658–684): `Papers.arxiv_2307_11134.exists_twoStep_short_instance`.
- Lemma 5.2 part (ii) (lines 665–719): `Papers.arxiv_2307_11134.exists_twoStep_long_instance`.
- Unified two-step worst-case function `H(h)` and lower bounds `H(h) > 0.5785 > 0.5775 > 1 / √3`
  (lines 721–730, where `o = 0.5785` rounds `min_{h ≥ 0} H(h) ≈ 0.5785828` downward):
  `Papers.arxiv_2307_11134.twoStepWorstRate`,
  `Papers.arxiv_2307_11134.exists_twoStep_instance_fin3`,
  `Papers.arxiv_2307_11134.twoStepWorstRate_gt_5785`,
  `Papers.arxiv_2307_11134.inv_sqrt_three_lt_5775`,
  `Papers.arxiv_2307_11134.inv_sqrt_three_lt_twoStepWorstRate`,
  `Papers.arxiv_2307_11134.exists_twoStep_sub_gt_inv_sqrt_three_fin3`.
-/

public section

open Set Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2307_11134

/-! ### 1. Two-step worst-case rate profile `twoStepWorstRate` -/

/-- Two-step worst-case last-iterate suboptimality profile on `ℝ`:
`1 / √2 - h` when `h ≤ 1 / (8 * √2)`, and `h + 1 / (64 * h) + 16 * h / (1 + 8 * √2 * h) ^ 2`
when `1 / (8 * √2) < h`. -/
@[expose] noncomputable def twoStepWorstRate (h : ℝ) : ℝ :=
  if h ≤ 1 / (8 * Real.sqrt 2) then 1 / Real.sqrt 2 - h
  else h + 1 / (64 * h) + 16 * h / (1 + 8 * Real.sqrt 2 * h) ^ 2

/-- Definitional unfolding of `twoStepWorstRate`. -/
theorem twoStepWorstRate_def (h : ℝ) :
    twoStepWorstRate h =
      if h ≤ 1 / (8 * Real.sqrt 2) then 1 / Real.sqrt 2 - h
      else h + 1 / (64 * h) + 16 * h / (1 + 8 * Real.sqrt 2 * h) ^ 2 := rfl

/-- Evaluation of `twoStepWorstRate h` in the short-step regime `h ≤ 1 / (8 * √2)`. -/
theorem twoStepWorstRate_of_le {h : ℝ} (hh : h ≤ 1 / (8 * Real.sqrt 2)) :
    twoStepWorstRate h = 1 / Real.sqrt 2 - h := by
  rw [twoStepWorstRate_def]
  exact ite_eq_left_iff.mpr fun h' ↦ absurd hh h'

/-- Evaluation of `twoStepWorstRate h` in the long-step regime `1 / (8 * √2) < h`. -/
theorem twoStepWorstRate_of_gt {h : ℝ} (hh : 1 / (8 * Real.sqrt 2) < h) :
    twoStepWorstRate h = h + 1 / (64 * h) + 16 * h / (1 + 8 * Real.sqrt 2 * h) ^ 2 := by
  rw [twoStepWorstRate_def]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le_of_gt hh)

@[simp, grind =] theorem twoStepWorstRate_zero : twoStepWorstRate 0 = (Real.sqrt 2)⁻¹ := by
  rw [twoStepWorstRate_of_le (by positivity), one_div, sub_zero]

/-! ### 2. Shared max-affine and Euclidean inner-product helpers -/

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 := by
  simp [Fin.forall_fin_succ]

private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  simp [Fin.forall_fin_succ]

private lemma inner_single_one_left {n : ℕ} (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℝ), y⟫_ℝ = y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, EuclideanSpace.single, Pi.single_apply]

/-! ### 3. Short-step two-iteration hard instance (`h 2 ≤ 1 / (8 * √2)`) -/

private noncomputable def shortXi (d : ℕ) : Fin 3 → EuclideanSpace ℝ (Fin (d + 2)) :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, 0]

private noncomputable def shortFun (d : ℕ) : EuclideanSpace ℝ (Fin (d + 2)) → ℝ :=
  TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty (fun _ ↦ -1) (shortXi d) (fun _ ↦ 0)

private lemma exists_twoStep_short_instance_succ_succ (d : ℕ) {h : ℕ → ℝ}
    (hh1 : h 1 = 1 / (2 * Real.sqrt 2)) (hh2 : h 2 ≤ 1 / (8 * Real.sqrt 2)) :
    ∃ (f : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (xStar : EuclideanSpace ℝ (Fin (d + 2)))
      (x g : ℕ → EuclideanSpace ℝ (Fin (d + 2))),
      ConvexOn ℝ Set.univ f ∧ IsSubdifferentiableOn Set.univ f ∧
        HasBoundedSubgradOn Set.univ f 1 ∧ IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ ≤ 1 ∧
        IsProjSubgradTraj Set.univ f 2 h x g ∧ f (x 3) - f xStar = 1 / Real.sqrt 2 - h 2 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let e₀ : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 1 1
  have hξ_norm : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ‖shortXi d j‖ ≤ 1 := by
    intro j _; revert j; refine forall_fin3.mpr ⟨?_, ?_, ?_⟩ <;> simp [shortXi]
  have h0_act :=
    maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (-1 : ℝ))
      (shortXi d) (fun _ ↦ 0) (x := (0 : EuclideanSpace ℝ (Fin (d + 2)))) (i := 2)
      (Finset.mem_univ 2) (by
        intro j _; revert j; refine forall_fin3.mpr ⟨?_, ?_, ?_⟩ <;> simp [shortXi])
  have hf0 : shortFun d 0 = -1 := by
    rw [shortFun, h0_act.1]; simp [shortXi]
  have hmin : IsMinOn (shortFun d) Set.univ 0 := by
    rw [isMinOn_iff_zero_mem_subdiffOn (mem_univ 0), shortFun]
    have hsub := mem_subdiffOn_maxAffineFun_of_mem_activeMaxAffineSet
      Finset.univ_nonempty (fun _ ↦ (-1 : ℝ)) (shortXi d) (fun _ ↦ 0)
      (mem_univ (0 : EuclideanSpace ℝ (Fin (d + 2)))) h0_act.2
    simpa [shortXi] using hsub
  set c : ℝ := 1 / Real.sqrt 2
  set x₁ : EuclideanSpace ℝ (Fin (d + 2)) := c • e₀ + c • e₁
  set x₂ : EuclideanSpace ℝ (Fin (d + 2)) := x₁ - h 1 • e₀
  set x₃ : EuclideanSpace ℝ (Fin (d + 2)) := x₂ - h 2 • e₁
  let x : ℕ → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun k ↦ if k = 1 then x₁ else if k = 2 then x₂ else x₃
  let g : ℕ → EuclideanSpace ℝ (Fin (d + 2)) := fun k ↦ if k = 1 then e₀ else e₁
  have hx₁_norm : ‖x₁‖ ≤ 1 := by
    have hinner : ⟪x₁, x₁⟫_ℝ = 1 := by
      rw [show x₁ = c • e₀ + c • e₁ from rfl, inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, real_inner_smul_right, e₀, e₁, inner_single_one_left,
        EuclideanSpace.single, PiLp.single_apply, zero_ne_one, one_ne_zero, ↓reduceIte]
      dsimp [c]; field_simp [hsqrt2_pos.ne']; linarith [hsqrt2_sq]
    rw [norm_eq_sqrt_real_inner, hinner, Real.sqrt_one]
  have hx₁0 : x₁ 0 = c := by simp [x₁, e₀, e₁, EuclideanSpace.single]
  have hx₁1 : x₁ 1 = c := by simp [x₁, e₀, e₁, EuclideanSpace.single]
  have hx₂0 : x₂ 0 = c - h 1 := by simp [x₂, hx₁0, e₀, EuclideanSpace.single]
  have hx₂1 : x₂ 1 = c := by simp [x₂, hx₁1, e₀, EuclideanSpace.single]
  have hx₃0 : x₃ 0 = c - h 1 := by simp [x₃, hx₂0, e₁, EuclideanSpace.single]
  have hx₃1 : x₃ 1 = c - h 2 := by simp [x₃, hx₂1, e₁, EuclideanSpace.single]
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hh1_nn : 0 ≤ h 1 := by rw [hh1]; positivity
  have hx₁_act :=
    maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (-1 : ℝ))
      (shortXi d) (fun _ ↦ 0) (x := x₁) (i := 0) (Finset.mem_univ 0) (by
        intro j _; revert j; refine forall_fin3.mpr ⟨?_, ?_, ?_⟩ <;>
          simp [shortXi, inner_single_one_left, hx₁0, hx₁1, hc_nn])
  have hx₂_act :=
    maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (-1 : ℝ))
      (shortXi d) (fun _ ↦ 0) (x := x₂) (i := 1) (Finset.mem_univ 1) (by
        intro j _; revert j; refine forall_fin3.mpr ⟨?_, ?_, ?_⟩
        · have hle : -1 + (c - h 1) ≤ -1 + c := by linarith
          simpa [shortXi, inner_single_one_left, hx₂0, hx₂1] using hle
        · simp [shortXi, inner_single_one_left]
        · simpa [shortXi, inner_single_one_left, hx₂1] using hc_nn)
  have hx₃_act :=
    maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (-1 : ℝ))
      (shortXi d) (fun _ ↦ 0) (x := x₃) (i := 1) (Finset.mem_univ 1) (by
        have hh2_le_h1 : h 2 ≤ h 1 := by
          rw [hh1]; refine hh2.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hh2_le_c : h 2 ≤ c := by
          dsimp [c]; refine hh2.trans ?_
          rw [div_le_div_iff₀ (by positivity) hsqrt2_pos]; linarith
        intro j _; revert j; refine forall_fin3.mpr ⟨?_, ?_, ?_⟩
        · have hle : -1 + (c - h 1) ≤ -1 + (c - h 2) := by linarith
          simpa [shortXi, inner_single_one_left, hx₃0, hx₃1] using hle
        · simp [shortXi, inner_single_one_left]
        · have hle : (-1 : ℝ) ≤ -1 + (c - h 2) := by linarith
          simpa [shortXi, inner_single_one_left, hx₃1] using hle)
  have htraj : IsProjSubgradTraj Set.univ (shortFun d) 2 h x g := by
    refine isProjSubgradTraj_iff.mpr ⟨mem_univ _, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rcases (show k = 1 ∨ k = 2 by have := Finset.mem_Icc.mp hk; omega) with rfl | rfl
      · simpa [x, g, shortFun, shortXi, e₀] using
          mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet Finset.univ_nonempty
            (fun _ ↦ (-1 : ℝ)) (shortXi d) (fun _ ↦ 0) hx₁_act.2
      · simpa [x, g, shortFun, shortXi, e₁] using
          mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet Finset.univ_nonempty
            (fun _ ↦ (-1 : ℝ)) (shortXi d) (fun _ ↦ 0) hx₂_act.2
    · rcases (show k = 1 ∨ k = 2 by have := Finset.mem_Icc.mp hk; omega) with rfl | rfl <;>
        simp [x, g, x₂, x₃, projSubgradStep_univ]
  have hfx₃ : shortFun d x₃ = -1 + (1 / Real.sqrt 2 - h 2) := by
    rw [shortFun, hx₃_act.1]
    simp [shortXi, inner_single_one_left, hx₃1, c]
  refine ⟨shortFun d, 0, x, g,
    TauCeti.convexOn_maxAffineFun Finset.univ_nonempty _ _ _,
    isSubdifferentiableOn_maxAffineFun Finset.univ_nonempty _ _ _ Set.univ,
    hasBoundedSubgradOn_univ_maxAffineFun Finset.univ_nonempty _ _ _ zero_le_one hξ_norm,
    hmin, by simpa [x] using hx₁_norm, htraj, ?_⟩
  have hx3_eq : x 3 = x₃ := by simp [x]
  rw [hx3_eq, hfx₃, hf0]; ring

/-- **Two-step short-step lower-bound instance on `EuclideanSpace ℝ (Fin 2)`**: for any step-size
sequence `h : ℕ → ℝ` with `h 1 = 1 / (2 * √2)` and `h 2 ≤ 1 / (8 * √2)`, there exist a globally
convex subdifferentiable function `f` with `1`-bounded subgradients on `Set.univ`, a global
minimizer `xStar`, and a two-step subgradient trajectory `(x, g)` with `‖x 1 - xStar‖ ≤ 1` and
`f (x 3) - f xStar = 1 / √2 - h 2`. -/
theorem exists_twoStep_short_instance {h : ℕ → ℝ} (hh1 : h 1 = 1 / (2 * Real.sqrt 2))
    (hh2 : h 2 ≤ 1 / (8 * Real.sqrt 2)) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (x g : ℕ → EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ Set.univ f ∧ IsSubdifferentiableOn Set.univ f ∧
        HasBoundedSubgradOn Set.univ f 1 ∧ IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ ≤ 1 ∧
        IsProjSubgradTraj Set.univ f 2 h x g ∧ f (x 3) - f xStar = 1 / Real.sqrt 2 - h 2 :=
  exists_twoStep_short_instance_succ_succ 0 hh1 hh2

/-! ### 4. Long-step two-iteration hard instance (`1 / (8 * √2) < h 2`) -/

private def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private lemma inner_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪vec3 a₁ b₁ c₁, vec3 a₂ b₂ c₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [vec3, dotProduct, Fin.sum_univ_three, mul_comm]

private lemma norm_vec3_eq_one {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖vec3 a b c‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_vec3]
  have h1 : a * a + b * b + c * c = 1 := by linear_combination h
  rw [h1, Real.sqrt_one]

private noncomputable def longGamma (t : ℝ) : ℝ :=
  32 * t / (1 + 8 * Real.sqrt 2 * t) ^ 2

private noncomputable def longXi1 (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (longGamma t) (-Real.sqrt (1 - (longGamma t) ^ 2)) 0

private noncomputable def longXi2 (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (longGamma t) (Real.sqrt (1 - (longGamma t) ^ 2) / (8 * Real.sqrt 2 * t))
    (-Real.sqrt ((1 - (longGamma t) ^ 2) * (1 - 1 / (128 * t ^ 2))))

private noncomputable def longXi3 (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (longGamma t) (Real.sqrt (1 - (longGamma t) ^ 2) / (8 * Real.sqrt 2 * t))
    (Real.sqrt ((1 - (longGamma t) ^ 2) * (1 - 1 / (128 * t ^ 2))))

private noncomputable def longXi (t : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![0, longXi1 t, longXi2 t, longXi3 t]

private noncomputable def longFun (t : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty (fun _ ↦ 0) (longXi t) (fun _ ↦ 0)

private lemma longGamma_bounds {t : ℝ} (ht : 1 / (8 * Real.sqrt 2) < t) :
    0 < t ∧ 0 < longGamma t ∧ longGamma t < 1 ∧ 0 < 1 - (longGamma t) ^ 2 ∧
      0 < 1 - 1 / (128 * t ^ 2) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_gt_one : 1 < Real.sqrt 2 := by nlinarith [hsqrt2_pos, hsqrt2_sq]
  have ht_pos : 0 < t := lt_trans (by positivity) ht
  have hu_gt : 1 < 8 * Real.sqrt 2 * t := by rwa [div_lt_iff₀ (by positivity), mul_comm] at ht
  have h128_gt : 1 < 128 * t ^ 2 := by
    have hsq : (8 * Real.sqrt 2 * t) ^ 2 = 128 * t ^ 2 := by
      calc (8 * Real.sqrt 2 * t) ^ 2 = 64 * Real.sqrt 2 ^ 2 * t ^ 2 := by ring
        _ = 128 * t ^ 2 := by rw [hsqrt2_sq]; ring
    nlinarith [hu_gt, hsq]
  have h1_sub_inv_pos : 0 < 1 - 1 / (128 * t ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact h128_gt
  have hγ_pos : 0 < longGamma t := by rw [longGamma]; positivity
  have hγ_lt_one : longGamma t < 1 := by
    rw [longGamma, div_lt_one (by positivity)]
    have h4u : 4 * (8 * Real.sqrt 2 * t) ≤ (1 + 8 * Real.sqrt 2 * t) ^ 2 := by
      nlinarith [sq_nonneg (8 * Real.sqrt 2 * t - 1)]
    nlinarith [mul_lt_mul_of_pos_right hsqrt2_gt_one (show 0 < 32 * t by positivity)]
  exact ⟨ht_pos, hγ_pos, hγ_lt_one, by nlinarith [hγ_pos, hγ_lt_one], h1_sub_inv_pos⟩

private lemma longXi_norm_le_one {t : ℝ} (ht : 1 / (8 * Real.sqrt 2) < t) :
    ∀ j ∈ (Finset.univ : Finset (Fin 4)), ‖longXi t j‖ ≤ 1 := by
  obtain ⟨ht_pos, -, -, h1_γ, h1_inv⟩ := longGamma_bounds ht
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_sq : Real.sqrt (1 - (longGamma t) ^ 2) ^ 2 = 1 - (longGamma t) ^ 2 :=
    Real.sq_sqrt h1_γ.le
  have hr_sq : Real.sqrt ((1 - (longGamma t) ^ 2) * (1 - 1 / (128 * t ^ 2))) ^ 2 =
      (1 - (longGamma t) ^ 2) * (1 - 1 / (128 * t ^ 2)) :=
    Real.sq_sqrt (mul_nonneg h1_γ.le h1_inv.le)
  have hs_div_sq : (Real.sqrt (1 - (longGamma t) ^ 2) / (8 * Real.sqrt 2 * t)) ^ 2 =
      (1 - (longGamma t) ^ 2) / (128 * t ^ 2) := by
    rw [div_pow, hs_sq, show (8 * Real.sqrt 2 * t) ^ 2 = 64 * Real.sqrt 2 ^ 2 * t ^ 2 by ring,
      hsqrt2_sq]; ring
  have hn1 : ‖longXi1 t‖ = 1 := by rw [longXi1]; exact norm_vec3_eq_one (by nlinarith [hs_sq])
  have hn2 : ‖longXi2 t‖ = 1 := by
    rw [longXi2]; refine norm_vec3_eq_one ?_
    rw [neg_sq, hs_div_sq, hr_sq]; field_simp [ht_pos.ne']; ring
  have hn3 : ‖longXi3 t‖ = 1 := by
    rw [longXi3]; refine norm_vec3_eq_one ?_
    rw [hs_div_sq, hr_sq]; field_simp [ht_pos.ne']; ring
  intro j _; revert j; refine forall_fin4.mpr ⟨?_, ?_, ?_, ?_⟩ <;> simp [longXi, hn1, hn2, hn3]

private lemma longXi_inner_identities {t : ℝ} (ht : 1 / (8 * Real.sqrt 2) < t) :
    let γ := longGamma t
    let e₁ := vec3 1 0 0
    ⟪longXi1 t, e₁⟫_ℝ = γ ∧ ⟪longXi2 t, e₁⟫_ℝ = γ ∧ ⟪longXi3 t, e₁⟫_ℝ = γ ∧
      ⟪longXi1 t, longXi1 t⟫_ℝ = 1 ∧ ⟪longXi2 t, longXi2 t⟫_ℝ = 1 ∧
      ⟪longXi2 t, longXi1 t⟫_ℝ = γ ^ 2 - (1 - γ ^ 2) / (8 * Real.sqrt 2 * t) ∧
      ⟪longXi3 t, longXi1 t⟫_ℝ = γ ^ 2 - (1 - γ ^ 2) / (8 * Real.sqrt 2 * t) ∧
      ⟪longXi1 t, longXi2 t⟫_ℝ = γ ^ 2 - (1 - γ ^ 2) / (8 * Real.sqrt 2 * t) ∧
      ⟪longXi3 t, longXi2 t⟫_ℝ = 2 * γ ^ 2 - 1 + (1 - γ ^ 2) / (64 * t ^ 2) := by
  obtain ⟨ht_pos, -, -, h1_γ, h1_inv⟩ := longGamma_bounds ht
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt (1 - (longGamma t) ^ 2)
  set r := Real.sqrt ((1 - (longGamma t) ^ 2) * (1 - 1 / (128 * t ^ 2)))
  have hs_sq : s ^ 2 = 1 - (longGamma t) ^ 2 := Real.sq_sqrt h1_γ.le
  have hr_sq : r ^ 2 = (1 - (longGamma t) ^ 2) * (1 - 1 / (128 * t ^ 2)) :=
    Real.sq_sqrt (mul_nonneg h1_γ.le h1_inv.le)
  have hs_div_sq : (s / (8 * Real.sqrt 2 * t)) ^ 2 = (1 - (longGamma t) ^ 2) / (128 * t ^ 2) := by
    rw [div_pow, hs_sq, show (8 * Real.sqrt 2 * t) ^ 2 = 64 * Real.sqrt 2 ^ 2 * t ^ 2 by ring,
      hsqrt2_sq]; ring
  have h21 : ⟪longXi2 t, longXi1 t⟫_ℝ =
      (longGamma t) ^ 2 - (1 - (longGamma t) ^ 2) / (8 * Real.sqrt 2 * t) := by
    rw [longXi2, longXi1, inner_vec3]
    change longGamma t * longGamma t + s / (8 * Real.sqrt 2 * t) * -s + -r * 0 = _
    rw [show s / (8 * Real.sqrt 2 * t) * -s = -(s ^ 2 / (8 * Real.sqrt 2 * t)) by ring, hs_sq]
    ring
  refine ⟨by simp [longXi1, inner_vec3], by simp [longXi2, inner_vec3],
    by simp [longXi3, inner_vec3], ?_, ?_, h21, ?_, by rw [real_inner_comm, h21], ?_⟩
  · rw [longXi1, inner_vec3]
    change longGamma t * longGamma t + -s * -s + 0 * 0 = 1
    nlinarith [hs_sq]
  · rw [longXi2, inner_vec3]
    change longGamma t * longGamma t +
      s / (8 * Real.sqrt 2 * t) * (s / (8 * Real.sqrt 2 * t)) + -r * -r = 1
    rw [show s / (8 * Real.sqrt 2 * t) * (s / (8 * Real.sqrt 2 * t)) =
      (s / (8 * Real.sqrt 2 * t)) ^ 2 by ring, hs_div_sq, show -r * -r = r ^ 2 by ring, hr_sq]
    field_simp [ht_pos.ne']; ring
  · rw [longXi3, longXi1, inner_vec3]
    change longGamma t * longGamma t + s / (8 * Real.sqrt 2 * t) * -s + r * 0 = _
    rw [show s / (8 * Real.sqrt 2 * t) * -s = -(s ^ 2 / (8 * Real.sqrt 2 * t)) by ring, hs_sq]
    ring
  · rw [longXi3, longXi2, inner_vec3]
    change longGamma t * longGamma t +
      s / (8 * Real.sqrt 2 * t) * (s / (8 * Real.sqrt 2 * t)) + r * -r = _
    rw [show s / (8 * Real.sqrt 2 * t) * (s / (8 * Real.sqrt 2 * t)) =
      (s / (8 * Real.sqrt 2 * t)) ^ 2 by ring, hs_div_sq, show r * -r = -(r ^ 2) by ring, hr_sq]
    field_simp [ht_pos.ne']; ring

/-- **Two-step long-step lower-bound instance on `EuclideanSpace ℝ (Fin 3)`**: for any step-size
sequence `h : ℕ → ℝ` with `h 1 = 1 / (2 * √2)` and `1 / (8 * √2) < h 2`, there exist a globally
convex subdifferentiable function `f` with `1`-bounded subgradients on `Set.univ`, a global
minimizer `xStar`, and a two-step subgradient trajectory `(x, g)` with `‖x 1 - xStar‖ ≤ 1` and
`f (x 3) - f xStar = h 2 + 1 / (64 * h 2) + 16 * h 2 / (1 + 8 * √2 * h 2) ^ 2`. -/
theorem exists_twoStep_long_instance {h : ℕ → ℝ} (hh1 : h 1 = 1 / (2 * Real.sqrt 2))
    (hh2 : 1 / (8 * Real.sqrt 2) < h 2) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (xStar : EuclideanSpace ℝ (Fin 3))
      (x g : ℕ → EuclideanSpace ℝ (Fin 3)),
      ConvexOn ℝ Set.univ f ∧ IsSubdifferentiableOn Set.univ f ∧
        HasBoundedSubgradOn Set.univ f 1 ∧ IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ ≤ 1 ∧
        IsProjSubgradTraj Set.univ f 2 h x g ∧
        f (x 3) - f xStar = h 2 + 1 / (64 * h 2) + 16 * h 2 / (1 + 8 * Real.sqrt 2 * h 2) ^ 2 := by
  set t : ℝ := h 2
  obtain ⟨ht_pos, hγ_pos, hγ_lt_one, h1_γ, h1_inv⟩ := longGamma_bounds hh2
  obtain ⟨hip_1e, hip_2e, hip_3e, hip_11, hip_22, hip_21, hip_31, hip_12, hip_32⟩ :=
    longXi_inner_identities hh2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_gt_one : 1 < Real.sqrt 2 := by nlinarith [hsqrt2_pos, hsqrt2_sq]
  have h0_act :=
    maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
      (longXi t) (fun _ ↦ 0) (x := (0 : EuclideanSpace ℝ (Fin 3))) (i := 0) (Finset.mem_univ 0) (by
        intro j _; simp)
  have hf0 : longFun t 0 = 0 := by rw [longFun, h0_act.1]; simp
  have hmin : IsMinOn (longFun t) Set.univ 0 := by
    rw [isMinOn_iff_zero_mem_subdiffOn (mem_univ 0), longFun]
    simpa [longXi] using mem_subdiffOn_maxAffineFun_of_mem_activeMaxAffineSet Finset.univ_nonempty
      (fun _ ↦ (0 : ℝ)) (longXi t) (fun _ ↦ 0) (mem_univ (0 : EuclideanSpace ℝ (Fin 3))) h0_act.2
  set z₁ : EuclideanSpace ℝ (Fin 3) := vec3 1 0 0
  set z₂ : EuclideanSpace ℝ (Fin 3) := z₁ - h 1 • longXi1 t
  set z₃ : EuclideanSpace ℝ (Fin 3) := z₂ - t • longXi2 t
  have hz₁_norm : ‖z₁‖ ≤ 1 := le_of_eq (norm_vec3_eq_one (by ring))
  have hz₁_act :=
    maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
      (longXi t) (fun _ ↦ 0) (x := z₁) (i := 1) (Finset.mem_univ 1) (by
        intro j _; revert j; refine forall_fin4.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [longXi, z₁, hip_1e, hip_2e, hip_3e, hγ_pos.le])
  set γ : ℝ := longGamma t
  have hz₂_2 : ⟪longXi2 t, z₂⟫_ℝ = γ - γ ^ 2 / (2 * Real.sqrt 2) + (1 - γ ^ 2) / (32 * t) := by
    rw [show z₂ = z₁ - h 1 • longXi1 t from rfl, inner_sub_right, real_inner_smul_right,
      hip_2e, hip_21, hh1]
    field_simp [ht_pos.ne', hsqrt2_pos.ne']; ring_nf; rw [hsqrt2_sq]; ring
  have hz₂_3 : ⟪longXi3 t, z₂⟫_ℝ = ⟪longXi2 t, z₂⟫_ℝ := by
    rw [show z₂ = z₁ - h 1 • longXi1 t from rfl, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, hip_3e, hip_2e, hip_31, hip_21]
  have hz₂_act :=
    maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
      (longXi t) (fun _ ↦ 0) (x := z₂) (i := 2) (Finset.mem_univ 2) (by
        have hz₂_1 : ⟪longXi1 t, z₂⟫_ℝ = γ - 1 / (2 * Real.sqrt 2) := by
          rw [show z₂ = z₁ - h 1 • longXi1 t from rfl, inner_sub_right, real_inner_smul_right,
            hip_1e, hip_11, hh1, mul_one]
        have hz₂_pos : 0 ≤ ⟪longXi2 t, z₂⟫_ℝ := by
          rw [hz₂_2, show γ - γ ^ 2 / (2 * Real.sqrt 2) = γ * (1 - γ / (2 * Real.sqrt 2)) by ring]
          have hlt : γ / (2 * Real.sqrt 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith [hγ_lt_one, hsqrt2_gt_one]
          exact add_nonneg (mul_nonneg hγ_pos.le (sub_nonneg.mpr hlt.le)) (by positivity)
        have hz₂_1_le : ⟪longXi1 t, z₂⟫_ℝ ≤ ⟪longXi2 t, z₂⟫_ℝ := by
          have hdiff : ⟪longXi2 t, z₂⟫_ℝ - ⟪longXi1 t, z₂⟫_ℝ =
              (1 - γ ^ 2) * (1 / (2 * Real.sqrt 2) + 1 / (32 * t)) := by
            rw [hz₂_2, hz₂_1]; ring
          linarith [show 0 ≤ (1 - γ ^ 2) * (1 / (2 * Real.sqrt 2) + 1 / (32 * t)) by positivity]
        intro j _; revert j; refine forall_fin4.mpr ⟨?_, ?_, ?_, ?_⟩
        · simpa [longXi] using hz₂_pos
        · simpa [longXi] using hz₂_1_le
        · simp [longXi]
        · simpa [longXi] using hz₂_3.le)
  have hz₃_3 : ⟪longXi3 t, z₃⟫_ℝ =
      t + 1 / (64 * t) + 16 * t / (1 + 8 * Real.sqrt 2 * t) ^ 2 := by
    have hkey : 1 / (2 * Real.sqrt 2) + 2 * t + 1 / (64 * t) =
        (1 + 8 * Real.sqrt 2 * t) ^ 2 / (64 * t) := by
      field_simp [ht_pos.ne', hsqrt2_pos.ne']; ring_nf
      rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hsqrt2_sq]; ring
    have hexp : ⟪longXi3 t, z₃⟫_ℝ =
        t + 1 / (64 * t) + γ - γ ^ 2 * (1 / (2 * Real.sqrt 2) + 2 * t + 1 / (64 * t)) := by
      rw [show z₃ = z₂ - t • longXi2 t from rfl, inner_sub_right, real_inner_smul_right,
        hz₂_3, hz₂_2, hip_32]
      field_simp [ht_pos.ne', hsqrt2_pos.ne']; ring
    have hdenom_pos : 0 < 1 + 8 * Real.sqrt 2 * t := by positivity
    have hγ2 : γ ^ 2 * ((1 + 8 * Real.sqrt 2 * t) ^ 2 / (64 * t)) =
        16 * t / (1 + 8 * Real.sqrt 2 * t) ^ 2 := by
      dsimp [γ, longGamma]; field_simp [ht_pos.ne', hdenom_pos.ne']; ring
    rw [hexp, hkey, hγ2]; dsimp [γ, longGamma]; ring
  have hz₃_act :=
    maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
      (longXi t) (fun _ ↦ 0) (x := z₃) (i := 3) (Finset.mem_univ 3) (by
      have hz₃_pos : 0 ≤ ⟪longXi3 t, z₃⟫_ℝ := by rw [hz₃_3]; positivity
      have hz₃_2_le : ⟪longXi2 t, z₃⟫_ℝ ≤ ⟪longXi3 t, z₃⟫_ℝ := by
        have hdiff : ⟪longXi3 t, z₃⟫_ℝ - ⟪longXi2 t, z₃⟫_ℝ =
            2 * t * ((1 - γ ^ 2) * (1 - 1 / (128 * t ^ 2))) := by
          rw [show z₃ = z₂ - t • longXi2 t from rfl, inner_sub_right (longXi3 t),
            inner_sub_right (longXi2 t), real_inner_smul_right, real_inner_smul_right,
            hz₂_3, hip_32, hip_22]
          field_simp [ht_pos.ne']; ring
        linarith [show 0 ≤ 2 * t * ((1 - γ ^ 2) * (1 - 1 / (128 * t ^ 2))) by positivity]
      have hz₃_1_le : ⟪longXi1 t, z₃⟫_ℝ ≤ ⟪longXi3 t, z₃⟫_ℝ := by
        have hz₃_1 : ⟪longXi1 t, z₃⟫_ℝ =
            γ - 3 / (8 * Real.sqrt 2) - γ ^ 2 * (t + 1 / (8 * Real.sqrt 2)) := by
          rw [show z₃ = (z₁ - h 1 • longXi1 t) - t • longXi2 t from rfl,
            inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
            hip_1e, hip_11, hip_12, hh1]
          field_simp [ht_pos.ne', hsqrt2_pos.ne']; ring
        have hz₃_3_γ : ⟪longXi3 t, z₃⟫_ℝ = t + 1 / (64 * t) + γ / 2 := by
          rw [hz₃_3]; dsimp [γ, longGamma]; ring
        have hamgm : 1 / 4 ≤ t + 1 / (64 * t) := by
          have hid : t + 1 / (64 * t) - 1 / 4 = (8 * t - 1) ^ 2 / (64 * t) := by
            field_simp [ht_pos.ne']; ring
          linarith [show 0 ≤ (8 * t - 1) ^ 2 / (64 * t) by positivity]
        have h38 : (1 : ℝ) / 4 < 3 / (8 * Real.sqrt 2) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [hsqrt2_pos, hsqrt2_sq]
        have hγ_nn : 0 ≤ γ ^ 2 * (t + 1 / (8 * Real.sqrt 2)) := by positivity
        linarith [hz₃_1, hz₃_3_γ, hamgm, h38, hγ_lt_one, hγ_nn]
      intro j _; revert j; refine forall_fin4.mpr ⟨?_, ?_, ?_, ?_⟩
      · simpa [longXi] using hz₃_pos
      · simpa [longXi] using hz₃_1_le
      · simpa [longXi] using hz₃_2_le
      · simp [longXi])
  let x : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ if k = 1 then z₁ else if k = 2 then z₂ else z₃
  let g : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ if k = 1 then longXi1 t else longXi2 t
  have htraj : IsProjSubgradTraj Set.univ (longFun t) 2 h x g := by
    refine isProjSubgradTraj_iff.mpr ⟨mem_univ _, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rcases (show k = 1 ∨ k = 2 by have := Finset.mem_Icc.mp hk; omega) with rfl | rfl
      · simpa [x, g, longFun, longXi] using
          mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet
            Finset.univ_nonempty (fun _ ↦ (0 : ℝ)) (longXi t) (fun _ ↦ 0) hz₁_act.2
      · simpa [x, g, longFun, longXi] using
          mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet
            Finset.univ_nonempty (fun _ ↦ (0 : ℝ)) (longXi t) (fun _ ↦ 0) hz₂_act.2
    · rcases (show k = 1 ∨ k = 2 by have := Finset.mem_Icc.mp hk; omega) with rfl | rfl <;>
        simp [x, g, z₂, z₃, t, projSubgradStep_univ]
  have hfz₃ : longFun t z₃ = t + 1 / (64 * t) + 16 * t / (1 + 8 * Real.sqrt 2 * t) ^ 2 := by
    rw [longFun, hz₃_act.1]; simpa [longXi] using hz₃_3
  refine ⟨longFun t, 0, x, g,
    TauCeti.convexOn_maxAffineFun Finset.univ_nonempty _ _ _,
    isSubdifferentiableOn_maxAffineFun Finset.univ_nonempty _ _ _ Set.univ,
    hasBoundedSubgradOn_univ_maxAffineFun Finset.univ_nonempty _ _ _ zero_le_one
      (longXi_norm_le_one hh2),
    hmin, by simpa [x] using hz₁_norm, htraj, ?_⟩
  have hx3_eq : x 3 = z₃ := by simp [x]
  rw [hx3_eq, hfz₃, hf0, sub_zero]

/-! ### 5. Unified `EuclideanSpace ℝ (Fin 3)` instance and sharp numerical lower bounds -/

/-- **Unified two-step lower-bound instance on `EuclideanSpace ℝ (Fin 3)`**: for every step-size
sequence `h : ℕ → ℝ` with `h 1 = 1 / (2 * √2)` (for arbitrary `h 2 : ℝ`), there exist a globally
convex subdifferentiable function `f` with `1`-bounded subgradients on `Set.univ`, a global
minimizer `xStar`, and a two-step subgradient trajectory `(x, g)` with `‖x 1 - xStar‖ ≤ 1` and
`f (x 3) - f xStar = twoStepWorstRate (h 2)`. -/
theorem exists_twoStep_instance_fin3 {h : ℕ → ℝ} (hh1 : h 1 = 1 / (2 * Real.sqrt 2)) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (xStar : EuclideanSpace ℝ (Fin 3))
      (x g : ℕ → EuclideanSpace ℝ (Fin 3)),
      ConvexOn ℝ Set.univ f ∧ IsSubdifferentiableOn Set.univ f ∧
        HasBoundedSubgradOn Set.univ f 1 ∧ IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ ≤ 1 ∧
        IsProjSubgradTraj Set.univ f 2 h x g ∧ f (x 3) - f xStar = twoStepWorstRate (h 2) := by
  by_cases hh2 : h 2 ≤ 1 / (8 * Real.sqrt 2)
  · rw [twoStepWorstRate_of_le hh2]
    exact exists_twoStep_short_instance_succ_succ 1 hh1 hh2
  · have hh2_gt : 1 / (8 * Real.sqrt 2) < h 2 := lt_of_not_ge hh2
    rw [twoStepWorstRate_of_gt hh2_gt]
    exact exists_twoStep_long_instance hh1 hh2_gt

/-- Sharp rational lower bound `(5785 : ℝ) / 10000 < twoStepWorstRate h` valid for all `h : ℝ`. -/
theorem twoStepWorstRate_gt_5785 (h : ℝ) : (5785 : ℝ) / 10000 < twoStepWorstRate h := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8sqrt2_pos : 0 < 8 * Real.sqrt 2 := by positivity
  by_cases hh : h ≤ 1 / (8 * Real.sqrt 2)
  · rw [twoStepWorstRate_of_le hh]
    have h78 : 7 / (8 * Real.sqrt 2) ≤ 1 / Real.sqrt 2 - h := by
      have hid : 1 / Real.sqrt 2 - 1 / (8 * Real.sqrt 2) = 7 / (8 * Real.sqrt 2) := by
        field_simp [hsqrt2_pos.ne']; ring
      linarith
    have hlt : (5785 : ℝ) / 10000 < 7 / (8 * Real.sqrt 2) := by
      rw [lt_div_iff₀ h8sqrt2_pos]
      have hsq : ((5785 : ℝ) / 10000 * (8 * Real.sqrt 2)) ^ 2 < 7 ^ 2 := by
        rw [show ((5785 : ℝ) / 10000 * (8 * Real.sqrt 2)) ^ 2 =
          (5785 / 10000) ^ 2 * 64 * Real.sqrt 2 ^ 2 by ring, hsqrt2_sq]
        norm_num
      nlinarith [show 0 ≤ (5785 : ℝ) / 10000 * (8 * Real.sqrt 2) by positivity]
    exact hlt.trans_le h78
  · have hh_gt : 1 / (8 * Real.sqrt 2) < h := lt_of_not_ge hh
    rw [twoStepWorstRate_of_gt hh_gt]
    have hh_pos : 0 < h := lt_trans (by positivity) hh_gt
    set u : ℝ := 8 * Real.sqrt 2 * h
    have hu_gt : 1 < u := by dsimp [u]; rwa [div_lt_iff₀ h8sqrt2_pos, mul_comm] at hh_gt
    have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt
    have h1u_pos : 0 < 1 + u := by linarith
    have hrew : (h + 1 / (64 * h) + 16 * h / (1 + 8 * Real.sqrt 2 * h) ^ 2) * (8 * Real.sqrt 2) =
        u + 2 / u + 16 * u / (1 + u) ^ 2 := by
      dsimp [u]; field_simp [hh_pos.ne', hsqrt2_pos.ne', h1u_pos.ne']
      rw [show (Real.sqrt 2) ^ 2 = 2 from hsqrt2_sq]; ring
    have hpoly : 1309 * u * (1 + u) ^ 2 <
        200 * (u ^ 2 * (1 + u) ^ 2 + 2 * (1 + u) ^ 2 + 16 * u ^ 2) := by
      have hid : 200 * (u ^ 2 * (1 + u) ^ 2 + 2 * (1 + u) ^ 2 + 16 * u ^ 2) -
          1309 * u * (1 + u) ^ 2 =
          (5 * u - 11) ^ 2 * (u * (8 * u - 29 / 25)) +
            (16 / 25) * (135 * (u - 32 / 15) ^ 2 + 53 / 5) := by ring
      have hnn1 : 0 ≤ (5 * u - 11) ^ 2 * (u * (8 * u - 29 / 25)) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg hu_pos.le (by linarith))
      linarith [hid, hnn1, sq_nonneg (u - 32 / 15)]
    have h6545 : (6545 : ℝ) / 1000 < u + 2 / u + 16 * u / (1 + u) ^ 2 := by
      have hfrac : u + 2 / u + 16 * u / (1 + u) ^ 2 =
          (u ^ 2 * (1 + u) ^ 2 + 2 * (1 + u) ^ 2 + 16 * u ^ 2) / (u * (1 + u) ^ 2) := by
        field_simp [hu_pos.ne', h1u_pos.ne']
      rw [hfrac, show (6545 : ℝ) / 1000 = 1309 / 200 by norm_num,
        div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have h5785_mul : (5785 : ℝ) / 10000 * (8 * Real.sqrt 2) < 6545 / 1000 := by
      have hsq : ((5785 : ℝ) / 10000 * (8 * Real.sqrt 2)) ^ 2 < ((6545 : ℝ) / 1000) ^ 2 := by
        rw [show ((5785 : ℝ) / 10000 * (8 * Real.sqrt 2)) ^ 2 =
          (5785 / 10000) ^ 2 * 64 * Real.sqrt 2 ^ 2 by ring, hsqrt2_sq]
        norm_num
      nlinarith [show 0 ≤ (5785 : ℝ) / 10000 * (8 * Real.sqrt 2) by positivity]
    have hprod_lt : (5785 : ℝ) / 10000 * (8 * Real.sqrt 2) <
        (h + 1 / (64 * h) + 16 * h / (1 + 8 * Real.sqrt 2 * h) ^ 2) * (8 * Real.sqrt 2) := by
      rw [hrew]; exact h5785_mul.trans h6545
    exact lt_of_mul_lt_mul_right hprod_lt h8sqrt2_pos.le

/-- Numerical upper bound `1 / √3 < 5775 / 10000`. -/
theorem inv_sqrt_three_lt_5775 : 1 / Real.sqrt 3 < (5775 : ℝ) / 10000 := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_iff₀ hsqrt3_pos]
  have hsq : (1 : ℝ) ^ 2 < ((5775 : ℝ) / 10000 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [show 0 ≤ (5775 : ℝ) / 10000 * Real.sqrt 3 by positivity]

/-- Sharp separation `1 / √3 < twoStepWorstRate h` between the optimal `N = 2` rate `1 / √3` and
the two-step worst-case rate `twoStepWorstRate h` for every `h : ℝ`. -/
theorem inv_sqrt_three_lt_twoStepWorstRate (h : ℝ) : 1 / Real.sqrt 3 < twoStepWorstRate h :=
  inv_sqrt_three_lt_5775.trans ((by norm_num : (5775 : ℝ) / 10000 < 5785 / 10000).trans
    (twoStepWorstRate_gt_5785 h))

/-- For any step-size sequence `h : ℕ → ℝ` with `h 1 = 1 / (2 * √2)`, there exist a globally convex
subdifferentiable function `f` on `EuclideanSpace ℝ (Fin 3)` with `1`-bounded subgradients, a
minimizer `xStar`, and a two-step subgradient trajectory `(x, g)` with `‖x 1 - xStar‖ ≤ 1` whose
last iterate strictly exceeds both `5785 / 10000` and the optimal two-step rate `1 / √3`. -/
theorem exists_twoStep_sub_gt_inv_sqrt_three_fin3 {h : ℕ → ℝ}
    (hh1 : h 1 = 1 / (2 * Real.sqrt 2)) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (xStar : EuclideanSpace ℝ (Fin 3))
      (x g : ℕ → EuclideanSpace ℝ (Fin 3)),
      ConvexOn ℝ Set.univ f ∧ IsSubdifferentiableOn Set.univ f ∧
        HasBoundedSubgradOn Set.univ f 1 ∧ IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ ≤ 1 ∧
        IsProjSubgradTraj Set.univ f 2 h x g ∧
        (5785 : ℝ) / 10000 < f (x 3) - f xStar ∧ 1 / Real.sqrt 3 < f (x 3) - f xStar := by
  obtain ⟨f, xStar, x, g, hf_conv, hf_sub, hf_bnd, hmin, hx1, htraj, hrate⟩ :=
    exists_twoStep_instance_fin3 hh1
  exact ⟨f, xStar, x, g, hf_conv, hf_sub, hf_bnd, hmin, hx1, htraj,
    hrate ▸ twoStepWorstRate_gt_5785 (h 2), hrate ▸ inv_sqrt_three_lt_twoStepWorstRate (h 2)⟩

end Papers.arxiv_2307_11134
