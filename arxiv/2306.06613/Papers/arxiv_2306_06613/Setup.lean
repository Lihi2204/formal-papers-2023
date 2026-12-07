/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Deepak Gouda, Hassan Naveed, Salil Kamath, "Parameter-free version of Adaptive Gradient Methods
for Strongly-Convex Functions", arXiv:2306.06613 (v2), https://arxiv.org/abs/2306.06613. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_06613.Defs

/-!
# Problem Setup, Surrogate Loss, and Coupled Meta-Expert Rollout

Formalizes Sections 3 and 4 of Gouda, Naveed, and Kamath (`arXiv:2306.06613v2`), establishing
properties of the strongly convex online convex optimization problem setup, quadratic surrogate
loss and gradient, dyadic learning-rate grid, telescoping expert prior weights, and the coupled
two-level meta-expert rollout defined in `Papers.«arxiv-2306.06613».Defs`:

1. **First-order strong convexity**: equivalence
   `Papers.«arxiv-2306.06613».isFirstOrderStrongConvex_iff_strongConvexOn` between
   `Papers.«arxiv-2306.06613».IsFirstOrderStrongConvex` and Mathlib's `StrongConvexOn`.
2. **Surrogate loss and gradient**: quadratic Taylor identity `surrogateLoss_taylor_eq`, exact
   gradient proof `hasGradientAt_surrogateLoss`, `2 * η ^ 2 * G ^ 2`-strong convexity
   `strongConvexOn_surrogateLoss`, and coordinatewise squared gradient bound
   `sq_apply_surrogateGrad_le`.
3. **Dyadic learning-rate grid and prior weights**: `expertEta_pos`, `expertEta_succ`,
   `expertEta_le_top`, `expertEta_mul_le_one_fifth`, `expertEta_numExpertsGap_le`,
   `exists_grid_expertEta_between`, `priorWeight_pos`, `sum_priorWeight_eq_one_third`, and
   `log_inv_priorWeight_le`.
4. **Coupled meta-expert dynamics**: `posDef_expertMatrix`, `metaExpertRollout_expertV_eq_sum`,
   `metaExpertRollout_expertV_nonneg`, `metaExpertRollout_mem`, `unnormMetaWeight_succ`,
   `unnormMetaWeight_pos`, and `metaAction_rollout_eq_unnorm`.

## Source correspondence

- `main.tex` (Section 3.2, Definition 1):
  `Papers.«arxiv-2306.06613».isFirstOrderStrongConvex_iff_strongConvexOn`.
- `main.tex` (Section 4, Eq. (1) and Algorithm 2): `surrogateLoss_taylor_eq`,
  `hasGradientAt_surrogateLoss`, `strongConvexOn_surrogateLoss`, `norm_surrogateGrad_le`,
  `sq_apply_surrogateGrad_le`.
- `main.tex` (Section 4, Experts): `expertEta_pos`, `expertEta_succ`, `expertEta_le_top`,
  `expertEta_mul_le_one_fifth`, `expertEta_numExpertsGap_le`, `exists_grid_expertEta_between`,
  `priorWeight_pos`, `sum_priorWeight_eq_one_third`, `log_inv_priorWeight_le`.
- `main.tex` (Section 4, Algorithms 1 and 2): `posDef_expertMatrix`,
  `metaExpertRollout_expertV_eq_sum`, `metaExpertRollout_expertV_nonneg`, `metaExpertRollout_mem`,
  `unnormMetaWeight_succ`, `unnormMetaWeight_pos`, `metaAction_rollout_eq_unnorm`.
-/

public section

namespace Papers.arxiv_2306_06613

open Filter Matrix PaperLib Set
open scoped InnerProductSpace MatrixOrder Topology

/-! ### First-order strong convexity bridge -/

section StrongConvexity

/-- Equivalence between `IsFirstOrderStrongConvex` and `StrongConvexOn` when `f` has gradient
`g x` within convex `C` at each `x ∈ C`. -/
theorem isFirstOrderStrongConvex_iff_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} (hC : Convex ℝ C)
    {f : E → ℝ} {g : E → E} (hf : ∀ x ∈ C, HasGradientWithinAt f (g x) C x) (lam : ℝ) :
    IsFirstOrderStrongConvex C lam f g ↔ StrongConvexOn C lam f := by
  rw [isFirstOrderStrongConvex_def]
  exact (Optimization.strongConvexOn_iff_hasGradientWithinAt hC hf lam).symm

end StrongConvexity

/-! ### Surrogate loss and gradient -/

section Surrogate

variable {d : ℕ}

/-- Exact quadratic Taylor identity for `surrogateLoss` with second-order coefficient
`η ^ 2 * G ^ 2 = (2 * η ^ 2 * G ^ 2) / 2`. -/
theorem surrogateLoss_taylor_eq (η G : ℝ) (x_t g_t x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    surrogateLoss η G x_t g_t x₁ =
      surrogateLoss η G x_t g_t x₂ + ⟪surrogateGrad η G x_t g_t x₂, x₁ - x₂⟫_ℝ +
        (2 * η ^ 2 * G ^ 2) / 2 * ‖x₁ - x₂‖ ^ 2 := by
  simp only [surrogateLoss_def, surrogateGrad_def]
  have h1 : x_t - x₁ = (x_t - x₂) - (x₁ - x₂) := by abel
  have hnorm :
      ‖x_t - x₁‖ ^ 2 =
        ‖x_t - x₂‖ ^ 2 - 2 * ⟪x_t - x₂, x₁ - x₂⟫_ℝ + ‖x₁ - x₂‖ ^ 2 := by
    rw [h1, norm_sub_sq_real]
  have hinner1 : ⟪x_t - x₁, g_t⟫_ℝ = ⟪x_t - x₂, g_t⟫_ℝ - ⟪x₁ - x₂, g_t⟫_ℝ := by
    rw [h1, inner_sub_left]
  have hinner2 :
      ⟪η • g_t + (2 * η ^ 2 * G ^ 2) • (x₂ - x_t), x₁ - x₂⟫_ℝ =
        η * ⟪x₁ - x₂, g_t⟫_ℝ - 2 * η ^ 2 * G ^ 2 * ⟪x_t - x₂, x₁ - x₂⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm g_t (x₁ - x₂)]
    have hneg : x₂ - x_t = -(x_t - x₂) := by abel
    rw [hneg, inner_neg_left]
    ring
  rw [hnorm, hinner1, hinner2]
  ring

/-- Exact Fréchet gradient of `surrogateLoss η G x_t g_t` at every `x`. -/
theorem hasGradientAt_surrogateLoss (η G : ℝ) (x_t g_t x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (surrogateLoss η G x_t g_t) (surrogateGrad η G x_t g_t x) x := by
  rw [hasGradientAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  by_cases hC : η ^ 2 * G ^ 2 = 0
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    have ht := surrogateLoss_taylor_eq η G x_t g_t y x
    have hdiv : (2 * η ^ 2 * G ^ 2) / 2 = 0 := by linarith
    rw [hdiv, zero_mul, add_zero] at ht
    have hsub :
        surrogateLoss η G x_t g_t y - surrogateLoss η G x_t g_t x -
          ⟪surrogateGrad η G x_t g_t x, y - x⟫_ℝ = 0 := by
      linarith
    rw [hsub, norm_zero]
    exact mul_nonneg hε.le (norm_nonneg _)
  · have hC_pos : 0 < η ^ 2 * G ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hC)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (div_pos hε hC_pos)) fun y hy ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have ht := surrogateLoss_taylor_eq η G x_t g_t y x
    have hrem_nn : 0 ≤ η ^ 2 * G ^ 2 * ‖y - x‖ ^ 2 := by positivity
    have hsub :
        surrogateLoss η G x_t g_t y - surrogateLoss η G x_t g_t x -
          ⟪surrogateGrad η G x_t g_t x, y - x⟫_ℝ = η ^ 2 * G ^ 2 * ‖y - x‖ ^ 2 := by
      linarith
    have hlt : ‖y - x‖ * (η ^ 2 * G ^ 2) < ε := (lt_div_iff₀ hC_pos).mp hy
    rw [hsub, Real.norm_of_nonneg hrem_nn]
    calc
      η ^ 2 * G ^ 2 * ‖y - x‖ ^ 2
          = (‖y - x‖ * (η ^ 2 * G ^ 2)) * ‖y - x‖ := by ring
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)

/-- `surrogateLoss η G x_t g_t` is `(2 * η ^ 2 * G ^ 2)`-strongly convex on any convex set `C`. -/
theorem strongConvexOn_surrogateLoss {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C)
    (η G : ℝ) (x_t g_t : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn C (2 * η ^ 2 * G ^ 2) (surrogateLoss η G x_t g_t) := by
  rw [← isFirstOrderStrongConvex_iff_strongConvexOn hC
    (fun x _ ↦ HasFDerivAt.hasFDerivWithinAt (hasGradientAt_surrogateLoss η G x_t g_t x)) _,
    isFirstOrderStrongConvex_def]
  intro x₁ _ x₂ _
  exact (surrogateLoss_taylor_eq η G x_t g_t x₁ x₂).ge

/-- Euclidean norm bound on `surrogateGrad`: when `‖g_t‖ ≤ G` and `‖x - x_t‖ ≤ D` with
`η, G ≥ 0`, `‖∇ s_t^η(x)‖ ≤ η * G * (1 + 2 * η * G * D)`. -/
theorem norm_surrogateGrad_le {η G D : ℝ} (hη : 0 ≤ η)
    {x_t g_t x : EuclideanSpace ℝ (Fin d)} (hg : ‖g_t‖ ≤ G) (hx : ‖x - x_t‖ ≤ D) :
    ‖surrogateGrad η G x_t g_t x‖ ≤ η * G * (1 + 2 * η * G * D) := by
  rw [surrogateGrad_def]
  have htri :
      ‖η • g_t + (2 * η ^ 2 * G ^ 2) • (x - x_t)‖ ≤
        ‖η • g_t‖ + ‖(2 * η ^ 2 * G ^ 2) • (x - x_t)‖ :=
    norm_add_le _ _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hη, Real.norm_of_nonneg (by positivity)] at htri
  have h1 : η * ‖g_t‖ ≤ η * G := mul_le_mul_of_nonneg_left hg hη
  have h2 : 2 * η ^ 2 * G ^ 2 * ‖x - x_t‖ ≤ 2 * η ^ 2 * G ^ 2 * D :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  have hsum : η * G + 2 * η ^ 2 * G ^ 2 * D = η * G * (1 + 2 * η * G * D) := by ring
  linarith

/-- Coordinatewise squared bound on `surrogateGrad`: when `η * G * D ≤ 1 / 5` with `η, G ≥ 0`,
`‖g_t‖ ≤ G`, and `‖x - x_t‖ ≤ D`, every coordinate `j` satisfies
`(surrogateGrad η G x_t g_t x j) ^ 2 ≤ (49 / 25) * η ^ 2 * G ^ 2`. -/
theorem sq_apply_surrogateGrad_le {η G D : ℝ} (hη : 0 ≤ η) (hG : 0 ≤ G)
    (hgrid : η * G * D ≤ 1 / 5) {x_t g_t x : EuclideanSpace ℝ (Fin d)}
    (hg : ‖g_t‖ ≤ G) (hx : ‖x - x_t‖ ≤ D) (j : Fin d) :
    surrogateGrad η G x_t g_t x j ^ 2 ≤ (49 / 25 : ℝ) * η ^ 2 * G ^ 2 := by
  have hcoord : |surrogateGrad η G x_t g_t x j| ≤ ‖surrogateGrad η G x_t g_t x‖ :=
    PiLp.norm_apply_le (surrogateGrad η G x_t g_t x) j
  have hnorm := norm_surrogateGrad_le hη hg hx
  have hstep : η * G * (1 + 2 * η * G * D) ≤ (7 / 5 : ℝ) * η * G := by
    have hηG : 0 ≤ η * G := mul_nonneg hη hG
    nlinarith
  have habs : |surrogateGrad η G x_t g_t x j| ≤ (7 / 5 : ℝ) * η * G :=
    hcoord.trans (hnorm.trans hstep)
  have hsq : surrogateGrad η G x_t g_t x j ^ 2 ≤ ((7 / 5 : ℝ) * η * G) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (surrogateGrad η G x_t g_t x j)]) habs
  have hrhs : ((7 / 5 : ℝ) * η * G) ^ 2 = (49 / 25 : ℝ) * η ^ 2 * G ^ 2 := by ring
  rwa [hrhs] at hsq

end Surrogate

/-! ### Dyadic learning-rate grid and prior weights -/

section GridAndPrior

/-- Positivity of `expertEta G D i` when `0 < G` and `0 < D`. -/
theorem expertEta_pos {G D : ℝ} (hG : 0 < G) (hD : 0 < D) (i : ℕ) :
    0 < expertEta G D i := by
  rw [expertEta_def]
  positivity

/-- Dyadic halving recurrence `expertEta G D (i + 1) = expertEta G D i / 2`. -/
theorem expertEta_succ (G D : ℝ) (i : ℕ) :
    expertEta G D (i + 1) = expertEta G D i / 2 := by
  rw [expertEta_def, expertEta_def, Nat.cast_succ, neg_add, zpow_add₀ (by norm_num)]
  norm_num
  ring

/-- Top-of-grid bound `expertEta G D i ≤ 1 / (5 * G * D)` when `0 < G` and `0 < D`. -/
theorem expertEta_le_top {G D : ℝ} (hG : 0 < G) (hD : 0 < D) (i : ℕ) :
    expertEta G D i ≤ 1 / (5 * G * D) := by
  rw [expertEta_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

/-- Product bound `expertEta G D i * G * D ≤ 1 / 5` when `0 < G` and `0 < D`. -/
theorem expertEta_mul_le_one_fifth {G D : ℝ} (hG : 0 < G) (hD : 0 < D) (i : ℕ) :
    expertEta G D i * G * D ≤ 1 / 5 := by
  have hle := expertEta_le_top hG hD i
  calc
    expertEta G D i * G * D ≤ (1 / (5 * G * D)) * G * D := by
      gcongr
    _ = 1 / 5 := by
      field_simp [hG.ne', hD.ne']

/-- Bottom-of-grid bound `expertEta G D (numExpertsGap T) ≤ 1 / (5 * Real.sqrt T * G * D)` for
`1 ≤ T`, `0 < G`, `0 < D`. -/
theorem expertEta_numExpertsGap_le {T : ℕ} (hT : 1 ≤ T) {G D : ℝ} (hG : 0 < G) (hD : 0 < D) :
    expertEta G D (numExpertsGap T) ≤ 1 / (5 * Real.sqrt T * G * D) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hceil : (1 / 2 : ℝ) * Real.logb 2 T ≤ (numExpertsGap T : ℝ) := by
    rw [numExpertsGap_def]
    exact Nat.le_ceil _
  have hrpow :
      (2 : ℝ) ^ (-(numExpertsGap T : ℝ)) ≤ (2 : ℝ) ^ (-((1 / 2 : ℝ) * Real.logb 2 T)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hceil)
  have hsqrt_eq : (2 : ℝ) ^ (-((1 / 2 : ℝ) * Real.logb 2 T)) = (Real.sqrt T)⁻¹ := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h2pos (by norm_num)
    rw [Real.rpow_def_of_pos h2pos, Real.logb, Real.sqrt_eq_rpow, ← Real.rpow_neg hT_pos.le,
      Real.rpow_def_of_pos hT_pos]
    congr 1
    field_simp [hlog2]
  have hzpow : (2 : ℝ) ^ (-(numExpertsGap T : ℤ)) = (2 : ℝ) ^ (-(numExpertsGap T : ℝ)) := by
    norm_cast
  rw [expertEta_def, hzpow]
  have hbound : (2 : ℝ) ^ (-(numExpertsGap T : ℝ)) ≤ (Real.sqrt T)⁻¹ := hrpow.trans_eq hsqrt_eq
  calc
    (2 : ℝ) ^ (-(numExpertsGap T : ℝ)) / (5 * G * D)
        ≤ (Real.sqrt T)⁻¹ / (5 * G * D) := div_le_div_of_nonneg_right hbound (by positivity)
    _ = 1 / (5 * Real.sqrt T * G * D) := by
      have hsq_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
      field_simp [hsq_pos.ne', hG.ne', hD.ne']

/-- Grid bracketing lemma: for any `ηhat` lying between `expertEta G D k` and `expertEta G D 0`,
there exists a grid index `i : Fin (k + 1)` with `ηhat / 2 ≤ expertEta G D i ≤ ηhat`. -/
theorem exists_grid_expertEta_between {G D : ℝ} (hG : 0 < G) (hD : 0 < D) (k : ℕ)
    {ηhat : ℝ} (hlow : expertEta G D k ≤ ηhat) (hhigh : ηhat ≤ expertEta G D 0) :
    ∃ i : Fin (k + 1), ηhat / 2 ≤ expertEta G D i ∧ expertEta G D i ≤ ηhat := by
  classical
  let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun i : Fin (k + 1) ↦ expertEta G D i ≤ ηhat)
  have hkMem : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow⟩
  have hS : S.Nonempty := ⟨⟨k, Nat.lt_succ_self k⟩, hkMem⟩
  let i₀ : Fin (k + 1) := S.min' hS
  have hi₀_le : expertEta G D i₀ ≤ ηhat := (Finset.mem_filter.mp (S.min'_mem hS)).2
  refine ⟨i₀, ?_, hi₀_le⟩
  cases hval : i₀.1 with
  | zero =>
    have heq : expertEta G D i₀ = expertEta G D 0 := by rw [hval]
    have hη_pos : 0 < ηhat := lt_of_lt_of_le (expertEta_pos hG hD k) hlow
    linarith
  | succ m =>
    have hm_lt : m < k + 1 := by omega
    let iPrev : Fin (k + 1) := ⟨m, hm_lt⟩
    have hlt : iPrev < i₀ := by
      change iPrev.1 < i₀.1
      rw [hval]
      exact Nat.lt_succ_self m
    have hnotMem : iPrev ∉ S := fun hm ↦ not_lt_of_ge (S.min'_le iPrev hm) hlt
    have hgt : ηhat < expertEta G D iPrev := by
      by_contra hle
      push Not at hle
      exact hnotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hsucc : expertEta G D (m + 1) = expertEta G D iPrev / 2 :=
      expertEta_succ G D m
    have heq : expertEta G D i₀ = expertEta G D (m + 1) := by rw [hval]
    linarith

/-- Strict positivity of `priorWeight k i`. -/
theorem priorWeight_pos (k i : ℕ) : 0 < priorWeight k i := by
  rw [priorWeight_def, priorNormConst_def]
  positivity

private theorem sum_inv_succ_mul_succ (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [Nat.cast_succ]
    field_simp [h1, h2]
    ring

/-- The paper's expert prior weights `priorWeight k i` over `i ∈ {0, ..., k}` sum to `1 / 3`
(so `Φ(0) = 1 / 3 ≤ 1`). -/
theorem sum_priorWeight_eq_one_third (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), priorWeight k i = 1 / 3 := by
  have hrewrite :
      ∑ i ∈ Finset.range (k + 1), priorWeight k i =
        (priorNormConst k / 3) *
          ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [priorWeight_def]
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have hi2 : (i : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hi1, hi2]
  rw [hrewrite, sum_inv_succ_mul_succ (k + 1), priorNormConst_def]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [Nat.cast_succ]
  field_simp [hk1, hk2]
  ring

/-- Logarithmic prior-weight bound for Appendix A / Lemma 3:
for `1 ≤ T` and `i ≤ numExpertsGap T`,
`Real.log (1 / priorWeight (numExpertsGap T) i) ≤
  2 * Real.log (Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3))`. -/
theorem log_inv_priorWeight_le {T : ℕ} (hT : 1 ≤ T) {i : ℕ} (hi : i ≤ numExpertsGap T) :
    Real.log (1 / priorWeight (numExpertsGap T) i) ≤
      2 * Real.log (Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3)) := by
  set k : ℕ := numExpertsGap T
  set x : ℝ := (1 / 2 : ℝ) * Real.logb 2 T
  have hx_nn : 0 ≤ x := by
    have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
    dsimp only [x]
    positivity
  have hk_lt : (k : ℝ) < x + 1 := by
    dsimp only [k]
    rw [numExpertsGap_def]
    exact Nat.ceil_lt_add_one hx_nn
  have hi_le : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 ≤ x + 3 := by linarith
  have h2 : (i : ℝ) + 2 ≤ x + 3 := by linarith
  have h1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h2_pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  have hc_ge : (1 : ℝ) ≤ priorNormConst k := by
    rw [priorNormConst_def]
    have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hinv_eq :
      1 / priorWeight k i = (3 * ((i : ℝ) + 1) * ((i : ℝ) + 2)) / priorNormConst k := by
    rw [priorWeight_def, one_div_div]
  have hinv_pos : 0 < 1 / priorWeight k i := div_pos one_pos (priorWeight_pos k i)
  have hprod : ((i : ℝ) + 1) * ((i : ℝ) + 2) ≤ (x + 3) ^ 2 := by
    nlinarith
  have hdiv_le :
      (3 * ((i : ℝ) + 1) * ((i : ℝ) + 2)) / priorNormConst k ≤
        3 * ((i : ℝ) + 1) * ((i : ℝ) + 2) :=
    div_le_self (by positivity) hc_ge
  have hsq_eq : 3 * (x + 3) ^ 2 = (Real.sqrt 3 * (x + 3)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hle_sq : 1 / priorWeight k i ≤ (Real.sqrt 3 * (x + 3)) ^ 2 := by
    rw [hinv_eq, ← hsq_eq]
    linarith
  calc
    Real.log (1 / priorWeight k i)
        ≤ Real.log ((Real.sqrt 3 * (x + 3)) ^ 2) := Real.log_le_log hinv_pos hle_sq
    _ = 2 * Real.log (Real.sqrt 3 * (x + 3)) := by
      rw [Real.log_pow]
      norm_num

end GridAndPrior

/-! ### Coupled meta-expert state and rollout (Algorithms 1 and 2) -/

section MetaExpertRollout

/-- Positive definiteness of `expertMatrix δ v` whenever `0 < δ` and `∀ j, 0 ≤ v j`. -/
theorem posDef_expertMatrix {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {v : Fin d → ℝ}
    (hv : ∀ j, 0 ≤ v j) : (expertMatrix δ v).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [expertMatrix_def, Matrix.diagonal_apply]
    split_ifs with h <;> simp [h, eq_comm]
  · simp only [expertMatrix_def, star_trivial, dotProduct, Matrix.mulVec_diagonal]
    have hne : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨j₀, hj₀⟩ := hne
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · have h1 : 0 ≤ x j * x j := mul_self_nonneg (x j)
      have h2 : 0 ≤ v j + δ := by linarith [hv j]
      nlinarith
    · have hring : x j₀ * ((v j₀ + δ) * x j₀) = (x j₀ * x j₀) * (v j₀ + δ) := by ring
      rw [hring]
      exact mul_pos (mul_self_pos.mpr hj₀) (by linarith [hv j₀])

/-- Closed-form sum of squared surrogate gradients for `expertV`. -/
theorem metaExpertRollout_expertV_eq_sum {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) (j : Fin d) :
    (metaExpertRollout C G δ α η π₀ g t).expertV e j =
      ∑ s ∈ Finset.range t, roundSurrogateGrad C G δ α η π₀ g s e j ^ 2 := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [metaExpertRollout_succ_expertV, ih, Finset.sum_range_succ]

/-- Nonnegativity of `expertV` along the rollout. -/
theorem metaExpertRollout_expertV_nonneg {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) (j : Fin d) :
    0 ≤ (metaExpertRollout C G δ α η π₀ g t).expertV e j := by
  rw [metaExpertRollout_expertV_eq_sum]
  exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _

/-- Feasibility of all expert iterates and meta decisions along the rollout when `0 ∈ C`. -/
theorem metaExpertRollout_mem {d N : ℕ} [NeZero N] {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (G : ℝ) {δ : ℝ} (hδ : 0 < δ) (α : ℝ) {η : Fin N → ℝ} (hη : ∀ e, 0 < η e)
    {π₀ : Fin N → ℝ} (hπ₀ : ∀ e, 0 < π₀ e)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (∀ e, (metaExpertRollout C G δ α η π₀ g t).expertX e ∈ C) ∧
      (∀ e, 0 < (metaExpertRollout C G δ α η π₀ g t).metaWeight e) ∧
      metaAction η (metaExpertRollout C G δ α η π₀ g t) ∈ C := by
  have hmeta_mem : ∀ st : MetaExpertState d N,
      (∀ e, st.expertX e ∈ C) → (∀ e, 0 < st.metaWeight e) → metaAction η st ∈ C := by
    intro st hx hw
    rw [metaAction_def]
    let Z : ℝ := ∑ e : Fin N, st.metaWeight e * η e
    have hZ_pos : 0 < Z :=
      Finset.sum_pos (fun e _ ↦ mul_pos (hw e) (hη e)) ⟨0, Finset.mem_univ 0⟩
    have hsum_eq :
        (∑ e : Fin N, st.metaWeight e * η e)⁻¹ •
          ∑ e : Fin N, (st.metaWeight e * η e) • st.expertX e =
        ∑ e ∈ Finset.univ, ((st.metaWeight e * η e) / Z) • st.expertX e := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [smul_smul, div_eq_inv_mul]
    rw [hsum_eq]
    refine hC_conv.sum_mem (fun e _ ↦ div_nonneg (mul_pos (hw e) (hη e)).le hZ_pos.le) ?_
      (fun e _ ↦ hx e)
    rw [← Finset.sum_div, div_self hZ_pos.ne']
  induction t with
  | zero =>
    have hx0 : ∀ e, (metaExpertRollout C G δ α η π₀ g 0).expertX e ∈ C := fun e ↦ by
      simpa using h0
    have hw0 : ∀ e, 0 < (metaExpertRollout C G δ α η π₀ g 0).metaWeight e := fun e ↦ by
      simpa using hπ₀ e
    exact ⟨hx0, hw0, hmeta_mem _ hx0 hw0⟩
  | succ m ih =>
    rcases ih with ⟨hx_m, hw_m, _⟩
    have hx_next : ∀ e, (metaExpertRollout C G δ α η π₀ g (m + 1)).expertX e ∈ C := by
      intro e
      rw [metaExpertRollout_succ_expertX]
      have hA : (expertMatrix δ ((metaExpertRollout C G δ α η π₀ g (m + 1)).expertV e)).PosDef :=
        posDef_expertMatrix hδ (metaExpertRollout_expertV_nonneg C G δ α η π₀ g (m + 1) e)
      exact Optimization.weightedProj_mem ⟨0, h0⟩ hC_closed hC_conv hA _
    have hw_next : ∀ e, 0 < (metaExpertRollout C G δ α η π₀ g (m + 1)).metaWeight e := by
      intro e
      rw [metaExpertRollout_succ_metaWeight]
      refine div_pos (mul_pos (hw_m e) (Real.exp_pos _)) ?_
      exact Finset.sum_pos (fun e' _ ↦ mul_pos (hw_m e') (Real.exp_pos _)) ⟨0, Finset.mem_univ 0⟩
    exact ⟨hx_next, hw_next, hmeta_mem _ hx_next hw_next⟩

/-- One-step multiplicative update for `unnormMetaWeight`. -/
theorem unnormMetaWeight_succ {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) :
    unnormMetaWeight C G δ α η π₀ g (t + 1) e =
      unnormMetaWeight C G δ α η π₀ g t e *
        Real.exp (-roundSurrogateLoss C G δ α η π₀ g t e) := by
  rw [unnormMetaWeight_def, unnormMetaWeight_def, Finset.sum_range_succ, neg_add,
    Real.exp_add, mul_assoc]

/-- Positivity of `unnormMetaWeight` whenever `0 < π₀ e`. -/
theorem unnormMetaWeight_pos {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) {π₀ : Fin N → ℝ} (hπ₀ : ∀ e, 0 < π₀ e)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) :
    0 < unnormMetaWeight C G δ α η π₀ g t e := by
  rw [unnormMetaWeight_def]
  exact mul_pos (hπ₀ e) (Real.exp_pos _)

private theorem exists_pos_scale_metaWeight {d N : ℕ} [NeZero N]
    (C : Set (EuclideanSpace ℝ (Fin d))) (G δ α : ℝ) (η : Fin N → ℝ)
    {π₀ : Fin N → ℝ} (hπ₀ : ∀ e, 0 < π₀ e)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ c > 0, ∀ e,
      (metaExpertRollout C G δ α η π₀ g t).metaWeight e =
        c * unnormMetaWeight C G δ α η π₀ g t e := by
  induction t with
  | zero =>
    exact ⟨1, zero_lt_one, fun e ↦ by simp⟩
  | succ m ih =>
    rcases ih with ⟨c, hc_pos, hwm⟩
    let Z : ℝ := ∑ e' : Fin N, unnormMetaWeight C G δ α η π₀ g (m + 1) e'
    have hZ_pos : 0 < Z :=
      Finset.sum_pos (fun e' _ ↦ unnormMetaWeight_pos C G δ α η hπ₀ g (m + 1) e')
        ⟨0, Finset.mem_univ 0⟩
    refine ⟨Z⁻¹, inv_pos.mpr hZ_pos, fun e ↦ ?_⟩
    rw [metaExpertRollout_succ_metaWeight]
    have hnum :
        (metaExpertRollout C G δ α η π₀ g m).metaWeight e *
            Real.exp (-roundSurrogateLoss C G δ α η π₀ g m e) =
          c * unnormMetaWeight C G δ α η π₀ g (m + 1) e := by
      rw [hwm e, unnormMetaWeight_succ]
      ring
    have hden :
        ∑ e' : Fin N,
            (metaExpertRollout C G δ α η π₀ g m).metaWeight e' *
              Real.exp (-roundSurrogateLoss C G δ α η π₀ g m e') =
          c * Z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [hwm e', unnormMetaWeight_succ]
      ring
    rw [hnum, hden]
    field_simp [hc_pos.ne', hZ_pos.ne']

/-- Closed-form expression for the meta-learner action `x_t` in terms of unnormalized exponential
weights `unnormMetaWeight`. -/
theorem metaAction_rollout_eq_unnorm {d N : ℕ} [NeZero N] (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) {π₀ : Fin N → ℝ} (hπ₀ : ∀ e, 0 < π₀ e)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    metaAction η (metaExpertRollout C G δ α η π₀ g t) =
      (∑ e : Fin N, unnormMetaWeight C G δ α η π₀ g t e * η e)⁻¹ •
        ∑ e : Fin N,
          (unnormMetaWeight C G δ α η π₀ g t e * η e) •
            (metaExpertRollout C G δ α η π₀ g t).expertX e := by
  obtain ⟨c, hc_pos, hwt⟩ := exists_pos_scale_metaWeight C G δ α η hπ₀ g t
  rw [metaAction_def]
  have hden :
      ∑ e : Fin N, (metaExpertRollout C G δ α η π₀ g t).metaWeight e * η e =
        c * ∑ e : Fin N, unnormMetaWeight C G δ α η π₀ g t e * η e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hwt e]
    ring
  have hnum :
      ∑ e : Fin N,
          ((metaExpertRollout C G δ α η π₀ g t).metaWeight e * η e) •
            (metaExpertRollout C G δ α η π₀ g t).expertX e =
        c • ∑ e : Fin N,
          (unnormMetaWeight C G δ α η π₀ g t e * η e) •
            (metaExpertRollout C G δ α η π₀ g t).expertX e := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hwt e, mul_assoc, ← smul_smul]
  rw [hden, hnum, mul_inv, smul_smul]
  congr 1
  field_simp [hc_pos.ne']

end MetaExpertRollout

end Papers.arxiv_2306_06613
