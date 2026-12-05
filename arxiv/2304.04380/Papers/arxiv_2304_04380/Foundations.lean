module

/- Source paper attribution (adapted work):
Title: A sequential quadratic programming method for nonsmooth stochastic optimization with
upper-C^2 objective
Authors: Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
Source: arXiv:2304.04380 (v1), https://arxiv.org/abs/2304.04380
Copyright: Copyright (c) 2023 Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2304_04380.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variational, Smooth-Constraint, KKT, and LICQ Foundations (`arXiv:2304.04380v1`)

Section 2–4 variational, smooth-constraint, KKT, and LICQ results in `Papers.«arxiv-2304.04380»`:
* Subdifferentials & upper-$C^2$: `clarkeGradSubdiff_eq_clarkeGradSet`, `upperC2_ineq`,
  `upperRegularSubdiff_eq_clarkeGradSubdiff_of_isWeaklyConcave`,
  `inner_sub_nonneg_of_mem_convexNormalCone`, `eq_zero_of_mem_convexNormalCone_of_mem_interior`,
  `norm_le_of_mem_clarkeGradSubdiff_of_lipschitzWith`.
* Smooth constraints & norms: `continuousOn_l1Norm_comp`, `abs_sum_mul_le_norm_mul_l1Norm`,
  `HasLipschitzGradOn.continuousOn_coord`, `HasLipschitzGradOn.continuousOn_gradient`,
  `abs_constraint_sub_linear_le`.
* KKT & LICQ: `isMinOn_quadModel_iff_exists_convexSubproblemKKT`,
  `existsUnique_convexSubproblem_sol`, `hasConstrainedLICQ_iff_linearIndependent_of_mem_interior`,
  `exists_bound_multipliers_of_subproblemLICQ`,
  `exists_uniform_bound_multipliers_of_subproblemLICQ_on_feasible`,
  `eqcons_clusterPt_isEqConsKKTPoint`.
-/

public section

namespace Papers.arxiv_2304_04380

open Filter Finset Set
open scoped NNReal InnerProductSpace Topology Gradient Pointwise

/-! ### 1. Subdifferentials, Upper-$C^2$ Inequality, and Convex Normal Cones -/

section Subdifferentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equivalence between `VariationalAnalysis.clarkeGradSubdiff` and
`NonsmoothOptimization.clarkeGradSet` on a complete inner product space. -/
theorem clarkeGradSubdiff_eq_clarkeGradSet [CompleteSpace E] (r : E → ℝ) (x : E) :
    VariationalAnalysis.clarkeGradSubdiff r x = NonsmoothOptimization.clarkeGradSet r x := by
  ext g
  simp only [VariationalAnalysis.mem_clarkeGradSubdiff_iff,
    NonsmoothOptimization.mem_clarkeGradSet_iff]
  have htoDual : InnerProductSpace.toDual ℝ E g = innerSL ℝ g := by ext v; rfl
  rw [htoDual]

/-- **Upper-$C^2$ inequality**: if `r : E → ℝ` is continuous and `ρ`-weakly concave
(upper-$C^2$ with modulus `ρ`), then every Clarke subgradient `g ∈ ∂_C r(x)` satisfies
`r y - r x - ⟪g, y - x⟫_ℝ ≤ (ρ / 2) * ‖y - x‖ ^ 2` for all `y : E`. -/
theorem upperC2_ineq [CompleteSpace E] {ρ : ℝ} {r : E → ℝ}
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    {x g : E} (hg : g ∈ VariationalAnalysis.clarkeGradSubdiff r x) (y : E) :
    r y - r x - ⟪g, y - x⟫_ℝ ≤ (ρ / 2) * ‖y - x‖ ^ 2 := by
  rw [clarkeGradSubdiff_eq_clarkeGradSet] at hg
  have h := hr.le_subgradient hcont hg y
  linarith

/-- For a continuous `ρ`-weakly concave (upper-$C^2$) function `r`, the upper regular
subdifferential coincides with the Clarke generalized gradient. -/
theorem upperRegularSubdiff_eq_clarkeGradSubdiff_of_isWeaklyConcave [CompleteSpace E]
    {ρ : ℝ} {r : E → ℝ} (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    (x : E) : upperRegularSubdiff r x = VariationalAnalysis.clarkeGradSubdiff r x := by
  ext g
  constructor
  · intro hg
    rw [upperRegularSubdiff_def, Set.mem_neg, lowerRegularSubdiff_def, Set.mem_ofPred_eq] at hg
    have hcl_neg : innerSL ℝ (-g) ∈ VariationalAnalysis.clarkeSubdiff (-r) x :=
      VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff (-r) x hg
    have hcl : -g ∈ VariationalAnalysis.clarkeGradSubdiff (-r) x := hcl_neg
    rwa [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg, neg_neg] at hcl
  · intro hg
    rw [mem_upperRegularSubdiff_iff]
    intro ε hε
    have hpos : 0 < |ρ| + 1 := by positivity
    filter_upwards [Metric.ball_mem_nhds x (div_pos hε hpos)] with y hy
    have hdist : ‖y - x‖ < ε / (|ρ| + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hineq := upperC2_ineq hr hcont hg y
    have hρ_le : ρ / 2 * ‖y - x‖ ^ 2 ≤ |ρ| * ‖y - x‖ ^ 2 := by
      have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
      have h1 : ρ / 2 ≤ |ρ| := by linarith [le_abs_self ρ, abs_nonneg ρ]
      nlinarith
    have hmul : |ρ| * ‖y - x‖ ≤ ε := by
      have hlt : (|ρ| + 1) * ‖y - x‖ < ε := by
        have := mul_lt_mul_of_pos_left hdist hpos
        rwa [mul_div_cancel₀ _ hpos.ne'] at this
      nlinarith [norm_nonneg (y - x)]
    have hquad : (ρ / 2) * ‖y - x‖ ^ 2 ≤ ε * ‖y - x‖ := by
      calc (ρ / 2) * ‖y - x‖ ^ 2 ≤ |ρ| * ‖y - x‖ ^ 2 := hρ_le
        _ = (|ρ| * ‖y - x‖) * ‖y - x‖ := by ring
        _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    linarith

/-- Monotonicity of the convex normal cone: if `u ∈ N_C(x)` and `v ∈ N_C(y)`, then
`0 ≤ ⟪u - v, x - y⟫_ℝ`. -/
theorem inner_sub_nonneg_of_mem_convexNormalCone {C : Set E} {x y u v : E}
    (hu : u ∈ VariationalAnalysis.convexNormalCone C x)
    (hv : v ∈ VariationalAnalysis.convexNormalCone C y) :
    0 ≤ ⟪u - v, x - y⟫_ℝ := by
  have h1 : ⟪u, y - x⟫_ℝ ≤ 0 := hu.2 y hv.1
  have h2 : ⟪v, x - y⟫_ℝ ≤ 0 := hv.2 x hu.1
  have h1' : 0 ≤ ⟪u, x - y⟫_ℝ := by
    have : ⟪u, y - x⟫_ℝ = -⟪u, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    linarith
  rw [inner_sub_left]
  linarith

/-- Any normal vector at an interior point of `C` is zero. -/
theorem eq_zero_of_mem_convexNormalCone_of_mem_interior {C : Set E} {x v : E}
    (hx : x ∈ interior C) (hv : v ∈ VariationalAnalysis.convexNormalCone C x) :
    v = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  by_contra hne
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  let t : ℝ := r / (2 * ‖v‖)
  have ht_pos : 0 < t := by positivity
  have hy_mem : x + t • v ∈ C := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hcalc : t * ‖v‖ = r / 2 := by dsimp only [t]; field_simp [hnorm_pos.ne']
    linarith
  have hle := hv.2 (x + t • v) hy_mem
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < t * ‖v‖ ^ 2 := by positivity
  linarith

/-- Boundedness of Clarke subgradients of a globally `L`-Lipschitz function. -/
theorem norm_le_of_mem_clarkeGradSubdiff_of_lipschitzWith {L : ℝ≥0} {r : E → ℝ}
    (hlip : LipschitzWith L r) {x g : E} (hg : g ∈ VariationalAnalysis.clarkeGradSubdiff r x) :
    ‖g‖ ≤ (L : ℝ) := by
  have hloc : VariationalAnalysis.IsLocallyLipschitzWithAt (L : ℝ) r x :=
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
      ⟨Set.univ, univ_mem, hlip.lipschitzOnWith⟩
  exact hloc.norm_le_of_mem_clarkeGradSubdiff hg

end Subdifferentials

/-! ### 2. Norms and Smooth Constraints -/

section NormsAndSmoothConstraints

/-- Continuity of `x ↦ l1Norm (c x)` on `C` when each coordinate of `c` is continuous on `C`. -/
theorem continuousOn_l1Norm_comp {X : Type*} [TopologicalSpace X] {m : ℕ} {C : Set X}
    {c : X → Fin m → ℝ} (hc : ∀ j : Fin m, ContinuousOn (fun x ↦ c x j) C) :
    ContinuousOn (fun x ↦ l1Norm (c x)) C := by
  simp_rw [l1Norm_def]
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hc a).abs.add ih

/-- `ℓ∞`–`ℓ₁` Hölder inequality on `Fin m → ℝ`: `|∑ j, lam j * v j| ≤ ‖lam‖ * l1Norm v`. -/
theorem abs_sum_mul_le_norm_mul_l1Norm {m : ℕ} (lam v : Fin m → ℝ) :
    |∑ j : Fin m, lam j * v j| ≤ ‖lam‖ * l1Norm v := by
  calc |∑ j : Fin m, lam j * v j|
      ≤ ∑ j : Fin m, |lam j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |lam j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ j : Fin m, ‖lam‖ * |v j| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm lam j)
            (abs_nonneg _)
    _ = ‖lam‖ * l1Norm v := by rw [← Finset.mul_sum, l1Norm_def]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Continuity of each constraint coordinate on `C` under `HasLipschitzGradOn`. -/
theorem HasLipschitzGradOn.continuousOn_coord {m : ℕ} {H : ℝ} {C : Set E} {c : E → Fin m → ℝ}
    (hc : HasLipschitzGradOn H C c) (j : Fin m) : ContinuousOn (fun y ↦ c y j) C := by
  rw [hasLipschitzGradOn_iff] at hc
  exact fun x hx ↦ ((hc.2 j).1 x hx).continuousAt.continuousWithinAt

/-- Continuity of each constraint gradient on `C` under `HasLipschitzGradOn`. -/
theorem HasLipschitzGradOn.continuousOn_gradient {m : ℕ} {H : ℝ} {C : Set E} {c : E → Fin m → ℝ}
    (hc : HasLipschitzGradOn H C c) (j : Fin m) :
    ContinuousOn (fun y ↦ ∇ (fun z ↦ c z j) y) C := by
  rw [hasLipschitzGradOn_iff] at hc
  have hlip : LipschitzOnWith (Real.toNNReal H) (fun y ↦ ∇ (fun z ↦ c z j) y) C := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.coe_toNNReal H hc.1, dist_eq_norm, dist_eq_norm]
    exact (hc.2 j).2 x hx y hy
  exact hlip.continuousOn

/-- Quadratic Taylor remainder for each equality constraint on a convex set `C`, matching
equation (4.1) (`eqn:l-smooth-constraint`). -/
theorem abs_constraint_sub_linear_le {m : ℕ} {H : ℝ} {C : Set E}
    {c : E → Fin m → ℝ} (hC : Convex ℝ C) (hc : HasLipschitzGradOn H C c)
    {x x' : E} (hx : x ∈ C) (hx' : x' ∈ C) (j : Fin m) :
    |c x' j - c x j - ⟪∇ (fun z ↦ c z j) x, x' - x⟫_ℝ| ≤ (H / 2) * ‖x' - x‖ ^ 2 := by
  rw [hasLipschitzGradOn_iff] at hc
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (x' - x) ∈ C := fun t ht ↦ by
    have hmem : (1 - t) • x + t • x' ∈ C :=
      hC hx hx' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    have heq : (1 - t) • x + t • x' = x + t • (x' - x) := by module
    rwa [heq] at hmem
  have hrem := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
    zero_le_one hseg (hc.2 j).1 (hc.2 j).2
  simpa [one_smul, add_sub_cancel] using hrem

end NormsAndSmoothConstraints

/-! ### 3. KKT Conditions, Subproblem Solvability, and Constrained LICQ -/

section KKTAndLICQ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equivalence between global minimization of `quadModel rVal g α` over `{d | x + d ∈ C}`
and existence of a normal-cone multiplier `v` satisfying `IsConvexSubproblemKKT`. -/
theorem isMinOn_quadModel_iff_exists_convexSubproblemKKT {C : Set E}
    (hC : Convex ℝ C) (rVal : ℝ) (x g : E) {α : ℝ} (hα : 0 ≤ α) {d : E} (hd : x + d ∈ C) :
    IsMinOn (quadModel rVal g α) {w : E | x + w ∈ C} d ↔
      ∃ v : E, IsConvexSubproblemKKT C x g α d v := by
  constructor
  · intro hmin
    refine ⟨-(g + α • d), isConvexSubproblemKKT_iff.mpr ⟨hd, ⟨hd, fun y hy ↦ ?_⟩, by abel⟩⟩
    have hdir : ∀ t ∈ Ioo (0 : ℝ) 1,
        quadModel rVal g α d ≤ quadModel rVal g α (d + t • (y - (x + d))) := fun t ht ↦ by
      apply hmin
      change x + (d + t • (y - (x + d))) ∈ C
      have hmem : (1 - t) • (x + d) + t • y ∈ C :=
        hC hd hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)
      have heq : (1 - t) • (x + d) + t • y = x + (d + t • (y - (x + d))) := by module
      rwa [heq] at hmem
    set w := y - (x + d)
    have hge : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ ⟪g + α • d, w⟫_ℝ + (α / 2) * t * ‖w‖ ^ 2 := fun t ht ↦ by
      have hdiff := hdir t ht
      simp only [quadModel_def, inner_add_right, real_inner_smul_right, norm_add_sq_real, norm_smul,
        Real.norm_of_nonneg ht.1.le, mul_pow] at hdiff
      have hexp : t * (⟪g + α • d, w⟫_ℝ + (α / 2) * t * ‖w‖ ^ 2) ≥ 0 := by
        rw [inner_add_left, real_inner_smul_left]; linarith
      exact nonneg_of_mul_nonneg_right hexp ht.1
    have hlim : Tendsto (fun t : ℝ ↦ ⟪g + α • d, w⟫_ℝ + (α / 2) * t * ‖w‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (⟪g + α • d, w⟫_ℝ + (α / 2) * 0 * ‖w‖ ^ 2)) :=
      ((continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)).tendsto
        0).mono_left nhdsWithin_le_nhds
    have hnonneg : 0 ≤ ⟪g + α • d, w⟫_ℝ := by
      simpa using ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hge)
    rw [inner_neg_left]; linarith
  · rintro ⟨v, hkkt⟩ w hw
    rw [isConvexSubproblemKKT_iff] at hkkt
    obtain ⟨_, hv, hstat⟩ := hkkt
    change x + w ∈ C at hw
    have hvn : ⟪v, (x + w) - (x + d)⟫_ℝ ≤ 0 := hv.2 (x + w) hw
    have hsub : (x + w) - (x + d) = w - d := by abel
    rw [hsub] at hvn
    have hv_eq : v = -(g + α • d) := eq_neg_of_add_eq_zero_right hstat
    rw [hv_eq, inner_neg_left, inner_add_left, real_inner_smul_left] at hvn
    have hnorm : ‖w‖ ^ 2 - ‖d‖ ^ 2 = 2 * ⟪d, w - d⟫_ℝ + ‖w - d‖ ^ 2 := by
      have : w = d + (w - d) := by abel
      conv_lhs => rw [this, norm_add_sq_real]
      ring
    change quadModel rVal g α d ≤ quadModel rVal g α w
    simp only [quadModel_def]
    have hinner : ⟪g, w⟫_ℝ - ⟪g, d⟫_ℝ = ⟪g, w - d⟫_ℝ := (inner_sub_right g w d).symm
    have hsq : 0 ≤ (α / 2) * ‖w - d‖ ^ 2 := by positivity
    nlinarith

private lemma exists_strictMono_of_forall_ge {Q : ℕ → ℕ → Prop}
    (hmono : ∀ {a b k : ℕ}, a ≤ b → Q b k → Q a k)
    (hstep : ∀ N : ℕ, ∃ k ≥ N, Q N k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, Q n (φ n) := by
  choose f hf_ge hf_val using hstep
  let φ : ℕ → ℕ := Nat.rec (f 0) (fun n prev ↦ f (max (n + 1) (prev + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      (hf_ge (max (n + 1) (φ n + 1)))
  refine ⟨φ, hφ_mono, fun n ↦ ?_⟩
  cases n with
  | zero => simpa [φ] using hf_val 0
  | succ n => exact hmono (le_max_left (n + 1) (φ n + 1)) (hf_val (max (n + 1) (φ n + 1)))

private lemma tendsto_sum_smul {m : ℕ}
    {a : ℕ → Fin m → ℝ} {aBar : Fin m → ℝ} {g : ℕ → Fin m → E} {gBar : Fin m → E}
    (ha : Tendsto a atTop (𝓝 aBar)) (hg : ∀ j : Fin m, Tendsto (fun n ↦ g n j) atTop (𝓝 (gBar j))) :
    Tendsto (fun n ↦ ∑ j : Fin m, a n j • g n j) atTop (𝓝 (∑ j : Fin m, aBar j • gBar j)) := by
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => simp
  | cons j t hj ih =>
    simp only [Finset.sum_cons]
    exact (((continuous_apply j).continuousAt.tendsto.comp ha).smul (hg j)).add ih

variable [CompleteSpace E]

/-- Existence and uniqueness of the solution to the strongly convex subproblem
`\min_{x + d ∈ C} quadModel rVal g α d` when `C` is nonempty, closed, convex and `α > 0`. -/
theorem existsUnique_convexSubproblem_sol {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (rVal : ℝ) (x g : E) {α : ℝ} (hα : 0 < α) :
    ∃! d : E, x + d ∈ C ∧ IsMinOn (quadModel rVal g α) {w : E | x + w ∈ C} d := by
  let z : E := x - α⁻¹ • g
  let y : E := Metric.nearestPointProj C z
  have hz_unp : z ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial
  have hy_mem : y ∈ C :=
    (Metric.mem_metricProjSet_iff.mp (Metric.nearestPointProj_mem_metricProjSet
      (Metric.metricProjSet_nonempty_of_mem_unpSet hz_unp))).1
  have hsub_mem : z - y ∈ VariationalAnalysis.convexNormalCone C y :=
    VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv z
  let d₀ : E := y - x
  have hd₀_mem : x + d₀ ∈ C := by simpa [d₀] using hy_mem
  have hv_mem : α • (z - y) ∈ VariationalAnalysis.convexNormalCone C (x + d₀) := by
    simpa [d₀] using VariationalAnalysis.smul_mem_convexNormalCone hα.le hsub_mem
  have hstat : g + α • d₀ + α • (z - y) = 0 := by
    simp only [d₀, z, smul_sub, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]; abel
  refine ⟨d₀, ⟨hd₀_mem, (isMinOn_quadModel_iff_exists_convexSubproblemKKT hC_conv rVal x g hα.le
    hd₀_mem).mpr ⟨α • (z - y), isConvexSubproblemKKT_iff.mpr ⟨hd₀_mem, hv_mem, hstat⟩⟩⟩, ?_⟩
  rintro d ⟨hd_mem, hd_min⟩
  obtain ⟨v, hkkt'⟩ :=
    (isMinOn_quadModel_iff_exists_convexSubproblemKKT hC_conv rVal x g hα.le hd_mem).mp hd_min
  rw [isConvexSubproblemKKT_iff] at hkkt'
  obtain ⟨_, hv, hstat'⟩ := hkkt'
  have hmono := inner_sub_nonneg_of_mem_convexNormalCone hv hv_mem
  have hdiff : (x + d) - (x + d₀) = d - d₀ := by abel
  rw [hdiff] at hmono
  have hv_sub : v - α • (z - y) = -(α • (d - d₀)) := by
    rw [eq_neg_of_add_eq_zero_right hstat', eq_neg_of_add_eq_zero_right hstat]; module
  rw [hv_sub, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hmono
  have hsq_nonpos : ‖d - d₀‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _))))

/-- At an interior point of `C`, `HasConstrainedLICQ` reduces to linear independence of the
equality constraint gradients `{∇ c_j(x)}`. -/
theorem hasConstrainedLICQ_iff_linearIndependent_of_mem_interior {m : ℕ} {c : E → Fin m → ℝ}
    {C : Set E} {x : E} (hx : x ∈ interior C) :
    HasConstrainedLICQ c C x ↔ LinearIndependent ℝ (fun j : Fin m ↦ ∇ (fun y ↦ c y j) x) := by
  rw [Fintype.linearIndependent_iff, hasConstrainedLICQ_iff]
  constructor
  · intro h lam hsum
    have h0 := h lam 0 (VariationalAnalysis.zero_mem_convexNormalCone (interior_subset hx))
      (by simpa using hsum)
    intro j; exact congrFun h0.1 j
  · intro h lam v hv hsum
    have hv0 : v = 0 := eq_zero_of_mem_convexNormalCone_of_mem_interior hx hv
    subst hv0
    rw [add_zero] at hsum
    exact ⟨funext (h lam hsum), rfl⟩

/-- **Multiplier boundedness under subproblem LICQ**: if `C` is compact, each `∇ c_j` is continuous
on `C`, `h k` is uniformly bounded, `x k, y k ∈ C`, `v k ∈ N_C(y k)`,
`h k + ∑ j, lam k j • ∇ c_j(x k) + v k = 0`, and `HasSubproblemLICQ c C x̄ ȳ` holds at every
cluster point `(x̄, ȳ)` of `k ↦ (x k, y k)`, then `{lam k}` and `{v k}` are bounded. -/
theorem exists_bound_multipliers_of_subproblemLICQ [FiniteDimensional ℝ E] {m : ℕ}
    {c : E → Fin m → ℝ} {C : Set E} (hC : IsCompact C)
    (hgrad_cont : ∀ j : Fin m, ContinuousOn (fun z ↦ ∇ (fun w ↦ c w j) z) C)
    {x y h v : ℕ → E} {lam : ℕ → Fin m → ℝ}
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    (hh_bdd : ∃ B : ℝ, ∀ k, ‖h k‖ ≤ B)
    (hv : ∀ k, v k ∈ VariationalAnalysis.convexNormalCone C (y k))
    (hstat : ∀ k, h k + (∑ j : Fin m, lam k j • ∇ (fun z ↦ c z j) (x k)) + v k = 0)
    (hlicq : ∀ xbar ybar, MapClusterPt (xbar, ybar) atTop (fun k ↦ (x k, y k)) →
      HasSubproblemLICQ c C xbar ybar) :
    ∃ M ≥ (0 : ℝ), ∀ k, ‖lam k‖ ≤ M ∧ ‖v k‖ ≤ M := by
  by_contra hnot
  push Not at hnot
  have hsub_exist :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, (n + 1 : ℝ) ≤ ‖lam (φ n)‖ + ‖v (φ n)‖ := by
    refine exists_strictMono_of_forall_ge (Q := fun N k ↦ (N + 1 : ℝ) ≤ ‖lam k‖ + ‖v k‖)
      (fun {a b k} hab hbk ↦ le_trans (by exact_mod_cast Nat.succ_le_succ hab) hbk) (fun N ↦ ?_)
    have hfin : ∀ s : Finset ℕ, ∃ B ≥ (N : ℝ) + 1, ∀ k ∈ s, ‖lam k‖ + ‖v k‖ ≤ B := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact ⟨N + 1, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | @insert a t _ ih =>
        obtain ⟨B, hBN, hBt⟩ := ih
        exact ⟨max B (‖lam a‖ + ‖v a‖), hBN.trans (le_max_left _ _), fun k hk ↦
          (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ le_max_right _ _)
            (fun h ↦ (hBt k h).trans (le_max_left _ _))⟩
    obtain ⟨B, hBN, hBr⟩ := hfin (Finset.range N)
    obtain ⟨k, hk⟩ := hnot B (by linarith)
    have hgt : B < ‖lam k‖ + ‖v k‖ := by
      by_cases hl : ‖lam k‖ ≤ B
      · linarith [hk hl, norm_nonneg (lam k)]
      · push Not at hl; linarith [norm_nonneg (v k)]
    exact ⟨k, not_lt.mp fun h ↦ (hBr k (Finset.mem_range.mpr h)).not_gt hgt, hBN.trans hgt.le⟩
  obtain ⟨φ, hφ_mono, hφ_grow⟩ := hsub_exist
  let s : ℕ → ℝ := fun n ↦ ‖lam (φ n)‖ + ‖v (φ n)‖
  have hs_pos : ∀ n, 0 < s n := fun n ↦ lt_of_lt_of_le (by positivity : (0 : ℝ) < n + 1) (hφ_grow n)
  let lamHat : ℕ → Fin m → ℝ := fun n ↦ (s n)⁻¹ • lam (φ n)
  let vHat : ℕ → E := fun n ↦ (s n)⁻¹ • v (φ n)
  have hnorm_sum_one : ∀ n, ‖lamHat n‖ + ‖vHat n‖ = 1 := fun n ↦ by
    simp only [lamHat, vHat, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos n).le),
      ← mul_add]
    exact inv_mul_cancel₀ (hs_pos n).ne'
  have hlamHat_le : ∀ n, ‖lamHat n‖ ≤ 1 :=
    fun n ↦ by linarith [hnorm_sum_one n, norm_nonneg (vHat n)]
  have hvHat_le : ∀ n, ‖vHat n‖ ≤ 1 := fun n ↦ by linarith [hnorm_sum_one n, norm_nonneg (lamHat n)]
  let K : Set ((E × E) × ((Fin m → ℝ) × E)) :=
    (C ×ˢ C) ×ˢ (Metric.closedBall (0 : Fin m → ℝ) 1 ×ˢ Metric.closedBall (0 : E) 1)
  have hK : IsCompact K :=
    (hC.prod hC).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let seq : ℕ → (E × E) × ((Fin m → ℝ) × E) := fun n ↦ ((x (φ n), y (φ n)), (lamHat n, vHat n))
  have hseq_mem : ∀ n, seq n ∈ K := fun n ↦
    ⟨⟨hx (φ n), hy (φ n)⟩,
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hlamHat_le n,
       by simpa [Metric.mem_closedBall, dist_zero_right] using hvHat_le n⟩⟩
  obtain ⟨⟨⟨xbar, ybar⟩, ⟨lamBar, vBar⟩⟩, hmemK, ψ, hψ_mono, hψ_tendsto⟩ :=
    hK.tendsto_subseq hseq_mem
  have hx_tendsto : Tendsto (fun n ↦ x (φ (ψ n))) atTop (𝓝 xbar) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hψ_tendsto
  have hy_tendsto : Tendsto (fun n ↦ y (φ (ψ n))) atTop (𝓝 ybar) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hψ_tendsto
  have hlam_tendsto : Tendsto (fun n ↦ lamHat (ψ n)) atTop (𝓝 lamBar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hψ_tendsto
  have hv_tendsto : Tendsto (fun n ↦ vHat (ψ n)) atTop (𝓝 vBar) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hψ_tendsto
  have hcluster : MapClusterPt (xbar, ybar) atTop (fun k ↦ (x k, y k)) := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hx_tendsto.prodMk_nhds hy_tendsto).eventually hs)
    rw [frequently_atTop]
    intro a
    exact ⟨φ (ψ (max a N)), le_trans (le_max_left a N) ((hφ_mono.comp hψ_mono).id_le _),
      hN (max a N) (le_max_right _ _)⟩
  have hvBar_mem : vBar ∈ VariationalAnalysis.convexNormalCone C ybar :=
    VariationalAnalysis.convexNormalCone_closed_graph hC.isClosed hy_tendsto hv_tendsto
      (Eventually.of_forall fun n ↦
        VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr (hs_pos (ψ n)).le)
          (hv (φ (ψ n))))
  have hs_inv_tendsto : Tendsto (fun n ↦ (s (ψ n))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ inv_nonneg.mpr (hs_pos (ψ n)).le) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hle : ((n : ℝ) + 1) ≤ s (ψ n) :=
      (by exact_mod_cast Nat.succ_le_succ (hψ_mono.id_le n) : (n : ℝ) + 1 ≤ (ψ n : ℝ) + 1).trans
        (hφ_grow (ψ n))
    rw [one_div]; exact inv_anti₀ (by positivity) hle
  obtain ⟨Bh, hBh⟩ := hh_bdd
  have hh_scaled_tendsto : Tendsto (fun n ↦ (s (ψ n))⁻¹ • h (φ (ψ n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hs_inv_tendsto.mul_const (max Bh 0))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos (ψ n)).le)]
    exact mul_le_mul_of_nonneg_left ((hBh (φ (ψ n))).trans (le_max_left _ _))
      (inv_nonneg.mpr (hs_pos (ψ n)).le)
  have hgrad_tendsto : ∀ j : Fin m,
      Tendsto (fun n ↦ ∇ (fun z ↦ c z j) (x (φ (ψ n)))) atTop (𝓝 (∇ (fun z ↦ c z j) xbar)) :=
    fun j ↦ (hgrad_cont j xbar hmemK.1.1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tendsto
        (Eventually.of_forall fun n ↦ hx (φ (ψ n))))
  have hsum_tendsto :
      Tendsto (fun n ↦ (s (ψ n))⁻¹ • h (φ (ψ n)) +
          (∑ j : Fin m, lamHat (ψ n) j • ∇ (fun z ↦ c z j) (x (φ (ψ n)))) + vHat (ψ n))
        atTop (𝓝 (0 + (∑ j : Fin m, lamBar j • ∇ (fun z ↦ c z j) xbar) + vBar)) :=
    (hh_scaled_tendsto.add (tendsto_sum_smul hlam_tendsto hgrad_tendsto)).add hv_tendsto
  have hzero_seq : ∀ n, (s (ψ n))⁻¹ • h (φ (ψ n)) +
      (∑ j : Fin m, lamHat (ψ n) j • ∇ (fun z ↦ c z j) (x (φ (ψ n)))) + vHat (ψ n) = 0 := fun n ↦ by
    have hst := congrArg ((s (ψ n))⁻¹ • ·) (hstat (φ (ψ n)))
    simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero] at hst
    simpa only [lamHat, vHat, Pi.smul_apply, smul_eq_mul] using hst
  have hlim_zero : (∑ j : Fin m, lamBar j • ∇ (fun z ↦ c z j) xbar) + vBar = 0 := by
    have h0 := tendsto_nhds_unique hsum_tendsto
      (by simpa only [hzero_seq] using tendsto_const_nhds (x := (0 : E)) (f := atTop))
    simpa using h0
  obtain ⟨hlam0, hv0⟩ := (hasSubproblemLICQ_iff).mp (hlicq xbar ybar hcluster)
    lamBar vBar hvBar_mem hlim_zero
  have hnorm_lim : ‖lamBar‖ + ‖vBar‖ = 1 :=
    tendsto_nhds_unique (hlam_tendsto.norm.add hv_tendsto.norm)
      (by simpa only [hnorm_sum_one] using tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  rw [hlam0, hv0, norm_zero, norm_zero, add_zero] at hnorm_lim
  norm_num at hnorm_lim

/-- **Uniform multiplier boundedness under subproblem LICQ on linearized-feasible pairs**:
if `C` is compact, `c` has `H`-Lipschitz gradients on `C`, and `HasSubproblemLICQ c C x y` holds
at every pair `(x, y) ∈ C × C` satisfying `c x j + ⟪∇ c_j(x), y - x⟫ = 0` for all `j`, then
multipliers `(lam, v)` solving `h + ∑ j, lam j • ∇ c_j(x) + v = 0` with `‖h‖ ≤ B` and
`v ∈ N_C(y)` are uniformly bounded. -/
theorem exists_uniform_bound_multipliers_of_subproblemLICQ_on_feasible [FiniteDimensional ℝ E]
    {m : ℕ} {c : E → Fin m → ℝ} {C : Set E} {H B : ℝ}
    (hC : IsCompact C) (hc : HasLipschitzGradOn H C c)
    (hlicq : ∀ x ∈ C, ∀ y ∈ C,
      (∀ j : Fin m, c x j + ⟪∇ (fun z ↦ c z j) x, y - x⟫_ℝ = 0) →
      HasSubproblemLICQ c C x y) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ C, ∀ y ∈ C,
      (∀ j : Fin m, c x j + ⟪∇ (fun z ↦ c z j) x, y - x⟫_ℝ = 0) →
      ∀ (h v : E) (lam : Fin m → ℝ),
        ‖h‖ ≤ B →
        v ∈ VariationalAnalysis.convexNormalCone C y →
        h + (∑ j : Fin m, lam j • ∇ (fun z ↦ c z j) x) + v = 0 →
        ‖lam‖ ≤ M ∧ ‖v‖ ≤ M := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ k : ℕ, ∃ x ∈ C, ∃ y ∈ C,
      (∀ j : Fin m, c x j + ⟪∇ (fun z ↦ c z j) x, y - x⟫_ℝ = 0) ∧
      ∃ (h v : E) (lam : Fin m → ℝ), ‖h‖ ≤ B ∧ v ∈ VariationalAnalysis.convexNormalCone C y ∧
        h + (∑ j : Fin m, lam j • ∇ (fun z ↦ c z j) x) + v = 0 ∧
        ¬ (‖lam‖ ≤ (k : ℝ) ∧ ‖v‖ ≤ (k : ℝ)) := fun k ↦ by
    obtain ⟨x, hx, y, hy, hlin, h, v, lam, hh, hv, hstat, hgt⟩ :=
      hnot (k : ℝ) (Nat.cast_nonneg k)
    exact ⟨x, hx, y, hy, hlin, h, v, lam, hh, hv, hstat, fun hle ↦ (hgt hle.1).not_ge hle.2⟩
  choose x hx y hy hlin h v lam hh hv hstat hgt using hstep
  have hlicq_seq : ∀ xbar ybar, MapClusterPt (xbar, ybar) atTop (fun k ↦ (x k, y k)) →
      HasSubproblemLICQ c C xbar ybar := by
    intro xbar ybar hcluster
    have hxbar : xbar ∈ C := by
      by_contra hnot_mem
      obtain ⟨k, hk⟩ := ((mapClusterPt_iff_frequently.mp hcluster) (Cᶜ ×ˢ univ)
        ((hC.isClosed.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hnot_mem, trivial⟩)).exists
      exact hk.1 (hx k)
    have hybar : ybar ∈ C := by
      by_contra hnot_mem
      obtain ⟨k, hk⟩ := ((mapClusterPt_iff_frequently.mp hcluster) (univ ×ˢ Cᶜ)
        ((isOpen_univ.prod hC.isClosed.isOpen_compl).mem_nhds ⟨trivial, hnot_mem⟩)).exists
      exact hk.2 (hy k)
    have hlin_bar : ∀ j : Fin m, c xbar j + ⟪∇ (fun z ↦ c z j) xbar, ybar - xbar⟫_ℝ = 0 := by
      intro j
      let F : E × E → ℝ := fun p ↦ c p.1 j + ⟪∇ (fun z ↦ c z j) p.1, p.2 - p.1⟫_ℝ
      have hF_cont : ContinuousOn F (C ×ˢ C) :=
        ((hc.continuousOn_coord j).comp (continuous_fst.continuousOn (s := C ×ˢ C))
          (fun _ hp ↦ hp.1)).add
          (((hc.continuousOn_gradient j).comp (continuous_fst.continuousOn (s := C ×ˢ C))
            (fun _ hp ↦ hp.1)).inner (continuous_snd.sub continuous_fst).continuousOn)
      by_contra hne
      obtain ⟨U, hU_open, hU_mem, hU_sub⟩ := mem_nhdsWithin.mp
        ((hF_cont (xbar, ybar) ⟨hxbar, hybar⟩).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hne))
      obtain ⟨k, hk⟩ :=
        ((mapClusterPt_iff_frequently.mp hcluster) U (hU_open.mem_nhds hU_mem)).exists
      exact hU_sub ⟨hk, ⟨hx k, hy k⟩⟩ (hlin k j)
    exact hlicq xbar hxbar ybar hybar hlin_bar
  obtain ⟨M, _, hM_bound⟩ :=
    exists_bound_multipliers_of_subproblemLICQ hC hc.continuousOn_gradient hx hy ⟨B, hh⟩ hv hstat
      hlicq_seq
  obtain ⟨k, hk⟩ := exists_nat_gt M
  exact (hgt k) ⟨(hM_bound k).1.trans hk.le, (hM_bound k).2.trans hk.le⟩

/-- Deterministic KKT stationarity at accumulation points: along a sequence `{x k}` in compact `C`
with `L`-Lipschitz objective `r`, `H`-Lipschitz smooth constraints `c`, bounded nonnegative `α k`,
`g k ∈ ∂_C r(x k)`, subproblem KKT solutions `(dBar k, lamBar (k+1), vBar k)` with bounded
multipliers `{lamBar (k+1)}`, if `dBar k → 0` and `gBar k - g k → 0`, then every cluster point
`xbar` of `{x k}` satisfies `IsEqConsKKTPoint r c C xbar`. -/
theorem eqcons_clusterPt_isEqConsKKTPoint [FiniteDimensional ℝ E] {m : ℕ}
    {C : Set E} {r : E → ℝ} {c : E → Fin m → ℝ} {L : ℝ≥0} {H Bα : ℝ}
    (hC : IsCompact C) (hlip : LipschitzWith L r) (hc : HasLipschitzGradOn H C c)
    {α : ℕ → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα_upper : ∀ k, α k ≤ Bα)
    {x g gBar dBar vBar : ℕ → E} {lamBar : ℕ → Fin m → ℝ}
    (hx_all : ∀ k, x k ∈ C)
    (hg_all : ∀ k, g k ∈ VariationalAnalysis.clarkeGradSubdiff r (x k))
    (hsto_all : ∀ k,
      IsEqConsSubproblemKKT c C (x k) (gBar k) (α k) (dBar k) (lamBar (k + 1)) (vBar k))
    (hlam_bdd : ∃ lamU : ℝ, ∀ k, ‖lamBar (k + 1)‖ ≤ lamU)
    (hdBar_lim : Tendsto dBar atTop (𝓝 0))
    (hgerr_lim : Tendsto (fun k ↦ gBar k - g k) atTop (𝓝 0))
    {xbar : E} (hcluster : MapClusterPt xbar atTop x) :
    IsEqConsKKTPoint r c C xbar := by
  obtain ⟨lamU, hlamU⟩ := hlam_bdd
  have hex_sub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ x (φ n)) atTop (𝓝 xbar) := by
    obtain ⟨φ, hφ_mono, hφ_dist⟩ := exists_strictMono_of_forall_ge
      (Q := fun n k ↦ dist (x k) xbar < ((n : ℝ) + 1)⁻¹)
      (fun {a b k} hab hbk ↦ lt_of_lt_of_le hbk (inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hab)))
      (fun n ↦ by
        obtain ⟨k, hkn, hk⟩ := (frequently_atTop.mp ((mapClusterPt_iff_frequently.mp hcluster)
          (Metric.ball xbar (((n : ℝ) + 1)⁻¹)) (Metric.ball_mem_nhds xbar (by positivity)))) n
        exact ⟨k, hkn, Metric.mem_ball.mp hk⟩)
    refine ⟨φ, hφ_mono, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hφ_dist n).trans (lt_of_le_of_lt ?_ (by simpa only [one_div] using hN))⟩
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  obtain ⟨φ, hφ_mono, hx_sub⟩ := hex_sub
  let K : Set (E × (Fin m → ℝ)) :=
    Metric.closedBall (0 : E) (L : ℝ) ×ˢ Metric.closedBall (0 : Fin m → ℝ) (max lamU 0)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hseq_K : ∀ n, (g (φ n), lamBar (φ n + 1)) ∈ K := fun n ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_le_of_mem_clarkeGradSubdiff_of_lipschitzWith hlip (hg_all (φ n)),
     by rw [Metric.mem_closedBall, dist_zero_right]; exact (hlamU (φ n)).trans (le_max_left _ _)⟩
  obtain ⟨⟨gbar, lambar⟩, _, ψ, hψ_mono, hglam_sub⟩ := hK.tendsto_subseq hseq_K
  let idx : ℕ → ℕ := fun n ↦ φ (ψ n)
  have hidx_mono : StrictMono idx := hφ_mono.comp hψ_mono
  have hx_lim : Tendsto (fun n ↦ x (idx n)) atTop (𝓝 xbar) := hx_sub.comp hψ_mono.tendsto_atTop
  have hg_lim : Tendsto (fun n ↦ g (idx n)) atTop (𝓝 gbar) :=
    continuous_fst.continuousAt.tendsto.comp hglam_sub
  have hlam_lim : Tendsto (fun n ↦ lamBar (idx n + 1)) atTop (𝓝 lambar) :=
    continuous_snd.continuousAt.tendsto.comp hglam_sub
  have hdBar_sub : Tendsto (fun n ↦ dBar (idx n)) atTop (𝓝 0) :=
    hdBar_lim.comp hidx_mono.tendsto_atTop
  have hgerr_sub : Tendsto (fun n ↦ gBar (idx n) - g (idx n)) atTop (𝓝 0) :=
    hgerr_lim.comp hidx_mono.tendsto_atTop
  have hxbar_mem : xbar ∈ C := hC.isClosed.mem_of_tendsto hx_lim
    (Eventually.of_forall fun n ↦ hx_all (idx n))
  have hx_within : Tendsto (fun n ↦ x (idx n)) atTop (𝓝[C] xbar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
      (Eventually.of_forall fun n ↦ hx_all (idx n))
  have hgrad_lim : ∀ j : Fin m,
      Tendsto (fun n ↦ ∇ (fun z ↦ c z j) (x (idx n))) atTop (𝓝 (∇ (fun z ↦ c z j) xbar)) :=
    fun j ↦ (hc.continuousOn_gradient j xbar hxbar_mem).tendsto.comp hx_within
  have hc_zero : ∀ j : Fin m, c xbar j = 0 := fun j ↦ by
    have hsum_lim : Tendsto (fun n ↦ c (x (idx n)) j +
        ⟪∇ (fun z ↦ c z j) (x (idx n)), dBar (idx n)⟫_ℝ) atTop (𝓝 (c xbar j + 0)) :=
      ((hc.continuousOn_coord j xbar hxbar_mem).tendsto.comp hx_within).add
        (by simpa only [inner_zero_right] using (hgrad_lim j).inner hdBar_sub)
    have hzero : ∀ n, c (x (idx n)) j +
        ⟪∇ (fun z ↦ c z j) (x (idx n)), dBar (idx n)⟫_ℝ = 0 := fun n ↦
      ((isEqConsSubproblemKKT_iff).mp (hsto_all (idx n))).2.2.1 j
    simpa using tendsto_nhds_unique hsum_lim
      (by simpa only [hzero] using tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  have hlip_at : VariationalAnalysis.IsLocallyLipschitzAt r xbar :=
    ⟨(L : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
      ⟨Set.univ, univ_mem, hlip.lipschitzOnWith⟩⟩
  have hgbar_mem : gbar ∈ VariationalAnalysis.clarkeGradSubdiff r xbar :=
    VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto hlip_at hx_lim hg_lim
      (Eventually.of_forall fun n ↦ hg_all (idx n))
  have hαd_sub : Tendsto (fun n ↦ α (idx n) • dBar (idx n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B : ℝ := max Bα 0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hdBar_sub).const_mul B)
    rw [norm_smul, Real.norm_of_nonneg (hα0 (idx n))]
    exact mul_le_mul_of_nonneg_right ((hα_upper (idx n)).trans (le_max_left _ _)) (norm_nonneg _)
  have hlamgrad_lim := tendsto_sum_smul hlam_lim hgrad_lim
  have hvBar_eq : ∀ n, vBar (idx n) =
      -(g (idx n) + (gBar (idx n) - g (idx n)) + α (idx n) • dBar (idx n) +
        ∑ j : Fin m, lamBar (idx n + 1) j • ∇ (fun z ↦ c z j) (x (idx n))) := fun n ↦ by
    have hstat := ((isEqConsSubproblemKKT_iff).mp (hsto_all (idx n))).2.2.2.2
    exact eq_neg_of_add_eq_zero_right (by simpa only [add_sub_cancel] using hstat)
  have hvBar_lim : Tendsto (fun n ↦ vBar (idx n)) atTop
      (𝓝 (-(gbar + ∑ j : Fin m, lambar j • ∇ (fun z ↦ c z j) xbar))) := by
    have hlim := (((hg_lim.add hgerr_sub).add hαd_sub).add hlamgrad_lim).neg
    simpa only [hvBar_eq, add_zero] using hlim
  have hxd_lim : Tendsto (fun n ↦ x (idx n) + dBar (idx n)) atTop (𝓝 xbar) := by
    simpa only [add_zero] using hx_lim.add hdBar_sub
  have hv_normal : -(gbar + ∑ j : Fin m, lambar j • ∇ (fun z ↦ c z j) xbar) ∈
      VariationalAnalysis.convexNormalCone C xbar :=
    VariationalAnalysis.convexNormalCone_closed_graph hC.isClosed hxd_lim hvBar_lim
      (Eventually.of_forall fun n ↦
        ((isEqConsSubproblemKKT_iff).mp (hsto_all (idx n))).2.2.2.1)
  exact isEqConsKKTPoint_iff.mpr ⟨hxbar_mem, hc_zero, gbar, hgbar_mem, lambar,
    -(gbar + ∑ j : Fin m, lambar j • ∇ (fun z ↦ c z j) xbar), hv_normal, add_neg_cancel _⟩

end KKTAndLICQ

end Papers.arxiv_2304_04380
