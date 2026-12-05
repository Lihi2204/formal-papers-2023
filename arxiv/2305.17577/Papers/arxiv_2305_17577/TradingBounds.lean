module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Deride, A. Jofré, R. T. Rockafellar,
   "Reaching an equilibrium of prices and holdings of goods through direct buying and selling",
   arXiv:2305.17577, https://arxiv.org/abs/2305.17577v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17577.EquilibriumCharacterization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Invariant Holding Sets, Curvature Bounds, and Trading Improvement Bounds

Formalizes the first part of Section 4 (`Eqs. (4.1)–(4.9)` and Theorem 2) of J. Deride, A. Jofré,
and R. T. Rockafellar, *"Reaching an equilibrium of prices and holdings of goods through direct
buying and selling"* (`arXiv:2305.17577v1`).

## Main results

- `convex_holdingInvariantSet`, `isCompact_holdingInvariantSet`, `trajectory_invariants`:
  convexity, compactness, and trajectory invariance of the holding sets `C_i` in Eq. `(4.3)`
  together with supply conservation `(3.12)` and utility monotonicity.
- `line_hasDerivAt_section4`, `ray_hasDerivAt_section4`, `ray_second_hasDerivAt_section4`,
  `ray_quadratic_lower_bound`: directional derivative and quadratic Taylor lower-bound helpers
  `(4.7)` along trading rays.
- `exists_uniform_trading_curvature_bound`: uniform derivative, price-threshold, and Hessian
  bounds `(4.4)–(4.6)` on `C_i × [pmin_j, pmax_j]`.
- `trading_utility_improvement_bound`: sharpened **Theorem 2**, giving individual ray gains
  `μ δ_{i j}^2` in `(4.8)–(4.9)` and executed bilateral trade gains
  `μ δ_{i₁ j} min(δ_{i₁ j}, δ_{i₂ j})` and `μ δ_{i₂ j} min(δ_{i₁ j}, δ_{i₂ j})`, matching the
  symmetric `(4.2)` bound whenever `δ_{i₁ j} = δ_{i₂ j}` and remaining sharp under asymmetric
  premiums.
-/

public section

open scoped BigOperators Topology ContDiff
open Filter Set

namespace Papers.arxiv_2305_17577

/-! ### 1. Invariant Compact Convex Holding Sets and Trajectories -/

/-- Convexity of the invariant holding set determined by lower utility level `u x₀` and
coordinatewise upper bound `s` on `essentialOrthant J`. -/
theorem convex_holdingInvariantSet {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hconc : ConcaveOn ℝ (essentialOrthant J) u)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (s : Fin (n + 1) → ℝ) :
    Convex ℝ (holdingInvariantSet u J x₀ s) := by
  intro x hx y hy a b ha hb hab
  rw [mem_holdingInvariantSet_iff] at hx hy ⊢
  refine ⟨convex_essentialOrthant J hx.1 hy.1 ha hb hab, ?_, fun j ↦ ?_⟩
  · have hc := hconc.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hc
    calc u x₀ = a * u x₀ + b * u x₀ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * u x + b * u y := add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
          (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ ≤ u (a • x + b • y) := hc
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * x.ofLp j + b * y.ofLp j
        ≤ a * s j + b * s j := add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 j) ha)
          (mul_le_mul_of_nonneg_left (hy.2.2 j) hb)
      _ = s j := by rw [← add_mul, hab, one_mul]

/-- Compactness of the invariant holding set for any admissible utility `u` and initial point
`x₀ ∈ essentialOrthant J`. -/
theorem isCompact_holdingInvariantSet {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ essentialOrthant J)
    (s : Fin (n + 1) → ℝ) :
    IsCompact (holdingInvariantSet u J x₀ s) := by
  rw [isAdmissibleUtility_iff] at hu
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have heq : holdingInvariantSet u J x₀ s =
        {x ∈ essentialOrthant J | u x₀ ≤ u x} ∩
          ⋂ j : Fin (n + 1), {x : EuclideanSpace ℝ (Fin (n + 1)) | x.ofLp j ≤ s j} := by
      ext x
      rw [mem_holdingInvariantSet_iff]
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [heq]
    refine (hu.2.2.2.2.2 x₀ hx₀).inter (isClosed_iInter fun j ↦ ?_)
    exact isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j) continuous_const
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (∑ j : Fin (n + 1), (max 0 (s j)) ^ 2), fun x hx ↦ ?_⟩
    rw [mem_holdingInvariantSet_iff] at hx
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_nn : 0 ≤ x.ofLp j := (mem_essentialOrthant_iff.1 hx.1).1 j
    have hj_le : x.ofLp j ≤ max 0 (s j) := (hx.2.2 j).trans (le_max_right 0 (s j))
    exact sq_le_sq' (by linarith) hj_le

/-- Every state along a bilateral trading trajectory remains admissible, conserves total supply,
weakly increases every agent's utility, and stays inside `holdingInvariantSet`. -/
theorem trajectory_invariants {m n : ℕ} [DecidableEq (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : ℕ → Fin m → Fin (n + 1) → ℝ}
    (hu : ∀ i, IsAdmissibleUtility (u i) (J i))
    (hx0 : ∀ i, x 0 i ∈ essentialOrthant (J i))
    (htraj : IsTradingTrajectory u J x δ) :
    (∀ k i, x k i ∈ essentialOrthant (J i)) ∧
      (∀ k j, totalSupply (x k) j = totalSupply (x 0) j) ∧
      (∀ k i, u i (x k i) ≤ u i (x (k + 1) i)) ∧
      (∀ k i, x k i ∈ holdingInvariantSet (u i) (J i) (x 0 i) (totalSupply (x 0))) := by
  rw [isTradingTrajectory_def] at htraj
  have hmain : ∀ k : ℕ, (∀ i, x k i ∈ essentialOrthant (J i)) ∧
      (∀ j, totalSupply (x k) j = totalSupply (x 0) j) := by
    intro k
    induction k with
    | zero => exact ⟨hx0, fun _ ↦ rfl⟩
    | succ k ih =>
      rcases htraj.2 k with ⟨i₁, i₂, j, π, havail, hx_eq, _⟩ | ⟨_, hx_eq, _⟩
      · rw [hx_eq]
        have hne := executeTrade_ne_agents havail (htraj.1 k i₁ j) (htraj.1 k i₂ j)
        exact ⟨fun i ↦ executeTrade_mem_essentialOrthant hu ih.1 havail
            (htraj.1 k i₁ j) (htraj.1 k i₂ j) i,
          fun l ↦ (executeTrade_totalSupply u J (x k) hne j l π).trans (ih.2 l)⟩
      · rw [hx_eq]
        exact ih
  have hstep_mono : ∀ k i, u i (x k i) ≤ u i (x (k + 1) i) := by
    intro k i
    rcases htraj.2 k with ⟨i₁, i₂, j, π, havail, hx_eq, _⟩ | ⟨_, hx_eq, _⟩
    · rw [hx_eq]
      have hpar := executeTrade_strict_pareto_step (hu i₁) (hu i₂)
        ((hmain k).1 i₁) ((hmain k).1 i₂) havail (htraj.1 k i₁ j) (htraj.1 k i₂ j)
      by_cases hi1 : i = i₁
      · subst hi1; exact hpar.1.le
      · by_cases hi2 : i = i₂
        · subst hi2; exact hpar.2.1.le
        · rw [hpar.2.2 i hi1 hi2]
    · rw [hx_eq]
  have h0_mono : ∀ k i, u i (x 0 i) ≤ u i (x k i) := by
    intro k i
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hstep_mono k i)
  refine ⟨fun k ↦ (hmain k).1, fun k ↦ (hmain k).2, hstep_mono, fun k i ↦ ?_⟩
  rw [mem_holdingInvariantSet_iff]
  refine ⟨(hmain k).1 i, h0_mono k i, fun j ↦ ?_⟩
  rw [← (hmain k).2 j, totalSupply_def]
  exact Finset.single_le_sum (fun i' _ ↦ (mem_essentialOrthant_iff.1 ((hmain k).1 i')).1 j)
    (Finset.mem_univ i)

/-! ### 2. Ray Calculus and Uniform Curvature Bounds on Invariant Sets -/

/-- Derivative of an affine ray `s ↦ x + s • v` in Euclidean space. -/
theorem line_hasDerivAt_section4 {n : ℕ} (x v : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

/-- First directional derivative along a ray `s ↦ u (x + s • v)` on a `C^2` open neighborhood. -/
theorem ray_hasDerivAt_section4 {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x v : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ} (ht : x + t • v ∈ U) :
    HasDerivAt (fun s : ℝ ↦ u (x + s • v)) (fderiv ℝ u (x + t • v) v) t := by
  have hcd : ContDiffAt ℝ 2 u (x + t • v) := hu.contDiffAt (hU.mem_nhds ht)
  exact (hcd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (line_hasDerivAt_section4 x v t)

/-- Second directional derivative along a ray `s ↦ fderiv ℝ u (x + s • v) v` on a `C^2` open
neighborhood. -/
theorem ray_second_hasDerivAt_section4 {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x v : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ} (ht : x + t • v ∈ U) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (x + s • v) v)
      (fderiv ℝ (fderiv ℝ u) (x + t • v) v v) t := by
  have hcd : ContDiffAt ℝ 2 u (x + t • v) := hu.contDiffAt (hU.mem_nhds ht)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ u) (x + t • v) :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp := hdiff2.hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt_section4 x v t)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp

/-- Quadratic Taylor lower bound along a ray `[0, b]` from a lower bound on the second
directional derivative. -/
theorem ray_quadratic_lower_bound {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x v : EuclideanSpace ℝ (Fin (n + 1))} {b β : ℝ} (hb : 0 ≤ b)
    (hsegU : ∀ t ∈ Set.Icc (0 : ℝ) b, x + t • v ∈ U)
    (hhess : ∀ t ∈ Set.Icc (0 : ℝ) b, -β ≤ fderiv ℝ (fderiv ℝ u) (x + t • v) v v) :
    ∀ t ∈ Set.Icc (0 : ℝ) b,
      u x + fderiv ℝ u x v * t - (1 / 2 : ℝ) * β * t ^ 2 ≤ u (x + t • v) := by
  let g₁ : ℝ → ℝ := fun t ↦ fderiv ℝ u (x + t • v) v + β * t
  have hg₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) b,
      HasDerivAt g₁ (fderiv ℝ (fderiv ℝ u) (x + t • v) v v + β) t := by
    intro t ht
    convert (ray_second_hasDerivAt_section4 hU hu (hsegU t ht)).add
      ((hasDerivAt_id' t).const_mul β) using 1
    ring
  have hg₁_mono : MonotoneOn g₁ (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun t ht ↦ (hg₁_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg₁_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg₁_deriv t (interior_subset ht)).deriv]
        linarith [hhess t (interior_subset ht)])
  have hd1_bound : ∀ t ∈ Set.Icc (0 : ℝ) b,
      fderiv ℝ u x v - β * t ≤ fderiv ℝ u (x + t • v) v := by
    intro t ht
    have h0 := hg₁_mono ⟨le_rfl, hb⟩ ht ht.1
    simp only [g₁, zero_smul, add_zero, mul_zero] at h0
    linarith
  let g₂ : ℝ → ℝ := fun t ↦ u (x + t • v) - (fderiv ℝ u x v * t - (1 / 2 : ℝ) * β * t ^ 2)
  have hg₂_deriv : ∀ t ∈ Set.Icc (0 : ℝ) b,
      HasDerivAt g₂ (fderiv ℝ u (x + t • v) v - (fderiv ℝ u x v - β * t)) t := by
    intro t ht
    have hpoly : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u x v * s - (1 / 2 : ℝ) * β * s ^ 2)
        (fderiv ℝ u x v - β * t) t := by
      have hsq : (fun s : ℝ ↦ fderiv ℝ u x v * s - (1 / 2 : ℝ) * β * s ^ 2) =
          fun s : ℝ ↦ fderiv ℝ u x v * s - (1 / 2 : ℝ) * β * (s * s) := by
        ext s; ring
      rw [hsq]
      convert ((hasDerivAt_id' t).const_mul (fderiv ℝ u x v)).sub
        (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul ((1 / 2 : ℝ) * β)) using 1
      ring
    exact (ray_hasDerivAt_section4 hU hu (hsegU t ht)).sub hpoly
  have hg₂_mono : MonotoneOn g₂ (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun t ht ↦ (hg₂_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg₂_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg₂_deriv t (interior_subset ht)).deriv]
        linarith [hd1_bound t (interior_subset ht)])
  intro t ht
  have h0 := hg₂_mono ⟨le_rfl, hb⟩ ht ht.1
  simp only [g₂, zero_smul, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero] at h0
  linarith

/-- Continuity of coordinate partial derivatives of an admissible utility on an invariant
holding set. -/
theorem partialDeriv_continuousOn_holdingInvariantSet {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {J : Set (Fin (n + 1))}
    (hu : IsAdmissibleUtility u J) (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (s : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    ContinuousOn (fun y ↦ partialDeriv u y k) (holdingInvariantSet u J x₀ s) := by
  rw [isAdmissibleUtility_iff] at hu
  obtain ⟨_, _, ⟨U, hU, hJU, hC2⟩, _, _, _⟩ := hu
  have hsub : holdingInvariantSet u J x₀ s ⊆ U :=
    fun y hy ↦ hJU (mem_holdingInvariantSet_iff.1 hy).1
  have hf1 : ContinuousOn (fderiv ℝ u) U :=
    hC2.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hev := (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single k (1 : ℝ))).continuous.comp_continuousOn hf1
  simp_rw [partialDeriv_def]
  exact hev.mono hsub

/-- Continuity of price thresholds of an admissible utility on an invariant holding set. -/
theorem priceThreshold_continuousOn_holdingInvariantSet {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {J : Set (Fin (n + 1))}
    (hu : IsAdmissibleUtility u J) (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (s : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ContinuousOn (fun y ↦ priceThreshold u y j) (holdingInvariantSet u J x₀ s) := by
  have hp0 : ∀ y ∈ holdingInvariantSet u J x₀ s, partialDeriv u y 0 ≠ 0 := by
    intro y hy
    have hu' := isAdmissibleUtility_iff.1 hu
    exact (hu'.2.2.2.1 y (mem_holdingInvariantSet_iff.1 hy).1 0).ne'
  simp_rw [priceThreshold_def]
  exact (partialDeriv_continuousOn_holdingInvariantSet hu x₀ s j).div
    (partialDeriv_continuousOn_holdingInvariantSet hu x₀ s 0) hp0

private lemma exists_hessian_lower_bound {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : IsAdmissibleUtility u Set.univ)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ essentialOrthant Set.univ)
    {s : Fin (n + 1) → ℝ} (hs : ∀ k, x₀.ofLp k ≤ s k)
    (j : Fin (n + 1)) {lo hi : ℝ} (hlo : lo ≤ hi) :
    ∃ β > 0,
      ∀ y ∈ holdingInvariantSet u Set.univ x₀ s, ∀ π ∈ Set.Icc lo hi,
        -β ≤ fderiv ℝ (fderiv ℝ u) y (tradeStep j π) (tradeStep j π) := by
  let K := holdingInvariantSet u Set.univ x₀ s ×ˢ Set.Icc lo hi
  have hK_comp : IsCompact K := (isCompact_holdingInvariantSet hu hx₀ s).prod isCompact_Icc
  have hx₀_mem : x₀ ∈ holdingInvariantSet u Set.univ x₀ s :=
    mem_holdingInvariantSet_iff.2 ⟨hx₀, le_rfl, hs⟩
  have hK_ne : K.Nonempty := ⟨⟨x₀, lo⟩, hx₀_mem, Set.left_mem_Icc.2 hlo⟩
  rw [isAdmissibleUtility_iff] at hu
  obtain ⟨_, _, ⟨U, hU, hJU, hC2⟩, _, _, _⟩ := hu
  have hstep_cont : Continuous (fun π : ℝ ↦ tradeStep j π) := by
    have heq : (fun π : ℝ ↦ tradeStep j π) =
        fun π : ℝ ↦ π • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) -
          EuclideanSpace.single j (1 : ℝ) := by
      ext π k
      simp only [tradeStep_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply]
      split_ifs <;> ring
    rw [heq]
    exact (continuous_id.smul continuous_const).sub continuous_const
  have hf2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ u)) U :=
    (hC2.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have hq_cont : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
        fderiv ℝ (fderiv ℝ u) z.1 (tradeStep j z.2) (tradeStep j z.2)) K := by
    intro z hz
    have hzU : z.1 ∈ U := hJU (mem_holdingInvariantSet_iff.1 hz.1).1
    have h1 : ContinuousWithinAt
        (fun w : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ fderiv ℝ (fderiv ℝ u) w.1) K z :=
      (hf2_cont z.1 hzU).comp continuousWithinAt_fst
        (fun w hw ↦ hJU (mem_holdingInvariantSet_iff.1 hw.1).1)
    have h2 : ContinuousWithinAt
        (fun w : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ tradeStep j w.2) K z :=
      (hstep_cont.comp continuous_snd).continuousWithinAt
    exact (h1.clm_apply h2).clm_apply h2
  obtain ⟨zmin, _, hzmin_min⟩ := hK_comp.exists_isMinOn hK_ne hq_cont
  let val := fderiv ℝ (fderiv ℝ u) zmin.1 (tradeStep j zmin.2) (tradeStep j zmin.2)
  refine ⟨max 1 (-val), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y hy π hπ ↦ ?_⟩
  have hle_val : val ≤ fderiv ℝ (fderiv ℝ u) y (tradeStep j π) (tradeStep j π) :=
    hzmin_min (Set.mk_mem_prod hy hπ)
  have hneg_le : -max 1 (-val) ≤ val := by
    have : -val ≤ max 1 (-val) := le_max_right _ _
    linarith
  exact hneg_le.trans hle_val

/-- Uniform positive lower bounds on numéraire marginal utility, positive price-threshold
intervals, and Hessian lower bounds along bilateral trading directions over compact invariant
holding sets. -/
theorem exists_uniform_trading_curvature_bound {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ∀ i, IsAdmissibleUtility (u i) Set.univ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (hx₀ : ∀ i, x₀ i ∈ positiveOrthant n)
    (s : Fin (n + 1) → ℝ)
    (hs : ∀ i j, (x₀ i).ofLp j ≤ s j) :
    ∃ (α : Fin m → ℝ) (β : Fin m → Fin (n + 1) → ℝ) (pmin pmax : Fin (n + 1) → ℝ),
      (∀ i, 0 < α i) ∧
      (∀ i j, 0 < β i j) ∧
      (∀ j, 0 < pmin j ∧ pmin j ≤ pmax j) ∧
      (∀ i, ∀ y ∈ holdingInvariantSet (u i) Set.univ (x₀ i) s,
        α i ≤ partialDeriv (u i) y 0) ∧
      (∀ i j, j ≠ 0 → ∀ y ∈ holdingInvariantSet (u i) Set.univ (x₀ i) s,
        priceThreshold (u i) y j ∈ Set.Icc (pmin j) (pmax j)) ∧
      (∀ i j, j ≠ 0 → ∀ y ∈ holdingInvariantSet (u i) Set.univ (x₀ i) s,
        ∀ π ∈ Set.Icc (pmin j) (pmax j),
          -β i j ≤ fderiv ℝ (fderiv ℝ (u i)) y (tradeStep j π) (tradeStep j π)) := by
  have hx₀_ess : ∀ i, x₀ i ∈ essentialOrthant Set.univ := fun i ↦
    essentialOrthant_univ n ▸ hx₀ i
  have hC_comp : ∀ i, IsCompact (holdingInvariantSet (u i) Set.univ (x₀ i) s) :=
    fun i ↦ isCompact_holdingInvariantSet (hu i) (hx₀_ess i) s
  have hC_ne : ∀ i, (holdingInvariantSet (u i) Set.univ (x₀ i) s).Nonempty :=
    fun i ↦ ⟨x₀ i, mem_holdingInvariantSet_iff.2 ⟨hx₀_ess i, le_rfl, hs i⟩⟩
  have hα_ex : ∀ i, ∃ αi > 0,
      ∀ y ∈ holdingInvariantSet (u i) Set.univ (x₀ i) s,
        αi ≤ partialDeriv (u i) y 0 := by
    intro i
    obtain ⟨ymin, hymin_mem, hymin_min⟩ := (hC_comp i).exists_isMinOn (hC_ne i)
      (partialDeriv_continuousOn_holdingInvariantSet (hu i) (x₀ i) s 0)
    have hui := isAdmissibleUtility_iff.1 (hu i)
    exact ⟨partialDeriv (u i) ymin 0,
      hui.2.2.2.1 ymin (mem_holdingInvariantSet_iff.1 hymin_mem).1 0,
      fun y hy ↦ hymin_min hy⟩
  choose α hα_pos hα_le using hα_ex
  have hp_ex : ∀ j : Fin (n + 1), ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      ∀ i, ∀ y ∈ holdingInvariantSet (u i) Set.univ (x₀ i) s,
        priceThreshold (u i) y j ∈ Set.Icc lo hi := by
    intro j
    by_cases hm : Nonempty (Fin m)
    · have hi_ex : ∀ i, ∃ loi hii : ℝ, 0 < loi ∧ loi ≤ hii ∧
          ∀ y ∈ holdingInvariantSet (u i) Set.univ (x₀ i) s,
            priceThreshold (u i) y j ∈ Set.Icc loi hii := by
        intro i
        have hcont := priceThreshold_continuousOn_holdingInvariantSet (hu i) (x₀ i) s j
        obtain ⟨ymin, hymin_mem, hymin_min⟩ := (hC_comp i).exists_isMinOn (hC_ne i) hcont
        obtain ⟨ymax, hymax_mem, hymax_max⟩ := (hC_comp i).exists_isMaxOn (hC_ne i) hcont
        exact ⟨priceThreshold (u i) ymin j, priceThreshold (u i) ymax j,
          priceThreshold_pos (hu i) (mem_holdingInvariantSet_iff.1 hymin_mem).1 j,
          hymin_min hymax_mem, fun y hy ↦ ⟨hymin_min hy, hymax_max hy⟩⟩
      choose loi hii hloi_pos hloi_le hbnd using hi_ex
      let lo := Finset.inf' Finset.univ Finset.univ_nonempty loi
      let hi := Finset.sup' Finset.univ Finset.univ_nonempty hii
      have hlo_pos : 0 < lo := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hloi_pos i
      obtain ⟨i₀⟩ := hm
      have hlo_le_hi : lo ≤ hi :=
        (Finset.inf'_le loi (Finset.mem_univ i₀)).trans
          ((hloi_le i₀).trans (Finset.le_sup' hii (Finset.mem_univ i₀)))
      refine ⟨lo, hi, hlo_pos, hlo_le_hi, fun i y hy ↦ ⟨?_, ?_⟩⟩
      · exact (Finset.inf'_le loi (Finset.mem_univ i)).trans (hbnd i y hy).1
      · exact (hbnd i y hy).2.trans (Finset.le_sup' hii (Finset.mem_univ i))
    · exact ⟨1, 1, zero_lt_one, le_rfl, fun i ↦ False.elim (hm ⟨i⟩)⟩
  choose pmin pmax hpmin_pos hpmin_le hp_mem using hp_ex
  have hβ_ex : ∀ i j, ∃ βij > 0,
      ∀ y ∈ holdingInvariantSet (u i) Set.univ (x₀ i) s,
        ∀ π ∈ Set.Icc (pmin j) (pmax j),
          -βij ≤ fderiv ℝ (fderiv ℝ (u i)) y (tradeStep j π) (tradeStep j π) :=
    fun i j ↦ exists_hessian_lower_bound (hu i) (hx₀_ess i) (hs i) j (hpmin_le j)
  choose β hβ_pos hβ_le using hβ_ex
  exact ⟨α, β, pmin, pmax, hα_pos, hβ_pos, fun j ↦ ⟨hpmin_pos j, hpmin_le j⟩,
    fun i y hy ↦ hα_le i y hy, fun i j _ ↦ hp_mem j i, fun i j _ ↦ hβ_le i j⟩

/-! ### 3. Sharpened Lower Bounds on Trading Utility Improvements -/

/-- Lower bounds on utility improvements from bilateral trading under strictly positive holdings:
there exists `μ > 0` depending only on `(u, x₀)` such that for any available bilateral trade
`(i₁, i₂, j, π)` from any invariant state `x` under premiums `δ > 0`, the seller's and buyer's
individual optimal ray utilities improve by at least `μ * (δ i₁ j) ^ 2` and `μ * (δ i₂ j) ^ 2`
respectively, and the executed trade improves both agents' utilities by at least
`μ * δ i₁ j * min (δ i₁ j) (δ i₂ j)` and `μ * δ i₂ j * min (δ i₁ j) (δ i₂ j)`. -/
theorem trading_utility_improvement_bound {m n : ℕ} [DecidableEq (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ∀ i, IsAdmissibleUtility (u i) Set.univ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (hx₀ : ∀ i, x₀ i ∈ positiveOrthant n) :
    ∃ μ > 0,
      ∀ (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
        (δ : Fin m → Fin (n + 1) → ℝ)
        (i₁ i₂ : Fin m) (j : Fin (n + 1)) (π : ℝ),
        (∀ i, x i ∈ holdingInvariantSet (u i) Set.univ (x₀ i) (totalSupply x₀)) →
        (∀ i k, 0 < δ i k) →
        IsTradeAvailable u x δ i₁ i₂ j π →
        let x' := executeTrade u (fun _ ↦ Set.univ) x i₁ i₂ j π
        u i₁ (x i₁) + μ * (δ i₁ j) ^ 2 ≤
            sellUtility (u i₁) (x i₁) j π
              (sellerOptimalQty (u i₁) Set.univ (x i₁) j π) ∧
          u i₂ (x i₂) + μ * (δ i₂ j) ^ 2 ≤
            buyUtility (u i₂) (x i₂) j π
              (buyerOptimalQty (u i₂) Set.univ (x i₂) j π) ∧
          u i₁ (x i₁) + μ * δ i₁ j * min (δ i₁ j) (δ i₂ j) ≤ u i₁ (x' i₁) ∧
          u i₂ (x i₂) + μ * δ i₂ j * min (δ i₁ j) (δ i₂ j) ≤ u i₂ (x' i₂) := by
  by_cases hm : Nonempty (Fin m)
  · have hx₀_pos : ∀ i k, 0 < (x₀ i).ofLp k := fun i k ↦ (mem_positiveOrthant_iff.1 (hx₀ i)) k
    have hx₀_le : ∀ i k, (x₀ i).ofLp k ≤ totalSupply x₀ k := by
      intro i k
      rw [totalSupply_def]
      exact Finset.single_le_sum (fun i' _ ↦ (hx₀_pos i' k).le) (Finset.mem_univ i)
    obtain ⟨_, _, pmin₀, pmax₀, _, _, hp0_b, _, hp0_mem, _⟩ :=
      exists_uniform_trading_curvature_bound hu x₀ hx₀ (totalSupply x₀) hx₀_le
    let sExt : Fin (n + 1) → ℝ := fun k ↦
      if k = 0 then totalSupply x₀ 0 + ∑ l : Fin (n + 1), totalSupply x₀ l * pmax₀ l
      else totalSupply x₀ k + totalSupply x₀ 0 / pmin₀ k
    have hsup_nn : ∀ l, 0 ≤ totalSupply x₀ l := fun l ↦ by
      rw [totalSupply_def]
      exact Finset.sum_nonneg fun i' _ ↦ (hx₀_pos i' l).le
    have hs_le_ext : ∀ k, totalSupply x₀ k ≤ sExt k := by
      intro k
      simp only [sExt]
      split_ifs with hk0
      · subst hk0
        have hsum_nn : 0 ≤ ∑ l : Fin (n + 1), totalSupply x₀ l * pmax₀ l :=
          Finset.sum_nonneg fun l _ ↦
            mul_nonneg (hsup_nn l) ((hp0_b l).1.trans_le (hp0_b l).2).le
        linarith
      · have hdiv_nn : 0 ≤ totalSupply x₀ 0 / pmin₀ k :=
          div_nonneg (hsup_nn 0) (hp0_b k).1.le
        linarith
    obtain ⟨α, _, _, _, hα_pos, _, _, hα_le, _, _⟩ :=
      exists_uniform_trading_curvature_bound hu x₀ hx₀ sExt
        (fun i k ↦ (hx₀_le i k).trans (hs_le_ext k))
    have hx₀_ess : ∀ i, x₀ i ∈ essentialOrthant Set.univ := fun i ↦
      essentialOrthant_univ n ▸ hx₀ i
    have hβ_ext_ex : ∀ i j, ∃ βij > 0,
        ∀ y ∈ holdingInvariantSet (u i) Set.univ (x₀ i) sExt,
          ∀ π ∈ Set.Icc (pmin₀ j) (pmax₀ j),
            -βij ≤ fderiv ℝ (fderiv ℝ (u i)) y (tradeStep j π) (tradeStep j π) :=
      fun i j ↦ exists_hessian_lower_bound (hu i) (hx₀_ess i)
        (fun k ↦ (hx₀_le i k).trans (hs_le_ext k)) j (hp0_b j).2
    choose β' hβ'_pos hβ'_le using hβ_ext_ex
    let μ0ij : Fin m → Fin (n + 1) → ℝ := fun i j ↦ α i / (2 * β' i j)
    have hμ0ij_pos : ∀ i j, 0 < μ0ij i j := fun i j ↦
      div_pos (hα_pos i) (by linarith [hβ'_pos i j])
    let μ0 := Finset.inf' Finset.univ Finset.univ_nonempty
      (fun p : Fin m × Fin (n + 1) ↦ μ0ij p.1 p.2)
    have hμ0_pos : 0 < μ0 :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ ↦ hμ0ij_pos p.1 p.2
    have hμ0_le : ∀ i j, μ0 ≤ α i / (2 * β' i j) := fun i j ↦
      Finset.inf'_le (fun p : Fin m × Fin (n + 1) ↦ μ0ij p.1 p.2) (Finset.mem_univ (i, j))
    let μ := Finset.inf' Finset.univ Finset.univ_nonempty (fun i : Fin m ↦ μ0 * α i)
    have hμ_pos : 0 < μ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ mul_pos hμ0_pos (hα_pos i)
    have hμ_le_α : ∀ i, μ ≤ μ0 * α i := fun i ↦
      Finset.inf'_le (fun k : Fin m ↦ μ0 * α k) (Finset.mem_univ i)
    refine ⟨μ, hμ_pos, fun x δ i₁ i₂ j π hxC hδ havail ↦ ?_⟩
    intro x'
    have hx_ess : ∀ i, x i ∈ essentialOrthant Set.univ := fun i ↦
      (mem_holdingInvariantSet_iff.1 (hxC i)).1
    obtain ⟨hlt1, hlt2, hπ_pos⟩ :=
      trade_price_bounds (J := fun _ ↦ Set.univ) (hu i₁) (hx_ess i₁) havail (hδ i₁ j) (hδ i₂ j)
    have hne : i₁ ≠ i₂ := executeTrade_ne_agents havail (hδ i₁ j) (hδ i₂ j)
    obtain ⟨hj, hx1j_pos, _, hπ_mem⟩ := isTradeAvailable_iff.1 havail
    have hπ_bounds : π ∈ Set.Icc (pmin₀ j) (pmax₀ j) :=
      ⟨(hp0_mem i₁ j hj (x i₁) (hxC i₁)).1.trans hlt1.le,
       hlt2.le.trans (hp0_mem i₂ j hj (x i₂) (hxC i₂)).2⟩
    have hx_extC : ∀ i, x i ∈ holdingInvariantSet (u i) Set.univ (x₀ i) sExt := fun i ↦
      mem_holdingInvariantSet_iff.2
        ⟨(mem_holdingInvariantSet_iff.1 (hxC i)).1,
         (mem_holdingInvariantSet_iff.1 (hxC i)).2.1,
         fun k ↦ ((mem_holdingInvariantSet_iff.1 (hxC i)).2.2 k).trans (hs_le_ext k)⟩
    -- 1. Seller ray quadratic lower bound and optimal gain
    obtain ⟨_, hconc1, ⟨U1, hU1, hJU1, hC2_1⟩, hpos1, _, _⟩ := isAdmissibleUtility_iff.1 (hu i₁)
    set ξSell := sellerOptimalQty (u i₁) Set.univ (x i₁) j π
    have hs_spec := sellerOptimalQty_spec (hu i₁) (hx_ess i₁) hj π
    rw [isSellerOptimalQty_iff] at hs_spec
    have hs_seg_extC : ∀ t ∈ Set.Icc (0 : ℝ) ξSell,
        x i₁ + t • tradeStep j π ∈ holdingInvariantSet (u i₁) Set.univ (x₀ i₁) sExt := by
      intro t ht
      rcases eq_or_lt_of_le hs_spec.1 with h0 | hpos_ξ
      · have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
        subst ht0; simpa using hx_extC i₁
      · let s := t / ξSell
        have hs0 : 0 ≤ s := div_nonneg ht.1 hpos_ξ.le
        have hs1 : s ≤ 1 := (div_le_one hpos_ξ).2 ht.2
        have hcomb : x i₁ + t • tradeStep j π =
            (1 - s) • x i₁ + s • (x i₁ + ξSell • tradeStep j π) := by
          have hsmul : s * ξSell = t := div_mul_cancel₀ _ hpos_ξ.ne'
          calc x i₁ + t • tradeStep j π
              = x i₁ + (s * ξSell) • tradeStep j π := by rw [hsmul]
            _ = (1 - s) • x i₁ + s • (x i₁ + ξSell • tradeStep j π) := by module
        have hend_extC : x i₁ + ξSell • tradeStep j π ∈
            holdingInvariantSet (u i₁) Set.univ (x₀ i₁) sExt := by
          rw [mem_holdingInvariantSet_iff]
          have hu_ge : u i₁ (x i₁) ≤ u i₁ (x i₁ + ξSell • tradeStep j π) := by
            simpa [sellUtility_apply] using hs_spec.2.2 0 le_rfl (by simpa using hx_ess i₁)
          refine ⟨hs_spec.2.1, (mem_holdingInvariantSet_iff.1 (hxC i₁)).2.1.trans hu_ge, fun k ↦ ?_⟩
          by_cases hk0 : k = 0
          · subst hk0
            have hξ_le_xj : ξSell ≤ (x i₁).ofLp j := by
              have hnn := (mem_essentialOrthant_iff.1 hs_spec.2.1).1 j
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                tradeStep_apply_self hj] at hnn
              linarith
            have hxj_le : (x i₁).ofLp j ≤ totalSupply x₀ j :=
              (mem_holdingInvariantSet_iff.1 (hxC i₁)).2.2 j
            have hx0_le : (x i₁).ofLp 0 ≤ totalSupply x₀ 0 :=
              (mem_holdingInvariantSet_iff.1 (hxC i₁)).2.2 0
            have hterm_le : totalSupply x₀ j * pmax₀ j ≤
                ∑ l : Fin (n + 1), totalSupply x₀ l * pmax₀ l :=
              Finset.single_le_sum
                (fun l _ ↦ mul_nonneg (hsup_nn l) ((hp0_b l).1.trans_le (hp0_b l).2).le)
                (Finset.mem_univ j)
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              tradeStep_apply_zero hj, sExt, ↓reduceIte]
            have hmul_le : ξSell * π ≤ totalSupply x₀ j * pmax₀ j :=
              mul_le_mul (hξ_le_xj.trans hxj_le) hπ_bounds.2 hπ_pos.le (hsup_nn j)
            linarith
          · by_cases hkj : k = j
            · subst hkj
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                tradeStep_apply_self hj]
              have hle_k := ((mem_holdingInvariantSet_iff.1 (hxC i₁)).2.2 k).trans (hs_le_ext k)
              linarith [hs_spec.1]
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                tradeStep_apply_of_ne hk0 hkj, mul_zero, add_zero]
              exact ((mem_holdingInvariantSet_iff.1 (hxC i₁)).2.2 k).trans (hs_le_ext k)
        rw [hcomb]
        exact convex_holdingInvariantSet hconc1 (x₀ i₁) sExt
          (hx_extC i₁) hend_extC (sub_nonneg.2 hs1) hs0 (sub_add_cancel 1 s)
    have h_deriv0_sell : fderiv ℝ (u i₁) (x i₁) (tradeStep j π) =
        partialDeriv (u i₁) (x i₁) 0 * (π - priceThreshold (u i₁) (x i₁) j) := by
      have heq : sellUtility (u i₁) (x i₁) j π =
          fun s : ℝ ↦ u i₁ (x i₁ + s • tradeStep j π) := by
        ext s; exact sellUtility_def _ _ _ _ s
      have h2 := sellUtility_hasDerivAt_zero hU1 hC2_1 (hJU1 (hx_ess i₁)) hj
        (hpos1 (x i₁) (hx_ess i₁) 0).ne' π
      rw [heq] at h2
      have h1 := (ray_hasDerivAt_section4 (t := (0 : ℝ)) hU1 hC2_1
        (by simpa using hJU1 (hx_ess i₁))).unique h2
      simpa using h1
    have hs_quad : ∀ t ∈ Set.Icc (0 : ℝ) ξSell,
        u i₁ (x i₁) + α i₁ * δ i₁ j * t - (1 / 2 : ℝ) * β' i₁ j * t ^ 2 ≤
          sellUtility (u i₁) (x i₁) j π t := by
      intro t ht
      have hq := ray_quadratic_lower_bound hU1 hC2_1 hs_spec.1
        (fun r hr ↦ hJU1 (mem_holdingInvariantSet_iff.1 (hs_seg_extC r hr)).1)
        (fun r hr ↦ hβ'_le i₁ j (x i₁ + r • tradeStep j π) (hs_seg_extC r hr) π hπ_bounds)
        t ht
      have hgap_ge : δ i₁ j ≤ π - priceThreshold (u i₁) (x i₁) j := by
        have hp_mem := hπ_mem.1
        simp only [askPrice_def] at hp_mem
        linarith
      have hd0_ge : α i₁ * δ i₁ j ≤ fderiv ℝ (u i₁) (x i₁) (tradeStep j π) := by
        rw [h_deriv0_sell]
        exact mul_le_mul (hα_le i₁ (x i₁) (hx_extC i₁)) hgap_ge (hδ i₁ j).le
          (hpos1 (x i₁) (hx_ess i₁) 0).le
      have hmul_t := mul_le_mul_of_nonneg_right hd0_ge ht.1
      simp only [sellUtility_apply]
      linarith
    have hs_qty_ge : 2 * μ0 * δ i₁ j ≤ ξSell := by
      by_contra hlt_q
      push Not at hlt_q
      have hξ_pos : 0 < ξSell :=
        (seller_attractive_iff (hu i₁) (hx_ess i₁) hj π).2 ⟨hx1j_pos, hlt1⟩
      have hmem_ξ : ξSell ∈ Set.Icc (0 : ℝ) ξSell := ⟨hξ_pos.le, le_rfl⟩
      have h2μ_le : 2 * μ0 ≤ α i₁ / β' i₁ j := by
        have := hμ0_le i₁ j
        rw [le_div_iff₀ (by linarith [hβ'_pos i₁ j])] at this
        rw [le_div_iff₀ (hβ'_pos i₁ j)]
        linarith
      have hξ_lt_ratio : ξSell < (α i₁ / β' i₁ j) * δ i₁ j := by
        have h1 : 2 * μ0 * δ i₁ j ≤ (α i₁ / β' i₁ j) * δ i₁ j :=
          mul_le_mul_of_nonneg_right h2μ_le (hδ i₁ j).le
        linarith
      have hd_at_ξ : 0 < partialDeriv (u i₁) (x i₁ + ξSell • tradeStep j π) 0 * π -
          partialDeriv (u i₁) (x i₁ + ξSell • tradeStep j π) j := by
        have h_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 ξSell)
          (fun t ht ↦ ((ray_second_hasDerivAt_section4 hU1 hC2_1
            (hJU1 (mem_holdingInvariantSet_iff.1 (hs_seg_extC t ht)).1)).add
            ((hasDerivAt_id' t).const_mul (β' i₁ j))).continuousAt.continuousWithinAt)
          (fun t ht ↦ ((ray_second_hasDerivAt_section4 hU1 hC2_1
            (hJU1 (mem_holdingInvariantSet_iff.1
              (hs_seg_extC t (interior_subset ht))).1)).add
            ((hasDerivAt_id' t).const_mul (β' i₁ j))).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have hd2 := (ray_second_hasDerivAt_section4 hU1 hC2_1
              (hJU1 (mem_holdingInvariantSet_iff.1
                (hs_seg_extC t (interior_subset ht))).1)).add
              ((hasDerivAt_id' t).const_mul (β' i₁ j))
            rw [hd2.deriv]
            linarith [hβ'_le i₁ j (x i₁ + t • tradeStep j π)
              (hs_seg_extC t (interior_subset ht)) π hπ_bounds])
        have h0_le := h_mono ⟨le_rfl, hξ_pos.le⟩ hmem_ξ hξ_pos.le
        simp only [Pi.add_apply, zero_smul, add_zero, mul_zero] at h0_le
        have hd_ξ : fderiv ℝ (u i₁) (x i₁ + ξSell • tradeStep j π) (tradeStep j π) =
            partialDeriv (u i₁) (x i₁ + ξSell • tradeStep j π) 0 * π -
              partialDeriv (u i₁) (x i₁ + ξSell • tradeStep j π) j := by
          have heq : sellUtility (u i₁) (x i₁) j π =
              fun s : ℝ ↦ u i₁ (x i₁ + s • tradeStep j π) := by
            ext s; exact sellUtility_def _ _ _ _ s
          have h2 := sellUtility_hasDerivAt hU1 hC2_1 hj
            (hJU1 (mem_holdingInvariantSet_iff.1 (hs_seg_extC ξSell hmem_ξ)).1)
          rw [heq] at h2
          exact (ray_hasDerivAt_section4 hU1 hC2_1
            (hJU1 (mem_holdingInvariantSet_iff.1 (hs_seg_extC ξSell hmem_ξ)).1)).unique h2
        have hgap_ge : δ i₁ j ≤ π - priceThreshold (u i₁) (x i₁) j := by
          have hp_mem := hπ_mem.1
          simp only [askPrice_def] at hp_mem
          linarith
        have hd0_ge : α i₁ * δ i₁ j ≤ fderiv ℝ (u i₁) (x i₁) (tradeStep j π) := by
          rw [h_deriv0_sell]
          exact mul_le_mul (hα_le i₁ (x i₁) (hx_extC i₁)) hgap_ge (hδ i₁ j).le
            (hpos1 (x i₁) (hx_ess i₁) 0).le
        have hmul_β : β' i₁ j * ξSell < α i₁ * δ i₁ j := by
          have h1 := mul_lt_mul_of_pos_left hξ_lt_ratio (hβ'_pos i₁ j)
          rw [← mul_assoc, mul_div_cancel₀ _ (hβ'_pos i₁ j).ne'] at h1
          exact h1
        linarith
      have hthr := sellerOptimalQty_threshold_spec (hu i₁) (hx_ess i₁) hj hlt1
      dsimp only at hthr
      have hp0_pos := hpos1 (x i₁ + ξSell • tradeStep j π) hs_spec.2.1 0
      have heq := hthr.1 (hthr.2.2 (Set.mem_univ j))
      change priceThreshold (u i₁) (x i₁ + ξSell • tradeStep j π) j = π at heq
      rw [priceThreshold_def, div_eq_iff hp0_pos.ne', mul_comm π] at heq
      linarith
    -- 2. Buyer ray quadratic lower bound and optimal gain
    obtain ⟨_, hconc2, ⟨U2, hU2, hJU2, hC2_2⟩, hpos2, _, _⟩ := isAdmissibleUtility_iff.1 (hu i₂)
    set ξBuy := buyerOptimalQty (u i₂) Set.univ (x i₂) j π
    have hb_spec := buyerOptimalQty_spec (hu i₂) (hx_ess i₂) hj hπ_pos
    rw [isBuyerOptimalQty_iff] at hb_spec
    have hb_seg_extC : ∀ t ∈ Set.Icc (0 : ℝ) ξBuy,
        x i₂ - t • tradeStep j π ∈ holdingInvariantSet (u i₂) Set.univ (x₀ i₂) sExt := by
      intro t ht
      rcases eq_or_lt_of_le hb_spec.1 with h0 | hpos_ξ
      · have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
        subst ht0; simpa using hx_extC i₂
      · let s := t / ξBuy
        have hs0 : 0 ≤ s := div_nonneg ht.1 hpos_ξ.le
        have hs1 : s ≤ 1 := (div_le_one hpos_ξ).2 ht.2
        have hcomb : x i₂ - t • tradeStep j π =
            (1 - s) • x i₂ + s • (x i₂ - ξBuy • tradeStep j π) := by
          have hsmul : s * ξBuy = t := div_mul_cancel₀ _ hpos_ξ.ne'
          calc x i₂ - t • tradeStep j π
              = x i₂ - (s * ξBuy) • tradeStep j π := by rw [hsmul]
            _ = (1 - s) • x i₂ + s • (x i₂ - ξBuy • tradeStep j π) := by module
        have hend_extC : x i₂ - ξBuy • tradeStep j π ∈
            holdingInvariantSet (u i₂) Set.univ (x₀ i₂) sExt := by
          rw [mem_holdingInvariantSet_iff]
          have hu_ge : u i₂ (x i₂) ≤ u i₂ (x i₂ - ξBuy • tradeStep j π) := by
            simpa [buyUtility_apply] using hb_spec.2.2 0 le_rfl (by simpa using hx_ess i₂)
          refine ⟨hb_spec.2.1, (mem_holdingInvariantSet_iff.1 (hxC i₂)).2.1.trans hu_ge, fun k ↦ ?_⟩
          by_cases hk0 : k = 0
          · subst hk0
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
            have hle_k := ((mem_holdingInvariantSet_iff.1 (hxC i₂)).2.2 0).trans (hs_le_ext 0)
            have hprod_nn : 0 ≤ ξBuy * π := mul_nonneg hb_spec.1 hπ_pos.le
            linarith
          · by_cases hkj : k = j
            · subst hkj
              have hξ_le_x0 : ξBuy * π ≤ (x i₂).ofLp 0 := by
                have hnn := (mem_essentialOrthant_iff.1 hb_spec.2.1).1 0
                simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
                  tradeStep_apply_zero hj] at hnn
                linarith
              have hx0_le : (x i₂).ofLp 0 ≤ totalSupply x₀ 0 :=
                (mem_holdingInvariantSet_iff.1 (hxC i₂)).2.2 0
              have hxk_le : (x i₂).ofLp k ≤ totalSupply x₀ k :=
                (mem_holdingInvariantSet_iff.1 (hxC i₂)).2.2 k
              have hξ_div : ξBuy ≤ totalSupply x₀ 0 / pmin₀ k := by
                rw [le_div_iff₀ (hp0_b k).1]
                calc ξBuy * pmin₀ k ≤ ξBuy * π :=
                      mul_le_mul_of_nonneg_left hπ_bounds.1 hb_spec.1
                  _ ≤ totalSupply x₀ 0 := hξ_le_x0.trans hx0_le
              simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
                tradeStep_apply_self hj, sExt, hk0, ↓reduceIte]
              linarith
            · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
                tradeStep_apply_of_ne hk0 hkj, mul_zero, sub_zero]
              exact ((mem_holdingInvariantSet_iff.1 (hxC i₂)).2.2 k).trans (hs_le_ext k)
        rw [hcomb]
        exact convex_holdingInvariantSet hconc2 (x₀ i₂) sExt
          (hx_extC i₂) hend_extC (sub_nonneg.2 hs1) hs0 (sub_add_cancel 1 s)
    have h_deriv0_buy : fderiv ℝ (u i₂) (x i₂) (-tradeStep j π) =
        partialDeriv (u i₂) (x i₂) 0 * (priceThreshold (u i₂) (x i₂) j - π) := by
      have heq : buyUtility (u i₂) (x i₂) j π =
          fun s : ℝ ↦ u i₂ (x i₂ + s • (-tradeStep j π)) := by
        ext s; rw [buyUtility_def, smul_neg, sub_eq_add_neg]
      have h2 := buyUtility_hasDerivAt_zero hU2 hC2_2 (hJU2 (hx_ess i₂)) hj
        (hpos2 (x i₂) (hx_ess i₂) 0).ne' π
      rw [heq] at h2
      have h1 := (ray_hasDerivAt_section4 (t := (0 : ℝ)) hU2 hC2_2
        (by simpa using hJU2 (hx_ess i₂))).unique h2
      simpa using h1
    have hb_quad : ∀ t ∈ Set.Icc (0 : ℝ) ξBuy,
        u i₂ (x i₂) + α i₂ * δ i₂ j * t - (1 / 2 : ℝ) * β' i₂ j * t ^ 2 ≤
          buyUtility (u i₂) (x i₂) j π t := by
      intro t ht
      have hseg_neg : ∀ r ∈ Set.Icc (0 : ℝ) ξBuy, x i₂ + r • (-tradeStep j π) ∈ U2 := by
        intro r hr
        rw [smul_neg, ← sub_eq_add_neg]
        exact hJU2 (mem_holdingInvariantSet_iff.1 (hb_seg_extC r hr)).1
      have hhess_neg : ∀ r ∈ Set.Icc (0 : ℝ) ξBuy,
          -β' i₂ j ≤ fderiv ℝ (fderiv ℝ (u i₂)) (x i₂ + r • (-tradeStep j π))
            (-tradeStep j π) (-tradeStep j π) := by
        intro r hr
        have hpt : x i₂ + r • (-tradeStep j π) = x i₂ - r • tradeStep j π := by
          rw [smul_neg, ← sub_eq_add_neg]
        rw [hpt, map_neg, map_neg, neg_apply, neg_neg]
        exact hβ'_le i₂ j (x i₂ - r • tradeStep j π) (hb_seg_extC r hr) π hπ_bounds
      have hq := ray_quadratic_lower_bound hU2 hC2_2 hb_spec.1 hseg_neg hhess_neg t ht
      have hgap_ge : δ i₂ j ≤ priceThreshold (u i₂) (x i₂) j - π := by
        have hp_mem := hπ_mem.2
        simp only [bidPrice_def] at hp_mem
        linarith
      have hd0_ge : α i₂ * δ i₂ j ≤ fderiv ℝ (u i₂) (x i₂) (-tradeStep j π) := by
        rw [h_deriv0_buy]
        exact mul_le_mul (hα_le i₂ (x i₂) (hx_extC i₂)) hgap_ge (hδ i₂ j).le
          (hpos2 (x i₂) (hx_ess i₂) 0).le
      have hmul_t := mul_le_mul_of_nonneg_right hd0_ge ht.1
      rw [smul_neg, ← sub_eq_add_neg] at hq
      simp only [buyUtility_apply]
      linarith
    have hb_qty_ge : 2 * μ0 * δ i₂ j ≤ ξBuy := by
      by_contra hlt_q
      push Not at hlt_q
      have hξ_pos : 0 < ξBuy :=
        (buyer_attractive_iff (hu i₂) (hx_ess i₂) hj hπ_pos).2 hlt2
      have hmem_ξ : ξBuy ∈ Set.Icc (0 : ℝ) ξBuy := ⟨hξ_pos.le, le_rfl⟩
      have h2μ_le : 2 * μ0 ≤ α i₂ / β' i₂ j := by
        have := hμ0_le i₂ j
        rw [le_div_iff₀ (by linarith [hβ'_pos i₂ j])] at this
        rw [le_div_iff₀ (hβ'_pos i₂ j)]
        linarith
      have hξ_lt_ratio : ξBuy < (α i₂ / β' i₂ j) * δ i₂ j := by
        have h1 : 2 * μ0 * δ i₂ j ≤ (α i₂ / β' i₂ j) * δ i₂ j :=
          mul_le_mul_of_nonneg_right h2μ_le (hδ i₂ j).le
        linarith
      have hd_at_ξ : 0 < -partialDeriv (u i₂) (x i₂ - ξBuy • tradeStep j π) 0 * π +
          partialDeriv (u i₂) (x i₂ - ξBuy • tradeStep j π) j := by
        have h_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 ξBuy)
          (fun t ht ↦ ((ray_second_hasDerivAt_section4 hU2 hC2_2
            (by rw [smul_neg, ← sub_eq_add_neg]
                exact hJU2 (mem_holdingInvariantSet_iff.1 (hb_seg_extC t ht)).1)).add
            ((hasDerivAt_id' t).const_mul (β' i₂ j))).continuousAt.continuousWithinAt)
          (fun t ht ↦ ((ray_second_hasDerivAt_section4 hU2 hC2_2
            (by rw [smul_neg, ← sub_eq_add_neg]
                exact hJU2 (mem_holdingInvariantSet_iff.1
                  (hb_seg_extC t (interior_subset ht))).1)).add
            ((hasDerivAt_id' t).const_mul (β' i₂ j))).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have hd2 := (ray_second_hasDerivAt_section4 hU2 hC2_2
              (by rw [smul_neg, ← sub_eq_add_neg]
                  exact hJU2 (mem_holdingInvariantSet_iff.1
                    (hb_seg_extC t (interior_subset ht))).1)).add
              ((hasDerivAt_id' t).const_mul (β' i₂ j))
            rw [hd2.deriv]
            have hpt : x i₂ + t • (-tradeStep j π) = x i₂ - t • tradeStep j π := by
              rw [smul_neg, ← sub_eq_add_neg]
            rw [hpt, map_neg, map_neg, neg_apply, neg_neg]
            linarith [hβ'_le i₂ j (x i₂ - t • tradeStep j π)
              (hb_seg_extC t (interior_subset ht)) π hπ_bounds])
        have h0_le := h_mono ⟨le_rfl, hξ_pos.le⟩ hmem_ξ hξ_pos.le
        simp only [Pi.add_apply, zero_smul, add_zero, mul_zero] at h0_le
        have hd_ξ : fderiv ℝ (u i₂) (x i₂ + ξBuy • (-tradeStep j π)) (-tradeStep j π) =
            -partialDeriv (u i₂) (x i₂ - ξBuy • tradeStep j π) 0 * π +
              partialDeriv (u i₂) (x i₂ - ξBuy • tradeStep j π) j := by
          have heq : buyUtility (u i₂) (x i₂) j π =
              fun s : ℝ ↦ u i₂ (x i₂ + s • (-tradeStep j π)) := by
            ext s; rw [buyUtility_def, smul_neg, sub_eq_add_neg]
          have hmem_U : x i₂ + ξBuy • (-tradeStep j π) ∈ U2 := by
            rw [smul_neg, ← sub_eq_add_neg]
            exact hJU2 (mem_holdingInvariantSet_iff.1 (hb_seg_extC ξBuy hmem_ξ)).1
          have h2 := buyUtility_hasDerivAt hU2 hC2_2 hj
            (hJU2 (mem_holdingInvariantSet_iff.1 (hb_seg_extC ξBuy hmem_ξ)).1)
          rw [heq] at h2
          exact (ray_hasDerivAt_section4 hU2 hC2_2 hmem_U).unique h2
        have hgap_ge : δ i₂ j ≤ priceThreshold (u i₂) (x i₂) j - π := by
          have hp_mem := hπ_mem.2
          simp only [bidPrice_def] at hp_mem
          linarith
        have hd0_ge : α i₂ * δ i₂ j ≤ fderiv ℝ (u i₂) (x i₂) (-tradeStep j π) := by
          rw [h_deriv0_buy]
          exact mul_le_mul (hα_le i₂ (x i₂) (hx_extC i₂)) hgap_ge (hδ i₂ j).le
            (hpos2 (x i₂) (hx_ess i₂) 0).le
        have hmul_β : β' i₂ j * ξBuy < α i₂ * δ i₂ j := by
          have h1 := mul_lt_mul_of_pos_left hξ_lt_ratio (hβ'_pos i₂ j)
          rw [← mul_assoc, mul_div_cancel₀ _ (hβ'_pos i₂ j).ne'] at h1
          exact h1
        linarith
      have heq := buyerOptimalQty_threshold_eq (hu i₂) (hx_ess i₂) hj hπ_pos hlt2
      dsimp only at heq
      change priceThreshold (u i₂) (x i₂ - ξBuy • tradeStep j π) j = π at heq
      have hp0_pos := hpos2 (x i₂ - ξBuy • tradeStep j π) hb_spec.2.1 0
      rw [priceThreshold_def, div_eq_iff hp0_pos.ne', mul_comm π] at heq
      linarith
    -- 3. Evaluate sharpened quadratic bounds and propagate to executed trade `ξ`
    have h_eval_mixed : ∀ (i : Fin m) (d a : ℝ), 0 ≤ d → d ≤ a →
        μ * a * d ≤ α i * a * (2 * μ0 * d) - (1 / 2 : ℝ) * β' i j * (2 * μ0 * d) ^ 2 := by
      intro i d a hd0 hda
      have h2μ0_le : 2 * μ0 * β' i j ≤ α i := by
        have := hμ0_le i j
        rw [le_div_iff₀ (by linarith [hβ'_pos i j])] at this
        linarith
      have hlin_gap : 2 * μ0 * β' i j * d ≤ α i * a := by
        calc 2 * μ0 * β' i j * d ≤ α i * d := mul_le_mul_of_nonneg_right h2μ0_le hd0
          _ ≤ α i * a := mul_le_mul_of_nonneg_left hda (hα_pos i).le
      have hμ_le : μ ≤ μ0 * α i := hμ_le_α i
      have ha0 : 0 ≤ a := hd0.trans hda
      have hid : α i * a * (2 * μ0 * d) - (1 / 2 : ℝ) * β' i j * (2 * μ0 * d) ^ 2 - μ * a * d =
          (μ0 * α i - μ) * (a * d) + μ0 * (α i * a - 2 * μ0 * β' i j * d) * d := by ring
      have hnonneg : 0 ≤ (μ0 * α i - μ) * (a * d) +
          μ0 * (α i * a - 2 * μ0 * β' i j * d) * d :=
        add_nonneg (mul_nonneg (sub_nonneg.2 hμ_le) (mul_nonneg ha0 hd0))
          (mul_nonneg (mul_nonneg hμ0_pos.le (sub_nonneg.2 hlin_gap)) hd0)
      linarith
    set dmin := min (δ i₁ j) (δ i₂ j)
    have hdmin_pos : 0 < dmin := lt_min (hδ i₁ j) (hδ i₂ j)
    have h_opt_sell : u i₁ (x i₁) + μ * (δ i₁ j) ^ 2 ≤ sellUtility (u i₁) (x i₁) j π ξSell := by
      have hq1 := hs_quad (2 * μ0 * δ i₁ j)
        ⟨mul_nonneg (by positivity) (hδ i₁ j).le, hs_qty_ge⟩
      have hq2 := h_eval_mixed i₁ (δ i₁ j) (δ i₁ j) (hδ i₁ j).le le_rfl
      have hopt := hs_spec.2.2 (2 * μ0 * δ i₁ j) (mul_nonneg (by positivity) (hδ i₁ j).le)
        (mem_holdingInvariantSet_iff.1 (hs_seg_extC (2 * μ0 * δ i₁ j)
          ⟨mul_nonneg (by positivity) (hδ i₁ j).le, hs_qty_ge⟩)).1
      linarith [show μ * (δ i₁ j) ^ 2 = μ * δ i₁ j * δ i₁ j by ring]
    have h_opt_buy : u i₂ (x i₂) + μ * (δ i₂ j) ^ 2 ≤ buyUtility (u i₂) (x i₂) j π ξBuy := by
      have hq1 := hb_quad (2 * μ0 * δ i₂ j)
        ⟨mul_nonneg (by positivity) (hδ i₂ j).le, hb_qty_ge⟩
      have hq2 := h_eval_mixed i₂ (δ i₂ j) (δ i₂ j) (hδ i₂ j).le le_rfl
      have hopt := hb_spec.2.2 (2 * μ0 * δ i₂ j) (mul_nonneg (by positivity) (hδ i₂ j).le)
        (mem_holdingInvariantSet_iff.1 (hb_seg_extC (2 * μ0 * δ i₂ j)
          ⟨mul_nonneg (by positivity) (hδ i₂ j).le, hb_qty_ge⟩)).1
      linarith [show μ * (δ i₂ j) ^ 2 = μ * δ i₂ j * δ i₂ j by ring]
    set ξ := tradeQuantity u (fun _ ↦ Set.univ) x i₁ i₂ j π
    have hξ_eq_min : ξ = min ξSell ξBuy := tradeQuantity_def u (fun _ ↦ Set.univ) x i₁ i₂ j π
    have hξ_ge_dmin : 2 * μ0 * dmin ≤ ξ := by
      rw [hξ_eq_min]
      exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hs_qty_ge)
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hb_qty_ge)
    have h_exec_sell : u i₁ (x i₁) + μ * δ i₁ j * dmin ≤ u i₁ (x' i₁) := by
      simp only [x', executeTrade_apply_seller]
      set t₀ := 2 * μ0 * dmin
      have ht₀_nn : 0 ≤ t₀ := mul_nonneg (by positivity) hdmin_pos.le
      have hξ_le_ξSell : ξ ≤ ξSell := hξ_eq_min ▸ min_le_left _ _
      have ht₀_le_ξSell : t₀ ≤ ξSell := hξ_ge_dmin.trans hξ_le_ξSell
      have hq1 := hs_quad t₀ ⟨ht₀_nn, ht₀_le_ξSell⟩
      have hq2 := h_eval_mixed i₁ dmin (δ i₁ j) hdmin_pos.le (min_le_left _ _)
      have hopt := hs_spec.2.2 t₀ ht₀_nn
        (mem_holdingInvariantSet_iff.1 (hs_seg_extC t₀ ⟨ht₀_nn, ht₀_le_ξSell⟩)).1
      rcases eq_or_lt_of_le ht₀_le_ξSell with heq_end | hpos_seg
      · have hξ_eq : ξ = t₀ := le_antisymm (heq_end ▸ hξ_le_ξSell) hξ_ge_dmin
        rw [show tradeQuantity u (fun _ ↦ Set.univ) x i₁ i₂ j π = ξ from rfl, hξ_eq]
        simp only [sellUtility_apply] at hq1
        linarith
      · let lam := (ξ - t₀) / (ξSell - t₀)
        have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.2 hξ_ge_dmin) (sub_pos.2 hpos_seg).le
        have hlam1 : lam ≤ 1 :=
          (div_le_one (sub_pos.2 hpos_seg)).2 (sub_le_sub_right hξ_le_ξSell t₀)
        have hcomb : x i₁ + ξ • tradeStep j π =
            (1 - lam) • (x i₁ + t₀ • tradeStep j π) + lam • (x i₁ + ξSell • tradeStep j π) := by
          have hmul : lam * (ξSell - t₀) = ξ - t₀ := div_mul_cancel₀ _ (sub_pos.2 hpos_seg).ne'
          calc x i₁ + ξ • tradeStep j π
              = x i₁ + (t₀ + lam * (ξSell - t₀)) • tradeStep j π := by rw [hmul]; ring_nf
            _ = (1 - lam) • (x i₁ + t₀ • tradeStep j π) +
                  lam • (x i₁ + ξSell • tradeStep j π) := by module
        have hc := hconc1.2
          (mem_holdingInvariantSet_iff.1 (hs_seg_extC t₀ ⟨ht₀_nn, ht₀_le_ξSell⟩)).1
          hs_spec.2.1 (sub_nonneg.2 hlam1) hlam0 (sub_add_cancel 1 lam)
        rw [hcomb]
        simp only [smul_eq_mul, sellUtility_apply] at hc hq1 hopt
        nlinarith
    have h_exec_buy : u i₂ (x i₂) + μ * δ i₂ j * dmin ≤ u i₂ (x' i₂) := by
      simp only [x', executeTrade_apply_buyer _ _ _ hne]
      set t₀ := 2 * μ0 * dmin
      have ht₀_nn : 0 ≤ t₀ := mul_nonneg (by positivity) hdmin_pos.le
      have hξ_le_ξBuy : ξ ≤ ξBuy := hξ_eq_min ▸ min_le_right _ _
      have ht₀_le_ξBuy : t₀ ≤ ξBuy := hξ_ge_dmin.trans hξ_le_ξBuy
      have hq1 := hb_quad t₀ ⟨ht₀_nn, ht₀_le_ξBuy⟩
      have hq2 := h_eval_mixed i₂ dmin (δ i₂ j) hdmin_pos.le (min_le_right _ _)
      have hopt := hb_spec.2.2 t₀ ht₀_nn
        (mem_holdingInvariantSet_iff.1 (hb_seg_extC t₀ ⟨ht₀_nn, ht₀_le_ξBuy⟩)).1
      rcases eq_or_lt_of_le ht₀_le_ξBuy with heq_end | hpos_seg
      · have hξ_eq : ξ = t₀ := le_antisymm (heq_end ▸ hξ_le_ξBuy) hξ_ge_dmin
        rw [show tradeQuantity u (fun _ ↦ Set.univ) x i₁ i₂ j π = ξ from rfl, hξ_eq]
        simp only [buyUtility_apply] at hq1
        linarith
      · let lam := (ξ - t₀) / (ξBuy - t₀)
        have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.2 hξ_ge_dmin) (sub_pos.2 hpos_seg).le
        have hlam1 : lam ≤ 1 :=
          (div_le_one (sub_pos.2 hpos_seg)).2 (sub_le_sub_right hξ_le_ξBuy t₀)
        have hcomb : x i₂ - ξ • tradeStep j π =
            (1 - lam) • (x i₂ - t₀ • tradeStep j π) + lam • (x i₂ - ξBuy • tradeStep j π) := by
          have hmul : lam * (ξBuy - t₀) = ξ - t₀ := div_mul_cancel₀ _ (sub_pos.2 hpos_seg).ne'
          calc x i₂ - ξ • tradeStep j π
              = x i₂ - (t₀ + lam * (ξBuy - t₀)) • tradeStep j π := by rw [hmul]; ring_nf
            _ = (1 - lam) • (x i₂ - t₀ • tradeStep j π) +
                  lam • (x i₂ - ξBuy • tradeStep j π) := by module
        have hc := hconc2.2
          (mem_holdingInvariantSet_iff.1 (hb_seg_extC t₀ ⟨ht₀_nn, ht₀_le_ξBuy⟩)).1
          hb_spec.2.1 (sub_nonneg.2 hlam1) hlam0 (sub_add_cancel 1 lam)
        rw [hcomb]
        simp only [smul_eq_mul, buyUtility_apply] at hc hq1 hopt
        nlinarith
    exact ⟨h_opt_sell, h_opt_buy, h_exec_sell, h_exec_buy⟩
  · refine ⟨1, zero_lt_one, fun _ _ i₁ _ _ _ _ _ _ ↦ False.elim (hm ⟨i₁⟩)⟩

end Papers.arxiv_2305_17577
