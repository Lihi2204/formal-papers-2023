module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00315.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact

/-!
# Domain Geometry, Radial Cones, and Exact Limiting Infima

Geometric properties of the boundary distance `distBoundary` and inradius `inradius` on bounded
open domains $\Omega \subset \mathbb{R}^N$, Hölder and supremum norm bounds on
$C_0^{0,\sigma}(\overline{\Omega})$, radial Hölder cone test functions `coneFun`, and exact
evaluations of the limiting infima $\Lambda_{1,\infty}$, $\Lambda_{1,\infty}^{(2)}$, and
$\Lambda_{1,\infty}^{\mathrm{var}}$ using standard Lean axioms.

## Main declarations

- `compl_nonempty_of_isBounded`, `distBoundary_pos_of_mem`, `exists_boundary_point_dist`,
  `ball_subset_of_le_distBoundary`, `exists_incenter`, `inradius_pos`, `distBoundary_le_inradius`,
  `distBoundary_unitBall`, `inradius_unitBall`: boundary distance and inradius geometry.
- `supNorm_nonneg`, `abs_le_supNorm_of_memC0`, `exists_supNorm_attained`, `supNorm_smul`,
  `abs_sub_le_holderSeminorm`, `holderSeminorm_le_of_bound`,
  `abs_le_holderSeminorm_mul_distBoundary`, `supNorm_le_holderSeminorm_mul_inradius`:
  supremum and Hölder seminorm API on $C_0^{0,\sigma}(\overline{\Omega})$.
- `coneFun`, `memC0Holder_coneFun`, `supNorm_coneFun`, `holderSeminorm_coneFun`:
  radial $\sigma$-Hölder cones attaining unit Hölder seminorm.
- `lemma_prop1_repaired`, `lemma_prop1_of_incenter`, `lambda1Inf_2_eq`, `lambda1InfVar_eq`:
  exact closed-form formulas for the three limiting infima.
-/

namespace Papers.arxiv_2304_00315

open Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ}

private noncomputable def unitVec (N : ℕ) [NeZero N] : Rn N :=
  EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ (1 : ℝ)

private theorem norm_unitVec (N : ℕ) [NeZero N] : ‖unitVec N‖ = 1 := by
  simp [unitVec]

/-! ### 1. Distance to Boundary and Inradius Geometry -/

/-- A bounded subset of $\mathbb{R}^N$ ($N \ge 1$) has nonempty complement. -/
theorem compl_nonempty_of_isBounded [NeZero N] {Ω : Set (Rn N)} (hΩb : Bornology.IsBounded Ω) :
    Ωᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : Rn N)
  refine ⟨(max R 0 + 1) • unitVec N, fun hmem ↦ ?_⟩
  have hle : ‖(max R 0 + 1) • unitVec N‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have hnorm : ‖(max R 0 + 1) • unitVec N‖ = max R 0 + 1 := by
    rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith [le_max_left R 0]

/-- The distance to the complement $\mathbb{R}^N \setminus \Omega$ is nonnegative. -/
theorem distBoundary_nonneg (Ω : Set (Rn N)) (x : Rn N) : 0 ≤ distBoundary Ω x := by
  rw [distBoundary_apply]
  exact Metric.infDist_nonneg

/-- Any point inside a bounded open set has strictly positive distance to the complement. -/
theorem distBoundary_pos_of_mem [NeZero N] {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {x : Rn N} (hx : x ∈ Ω) :
    0 < distBoundary Ω x := by
  rw [distBoundary_apply]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩo x hx
  refine lt_of_lt_of_le hε ?_
  refine (Metric.le_infDist (compl_nonempty_of_isBounded hΩb)).mpr fun y hy ↦ ?_
  by_contra hlt
  push Not at hlt
  exact hy (hball (by simpa [Metric.mem_ball, dist_comm] using hlt))

/-- Points outside $\Omega$ have zero distance to $\mathbb{R}^N \setminus \Omega$. -/
theorem distBoundary_eq_zero_of_notMem {Ω : Set (Rn N)} {x : Rn N} (hx : x ∉ Ω) :
    distBoundary Ω x = 0 := by
  rw [distBoundary_apply]
  exact Metric.infDist_zero_of_mem hx

/-- For a bounded open set $\Omega$, the distance to $\mathbb{R}^N \setminus \Omega$ is attained
at a point of the complement. -/
theorem exists_boundary_point_dist [NeZero N] {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (x : Rn N) :
    ∃ y ∈ Ωᶜ, ‖x - y‖ = distBoundary Ω x := by
  obtain ⟨y, hy, hdist⟩ := hΩo.isClosed_compl.exists_infDist_eq_dist
    (compl_nonempty_of_isBounded hΩb) x
  exact ⟨y, hy, by rw [← dist_eq_norm, ← hdist, distBoundary_apply]⟩

/-- Any open ball of radius at most `distBoundary Ω x` centered at `x` lies inside `Ω`. -/
theorem ball_subset_of_le_distBoundary {Ω : Set (Rn N)} {x : Rn N} {r : ℝ}
    (hr : r ≤ distBoundary Ω x) : Metric.ball x r ⊆ Ω := by
  intro y hy
  by_contra hyc
  have hle : distBoundary Ω x ≤ dist x y := by
    rw [distBoundary_apply]
    exact Metric.infDist_le_dist_of_mem hyc
  have hlt : dist x y < r := by simpa [Metric.mem_ball, dist_comm] using hy
  linarith

/-- The inradius of any set is nonnegative. -/
theorem inradius_nonneg (Ω : Set (Rn N)) : 0 ≤ inradius Ω := by
  rw [inradius_def]
  exact Real.sSup_nonneg fun r hr ↦ by
    obtain ⟨x, -, rfl⟩ := hr
    exact distBoundary_nonneg Ω x

/-- For a bounded set, the image of `distBoundary Ω` on `Ω` is bounded above. -/
theorem bddAbove_distBoundary_image {Ω : Set (Rn N)} (hΩb : Bornology.IsBounded Ω) :
    BddAbove (distBoundary Ω '' Ω) := by
  by_cases hne : Ωᶜ.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : Rn N)
    refine ⟨R + ‖y₀‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hle : distBoundary Ω x ≤ dist x y₀ := by
      rw [distBoundary_apply]
      exact Metric.infDist_le_dist_of_mem hy₀
    have htri : dist x y₀ ≤ ‖x‖ + ‖y₀‖ := by
      rw [dist_eq_norm]
      exact norm_sub_le x y₀
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    simp [distBoundary_apply, hne]

/-- Every point has boundary distance at most the inradius of a bounded set. -/
theorem distBoundary_le_inradius {Ω : Set (Rn N)} (hΩb : Bornology.IsBounded Ω) (x : Rn N) :
    distBoundary Ω x ≤ inradius Ω := by
  by_cases hx : x ∈ Ω
  · rw [inradius_def]
    exact le_csSup (bddAbove_distBoundary_image hΩb) ⟨x, hx, rfl⟩
  · rw [distBoundary_eq_zero_of_notMem hx]
    exact inradius_nonneg Ω

/-- A nonempty bounded open set in $\mathbb{R}^N$ ($N \ge 1$) has an incenter attaining the
inradius. -/
theorem exists_incenter [NeZero N] {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) :
    ∃ xStar ∈ Ω, distBoundary Ω xStar = inradius Ω := by
  have hcomp : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hcont : Continuous (distBoundary Ω) := by
    rw [distBoundary_def]
    exact Metric.continuous_infDist_pt Ωᶜ
  obtain ⟨xStar, hxStar_cl, hmax⟩ := hcomp.exists_isMaxOn hΩne.closure hcont.continuousOn
  obtain ⟨x₀, hx₀⟩ := hΩne
  have hpos : 0 < distBoundary Ω xStar :=
    lt_of_lt_of_le (distBoundary_pos_of_mem hΩo hΩb hx₀) (hmax (subset_closure hx₀))
  have hxStar_mem : xStar ∈ Ω := by
    by_contra hnot
    linarith [distBoundary_eq_zero_of_notMem hnot]
  refine ⟨xStar, hxStar_mem, le_antisymm (distBoundary_le_inradius hΩb xStar) ?_⟩
  rw [inradius_def]
  exact csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) fun r hr ↦ by
    obtain ⟨y, hy, rfl⟩ := hr
    exact hmax (subset_closure hy)

/-- The inradius of a nonempty bounded open set in $\mathbb{R}^N$ ($N \ge 1$) is strictly
positive. -/
theorem inradius_pos [NeZero N] {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) :
    0 < inradius Ω := by
  obtain ⟨x, hx⟩ := hΩne
  exact lt_of_lt_of_le (distBoundary_pos_of_mem hΩo hΩb hx) (distBoundary_le_inradius hΩb x)

/-- On the open unit ball in $\mathbb{R}^N$ ($N \ge 1$), the distance to the complement is
$1 - \|x\|$. -/
theorem distBoundary_unitBall [NeZero N] {x : Rn N} (hx : ‖x‖ < 1) :
    distBoundary (Metric.ball (0 : Rn N) 1) x = 1 - ‖x‖ := by
  apply le_antisymm
  · by_cases hx0 : x = 0
    · subst hx0
      have hy : unitVec N ∈ (Metric.ball (0 : Rn N) 1)ᶜ := by
        simp [Metric.mem_ball, norm_unitVec]
      calc distBoundary (Metric.ball (0 : Rn N) 1) 0
          ≤ dist (0 : Rn N) (unitVec N) := by
            rw [distBoundary_apply]
            exact Metric.infDist_le_dist_of_mem hy
        _ = 1 - ‖(0 : Rn N)‖ := by simp [dist_zero_left, norm_unitVec]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let y : Rn N := ‖x‖⁻¹ • x
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnx.le),
          inv_mul_cancel₀ hnx.ne']
      have hy : y ∈ (Metric.ball (0 : Rn N) 1)ᶜ := by
        simp [Metric.mem_ball, dist_zero_right, hy_norm]
      have hsub : y - x = (‖x‖⁻¹ - 1) • x := by
        simp [y, sub_smul]
      have h1 : 0 ≤ ‖x‖⁻¹ - 1 := by
        have : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hnx).mpr hx.le
        linarith
      calc distBoundary (Metric.ball (0 : Rn N) 1) x
          ≤ dist x y := by
            rw [distBoundary_apply]
            exact Metric.infDist_le_dist_of_mem hy
        _ = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
        _ = (‖x‖⁻¹ - 1) * ‖x‖ := by
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1]
        _ = 1 - ‖x‖ := by field_simp [hnx.ne']
  · rw [distBoundary_apply]
    refine (Metric.le_infDist
      (compl_nonempty_of_isBounded Metric.isBounded_ball)).mpr fun y hy ↦ ?_
    have hy1 : 1 ≤ ‖y‖ := by
      simpa [Metric.mem_ball, dist_zero_right, not_lt] using hy
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - x) x
    rw [dist_comm, dist_eq_norm]
    linarith

/-- The open unit ball in $\mathbb{R}^N$ ($N \ge 1$) has inradius $1$. -/
theorem inradius_unitBall [NeZero N] : inradius (Metric.ball (0 : Rn N) 1) = 1 := by
  have h0 : (0 : Rn N) ∈ Metric.ball (0 : Rn N) 1 := by simp
  apply le_antisymm
  · rw [inradius_def]
    refine csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxn : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [distBoundary_unitBall hxn]
    linarith [norm_nonneg x]
  · calc (1 : ℝ) = distBoundary (Metric.ball (0 : Rn N) 1) 0 := by
          rw [distBoundary_unitBall (by simp)]
          simp
      _ ≤ inradius (Metric.ball (0 : Rn N) 1) :=
          distBoundary_le_inradius Metric.isBounded_ball 0

/-! ### 2. Supremum Norm and Hölder Seminorm API -/

/-- The supremum norm `supNorm u` is nonnegative. -/
theorem supNorm_nonneg (u : Rn N → ℝ) : 0 ≤ supNorm u := by
  rw [supNorm_apply]
  exact Real.sSup_nonneg fun r hr ↦ by
    obtain ⟨x, rfl⟩ := hr
    exact abs_nonneg (u x)

/-- For a continuous function vanishing outside a bounded set `Ω`, the range of `|u x|` is
bounded above. -/
theorem bddAbove_range_abs_of_memC0 {Ω : Set (Rn N)} (hΩb : Bornology.IsBounded Ω)
    {u : Rn N → ℝ} (hu : MemC0 Ω u) : BddAbove (Set.range fun x ↦ |u x|) := by
  obtain ⟨hcont, hzero⟩ := (memC0_iff Ω u).mp hu
  have hcomp : IsCompact ((fun x ↦ |u x|) '' closure Ω) :=
    hΩb.isCompact_closure.image hcont.abs
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ Ω
  · exact le_trans (hM ⟨x, subset_closure hx, rfl⟩) (le_max_left M 0)
  · dsimp only
    rw [hzero x hx, abs_zero]
    exact le_max_right M 0

/-- Every pointwise value `|u x|` is bounded above by `supNorm u` for `u ∈ C_0(Ω̄)`. -/
theorem abs_le_supNorm_of_memC0 {Ω : Set (Rn N)} (hΩb : Bornology.IsBounded Ω)
    {u : Rn N → ℝ} (hu : MemC0 Ω u) (x : Rn N) : |u x| ≤ supNorm u := by
  rw [supNorm_apply]
  exact le_csSup (bddAbove_range_abs_of_memC0 hΩb hu) ⟨x, rfl⟩

/-- If `|u x| ≤ M` for all `x` and `0 ≤ M`, then `supNorm u ≤ M`. -/
theorem supNorm_le_of_forall_le {u : Rn N → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, |u x| ≤ M) :
    supNorm u ≤ M := by
  rw [supNorm_apply]
  refine Real.sSup_le ?_ hM
  rintro _ ⟨x, rfl⟩
  exact h x

/-- For a continuous function vanishing outside a nonempty bounded set `Ω`, `supNorm u` is
attained at some point of `closure Ω`. -/
theorem exists_supNorm_attained {Ω : Set (Rn N)} (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) {u : Rn N → ℝ} (hu : MemC0 Ω u) :
    ∃ x ∈ closure Ω, |u x| = supNorm u := by
  obtain ⟨hcont, hzero⟩ := (memC0_iff Ω u).mp hu
  obtain ⟨x₀, hx₀, hmax⟩ :=
    hΩb.isCompact_closure.exists_isMaxOn hΩne.closure hcont.abs.continuousOn
  refine ⟨x₀, hx₀, le_antisymm (abs_le_supNorm_of_memC0 hΩb hu x₀) ?_⟩
  refine supNorm_le_of_forall_le (abs_nonneg (u x₀)) fun y ↦ ?_
  by_cases hy : y ∈ Ω
  · exact hmax (subset_closure hy)
  · rw [hzero y hy, abs_zero]
    exact abs_nonneg (u x₀)

/-- If `supNorm u ≠ 0`, then `0 < supNorm u`. -/
theorem supNorm_pos_of_ne_zero {u : Rn N → ℝ} (hne : supNorm u ≠ 0) : 0 < supNorm u :=
  lt_of_le_of_ne (supNorm_nonneg u) hne.symm

/-- Scalar homogeneity of `supNorm` on bounded functions. -/
theorem supNorm_smul (c : ℝ) {u : Rn N → ℝ} (hbdd : BddAbove (Set.range fun x ↦ |u x|)) :
    supNorm (fun x ↦ c * u x) = |c| * supNorm u := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, abs_zero]
    refine le_antisymm (supNorm_le_of_forall_le le_rfl fun _ ↦ by simp) (supNorm_nonneg _)
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    have hbdd_c : BddAbove (Set.range fun x ↦ |c * u x|) := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨|c| * M, ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM ⟨x, rfl⟩) hcpos.le
    apply le_antisymm
    · refine supNorm_le_of_forall_le (mul_nonneg hcpos.le (supNorm_nonneg u)) fun x ↦ ?_
      rw [abs_mul, supNorm_apply]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, rfl⟩) hcpos.le
    · rw [← le_div_iff₀' hcpos]
      refine supNorm_le_of_forall_le (div_nonneg (supNorm_nonneg _) hcpos.le) fun x ↦ ?_
      rw [le_div_iff₀' hcpos, ← abs_mul, supNorm_apply]
      exact le_csSup hbdd_c ⟨x, rfl⟩

/-- The $\sigma$-Hölder seminorm is nonnegative. -/
theorem holderSeminorm_nonneg (σ : ℝ) (u : Rn N → ℝ) : 0 ≤ holderSeminorm σ u := by
  rw [holderSeminorm_apply]
  exact NNReal.coe_nonneg _

/-- Pointwise Hölder inequality in terms of `holderSeminorm`. -/
theorem abs_sub_le_holderSeminorm {σ : ℝ} (hσ : 0 < σ) {u : Rn N → ℝ}
    (hu : MemHolder σ.toNNReal u) (x y : Rn N) :
    |u x - u y| ≤ holderSeminorm σ u * ‖x - y‖ ^ σ := by
  have hwith := hu.holderWith x y
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, Real.coe_toNNReal σ hσ.le] at hwith
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hσ.le,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hwith
  rw [holderSeminorm_apply]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _))).mp hwith

/-- A uniform $\sigma$-Hölder bound yields `MemHolder` and upper-bounds `holderSeminorm`. -/
theorem holderSeminorm_le_of_bound {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) {u : Rn N → ℝ}
    (h : ∀ x y, |u x - u y| ≤ C * ‖x - y‖ ^ σ) :
    MemHolder σ.toNNReal u ∧ holderSeminorm σ u ≤ C := by
  have hwith : HolderWith C.toNNReal σ.toNNReal u := by
    intro x y
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, Real.coe_toNNReal σ hσ.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hσ.le,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC,
      ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (h x y)
  refine ⟨hwith.memHolder, ?_⟩
  rw [holderSeminorm_apply]
  calc (nnHolderNorm σ.toNNReal u : ℝ)
      ≤ (C.toNNReal : ℝ) := NNReal.coe_le_coe.mpr hwith.nnholderNorm_le
    _ = C := Real.coe_toNNReal C hC

/-- Pointwise bound $|u(x)| \le |u|_\sigma \,
\mathrm{dist}(x, \mathbb{R}^N \setminus \Omega)^\sigma$ for
$u \in C_0^{0,\sigma}(\overline{\Omega})$. -/
theorem abs_le_holderSeminorm_mul_distBoundary [NeZero N] {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {σ : ℝ} (hσ : 0 < σ)
    {u : Rn N → ℝ} (hu : MemC0Holder Ω σ u) (x : Rn N) :
    |u x| ≤ holderSeminorm σ u * distBoundary Ω x ^ σ := by
  obtain ⟨hC0, hHold⟩ := (memC0Holder_iff Ω σ u).mp hu
  obtain ⟨-, hzero⟩ := (memC0_iff Ω u).mp hC0
  obtain ⟨y, hy, hdist⟩ := exists_boundary_point_dist hΩo hΩb x
  have huy : u y = 0 := hzero y hy
  have hle := abs_sub_le_holderSeminorm hσ hHold x y
  simpa [huy, hdist] using hle

/-- Global bound $\|u\|_\infty \le |u|_\sigma R^\sigma$ for
$u \in C_0^{0,\sigma}(\overline{\Omega})$. -/
theorem supNorm_le_holderSeminorm_mul_inradius [NeZero N] {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {σ : ℝ} (hσ : 0 < σ)
    {u : Rn N → ℝ} (hu : MemC0Holder Ω σ u) :
    supNorm u ≤ holderSeminorm σ u * inradius Ω ^ σ := by
  refine supNorm_le_of_forall_le
    (mul_nonneg (holderSeminorm_nonneg σ u) (Real.rpow_nonneg (inradius_nonneg Ω) σ)) fun x ↦ ?_
  calc |u x|
      ≤ holderSeminorm σ u * distBoundary Ω x ^ σ :=
        abs_le_holderSeminorm_mul_distBoundary hΩo hΩb hσ hu x
    _ ≤ holderSeminorm σ u * inradius Ω ^ σ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (distBoundary_nonneg Ω x) (distBoundary_le_inradius hΩb x) hσ.le)
          (holderSeminorm_nonneg σ u)

/-! ### 3. Radial Cone Functions -/

/-- Radial $\sigma$-Hölder cone function $x \mapsto (\max(r - \|x - c\|, 0))^\sigma$ supported in
the ball $B(c, r)$. -/
noncomputable def coneFun (c : Rn N) (r σ : ℝ) (x : Rn N) : ℝ :=
  (max (r - ‖x - c‖) 0) ^ σ

theorem coneFun_def (c : Rn N) (r σ : ℝ) :
    coneFun c r σ = fun x ↦ (max (r - ‖x - c‖) 0) ^ σ := by rfl

@[simp]
theorem coneFun_apply (c : Rn N) (r σ : ℝ) (x : Rn N) :
    coneFun c r σ x = (max (r - ‖x - c‖) 0) ^ σ := by rfl

/-- Value of `coneFun` at its center `c`. -/
theorem coneFun_center {c : Rn N} {r σ : ℝ} (hr : 0 < r) :
    coneFun c r σ c = r ^ σ := by
  simp [coneFun_apply, max_eq_left hr.le]

/-- `coneFun c r σ` vanishes outside the open ball $B(c, r)$. -/
theorem coneFun_eq_zero_of_le {c x : Rn N} {r σ : ℝ} (hσ : 0 < σ) (h : r ≤ ‖x - c‖) :
    coneFun c r σ x = 0 := by
  rw [coneFun_apply, max_eq_right (sub_nonpos.mpr h), Real.zero_rpow hσ.ne']

private theorem rpow_add_le_add_rpow_of_le_one {x y σ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (x + y) ^ σ ≤ x ^ σ + y ^ σ := by
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, Real.zero_rpow hσ0.ne']
  · have hpos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    have hpow : 0 < (x + y) ^ σ := Real.rpow_pos_of_pos hpos σ
    have hle1 : x / (x + y) ≤ (x / (x + y)) ^ σ := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hx hpos.le) ((div_le_one hpos).mpr (by linarith)) hσ0.le hσ1
    have hle2 : y / (x + y) ≤ (y / (x + y)) ^ σ := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hy hpos.le) ((div_le_one hpos).mpr (by linarith)) hσ0.le hσ1
    have hsum : (1 : ℝ) ≤ x ^ σ / (x + y) ^ σ + y ^ σ / (x + y) ^ σ := by
      rw [← Real.div_rpow hx hpos.le, ← Real.div_rpow hy hpos.le]
      have h1 : x / (x + y) + y / (x + y) = 1 := by
        rw [← add_div, div_self hpos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum hpow.le
    rw [one_mul, add_mul, div_mul_cancel₀ _ hpow.ne', div_mul_cancel₀ _ hpow.ne'] at hmul
    exact hmul

private theorem abs_rpow_sub_rpow_le {a b σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    |a ^ σ - b ^ σ| ≤ |a - b| ^ σ := by
  rcases le_total b a with hba | hab
  · have h1 : a ^ σ ≤ b ^ σ + (a - b) ^ σ := by
      simpa [add_sub_cancel] using
        rpow_add_le_add_rpow_of_le_one hb (sub_nonneg.mpr hba) hσ0 hσ1
    have h2 : b ^ σ ≤ a ^ σ := Real.rpow_le_rpow hb hba hσ0.le
    rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith
  · have h1 : b ^ σ ≤ a ^ σ + (b - a) ^ σ := by
      simpa [add_sub_cancel] using
        rpow_add_le_add_rpow_of_le_one ha (sub_nonneg.mpr hab) hσ0 hσ1
    have h2 : a ^ σ ≤ b ^ σ := Real.rpow_le_rpow ha hab hσ0.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith

private theorem coneFun_holder_bound {c : Rn N} {r σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (x y : Rn N) : |coneFun c r σ x - coneFun c r σ y| ≤ 1 * ‖x - y‖ ^ σ := by
  rw [one_mul, coneFun_apply, coneFun_apply]
  have h1 : |(max (r - ‖x - c‖) 0) ^ σ - (max (r - ‖y - c‖) 0) ^ σ| ≤
      |max (r - ‖x - c‖) 0 - max (r - ‖y - c‖) 0| ^ σ :=
    abs_rpow_sub_rpow_le (le_max_right _ _) (le_max_right _ _) hσ0 hσ1
  have h2 : |max (r - ‖x - c‖) 0 - max (r - ‖y - c‖) 0| ≤ ‖x - y‖ := by
    have hmax : |max (r - ‖x - c‖) 0 - max (r - ‖y - c‖) 0| ≤
        |(r - ‖x - c‖) - (r - ‖y - c‖)| := by
      rcases le_total (r - ‖x - c‖) 0 with hx | hx <;>
        rcases le_total (r - ‖y - c‖) 0 with hy | hy
      · simp [max_eq_right hx, max_eq_right hy]
      · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
        have hsub : (r - ‖x - c‖) - (r - ‖y - c‖) ≤ 0 := by linarith
        rw [abs_of_nonpos hsub]
        linarith
      · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
        have hsub : 0 ≤ (r - ‖x - c‖) - (r - ‖y - c‖) := by linarith
        rw [abs_of_nonneg hsub]
        linarith
      · rw [max_eq_left hx, max_eq_left hy]
    calc |max (r - ‖x - c‖) 0 - max (r - ‖y - c‖) 0|
        ≤ |(r - ‖x - c‖) - (r - ‖y - c‖)| := hmax
      _ = |‖y - c‖ - ‖x - c‖| := by ring_nf
      _ ≤ ‖(y - c) - (x - c)‖ := abs_norm_sub_norm_le (y - c) (x - c)
      _ = ‖x - y‖ := by
          have : (y - c) - (x - c) = -(x - y) := by abel
          rw [this, norm_neg]
  exact h1.trans (Real.rpow_le_rpow (abs_nonneg _) h2 hσ0.le)

/-- When $B(c, r) \subseteq \Omega$ and $0 < \sigma \le 1$, `coneFun c r σ` belongs to
$C_0^{0,\sigma}(\overline{\Omega})$. -/
theorem memC0Holder_coneFun {Ω : Set (Rn N)} {c : Rn N} {r σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hball : Metric.ball c r ⊆ Ω) :
    MemC0Holder Ω σ (coneFun c r σ) := by
  rw [memC0Holder_iff, memC0_iff]
  refine ⟨⟨?_, ?_⟩, (holderSeminorm_le_of_bound hσ0 zero_le_one (coneFun_holder_bound hσ0 hσ1)).1⟩
  · have hcont : Continuous (fun x : Rn N ↦ max (r - ‖x - c‖) 0) :=
      (continuous_const.sub (continuous_id.sub continuous_const).norm).max continuous_const
    simpa [coneFun_def] using hcont.rpow_const fun _ ↦ Or.inr hσ0.le
  · intro x hx
    apply coneFun_eq_zero_of_le hσ0
    by_contra hlt
    push Not at hlt
    exact hx (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt))

/-- The supremum norm of `coneFun c r σ` is $r^\sigma$. -/
theorem supNorm_coneFun {c : Rn N} {r σ : ℝ} (hr : 0 < r) (hσ0 : 0 < σ) :
    supNorm (coneFun c r σ) = r ^ σ := by
  have hbound : ∀ x : Rn N, |coneFun c r σ x| ≤ r ^ σ := fun x ↦ by
    rw [coneFun_apply, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    refine Real.rpow_le_rpow (le_max_right _ _) ?_ hσ0.le
    exact max_le (by linarith [norm_nonneg (x - c)]) hr.le
  apply le_antisymm
  · exact supNorm_le_of_forall_le (Real.rpow_nonneg hr.le σ) hbound
  · have hbdd : BddAbove (Set.range fun x ↦ |coneFun c r σ x|) := by
      refine ⟨r ^ σ, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact hbound x
    rw [supNorm_apply]
    calc r ^ σ = |coneFun c r σ c| := by
          rw [coneFun_center hr, abs_of_nonneg (Real.rpow_nonneg hr.le σ)]
      _ ≤ sSup (Set.range fun x ↦ |coneFun c r σ x|) := le_csSup hbdd ⟨c, rfl⟩

/-- For $r > 0$ and $0 < \sigma \le 1$, the $\sigma$-Hölder seminorm of `coneFun c r σ` is $1$. -/
theorem holderSeminorm_coneFun [NeZero N] {c : Rn N} {r σ : ℝ}
    (hr : 0 < r) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    holderSeminorm σ (coneFun c r σ) = 1 := by
  obtain ⟨hMem, hle⟩ := holderSeminorm_le_of_bound hσ0 zero_le_one (coneFun_holder_bound hσ0 hσ1)
  apply le_antisymm hle
  let y : Rn N := c + r • unitVec N
  have hy_sub : y - c = r • unitVec N := by simp [y]
  have hnorm_yc : ‖y - c‖ = r := by
    rw [hy_sub, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hnorm_cy : ‖c - y‖ = r := by
    rw [norm_sub_rev, hnorm_yc]
  have hcy := abs_sub_le_holderSeminorm hσ0 hMem c y
  rw [coneFun_center hr, coneFun_eq_zero_of_le hσ0 hnorm_yc.ge, sub_zero,
    abs_of_pos (Real.rpow_pos_of_pos hr σ), hnorm_cy] at hcy
  have hpos : 0 < r ^ σ := Real.rpow_pos_of_pos hr σ
  exact (le_mul_iff_one_le_left hpos).mp (by simpa [mul_comm] using hcy)

/-! ### 4. Exact Limiting Infima -/

private theorem rpow_mul_rpow_le_max {A B θ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    A ^ θ * B ^ (1 - θ) ≤ max A B := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set M := max A B
  have hAM : A ≤ M := le_max_left A B
  have hBM : B ≤ M := le_max_right A B
  have hM : 0 ≤ M := hA.trans hAM
  calc A ^ θ * B ^ (1 - θ)
      ≤ M ^ θ * M ^ (1 - θ) :=
        mul_le_mul (Real.rpow_le_rpow hA hAM hθ0.le) (Real.rpow_le_rpow hB hBM h1θ.le)
          (Real.rpow_nonneg hB _) (Real.rpow_nonneg hM _)
    _ = M := by
        by_cases hM0 : M = 0
        · simp [hM0, Real.zero_rpow hθ0.ne', Real.zero_rpow h1θ.ne']
        · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
          rw [← Real.rpow_add hMpos, add_sub_cancel, Real.rpow_one]

private theorem lower_bound_quotient {A B H₁ H₂ d₁ d₂ s t θ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : A ≤ H₁ * d₁ ^ s) (hv : B ≤ H₂ * d₂ ^ t) :
    1 / (d₁ ^ (s * θ) * d₂ ^ ((1 - θ) * t)) ≤ max H₁ H₂ / (A ^ θ * B ^ (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hAθ : A ^ θ ≤ H₁ ^ θ * d₁ ^ (s * θ) := by
    calc A ^ θ ≤ (H₁ * d₁ ^ s) ^ θ := Real.rpow_le_rpow hA.le hu hθ0.le
      _ = H₁ ^ θ * (d₁ ^ s) ^ θ := Real.mul_rpow hH₁ (Real.rpow_nonneg hd₁.le s)
      _ = H₁ ^ θ * d₁ ^ (s * θ) := by rw [← Real.rpow_mul hd₁.le]
  have hBθ : B ^ (1 - θ) ≤ H₂ ^ (1 - θ) * d₂ ^ ((1 - θ) * t) := by
    calc B ^ (1 - θ) ≤ (H₂ * d₂ ^ t) ^ (1 - θ) := Real.rpow_le_rpow hB.le hv h1θ.le
      _ = H₂ ^ (1 - θ) * (d₂ ^ t) ^ (1 - θ) := Real.mul_rpow hH₂ (Real.rpow_nonneg hd₂.le t)
      _ = H₂ ^ (1 - θ) * d₂ ^ ((1 - θ) * t) := by rw [← Real.rpow_mul hd₂.le, mul_comm t (1 - θ)]
  have hprod : A ^ θ * B ^ (1 - θ) ≤
      max H₁ H₂ * (d₁ ^ (s * θ) * d₂ ^ ((1 - θ) * t)) := by
    calc A ^ θ * B ^ (1 - θ)
        ≤ (H₁ ^ θ * d₁ ^ (s * θ)) * (H₂ ^ (1 - θ) * d₂ ^ ((1 - θ) * t)) :=
          mul_le_mul hAθ hBθ (Real.rpow_nonneg hB.le _)
            (mul_nonneg (Real.rpow_nonneg hH₁ _) (Real.rpow_nonneg hd₁.le _))
      _ = (H₁ ^ θ * H₂ ^ (1 - θ)) * (d₁ ^ (s * θ) * d₂ ^ ((1 - θ) * t)) := by ring
      _ ≤ max H₁ H₂ * (d₁ ^ (s * θ) * d₂ ^ ((1 - θ) * t)) :=
          mul_le_mul_of_nonneg_right (rpow_mul_rpow_le_max hH₁ hH₂ hθ0 hθ1)
            (mul_nonneg (Real.rpow_nonneg hd₁.le _) (Real.rpow_nonneg hd₂.le _))
  have hden1 : 0 < d₁ ^ (s * θ) * d₂ ^ ((1 - θ) * t) :=
    mul_pos (Real.rpow_pos_of_pos hd₁ _) (Real.rpow_pos_of_pos hd₂ _)
  have hden2 : 0 < A ^ θ * B ^ (1 - θ) :=
    mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  exact hprod

/-- Exact limiting infimum for system $(P_p^1)$ (sharp repaired form of the paper's
$\Lambda_{1,\infty}$ evaluation):
$\Lambda_{1,\infty} = R^{-s\theta}
\mathrm{dist}(x_0, \mathbb{R}^N \setminus \Omega)^{-(1-\theta)t}$. -/
theorem lemma_prop1_repaired [NeZero N] {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x₀ : Rn N} (hx₀ : x₀ ∈ Ω) :
    Lambda1Inf Ω s t θ x₀ =
      1 / (inradius Ω ^ (s * θ) * distBoundary Ω x₀ ^ ((1 - θ) * t)) := by
  have ht0 : 0 < t := hs0.trans_le hst
  have hs1 : s ≤ 1 := hst.trans ht1.le
  have hR : 0 < inradius Ω := inradius_pos hΩo hΩb hΩne
  have hd₀ : 0 < distBoundary Ω x₀ := distBoundary_pos_of_mem hΩo hΩb hx₀
  obtain ⟨xStar, -, hxStar_eq⟩ := exists_incenter hΩo hΩb hΩne
  let u₀ : Rn N → ℝ := coneFun xStar (inradius Ω) s
  let v₀ : Rn N → ℝ := coneFun x₀ (distBoundary Ω x₀) t
  have hu₀ : MemC0Holder Ω s u₀ :=
    memC0Holder_coneFun hs0 hs1 (ball_subset_of_le_distBoundary hxStar_eq.ge)
  have hv₀ : MemC0Holder Ω t v₀ :=
    memC0Holder_coneFun ht0 ht1.le (ball_subset_of_le_distBoundary le_rfl)
  have hsup_u₀ : supNorm u₀ = inradius Ω ^ s := supNorm_coneFun hR hs0
  have hv₀_x₀ : v₀ x₀ = distBoundary Ω x₀ ^ t := coneFun_center hd₀
  have hadm₀ : MemXstInfStar Ω s t x₀ u₀ v₀ := by
    rw [memXstInfStar_iff, memXstInf_iff]
    refine ⟨⟨hu₀, hv₀⟩, ?_, ?_⟩
    · rw [hsup_u₀]; exact (Real.rpow_pos_of_pos hR s).ne'
    · rw [hv₀_x₀]; exact (Real.rpow_pos_of_pos hd₀ t).ne'
  have hG₀ : GInf s t θ x₀ u₀ v₀ =
      1 / (inradius Ω ^ (s * θ) * distBoundary Ω x₀ ^ ((1 - θ) * t)) := by
    rw [GInf_apply, holderSeminorm_coneFun hR hs0 hs1, holderSeminorm_coneFun hd₀ ht0 ht1.le,
      max_self, hsup_u₀, hv₀_x₀, abs_of_pos (Real.rpow_pos_of_pos hd₀ t),
      ← Real.rpow_mul hR.le, ← Real.rpow_mul hd₀.le, mul_comm t (1 - θ)]
  have hlb : ∀ r ∈ {r : ℝ | ∃ u v, MemXstInfStar Ω s t x₀ u v ∧ r = GInf s t θ x₀ u v},
      1 / (inradius Ω ^ (s * θ) * distBoundary Ω x₀ ^ ((1 - θ) * t)) ≤ r := by
    rintro r ⟨u, v, hadm, rfl⟩
    rw [memXstInfStar_iff, memXstInf_iff] at hadm
    rcases hadm with ⟨⟨hu, hv⟩, hsu, hvx⟩
    rw [GInf_apply]
    exact lower_bound_quotient (supNorm_pos_of_ne_zero hsu) (abs_pos.mpr hvx)
      (holderSeminorm_nonneg s u) (holderSeminorm_nonneg t v) hR hd₀ hθ0 hθ1
      (supNorm_le_holderSeminorm_mul_inradius hΩo hΩb hs0 hu)
      (abs_le_holderSeminorm_mul_distBoundary hΩo hΩb ht0 hv x₀)
  rw [Lambda1Inf_def]
  apply le_antisymm
  · rw [← hG₀]
    exact csInf_le ⟨_, hlb⟩ ⟨u₀, v₀, hadm₀, rfl⟩
  · exact le_csInf ⟨GInf s t θ x₀ u₀ v₀, u₀, v₀, hadm₀, rfl⟩ hlb

/-- When $x_0$ is an incenter of $\Omega$
($\mathrm{dist}(x_0, \mathbb{R}^N \setminus \Omega) = R$),
$\Lambda_{1,\infty} = R^{-(s\theta + (1-\theta)t)}$. -/
theorem lemma_prop1_of_incenter [NeZero N] {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x₀ : Rn N} (hx₀ : x₀ ∈ Ω) (hx₀_eq : distBoundary Ω x₀ = inradius Ω) :
    Lambda1Inf Ω s t θ x₀ = 1 / inradius Ω ^ (s * θ + (1 - θ) * t) := by
  rw [lemma_prop1_repaired hΩo hΩb hΩne hs0 hst ht1 hθ0 hθ1 hx₀, hx₀_eq,
    ← Real.rpow_add (inradius_pos hΩo hΩb hΩne)]

/-- Exact limiting infimum for system $(P_p^2)$:
$\Lambda_{1,\infty}^{(2)} = \mathrm{dist}(x_1, \mathbb{R}^N \setminus \Omega)^{-s\theta}
\mathrm{dist}(x_2, \mathbb{R}^N \setminus \Omega)^{-(1-\theta)t}$. -/
theorem lambda1Inf_2_eq [NeZero N] {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x₁ x₂ : Rn N} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) :
    Lambda1Inf_2 Ω s t θ x₁ x₂ =
      1 / (distBoundary Ω x₁ ^ (s * θ) * distBoundary Ω x₂ ^ ((1 - θ) * t)) := by
  have ht0 : 0 < t := hs0.trans_le hst
  have hs1 : s ≤ 1 := hst.trans ht1.le
  have hd₁ : 0 < distBoundary Ω x₁ := distBoundary_pos_of_mem hΩo hΩb hx₁
  have hd₂ : 0 < distBoundary Ω x₂ := distBoundary_pos_of_mem hΩo hΩb hx₂
  let u₀ : Rn N → ℝ := coneFun x₁ (distBoundary Ω x₁) s
  let v₀ : Rn N → ℝ := coneFun x₂ (distBoundary Ω x₂) t
  have hu₀ : MemC0Holder Ω s u₀ :=
    memC0Holder_coneFun hs0 hs1 (ball_subset_of_le_distBoundary le_rfl)
  have hv₀ : MemC0Holder Ω t v₀ :=
    memC0Holder_coneFun ht0 ht1.le (ball_subset_of_le_distBoundary le_rfl)
  have hu₀_x₁ : u₀ x₁ = distBoundary Ω x₁ ^ s := coneFun_center hd₁
  have hv₀_x₂ : v₀ x₂ = distBoundary Ω x₂ ^ t := coneFun_center hd₂
  have hadm₀ : MemXstInfStar2 Ω s t x₁ x₂ u₀ v₀ := by
    rw [memXstInfStar2_iff, memXstInf_iff]
    refine ⟨⟨hu₀, hv₀⟩, ?_, ?_⟩
    · rw [hu₀_x₁]; exact (Real.rpow_pos_of_pos hd₁ s).ne'
    · rw [hv₀_x₂]; exact (Real.rpow_pos_of_pos hd₂ t).ne'
  have hG₀ : GInf2 s t θ x₁ x₂ u₀ v₀ =
      1 / (distBoundary Ω x₁ ^ (s * θ) * distBoundary Ω x₂ ^ ((1 - θ) * t)) := by
    rw [GInf2_apply, holderSeminorm_coneFun hd₁ hs0 hs1, holderSeminorm_coneFun hd₂ ht0 ht1.le,
      max_self, hu₀_x₁, hv₀_x₂, abs_of_pos (Real.rpow_pos_of_pos hd₁ s),
      abs_of_pos (Real.rpow_pos_of_pos hd₂ t), ← Real.rpow_mul hd₁.le,
      ← Real.rpow_mul hd₂.le, mul_comm t (1 - θ)]
  have hlb : ∀ r ∈ {r : ℝ | ∃ u v, MemXstInfStar2 Ω s t x₁ x₂ u v ∧ r = GInf2 s t θ x₁ x₂ u v},
      1 / (distBoundary Ω x₁ ^ (s * θ) * distBoundary Ω x₂ ^ ((1 - θ) * t)) ≤ r := by
    rintro r ⟨u, v, hadm, rfl⟩
    rw [memXstInfStar2_iff, memXstInf_iff] at hadm
    rcases hadm with ⟨⟨hu, hv⟩, hux, hvx⟩
    rw [GInf2_apply]
    exact lower_bound_quotient (abs_pos.mpr hux) (abs_pos.mpr hvx)
      (holderSeminorm_nonneg s u) (holderSeminorm_nonneg t v) hd₁ hd₂ hθ0 hθ1
      (abs_le_holderSeminorm_mul_distBoundary hΩo hΩb hs0 hu x₁)
      (abs_le_holderSeminorm_mul_distBoundary hΩo hΩb ht0 hv x₂)
  rw [Lambda1Inf_2_def]
  apply le_antisymm
  · rw [← hG₀]
    exact csInf_le ⟨_, hlb⟩ ⟨u₀, v₀, hadm₀, rfl⟩
  · exact le_csInf ⟨GInf2 s t θ x₁ x₂ u₀ v₀, u₀, v₀, hadm₀, rfl⟩ hlb

/-- Exact limiting infimum for the maximum-point variation $(P_\infty^1)$:
$\Lambda_{1,\infty}^{\mathrm{var}} = R^{-(s\theta + (1-\theta)t)}$. -/
theorem lambda1InfVar_eq [NeZero N] {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Lambda1InfVar Ω s t θ = 1 / inradius Ω ^ (s * θ + (1 - θ) * t) := by
  have ht0 : 0 < t := hs0.trans_le hst
  have hs1 : s ≤ 1 := hst.trans ht1.le
  have hR : 0 < inradius Ω := inradius_pos hΩo hΩb hΩne
  obtain ⟨xStar, -, hxStar_eq⟩ := exists_incenter hΩo hΩb hΩne
  let u₀ : Rn N → ℝ := coneFun xStar (inradius Ω) s
  let v₀ : Rn N → ℝ := coneFun xStar (inradius Ω) t
  have hu₀ : MemC0Holder Ω s u₀ :=
    memC0Holder_coneFun hs0 hs1 (ball_subset_of_le_distBoundary hxStar_eq.ge)
  have hv₀ : MemC0Holder Ω t v₀ :=
    memC0Holder_coneFun ht0 ht1.le (ball_subset_of_le_distBoundary hxStar_eq.ge)
  have hsup_u₀ : supNorm u₀ = inradius Ω ^ s := supNorm_coneFun hR hs0
  have hsup_v₀ : supNorm v₀ = inradius Ω ^ t := supNorm_coneFun hR ht0
  have hadm₀ : MemXstInfStarVar Ω s t u₀ v₀ := by
    rw [memXstInfStarVar_iff, memXstInf_iff]
    refine ⟨⟨hu₀, hv₀⟩, ?_, ?_⟩
    · rw [hsup_u₀]; exact (Real.rpow_pos_of_pos hR s).ne'
    · rw [hsup_v₀]; exact (Real.rpow_pos_of_pos hR t).ne'
  have hG₀ : GInfVar s t θ u₀ v₀ = 1 / inradius Ω ^ (s * θ + (1 - θ) * t) := by
    rw [GInfVar_apply, holderSeminorm_coneFun hR hs0 hs1, holderSeminorm_coneFun hR ht0 ht1.le,
      max_self, hsup_u₀, hsup_v₀, ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le,
      mul_comm t (1 - θ), ← Real.rpow_add hR]
  have hlb : ∀ r ∈ {r : ℝ | ∃ u v, MemXstInfStarVar Ω s t u v ∧ r = GInfVar s t θ u v},
      1 / inradius Ω ^ (s * θ + (1 - θ) * t) ≤ r := by
    rintro r ⟨u, v, hadm, rfl⟩
    rw [memXstInfStarVar_iff, memXstInf_iff] at hadm
    rcases hadm with ⟨⟨hu, hv⟩, hsu, hsv⟩
    rw [GInfVar_apply, Real.rpow_add hR]
    exact lower_bound_quotient (supNorm_pos_of_ne_zero hsu) (supNorm_pos_of_ne_zero hsv)
      (holderSeminorm_nonneg s u) (holderSeminorm_nonneg t v) hR hR hθ0 hθ1
      (supNorm_le_holderSeminorm_mul_inradius hΩo hΩb hs0 hu)
      (supNorm_le_holderSeminorm_mul_inradius hΩo hΩb ht0 hv)
  rw [Lambda1InfVar_def]
  apply le_antisymm
  · rw [← hG₀]
    exact csInf_le ⟨_, hlb⟩ ⟨u₀, v₀, hadm₀, rfl⟩
  · exact le_csInf ⟨GInfVar s t θ u₀ v₀, u₀, v₀, hadm₀, rfl⟩ hlb

end

end Papers.arxiv_2304_00315
