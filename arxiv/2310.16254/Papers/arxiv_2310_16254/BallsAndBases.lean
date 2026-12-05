module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Li Cheng, Lishan Liu, Linsen Xie,
   "Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
   Hilbertian Bochner Spaces", arXiv:2310.16254v1, https://arxiv.org/abs/2310.16254v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16254.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Directional Differentiability on Closed Balls and Orthonormal-Basis Cones

Formalization of Sections 4 and 5 of Jinlu Li, Li Cheng, Lishan Liu, and Linsen Xie,
*Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
Hilbertian Bochner Spaces* (`arXiv:2310.16254`):

* **Section 4**: Partition of `H \ {0}` into outward and inward directions `x_{(c,r)}^↑` and
  `x_{(c,r)}^↓` (`Lemma 4.1`), Gateaux directional differentiability of `P_{B(c, r)}` on all of
  `H` (`Theorem 4.1`), and specialization to the closed unit ball `B` (`Corollary 4.1`).
* **Section 5**: Series representations of `P'_B` with respect to an orthonormal basis
  (`Proposition 5.1`), topological interiors of the positive cone `K` and dual cone `K^{⋈}` in
  finite vs. infinite dimensions (`Lemma 5.1`), projection fibers `P_K⁻¹(y)` (`Lemma 5.2` and
  `Corollary 5.1`), and directional derivatives of `P_K` (`Theorem 5.1`).
-/

public section

namespace Papers.arxiv_2310_16254

open Filter Set Topology Metric
open scoped InnerProductSpace ENNReal lp

section ClosedBalls

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sub_add_smul_sq {c x v : H} {r : ℝ} (hx : x ∈ Metric.sphere c r) (t : ℝ) :
    ‖(x + t • v) - c‖ ^ 2 = r ^ 2 + t * (2 * ⟪x - c, v⟫_ℝ + t * ‖v‖ ^ 2) := by
  have hxc : ‖x - c‖ = r := by simpa [dist_eq_norm] using hx
  have hsplit : (x + t • v) - c = (x - c) + t • v := by abel
  rw [hsplit, norm_add_sq_real, hxc, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

/-- Hilbert-space inner-product characterization of the outward direction set `x_{(c, r)}^↑`. -/
theorem mem_outwardDirs_iff {c x v : H} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.sphere c r) :
    v ∈ outwardDirs c r x ↔ v ≠ 0 ∧ 0 ≤ ⟪x - c, v⟫_ℝ := by
  constructor
  · rintro ⟨hv, δ, hδ, h⟩
    refine ⟨hv, ?_⟩
    by_contra! hlt
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    set t : ℝ := min (δ / 2) (-⟪x - c, v⟫_ℝ / ‖v‖ ^ 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos (neg_pos.mpr hlt) hv_sq)
    have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have ht_le : t ≤ -⟪x - c, v⟫_ℝ / ‖v‖ ^ 2 := min_le_right _ _
    have hr_le : r ≤ ‖(x + t • v) - c‖ := h t ⟨ht_pos, ht_lt⟩
    have hsq_le : r ^ 2 ≤ ‖(x + t • v) - c‖ ^ 2 := by nlinarith [norm_nonneg ((x + t • v) - c)]
    rw [norm_sub_add_smul_sq hx t] at hsq_le
    have hmul : t * ‖v‖ ^ 2 ≤ -⟪x - c, v⟫_ℝ := (le_div_iff₀ hv_sq).mp ht_le
    nlinarith
  · rintro ⟨hv, hinner⟩
    refine ⟨hv, 1, zero_lt_one, fun t ht => ?_⟩
    have ht0 : 0 < t := ht.1
    have hsq : r ^ 2 ≤ ‖(x + t • v) - c‖ ^ 2 := by
      rw [norm_sub_add_smul_sq hx t]
      have hterm : 0 ≤ t * (2 * ⟪x - c, v⟫_ℝ + t * ‖v‖ ^ 2) :=
        mul_nonneg ht0.le
          (add_nonneg (mul_nonneg two_pos.le hinner) (mul_nonneg ht0.le (sq_nonneg _)))
      linarith
    nlinarith [norm_nonneg ((x + t • v) - c)]

/-- Hilbert-space inner-product characterization of the inward direction set `x_{(c, r)}^↓`. -/
theorem mem_inwardDirs_iff {c x v : H} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.sphere c r) :
    v ∈ inwardDirs c r x ↔ v ≠ 0 ∧ ⟪x - c, v⟫_ℝ < 0 := by
  constructor
  · rintro ⟨hv, δ, hδ, h⟩
    refine ⟨hv, ?_⟩
    by_contra! hge
    have hout : v ∈ outwardDirs c r x := (mem_outwardDirs_iff hr hx).mpr ⟨hv, hge⟩
    obtain ⟨_, δ', hδ', hout'⟩ := hout
    set t : ℝ := min (δ / 2) (δ' / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hδ')
    have ht1 : t ∈ Ioo (0 : ℝ) δ :=
      ⟨ht_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩
    have ht2 : t ∈ Ioo (0 : ℝ) δ' :=
      ⟨ht_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ')⟩
    linarith [h t ht1, hout' t ht2]
  · rintro ⟨hv, hlt⟩
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    refine ⟨hv, -⟪x - c, v⟫_ℝ / ‖v‖ ^ 2, div_pos (neg_pos.mpr hlt) hv_sq, fun t ht => ?_⟩
    have hmul : t * ‖v‖ ^ 2 < -⟪x - c, v⟫_ℝ := (lt_div_iff₀ hv_sq).mp ht.2
    have hsq : ‖(x + t • v) - c‖ ^ 2 < r ^ 2 := by
      rw [norm_sub_add_smul_sq hx t]
      nlinarith [ht.1]
    nlinarith [norm_nonneg ((x + t • v) - c)]

/-- **Lemma 4.1** (Disjointness): `x_{(c, r)}^↑` and `x_{(c, r)}^↓` are disjoint. -/
theorem disjoint_outwardDirs_inwardDirs {c x : H} {r : ℝ} :
    Disjoint (outwardDirs c r x) (inwardDirs c r x) := by
  rw [Set.disjoint_left]
  rintro v ⟨_, δ₁, hδ₁, h₁⟩ ⟨_, δ₂, hδ₂, h₂⟩
  set t : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ₁) (half_pos hδ₂)
  linarith [h₁ t ⟨ht_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)⟩,
    h₂ t ⟨ht_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂)⟩]

/-- **Lemma 4.1** (Partition): for `x ∈ S(c, r)`, `x_{(c, r)}^↑ ∪ x_{(c, r)}^↓ = H \ {0}`. -/
theorem outwardDirs_union_inwardDirs {c x : H} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.sphere c r) :
    outwardDirs c r x ∪ inwardDirs c r x = {v : H | v ≠ 0} := by
  ext v
  simp only [Set.mem_union, mem_outwardDirs_iff hr hx, mem_inwardDirs_iff hr hx]
  constructor
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  · intro hv
    rcases le_or_gt 0 ⟪x - c, v⟫_ℝ with hle | hlt
    · exact Or.inl ⟨hv, hle⟩
    · exact Or.inr ⟨hv, hlt⟩

section ClosedBallProjection

variable [CompleteSpace H]

/-- Explicit formula for the metric projection onto `Metric.closedBall c r` when `r ≤ ‖y - c‖`. -/
theorem metricProj_closedBall_of_ge {c y : H} {r : ℝ} (hr : 0 < r)
    (hCne : (Metric.closedBall c r).Nonempty) (hCcl : IsClosed (Metric.closedBall c r))
    (hCcvx : Convex ℝ (Metric.closedBall c r)) (hy : r ≤ ‖y - c‖) :
    metricProj (Metric.closedBall c r) hCne hCcl hCcvx y =
      c + (r / ‖y - c‖) • (y - c) := by
  symm
  have hnorm_pos : 0 < ‖y - c‖ := lt_of_lt_of_le hr hy
  have hnorm_ne : ‖y - c‖ ≠ 0 := ne_of_gt hnorm_pos
  set u : H := c + (r / ‖y - c‖) • (y - c)
  have hu_mem : u ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : u - c = (r / ‖y - c‖) • (y - c) := by simp [u]
    rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt hr) (le_of_lt hnorm_pos)),
      div_mul_cancel₀ _ hnorm_ne]
  rw [eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx hu_mem]
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hyu : y - u = (1 - r / ‖y - c‖) • (y - c) := by
    simp only [u]
    module
  have hcoeff : 0 ≤ 1 - r / ‖y - c‖ := sub_nonneg.mpr ((div_le_one hnorm_pos).mpr hy)
  have huz : u - z = (r / ‖y - c‖) • (y - c) - (z - c) := by
    simp only [u]
    abel
  rw [hyu, inner_smul_left, starRingEnd_apply, star_trivial, huz, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪y - c, z - c⟫_ℝ ≤ ‖y - c‖ * r :=
    le_trans (real_inner_le_norm (y - c) (z - c))
      (mul_le_mul_of_nonneg_left hz (le_of_lt hnorm_pos))
  have hcalc : (r / ‖y - c‖) * ‖y - c‖ ^ 2 = ‖y - c‖ * r := by
    field_simp [hnorm_ne]
  exact mul_nonneg hcoeff (by linarith)

omit [CompleteSpace H] in
private lemma hasDerivAt_radialProj {c x v : H} {r : ℝ} (hx : x ≠ c) :
    HasDerivAt (fun t : ℝ => c + (r / ‖(x + t • v) - c‖) • ((x + t • v) - c))
      ((r / ‖x - c‖ ^ 3) • (‖x - c‖ ^ 2 • v - ⟪x - c, v⟫_ℝ • (x - c))) 0 := by
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr hx
  have hnorm_ne : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.mpr hxc
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hlin : HasDerivAt (fun t : ℝ => (x + t • v) - c) v 0 := by
    simpa only [sub_zero] using h1.sub_const c
  have hsq : HasDerivAt (fun t : ℝ => ‖(x + t • v) - c‖ ^ 2) (2 * ⟪x - c, v⟫_ℝ) 0 := by
    have hsq0 := hlin.norm_sq
    simpa only [zero_smul, add_zero] using hsq0
  have h0_ne : ‖(x + (0 : ℝ) • v) - c‖ ^ 2 ≠ 0 := by
    simpa only [zero_smul, add_zero] using pow_ne_zero 2 hnorm_ne
  have hsqrt : HasDerivAt (fun t : ℝ => √(‖(x + t • v) - c‖ ^ 2))
      ((2 * ⟪x - c, v⟫_ℝ) / (2 * √(‖x - c‖ ^ 2))) 0 := by
    have hsqrt0 := hsq.sqrt h0_ne
    simpa only [zero_smul, add_zero] using hsqrt0
  have hnorm : HasDerivAt (fun t : ℝ => ‖(x + t • v) - c‖) (⟪x - c, v⟫_ℝ / ‖x - c‖) 0 := by
    have hfun : (fun t : ℝ => √(‖(x + t • v) - c‖ ^ 2)) =
        (fun t : ℝ => ‖(x + t • v) - c‖) := by
      ext t
      exact Real.sqrt_sq (norm_nonneg _)
    rw [hfun, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have hval : (2 * ⟪x - c, v⟫_ℝ) / (2 * ‖x - c‖) = ⟪x - c, v⟫_ℝ / ‖x - c‖ := by
      field_simp [hnorm_ne]
    rwa [hval] at hsqrt
  have hinv : HasDerivAt (fun t : ℝ => ‖(x + t • v) - c‖⁻¹)
      (-(⟪x - c, v⟫_ℝ / ‖x - c‖) / ‖x - c‖ ^ 2) 0 := by
    have hinv0 := HasDerivAt.fun_inv hnorm (by simpa only [zero_smul, add_zero] using hnorm_ne)
    simpa only [zero_smul, add_zero] using hinv0
  have hdiv : HasDerivAt (fun t : ℝ => r / ‖(x + t • v) - c‖)
      (-r * (⟪x - c, v⟫_ℝ / ‖x - c‖) / ‖x - c‖ ^ 2) 0 := by
    have hdiv0 := hinv.const_mul r
    have hfun : (fun t : ℝ => r * ‖(x + t • v) - c‖⁻¹) =
        (fun t : ℝ => r / ‖(x + t • v) - c‖) := by
      ext t; exact (div_eq_mul_inv r _).symm
    have hval : r * (-(⟪x - c, v⟫_ℝ / ‖x - c‖) / ‖x - c‖ ^ 2) =
        -r * (⟪x - c, v⟫_ℝ / ‖x - c‖) / ‖x - c‖ ^ 2 := by ring
    rw [hfun, hval] at hdiv0
    exact hdiv0
  have hsmul : HasDerivAt (fun t : ℝ => (r / ‖(x + t • v) - c‖) • ((x + t • v) - c))
      ((r / ‖x - c‖) • v +
        (-r * (⟪x - c, v⟫_ℝ / ‖x - c‖) / ‖x - c‖ ^ 2) • (x - c)) 0 := by
    have hsmul0 := HasDerivAt.fun_smul hdiv hlin
    simpa only [zero_smul, add_zero] using hsmul0
  have hfull : HasDerivAt (fun t : ℝ => c + (r / ‖(x + t • v) - c‖) • ((x + t • v) - c))
      ((r / ‖x - c‖) • v +
        (-r * (⟪x - c, v⟫_ℝ / ‖x - c‖) / ‖x - c‖ ^ 2) • (x - c)) 0 := hsmul.const_add c
  have hw : (r / ‖x - c‖) • v + (-r * (⟪x - c, v⟫_ℝ / ‖x - c‖) / ‖x - c‖ ^ 2) • (x - c) =
      (r / ‖x - c‖ ^ 3) • (‖x - c‖ ^ 2 • v - ⟪x - c, v⟫_ℝ • (x - c)) := by
    have hc1 : (r / ‖x - c‖ ^ 3) * ‖x - c‖ ^ 2 = r / ‖x - c‖ := by field_simp [hnorm_ne]
    have hc2 : (r / ‖x - c‖ ^ 3) * ⟪x - c, v⟫_ℝ =
        r * (⟪x - c, v⟫_ℝ / ‖x - c‖) / ‖x - c‖ ^ 2 := by field_simp [hnorm_ne]
    rw [smul_sub (r / ‖x - c‖ ^ 3), smul_smul, smul_smul, hc1, hc2]
    have hc3 : -r * (⟪x - c, v⟫_ℝ / ‖x - c‖) / ‖x - c‖ ^ 2 =
        -(r * (⟪x - c, v⟫_ℝ / ‖x - c‖) / ‖x - c‖ ^ 2) := by ring
    rw [hc3, neg_smul, ← sub_eq_add_neg]
  rwa [hw] at hfull

private lemma hasGateauxDirDerivAt_of_eventually_radialProj {c x v w : H} {r : ℝ}
    (hCne : (Metric.closedBall c r).Nonempty) (hCcl : IsClosed (Metric.closedBall c r))
    (hCcvx : Convex ℝ (Metric.closedBall c r)) (hx : x ≠ c)
    (hp0 : metricProj (Metric.closedBall c r) hCne hCcl hCcvx x =
      c + (r / ‖x - c‖) • (x - c))
    (hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      metricProj (Metric.closedBall c r) hCne hCcl hCcvx (x + t • v) =
        c + (r / ‖(x + t • v) - c‖) • ((x + t • v) - c))
    (hw : (r / ‖x - c‖ ^ 3) • (‖x - c‖ ^ 2 • v - ⟪x - c, v⟫_ℝ • (x - c)) = w) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall c r) hCne hCcl hCcvx) x v w := by
  set g : ℝ → H := fun t => c + (r / ‖(x + t • v) - c‖) • ((x + t • v) - c)
  have hg : HasDerivAt g w 0 := hw ▸ hasDerivAt_radialProj hx
  have htend : Tendsto (fun t : ℝ => t⁻¹ • (g t - g 0)) (nhdsWithin 0 (Ioi 0)) (nhds w) := by
    simpa only [zero_add] using hg.tendsto_slope_zero_right
  refine htend.congr' ?_
  filter_upwards [hev] with t ht
  have hg0 : g 0 = metricProj (Metric.closedBall c r) hCne hCcl hCcvx x := by
    simp [g, hp0]
  rw [ht, hg0]

/-- **Theorem 4.1(i)(a)**: directional derivative on the open ball `B(c, r)^o`. -/
theorem hasGateauxDirDerivAt_metricProj_closedBall_of_mem_ball {c x v : H} {r : ℝ}
    (hCne : (Metric.closedBall c r).Nonempty) (hCcl : IsClosed (Metric.closedBall c r))
    (hCcvx : Convex ℝ (Metric.closedBall c r)) (hx : x ∈ Metric.ball c r) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall c r) hCne hCcl hCcvx) x v v := by
  have hx_cl : x ∈ Metric.closedBall c r := Metric.ball_subset_closedBall hx
  apply hasGateauxDirDerivAt_of_eventually_id (metricProj_of_mem hCne hCcl hCcvx hx_cl)
  have hcont : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hmem : ∀ᶠ t : ℝ in nhds 0, x + t • v ∈ Metric.ball c r :=
    hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa using hx))
  filter_upwards [hmem.filter_mono nhdsWithin_le_nhds] with t ht
  exact metricProj_of_mem hCne hCcl hCcvx (Metric.ball_subset_closedBall ht)

/-- **Theorem 4.1(i)(b)**: directional derivative along `x` on `B(c, r)^o`. -/
theorem hasGateauxDirDerivAt_metricProj_closedBall_self_of_mem_ball {c x : H} {r : ℝ}
    (hCne : (Metric.closedBall c r).Nonempty) (hCcl : IsClosed (Metric.closedBall c r))
    (hCcvx : Convex ℝ (Metric.closedBall c r)) (hx : x ∈ Metric.ball c r) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall c r) hCne hCcl hCcvx) x x x :=
  hasGateauxDirDerivAt_metricProj_closedBall_of_mem_ball hCne hCcl hCcvx hx

/-- **Theorem 4.1(ii)(a)**: directional derivative on the exterior `H \ B(c, r)`. -/
theorem hasGateauxDirDerivAt_metricProj_closedBall_of_notMem {c x v : H} {r : ℝ} (hr : 0 < r)
    (hCne : (Metric.closedBall c r).Nonempty) (hCcl : IsClosed (Metric.closedBall c r))
    (hCcvx : Convex ℝ (Metric.closedBall c r)) (hx : x ∈ (Metric.closedBall c r)ᶜ) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall c r) hCne hCcl hCcvx) x v
      ((r / ‖x - c‖ ^ 3) • (‖x - c‖ ^ 2 • v - ⟪x - c, v⟫_ℝ • (x - c))) := by
  have hx_gt : r < ‖x - c‖ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    exact hx
  have hxc : x ≠ c := by
    intro h
    rw [h, sub_self, norm_zero] at hx_gt
    linarith
  have hcont : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hmem : ∀ᶠ t : ℝ in nhds 0, x + t • v ∈ (Metric.closedBall c r)ᶜ :=
    hcont.preimage_mem_nhds (hCcl.isOpen_compl.mem_nhds (by simpa using hx))
  refine hasGateauxDirDerivAt_of_eventually_radialProj hCne hCcl hCcvx hxc
    (metricProj_closedBall_of_ge hr hCne hCcl hCcvx (le_of_lt hx_gt)) ?_ rfl
  filter_upwards [hmem.filter_mono nhdsWithin_le_nhds] with t ht
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at ht
  exact metricProj_closedBall_of_ge hr hCne hCcl hCcvx (le_of_lt ht)

/-- **Theorem 4.1(ii)(b)**: radial directional derivative along `x - c` on `H \ B(c, r)`. -/
theorem hasGateauxDirDerivAt_metricProj_closedBall_radial_of_notMem {c x : H} {r : ℝ} (hr : 0 < r)
    (hCne : (Metric.closedBall c r).Nonempty) (hCcl : IsClosed (Metric.closedBall c r))
    (hCcvx : Convex ℝ (Metric.closedBall c r)) (hx : x ∈ (Metric.closedBall c r)ᶜ) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall c r) hCne hCcl hCcvx) x (x - c) 0 := by
  have h := hasGateauxDirDerivAt_metricProj_closedBall_of_notMem hr hCne hCcl hCcvx hx (v := x - c)
  have hzero : (r / ‖x - c‖ ^ 3) •
      (‖x - c‖ ^ 2 • (x - c) - ⟪x - c, x - c⟫_ℝ • (x - c)) = 0 := by
    rw [real_inner_self_eq_norm_sq, sub_self, smul_zero]
  rwa [hzero] at h

/-- **Theorem 4.1(iii)(a)**: directional derivative at `x ∈ S(c, r)` along outward directions
`v ∈ x_{(c, r)}^↑`. -/
theorem hasGateauxDirDerivAt_metricProj_closedBall_of_outwardDirs {c x v : H} {r : ℝ} (hr : 0 < r)
    (hCne : (Metric.closedBall c r).Nonempty) (hCcl : IsClosed (Metric.closedBall c r))
    (hCcvx : Convex ℝ (Metric.closedBall c r)) (hx : x ∈ Metric.sphere c r)
    (hv : v ∈ outwardDirs c r x) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall c r) hCne hCcl hCcvx) x v
      (v - (1 / r ^ 2 * ⟪x - c, v⟫_ℝ) • (x - c)) := by
  have hnorm : ‖x - c‖ = r := by simpa [dist_eq_norm] using hx
  have hxc : x ≠ c := by
    intro h
    rw [h, sub_self, norm_zero] at hnorm
    linarith
  obtain ⟨_, δ, hδ, hout⟩ := hv
  refine hasGateauxDirDerivAt_of_eventually_radialProj hCne hCcl hCcvx hxc
    (metricProj_closedBall_of_ge hr hCne hCcl hCcvx (le_of_eq hnorm.symm)) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact metricProj_closedBall_of_ge hr hCne hCcl hCcvx (hout t ht)
  · rw [hnorm, smul_sub, smul_smul, smul_smul]
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hc1 : (r / r ^ 3) * r ^ 2 = 1 := by field_simp [hr_ne]
    have hc2 : (r / r ^ 3) * ⟪x - c, v⟫_ℝ = 1 / r ^ 2 * ⟪x - c, v⟫_ℝ := by field_simp [hr_ne]
    rw [hc1, one_smul, hc2]

/-- **Theorem 4.1(iii)(b)**: radial directional derivative along `x - c` at `x ∈ S(c, r)`. -/
theorem hasGateauxDirDerivAt_metricProj_closedBall_radial_of_mem_sphere {c x : H} {r : ℝ}
    (hr : 0 < r) (hCne : (Metric.closedBall c r).Nonempty)
    (hCcl : IsClosed (Metric.closedBall c r)) (hCcvx : Convex ℝ (Metric.closedBall c r))
    (hx : x ∈ Metric.sphere c r) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall c r) hCne hCcl hCcvx) x (x - c) 0 := by
  have hnorm : ‖x - c‖ = r := by simpa [dist_eq_norm] using hx
  have hv_ne : x - c ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact ne_of_gt hr
  have hv_out : x - c ∈ outwardDirs c r x := by
    rw [mem_outwardDirs_iff hr hx]
    exact ⟨hv_ne, real_inner_self_nonneg⟩
  have h := hasGateauxDirDerivAt_metricProj_closedBall_of_outwardDirs hr hCne hCcl hCcvx hx hv_out
  have hzero : (x - c) - (1 / r ^ 2 * ⟪x - c, x - c⟫_ℝ) • (x - c) = 0 := by
    rw [real_inner_self_eq_norm_sq, hnorm]
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hc : 1 / r ^ 2 * r ^ 2 = 1 := by field_simp [hr_ne]
    rw [hc, one_smul, sub_self]
  rwa [hzero] at h

/-- **Theorem 4.1(iii)(c)**: directional derivative at `x ∈ S(c, r)` along inward directions
`v ∈ x_{(c, r)}^↓`. -/
theorem hasGateauxDirDerivAt_metricProj_closedBall_of_inwardDirs {c x v : H} {r : ℝ}
    (hCne : (Metric.closedBall c r).Nonempty) (hCcl : IsClosed (Metric.closedBall c r))
    (hCcvx : Convex ℝ (Metric.closedBall c r)) (hx : x ∈ Metric.sphere c r)
    (hv : v ∈ inwardDirs c r x) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall c r) hCne hCcl hCcvx) x v v := by
  have hx_cl : x ∈ Metric.closedBall c r := Metric.sphere_subset_closedBall hx
  obtain ⟨_, δ, hδ, hin⟩ := hv
  apply hasGateauxDirDerivAt_of_eventually_id (metricProj_of_mem hCne hCcl hCcvx hx_cl)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hmem : x + t • v ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_of_lt (hin t ht)
  exact metricProj_of_mem hCne hCcl hCcvx hmem

/-- **Theorem 4.1**: `P_{B(c, r)}` is Gateaux directionally differentiable on all of `H`. -/
theorem isGateauxDirDifferentiableOn_metricProj_closedBall {c : H} {r : ℝ} (hr : 0 < r)
    (hCne : (Metric.closedBall c r).Nonempty) (hCcl : IsClosed (Metric.closedBall c r))
    (hCcvx : Convex ℝ (Metric.closedBall c r)) :
    IsGateauxDirDifferentiableOn (metricProj (Metric.closedBall c r) hCne hCcl hCcvx) Set.univ := by
  intro x _ v hv
  rcases lt_trichotomy ‖x - c‖ r with hlt | heq | hgt
  · refine ⟨v, hasGateauxDirDerivAt_metricProj_closedBall_of_mem_ball hCne hCcl hCcvx ?_⟩
    rwa [Metric.mem_ball, dist_eq_norm]
  · have hxs : x ∈ Metric.sphere c r := by rwa [Metric.mem_sphere, dist_eq_norm]
    have hv_mem : v ∈ outwardDirs c r x ∪ inwardDirs c r x := by
      rw [outwardDirs_union_inwardDirs hr hxs]
      exact hv
    rcases hv_mem with hout | hin
    · exact ⟨_, hasGateauxDirDerivAt_metricProj_closedBall_of_outwardDirs hr hCne hCcl hCcvx
        hxs hout⟩
    · exact ⟨v, hasGateauxDirDerivAt_metricProj_closedBall_of_inwardDirs hCne hCcl hCcvx hxs hin⟩
  · refine ⟨_, hasGateauxDirDerivAt_metricProj_closedBall_of_notMem hr hCne hCcl hCcvx ?_⟩
    rwa [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]

/-- **Corollary 4.1**: `P_B` on the closed unit ball `B = B(0, 1)` is Gateaux directionally
differentiable on all of `H`. -/
theorem isGateauxDirDifferentiableOn_metricProj_unitBall
    (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1)) :
    IsGateauxDirDifferentiableOn (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx)
      Set.univ :=
  isGateauxDirDifferentiableOn_metricProj_closedBall zero_lt_one hBne hBcl hBcvx

/-- **Corollary 4.1(i)(a)**: directional derivative of `P_B` on `B^o`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_mem_ball {x v : H}
    (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : x ∈ Metric.ball (0 : H) 1) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v v :=
  hasGateauxDirDerivAt_metricProj_closedBall_of_mem_ball hBne hBcl hBcvx hx

/-- **Corollary 4.1(i)(b)**: directional derivative of `P_B` along `x` on `B^o`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_self_of_mem_ball {x : H}
    (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : x ∈ Metric.ball (0 : H) 1) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x x x :=
  hasGateauxDirDerivAt_metricProj_closedBall_self_of_mem_ball hBne hBcl hBcvx hx

/-- **Corollary 4.1(ii)(a)**: directional derivative of `P_B` on `H \ B`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_notMem {x v : H}
    (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : x ∈ (Metric.closedBall (0 : H) 1)ᶜ) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v
      ((1 / ‖x‖ ^ 3) • (‖x‖ ^ 2 • v - ⟪x, v⟫_ℝ • x)) := by
  simpa using hasGateauxDirDerivAt_metricProj_closedBall_of_notMem zero_lt_one hBne hBcl hBcvx hx
    (v := v)

/-- **Corollary 4.1(ii)(b)**: directional derivative of `P_B` on `H \ B` when `x ⊥ v`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_notMem_of_inner_eq_zero {x v : H}
    (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : x ∈ (Metric.closedBall (0 : H) 1)ᶜ) (horth : ⟪x, v⟫_ℝ = 0) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v
      ((1 / ‖x‖) • v) := by
  have hx_gt : 1 < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hx_ne : ‖x‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx_gt)
  have h := hasGateauxDirDerivAt_metricProj_unitBall_of_notMem hBne hBcl hBcvx hx (v := v)
  have hsimpl : (1 / ‖x‖ ^ 3) • (‖x‖ ^ 2 • v - ⟪x, v⟫_ℝ • x) = (1 / ‖x‖) • v := by
    rw [horth, zero_smul, sub_zero, smul_smul]
    have hc : (1 / ‖x‖ ^ 3) * ‖x‖ ^ 2 = 1 / ‖x‖ := by field_simp [hx_ne]
    rw [hc]
  rwa [hsimpl] at h

/-- **Corollary 4.1(ii)(c)**: directional derivative of `P_B` along `x` on `H \ B`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_self_of_notMem {x : H}
    (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : x ∈ (Metric.closedBall (0 : H) 1)ᶜ) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x x 0 := by
  simpa using hasGateauxDirDerivAt_metricProj_closedBall_radial_of_notMem zero_lt_one
    hBne hBcl hBcvx hx

/-- **Corollary 4.1(iii)(a)**: directional derivative of `P_B` at `x ∈ S` along `v ∈ x^↑`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_outwardDirs {x v : H}
    (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : x ∈ Metric.sphere (0 : H) 1) (hv : v ∈ outwardDirs 0 1 x) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v
      (v - ⟪x, v⟫_ℝ • x) := by
  simpa using hasGateauxDirDerivAt_metricProj_closedBall_of_outwardDirs zero_lt_one
    hBne hBcl hBcvx hx hv

/-- **Corollary 4.1(iii)(b)**: directional derivative of `P_B` at `x ∈ S` along `v ∈ x^↑` when
`x ⊥ v`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_outwardDirs_of_inner_eq_zero {x v : H}
    (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : x ∈ Metric.sphere (0 : H) 1) (hv : v ∈ outwardDirs 0 1 x) (horth : ⟪x, v⟫_ℝ = 0) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v v := by
  have h := hasGateauxDirDerivAt_metricProj_unitBall_of_outwardDirs hBne hBcl hBcvx hx hv
  rwa [horth, zero_smul, sub_zero] at h

/-- **Corollary 4.1(iii)(c)**: directional derivative of `P_B` at `x ∈ S` along `v ∈ x^↓`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_inwardDirs {x v : H}
    (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : x ∈ Metric.sphere (0 : H) 1) (hv : v ∈ inwardDirs 0 1 x) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v v :=
  hasGateauxDirDerivAt_metricProj_closedBall_of_inwardDirs hBne hBcl hBcvx hx hv

end ClosedBallProjection

end ClosedBalls

section OrthonormalBases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*}

/-- Parseval's identity `‖x‖^2 = ∑' i, ⟪x, e_i⟫^2` in a Hilbert basis. -/
theorem norm_sq_eq_tsum_inner_basis (b : HilbertBasis ι ℝ H) (x : H) :
    ‖x‖ ^ 2 = ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner x x]
  refine tsum_congr fun i => ?_
  rw [real_inner_comm (b i) x, sq]

/-- Inner-product expansion `⟪x, y⟫ = ∑' i, ⟪x, e_i⟫ ⟪y, e_i⟫` in a Hilbert basis. -/
theorem inner_eq_tsum_inner_basis (b : HilbertBasis ι ℝ H) (x y : H) :
    ⟪x, y⟫_ℝ = ∑' i : ι, ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ := by
  rw [← b.tsum_inner_mul_inner x y]
  refine tsum_congr fun i => ?_
  rw [real_inner_comm (b i) y]

private lemma mem_unitBall_open_iff_tsum_lt_one (b : HilbertBasis ι ℝ H) (x : H) :
    x ∈ Metric.ball (0 : H) 1 ↔ ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right, ← norm_sq_eq_tsum_inner_basis b x]
  constructor
  · intro h; nlinarith [norm_nonneg x]
  · intro h; nlinarith [norm_nonneg x]

private lemma mem_unitBall_compl_iff_one_lt_tsum (b : HilbertBasis ι ℝ H) (x : H) :
    x ∈ (Metric.closedBall (0 : H) 1)ᶜ ↔ 1 < ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2 := by
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
    ← norm_sq_eq_tsum_inner_basis b x]
  constructor
  · intro h; nlinarith [norm_nonneg x]
  · intro h; nlinarith [norm_nonneg x]

private lemma mem_unitSphere_iff_tsum_eq_one (b : HilbertBasis ι ℝ H) (x : H) :
    x ∈ Metric.sphere (0 : H) 1 ↔ ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← norm_sq_eq_tsum_inner_basis b x]
  constructor
  · intro h; rw [h, one_pow]
  · intro h; nlinarith [norm_nonneg x]

/-- **Section 5.2**: the positive cone `K = {y ∈ H : ∀ i, ⟪y, e_i⟫ ≥ 0}` associated to a
Hilbert basis `b : HilbertBasis ι ℝ H`. -/
def basisPosCone (b : HilbertBasis ι ℝ H) : Set H :=
  {y : H | ∀ i : ι, 0 ≤ ⟪y, b i⟫_ℝ}

@[simp]
lemma mem_basisPosCone_iff {b : HilbertBasis ι ℝ H} {y : H} :
    y ∈ basisPosCone b ↔ ∀ i : ι, 0 ≤ ⟪y, b i⟫_ℝ :=
  Iff.rfl

theorem zero_mem_basisPosCone (b : HilbertBasis ι ℝ H) : (0 : H) ∈ basisPosCone b := by
  simp

theorem basisPosCone_nonempty (b : HilbertBasis ι ℝ H) : (basisPosCone b).Nonempty :=
  ⟨0, zero_mem_basisPosCone b⟩

theorem isClosed_basisPosCone (b : HilbertBasis ι ℝ H) : IsClosed (basisPosCone b) := by
  have heq : basisPosCone b = ⋂ i : ι, {y : H | 0 ≤ ⟪y, b i⟫_ℝ} := by
    ext y
    simp
  rw [heq]
  refine isClosed_iInter fun i => isClosed_le continuous_const ?_
  exact continuous_id.inner continuous_const

theorem convex_basisPosCone (b : HilbertBasis ι ℝ H) : Convex ℝ (basisPosCone b) := by
  intro x hx y hy a b' ha hb hab i
  rw [inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
    starRingEnd_apply, star_trivial]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem isConeAt_basisPosCone (b : HilbertBasis ι ℝ H) : IsConeAt (0 : H) (basisPosCone b) := by
  refine ⟨zero_mem_basisPosCone b, fun z hz t ht i => ?_⟩
  rw [zero_add, sub_zero, inner_smul_left, starRingEnd_apply, star_trivial]
  exact mul_nonneg ht (hz i)

/-- **Section 5.2**: the quasi-interior `K^+ = {y ∈ K : ∀ i, ⟪y, e_i⟫ > 0}` of `basisPosCone b`. -/
def basisPosConeInt (b : HilbertBasis ι ℝ H) : Set H :=
  {y ∈ basisPosCone b | ∀ i : ι, 0 < ⟪y, b i⟫_ℝ}

lemma mem_basisPosConeInt_iff {b : HilbertBasis ι ℝ H} {y : H} :
    y ∈ basisPosConeInt b ↔ ∀ i : ι, 0 < ⟪y, b i⟫_ℝ :=
  ⟨fun h => h.2, fun h => ⟨fun i => le_of_lt (h i), h⟩⟩

/-- **Section 5.2**: the algebraic boundary `∂K = {y ∈ K : ∃ i, ⟪y, e_i⟫ = 0}` of
`basisPosCone b`. -/
def basisPosConeBoundary (b : HilbertBasis ι ℝ H) : Set H :=
  {y ∈ basisPosCone b | ∃ i : ι, ⟪y, b i⟫_ℝ = 0}

lemma mem_basisPosConeBoundary_iff {b : HilbertBasis ι ℝ H} {y : H} :
    y ∈ basisPosConeBoundary b ↔ y ∈ basisPosCone b ∧ ∃ i : ι, ⟪y, b i⟫_ℝ = 0 :=
  Iff.rfl

/-- **Section 5.2**: the dual cone `K^{⋈} = {z ∈ H : ∀ y ∈ K, ⟪z, y⟫ ≤ 0}` of
`basisPosCone b`. -/
def basisDualCone (b : HilbertBasis ι ℝ H) : Set H :=
  {z : H | ∀ y ∈ basisPosCone b, ⟪z, y⟫_ℝ ≤ 0}

private lemma basis_mem_basisPosCone (b : HilbertBasis ι ℝ H) (i : ι) :
    b i ∈ basisPosCone b := by
  classical
  intro j
  by_cases hij : i = j
  · subst hij
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    exact zero_le_one
  · rw [b.orthonormal.2 hij]

/-- Coordinate characterization of `basisDualCone b`: `z ∈ K^{⋈} ↔ ∀ i, ⟪z, e_i⟫ ≤ 0`. -/
theorem mem_basisDualCone_iff {b : HilbertBasis ι ℝ H} {z : H} :
    z ∈ basisDualCone b ↔ ∀ i : ι, ⟪z, b i⟫_ℝ ≤ 0 := by
  constructor
  · intro hz i
    exact hz (b i) (basis_mem_basisPosCone b i)
  · intro hz y hy
    rw [← b.tsum_inner_mul_inner z y]
    refine tsum_nonpos fun i => ?_
    rw [real_inner_comm y (b i)]
    exact mul_nonpos_of_nonpos_of_nonneg (hz i) (hy i)

/-- **Section 5.2**: `K^{⋈} = -K`. -/
theorem basisDualCone_eq_neg (b : HilbertBasis ι ℝ H) :
    basisDualCone b = Neg.neg '' basisPosCone b := by
  ext z
  rw [mem_basisDualCone_iff]
  constructor
  · intro hz
    refine ⟨-z, fun i => ?_, neg_neg z⟩
    rw [inner_neg_left]
    exact neg_nonneg.mpr (hz i)
  · rintro ⟨y, hy, rfl⟩ i
    rw [inner_neg_left]
    exact neg_nonpos.mpr (hy i)

theorem dualConeAt_basisPosCone (b : HilbertBasis ι ℝ H) :
    dualConeAt (0 : H) (basisPosCone b) = basisDualCone b := by
  ext z
  rw [dualConeAt_def, Set.mem_ofPred_eq, basisDualCone, Set.mem_ofPred_eq]
  refine forall₂_congr fun y _ => ?_
  rw [sub_zero, zero_sub, inner_neg_right, neg_nonneg]

theorem zero_mem_basisDualCone (b : HilbertBasis ι ℝ H) : (0 : H) ∈ basisDualCone b := by
  rw [mem_basisDualCone_iff]
  simp

theorem basisDualCone_nonempty (b : HilbertBasis ι ℝ H) : (basisDualCone b).Nonempty :=
  ⟨0, zero_mem_basisDualCone b⟩

theorem isClosed_basisDualCone (b : HilbertBasis ι ℝ H) : IsClosed (basisDualCone b) := by
  rw [basisDualCone_eq_neg]
  exact (Homeomorph.neg H).isClosedMap _ (isClosed_basisPosCone b)

theorem convex_basisDualCone (b : HilbertBasis ι ℝ H) : Convex ℝ (basisDualCone b) := by
  rw [basisDualCone_eq_neg]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b' ha hb hab
  refine ⟨a • x + b' • y, convex_basisPosCone b hx hy ha hb hab, ?_⟩
  rw [smul_neg, smul_neg, neg_add]

theorem isConeAt_basisDualCone (b : HilbertBasis ι ℝ H) : IsConeAt (0 : H) (basisDualCone b) := by
  refine ⟨zero_mem_basisDualCone b, fun z hz t ht => ?_⟩
  rw [mem_basisDualCone_iff] at hz ⊢
  intro i
  rw [zero_add, sub_zero, inner_smul_left, starRingEnd_apply, star_trivial]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hz i)

/-- **Section 5.2**: the negative quasi-interior `K^- = {y ∈ K^{⋈} : ∀ i, ⟪y, e_i⟫ < 0}`. -/
def basisDualConeInt (b : HilbertBasis ι ℝ H) : Set H :=
  {y ∈ basisDualCone b | ∀ i : ι, ⟪y, b i⟫_ℝ < 0}

lemma mem_basisDualConeInt_iff {b : HilbertBasis ι ℝ H} {y : H} :
    y ∈ basisDualConeInt b ↔ ∀ i : ι, ⟪y, b i⟫_ℝ < 0 := by
  rw [basisDualConeInt, Set.mem_ofPred_eq, mem_basisDualCone_iff]
  exact ⟨fun h => h.2, fun h => ⟨fun i => le_of_lt (h i), h⟩⟩

/-- **Lemma 5.1(i)**: when `ι` is finite, `K^+` is open. -/
theorem isOpen_basisPosConeInt [Finite ι] (b : HilbertBasis ι ℝ H) :
    IsOpen (basisPosConeInt b) := by
  have heq : basisPosConeInt b = ⋂ i : ι, {y : H | 0 < ⟪y, b i⟫_ℝ} := by
    ext y
    simp [mem_basisPosConeInt_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
  exact continuous_id.inner continuous_const

/-- **Lemma 5.1(i)**: when `ι` is finite, `K^-` is open. -/
theorem isOpen_basisDualConeInt [Finite ι] (b : HilbertBasis ι ℝ H) :
    IsOpen (basisDualConeInt b) := by
  have heq : basisDualConeInt b = ⋂ i : ι, {y : H | ⟪y, b i⟫_ℝ < 0} := by
    ext y
    simp [mem_basisDualConeInt_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  exact continuous_id.inner continuous_const

private lemma interior_basisPosCone_subset (b : HilbertBasis ι ℝ H) :
    interior (basisPosCone b) ⊆ basisPosConeInt b := by
  intro y hy
  rw [mem_basisPosConeInt_iff]
  intro i
  have hmem : basisPosCone b ∈ nhds y := mem_interior_iff_mem_nhds.mp hy
  have hlim : Tendsto (fun t : ℝ => y - t • b i) (nhds (0 : ℝ)) (nhds y) := by
    have hcont : Continuous (fun t : ℝ => y - t • b i) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa only [zero_smul, sub_zero] using hcont.tendsto 0
  have hev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Ioi 0), y - t • b i ∈ basisPosCone b :=
    (hlim.eventually hmem).filter_mono nhdsWithin_le_nhds
  have hex : ∃ t : ℝ, y - t • b i ∈ basisPosCone b ∧ t ∈ Ioi (0 : ℝ) :=
    (hev.and self_mem_nhdsWithin).exists
  rcases hex with ⟨t, hti, ht0⟩
  have ht_pos : 0 < t := ht0
  have hcoord := hti i
  rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at hcoord
  linarith

/-- **Lemma 5.1(i)**: when `ι` is finite, `interior K = K^+`. -/
theorem interior_basisPosCone_eq_of_finite [Finite ι] (b : HilbertBasis ι ℝ H) :
    interior (basisPosCone b) = basisPosConeInt b :=
  le_antisymm (interior_basisPosCone_subset b)
    (interior_maximal (fun _ h => h.1) (isOpen_basisPosConeInt b))

/-- **Lemma 5.1(i)**: when `ι` is finite, `interior K^{⋈} = K^-`. -/
theorem interior_basisDualCone_eq_of_finite [Finite ι] (b : HilbertBasis ι ℝ H) :
    interior (basisDualCone b) = basisDualConeInt b := by
  have hneg : interior (basisDualCone b) = Neg.neg '' interior (basisPosCone b) := by
    rw [basisDualCone_eq_neg]
    exact ((Homeomorph.neg H).image_interior (basisPosCone b)).symm
  rw [hneg, interior_basisPosCone_eq_of_finite b]
  ext z
  rw [mem_basisDualConeInt_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [inner_neg_left]
    exact neg_lt_zero.mpr (hy.2 i)
  · intro hz
    refine ⟨-z, ⟨fun i => ?_, fun i => ?_⟩, neg_neg z⟩
    · rw [inner_neg_left]; exact neg_nonneg.mpr (le_of_lt (hz i))
    · rw [inner_neg_left]; exact neg_pos.mpr (hz i)

/-- **Lemma 5.1(ii)**: when `ι` is infinite, `interior K = ∅`. -/
theorem interior_basisPosCone_eq_empty [Infinite ι] (b : HilbertBasis ι ℝ H) :
    interior (basisPosCone b) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have hy_int : y ∈ basisPosConeInt b := interior_basisPosCone_subset b hy
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
  rcases hy with ⟨ε, hε, hball⟩
  have hsum : Summable (fun i : ι => ⟪y, b i⟫_ℝ ^ 2) := by
    simpa [real_inner_comm, sq] using b.summable_inner_mul_inner y y
  have hcof : Tendsto (fun i : ι => ⟪y, b i⟫_ℝ ^ 2) cofinite (nhds 0) :=
    hsum.tendsto_cofinite_zero
  have hex : ∃ k : ι, ⟪y, b k⟫_ℝ ^ 2 < (ε / 2) ^ 2 :=
    (hcof.eventually (Iio_mem_nhds (sq_pos_of_pos (half_pos hε)))).exists
  rcases hex with ⟨k, hk⟩
  have hky_pos : 0 < ⟪y, b k⟫_ℝ := hy_int.2 k
  have hky_lt : ⟪y, b k⟫_ℝ < ε / 2 := by nlinarith
  set u : H := y - (⟪y, b k⟫_ℝ + ε / 2) • b k
  have hu_dist : dist u y < ε := by
    rw [dist_eq_norm]
    have hsub : u - y = -((⟪y, b k⟫_ℝ + ε / 2) • b k) := by simp [u]
    rw [hsub, norm_neg, norm_smul, b.orthonormal.1 k, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hu_mem : u ∈ basisPosCone b := hball hu_dist
  have hu_coord : ⟪u, b k⟫_ℝ = -(ε / 2) := by
    simp only [u]
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
    ring
  linarith [hu_mem k]

/-- **Lemma 5.1(ii)**: when `ι` is infinite, `interior K^{⋈} = ∅`. -/
theorem interior_basisDualCone_eq_empty [Infinite ι] (b : HilbertBasis ι ℝ H) :
    interior (basisDualCone b) = ∅ := by
  rw [basisDualCone_eq_neg, ← Homeomorph.coe_neg,
    ← (Homeomorph.neg H).image_interior (basisPosCone b),
    interior_basisPosCone_eq_empty b, Set.image_empty]

private lemma basisPosConeInt_nonempty_of_countable [Countable ι] (b : HilbertBasis ι ℝ H) :
    (basisPosConeInt b).Nonempty := by
  let e := Encodable.ofCountable ι
  let w : ι → ℝ := fun i => (1 / 2 : ℝ) ^ (e.encode i + 1)
  have hw_geom : Summable (fun n : ℕ => ((1 / 4 : ℝ)) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  have hw_sq : Summable (fun i : ι => w i ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
      (hw_geom.comp_injective e.encode_injective)
    simp only [w, Function.comp_apply]
    have : ((1 / 2 : ℝ) ^ (e.encode i + 1)) ^ 2 = ((1 / 4 : ℝ)) ^ (e.encode i + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    exact le_of_eq this
  have hmem : Memℓp w 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [Real.norm_eq_abs, sq_abs] using hw_sq
  refine ⟨b.repr.symm ⟨w, hmem⟩, ?_⟩
  rw [mem_basisPosConeInt_iff]
  intro i
  rw [real_inner_comm, ← b.repr_apply_apply, b.repr.apply_symm_apply]
  exact pow_pos (by norm_num) _

/-- **Lemma 5.1(ii)**: when `ι` is countably infinite, `K^+` is not open. -/
theorem not_isOpen_basisPosConeInt [Infinite ι] [Countable ι] (b : HilbertBasis ι ℝ H) :
    ¬ IsOpen (basisPosConeInt b) := by
  intro hopen
  obtain ⟨y, hy⟩ := basisPosConeInt_nonempty_of_countable b
  have hsub : basisPosConeInt b ⊆ basisPosCone b :=
    fun _ h i => le_of_lt (mem_basisPosConeInt_iff.mp h i)
  have hy_int : y ∈ interior (basisPosCone b) := interior_maximal hsub hopen hy
  rw [interior_basisPosCone_eq_empty b] at hy_int
  exact hy_int

/-- **Lemma 5.1(ii)**: when `ι` is countably infinite, `K^-` is not open. -/
theorem not_isOpen_basisDualConeInt [Infinite ι] [Countable ι] (b : HilbertBasis ι ℝ H) :
    ¬ IsOpen (basisDualConeInt b) := by
  intro hopen
  obtain ⟨y, hy⟩ := basisPosConeInt_nonempty_of_countable b
  have hneg_y : -y ∈ basisDualConeInt b := by
    rw [mem_basisDualConeInt_iff]
    intro i
    rw [inner_neg_left]
    exact neg_lt_zero.mpr (hy.2 i)
  have hneg_open : IsOpen (Neg.neg '' basisDualConeInt b) :=
    (Homeomorph.neg H).isOpenMap _ hopen
  have hsub : Neg.neg '' basisDualConeInt b ⊆ basisPosCone b := by
    rintro _ ⟨z, hz, rfl⟩ i
    rw [mem_basisDualConeInt_iff] at hz
    rw [inner_neg_left]
    exact neg_nonneg.mpr (le_of_lt (hz i))
  have hy_int : y ∈ interior (basisPosCone b) :=
    interior_maximal hsub hneg_open ⟨-y, hneg_y, neg_neg y⟩
  rw [interior_basisPosCone_eq_empty b] at hy_int
  exact hy_int

section ConesAndProjection

variable [CompleteSpace H]

/-- **Proposition 5.1(i)(a)**: series form of `P'_B(x)(v) = v` when `∑' i, ⟪x, e_i⟫^2 < 1`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_tsum_lt_one (b : HilbertBasis ι ℝ H)
    {x v : H} (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2 < 1) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v v :=
  hasGateauxDirDerivAt_metricProj_unitBall_of_mem_ball hBne hBcl hBcvx
    ((mem_unitBall_open_iff_tsum_lt_one b x).mpr hx)

/-- **Proposition 5.1(i)(b)**: series form of `P'_B(x)(x) = x` when `∑' i, ⟪x, e_i⟫^2 < 1`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_self_of_tsum_lt_one (b : HilbertBasis ι ℝ H)
    {x : H} (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2 < 1) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x x x :=
  hasGateauxDirDerivAt_metricProj_unitBall_of_tsum_lt_one b hBne hBcl hBcvx hx

/-- **Proposition 5.1(ii)(a)**: series form of `P'_B(x)(v)` when `∑' i, ⟪x, e_i⟫^2 > 1`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_one_lt_tsum (b : HilbertBasis ι ℝ H)
    {x v : H} (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : 1 < ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v
      ((1 / ‖x‖ ^ 3) • (‖x‖ ^ 2 • v - (∑' i : ι, ⟪x, b i⟫_ℝ * ⟪v, b i⟫_ℝ) • x)) := by
  rw [← inner_eq_tsum_inner_basis b x v]
  exact hasGateauxDirDerivAt_metricProj_unitBall_of_notMem hBne hBcl hBcvx
    ((mem_unitBall_compl_iff_one_lt_tsum b x).mpr hx)

/-- **Proposition 5.1(ii)(b)**: series form of `P'_B(x)(v) = ‖x‖⁻¹ v` when `∑' i, ⟪x, e_i⟫^2 > 1`
and `∑' i, ⟪x, e_i⟫ ⟪v, e_i⟫ = 0`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_one_lt_tsum_of_tsum_eq_zero
    (b : HilbertBasis ι ℝ H) {x v : H} (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : 1 < ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2) (horth : ∑' i : ι, ⟪x, b i⟫_ℝ * ⟪v, b i⟫_ℝ = 0) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v
      ((1 / ‖x‖) • v) :=
  hasGateauxDirDerivAt_metricProj_unitBall_of_notMem_of_inner_eq_zero hBne hBcl hBcvx
    ((mem_unitBall_compl_iff_one_lt_tsum b x).mpr hx)
    ((inner_eq_tsum_inner_basis b x v).trans horth)

/-- **Proposition 5.1(ii)(c)**: series form of `P'_B(x)(x) = 0` when `∑' i, ⟪x, e_i⟫^2 > 1`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_self_of_one_lt_tsum (b : HilbertBasis ι ℝ H)
    {x : H} (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : 1 < ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x x 0 :=
  hasGateauxDirDerivAt_metricProj_unitBall_self_of_notMem hBne hBcl hBcvx
    ((mem_unitBall_compl_iff_one_lt_tsum b x).mpr hx)

/-- **Proposition 5.1(iii)(a)**: series form of `P'_B(x)(v)` when `∑' i, ⟪x, e_i⟫^2 = 1` and
`v ∈ x^↑`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_tsum_eq_one_of_outwardDirs
    (b : HilbertBasis ι ℝ H) {x v : H} (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2 = 1) (hv : v ∈ outwardDirs 0 1 x) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v
      (v - (∑' i : ι, ⟪x, b i⟫_ℝ * ⟪v, b i⟫_ℝ) • x) := by
  rw [← inner_eq_tsum_inner_basis b x v]
  exact hasGateauxDirDerivAt_metricProj_unitBall_of_outwardDirs hBne hBcl hBcvx
    ((mem_unitSphere_iff_tsum_eq_one b x).mpr hx) hv

/-- **Proposition 5.1(iii)(b)**: series form of `P'_B(x)(v) = v` when `∑' i, ⟪x, e_i⟫^2 = 1`,
`v ∈ x^↑`, and `∑' i, ⟪x, e_i⟫ ⟪v, e_i⟫ = 0`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_tsum_eq_one_of_outwardDirs_of_tsum_eq_zero
    (b : HilbertBasis ι ℝ H) {x v : H} (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2 = 1) (hv : v ∈ outwardDirs 0 1 x)
    (horth : ∑' i : ι, ⟪x, b i⟫_ℝ * ⟪v, b i⟫_ℝ = 0) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v v :=
  hasGateauxDirDerivAt_metricProj_unitBall_of_outwardDirs_of_inner_eq_zero hBne hBcl hBcvx
    ((mem_unitSphere_iff_tsum_eq_one b x).mpr hx) hv
    ((inner_eq_tsum_inner_basis b x v).trans horth)

/-- **Proposition 5.1(iii)(c)**: series form of `P'_B(x)(v) = v` when `∑' i, ⟪x, e_i⟫^2 = 1` and
`v ∈ x^↓`. -/
theorem hasGateauxDirDerivAt_metricProj_unitBall_of_tsum_eq_one_of_inwardDirs
    (b : HilbertBasis ι ℝ H) {x v : H} (hBne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hBcl : IsClosed (Metric.closedBall (0 : H) 1))
    (hBcvx : Convex ℝ (Metric.closedBall (0 : H) 1))
    (hx : ∑' i : ι, ⟪x, b i⟫_ℝ ^ 2 = 1) (hv : v ∈ inwardDirs 0 1 x) :
    HasGateauxDirDerivAt (metricProj (Metric.closedBall (0 : H) 1) hBne hBcl hBcvx) x v v :=
  hasGateauxDirDerivAt_metricProj_unitBall_of_inwardDirs hBne hBcl hBcvx
    ((mem_unitSphere_iff_tsum_eq_one b x).mpr hx) hv

/-- **Lemma 5.2(i)**: `P_K⁻¹(0) = K^{⋈} = -K`. -/
theorem metricProj_basisPosCone_preimage_zero (b : HilbertBasis ι ℝ H)
    (hKne : (basisPosCone b).Nonempty) (hKcl : IsClosed (basisPosCone b))
    (hKcvx : Convex ℝ (basisPosCone b)) :
    metricProj (basisPosCone b) hKne hKcl hKcvx ⁻¹' {0} = basisDualCone b := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_comm (a := metricProj _ _ _ _ x)]
  rw [eq_metricProj_iff_inner_ge_zero hKne hKcl hKcvx (zero_mem_basisPosCone b)]
  simp [basisDualCone]

private lemma eq_zero_of_summable_of_nonneg_of_tsum_eq_zero {α : Type*} {f : α → ℝ}
    (hf : Summable f) (hnonneg : ∀ i, 0 ≤ f i) (hzero : ∑' i, f i = 0) (i : α) :
    f i = 0 := by
  by_contra hne
  have hpos : 0 < ∑' j, f j :=
    hf.tsum_pos hnonneg i (lt_of_le_of_ne (hnonneg i) (Ne.symm hne))
  linarith

/-- **Lemma 5.2(ii)**: fiber characterization for `y ∈ ∂K \ {0}` with `M_y = {i : ⟪y, e_i⟫ = 0}`. -/
theorem mem_metricProj_basisPosCone_preimage_iff (b : HilbertBasis ι ℝ H)
    (hKne : (basisPosCone b).Nonempty) (hKcl : IsClosed (basisPosCone b))
    (hKcvx : Convex ℝ (basisPosCone b)) {y : H} (hy : y ∈ basisPosConeBoundary b \ {0}) (x : H) :
    (x ∈ metricProj (basisPosCone b) hKne hKcl hKcvx ⁻¹' {y} ∧ x ≠ y) ↔
      (∀ i ∈ {i : ι | ⟪y, b i⟫_ℝ = 0}, ⟪x, b i⟫_ℝ ≤ 0) ∧
        (∀ i ∉ {i : ι | ⟪y, b i⟫_ℝ = 0}, ⟪x, b i⟫_ℝ = ⟪y, b i⟫_ℝ) ∧
        0 < ∑' i : {i : ι | ⟪y, b i⟫_ℝ = 0}, ⟪x, b i.1⟫_ℝ ^ 2 := by
  have hyK : y ∈ basisPosCone b := hy.1.1
  have hsum_x : Summable (fun i : ι => ⟪x, b i⟫_ℝ ^ 2) := by
    simpa [real_inner_comm, sq] using b.summable_inner_mul_inner x x
  have hsum_sub : Summable (fun i : {i : ι | ⟪y, b i⟫_ℝ = 0} => ⟪x, b i.1⟫_ℝ ^ 2) :=
    hsum_x.subtype _
  constructor
  · rintro ⟨hproj, hne⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hproj
    have hvar : ∀ z ∈ basisPosCone b, 0 ≤ ⟪x - y, y - z⟫_ℝ :=
      (eq_metricProj_iff_inner_ge_zero hKne hKcl hKcvx hyK).mp hproj.symm
    have hhalf : (1 / 2 : ℝ) • y ∈ basisPosCone b := by
      intro i
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      exact mul_nonneg (by norm_num) (hyK i)
    have htwo : (2 : ℝ) • y ∈ basisPosCone b := by
      intro i
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      exact mul_nonneg (by norm_num) (hyK i)
    have h1 : 0 ≤ ⟪x - y, y⟫_ℝ := by
      have := hvar _ hhalf
      have heq : y - (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • y := by module
      rw [heq, inner_smul_right] at this
      linarith
    have h2 : ⟪x - y, y⟫_ℝ ≤ 0 := by
      have := hvar _ htwo
      have heq : y - (2 : ℝ) • y = -y := by module
      rw [heq, inner_neg_right] at this
      linarith
    have horth : ⟪x - y, y⟫_ℝ = 0 := le_antisymm h2 h1
    have hxy_inner : ⟪x, y⟫_ℝ = ⟪y, y⟫_ℝ := by
      rw [inner_sub_left] at horth
      linarith
    have hcoord_le : ∀ i : ι, ⟪x, b i⟫_ℝ ≤ ⟪y, b i⟫_ℝ := by
      intro i
      have := hvar (b i) (basis_mem_basisPosCone b i)
      rw [inner_sub_right, horth, zero_sub, neg_nonneg, inner_sub_left] at this
      linarith
    have hM : ∀ i ∈ {i : ι | ⟪y, b i⟫_ℝ = 0}, ⟪x, b i⟫_ℝ ≤ 0 := by
      intro i hi
      simp only [Set.mem_ofPred_eq] at hi
      linarith [hcoord_le i]
    have hsum_xy : Summable (fun i : ι => ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ) := by
      simpa [real_inner_comm] using b.summable_inner_mul_inner x y
    have hsum_yy : Summable (fun i : ι => ⟪y, b i⟫_ℝ * ⟪y, b i⟫_ℝ) := by
      simpa [real_inner_comm] using b.summable_inner_mul_inner y y
    have hterm_le : ∀ i : ι, ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ ≤ ⟪y, b i⟫_ℝ * ⟪y, b i⟫_ℝ := fun i =>
      mul_le_mul_of_nonneg_right (hcoord_le i) (hyK i)
    have htsum_eq : (∑' i : ι, ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ) =
        ∑' i : ι, ⟪y, b i⟫_ℝ * ⟪y, b i⟫_ℝ := by
      rw [← inner_eq_tsum_inner_basis b x y, ← inner_eq_tsum_inner_basis b y y, hxy_inner]
    have hterm_eq : ∀ i : ι, ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ = ⟪y, b i⟫_ℝ * ⟪y, b i⟫_ℝ := by
      have hdiff_sum : Summable (fun i : ι =>
          ⟪y, b i⟫_ℝ * ⟪y, b i⟫_ℝ - ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ) := hsum_yy.sub hsum_xy
      have hdiff_zero : (∑' i : ι, (⟪y, b i⟫_ℝ * ⟪y, b i⟫_ℝ - ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ)) = 0 := by
        rw [hsum_yy.tsum_sub hsum_xy, sub_eq_zero.mpr htsum_eq.symm]
      intro i
      have h0 := eq_zero_of_summable_of_nonneg_of_tsum_eq_zero hdiff_sum
        (fun j => sub_nonneg.mpr (hterm_le j)) hdiff_zero i
      linarith
    have hnotM : ∀ i ∉ {i : ι | ⟪y, b i⟫_ℝ = 0}, ⟪x, b i⟫_ℝ = ⟪y, b i⟫_ℝ := by
      intro i hi
      simp only [Set.mem_ofPred_eq] at hi
      exact mul_right_cancel₀ hi (hterm_eq i)
    refine ⟨hM, hnotM, ?_⟩
    rcases lt_or_eq_of_le (tsum_nonneg (fun _ => sq_nonneg _) :
        0 ≤ ∑' i : {i : ι | ⟪y, b i⟫_ℝ = 0}, ⟪x, b i.1⟫_ℝ ^ 2) with hpos | heq0
    · exact hpos
    · exfalso
      apply hne
      apply b.repr.injective
      ext i
      rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm x (b i),
        real_inner_comm y (b i)]
      by_cases hi : ⟪y, b i⟫_ℝ = 0
      · have h0 := eq_zero_of_summable_of_nonneg_of_tsum_eq_zero hsum_sub
          (fun _ => sq_nonneg _) heq0.symm ⟨i, hi⟩
        rw [sq_eq_zero_iff.mp h0, hi]
      · exact hnotM i hi
  · rintro ⟨hM, hnotM, hpos⟩
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_preimage, Set.mem_singleton_iff]
      symm
      rw [eq_metricProj_iff_inner_ge_zero hKne hKcl hKcvx hyK]
      intro z hz
      rw [inner_eq_tsum_inner_basis b (x - y) (y - z)]
      refine tsum_nonneg fun i => ?_
      rw [inner_sub_left, inner_sub_left]
      by_cases hi : ⟪y, b i⟫_ℝ = 0
      · have hxi : ⟪x, b i⟫_ℝ ≤ 0 := hM i hi
        rw [hi, sub_zero, zero_sub]
        exact mul_nonneg_of_nonpos_of_nonpos hxi (neg_nonpos.mpr (hz i))
      · rw [hnotM i hi, sub_self, zero_mul]
    · intro hxy
      have heq0 : (∑' i : {i : ι | ⟪y, b i⟫_ℝ = 0}, ⟪x, b i.1⟫_ℝ ^ 2) = 0 := by
        convert tsum_zero with i
        rw [hxy, i.2, sq, mul_zero]
      linarith

/-- **Lemma 5.2(iii)**: for `y ∈ K^+`, `P_K⁻¹(y) = {y}`. -/
theorem metricProj_basisPosCone_preimage_of_mem_int (b : HilbertBasis ι ℝ H)
    (hKne : (basisPosCone b).Nonempty) (hKcl : IsClosed (basisPosCone b))
    (hKcvx : Convex ℝ (basisPosCone b)) {y : H} (hy : y ∈ basisPosConeInt b) :
    metricProj (basisPosCone b) hKne hKcl hKcvx ⁻¹' {y} = {y} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro hproj
    have hvar : ∀ z ∈ basisPosCone b, 0 ≤ ⟪x - y, y - z⟫_ℝ :=
      (eq_metricProj_iff_inner_ge_zero hKne hKcl hKcvx hy.1).mp hproj.symm
    have h1 : 0 ≤ ⟪x - y, y⟫_ℝ := by
      have := hvar ((1 / 2 : ℝ) • y) (by
        intro i; rw [inner_smul_left, starRingEnd_apply, star_trivial]
        exact mul_nonneg (by norm_num) (hy.1 i))
      have heq : y - (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • y := by module
      rw [heq, inner_smul_right] at this
      linarith
    have h2 : ⟪x - y, y⟫_ℝ ≤ 0 := by
      have := hvar ((2 : ℝ) • y) (by
        intro i; rw [inner_smul_left, starRingEnd_apply, star_trivial]
        exact mul_nonneg (by norm_num) (hy.1 i))
      have heq : y - (2 : ℝ) • y = -y := by module
      rw [heq, inner_neg_right] at this
      linarith
    have horth : ⟪x - y, y⟫_ℝ = 0 := le_antisymm h2 h1
    have hxy_inner : ⟪x, y⟫_ℝ = ⟪y, y⟫_ℝ := by
      rw [inner_sub_left] at horth
      linarith
    have hcoord_le : ∀ i : ι, ⟪x, b i⟫_ℝ ≤ ⟪y, b i⟫_ℝ := by
      intro i
      have := hvar (b i) (basis_mem_basisPosCone b i)
      rw [inner_sub_right, horth, zero_sub, neg_nonneg, inner_sub_left] at this
      linarith
    have hterm_le : ∀ i : ι, ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ ≤ ⟪y, b i⟫_ℝ * ⟪y, b i⟫_ℝ := fun i =>
      mul_le_mul_of_nonneg_right (hcoord_le i) (hy.1 i)
    have hsum_xy : Summable (fun i : ι => ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ) := by
      simpa [real_inner_comm] using b.summable_inner_mul_inner x y
    have hsum_yy : Summable (fun i : ι => ⟪y, b i⟫_ℝ * ⟪y, b i⟫_ℝ) := by
      simpa [real_inner_comm] using b.summable_inner_mul_inner y y
    have hdiff_sum : Summable (fun i : ι =>
        ⟪y, b i⟫_ℝ * ⟪y, b i⟫_ℝ - ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ) := hsum_yy.sub hsum_xy
    have hdiff_zero : (∑' i : ι, (⟪y, b i⟫_ℝ * ⟪y, b i⟫_ℝ - ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ)) = 0 := by
      rw [hsum_yy.tsum_sub hsum_xy, ← inner_eq_tsum_inner_basis b x y,
        ← inner_eq_tsum_inner_basis b y y, hxy_inner, sub_self]
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm x (b i),
      real_inner_comm y (b i)]
    have h0 := eq_zero_of_summable_of_nonneg_of_tsum_eq_zero hdiff_sum
      (fun j => sub_nonneg.mpr (hterm_le j)) hdiff_zero i
    have hmul_eq : ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ = ⟪y, b i⟫_ℝ * ⟪y, b i⟫_ℝ := by linarith
    exact mul_right_cancel₀ (ne_of_gt (hy.2 i)) hmul_eq
  · rintro rfl
    exact metricProj_of_mem hKne hKcl hKcvx hy.1

private noncomputable def basisPosPart (b : HilbertBasis ι ℝ H) (x : H) : H :=
  b.repr.symm ⟨fun i : ι => max 0 (b.repr x i), by
    change Memℓp (fun i : ι => max 0 (b.repr x i)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hsum : Summable (fun i : ι => ‖b.repr x i‖ ^ (2 : ℝ)) :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (b.repr x).property
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) hsum
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rcases le_total 0 (b.repr x i) with hle | hge
    · rw [max_eq_right hle]
    · rw [max_eq_left hge, sq, zero_mul]
      exact sq_nonneg _⟩

omit [CompleteSpace H] in
private lemma inner_basisPosPart (b : HilbertBasis ι ℝ H) (x : H) (i : ι) :
    ⟪basisPosPart b x, b i⟫_ℝ = max 0 ⟪x, b i⟫_ℝ := by
  rw [real_inner_comm, ← b.repr_apply_apply, basisPosPart, b.repr.apply_symm_apply]
  simp [b.repr_apply_apply, real_inner_comm]

private lemma metricProj_basisPosCone_eq_basisPosPart (b : HilbertBasis ι ℝ H)
    (hKne : (basisPosCone b).Nonempty) (hKcl : IsClosed (basisPosCone b))
    (hKcvx : Convex ℝ (basisPosCone b)) (x : H) :
    metricProj (basisPosCone b) hKne hKcl hKcvx x = basisPosPart b x := by
  symm
  have hmem : basisPosPart b x ∈ basisPosCone b := by
    intro i
    rw [inner_basisPosPart]
    exact le_max_left 0 _
  rw [eq_metricProj_iff_inner_ge_zero hKne hKcl hKcvx hmem]
  intro z hz
  rw [inner_eq_tsum_inner_basis b (x - basisPosPart b x) (basisPosPart b x - z)]
  refine tsum_nonneg fun i => ?_
  rw [inner_sub_left, inner_sub_left, inner_basisPosPart]
  rcases le_total ⟪x, b i⟫_ℝ 0 with hle | hge
  · rw [max_eq_left hle, sub_zero, zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos hle (neg_nonpos.mpr (hz i))
  · rw [max_eq_right hge, sub_self, zero_mul]

/-- **Corollary 5.1(ii)**: for `x ∈ H \ (K ∪ K^{⋈})`, the `i`-th coordinate of `P_K(x)` is
`max 0 ⟪x, e_i⟫`. -/
theorem inner_metricProj_basisPosCone_eq_max (b : HilbertBasis ι ℝ H)
    (hKne : (basisPosCone b).Nonempty) (hKcl : IsClosed (basisPosCone b))
    (hKcvx : Convex ℝ (basisPosCone b)) {x : H} (_hx : x ∈ (basisPosCone b ∪ basisDualCone b)ᶜ)
    (i : ι) :
    ⟪metricProj (basisPosCone b) hKne hKcl hKcvx x, b i⟫_ℝ = max 0 ⟪x, b i⟫_ℝ := by
  rw [metricProj_basisPosCone_eq_basisPosPart, inner_basisPosPart]

/-- **Corollary 5.1(i)**: for `x ∈ H \ (K ∪ K^{⋈})`, `P_K(x) ∈ ∂K \ {0}`. -/
theorem metricProj_basisPosCone_mem_boundary (b : HilbertBasis ι ℝ H)
    (hKne : (basisPosCone b).Nonempty) (hKcl : IsClosed (basisPosCone b))
    (hKcvx : Convex ℝ (basisPosCone b)) {x : H} (hx : x ∈ (basisPosCone b ∪ basisDualCone b)ᶜ) :
    metricProj (basisPosCone b) hKne hKcl hKcvx x ∈ basisPosConeBoundary b \ {0} := by
  have hx' := hx
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hx'
  have hnotK : ∃ i₀ : ι, ⟪x, b i₀⟫_ℝ < 0 := by
    by_contra! hall
    exact hx'.1 hall
  have hnotDual : ∃ j₀ : ι, 0 < ⟪x, b j₀⟫_ℝ := by
    by_contra! hall
    exact hx'.2 ((mem_basisDualCone_iff).mpr hall)
  rcases hnotK with ⟨i₀, hi₀⟩
  rcases hnotDual with ⟨j₀, hj₀⟩
  refine ⟨⟨metricProj_mem hKne hKcl hKcvx x, i₀, ?_⟩, ?_⟩
  · rw [metricProj_basisPosCone_eq_basisPosPart, inner_basisPosPart, max_eq_left (le_of_lt hi₀)]
  · intro h0
    have hcoord := inner_metricProj_basisPosCone_eq_max b hKne hKcl hKcvx hx j₀
    rw [h0, inner_zero_left, max_eq_right (le_of_lt hj₀)] at hcoord
    linarith

/-- **Theorem 5.1(i)**: for `x ∈ K` and `v ∈ K` with `v ≠ 0`, `P'_K(x, v) = v`. -/
theorem hasGateauxDirDerivAt_metricProj_basisPosCone_of_mem (b : HilbertBasis ι ℝ H)
    (hKne : (basisPosCone b).Nonempty) (hKcl : IsClosed (basisPosCone b))
    (hKcvx : Convex ℝ (basisPosCone b)) {x v : H} (hx : x ∈ basisPosCone b)
    (hv : v ∈ basisPosCone b) :
    HasGateauxDirDerivAt (metricProj (basisPosCone b) hKne hKcl hKcvx) x v v := by
  apply hasGateauxDirDerivAt_of_eventually_id (metricProj_of_mem hKne hKcl hKcvx hx)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hmem : x + t • v ∈ basisPosCone b := by
    intro i
    rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    exact add_nonneg (hx i) (mul_nonneg (le_of_lt ht) (hv i))
  exact metricProj_of_mem hKne hKcl hKcvx hmem

/-- **Theorem 5.1(ii)**: for `x ∈ K^{⋈}` and `v ∈ K^{⋈}` with `v ≠ 0`, `P'_K(x, v) = 0`. -/
theorem hasGateauxDirDerivAt_metricProj_basisPosCone_of_mem_dual (b : HilbertBasis ι ℝ H)
    (hKne : (basisPosCone b).Nonempty) (hKcl : IsClosed (basisPosCone b))
    (hKcvx : Convex ℝ (basisPosCone b)) {x v : H} (hx : x ∈ basisDualCone b)
    (hv : v ∈ basisDualCone b) :
    HasGateauxDirDerivAt (metricProj (basisPosCone b) hKne hKcl hKcvx) x v 0 := by
  have hx0 : metricProj (basisPosCone b) hKne hKcl hKcvx x = 0 := by
    have : x ∈ metricProj (basisPosCone b) hKne hKcl hKcvx ⁻¹' {0} := by
      rwa [metricProj_basisPosCone_preimage_zero b hKne hKcl hKcvx]
    simpa using this
  apply hasGateauxDirDerivAt_of_eventually_const
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hmem : x + t • v ∈ basisDualCone b := by
    rw [mem_basisDualCone_iff] at hx hv ⊢
    intro i
    rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    exact add_nonpos (hx i) (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (hv i))
  have hproj : metricProj (basisPosCone b) hKne hKcl hKcvx (x + t • v) = 0 := by
    have : x + t • v ∈ metricProj (basisPosCone b) hKne hKcl hKcvx ⁻¹' {0} := by
      rwa [metricProj_basisPosCone_preimage_zero b hKne hKcl hKcvx]
    simpa using this
  rw [hproj, hx0]

/-- **Theorem 5.1(iii)** (derivative formula): for `x ∈ K^+` and `v ≠ 0`, `P'_K(x)(v) = v`. -/
theorem hasGateauxDirDerivAt_metricProj_basisPosCone_of_mem_int (b : HilbertBasis ι ℝ H)
    (hKne : (basisPosCone b).Nonempty) (hKcl : IsClosed (basisPosCone b))
    (hKcvx : Convex ℝ (basisPosCone b)) {x v : H} (hx : x ∈ basisPosConeInt b) :
    HasGateauxDirDerivAt (metricProj (basisPosCone b) hKne hKcl hKcvx) x v v := by
  rw [HasGateauxDirDerivAt_def, tendsto_iff_norm_sub_tendsto_zero]
  have hx0 : metricProj (basisPosCone b) hKne hKcl hKcvx x = x :=
    metricProj_of_mem hKne hKcl hKcvx hx.1
  let d : ℝ → ι → ℝ := fun t i =>
    max 0 (-(⟪x, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ))
  have hnorm_sq : ∀ t ∈ Ioi (0 : ℝ),
      ‖t⁻¹ • (metricProj (basisPosCone b) hKne hKcl hKcvx (x + t • v) -
        metricProj (basisPosCone b) hKne hKcl hKcvx x) - v‖ ^ 2 =
        ∑' i : ι, (t⁻¹ * d t i) ^ 2 := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hvec : t⁻¹ • (metricProj (basisPosCone b) hKne hKcl hKcvx (x + t • v) -
        metricProj (basisPosCone b) hKne hKcl hKcvx x) - v =
        t⁻¹ • (basisPosPart b (x + t • v) - (x + t • v)) := by
      rw [hx0, metricProj_basisPosCone_eq_basisPosPart, smul_sub (t⁻¹), sub_sub,
        smul_sub (t⁻¹), smul_add (t⁻¹), inv_smul_smul₀ ht_ne]
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht)), mul_pow,
      norm_sq_eq_tsum_inner_basis b, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [inner_sub_left, inner_basisPosPart, inner_add_left, inner_smul_left,
      starRingEnd_apply, star_trivial, ← mul_pow]
    congr 2
    dsimp only [d]
    rcases le_total (⟪x, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ) 0 with hle | hge
    · rw [max_eq_left hle, max_eq_right (neg_nonneg.mpr hle), zero_sub]
    · rw [max_eq_right hge, max_eq_left (neg_nonpos.mpr hge), sub_self]
  have hsum_v : Summable (fun i : ι => ⟪v, b i⟫_ℝ ^ 2) := by
    simpa [real_inner_comm, sq] using b.summable_inner_mul_inner v v
  have hbound : ∀ t ∈ Ioi (0 : ℝ), ∀ i : ι, ‖(t⁻¹ * d t i) ^ 2‖ ≤ ⟪v, b i⟫_ℝ ^ 2 := by
    intro t ht i
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hxi : 0 < ⟪x, b i⟫_ℝ := hx.2 i
    dsimp only [d]
    rcases le_total (⟪x, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ) 0 with hle | hge
    · rw [max_eq_right (neg_nonneg.mpr hle)]
      have h0 : 0 ≤ -(⟪x, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ) := neg_nonneg.mpr hle
      have hle_tv : -(⟪x, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ) ≤ t * |⟪v, b i⟫_ℝ| := by
        have : -⟪v, b i⟫_ℝ ≤ |⟪v, b i⟫_ℝ| := neg_le_abs _
        nlinarith [le_of_lt ht]
      have hprod_nonneg : 0 ≤ t⁻¹ * -(⟪x, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ) :=
        mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) h0
      have hprod_le : t⁻¹ * -(⟪x, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ) ≤ |⟪v, b i⟫_ℝ| := by
        calc t⁻¹ * -(⟪x, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ)
            ≤ t⁻¹ * (t * |⟪v, b i⟫_ℝ|) :=
              mul_le_mul_of_nonneg_left hle_tv (inv_nonneg.mpr (le_of_lt ht))
          _ = |⟪v, b i⟫_ℝ| := inv_mul_cancel_left₀ (ne_of_gt ht) _
      calc (t⁻¹ * -(⟪x, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ)) ^ 2
          ≤ |⟪v, b i⟫_ℝ| ^ 2 := by nlinarith
        _ = ⟪v, b i⟫_ℝ ^ 2 := sq_abs _
    · rw [max_eq_left (neg_nonpos.mpr hge), mul_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  have hpt : ∀ i : ι, Tendsto (fun t : ℝ => (t⁻¹ * d t i) ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    intro i
    refine tendsto_const_nhds.congr' ?_
    have hcont : ContinuousAt (fun t : ℝ => ⟪x, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ) 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    have hev : ∀ᶠ t : ℝ in nhds 0, 0 < ⟪x, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ :=
      hcont.preimage_mem_nhds (Ioi_mem_nhds (by simpa using hx.2 i))
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with t ht
    dsimp only [d]
    rw [max_eq_left (neg_nonpos.mpr (le_of_lt ht)), mul_zero, zero_pow two_ne_zero]
  have hdct : Tendsto (fun t : ℝ => ∑' i : ι, (t⁻¹ * d t i) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa [tsum_zero] using tendsto_tsum_of_dominated_convergence hsum_v hpt
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hbound t ht)
  have hsq_tendsto : Tendsto (fun t : ℝ =>
      ‖t⁻¹ • (metricProj (basisPosCone b) hKne hKcl hKcvx (x + t • v) -
        metricProj (basisPosCone b) hKne hKcl hKcvx x) - v‖ ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    hdct.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hnorm_sq t ht).symm)
  have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr (fun t => Real.sqrt_sq (norm_nonneg _))

/-- **Theorem 5.1(iii)**: `P_K` is Gateaux directionally differentiable on `K^+`. -/
theorem isGateauxDirDifferentiableOn_metricProj_basisPosConeInt (b : HilbertBasis ι ℝ H)
    (hKne : (basisPosCone b).Nonempty) (hKcl : IsClosed (basisPosCone b))
    (hKcvx : Convex ℝ (basisPosCone b)) :
    IsGateauxDirDifferentiableOn (metricProj (basisPosCone b) hKne hKcl hKcvx)
      (basisPosConeInt b) :=
  fun _ hx v _ => ⟨v, hasGateauxDirDerivAt_metricProj_basisPosCone_of_mem_int b hKne hKcl hKcvx hx⟩

end ConesAndProjection

end OrthonormalBases

end Papers.arxiv_2310_16254
