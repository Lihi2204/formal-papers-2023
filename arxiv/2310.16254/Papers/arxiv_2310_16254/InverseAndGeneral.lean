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

public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Papers.arxiv_2310_16254.Defs
public import TauCeti.Analysis.Convex.Uniform.Modulus

/-!
# Inverse Images and General Directional Derivatives of the Metric Projection

Formalization of Sections 1 (`(1.1)`–`(1.3)`), 2 (`Lemma 2.1` through `Corollary 2.1`), and 3
(`Proposition 3.1` through `Proposition 3.3`) of Jinlu Li, Li Cheng, Lishan Liu, and Linsen Xie,
*Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
Hilbertian Bochner Spaces* (`arXiv:2310.16254`), proved under standard Lean axioms:

* `Papers.«arxiv-2310.16254».modulusOfConvexity_hilbert`, `modulusOfSmoothness_hilbert`,
  `tendsto_norm_dirDeriv_sphere`: moduli of convexity and smoothness (`(1.1)`–`(1.2)`) and
  directional derivative of the Hilbert norm (`(1.3)`).
-/

public section

namespace Papers.arxiv_2310_16254

open Filter Set Topology Metric
open scoped InnerProductSpace

section Section1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Section 1 (`(1.3)`)**: Gateaux directional differentiability of the Hilbert norm on the
unit sphere `Metric.sphere (0 : H) 1`: for `x, v ∈ Metric.sphere (0 : H) 1`,
`lim_{t ↓ 0} (‖x + t • v‖ - ‖x‖) / t = ⟪x, v⟫_ℝ`. -/
theorem tendsto_norm_dirDeriv_sphere {x v : H}
    (hx : x ∈ Metric.sphere (0 : H) 1) (hv : v ∈ Metric.sphere (0 : H) 1) :
    Tendsto (fun t : ℝ => (‖x + t • v‖ - ‖x‖) / t) (nhdsWithin 0 (Ioi 0)) (nhds ⟪x, v⟫_ℝ) := by
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have hnum : Tendsto (fun t : ℝ => 2 * ⟪x, v⟫_ℝ + t * ‖v‖ ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (2 * ⟪x, v⟫_ℝ)) := by
    have h1 : Tendsto (fun t : ℝ => 2 * ⟪x, v⟫_ℝ + t * ‖v‖ ^ 2)
        (nhds (0 : ℝ)) (nhds (2 * ⟪x, v⟫_ℝ + 0 * ‖v‖ ^ 2)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    rw [zero_mul, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun t : ℝ => ‖x + t • v‖ + ‖x‖)
      (nhdsWithin 0 (Ioi 0)) (nhds 2) := by
    have hcont : Continuous fun t : ℝ => ‖x + t • v‖ + ‖x‖ :=
      (continuous_const.add (continuous_id.smul continuous_const)).norm.add continuous_const
    have h0 := hcont.tendsto 0
    have hval : ‖x + (0 : ℝ) • v‖ + ‖x‖ = 2 := by simp [hx1, one_add_one_eq_two]
    rw [hval] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun t : ℝ => (2 * ⟪x, v⟫_ℝ + t * ‖v‖ ^ 2) / (‖x + t • v‖ + ‖x‖))
      (nhdsWithin 0 (Ioi 0)) (nhds ((2 * ⟪x, v⟫_ℝ) / 2)) :=
    hnum.div hden two_ne_zero
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have ht : t ≠ 0 := ne_of_gt ht0
  have hpos : 0 < ‖x + t • v‖ + ‖x‖ := by linarith [norm_nonneg (x + t • v)]
  have hne : ‖x + t • v‖ + ‖x‖ ≠ 0 := ne_of_gt hpos
  have hsq : ‖x + t • v‖ ^ 2 - ‖x‖ ^ 2 = t * (2 * ⟪x, v⟫_ℝ + t * ‖v‖ ^ 2) := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
    ring
  calc (2 * ⟪x, v⟫_ℝ + t * ‖v‖ ^ 2) / (‖x + t • v‖ + ‖x‖)
      = (t * (2 * ⟪x, v⟫_ℝ + t * ‖v‖ ^ 2)) / (t * (‖x + t • v‖ + ‖x‖)) := by
          rw [mul_div_mul_left _ _ ht]
    _ = (‖x + t • v‖ ^ 2 - ‖x‖ ^ 2) / (t * (‖x + t • v‖ + ‖x‖)) := by rw [hsq]
    _ = ((‖x + t • v‖ - ‖x‖) * (‖x + t • v‖ + ‖x‖)) / (t * (‖x + t • v‖ + ‖x‖)) := by
          ring_nf
    _ = (‖x + t • v‖ - ‖x‖) / t := by
          rw [mul_div_mul_right _ _ hne]

/-- **Section 1.1 (`(1.1)`)**: In a real Hilbert space `H` containing two orthogonal unit vectors
(i.e. `dim H ≥ 2`), the modulus of convexity `δ_H(ε)` on `0 ≤ ε ≤ 2` equals
`1 - √(1 - ε ^ 2 / 4)`. -/
theorem modulusOfConvexity_hilbert {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hortho : ⟪u, v⟫_ℝ = 0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) :
    TauCeti.modulusOfConvexity H ε = 1 - Real.sqrt (1 - ε ^ 2 / 4) := by
  have h1_nonneg : 0 ≤ 1 - ε ^ 2 / 4 := by nlinarith
  have hsqrt_le : Real.sqrt (1 - ε ^ 2 / 4) ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]
    nlinarith
  apply le_antisymm
  · set a : ℝ := ε / 2
    set b : ℝ := Real.sqrt (1 - ε ^ 2 / 4)
    have hab : a ^ 2 + b ^ 2 = 1 := by
      rw [Real.sq_sqrt h1_nonneg]
      dsimp [a]
      ring
    set x : H := b • u + a • v
    set y : H := b • u - a • v
    have hbu_av : ⟪b • u, a • v⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_smul_right]
      simp [hortho]
    have hbu_neg_av : ⟪b • u, -(a • v)⟫_ℝ = 0 := by
      rw [inner_neg_right, hbu_av, neg_zero]
    have hx_sq : ‖x‖ ^ 2 = 1 := by
      dsimp [x]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hbu_av,
        norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (by positivity : 0 ≤ a), hu, hv]
      nlinarith
    have hy_sq : ‖y‖ ^ 2 = 1 := by
      dsimp [y]
      rw [sub_eq_add_neg, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hbu_neg_av,
        norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (by positivity : 0 ≤ a), hu, hv]
      nlinarith
    have hx1 : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
    have hy1 : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
    have hsub : x - y = ε • v := by
      dsimp [x, y, a]
      module
    have hdist : ε ≤ ‖x - y‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hε0, hv, mul_one]
    have hadd : x + y = (2 * b) • u := by
      dsimp [x, y]
      module
    have hmid : ‖x + y‖ / 2 = b := by
      rw [hadd, norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)),
        hu, mul_one]
      ring
    calc TauCeti.modulusOfConvexity H ε ≤ 1 - ‖x + y‖ / 2 :=
          TauCeti.modulusOfConvexity_le H hx1 hy1 hdist
      _ = 1 - Real.sqrt (1 - ε ^ 2 / 4) := by rw [hmid]
  · rw [TauCeti.le_modulusOfConvexity_iff]
    refine ⟨by linarith [Real.sqrt_nonneg (1 - ε ^ 2 / 4)], fun x y hx hy hxy => ?_⟩
    have hpar := parallelogram_law_with_norm ℝ x y
    have hxy_sq : ε ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
    have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hy_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have hsum_sq : (‖x + y‖ / 2) ^ 2 ≤ 1 - ε ^ 2 / 4 := by nlinarith
    have hsum_le : ‖x + y‖ / 2 ≤ Real.sqrt (1 - ε ^ 2 / 4) :=
      Real.le_sqrt_of_sq_le hsum_sq
    linarith

/-- **Section 1.1 (`(1.2)`)**: In a real Hilbert space `H` containing two orthogonal unit vectors
(i.e. `dim H ≥ 2`), the modulus of smoothness `ρ_H(t)` equals `√(1 + t ^ 2) - 1`. -/
theorem modulusOfSmoothness_hilbert {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hortho : ⟪u, v⟫_ℝ = 0) (t : ℝ) :
    NormedSpace.modulusOfSmoothness H t = Real.sqrt (1 + t ^ 2) - 1 :=
  InnerProductSpace.modulusOfSmoothness_eq_of_ortho hu hv hortho t

end Section1

section Section2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lemma 2.1(i)**: `H = ⋃_{y ∈ C} P_C⁻¹(y)`. -/
theorem iUnion_metricProj_preimage {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) :
    (⋃ y ∈ C, metricProj C hCne hCcl hCcvx ⁻¹' {y}) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
  exact ⟨metricProj C hCne hCcl hCcvx x, metricProj_mem hCne hCcl hCcvx x, rfl⟩

/-- **Lemma 2.1(ii)** (closedness): for every `y ∈ C`, `P_C⁻¹(y)` is closed. -/
theorem isClosed_metricProj_preimage {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (y : H) :
    IsClosed (metricProj C hCne hCcl hCcvx ⁻¹' {y}) :=
  isClosed_singleton.preimage (continuous_metricProj hCne hCcl hCcvx)

/-- **Lemma 2.1(ii)** (convexity): for every `y ∈ C`, `P_C⁻¹(y)` is convex. -/
theorem convex_metricProj_preimage {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {y : H} (hy : y ∈ C) :
    Convex ℝ (metricProj C hCne hCcl hCcvx ⁻¹' {y}) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  simp only [mem_preimage, mem_singleton_iff] at hx₁ hx₂ ⊢
  symm
  rw [eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx hy]
  intro z hz
  have hx₁' : 0 ≤ ⟪x₁ - y, y - z⟫_ℝ :=
    (eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx hy).mp hx₁.symm z hz
  have hx₂' : 0 ≤ ⟪x₂ - y, y - z⟫_ℝ :=
    (eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx hy).mp hx₂.symm z hz
  have hsplit : (a • x₁ + b • x₂) - y = a • (x₁ - y) + b • (x₂ - y) := by
    calc (a • x₁ + b • x₂) - y = (a • x₁ + b • x₂) - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsplit, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  exact add_nonneg (mul_nonneg ha hx₁') (mul_nonneg hb hx₂')

/-- **Lemma 2.1(ii)** (cone property): for every `y ∈ C`, `P_C⁻¹(y)` is a cone with vertex `y`. -/
theorem isConeAt_metricProj_preimage {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {y : H} (hy : y ∈ C) :
    IsConeAt y (metricProj C hCne hCcl hCcvx ⁻¹' {y}) := by
  refine ⟨?_, ?_⟩
  · simp only [mem_preimage, mem_singleton_iff]
    exact metricProj_of_mem hCne hCcl hCcvx hy
  · intro x hx t ht
    simp only [mem_preimage, mem_singleton_iff] at hx ⊢
    symm
    rw [eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx hy]
    intro z hz
    have hx' : 0 ≤ ⟪x - y, y - z⟫_ℝ :=
      (eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx hy).mp hx.symm z hz
    have hsplit : (y + t • (x - y)) - y = t • (x - y) := add_sub_cancel_left y _
    rw [hsplit, inner_smul_left]
    simp only [conj_trivial]
    exact mul_nonneg ht hx'

/-- **Lemma 2.1(ii)**: for every `y ∈ C`, `P_C⁻¹(y)` is closed, convex, and a cone with
vertex `y`. -/
theorem lemma_2_1_ii {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {y : H} (hy : y ∈ C) :
    IsClosed (metricProj C hCne hCcl hCcvx ⁻¹' {y}) ∧
      Convex ℝ (metricProj C hCne hCcl hCcvx ⁻¹' {y}) ∧
      IsConeAt y (metricProj C hCne hCcl hCcvx ⁻¹' {y}) :=
  ⟨isClosed_metricProj_preimage hCne hCcl hCcvx y,
   convex_metricProj_preimage hCne hCcl hCcvx hy,
   isConeAt_metricProj_preimage hCne hCcl hCcvx hy⟩

private theorem mem_internalPoints_def {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {y : H} :
    y ∈ internalPoints C hCne hCcl hCcvx ↔
      y ∈ C ∧ metricProj C hCne hCcl hCcvx ⁻¹' {y} = {y} :=
  Iff.rfl

private theorem mem_cuticlePoints_def {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {y : H} :
    y ∈ cuticlePoints C hCne hCcl hCcvx ↔
      y ∈ C ∧ metricProj C hCne hCcl hCcvx ⁻¹' {y} ≠ {y} :=
  Iff.rfl

/-- **Definition 2.1**: `𝕀(C)` and `ℂ(C)` are disjoint. -/
theorem disjoint_internalPoints_cuticlePoints {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) :
    Disjoint (internalPoints C hCne hCcl hCcvx) (cuticlePoints C hCne hCcl hCcvx) :=
  Set.disjoint_left.mpr fun _ hy1 hy2 => hy2.2 hy1.2

/-- **Definition 2.1**: `𝕀(C) ∪ ℂ(C) = C`. -/
theorem internalPoints_union_cuticlePoints {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) :
    internalPoints C hCne hCcl hCcvx ∪ cuticlePoints C hCne hCcl hCcvx = C := by
  ext y
  rw [mem_union, mem_internalPoints_def, mem_cuticlePoints_def]
  tauto

/-- **Definition 2.1(a)**: for `y ∈ C`, `y ∈ 𝕀(C)` iff `y = P_C(u + y) → u = 0` for all `u : H`. -/
theorem mem_internalPoints_iff {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {y : H} (hy : y ∈ C) :
    y ∈ internalPoints C hCne hCcl hCcvx ↔
      ∀ u : H, y = metricProj C hCne hCcl hCcvx (u + y) → u = 0 := by
  refine ⟨fun hy_int u hu => ?_, fun h => ⟨hy, ?_⟩⟩
  · have hmem : u + y ∈ metricProj C hCne hCcl hCcvx ⁻¹' {y} := hu.symm
    rw [hy_int.2, mem_singleton_iff] at hmem
    simpa using hmem
  · ext x
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun hx => ?_, ?_⟩
    · have hu : x - y = 0 := h (x - y) (by rw [sub_add_cancel]; exact hx.symm)
      exact sub_eq_zero.mp hu
    · rintro rfl
      exact metricProj_of_mem hCne hCcl hCcvx hy

/-- **Definition 2.1(b)**: for `y ∈ C`, `y ∈ ℂ(C)` iff there exists `u ≠ 0` with
`y = P_C(u + y)`. -/
theorem mem_cuticlePoints_iff {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {y : H} (hy : y ∈ C) :
    y ∈ cuticlePoints C hCne hCcl hCcvx ↔
      ∃ u : H, u ≠ 0 ∧ y = metricProj C hCne hCcl hCcvx (u + y) := by
  have hiff : y ∈ cuticlePoints C hCne hCcl hCcvx ↔ y ∉ internalPoints C hCne hCcl hCcvx := by
    rw [mem_cuticlePoints_def, mem_internalPoints_def]
    tauto
  rw [hiff, mem_internalPoints_iff hCne hCcl hCcvx hy]
  push Not
  exact exists_congr fun _ => and_comm

/-- **Lemma 2.2** (`(2.1)`): metric projection onto a closed ball `Metric.closedBall c r` (`0 < r`)
from an exterior point `x ∈ (Metric.closedBall c r)ᶜ`. -/
theorem metricProj_closedBall_of_not_mem (c : H) {r : ℝ} (hr : 0 < r) {x : H}
    (hx : x ∈ (Metric.closedBall c r)ᶜ) :
    metricProj (Metric.closedBall c r) (Metric.nonempty_closedBall.mpr hr.le)
      Metric.isClosed_closedBall (convex_closedBall c r) x =
      c + (r / ‖x - c‖) • (x - c) := by
  have hxgt : r < ‖x - c‖ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    exact hx
  have hxpos : 0 < ‖x - c‖ := hr.trans hxgt
  have hxne : ‖x - c‖ ≠ 0 := ne_of_gt hxpos
  set u := c + (r / ‖x - c‖) • (x - c)
  have hu_mem : u ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : u - c = (r / ‖x - c‖) • (x - c) := add_sub_cancel_left c _
    rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hxpos.le),
      div_mul_cancel₀ _ hxne]
  symm
  rw [eq_metricProj_iff_inner_ge_zero (Metric.nonempty_closedBall.mpr hr.le)
    Metric.isClosed_closedBall (convex_closedBall c r) hu_mem]
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hxu : x - u = (1 - r / ‖x - c‖) • (x - c) := by
    simp only [u]
    rw [sub_smul, one_smul]
    abel
  have huz : u - z = (r / ‖x - c‖) • (x - c) - (z - c) := by
    simp only [u]
    abel
  rw [hxu, huz, inner_smul_left, inner_sub_right, inner_smul_right]
  simp only [conj_trivial]
  rw [real_inner_self_eq_norm_sq]
  have hcoeff : 0 ≤ 1 - r / ‖x - c‖ := sub_nonneg.mpr ((div_le_one hxpos).mpr hxgt.le)
  have hcs : ⟪x - c, z - c⟫_ℝ ≤ r * ‖x - c‖ := by
    calc ⟪x - c, z - c⟫_ℝ ≤ ‖x - c‖ * ‖z - c‖ := real_inner_le_norm _ _
      _ ≤ ‖x - c‖ * r := mul_le_mul_of_nonneg_left hz hxpos.le
      _ = r * ‖x - c‖ := mul_comm _ _
  have hid : (r / ‖x - c‖) * ‖x - c‖ ^ 2 = r * ‖x - c‖ := by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hxne]
  rw [hid]
  exact mul_nonneg hcoeff (sub_nonneg.mpr hcs)

/-- **Lemma 2.2** (unit ball specialization): for `1 < ‖x‖`, `P_B(x) = (1 / ‖x‖) • x`. -/
theorem metricProj_unitClosedBall_of_one_lt_norm {x : H} (hx : 1 < ‖x‖) :
    metricProj (Metric.closedBall (0 : H) 1) (Metric.nonempty_closedBall.mpr zero_le_one)
      Metric.isClosed_closedBall (convex_closedBall (0 : H) 1) x =
      (1 / ‖x‖) • x := by
  have hx' : x ∈ (Metric.closedBall (0 : H) 1)ᶜ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    exact hx
  rw [metricProj_closedBall_of_not_mem (0 : H) zero_lt_one hx']
  simp

/-- **Proposition 2.1(iii)** (`(2.2)`): for `y ∈ Metric.sphere c r` (`0 < r`),
`P_{B(c, r)}⁻¹(y) = {y + t • (y - c) : 0 ≤ t}`. -/
theorem metricProj_closedBall_preimage_sphere (c : H) {r : ℝ} (hr : 0 < r) {y : H}
    (hy : y ∈ Metric.sphere c r) :
    metricProj (Metric.closedBall c r) (Metric.nonempty_closedBall.mpr hr.le)
      Metric.isClosed_closedBall (convex_closedBall c r) ⁻¹' {y} =
      {z : H | ∃ t : ℝ, 0 ≤ t ∧ z = y + t • (y - c)} := by
  have hyr : ‖y - c‖ = r := by simpa [dist_eq_norm] using hy
  ext z
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · intro hz
    by_cases hzc : z ∈ Metric.closedBall c r
    · refine ⟨0, le_rfl, ?_⟩
      rw [zero_smul, add_zero, ← hz]
      exact (metricProj_of_mem _ _ _ hzc).symm
    · have hz_ext : z ∈ (Metric.closedBall c r)ᶜ := hzc
      have hzgt : r < ‖z - c‖ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hz_ext
        exact hz_ext
      rw [metricProj_closedBall_of_not_mem c hr hz_ext] at hz
      refine ⟨‖z - c‖ / r - 1, sub_nonneg.mpr ((one_le_div hr).mpr hzgt.le), ?_⟩
      have hyc : y - c = (r / ‖z - c‖) • (z - c) := by
        rw [← hz]
        exact add_sub_cancel_left c _
      have hzpos : 0 < ‖z - c‖ := hr.trans hzgt
      calc z = c + (z - c) := (add_sub_cancel c z).symm
        _ = c + ((‖z - c‖ / r) * (r / ‖z - c‖)) • (z - c) := by
              rw [div_mul_div_cancel₀ hr.ne', div_self hzpos.ne', one_smul]
        _ = c + (‖z - c‖ / r) • (y - c) := by rw [mul_smul, hyc]
        _ = y + (‖z - c‖ / r - 1) • (y - c) := by rw [sub_smul, one_smul]; abel
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht with rfl | htpos
    · rw [zero_smul, add_zero]
      exact metricProj_of_mem _ _ _ (Metric.sphere_subset_closedBall hy)
    · have hsub : (y + t • (y - c)) - c = (1 + t) • (y - c) := by
        rw [add_smul, one_smul]
        abel
      have h1t : 0 < 1 + t := by linarith
      have hnorm : ‖(y + t • (y - c)) - c‖ = (1 + t) * r := by
        rw [hsub, norm_smul, Real.norm_of_nonneg h1t.le, hyr]
      have hext : y + t • (y - c) ∈ (Metric.closedBall c r)ᶜ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, hnorm, not_le]
        nlinarith
      rw [metricProj_closedBall_of_not_mem c hr hext, hnorm, hsub, smul_smul]
      have hratio : r / ((1 + t) * r) * (1 + t) = 1 := by
        field_simp [hr.ne', h1t.ne']
      rw [hratio, one_smul, add_sub_cancel]

/-- **Proposition 2.1(ii)**: for `0 < r`, `ℂ(B(c, r)) = S(c, r)`. -/
theorem cuticlePoints_closedBall (c : H) {r : ℝ} (hr : 0 < r) :
    cuticlePoints (Metric.closedBall c r) (Metric.nonempty_closedBall.mpr hr.le)
      Metric.isClosed_closedBall (convex_closedBall c r) = Metric.sphere c r := by
  ext y
  constructor
  · intro hy
    have hyB : y ∈ Metric.closedBall c r := hy.1
    rw [Metric.mem_closedBall, dist_eq_norm] at hyB
    rw [Metric.mem_sphere, dist_eq_norm]
    refine le_antisymm hyB (le_of_not_gt fun hlt => ?_)
    have hy_ball : y ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hlt
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hy_ball)
    have hy1 := hy.1
    rw [mem_cuticlePoints_iff _ _ _ hy1] at hy
    obtain ⟨u, hu0, hu_proj⟩ := hy
    set s : ℝ := min 1 ((δ / 2) / ‖u‖)
    have hspos : 0 < s := lt_min zero_lt_one (div_pos (half_pos hδpos) (norm_pos_iff.mpr hu0))
    have hcone := isConeAt_metricProj_preimage (Metric.nonempty_closedBall.mpr hr.le)
      Metric.isClosed_closedBall (convex_closedBall c r) hy1
    have huy_mem : u + y ∈ metricProj (Metric.closedBall c r)
        (Metric.nonempty_closedBall.mpr hr.le) Metric.isClosed_closedBall
        (convex_closedBall c r) ⁻¹' {y} := hu_proj.symm
    have hsy_mem := hcone.2 (u + y) huy_mem s hspos.le
    rw [add_sub_cancel_right] at hsy_mem
    have hsy_ball : y + s • u ∈ Metric.ball y δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hspos.le]
      calc s * ‖u‖ ≤ ((δ / 2) / ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg u)
        _ = δ / 2 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu0)
        _ < δ := half_lt_self hδpos
    have hsy_proj : metricProj (Metric.closedBall c r)
        (Metric.nonempty_closedBall.mpr hr.le) Metric.isClosed_closedBall
        (convex_closedBall c r) (y + s • u) = y + s • u :=
      metricProj_of_mem _ _ _ (Metric.ball_subset_closedBall (hδsub hsy_ball))
    have hsy_eq : y + s • u = y := hsy_proj.symm.trans hsy_mem
    have hsu0 : s • u = 0 := by simpa using hsy_eq
    rcases smul_eq_zero.mp hsu0 with hs0 | hu0'
    · exact hspos.ne' hs0
    · exact hu0 hu0'
  · intro hy
    rw [mem_cuticlePoints_iff _ _ _ (Metric.sphere_subset_closedBall hy)]
    have hyr : ‖y - c‖ = r := by simpa [dist_eq_norm] using hy
    refine ⟨y - c, ?_, ?_⟩
    · intro h0
      rw [h0, norm_zero] at hyr
      exact hr.ne hyr
    · have hmem : y + (1 : ℝ) • (y - c) ∈ metricProj (Metric.closedBall c r)
          (Metric.nonempty_closedBall.mpr hr.le) Metric.isClosed_closedBall
          (convex_closedBall c r) ⁻¹' {y} := by
        rw [metricProj_closedBall_preimage_sphere c hr hy]
        exact ⟨1, zero_le_one, rfl⟩
      rw [one_smul, add_comm] at hmem
      exact hmem.symm

/-- **Proposition 2.1(i)**: for `0 < r`, `𝕀(B(c, r)) = B^o(c, r)`. -/
theorem internalPoints_closedBall (c : H) {r : ℝ} (hr : 0 < r) :
    internalPoints (Metric.closedBall c r) (Metric.nonempty_closedBall.mpr hr.le)
      Metric.isClosed_closedBall (convex_closedBall c r) = Metric.ball c r := by
  have hunion := internalPoints_union_cuticlePoints (Metric.nonempty_closedBall.mpr hr.le)
    Metric.isClosed_closedBall (convex_closedBall c r)
  have hdisj := disjoint_internalPoints_cuticlePoints (Metric.nonempty_closedBall.mpr hr.le)
    Metric.isClosed_closedBall (convex_closedBall c r)
  rw [cuticlePoints_closedBall c hr] at hunion hdisj
  calc internalPoints (Metric.closedBall c r) (Metric.nonempty_closedBall.mpr hr.le)
        Metric.isClosed_closedBall (convex_closedBall c r)
      = (internalPoints (Metric.closedBall c r) (Metric.nonempty_closedBall.mpr hr.le)
          Metric.isClosed_closedBall (convex_closedBall c r) ∪ Metric.sphere c r) \
          Metric.sphere c r :=
        (Set.union_sdiff_cancel_right hdisj.le_bot).symm
    _ = Metric.closedBall c r \ Metric.sphere c r := by rw [hunion]
    _ = Metric.ball c r := Metric.closedBall_sdiff_sphere

private lemma exists_nonzero_orthogonal_of_ne_top {D : Submodule ℝ H} (hDneTop : D ≠ ⊤)
    (hDcl : IsClosed (D : Set H)) :
    ∃ u : H, u ≠ 0 ∧ ∀ w ∈ D, ⟪u, w⟫_ℝ = 0 := by
  have hex : ∃ x₀ : H, x₀ ∉ D := by
    by_contra hall
    push Not at hall
    exact hDneTop (eq_top_iff.mpr fun x _ => hall x)
  obtain ⟨x₀, hx₀⟩ := hex
  set p₀ := metricProj (D : Set H) ⟨0, D.zero_mem⟩ hDcl D.convex x₀
  have hp₀ : p₀ ∈ D := metricProj_mem ⟨0, D.zero_mem⟩ hDcl D.convex x₀
  refine ⟨x₀ - p₀, fun h0 => hx₀ (sub_eq_zero.mp h0 ▸ hp₀), fun w hw => ?_⟩
  have h1 : 0 ≤ ⟪x₀ - p₀, p₀ - (p₀ - w)⟫_ℝ :=
    inner_sub_metricProj_ge_zero ⟨0, D.zero_mem⟩ hDcl D.convex x₀ (D.sub_mem hp₀ hw)
  have h2 : 0 ≤ ⟪x₀ - p₀, p₀ - (p₀ + w)⟫_ℝ :=
    inner_sub_metricProj_ge_zero ⟨0, D.zero_mem⟩ hDcl D.convex x₀ (D.add_mem hp₀ hw)
  rw [sub_sub_cancel] at h1
  rw [sub_add_cancel_left, inner_neg_right] at h2
  linarith

/-- **Proposition 2.2(ii)**: for a proper closed subspace `D`, `ℂ(D) = D`. -/
theorem cuticlePoints_submodule {D : Submodule ℝ H} (hDneTop : D ≠ ⊤)
    (hDcl : IsClosed (D : Set H)) :
    cuticlePoints (D : Set H) ⟨0, D.zero_mem⟩ hDcl D.convex = (D : Set H) := by
  obtain ⟨u, hu0, hu_orth⟩ := exists_nonzero_orthogonal_of_ne_top hDneTop hDcl
  ext y
  refine ⟨fun hy => hy.1, fun hy => ?_⟩
  rw [mem_cuticlePoints_iff ⟨0, D.zero_mem⟩ hDcl D.convex hy]
  refine ⟨u, hu0, ?_⟩
  rw [eq_metricProj_iff_inner_ge_zero ⟨0, D.zero_mem⟩ hDcl D.convex hy]
  intro z hz
  rw [add_sub_cancel_right]
  exact le_of_eq (hu_orth (y - z) (D.sub_mem hy hz)).symm

/-- **Proposition 2.2(i)**: for a proper closed subspace `D`, `𝕀(D) = ∅`. -/
theorem internalPoints_submodule {D : Submodule ℝ H} (hDneTop : D ≠ ⊤)
    (hDcl : IsClosed (D : Set H)) :
    internalPoints (D : Set H) ⟨0, D.zero_mem⟩ hDcl D.convex = ∅ := by
  have hunion := internalPoints_union_cuticlePoints ⟨0, D.zero_mem⟩ hDcl D.convex
  have hdisj := disjoint_internalPoints_cuticlePoints ⟨0, D.zero_mem⟩ hDcl D.convex
  rw [cuticlePoints_submodule hDneTop hDcl] at hunion hdisj
  have hsub : internalPoints (D : Set H) ⟨0, D.zero_mem⟩ hDcl D.convex ⊆ (D : Set H) :=
    fun _ hy => hy.1
  exact Set.disjoint_iff_inter_eq_empty.mp hdisj ▸ (Set.inter_eq_left.mpr hsub).symm

omit [CompleteSpace H] in
/-- **Definition 2.2**: the orthogonal complement `Dᗮ` of a closed subspace `D` is closed and a
cone with vertex `0`. -/
theorem isClosed_orthogonal_and_isConeAt (D : Submodule ℝ H) :
    IsClosed (Dᗮ : Set H) ∧ IsConeAt (0 : H) (Dᗮ : Set H) := by
  refine ⟨D.isClosed_orthogonal, Dᗮ.zero_mem, fun z hz t _ => ?_⟩
  rw [zero_add, sub_zero]
  exact Dᗮ.smul_mem t hz

/-- **Proposition 2.3(i)**: for a proper closed subspace `D`, `P_D⁻¹(0) = Dᗮ`. -/
theorem metricProj_submodule_preimage_zero {D : Submodule ℝ H} (_hDneTop : D ≠ ⊤)
    (hDcl : IsClosed (D : Set H)) :
    metricProj (D : Set H) ⟨0, D.zero_mem⟩ hDcl D.convex ⁻¹' {0} = (Dᗮ : Set H) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, SetLike.mem_coe, Submodule.mem_orthogonal]
  rw [eq_comm, eq_metricProj_iff_inner_ge_zero ⟨0, D.zero_mem⟩ hDcl D.convex D.zero_mem]
  constructor
  · intro h z hz
    have h1 : 0 ≤ ⟪x - 0, 0 - z⟫_ℝ := h z hz
    have h2 : 0 ≤ ⟪x - 0, 0 - (-z)⟫_ℝ := h (-z) (D.neg_mem hz)
    simp only [sub_zero, zero_sub, inner_neg_right] at h1 h2
    rw [real_inner_comm]
    linarith
  · intro h z hz
    simp only [sub_zero, zero_sub, inner_neg_right, Left.nonneg_neg_iff]
    rw [real_inner_comm]
    exact le_of_eq (h z hz)

/-- **Proposition 2.3(ii)**: for a proper closed subspace `D` and `y ∈ D`,
`P_D⁻¹(y) = {x : H | ∃ z ∈ Dᗮ, x = y + z}`. -/
theorem metricProj_submodule_preimage_of_mem {D : Submodule ℝ H} (_hDneTop : D ≠ ⊤)
    (hDcl : IsClosed (D : Set H)) {y : H} (hy : y ∈ D) :
    metricProj (D : Set H) ⟨0, D.zero_mem⟩ hDcl D.convex ⁻¹' {y} =
      {x : H | ∃ z ∈ Dᗮ, x = y + z} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, Submodule.mem_orthogonal]
  rw [eq_comm, eq_metricProj_iff_inner_ge_zero ⟨0, D.zero_mem⟩ hDcl D.convex hy]
  constructor
  · intro h
    refine ⟨x - y, fun w hw => ?_, (add_sub_cancel y x).symm⟩
    have h1 : 0 ≤ ⟪x - y, y - (y - w)⟫_ℝ := h (y - w) (D.sub_mem hy hw)
    have h2 : 0 ≤ ⟪x - y, y - (y + w)⟫_ℝ := h (y + w) (D.add_mem hy hw)
    rw [sub_sub_cancel] at h1
    rw [sub_add_cancel_left, inner_neg_right] at h2
    rw [real_inner_comm]
    linarith
  · rintro ⟨z, hz, rfl⟩ w hw
    rw [add_sub_cancel_left, real_inner_comm, hz (y - w) (D.sub_mem hy hw)]

omit [CompleteSpace H] in
private theorem mem_dualConeAt_def {v x : H} {K : Set H} :
    x ∈ dualConeAt v K ↔ ∀ z ∈ K, 0 ≤ ⟪x - v, v - z⟫_ℝ :=
  Iff.rfl

/-- **Definition 2.3**: for a closed convex cone `K` with vertex `v`,
`K^∧ = P_K⁻¹(v)`. -/
theorem dualConeAt_eq_metricProj_preimage {K : Set H} {v : H} (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) (hKcone : IsConeAt v K) :
    dualConeAt v K = metricProj K ⟨v, hKcone.1⟩ hKcl hKcvx ⁻¹' {v} := by
  ext x
  rw [mem_dualConeAt_def, mem_preimage, mem_singleton_iff, eq_comm]
  exact (eq_metricProj_iff_inner_ge_zero ⟨v, hKcone.1⟩ hKcl hKcvx hKcone.1).symm

/-- **Definition 2.3**: for a closed convex cone `K` with vertex `v`, `K^∧` is closed, convex,
and a cone with vertex `v`. -/
theorem dualConeAt_isClosed_convex_isConeAt {K : Set H} {v : H} (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) (hKcone : IsConeAt v K) :
    IsClosed (dualConeAt v K) ∧ Convex ℝ (dualConeAt v K) ∧ IsConeAt v (dualConeAt v K) := by
  rw [dualConeAt_eq_metricProj_preimage hKcl hKcvx hKcone]
  exact lemma_2_1_ii ⟨v, hKcone.1⟩ hKcl hKcvx hKcone.1

/-- **Lemma 2.3**: for a closed convex cone `K` with vertex `v`, `y ∈ K` with `y ≠ v`, and `t > 0`,
letting `u = v + t • (y - v)`, we have `P_K⁻¹(u) = (fun x => u - y + x) '' P_K⁻¹(y)`. -/
theorem metricProj_cone_preimage_ray {K : Set H} {v y : H} (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) (hKcone : IsConeAt v K) (hy : y ∈ K) (_hyv : y ≠ v) {t : ℝ} (ht : 0 < t) :
    let u := v + t • (y - v)
    metricProj K ⟨v, hKcone.1⟩ hKcl hKcvx ⁻¹' {u} =
      (fun x => u - y + x) '' (metricProj K ⟨v, hKcone.1⟩ hKcl hKcvx ⁻¹' {y}) := by
  intro u
  have huK : u ∈ K := hKcone.2 y hy t ht.le
  have hiff : ∀ x : H, x ∈ metricProj K ⟨v, hKcone.1⟩ hKcl hKcvx ⁻¹' {y} ↔
      (u - y + x) ∈ metricProj K ⟨v, hKcone.1⟩ hKcl hKcvx ⁻¹' {u} := by
    intro x
    simp only [mem_preimage, mem_singleton_iff]
    rw [eq_comm, eq_metricProj_iff_inner_ge_zero ⟨v, hKcone.1⟩ hKcl hKcvx hy,
      eq_comm, eq_metricProj_iff_inner_ge_zero ⟨v, hKcone.1⟩ hKcl hKcvx huK]
    have hsub : (u - y + x) - u = x - y := by abel
    simp only [hsub]
    have hu_diff : u - y = (t - 1) • (y - v) := by
      simp only [u]
      rw [sub_smul, one_smul]
      abel
    constructor
    · intro hx
      have hv_ge : 0 ≤ ⟪x - y, y - v⟫_ℝ := hx v hKcone.1
      have h2_ge : 0 ≤ ⟪x - y, y - (v + (2 : ℝ) • (y - v))⟫_ℝ :=
        hx _ (hKcone.2 y hy 2 (by norm_num))
      have h2_eq : y - (v + (2 : ℝ) • (y - v)) = -(y - v) := by
        rw [two_smul]
        abel
      rw [h2_eq, inner_neg_right] at h2_ge
      have horth : ⟪x - y, y - v⟫_ℝ = 0 := by linarith
      intro z hz
      have hsplit : u - z = (u - y) + (y - z) := by abel
      rw [hsplit, inner_add_right, hu_diff, inner_smul_right, horth, mul_zero, zero_add]
      exact hx z hz
    · intro hu_all
      have hv_ge : 0 ≤ ⟪x - y, u - v⟫_ℝ := hu_all v hKcone.1
      have huv : u - v = t • (y - v) := add_sub_cancel_left v _
      rw [huv, inner_smul_right] at hv_ge
      have h2t_ge : 0 ≤ ⟪x - y, u - (v + (2 * t) • (y - v))⟫_ℝ :=
        hu_all _ (hKcone.2 y hy (2 * t) (by linarith))
      have h2t_eq : u - (v + (2 * t) • (y - v)) = -(t • (y - v)) := by
        simp only [u]
        rw [two_mul, add_smul]
        abel
      rw [h2t_eq, inner_neg_right, inner_smul_right] at h2t_ge
      have ht_inner : t * ⟪x - y, y - v⟫_ℝ = 0 := by linarith
      have horth : ⟪x - y, y - v⟫_ℝ = 0 := (mul_eq_zero.mp ht_inner).resolve_left ht.ne'
      intro z hz
      have hsplit : y - z = (u - z) - (u - y) := by abel
      rw [hsplit, inner_sub_right, hu_diff, inner_smul_right, horth, mul_zero, sub_zero]
      exact hu_all z hz
  ext w
  simp only [mem_image]
  constructor
  · intro hw
    refine ⟨w - (u - y), (hiff (w - (u - y))).mpr ?_, add_sub_cancel _ w⟩
    rwa [add_sub_cancel]
  · rintro ⟨x, hx, rfl⟩
    exact (hiff x).mp hx

/-- **Corollary 2.1**: when `v = 0`, for `y ∈ K` with `y ≠ 0` and `t > 0`,
`y + P_K⁻¹(t • y) = t • y + P_K⁻¹(y)`. -/
theorem add_metricProj_cone_preimage_smul {K : Set H} {y : H} (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) (hKcone : IsConeAt (0 : H) K) (hy : y ∈ K) (hy0 : y ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    (fun x => y + x) '' (metricProj K ⟨0, hKcone.1⟩ hKcl hKcvx ⁻¹' {t • y}) =
      (fun x => t • y + x) '' (metricProj K ⟨0, hKcone.1⟩ hKcl hKcvx ⁻¹' {y}) := by
  have h23 := metricProj_cone_preimage_ray hKcl hKcvx hKcone hy hy0 ht
  dsimp only at h23
  rw [zero_add, sub_zero] at h23
  rw [h23, ← Set.image_comp]
  congr 1
  ext x
  simp only [Function.comp_apply]
  abel

end Section2

section Section3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Proposition 3.1**: for `x ∈ Cᶜ`, `P_C` is Gateaux directionally differentiable at `x` along
both `P_C(x) - x` and `x - P_C(x)` with derivative `0`. -/
theorem hasGateauxDirDerivAt_exterior {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {x : H} (_hx : x ∈ Cᶜ) :
    HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) x
        (metricProj C hCne hCcl hCcvx x - x) 0 ∧
      HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) x
        (x - metricProj C hCne hCcl hCcvx x) 0 := by
  set p := metricProj C hCne hCcl hCcvx x
  have hp : p ∈ C := metricProj_mem hCne hCcl hCcvx x
  refine ⟨hasGateauxDirDerivAt_of_eventually_const ?_, hasGateauxDirDerivAt_of_eventually_const ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    symm
    rw [eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx hp]
    intro z hz
    have hsplit : (x + t • (p - x)) - p = (1 - t) • (x - p) := by
      rw [smul_sub, sub_smul, one_smul, smul_sub]
      abel
    rw [hsplit, inner_smul_left]
    simp only [conj_trivial]
    exact mul_nonneg (sub_nonneg.mpr ht.2.le) (inner_sub_metricProj_ge_zero hCne hCcl hCcvx x hz)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    symm
    rw [eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx hp]
    intro z hz
    have hsplit : (x + t • (x - p)) - p = (1 + t) • (x - p) := by
      rw [add_smul, one_smul]
      abel
    rw [hsplit, inner_smul_left]
    simp only [conj_trivial]
    exact mul_nonneg (by linarith [ht.out]) (inner_sub_metricProj_ge_zero hCne hCcl hCcvx x hz)

/-- **Lemma 3.1(a)**: for `u, w ∈ C` (`u ≠ w`) and an interior segment point `x ∈ segment ℝ u w`
(`x ≠ u`, `x ≠ w`), `P'_C(x; w - u) = w - u` and `P'_C(x; u - w) = u - w`. -/
theorem hasGateauxDirDerivAt_segment_open {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {u w x : H} (hu : u ∈ C) (hw : w ∈ C) (_huw : u ≠ w)
    (hx : x ∈ segment ℝ u w) (hxu : x ≠ u) (hxw : x ≠ w) :
    HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) x (w - u) (w - u) ∧
      HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) x (u - w) (u - w) := by
  have hxC : x ∈ C := hCcvx.segment_subset hu hw hx
  have hPx : metricProj C hCne hCcl hCcvx x = x := metricProj_of_mem hCne hCcl hCcvx hxC
  rw [segment_eq_image] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  dsimp only at hxu hxw hxC hPx ⊢
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 fun h0 => hxu (by simp [← h0])
  have ha1 : a < 1 := lt_of_le_of_ne ha.2 fun h1 => hxw (by simp [h1])
  refine ⟨hasGateauxDirDerivAt_of_eventually_id hPx ?_,
    hasGateauxDirDerivAt_of_eventually_id hPx ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha1)] with t ht
    apply metricProj_of_mem
    apply hCcvx.segment_subset hu hw
    rw [segment_eq_image]
    refine ⟨a + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    dsimp only
    rw [sub_smul, one_smul, add_smul, add_smul, sub_smul, one_smul, smul_sub]
    abel
  · filter_upwards [Ioo_mem_nhdsGT ha0] with t ht
    apply metricProj_of_mem
    apply hCcvx.segment_subset hu hw
    rw [segment_eq_image]
    refine ⟨a - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    dsimp only
    rw [sub_smul, one_smul, sub_smul, sub_smul, sub_smul, one_smul, smul_sub]
    abel

/-- **Lemma 3.1(b)**: for `u, w ∈ C` (`u ≠ w`), `P'_C(u; w - u) = w - u` and
`P'_C(w; u - w) = u - w`. -/
theorem hasGateauxDirDerivAt_segment_endpoints {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {u w : H} (hu : u ∈ C) (hw : w ∈ C) (_huw : u ≠ w) :
    HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) u (w - u) (w - u) ∧
      HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) w (u - w) (u - w) := by
  have h_dir (a b : H) (ha : a ∈ C) (hb : b ∈ C) :
      HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) a (b - a) (b - a) := by
    apply hasGateauxDirDerivAt_of_eventually_id (metricProj_of_mem hCne hCcl hCcvx ha)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    apply metricProj_of_mem
    apply hCcvx.segment_subset ha hb
    rw [segment_eq_image]
    refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
    dsimp only
    rw [sub_smul, one_smul, smul_sub]
    abel
  exact ⟨h_dir u w hu hw, h_dir w u hw hu⟩

/-- **Lemma 3.2**: `P_C` is Gateaux directionally differentiable on `H` with zero directional
derivative everywhere if and only if `C` is a singleton (`C.Subsingleton`). -/
theorem gateauxDirDeriv_eq_zero_iff_subsingleton {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) :
    (IsGateauxDirDifferentiableOn (metricProj C hCne hCcl hCcvx) Set.univ ∧
      ∀ x v : H, v ≠ 0 → HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) x v 0) ↔
      C.Subsingleton := by
  constructor
  · rintro ⟨_, hzero⟩
    by_contra hnot
    rw [Set.not_subsingleton_iff] at hnot
    obtain ⟨u, hu, w, hw, huw⟩ := hnot
    have h1 := (hasGateauxDirDerivAt_segment_endpoints hCne hCcl hCcvx hu hw huw).1
    have h2 := hzero u (w - u) (sub_ne_zero.mpr huw.symm)
    exact sub_ne_zero.mpr huw.symm (h1.unique h2)
  · intro hsub
    have hconst : ∀ x v : H, HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) x v 0 := by
      intro x v
      apply hasGateauxDirDerivAt_of_eventually_const
      refine Filter.Eventually.of_forall fun t => ?_
      exact hsub (metricProj_mem hCne hCcl hCcvx (x + t • v)) (metricProj_mem hCne hCcl hCcvx x)
    exact ⟨fun x _ v _ => ⟨0, hconst x v⟩, fun x v _ => hconst x v⟩

/-- **Corollary 3.1**: in a nontrivial Hilbert space `H`, for every `x : H`, there exists at least
one nonzero differentiable direction of `P_C` at `x`. -/
theorem exists_gateauxDirDerivAt [Nontrivial H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (x : H) :
    ∃ v : H, v ≠ 0 ∧ ∃ w : H, HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) x v w := by
  by_cases hx : x ∈ C
  · by_cases hsub : C.Subsingleton
    · obtain ⟨v, hv⟩ := exists_ne (0 : H)
      exact ⟨v, hv, 0,
        ((gateauxDirDeriv_eq_zero_iff_subsingleton hCne hCcl hCcvx).mpr hsub).2 x v hv⟩
    · rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨u, hu, y, hy, huy⟩ := hsub
      by_cases hux : u = x
      · subst hux
        exact ⟨y - u, sub_ne_zero.mpr huy.symm, y - u,
          (hasGateauxDirDerivAt_segment_endpoints hCne hCcl hCcvx hu hy huy).1⟩
      · exact ⟨u - x, sub_ne_zero.mpr hux, u - x,
          (hasGateauxDirDerivAt_segment_endpoints hCne hCcl hCcvx hx hu (Ne.symm hux)).1⟩
  · have hxc : x ∈ Cᶜ := hx
    set p := metricProj C hCne hCcl hCcvx x
    have hp : p ∈ C := metricProj_mem hCne hCcl hCcvx x
    refine ⟨p - x, sub_ne_zero.mpr fun hpx => hx (hpx ▸ hp), 0, ?_⟩
    exact (hasGateauxDirDerivAt_exterior hCne hCcl hCcvx hxc).1

/-- **Lemma 3.3**: positive homogeneity of the Gateaux directional derivative of `P_C`:
if `P_C` is directionally differentiable at `x` along `v ≠ 0` with derivative `w`, then for any
`r > 0`, `P'_C(x; r • v) = r • w`. -/
theorem HasGateauxDirDerivAt.smul_dir {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {x v w : H} (_hv : v ≠ 0)
    (h : HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) x v w) {r : ℝ} (hr : 0 < r) :
    HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) x (r • v) (r • w) := by
  have hg : Tendsto (fun t : ℝ => r * t) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun t : ℝ => r * t) (nhds (0 : ℝ)) (nhds (r * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hr ht
  have hcomp := (h.comp hg).const_smul r
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  dsimp only [Function.comp_apply]
  rw [smul_smul]
  congr 1
  · rw [mul_inv]
    ring_nf
    rw [mul_inv_cancel₀ hr.ne', one_mul]
  · rw [smul_smul, mul_comm]

/-- **Proposition 3.2**: if `y ∈ C` and `interior (P_C⁻¹(y))` is nonempty, then `P_C` is Gateaux
directionally differentiable on `interior (P_C⁻¹(y))` with `P'_C(x)(v) = 0` for every
`x ∈ interior (P_C⁻¹(y))` and `v ≠ 0`. -/
theorem hasGateauxDirDerivAt_interior_preimage {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {y : H} (_hy : y ∈ C)
    (_hne : (interior (metricProj C hCne hCcl hCcvx ⁻¹' {y})).Nonempty)
    {x : H} (hx : x ∈ interior (metricProj C hCne hCcl hCcvx ⁻¹' {y}))
    {v : H} (_hv : v ≠ 0) :
    HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) x v 0 := by
  have hPx : metricProj C hCne hCcl hCcvx x = y := interior_subset hx
  have hcont : Continuous fun t : ℝ => x + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : ∀ᶠ t : ℝ in nhds (0 : ℝ),
      x + t • v ∈ interior (metricProj C hCne hCcl hCcvx ⁻¹' {y}) := by
    have h0 := hcont.tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0 (isOpen_interior.mem_nhds hx)
  apply hasGateauxDirDerivAt_of_eventually_const
  filter_upwards [hnhds.filter_mono nhdsWithin_le_nhds] with t ht
  have ht_mem : metricProj C hCne hCcl hCcvx (x + t • v) = y := interior_subset ht
  rw [ht_mem, hPx]

/-- **Proposition 3.2** (differentiability on the interior of a fiber): if `y ∈ C` and
`interior (P_C⁻¹(y))` is nonempty, then `P_C` is Gateaux directionally differentiable on
`interior (P_C⁻¹(y))`. -/
theorem isGateauxDirDifferentiableOn_interior_preimage {C : Set H} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hCcvx : Convex ℝ C) {y : H} (hy : y ∈ C)
    (hne : (interior (metricProj C hCne hCcl hCcvx ⁻¹' {y})).Nonempty) :
    IsGateauxDirDifferentiableOn (metricProj C hCne hCcl hCcvx)
      (interior (metricProj C hCne hCcl hCcvx ⁻¹' {y})) :=
  fun _ hx _ hv => ⟨0, hasGateauxDirDerivAt_interior_preimage hCne hCcl hCcvx hy hne hx hv⟩

/-- **Proposition 3.3**: if `interior C` is nonempty, then `P_C` is Gateaux directionally
differentiable on `interior C` with `P'_C(x)(v) = v` for every `x ∈ interior C` and `v ≠ 0`. -/
theorem hasGateauxDirDerivAt_interior {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (_hne : (interior C).Nonempty)
    {x : H} (hx : x ∈ interior C) {v : H} (_hv : v ≠ 0) :
    HasGateauxDirDerivAt (metricProj C hCne hCcl hCcvx) x v v := by
  have hPx : metricProj C hCne hCcl hCcvx x = x :=
    metricProj_of_mem hCne hCcl hCcvx (interior_subset hx)
  have hcont : Continuous fun t : ℝ => x + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : ∀ᶠ t : ℝ in nhds (0 : ℝ), x + t • v ∈ interior C := by
    have h0 := hcont.tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0 (isOpen_interior.mem_nhds hx)
  apply hasGateauxDirDerivAt_of_eventually_id hPx
  filter_upwards [hnhds.filter_mono nhdsWithin_le_nhds] with t ht
  exact metricProj_of_mem hCne hCcl hCcvx (interior_subset ht)

/-- **Proposition 3.3** (differentiability on `interior C`): if `interior C` is nonempty, then
`P_C` is Gateaux directionally differentiable on `interior C`. -/
theorem isGateauxDirDifferentiableOn_interior {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (hne : (interior C).Nonempty) :
    IsGateauxDirDifferentiableOn (metricProj C hCne hCcl hCcvx) (interior C) :=
  fun _ hx _ hv => ⟨_, hasGateauxDirDerivAt_interior hCne hCcl hCcvx hne hx hv⟩

end Section3

end Papers.arxiv_2310_16254
