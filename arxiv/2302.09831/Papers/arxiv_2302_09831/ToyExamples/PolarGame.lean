module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Pethick, Puya Latafat, Panagiotis Patrinos, Olivier Fercoq, and Volkan Cevher, "Escaping
limit cycles: Global convergence for constrained nonconvex-nonconcave minimax problems",
arXiv:2302.09831, https://arxiv.org/abs/2302.09831. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# PolarGame Toy Examples (`arXiv:2302.09831`)

Self-contained formalization of the general PolarGame vector field, Proposition 1, and Example 3
in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **General PolarGame flow & limit cycles**: `rot90`, `polarFlowField`,
  `polarFlowField_eq_zero_iff`, `HasLimitCycleAtRadius`, `polarCircularOrbit`,
  `polarFlowField_orbit_minimalPeriod`, `prop_polargame_limitcycles`.
- **Example 3 polynomial operator & radial dynamics**: `polarGamePsi`, `polarGameOp`,
  `polarGameBox`, `polarGameOp_eq_zero_iff`, `hasDerivAt_norm_sq_neg_polarGameOp`,
  `exp_attract_neg_polarGameOp_outer`, `exp_attract_neg_polarGameOp_inner`,
  `exp_repel_neg_polarGameOp_above`, `exp_repel_neg_polarGameOp_below`,
  `hasLimitCycleAtRadius_neg_polarGameOp_one`,
  `hasLimitCycleAtRadius_neg_polarGameOp_three_quarters`,
  `hasLimitCycleAtRadius_polarGameOp_one`,
  `hasLimitCycleAtRadius_polarGameOp_three_quarters`.
- **Optimal weak MVI parameter `ρ` and exact Lipschitz constant `L` on `polarGameBox`**:
  `polarGameRho`, `polarGame_weakMinty_global`, `isGreatest_polarGameRho_on_box`,
  `polarGameRho_one`, `polarGameRho_three_quarters`, `polarGameRho_one_third`,
  `polarGameL`, `lipschitzOnWith_polarGameOp`, `isLeast_lipschitzOnWith_polarGameOp`,
  `polarGameL_one`, `polarGameL_three_quarters`, `polarGameL_one_third`,
  `polarGame_case_one`, `polarGame_case_two`, `polarGame_case_three`.

## Formalization Notes

In `SuppToyExamples.tex`, line 96 states `\partial \theta / \partial t = -r(t)` for Example 3
instead of `\partial \theta / \partial t = -1`, which would introduce an extra `‖z‖` factor into
the rotational component `(-z 1, z 0)` of `-polarGameOp a z`; both flows agree on `‖z‖ = 1`
and share the identical radial ODE `d(‖z‖^2)/dt`, while differing in angular speed off `‖z‖ = 1`.
-/

public section

open Filter Set Metric
open scoped InnerProductSpace Topology NNReal

namespace Papers.arxiv_2302_09831

/-! ### 90-degree rotation and coordinate calculus helpers -/

/-- Clockwise `90°` rotation `(x, y) ↦ (y, -x)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def rot90 (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z 1, -z 0]
theorem rot90_def (z : EuclideanSpace ℝ (Fin 2)) : rot90 z = !₂[z 1, -z 0] := rfl
@[simp] theorem rot90_apply_zero (z : EuclideanSpace ℝ (Fin 2)) : rot90 z 0 = z 1 := rfl
@[simp] theorem rot90_apply_one (z : EuclideanSpace ℝ (Fin 2)) : rot90 z 1 = -z 0 := rfl
@[simp] theorem rot90_rot90 (z : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 z) = -z := by
  ext i; fin_cases i <;> simp
theorem norm_sq_rot90 (z : EuclideanSpace ℝ (Fin 2)) : ‖rot90 z‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, rot90_apply_zero,
    rot90_apply_one, neg_sq]; ring
@[simp] theorem norm_rot90 (z : EuclideanSpace ℝ (Fin 2)) : ‖rot90 z‖ = ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (rot90 z)), norm_sq_rot90, Real.sqrt_sq (norm_nonneg z)]
@[simp] theorem inner_rot90_self (z : EuclideanSpace ℝ (Fin 2)) : ⟪rot90 z, z⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    rot90_apply_zero, rot90_apply_one]; ring
@[simp] theorem inner_self_rot90 (z : EuclideanSpace ℝ (Fin 2)) : ⟪z, rot90 z⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_rot90_self]

private lemma vec2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext i; fin_cases i <;> [exact h0; exact h1]
private noncomputable def rot90CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := rot90
      map_add' := fun x y ↦ vec2_ext (by simp) (by simp; ring)
      map_smul' := fun r x ↦ vec2_ext (by simp) (by simp) }
private lemma rot90CLM_apply (z : EuclideanSpace ℝ (Fin 2)) : rot90CLM z = rot90 z := rfl
private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ !₂[f s, g s]) !₂[f', g'] t := by
  rw [show (fun s ↦ !₂[f s, g s]) = fun s ↦ f s • !₂[(1 : ℝ), 0] + g s • !₂[(0 : ℝ), 1] by
    funext s; apply vec2_ext <;> simp]
  convert (hf.smul_const !₂[(1 : ℝ), 0]).add (hg.smul_const !₂[(0 : ℝ), 1]) using 1
  apply vec2_ext <;> simp
private lemma norm_sq_vec2 (x y : ℝ) : ‖!₂[x, y]‖ ^ 2 = x ^ 2 + y ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-! ### General PolarGame flow field and Proposition 1 -/

/-- Vector field in Cartesian coordinates corresponding to the polar dynamics
`\partial r / \partial t = -a r \prod_{i=1}^k (r + c_i)(r - c_i)`,
`\partial \theta / \partial t = -b r`. -/
@[expose] noncomputable def polarFlowField {k : ℕ} (a b : ℝ) (c : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-a * ∏ i, (‖z‖ ^ 2 - (c i) ^ 2)) • z + (b * ‖z‖) • rot90 z

theorem polarFlowField_def {k : ℕ} (a b : ℝ) (c : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarFlowField a b c z = (-a * ∏ i, (‖z‖ ^ 2 - (c i) ^ 2)) • z + (b * ‖z‖) • rot90 z := rfl

@[simp] theorem polarFlowField_apply_zero {k : ℕ} (a b : ℝ) (c : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    polarFlowField a b c z 0 = (-a * ∏ i, (‖z‖ ^ 2 - (c i) ^ 2)) * z 0 + b * ‖z‖ * z 1 := by
  simp [polarFlowField, mul_assoc]

@[simp] theorem polarFlowField_apply_one {k : ℕ} (a b : ℝ) (c : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    polarFlowField a b c z 1 = (-a * ∏ i, (‖z‖ ^ 2 - (c i) ^ 2)) * z 1 - b * ‖z‖ * z 0 := by
  simp [polarFlowField, sub_eq_add_neg, mul_assoc]

@[simp] theorem polarFlowField_zero {k : ℕ} (a b : ℝ) (c : Fin k → ℝ) :
    polarFlowField a b c 0 = 0 := by simp [polarFlowField]

theorem inner_polarFlowField_self {k : ℕ} (a b : ℝ) (c : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪polarFlowField a b c z, z⟫_ℝ = -a * ‖z‖ ^ 2 * ∏ i, (‖z‖ ^ 2 - (c i) ^ 2) := by
  rw [polarFlowField_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_rot90_self, mul_zero, add_zero, real_inner_self_eq_norm_sq]; ring

theorem inner_polarFlowField_rot90 {k : ℕ} (a b : ℝ) (c : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪polarFlowField a b c z, rot90 z⟫_ℝ = b * ‖z‖ * ‖z‖ ^ 2 := by
  rw [polarFlowField_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_self_rot90, mul_zero, zero_add, real_inner_self_eq_norm_sq, norm_sq_rot90]

/-- When `b ≠ 0`, the unique stationary point of `polarFlowField a b c` is the origin `0`. -/
theorem polarFlowField_eq_zero_iff {k : ℕ} (a : ℝ) {b : ℝ} (hb : b ≠ 0) (c : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : polarFlowField a b c z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ polarFlowField_zero a b c⟩
  have hi : ⟪polarFlowField a b c z, rot90 z⟫_ℝ = 0 := by rw [hz, inner_zero_left]
  rw [inner_polarFlowField_rot90] at hi
  rcases mul_eq_zero.mp hi with hbz | hsq
  · exact norm_eq_zero.mp ((mul_eq_zero.mp hbz).resolve_left hb)
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Along any differentiable trajectory of `polarFlowField a b c`, `‖γ t‖ ^ 2` solves
`d/dt (‖γ t‖^2) = -2 a ‖γ t‖^2 ∏ i (‖γ t‖^2 - c_i^2)`. -/
theorem hasDerivAt_norm_sq_of_polarFlowField {k : ℕ} {a b : ℝ} {c : Fin k → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t, HasDerivAt γ (polarFlowField a b c (γ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖γ s‖ ^ 2)
      (-2 * a * ‖γ t‖ ^ 2 * ∏ i, (‖γ t‖ ^ 2 - (c i) ^ 2)) t := by
  simpa only [show 2 * ⟪γ t, polarFlowField a b c (γ t)⟫_ℝ = -2 * a * ‖γ t‖ ^ 2 *
    ∏ i, (‖γ t‖ ^ 2 - (c i) ^ 2) by rw [real_inner_comm, inner_polarFlowField_self]; ring] using
    (hγ t).norm_sq

/-- A vector field `v` on `ℝ²` has a **limit cycle** at radius `r₀ > 0` if there exists a
non-stationary `T`-periodic orbit (`T > 0`) on `‖z‖ = r₀`, and `δ > 0` such that every trajectory
with `0 < |‖η 0‖ - r₀| < δ` is non-periodic and converges in norm to `r₀` as `t → ±∞`. -/
@[expose] def HasLimitCycleAtRadius
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧
    (∃ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ), 0 < T ∧
      (∀ t, HasDerivAt γ (v (γ t)) t) ∧ (∀ t, ‖γ t‖ = r₀) ∧
      (∀ t, γ (t + T) = γ t) ∧ (∀ t, v (γ t) ≠ 0)) ∧
    (∃ δ > 0, ∀ (η : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ t, HasDerivAt η (v (η t)) t) → 0 < |‖η 0‖ - r₀| → |‖η 0‖ - r₀| < δ →
        (¬ ∃ T' > 0, ∀ t, η (t + T') = η t) ∧
        (Tendsto (fun t ↦ ‖η t‖) atTop (𝓝 r₀) ∨
          Tendsto (fun t ↦ ‖η t‖) atBot (𝓝 r₀)))

/-- Time reversal preserves limit cycles at a given radius. -/
theorem HasLimitCycleAtRadius.neg
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {r₀ : ℝ}
    (h : HasLimitCycleAtRadius v r₀) : HasLimitCycleAtRadius (fun z ↦ -v z) r₀ := by
  rcases h with ⟨hr₀, ⟨γ, T, hT, hγ, hnorm, hper, hne⟩, ⟨δ, hδ, hisol⟩⟩
  refine ⟨hr₀, ⟨fun t ↦ γ (-t), T, hT, fun t ↦ ?_, fun t ↦ hnorm (-t), fun t ↦ ?_,
    fun t ↦ neg_ne_zero.mpr (hne (-t))⟩, ⟨δ, hδ, fun η hη h0 hlt ↦ ?_⟩⟩
  · exact ((hγ (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
  · have h1 := (hper (-(t + T))).symm; rwa [show -(t + T) + T = -t by ring] at h1
  · let ηr : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ η (-t)
    have hηr : ∀ t, HasDerivAt ηr (v (ηr t)) t := fun t ↦
      ((hη (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp [ηr])
    obtain ⟨hnp, hlim⟩ := hisol ηr hηr (by simpa [ηr] using h0) (by simpa [ηr] using hlt)
    refine ⟨fun ⟨T', hT', hp⟩ ↦ hnp ⟨T', hT', fun t ↦ ?_⟩, ?_⟩
    · simpa [ηr, show -(t + T') + T' = -t by ring] using (hp (-(t + T'))).symm
    · rcases hlim with htop | hbot
      · exact Or.inr (by simpa [ηr, Function.comp_def] using htop.comp tendsto_neg_atBot_atTop)
      · exact Or.inl (by simpa [ηr, Function.comp_def] using hbot.comp tendsto_neg_atTop_atBot)

/-- Explicit circular parametrization `t ↦ (r₀ cos (ω t), r₀ sin (ω t))`. -/
@[expose] noncomputable def polarCircularOrbit (r₀ ω t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r₀ * Real.cos (ω * t), r₀ * Real.sin (ω * t)]

theorem polarCircularOrbit_def (r₀ ω t : ℝ) :
    polarCircularOrbit r₀ ω t = !₂[r₀ * Real.cos (ω * t), r₀ * Real.sin (ω * t)] := rfl

@[simp] theorem polarCircularOrbit_apply_zero (r₀ ω t : ℝ) :
    polarCircularOrbit r₀ ω t 0 = r₀ * Real.cos (ω * t) := rfl

@[simp] theorem polarCircularOrbit_apply_one (r₀ ω t : ℝ) :
    polarCircularOrbit r₀ ω t 1 = r₀ * Real.sin (ω * t) := rfl

theorem norm_sq_polarCircularOrbit (r₀ ω t : ℝ) :
    ‖polarCircularOrbit r₀ ω t‖ ^ 2 = r₀ ^ 2 := by
  rw [polarCircularOrbit_def, norm_sq_vec2]
  calc (r₀ * Real.cos (ω * t)) ^ 2 + (r₀ * Real.sin (ω * t)) ^ 2
      = r₀ ^ 2 * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by ring
    _ = r₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

theorem norm_polarCircularOrbit {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (ω t : ℝ) :
    ‖polarCircularOrbit r₀ ω t‖ = r₀ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_polarCircularOrbit, Real.sqrt_sq hr₀]

theorem hasDerivAt_polarCircularOrbit (r₀ ω t : ℝ) :
    HasDerivAt (polarCircularOrbit r₀ ω)
      !₂[-r₀ * ω * Real.sin (ω * t), r₀ * ω * Real.cos (ω * t)] t := by
  have hθ : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hx : HasDerivAt (fun s ↦ r₀ * Real.cos (ω * s)) (-r₀ * ω * Real.sin (ω * t)) t := by
    convert (hθ.cos).const_mul r₀ using 1; ring
  have hy : HasDerivAt (fun s ↦ r₀ * Real.sin (ω * s)) (r₀ * ω * Real.cos (ω * t)) t := by
    convert (hθ.sin).const_mul r₀ using 1; ring
  exact hasDerivAt_vec2 hx hy

theorem polarCircularOrbit_periodic {ω : ℝ} (hω : ω ≠ 0) (r₀ t : ℝ) :
    polarCircularOrbit r₀ ω (t + 2 * Real.pi / |ω|) = polarCircularOrbit r₀ ω t := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ω * (t + 2 * Real.pi / |ω|) = ω * t + n * (2 * Real.pi) := by
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · exact ⟨-1, by rw [abs_of_neg hneg]; push_cast; field_simp [hneg.ne]⟩
    · exact ⟨1, by rw [abs_of_pos hpos]; push_cast; field_simp [hpos.ne']⟩
  apply vec2_ext <;> simp only [polarCircularOrbit_apply_zero, polarCircularOrbit_apply_one,
    hn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- `2π / |ω|` is the minimal positive period of `polarCircularOrbit r₀ ω` when `r₀, ω ≠ 0`. -/
theorem isLeast_period_polarCircularOrbit {r₀ ω : ℝ} (hr₀ : r₀ ≠ 0) (hω : ω ≠ 0) :
    IsLeast {T : ℝ | 0 < T ∧ ∀ t, polarCircularOrbit r₀ ω (t + T) = polarCircularOrbit r₀ ω t}
      (2 * Real.pi / |ω|) := by
  refine ⟨⟨div_pos Real.two_pi_pos (abs_pos.mpr hω), polarCircularOrbit_periodic hω r₀⟩, ?_⟩
  rintro T ⟨hTpos, hTper⟩
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hTper 0)
  simp only [polarCircularOrbit_apply_zero, zero_add, mul_zero, Real.cos_zero, mul_one] at h0
  rcases (Real.cos_eq_one_iff (ω * T)).mp (mul_left_cancel₀ hr₀ (by linarith)) with ⟨n, hn⟩
  have hn_ne : n ≠ 0 := fun h ↦ by
    simp only [h, Int.cast_zero, zero_mul] at hn; exact (mul_ne_zero hω hTpos.ne').symm hn
  have habs : |ω| * T = |(n : ℝ)| * (2 * Real.pi) := by
    have h1 : |ω * T| = |(n : ℝ) * (2 * Real.pi)| := congrArg abs hn.symm
    rwa [abs_mul, abs_of_pos hTpos, abs_mul, abs_of_pos Real.two_pi_pos] at h1
  have hmul : |(n : ℝ)| * (2 * Real.pi / |ω|) = T := by
    have hωabs : |ω| ≠ 0 := abs_ne_zero.mpr hω
    rw [mul_div_assoc', ← habs]; field_simp [hωabs]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn_ne
  calc 2 * Real.pi / |ω| = 1 * (2 * Real.pi / |ω|) := (one_mul _).symm
    _ ≤ |(n : ℝ)| * (2 * Real.pi / |ω|) := by gcongr
    _ = T := hmul

theorem hasDerivAt_polarCircularOrbit_polarFlowField {k : ℕ} (a b : ℝ) (c : Fin k → ℝ)
    (i : Fin k) (t : ℝ) :
    HasDerivAt (polarCircularOrbit |c i| (-b * |c i|))
      (polarFlowField a b c (polarCircularOrbit |c i| (-b * |c i|) t)) t := by
  have hprod : (∏ j : Fin k, (‖polarCircularOrbit |c i| (-b * |c i|) t‖ ^ 2 - (c j) ^ 2)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) <| by rw [norm_sq_polarCircularOrbit, sq_abs, sub_self]
  have hr : ‖polarCircularOrbit |c i| (-b * |c i|) t‖ = |c i| :=
    norm_polarCircularOrbit (abs_nonneg _) _ t
  refine (hasDerivAt_polarCircularOrbit |c i| (-b * |c i|) t).congr_deriv ?_
  apply vec2_ext
  · rw [polarFlowField_apply_zero, hprod, hr]; simp; ring
  · rw [polarFlowField_apply_one, hprod, hr]; simp; ring

theorem polarFlowField_polarCircularOrbit_ne_zero {k : ℕ} (a : ℝ) {b : ℝ} (hb : b ≠ 0)
    {c : Fin k → ℝ} {i : Fin k} (hc : c i ≠ 0) (t : ℝ) :
    polarFlowField a b c (polarCircularOrbit |c i| (-b * |c i|) t) ≠ 0 := fun hz ↦ by
  have hn := congrArg norm ((polarFlowField_eq_zero_iff a hb c _).mp hz)
  rw [norm_polarCircularOrbit (abs_nonneg _), norm_zero] at hn
  exact hc (abs_eq_zero.mp hn)

/-- Explicit minimal-period circular orbit of `polarFlowField a b c` at radius `|c i|`. -/
theorem polarFlowField_orbit_minimalPeriod {k : ℕ} (a : ℝ) {b : ℝ} (hb : b ≠ 0)
    {c : Fin k → ℝ} {i : Fin k} (hc : c i ≠ 0) :
    0 < 2 * Real.pi / (|b| * |c i|) ∧
      (∀ t, HasDerivAt (polarCircularOrbit |c i| (-b * |c i|))
        (polarFlowField a b c (polarCircularOrbit |c i| (-b * |c i|) t)) t) ∧
      (∀ t, ‖polarCircularOrbit |c i| (-b * |c i|) t‖ = |c i|) ∧
      (∀ t, polarFlowField a b c (polarCircularOrbit |c i| (-b * |c i|) t) ≠ 0) ∧
      IsLeast {S : ℝ | 0 < S ∧ ∀ t, polarCircularOrbit |c i| (-b * |c i|) (t + S) =
        polarCircularOrbit |c i| (-b * |c i|) t} (2 * Real.pi / (|b| * |c i|)) := by
  have hω : -b * |c i| ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hb) (abs_ne_zero.mpr hc)
  have hTabs : |b| * |c i| = |(-b * |c i|)| := by rw [abs_mul, abs_neg, abs_abs]
  refine ⟨by positivity, hasDerivAt_polarCircularOrbit_polarFlowField a b c i,
    fun t ↦ norm_polarCircularOrbit (abs_nonneg _) _ t,
    polarFlowField_polarCircularOrbit_ne_zero a hb hc, ?_⟩
  rw [hTabs]
  exact isLeast_period_polarCircularOrbit (r₀ := |c i|) (ω := -b * |c i|)
    (abs_ne_zero.mpr hc) hω

/-! ### Private 1D barrier & monotonicity engine for radial stability -/

private lemma scalar_ode_interval_forward {a b : ℝ} {P Q : ℝ → ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hPcont : Continuous P) (hQcont : Continuous Q)
    (hPQ : ∀ x, P x = (x - b) * Q x) (hPpos : ∀ x ∈ Ioo a b, 0 < P x)
    (hu : ∀ t, HasDerivAt u (P (u t)) t) (hu0 : u 0 ∈ Ioo a b) :
    (∀ t ≥ 0, u t ∈ Ioo a b) ∧ StrictMonoOn u (Ici 0) ∧ Tendsto u atTop (𝓝 b) := by
  have hucont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt
  have hstay : ∀ t ≥ 0, u t ∈ Ioo a b := by
    by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, ht₁out⟩ := hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ (u t ≤ a ∨ b ≤ u t)}
    have hSne : S.Nonempty := ⟨t₁, ht₁, by by_contra hm; push Not at hm; exact ht₁out hm⟩
    have hSclosed : IsClosed S := by
      rw [show S = Ici 0 ∩ u ⁻¹' (Iic a ∪ Ici b) by ext t; simp [S]]
      exact isClosed_Ici.inter ((isClosed_Iic.union isClosed_Ici).preimage hucont)
    have ht0mem : sInf S ∈ S := hSclosed.csInf_mem hSne ⟨0, fun _ h ↦ h.1⟩
    set t₀ := sInf S
    have ht0pos : 0 < t₀ := lt_of_le_of_ne ht0mem.1 fun h0 ↦ by
      rw [← h0] at ht0mem; rcases ht0mem.2 with h | h <;> linarith [hu0.1, hu0.2]
    have hIco : ∀ s ∈ Ico 0 t₀, u s ∈ Ioo a b := fun s ⟨hs0, hslt⟩ ↦ by
      by_contra hn
      exact (not_le_of_gt hslt) (csInf_le ⟨0, fun _ h ↦ h.1⟩
        ⟨hs0, by by_contra hno; push Not at hno; exact hn hno⟩)
    have hIcc : ∀ s ∈ Icc 0 t₀, u s ∈ Icc a b := fun s ⟨hs0, hs1⟩ ↦ by
      rcases eq_or_lt_of_le hs1 with rfl | hslt
      · exact isClosed_Icc.mem_of_tendsto hucont.continuousWithinAt <| by
          filter_upwards [Ioo_mem_nhdsLT ht0pos] with r hr
          exact Ioo_subset_Icc_self (hIco r ⟨hr.1.le, hr.2⟩)
      · exact Ioo_subset_Icc_self (hIco s ⟨hs0, hslt⟩)
    rcases ht0mem.2 with ha' | hb'
    · have hmono : MonotoneOn u (Icc 0 t₀) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀) hucont.continuousOn
          (fun s _ ↦ (hu s).hasDerivWithinAt) fun s hs ↦ by
            rw [interior_Icc] at hs; exact (hPpos _ (hIco s ⟨hs.1.le, hs.2⟩)).le
      linarith [hu0.1, hmono (left_mem_Icc.mpr ht0pos.le) (right_mem_Icc.mpr ht0pos.le) ht0pos.le]
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hQcont.continuousOn
      let g : ℝ → ℝ := fun s ↦ (b - u s) * Real.exp (M * s)
      have hgderiv : ∀ s, HasDerivAt g ((b - u s) * (Q (u s) + M) * Real.exp (M * s)) s :=
        fun s ↦ (((hasDerivAt_const s b).sub (hu s)).mul
          (((hasDerivAt_id s).const_mul M).exp)).congr_deriv (by
            rw [hPQ (u s)]; simp only [Pi.sub_apply, id_eq]; ring)
      have hmono : MonotoneOn g (Icc 0 t₀) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
          ((continuous_const.sub hucont).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
          (fun s _ ↦ (hgderiv s).hasDerivWithinAt) fun s hs ↦ by
            rw [interior_Icc] at hs
            have hsIcc := hIcc s (Ioo_subset_Icc_self hs)
            have hnormQ : |Q (u s)| ≤ M := by simpa [Real.norm_eq_abs] using hM (u s) hsIcc
            exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hsIcc.2)
              (by linarith [neg_le_abs (Q (u s))])) (Real.exp_pos _).le
      have hle := hmono (left_mem_Icc.mpr ht0pos.le) (right_mem_Icc.mpr ht0pos.le) ht0pos.le
      have hg0 : 0 < g 0 := by simp [g]; linarith [hu0.2]
      have hgt0 : g t₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb') (Real.exp_pos _).le
      linarith
  have hstrict : StrictMonoOn u (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hucont.continuousOn
      (fun t _ ↦ (hu t).hasDerivWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht; exact hPpos _ (hstay t ht.le)
  let ubar : ℝ → ℝ := fun t ↦ u (max t 0)
  have hubar_bdd : BddAbove (range ubar) :=
    ⟨b, by rintro y ⟨t, rfl⟩; exact (hstay _ (le_max_right t 0)).2.le⟩
  have htendL : Tendsto u atTop (𝓝 (⨆ t, ubar t)) :=
    (tendsto_atTop_ciSup (fun s t hst ↦ hstrict.monotoneOn (le_max_right s 0)
      (le_max_right t 0) (max_le_max hst le_rfl)) hubar_bdd).congr' <| by
      filter_upwards [Ici_mem_atTop 0] with t ht; simp [max_eq_left ht]
  set L := ⨆ t, ubar t
  have hLeqb : L = b := by
    by_contra hne
    have hLu0 : u 0 < L := lt_of_lt_of_le
      (hstrict (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one)
      (by simpa [ubar] using le_ciSup hubar_bdd 1)
    have hPL : 0 < P L := hPpos L ⟨lt_trans hu0.1 hLu0,
      lt_of_le_of_ne (ciSup_le fun t ↦ (hstay _ (le_max_right t 0)).2.le) hne⟩
    obtain ⟨T, hT⟩ := eventually_atTop.mp (((hPcont.tendsto L).comp htendL)
      (Ioi_mem_nhds (half_lt_self hPL)))
    let K := max T 0; let T' := K + 2 * (b - a) / P L + 1
    have hKT' : K ≤ T' := by
      have : 0 < b - a := sub_pos.mpr hab; have : 0 ≤ 2 * (b - a) / P L + 1 := by positivity
      linarith
    let hfun : ℝ → ℝ := fun t ↦ u t - (P L / 2) * t
    have hhderiv : ∀ t, HasDerivAt hfun (P (u t) - P L / 2) t := fun t ↦
      (hu t).sub (by simpa using (hasDerivAt_id t).const_mul (P L / 2))
    have hhmono : MonotoneOn hfun (Icc K T') :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc K T')
        (hucont.sub (continuous_const.mul continuous_id)).continuousOn
        (fun t _ ↦ (hhderiv t).hasDerivWithinAt) fun t ht ↦ by
          rw [interior_Icc] at ht
          exact sub_nonneg.mpr (hT t (le_trans (le_max_left T 0) ht.1.le)).le
    have hhle := hhmono (left_mem_Icc.mpr hKT') (right_mem_Icc.mpr hKT') hKT'
    have hdiff : (P L / 2) * (T' - K) ≤ u T' - u K := by dsimp [hfun] at hhle; linarith
    have hbig : (P L / 2) * (T' - K) = (b - a) + P L / 2 := by
      rw [show T' - K = 2 * (b - a) / P L + 1 by ring]; field_simp [hPL.ne']
    linarith [(hstay K (le_max_right T 0)).1, (hstay T' (le_trans (le_max_right T 0) hKT')).2]
  rw [hLeqb] at htendL; exact ⟨hstay, hstrict, htendL⟩

private lemma scalar_ode_interval_backward {a b : ℝ} {P Q : ℝ → ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hPcont : Continuous P) (hQcont : Continuous Q)
    (hPQ : ∀ x, P x = (x - b) * Q x) (hPneg : ∀ x ∈ Ioo a b, P x < 0)
    (hu : ∀ t, HasDerivAt u (P (u t)) t) (hu0 : u 0 ∈ Ioo a b) :
    (∀ t ≤ 0, u t ∈ Ioo a b) ∧ StrictAntiOn u (Iic 0) ∧ Tendsto u atBot (𝓝 b) := by
  let v : ℝ → ℝ := fun s ↦ u (-s)
  have hv : ∀ s, HasDerivAt v (-P (v s)) s := fun s ↦
    ((hu (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by simp [v])
  obtain ⟨hvstay, hvstrict, hvtend⟩ := scalar_ode_interval_forward hab hPcont.neg hQcont.neg
    (fun x ↦ by simp only [Pi.neg_apply, hPQ x]; ring) (fun x hx ↦ neg_pos.mpr (hPneg x hx))
    hv (by simpa [v] using hu0)
  exact ⟨fun t ht ↦ by simpa [v] using hvstay (-t) (neg_nonneg.mpr ht), fun s hs t ht hst ↦ by
    simpa [v] using hvstrict (mem_Ici.mpr (neg_nonneg.mpr ht)) (mem_Ici.mpr (neg_nonneg.mpr hs))
      (neg_lt_neg hst),
    by simpa [v, Function.comp_def] using hvtend.comp tendsto_neg_atBot_atTop⟩

private lemma scalar_ode_interval_upper_forward {b c : ℝ} {P Q : ℝ → ℝ} {u : ℝ → ℝ}
    (hbc : b < c) (hPcont : Continuous P) (hQcont : Continuous Q)
    (hPQ : ∀ x, P x = (x - b) * Q x) (hPneg : ∀ x ∈ Ioo b c, P x < 0)
    (hu : ∀ t, HasDerivAt u (P (u t)) t) (hu0 : u 0 ∈ Ioo b c) :
    (∀ t ≥ 0, u t ∈ Ioo b c) ∧ StrictAntiOn u (Ici 0) ∧ Tendsto u atTop (𝓝 b) := by
  let v : ℝ → ℝ := fun t ↦ -u t
  have hv : ∀ t, HasDerivAt v (-P (-v t)) t := fun t ↦ (hu t).neg.congr_deriv (by simp [v])
  obtain ⟨hvstay, hvstrict, hvtend⟩ := scalar_ode_interval_forward (neg_lt_neg hbc)
    (hPcont.comp continuous_neg).neg (hQcont.comp continuous_neg)
    (fun y ↦ by simp only [Pi.neg_apply, Function.comp_apply, hPQ (-y)]; ring)
    (fun y hy ↦ neg_pos.mpr (hPneg (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩))
    hv ⟨by simp only [v]; linarith [hu0.2], by simp only [v]; linarith [hu0.1]⟩
  exact ⟨fun t ht ↦ ⟨by linarith [(hvstay t ht).2], by linarith [(hvstay t ht).1]⟩,
    fun s hs t ht hst ↦ by have h1 := hvstrict hs ht hst; simp only [v] at h1; linarith,
    by simpa [v] using hvtend.neg⟩

private lemma scalar_ode_interval_upper_backward {b c : ℝ} {P Q : ℝ → ℝ} {u : ℝ → ℝ}
    (hbc : b < c) (hPcont : Continuous P) (hQcont : Continuous Q)
    (hPQ : ∀ x, P x = (x - b) * Q x) (hPpos : ∀ x ∈ Ioo b c, 0 < P x)
    (hu : ∀ t, HasDerivAt u (P (u t)) t) (hu0 : u 0 ∈ Ioo b c) :
    (∀ t ≤ 0, u t ∈ Ioo b c) ∧ StrictMonoOn u (Iic 0) ∧ Tendsto u atBot (𝓝 b) := by
  let v : ℝ → ℝ := fun s ↦ u (-s)
  have hv : ∀ s, HasDerivAt v (-P (v s)) s := fun s ↦
    ((hu (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by simp [v])
  obtain ⟨hvstay, hvanti, hvtend⟩ := scalar_ode_interval_upper_forward hbc hPcont.neg hQcont.neg
    (fun x ↦ by simp only [Pi.neg_apply, hPQ x]; ring) (fun x hx ↦ neg_lt_zero.mpr (hPpos x hx))
    hv (by simpa [v] using hu0)
  exact ⟨fun t ht ↦ by simpa [v] using hvstay (-t) (neg_nonneg.mpr ht), fun s hs t ht hst ↦ by
    simpa [v] using hvanti (mem_Ici.mpr (neg_nonneg.mpr ht)) (mem_Ici.mpr (neg_nonneg.mpr hs))
      (neg_lt_neg hst),
    by simpa [v, Function.comp_def] using hvtend.comp tendsto_neg_atBot_atTop⟩

private lemma exp_decay_forward {f f' : ℝ → ℝ} {κ : ℝ}
    (hf' : ∀ t ≥ 0, HasDerivAt f (f' t) t ∧ f' t ≤ -κ * f t) (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ f 0 * Real.exp (-κ * t) := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (κ * s)
  have hgderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt g ((f' s + κ * f s) * Real.exp (κ * s)) (Ici 0) s := fun s hs ↦
    (((hf' s hs).1.mul (by simpa using ((hasDerivAt_id s).const_mul κ).exp)).congr_deriv (by
      ring)).hasDerivWithinAt
  have hganti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hgderiv s hs).continuousWithinAt)
      (fun s hs ↦ (hgderiv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [(hf' s (interior_subset hs)).2])
        (Real.exp_pos _).le)
  have h1 : f t * Real.exp (κ * t) ≤ f 0 := by
    simpa [g] using hganti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  calc f t = (f t * Real.exp (κ * t)) * Real.exp (-κ * t) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ f 0 * Real.exp (-κ * t) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private lemma continuous_const_sign_on_Ioo {P : ℝ → ℝ} {a b u₀ : ℝ}
    (hP : Continuous P) (hu₀ : u₀ ∈ Ioo a b) (hPne : ∀ x ∈ Ioo a b, P x ≠ 0) :
    (∀ x ∈ Ioo a b, 0 < P x) ∨ (∀ x ∈ Ioo a b, P x < 0) := by
  have hnot_opp : ∀ x y, x ∈ Ioo a b → y ∈ Ioo a b → P x < 0 → 0 < P y → False := by
    intro x y hx hy hPx hPy
    rcases le_or_gt x y with hxy | hyx
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hxy hP.continuousOn ⟨hPx.le, hPy.le⟩
      exact hPne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩ hz0
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hyx.le hP.continuousOn ⟨hPx.le, hPy.le⟩
      exact hPne z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
  rcases lt_or_gt_of_ne (hPne u₀ hu₀) with hneg | hpos
  · right; intro x hx
    exact lt_of_le_of_ne (not_lt.mp fun h ↦ hnot_opp u₀ x hu₀ hx hneg h) (hPne x hx)
  · left; intro x hx
    exact lt_of_le_of_ne (not_lt.mp fun h ↦ hnot_opp x u₀ hx hu₀ h hpos) (hPne x hx).symm

private lemma not_periodic_of_tendsto_norm {η : ℝ → EuclideanSpace ℝ (Fin 2)} {r₀ : ℝ}
    (hne : ‖η 0‖ ≠ r₀)
    (hlim : Tendsto (fun t ↦ ‖η t‖) atTop (𝓝 r₀) ∨ Tendsto (fun t ↦ ‖η t‖) atBot (𝓝 r₀)) :
    ¬ ∃ T' > 0, ∀ t, η (t + T') = η t := by
  rintro ⟨T', hT', hper⟩
  have hstep : ∀ (n : ℕ) (t : ℝ), η (t + (n : ℝ) * T') = η t := fun n ↦ by
    induction n with
    | zero => intro t; simp
    | succ n ih => intro t; rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih]
  have hpos : Tendsto (fun n : ℕ ↦ (n : ℝ) * T') atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT'
  have hconst : Tendsto (fun _ : ℕ ↦ ‖η 0‖) atTop (𝓝 r₀) := by
    rcases hlim with htop | hbot
    · exact (htop.comp hpos).congr fun n ↦ congrArg norm (by simpa using hstep n 0)
    · refine (hbot.comp (tendsto_neg_atTop_atBot.comp hpos)).congr fun n ↦ ?_
      have hneg : η (-((n : ℝ) * T')) = η 0 := (hstep n (-((n : ℝ) * T'))).symm.trans (by simp)
      simp [Function.comp_def, hneg]
  exact hne (tendsto_const_nhds_iff.mp hconst)

/-- **Proposition 1**: When `a ≠ 0`, `b ≠ 0`, and
`∀ i, c i ≠ 0`, the unique stationary point of `polarFlowField a b c` is the origin `(0, 0)`
and `polarFlowField a b c` exhibits a limit cycle at radius `|c i|` for every `i : Fin k`. -/
theorem prop_polargame_limitcycles {k : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {c : Fin k → ℝ} (hc : ∀ i, c i ≠ 0) :
    (∀ z, polarFlowField a b c z = 0 ↔ z = 0) ∧
      (∀ i : Fin k, HasLimitCycleAtRadius (polarFlowField a b c) |c i|) := by
  refine ⟨fun z ↦ polarFlowField_eq_zero_iff a hb c z, fun i ↦ ?_⟩
  have hr₀ : 0 < |c i| := abs_pos.mpr (hc i)
  have hω : -b * |c i| ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hb) hr₀.ne'
  refine ⟨hr₀, ⟨polarCircularOrbit |c i| (-b * |c i|), 2 * Real.pi / |(-b * |c i|)|,
    div_pos Real.two_pi_pos (abs_pos.mpr hω),
    hasDerivAt_polarCircularOrbit_polarFlowField a b c i,
    fun t ↦ norm_polarCircularOrbit hr₀.le _ t, polarCircularOrbit_periodic hω _,
    polarFlowField_polarCircularOrbit_ne_zero a hb (hc i)⟩, ?_⟩
  let u₀ : ℝ := |c i| ^ 2
  have hu₀pos : 0 < u₀ := sq_pos_of_pos hr₀
  let otherRoots : Finset ℝ :=
    (insert 0 (Finset.image (fun j : Fin k ↦ (c j) ^ 2) Finset.univ)).erase u₀
  have hε : ∃ ε > 0, ε ≤ u₀ / 2 ∧ ∀ r ∈ otherRoots, ε ≤ |r - u₀| := by
    by_cases hne : otherRoots.Nonempty
    · let m := otherRoots.inf' hne (fun r ↦ |r - u₀|)
      have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun r hr ↦
        abs_sub_pos.mpr (Finset.ne_of_mem_erase hr)
      exact ⟨min (u₀ / 2) (m / 2), lt_min (half_pos hu₀pos) (half_pos hm_pos), min_le_left _ _,
        fun r hr ↦ le_trans (min_le_right _ _)
          (le_trans (half_le_self hm_pos.le) (Finset.inf'_le _ hr))⟩
    · exact ⟨u₀ / 2, half_pos hu₀pos, le_rfl, fun r hr ↦ absurd ⟨r, hr⟩ hne⟩
  obtain ⟨ε, hεpos, hεle, hεsep⟩ := hε
  refine ⟨min (|c i| / 2) (ε / (3 * |c i|)), lt_min (half_pos hr₀) (div_pos hεpos (by positivity)),
    fun η hη hη0 hηlt ↦ ?_⟩
  have hnorm_lt : |‖η 0‖ ^ 2 - u₀| < ε := by
    have hsum : ‖η 0‖ + abs (c i) < 3 * abs (c i) := by
      linarith [lt_of_le_of_lt (le_abs_self (‖η 0‖ - abs (c i)))
        (lt_of_lt_of_le hηlt (min_le_left _ _))]
    have hsq : |‖η 0‖ ^ 2 - u₀| = abs (‖η 0‖ - |c i|) * (‖η 0‖ + |c i|) := by
      rw [show ‖η 0‖ ^ 2 - u₀ = (‖η 0‖ - |c i|) * (‖η 0‖ + |c i|) by dsimp only [u₀]; ring,
        abs_mul, abs_of_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) hr₀)]
    have hlt2 : abs (‖η 0‖ - |c i|) < ε / (3 * |c i|) := lt_of_lt_of_le hηlt (min_le_right _ _)
    rw [hsq]
    calc abs (‖η 0‖ - |c i|) * (‖η 0‖ + |c i|) < (ε / (3 * |c i|)) * (3 * |c i|) := by gcongr
      _ = ε := by field_simp [hr₀.ne']
  let P : ℝ → ℝ := fun x ↦ -2 * a * x * ∏ j : Fin k, (x - (c j) ^ 2)
  let Q : ℝ → ℝ := fun x ↦ -2 * a * x * ∏ j ∈ Finset.univ.erase i, (x - (c j) ^ 2)
  have hPcont : Continuous P := by fun_prop
  have hQcont : Continuous Q := by fun_prop
  have hPQ : ∀ x, P x = (x - u₀) * Q x := fun x ↦ by
    simp only [P, Q, u₀, sq_abs]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x - (c j) ^ 2) (Finset.mem_univ i)]; ring
  have hPne : ∀ x ∈ Ioo (u₀ - ε) (u₀ + ε), x ≠ u₀ → P x ≠ 0 := fun x hx hxu ↦ by
    have hxpos : x ≠ 0 := by linarith [hεle, hu₀pos, hx.1]
    have hprod : ∏ j : Fin k, (x - (c j) ^ 2) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ hz ↦ by
      have hxj : x = (c j) ^ 2 := sub_eq_zero.mp hz
      have hsep := hεsep _ (Finset.mem_erase.mpr ⟨fun h ↦ hxu (by rw [hxj, h]),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
      have hlt : |x - u₀| < ε := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [← hxj] at hsep; linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hxpos) hprod
  let u : ℝ → ℝ := fun t ↦ ‖η t‖ ^ 2
  have hu : ∀ t, HasDerivAt u (P (u t)) t := fun t ↦ hasDerivAt_norm_sq_of_polarFlowField hη t
  have hne_norm : ‖η 0‖ ≠ |c i| := sub_ne_zero.mp (abs_pos.mp hη0)
  have hu0ne : u 0 ≠ u₀ := fun heq ↦ hne_norm (le_antisymm
    (by nlinarith [norm_nonneg (η 0), hr₀, show ‖η 0‖ ^ 2 = |c i| ^ 2 from heq] : ‖η 0‖ ≤ |c i|)
    (by nlinarith [norm_nonneg (η 0), hr₀, show ‖η 0‖ ^ 2 = |c i| ^ 2 from heq] : |c i| ≤ ‖η 0‖))
  have hsqrt : ∀ {l : Filter ℝ}, Tendsto u l (𝓝 u₀) → Tendsto (fun t ↦ ‖η t‖) l (𝓝 |c i|) := by
    intro l ht
    have h1 : Tendsto (fun t ↦ Real.sqrt (u t)) l (𝓝 |c i|) := by
      simpa only [u₀, Real.sqrt_sq hr₀.le] using ht.sqrt
    exact h1.congr fun t ↦ Real.sqrt_sq (norm_nonneg (η t))
  rcases lt_or_gt_of_ne hu0ne with hbelow | habove
  · have hu0m : u 0 ∈ Ioo (u₀ - ε) u₀ := ⟨by linarith [abs_lt.mp hnorm_lt], hbelow⟩
    rcases continuous_const_sign_on_Ioo hPcont hu0m
        (fun x hx ↦ hPne x ⟨hx.1, lt_trans hx.2 (by linarith)⟩ hx.2.ne) with hpos | hneg
    · let ht := hsqrt (scalar_ode_interval_forward (by linarith : u₀ - ε < u₀)
        hPcont hQcont hPQ hpos hu hu0m).2.2
      exact ⟨not_periodic_of_tendsto_norm hne_norm (.inl ht), .inl ht⟩
    · let ht := hsqrt (scalar_ode_interval_backward (by linarith : u₀ - ε < u₀)
        hPcont hQcont hPQ hneg hu hu0m).2.2
      exact ⟨not_periodic_of_tendsto_norm hne_norm (.inr ht), .inr ht⟩
  · have hu0m : u 0 ∈ Ioo u₀ (u₀ + ε) := ⟨habove, by linarith [abs_lt.mp hnorm_lt]⟩
    rcases continuous_const_sign_on_Ioo hPcont hu0m
        (fun x hx ↦ hPne x ⟨lt_trans (by linarith) hx.1, hx.2⟩ hx.1.ne') with hpos | hneg
    · let ht := hsqrt (scalar_ode_interval_upper_backward (by linarith : u₀ < u₀ + ε)
        hPcont hQcont hPQ hpos hu hu0m).2.2
      exact ⟨not_periodic_of_tendsto_norm hne_norm (.inr ht), .inr ht⟩
    · let ht := hsqrt (scalar_ode_interval_upper_forward (by linarith : u₀ < u₀ + ε)
        hPcont hQcont hPQ hneg hu hu0m).2.2
      exact ⟨not_periodic_of_tendsto_norm hne_norm (.inl ht), .inl ht⟩

/-! ### Example 3: Polynomial PolarGame operator and box constraint -/

/-- Auxiliary polynomial `\psi(x, y) = \frac{1}{16} a x (-1 + x^2 + y^2) (-9 + 16 x^2 + 16 y^2)`
from Example 3. -/
@[expose] noncomputable def polarGamePsi (a x y : ℝ) : ℝ :=
  (1 / 16) * a * x * (-1 + x ^ 2 + y ^ 2) * (-9 + 16 * x ^ 2 + 16 * y ^ 2)

theorem polarGamePsi_def (a x y : ℝ) :
    polarGamePsi a x y =
      (1 / 16) * a * x * (-1 + x ^ 2 + y ^ 2) * (-9 + 16 * x ^ 2 + 16 * y ^ 2) := rfl

/-- Polynomial operator `F(z) = (\psi(x, y) - y, \psi(y, x) + x)` on `ℝ²`
from Example 3. -/
@[expose] noncomputable def polarGameOp (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[polarGamePsi a (z 0) (z 1) - z 1, polarGamePsi a (z 1) (z 0) + z 0]

theorem polarGameOp_def (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarGameOp a z = !₂[polarGamePsi a (z 0) (z 1) - z 1, polarGamePsi a (z 1) (z 0) + z 0] :=
  rfl

@[simp] theorem polarGameOp_apply_zero (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarGameOp a z 0 = polarGamePsi a (z 0) (z 1) - z 1 := rfl

@[simp] theorem polarGameOp_apply_one (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarGameOp a z 1 = polarGamePsi a (z 1) (z 0) + z 0 := rfl

/-- Box constraint set `\{z \in \mathbb{R}^2 : \|z\|_\infty \le 11/10\}`
from Example 3. -/
@[expose] def polarGameBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 0| ≤ 11 / 10 ∧ |z 1| ≤ 11 / 10}

@[simp] theorem mem_polarGameBox_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ polarGameBox ↔ |z 0| ≤ 11 / 10 ∧ |z 1| ≤ 11 / 10 := Iff.rfl

theorem convex_polarGameBox : Convex ℝ polarGameBox := by
  have hcoord : ∀ (c₁ c₂ s t : ℝ), |c₁| ≤ 11 / 10 → |c₂| ≤ 11 / 10 → 0 ≤ s → 0 ≤ t →
      s + t = 1 → |s * c₁ + t * c₂| ≤ 11 / 10 := fun c₁ c₂ s t hc₁ hc₂ hs ht hst ↦
    calc |s * c₁ + t * c₂| ≤ |s * c₁| + |t * c₂| := abs_add_le _ _
      _ = s * |c₁| + t * |c₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (11 / 10) + t * (11 / 10) := by gcongr
      _ = 11 / 10 := by rw [← add_mul, hst, one_mul]
  intro x hx y hy s t hs ht hst
  rw [mem_polarGameBox_iff] at hx hy ⊢
  exact ⟨by simpa using hcoord (x 0) (y 0) s t hx.1 hy.1 hs ht hst,
    by simpa using hcoord (x 1) (y 1) s t hx.2 hy.2 hs ht hst⟩

theorem polarGameBox_nonempty : polarGameBox.Nonempty :=
  ⟨0, by simp [mem_polarGameBox_iff]; norm_num⟩

private noncomputable def polarRadialPoly (a s : ℝ) : ℝ := a * (s - 1) * (s - 9 / 16)
private noncomputable def polarRadialPolyDeriv (a s : ℝ) : ℝ := a * (2 * s - 25 / 16)

private lemma hasDerivAt_polarRadialPoly (a s : ℝ) :
    HasDerivAt (polarRadialPoly a) (polarRadialPolyDeriv a s) s := by
  have hd := (((hasDerivAt_pow 2 s).sub ((hasDerivAt_id s).const_mul (25 / 16))).add
    (hasDerivAt_const s (9 / 16))).const_mul a
  have hd' : HasDerivAt (fun y : ℝ ↦ a * (y ^ 2 - 25 / 16 * y + 9 / 16))
      (polarRadialPolyDeriv a s) s :=
    (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)).congr_deriv
      (by dsimp only [polarRadialPolyDeriv]; ring)
  exact hd'.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    dsimp only [polarRadialPoly]; ring)

/-- Polar decomposition `polarGameOp a z = a (‖z‖^2 - 1)(‖z‖^2 - 9/16) • z - rot90 z`. -/
theorem polarGameOp_eq_smul_sub_rot90 (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarGameOp a z = (a * (‖z‖ ^ 2 - 1) * (‖z‖ ^ 2 - 9 / 16)) • z - rot90 z := by
  have hnsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  apply vec2_ext <;> simp [polarGameOp, polarGamePsi, hnsq] <;> ring

@[simp] theorem polarGameOp_zero (a : ℝ) : polarGameOp a 0 = 0 := by
  rw [polarGameOp_eq_smul_sub_rot90]; simp [rot90]

theorem inner_polarGameOp_self (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪polarGameOp a z, z⟫_ℝ = a * ‖z‖ ^ 2 * (‖z‖ ^ 2 - 1) * (‖z‖ ^ 2 - 9 / 16) := by
  rw [polarGameOp_eq_smul_sub_rot90, inner_sub_left, real_inner_smul_left, inner_rot90_self,
    sub_zero, real_inner_self_eq_norm_sq]; ring

theorem inner_polarGameOp_rot90 (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪polarGameOp a z, rot90 z⟫_ℝ = -‖z‖ ^ 2 := by
  rw [polarGameOp_eq_smul_sub_rot90, inner_sub_left, real_inner_smul_left, inner_self_rot90,
    mul_zero, zero_sub, real_inner_self_eq_norm_sq, norm_sq_rot90]

theorem norm_sq_polarGameOp (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖polarGameOp a z‖ ^ 2 = ((a * (‖z‖ ^ 2 - 1) * (‖z‖ ^ 2 - 9 / 16)) ^ 2 + 1) * ‖z‖ ^ 2 := by
  rw [polarGameOp_eq_smul_sub_rot90, norm_sub_sq_real, real_inner_smul_left, inner_self_rot90,
    mul_zero, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_rot90]
  ring

/-- For every `a : ℝ`, the unique zero of `polarGameOp a` is the origin `0`. -/
theorem polarGameOp_eq_zero_iff (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarGameOp a z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ polarGameOp_zero a⟩
  have hinner : ⟪polarGameOp a z, rot90 z⟫_ℝ = 0 := by rw [hz, inner_zero_left]
  rwa [inner_polarGameOp_rot90, neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hinner

/-! ### Radial ODE, exponential attraction/repulsion, and limit cycles for Example 3 -/

/-- Exact radial derivative along any solution `z` of `z' = -polarGameOp a (z t)`:
`d/dt (‖z t‖^2) = -2 a ‖z t‖^2 (‖z t‖^2 - 1)(‖z t‖^2 - 9/16)`. -/
theorem hasDerivAt_norm_sq_neg_polarGameOp {a : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ t, HasDerivAt z (-polarGameOp a (z t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖z s‖ ^ 2)
      (-2 * a * ‖z t‖ ^ 2 * (‖z t‖ ^ 2 - 1) * (‖z t‖ ^ 2 - 9 / 16)) t := by
  have heq : 2 * ⟪z t, -polarGameOp a (z t)⟫_ℝ =
      -2 * a * ‖z t‖ ^ 2 * (‖z t‖ ^ 2 - 1) * (‖z t‖ ^ 2 - 9 / 16) := by
    rw [inner_neg_right, real_inner_comm, inner_polarGameOp_self]; ring
  simpa only [heq] using (hz t).norm_sq

theorem radialDeriv_neg_polarGameOp_neg_inner {a r : ℝ} (ha : 0 < a) (hr0 : 0 < r)
    (hr1 : r < 3 / 4) : -2 * a * r ^ 2 * (r ^ 2 - 1) * (r ^ 2 - 9 / 16) < 0 := by
  have hp := mul_pos (mul_pos (mul_pos ha (sq_pos_of_pos hr0))
    (by nlinarith : 0 < 1 - r ^ 2)) (by nlinarith : 0 < 9 / 16 - r ^ 2)
  linarith

theorem radialDeriv_neg_polarGameOp_pos_mid {a r : ℝ} (ha : 0 < a) (hr0 : 3 / 4 < r)
    (hr1 : r < 1) : 0 < -2 * a * r ^ 2 * (r ^ 2 - 1) * (r ^ 2 - 9 / 16) := by
  have hp := mul_pos (mul_pos (mul_pos ha (sq_pos_of_pos (by linarith : 0 < r)))
    (by nlinarith : 0 < 1 - r ^ 2)) (by nlinarith : 0 < r ^ 2 - 9 / 16)
  linarith

theorem radialDeriv_neg_polarGameOp_neg_outer {a r : ℝ} (ha : 0 < a) (hr1 : 1 < r) :
    -2 * a * r ^ 2 * (r ^ 2 - 1) * (r ^ 2 - 9 / 16) < 0 := by
  have hp := mul_pos (mul_pos (mul_pos ha (sq_pos_of_pos (by linarith : 0 < r)))
    (by nlinarith : 0 < r ^ 2 - 1)) (by nlinarith : 0 < r ^ 2 - 9 / 16)
  linarith

theorem hasDerivAt_polarCircularOrbit_neg_polarGameOp_one (a t : ℝ) :
    HasDerivAt (polarCircularOrbit 1 (-1)) (-polarGameOp a (polarCircularOrbit 1 (-1) t)) t := by
  have hn : ‖polarCircularOrbit 1 (-1) t‖ ^ 2 = 1 := by rw [norm_sq_polarCircularOrbit, one_pow]
  refine (hasDerivAt_polarCircularOrbit 1 (-1) t).congr_deriv ?_
  rw [polarGameOp_eq_smul_sub_rot90, hn, sub_self, mul_zero, zero_mul, zero_smul, zero_sub,
    neg_neg]
  apply vec2_ext <;> simp

theorem hasDerivAt_polarCircularOrbit_neg_polarGameOp_three_quarters (a t : ℝ) :
    HasDerivAt (polarCircularOrbit (3 / 4) (-1))
      (-polarGameOp a (polarCircularOrbit (3 / 4) (-1) t)) t := by
  have hn : ‖polarCircularOrbit (3 / 4) (-1) t‖ ^ 2 = 9 / 16 := by
    rw [norm_sq_polarCircularOrbit]; norm_num
  refine (hasDerivAt_polarCircularOrbit (3 / 4) (-1) t).congr_deriv ?_
  rw [polarGameOp_eq_smul_sub_rot90, hn, sub_self, mul_zero, zero_smul, zero_sub, neg_neg]
  apply vec2_ext <;> simp

theorem neg_polarGameOp_orbit_one_ne_zero (a t : ℝ) :
    -polarGameOp a (polarCircularOrbit 1 (-1) t) ≠ 0 := fun h ↦ by
  have hn := congrArg norm ((polarGameOp_eq_zero_iff a _).mp (neg_eq_zero.mp h))
  rw [norm_polarCircularOrbit zero_le_one, norm_zero] at hn; norm_num at hn

theorem neg_polarGameOp_orbit_three_quarters_ne_zero (a t : ℝ) :
    -polarGameOp a (polarCircularOrbit (3 / 4) (-1) t) ≠ 0 := fun h ↦ by
  have hn := congrArg norm ((polarGameOp_eq_zero_iff a _).mp (neg_eq_zero.mp h))
  rw [norm_polarCircularOrbit (by norm_num), norm_zero] at hn; norm_num at hn

private noncomputable def ex3RadialP (a u : ℝ) : ℝ := -2 * a * u * (u - 1) * (u - 9 / 16)
private noncomputable def ex3RadialQ1 (a u : ℝ) : ℝ := -2 * a * u * (u - 9 / 16)
private noncomputable def ex3RadialQ916 (a u : ℝ) : ℝ := -2 * a * u * (u - 1)

private lemma continuous_ex3RadialP (a : ℝ) : Continuous (ex3RadialP a) := by
  unfold ex3RadialP; fun_prop
private lemma continuous_ex3RadialQ1 (a : ℝ) : Continuous (ex3RadialQ1 a) := by
  unfold ex3RadialQ1; fun_prop
private lemma continuous_ex3RadialQ916 (a : ℝ) : Continuous (ex3RadialQ916 a) := by
  unfold ex3RadialQ916; fun_prop

private lemma ex3RadialP_pos_mid {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (9 / 16 : ℝ) 1) :
    0 < ex3RadialP a x := by
  have hp := mul_pos (mul_pos (mul_pos ha (by linarith [hx.1] : 0 < x)) (sub_pos.mpr hx.2))
    (sub_pos.mpr hx.1)
  unfold ex3RadialP; linarith

private lemma tendsto_norm_sq_to_norm {z : ℝ → EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    {l : Filter ℝ} (ht : Tendsto (fun t ↦ ‖z t‖ ^ 2) l (𝓝 (r ^ 2))) :
    Tendsto (fun t ↦ ‖z t‖) l (𝓝 r) := by
  have h1 := ht.sqrt; rw [Real.sqrt_sq hr] at h1
  exact h1.congr fun t ↦ Real.sqrt_sq (norm_nonneg (z t))

private lemma norm_sq_lt_iff {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    ‖v‖ ^ 2 < r ^ 2 ↔ ‖v‖ < r :=
  ⟨fun _ ↦ by by_contra h; push Not at h; nlinarith [norm_nonneg v],
    fun _ ↦ by nlinarith [hr, norm_nonneg v]⟩

private lemma lt_norm_sq_iff {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 < ‖v‖ ^ 2 ↔ r < ‖v‖ :=
  ⟨fun _ ↦ by by_contra h; push Not at h; nlinarith [norm_nonneg v],
    fun _ ↦ by nlinarith [hr, norm_nonneg v]⟩

private lemma le_norm_sq_iff {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 ≤ ‖v‖ ^ 2 ↔ r ≤ ‖v‖ :=
  ⟨fun _ ↦ by by_contra h; push Not at h; nlinarith [norm_nonneg v],
    fun _ ↦ by nlinarith [hr, norm_nonneg v]⟩

/-- Exponential attraction to the limit cycle `‖z‖ = 1` from the outer basin `1 < ‖z 0‖`. -/
theorem exp_attract_neg_polarGameOp_outer {a : ℝ} (ha : 0 < a)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz : ∀ t, HasDerivAt z (-polarGameOp a (z t)) t)
    (hz0 : 1 < ‖z 0‖) :
    (∀ t ≥ 0, 1 < ‖z t‖ ∧ ‖z t‖ ^ 2 - 1 ≤ (‖z 0‖ ^ 2 - 1) * Real.exp (-(7 / 8 * a) * t)) ∧
      Tendsto (fun t ↦ ‖z t‖) atTop (𝓝 1) := by
  let u : ℝ → ℝ := fun t ↦ ‖z t‖ ^ 2
  have hu : ∀ t, HasDerivAt u (ex3RadialP a (u t)) t := fun t ↦
    hasDerivAt_norm_sq_neg_polarGameOp hz t
  have hu0 : 1 < u 0 := by simpa [u] using (lt_norm_sq_iff zero_le_one).mpr hz0
  have hPneg : ∀ x ∈ Ioo 1 (u 0 + 1), ex3RadialP a x < 0 := fun x hx ↦ by
    have hp := mul_pos (mul_pos (mul_pos ha (by linarith [hx.1] : 0 < x)) (sub_pos.mpr hx.1))
      (by linarith [hx.1] : 0 < x - 9 / 16)
    unfold ex3RadialP; linarith
  obtain ⟨hstay, _, htend⟩ := scalar_ode_interval_upper_forward (by linarith : 1 < u 0 + 1)
    (continuous_ex3RadialP a) (continuous_ex3RadialQ1 a)
    (fun x ↦ by unfold ex3RadialP ex3RadialQ1; ring) hPneg hu ⟨hu0, by linarith⟩
  refine ⟨fun t ht ↦ ⟨(lt_norm_sq_iff zero_le_one).mp (by simpa [u] using (hstay t ht).1),
    exp_decay_forward (f := fun t ↦ u t - 1) (f' := fun t ↦ ex3RadialP a (u t)) (fun t ht ↦ by
      have hut := (hstay t ht).1; have hsub : 0 < u t - 1 := sub_pos.mpr hut
      refine ⟨(hu t).sub_const 1, ?_⟩
      calc ex3RadialP a (u t) = -(2 * a * (u t - 1) * (u t * (u t - 9 / 16))) := by
            unfold ex3RadialP; ring
        _ ≤ -(2 * a * (u t - 1) * (7 / 16)) :=
          neg_le_neg (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
        _ = -(7 / 8 * a) * (u t - 1) := by ring) t ht⟩,
    tendsto_norm_sq_to_norm zero_le_one (by simpa using htend)⟩

/-- Exponential attraction to `‖z‖ = 1` from the inner basin `3/4 < r₁ ≤ ‖z 0‖ < 1`. -/
theorem exp_attract_neg_polarGameOp_inner {a r₁ : ℝ} (ha : 0 < a) (hr₁ : 3 / 4 < r₁)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz : ∀ t, HasDerivAt z (-polarGameOp a (z t)) t)
    (hz0l : r₁ ≤ ‖z 0‖) (hz0u : ‖z 0‖ < 1) :
    (∀ t ≥ 0, r₁ ≤ ‖z t‖ ∧ ‖z t‖ < 1 ∧ 1 - ‖z t‖ ^ 2 ≤ (1 - ‖z 0‖ ^ 2) *
        Real.exp (-(2 * a * r₁ ^ 2 * (r₁ ^ 2 - 9 / 16)) * t)) ∧
      Tendsto (fun t ↦ ‖z t‖) atTop (𝓝 1) := by
  let u : ℝ → ℝ := fun t ↦ ‖z t‖ ^ 2
  have hu : ∀ t, HasDerivAt u (ex3RadialP a (u t)) t := fun t ↦
    hasDerivAt_norm_sq_neg_polarGameOp hz t
  have hr₁pos : 0 < r₁ := by linarith
  have hu0l : r₁ ^ 2 ≤ u 0 := (le_norm_sq_iff hr₁pos.le).mpr hz0l
  have hu0u : u 0 < 1 := by simpa [u] using (norm_sq_lt_iff zero_le_one).mpr hz0u
  obtain ⟨hstay, hstrict, htend⟩ := scalar_ode_interval_forward (by norm_num : (9 : ℝ) / 16 < 1)
    (continuous_ex3RadialP a) (continuous_ex3RadialQ1 a)
    (fun x ↦ by unfold ex3RadialP ex3RadialQ1; ring) (fun x hx ↦ ex3RadialP_pos_mid ha hx)
    hu ⟨lt_of_lt_of_le (by nlinarith : 9 / 16 < r₁ ^ 2) hu0l, hu0u⟩
  have hstay' : ∀ t ≥ 0, r₁ ≤ ‖z t‖ ∧ ‖z t‖ < 1 := fun t ht ↦
    ⟨(le_norm_sq_iff hr₁pos.le).mp (le_trans hu0l (hstrict.monotoneOn (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr ht) ht)), (norm_sq_lt_iff zero_le_one).mp (by simpa [u] using (hstay t ht).2)⟩
  refine ⟨fun t ht ↦ ⟨(hstay' t ht).1, (hstay' t ht).2,
    exp_decay_forward (f := fun t ↦ 1 - u t) (f' := fun t ↦ -ex3RadialP a (u t)) (fun t ht ↦ by
      have hr₁le : r₁ ^ 2 ≤ u t := by simpa [u] using (le_norm_sq_iff hr₁pos.le).mpr (hstay' t ht).1
      have hsub : 0 < 1 - u t := sub_pos.mpr (hstay t ht).2
      have h1 : r₁ ^ 2 * (r₁ ^ 2 - 9 / 16) ≤ u t * (u t - 9 / 16) :=
        mul_le_mul hr₁le (by linarith) (by nlinarith) (by positivity)
      refine ⟨((hasDerivAt_const t 1).sub (hu t)).congr_deriv (by simp), ?_⟩
      calc -ex3RadialP a (u t) = -(2 * a * (1 - u t) * (u t * (u t - 9 / 16))) := by
            unfold ex3RadialP; ring
        _ ≤ -(2 * a * (1 - u t) * (r₁ ^ 2 * (r₁ ^ 2 - 9 / 16))) :=
          neg_le_neg (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ = -(2 * a * r₁ ^ 2 * (r₁ ^ 2 - 9 / 16)) * (1 - u t) := by ring) t ht⟩,
    tendsto_norm_sq_to_norm zero_le_one (by simpa using htend)⟩

/-- Exponential repulsion from `‖z‖ = 3/4` on `(3/4, 1)` (exponential decay as `t → -∞`). -/
theorem exp_repel_neg_polarGameOp_above {a : ℝ} (ha : 0 < a)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz : ∀ t, HasDerivAt z (-polarGameOp a (z t)) t)
    (hz0l : 3 / 4 < ‖z 0‖) (hz0u : ‖z 0‖ < 1) :
    (∀ t ≤ 0, 3 / 4 < ‖z t‖ ∧ ‖z t‖ < 1 ∧ ‖z t‖ ^ 2 - 9 / 16 ≤ (‖z 0‖ ^ 2 - 9 / 16) *
        Real.exp ((2 * a * (9 / 16) * (1 - ‖z 0‖ ^ 2)) * t)) ∧
      Tendsto (fun t ↦ ‖z t‖) atBot (𝓝 (3 / 4)) := by
  let u : ℝ → ℝ := fun t ↦ ‖z t‖ ^ 2
  have hu : ∀ t, HasDerivAt u (ex3RadialP a (u t)) t := fun t ↦
    hasDerivAt_norm_sq_neg_polarGameOp hz t
  have hu0l : 9 / 16 < u 0 := by
    simpa [u, show (9 : ℝ) / 16 = (3 / 4) ^ 2 by norm_num] using
      (lt_norm_sq_iff (by norm_num)).mpr hz0l
  have hu0u : u 0 < 1 := by simpa [u] using (norm_sq_lt_iff zero_le_one).mpr hz0u
  obtain ⟨hstay, hstrict, htend⟩ := scalar_ode_interval_upper_backward
    (by norm_num : (9 : ℝ) / 16 < 1) (continuous_ex3RadialP a) (continuous_ex3RadialQ916 a)
    (fun x ↦ by unfold ex3RadialP ex3RadialQ916; ring) (fun x hx ↦ ex3RadialP_pos_mid ha hx)
    hu ⟨hu0l, hu0u⟩
  refine ⟨fun t ht ↦ ?_, tendsto_norm_sq_to_norm (by norm_num) (by
    simpa [show ((3 : ℝ) / 4) ^ 2 = 9 / 16 by norm_num] using htend)⟩
  have hexp0 := exp_decay_forward (f := fun s ↦ u (-s) - 9 / 16)
      (f' := fun s ↦ -ex3RadialP a (u (-s))) (fun s hs ↦ by
    have hstay_s := hstay (-s) (neg_nonpos.mpr hs)
    have hmono_s : u (-s) ≤ u 0 := hstrict.monotoneOn (mem_Iic.mpr (neg_nonpos.mpr hs))
      (mem_Iic.mpr le_rfl) (neg_nonpos.mpr hs)
    have hsub1 : 0 ≤ 1 - u 0 := sub_nonneg.mpr hu0u.le
    have hsub2 : 0 < u (-s) - 9 / 16 := sub_pos.mpr hstay_s.1
    have h1 : 9 / 16 * (1 - u 0) ≤ u (-s) * (1 - u (-s)) :=
      mul_le_mul hstay_s.1.le (by linarith [hmono_s]) hsub1 (by positivity)
    refine ⟨(((hu (-s)).comp s (hasDerivAt_neg s)).sub_const (9 / 16)).congr_deriv (by simp), ?_⟩
    calc -ex3RadialP a (u (-s)) =
          -(2 * a * (u (-s) - 9 / 16) * (u (-s) * (1 - u (-s)))) := by unfold ex3RadialP; ring
      _ ≤ -(2 * a * (u (-s) - 9 / 16) * (9 / 16 * (1 - u 0))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = -(2 * a * (9 / 16) * (1 - u 0)) * (u (-s) - 9 / 16) := by ring)
    (-t) (neg_nonneg.mpr ht)
  simp only [neg_neg, neg_zero, neg_mul, mul_neg] at hexp0
  exact ⟨(lt_norm_sq_iff (by norm_num)).mp (by
    simpa [u, show ((3 : ℝ) / 4) ^ 2 = 9 / 16 by norm_num] using (hstay t ht).1),
    (norm_sq_lt_iff zero_le_one).mp (by simpa [u] using (hstay t ht).2), hexp0⟩

/-- Exponential repulsion from `‖z‖ = 3/4` on `(0, 3/4)` (exponential decay as `t → -∞`). -/
theorem exp_repel_neg_polarGameOp_below {a r₁ : ℝ} (ha : 0 < a) (hr₁ : 0 < r₁)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz : ∀ t, HasDerivAt z (-polarGameOp a (z t)) t)
    (hz0l : r₁ ≤ ‖z 0‖) (hz0u : ‖z 0‖ < 3 / 4) :
    (∀ t ≤ 0, r₁ ≤ ‖z t‖ ∧ ‖z t‖ < 3 / 4 ∧ 9 / 16 - ‖z t‖ ^ 2 ≤ (9 / 16 - ‖z 0‖ ^ 2) *
        Real.exp ((2 * a * r₁ ^ 2 * (1 - 9 / 16)) * t)) ∧
      Tendsto (fun t ↦ ‖z t‖) atBot (𝓝 (3 / 4)) := by
  let u : ℝ → ℝ := fun t ↦ ‖z t‖ ^ 2
  have hu : ∀ t, HasDerivAt u (ex3RadialP a (u t)) t := fun t ↦
    hasDerivAt_norm_sq_neg_polarGameOp hz t
  have hu0l : r₁ ^ 2 ≤ u 0 := (le_norm_sq_iff hr₁.le).mpr hz0l
  have hu0u : u 0 < 9 / 16 := by
    simpa [u, show (9 : ℝ) / 16 = (3 / 4) ^ 2 by norm_num] using
      (norm_sq_lt_iff (by norm_num)).mpr hz0u
  have hPneg : ∀ x ∈ Ioo 0 (9 / 16 : ℝ), ex3RadialP a x < 0 := fun x hx ↦ by
    have hp := mul_pos (mul_pos (mul_pos ha hx.1) (by linarith [hx.2] : 0 < 1 - x))
      (sub_pos.mpr hx.2)
    unfold ex3RadialP; linarith
  obtain ⟨hstay, hanti, htend⟩ := scalar_ode_interval_backward (by norm_num : (0 : ℝ) < 9 / 16)
    (continuous_ex3RadialP a) (continuous_ex3RadialQ916 a)
    (fun x ↦ by unfold ex3RadialP ex3RadialQ916; ring) hPneg hu
    ⟨lt_of_lt_of_le (sq_pos_of_pos hr₁) hu0l, hu0u⟩
  have hstay' : ∀ t ≤ 0, r₁ ≤ ‖z t‖ ∧ ‖z t‖ < 3 / 4 := fun t ht ↦
    ⟨(le_norm_sq_iff hr₁.le).mp (le_trans hu0l (hanti.antitoneOn (mem_Iic.mpr ht)
      (mem_Iic.mpr le_rfl) ht)), (norm_sq_lt_iff (by norm_num)).mp (by
        simpa [u, show ((3 : ℝ) / 4) ^ 2 = 9 / 16 by norm_num] using (hstay t ht).2)⟩
  refine ⟨fun t ht ↦ ?_, tendsto_norm_sq_to_norm (by norm_num) (by
    simpa [show ((3 : ℝ) / 4) ^ 2 = 9 / 16 by norm_num] using htend)⟩
  have hexp0 := exp_decay_forward (f := fun s ↦ 9 / 16 - u (-s))
      (f' := fun s ↦ ex3RadialP a (u (-s))) (fun s hs ↦ by
    have hr₁le : r₁ ^ 2 ≤ u (-s) := by
      simpa [u] using (le_norm_sq_iff hr₁.le).mpr (hstay' (-s) (neg_nonpos.mpr hs)).1
    have hsub : 0 < 9 / 16 - u (-s) := sub_pos.mpr (hstay (-s) (neg_nonpos.mpr hs)).2
    have h1 : r₁ ^ 2 * (1 - 9 / 16) ≤ u (-s) * (1 - u (-s)) :=
      mul_le_mul hr₁le (by linarith) (by norm_num) (by positivity)
    refine ⟨((hasDerivAt_const s (9 / 16)).sub
      ((hu (-s)).comp s (hasDerivAt_neg s))).congr_deriv (by simp), ?_⟩
    calc ex3RadialP a (u (-s)) =
          -(2 * a * (9 / 16 - u (-s)) * (u (-s) * (1 - u (-s)))) := by unfold ex3RadialP; ring
      _ ≤ -(2 * a * (9 / 16 - u (-s)) * (r₁ ^ 2 * (1 - 9 / 16))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = -(2 * a * r₁ ^ 2 * (1 - 9 / 16)) * (9 / 16 - u (-s)) := by ring)
    (-t) (neg_nonneg.mpr ht)
  simp only [neg_neg, neg_zero, neg_mul, mul_neg] at hexp0
  exact ⟨(hstay' t ht).1, (hstay' t ht).2, hexp0⟩

/-- `-polarGameOp a` has an attracting limit cycle at radius `1` for every `a > 0`. -/
theorem hasLimitCycleAtRadius_neg_polarGameOp_one {a : ℝ} (ha : 0 < a) :
    HasLimitCycleAtRadius (fun z ↦ -polarGameOp a z) 1 := by
  refine ⟨zero_lt_one, ⟨polarCircularOrbit 1 (-1), 2 * Real.pi, Real.two_pi_pos,
    hasDerivAt_polarCircularOrbit_neg_polarGameOp_one a,
    fun t ↦ norm_polarCircularOrbit zero_le_one _ t, fun t ↦ by
      simpa [abs_neg, abs_one] using polarCircularOrbit_periodic (ω := -1) (by norm_num) 1 t,
    neg_polarGameOp_orbit_one_ne_zero a⟩, ⟨1 / 4, by norm_num, fun η hη h0 hlt ↦ ?_⟩⟩
  have hne : ‖η 0‖ ≠ 1 := fun h ↦ by simp [h] at h0
  have htend : Tendsto (fun t ↦ ‖η t‖) atTop (𝓝 1) := by
    rcases lt_or_gt_of_ne hne with hlt1 | hgt1
    · exact (exp_attract_neg_polarGameOp_inner ha
        (by linarith [(abs_sub_lt_iff.mp hlt).2]) hη le_rfl hlt1).2
    · exact (exp_attract_neg_polarGameOp_outer ha hη hgt1).2
  exact ⟨not_periodic_of_tendsto_norm hne (Or.inl htend), Or.inl htend⟩

/-- `-polarGameOp a` has a repelling limit cycle at radius `3 / 4` for every `a > 0`. -/
theorem hasLimitCycleAtRadius_neg_polarGameOp_three_quarters {a : ℝ} (ha : 0 < a) :
    HasLimitCycleAtRadius (fun z ↦ -polarGameOp a z) (3 / 4) := by
  refine ⟨by norm_num, ⟨polarCircularOrbit (3 / 4) (-1), 2 * Real.pi, Real.two_pi_pos,
    hasDerivAt_polarCircularOrbit_neg_polarGameOp_three_quarters a,
    fun t ↦ norm_polarCircularOrbit (by norm_num) _ t, fun t ↦ by
      simpa [abs_neg, abs_one] using polarCircularOrbit_periodic (ω := -1) (by norm_num) (3 / 4) t,
    neg_polarGameOp_orbit_three_quarters_ne_zero a⟩, ⟨1 / 4, by norm_num, fun η hη h0 hlt ↦ ?_⟩⟩
  have hne : ‖η 0‖ ≠ 3 / 4 := fun h ↦ by simp [h] at h0
  have htend : Tendsto (fun t ↦ ‖η t‖) atBot (𝓝 (3 / 4)) := by
    rcases lt_or_gt_of_ne hne with hlt34 | hgt34
    · exact (exp_repel_neg_polarGameOp_below ha
        (by linarith [(abs_sub_lt_iff.mp hlt).2] : (0 : ℝ) < ‖η 0‖) hη le_rfl hlt34).2
    · exact (exp_repel_neg_polarGameOp_above ha hη hgt34
        (by linarith [(abs_sub_lt_iff.mp hlt).1])).2
  exact ⟨not_periodic_of_tendsto_norm hne (Or.inr htend), Or.inr htend⟩

/-- `polarGameOp a` has a limit cycle at radius `1` for every `a > 0`. -/
theorem hasLimitCycleAtRadius_polarGameOp_one {a : ℝ} (ha : 0 < a) :
    HasLimitCycleAtRadius (polarGameOp a) 1 := by
  simpa using (hasLimitCycleAtRadius_neg_polarGameOp_one ha).neg

/-- `polarGameOp a` has a limit cycle at radius `3 / 4` for every `a > 0`. -/
theorem hasLimitCycleAtRadius_polarGameOp_three_quarters {a : ℝ} (ha : 0 < a) :
    HasLimitCycleAtRadius (polarGameOp a) (3 / 4) := by
  simpa using (hasLimitCycleAtRadius_neg_polarGameOp_three_quarters ha).neg

/-! ### Exact weak Minty parameter `ρ` on `polarGameBox` -/

/-- Exact weak Minty variational inequality parameter
`\rho = \frac{-49 a / 1024}{(-49 a / 1024)^2 + 1}` for Example 3. -/
@[expose] noncomputable def polarGameRho (a : ℝ) : ℝ :=
  (-49 * a / 1024) / ((-49 * a / 1024) ^ 2 + 1)

theorem polarGameRho_def (a : ℝ) :
    polarGameRho a = (-49 * a / 1024) / ((-49 * a / 1024) ^ 2 + 1) := rfl

theorem polarGameRho_neg {a : ℝ} (ha : 0 < a) : polarGameRho a < 0 := by
  rw [polarGameRho_def]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Global weak Minty inequality for `polarGameOp a` at `z^\star = 0` for `0 ≤ a ≤ 1024 / 49`. -/
theorem polarGame_weakMinty_global {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1024 / 49)
    (z : EuclideanSpace ℝ (Fin 2)) :
    polarGameRho a * ‖polarGameOp a z‖ ^ 2 ≤ ⟪polarGameOp a z, z - 0⟫_ℝ := by
  rw [sub_zero, inner_polarGameOp_self, norm_sq_polarGameOp, polarGameRho_def]
  set s := ‖z‖ ^ 2; set m := -49 * a / 1024; set f := a * (s - 1) * (s - 9 / 16)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < m ^ 2 + 1), ← sub_nonneg]
  rw [show (a * s * (s - 1) * (s - 9 / 16)) * (m ^ 2 + 1) - m * ((f ^ 2 + 1) * s) =
      s * (f - m) * (1 - m * f) by simp only [f]; ring]
  have hfm : 0 ≤ f - m := by
    rw [show f - m = a * (s - 25 / 32) ^ 2 by simp only [f, m]; ring]
    exact mul_nonneg ha0 (sq_nonneg _)
  have h1mf : 0 ≤ 1 - m * f := by
    have hm0 : m ≤ 0 := by simp [m]; linarith
    have hmabs : -1 ≤ m := by simp [m]; linarith
    by_cases hf : 0 ≤ f
    · exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg hm0 hf) zero_le_one)
    · nlinarith
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hfm) h1mf

/-- Equality in the weak Minty inequality is attained at `(5/8, 5/8) ∈ polarGameBox`. -/
theorem polarGame_weakMinty_eq_at_witness (a : ℝ) :
    let w : EuclideanSpace ℝ (Fin 2) := !₂[5 / 8, 5 / 8]
    w ∈ polarGameBox ∧ polarGameOp a w ≠ 0 ∧
      polarGameRho a * ‖polarGameOp a w‖ ^ 2 = ⟪polarGameOp a w, w - 0⟫_ℝ := by
  intro w
  have hwne : w ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; norm_num [w] at h0
  have hwsq : ‖w‖ ^ 2 = 25 / 32 := by rw [norm_sq_vec2]; norm_num
  have hfeq : a * (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 9 / 16) = -49 * a / 1024 := by rw [hwsq]; ring
  refine ⟨by rw [mem_polarGameBox_iff]; norm_num [w], mt (polarGameOp_eq_zero_iff a w).mp hwne, ?_⟩
  rw [sub_zero, inner_polarGameOp_self, norm_sq_polarGameOp, polarGameRho_def, hfeq, hwsq]
  set m := -49 * a / 1024; have hm2 : m ^ 2 + 1 ≠ 0 := by positivity
  calc m / (m ^ 2 + 1) * ((m ^ 2 + 1) * (25 / 32)) = m * (25 / 32) := by field_simp [hm2]
    _ = a * (25 / 32) * (25 / 32 - 1) * (25 / 32 - 9 / 16) := by simp only [m]; ring

/-- `polarGameRho a` is the exact maximum weak Minty parameter on `polarGameBox` (`0 ≤ a ≤ 1`). -/
theorem isGreatest_polarGameRho_on_box {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsGreatest
      {ρ : ℝ | ∀ z ∈ polarGameBox, ρ * ‖polarGameOp a z‖ ^ 2 ≤ ⟪polarGameOp a z, z - 0⟫_ℝ}
      (polarGameRho a) := by
  refine ⟨fun z _ ↦ polarGame_weakMinty_global ha0 (by linarith) z, fun ρ hρ ↦ ?_⟩
  obtain ⟨hwbox, hFne, heq⟩ := polarGame_weakMinty_eq_at_witness a
  have hle := hρ !₂[5 / 8, 5 / 8] hwbox
  rw [← heq] at hle; exact le_of_mul_le_mul_right hle (sq_pos_of_pos (norm_pos_iff.mpr hFne))

theorem polarGameRho_one : polarGameRho 1 = -50176 / 1050977 := by rw [polarGameRho_def]; norm_num
theorem polarGameRho_three_quarters : polarGameRho (3 / 4) = -602112 / 16798825 := by
  rw [polarGameRho_def]; norm_num
theorem polarGameRho_one_third : polarGameRho (1 / 3) = -150528 / 9439585 := by
  rw [polarGameRho_def]; norm_num

/-! ### Exact Lipschitz constant `L` on `polarGameBox` and case inequalities -/

/-- Exact Lipschitz constant of `polarGameOp a` restricted to `polarGameBox`, realized as the
spectral norm of the Jacobian at the corner `(11/10, 11/10)`. -/
@[expose] noncomputable def polarGameL (a : ℝ) : ℝ :=
  let A₀ := a * (74003 / 4000); let D₀ := a * (52753 / 20000)
  Real.sqrt ((A₀ ^ 2 + D₀ ^ 2 + 2 + Real.sqrt ((A₀ ^ 2 - D₀ ^ 2) ^ 2 + 4 * (A₀ - D₀) ^ 2)) / 2)

theorem polarGameL_def (a : ℝ) :
    polarGameL a =
      let A₀ := a * (74003 / 4000); let D₀ := a * (52753 / 20000)
      Real.sqrt ((A₀ ^ 2 + D₀ ^ 2 + 2 +
        Real.sqrt ((A₀ ^ 2 - D₀ ^ 2) ^ 2 + 4 * (A₀ - D₀) ^ 2)) / 2) := rfl

theorem one_le_polarGameL (a : ℝ) : 1 ≤ polarGameL a := by
  rw [polarGameL_def]; refine Real.one_le_sqrt.mpr ?_
  have hsqrt : 0 ≤ Real.sqrt (((a * (74003 / 4000)) ^ 2 - (a * (52753 / 20000)) ^ 2) ^ 2 +
      4 * (a * (74003 / 4000) - a * (52753 / 20000)) ^ 2) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (a * (74003 / 4000)), sq_nonneg (a * (52753 / 20000))]

theorem polarGameL_pos (a : ℝ) : 0 < polarGameL a :=
  lt_of_lt_of_le zero_lt_one (one_le_polarGameL a)

/-- Explicit continuous linear Fréchet derivative `DF(z)` of `polarGameOp a` at `z`. -/
noncomputable def polarGameDeriv (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (polarRadialPoly a (‖z‖ ^ 2)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    ((2 * polarRadialPolyDeriv a (‖z‖ ^ 2)) • innerSL ℝ z).smulRight z - rot90CLM

private lemma polarGameDeriv_apply (a : ℝ) (z v : EuclideanSpace ℝ (Fin 2)) :
    polarGameDeriv a z v = (polarRadialPoly a (‖z‖ ^ 2)) • v +
      (2 * polarRadialPolyDeriv a (‖z‖ ^ 2) * ⟪z, v⟫_ℝ) • z - rot90 v := by
  simp [polarGameDeriv, rot90CLM_apply, ContinuousLinearMap.smulRight_apply, mul_assoc]

theorem hasFDerivAt_polarGameOp (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (polarGameOp a) (polarGameDeriv a z) z := by
  have hop : polarGameOp a =
      ((fun w : EuclideanSpace ℝ (Fin 2) ↦ polarRadialPoly a (‖w‖ ^ 2)) •
        (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) - ⇑rot90CLM := by
    ext w i; simp [polarGameOp_eq_smul_sub_rot90, polarRadialPoly, rot90CLM_apply]
  have hnsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hpoly : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ polarRadialPoly a (‖w‖ ^ 2))
      (polarRadialPolyDeriv a (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z := by
    change HasFDerivAt (polarRadialPoly a ∘ fun w ↦ ‖w‖ ^ 2) _ z
    exact (hasDerivAt_polarRadialPoly a (‖z‖ ^ 2)).comp_hasFDerivAt z hnsq
  have hderiv_eq : polarRadialPoly a (‖z‖ ^ 2) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (polarRadialPolyDeriv a (‖z‖ ^ 2) • (2 • innerSL ℝ z)).smulRight z - rot90CLM =
      polarGameDeriv a z := by
    ext v i
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_id',
      ContinuousLinearMap.smulRight_apply, polarGameDeriv, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, innerSL_apply_apply, id_eq]
    ring
  rw [hop, ← hderiv_eq]
  exact (hpoly.smul (hasFDerivAt_id z)).sub (rot90CLM.hasFDerivAt (x := z))

theorem differentiable_polarGameOp (a : ℝ) : Differentiable ℝ (polarGameOp a) :=
  fun z ↦ (hasFDerivAt_polarGameOp a z).differentiableAt

private lemma fderiv_polarGameOp_apply (a : ℝ) (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (polarGameOp a) z v = polarGameDeriv a z v := by
  rw [(hasFDerivAt_polarGameOp a z).fderiv]

private lemma quad_form_am_gm {p q r Λ u₁ u₂ : ℝ} (hp : 0 ≤ Λ - p) (hr : 0 ≤ Λ - r)
    (hdet : q ^ 2 ≤ (Λ - p) * (Λ - r)) :
    p * u₁ ^ 2 + 2 * q * u₁ * u₂ + r * u₂ ^ 2 ≤ Λ * (u₁ ^ 2 + u₂ ^ 2) := by
  set α := Λ - p; set β := Λ - r
  have hsq : 0 ≤ (Real.sqrt α * |u₁| - Real.sqrt β * |u₂|) ^ 2 := sq_nonneg _
  have hcross : 2 * (Real.sqrt α * Real.sqrt β) * (|u₁| * |u₂|) ≤ α * u₁ ^ 2 + β * u₂ ^ 2 := by
    rw [show (Real.sqrt α * |u₁| - Real.sqrt β * |u₂|) ^ 2 = Real.sqrt α ^ 2 * |u₁| ^ 2 +
        Real.sqrt β ^ 2 * |u₂| ^ 2 - 2 * (Real.sqrt α * Real.sqrt β) * (|u₁| * |u₂|) by ring,
      Real.sq_sqrt hp, Real.sq_sqrt hr, sq_abs, sq_abs] at hsq; linarith
  have hq : |q| ≤ Real.sqrt α * Real.sqrt β := by
    rw [← Real.sqrt_mul hp]; exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  have h2q : 2 * q * u₁ * u₂ ≤ 2 * (Real.sqrt α * Real.sqrt β) * (|u₁| * |u₂|) :=
    calc 2 * q * u₁ * u₂ ≤ |2 * q * u₁ * u₂| := le_abs_self _
      _ = 2 * |q| * (|u₁| * |u₂|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]; ring
      _ ≤ 2 * (Real.sqrt α * Real.sqrt β) * (|u₁| * |u₂|) := by gcongr
  linarith

private lemma norm_sq_eq_coords (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma inner_eq_coords (z v : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, v⟫_ℝ = z 0 * v 0 + z 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma inner_rot90_eq_coords (z v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot90 z, v⟫_ℝ = z 1 * v 0 - z 0 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    rot90_apply_zero, rot90_apply_one]; ring

private lemma coord_norm_sq_eq {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (⟪z, v⟫_ℝ / ‖z‖) ^ 2 + (⟪rot90 z, v⟫_ℝ / ‖z‖) ^ 2 := by
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hid : ‖z‖ ^ 2 * (‖v‖ ^ 2 - ((⟪z, v⟫_ℝ / ‖z‖) ^ 2 + (⟪rot90 z, v⟫_ℝ / ‖z‖) ^ 2)) = 0 := by
    field_simp [hnz]
    rw [norm_sq_eq_coords v, norm_sq_eq_coords z, inner_eq_coords z v, inner_rot90_eq_coords z v]
    ring
  linarith [(mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 hnz)]

private lemma polarGameDeriv_norm_sq_eq (a : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    let s := ‖z‖ ^ 2
    let A := a * (5 * s ^ 2 - 75 / 16 * s + 9 / 16)
    let D := a * (s ^ 2 - 25 / 16 * s + 9 / 16)
    ‖polarGameDeriv a z v‖ ^ 2 =
      (A * (⟪z, v⟫_ℝ / ‖z‖) + ⟪rot90 z, v⟫_ℝ / ‖z‖) ^ 2 +
        (D * (⟪rot90 z, v⟫_ℝ / ‖z‖) - ⟪z, v⟫_ℝ / ‖z‖) ^ 2 := by
  intro s A D
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hid : ‖z‖ ^ 2 * (‖polarGameDeriv a z v‖ ^ 2 -
      ((A * (⟪z, v⟫_ℝ / ‖z‖) + ⟪rot90 z, v⟫_ℝ / ‖z‖) ^ 2 +
        (D * (⟪rot90 z, v⟫_ℝ / ‖z‖) - ⟪z, v⟫_ℝ / ‖z‖) ^ 2)) = 0 := by
    have hAD : A = polarRadialPoly a s + 2 * s * polarRadialPolyDeriv a s := by
      simp only [A, polarRadialPoly, polarRadialPolyDeriv, s]; ring
    have hDr : D = polarRadialPoly a s := by simp only [D, polarRadialPoly, s]; ring
    dsimp only [s] at hAD hDr
    field_simp [hnz]
    rw [norm_sq_eq_coords (polarGameDeriv a z v), polarGameDeriv_apply]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_apply_zero,
      rot90_apply_one]
    rw [hAD, ← hDr, inner_rot90_eq_coords, inner_eq_coords, norm_sq_eq_coords z]; ring
  linarith [(mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 hnz)]

private lemma eigen_facts {A D : ℝ} :
    let Λ := (A ^ 2 + D ^ 2 + 2 + Real.sqrt ((A ^ 2 - D ^ 2) ^ 2 + 4 * (A - D) ^ 2)) / 2
    0 ≤ Λ - (A ^ 2 + 1) ∧ 0 ≤ Λ - (D ^ 2 + 1) ∧
      (Λ - (A ^ 2 + 1)) * (Λ - (D ^ 2 + 1)) = (A - D) ^ 2 := by
  intro Λ
  have hΔ : 0 ≤ (A ^ 2 - D ^ 2) ^ 2 + 4 * (A - D) ^ 2 := by positivity
  have h1 : A ^ 2 - D ^ 2 ≤ Real.sqrt ((A ^ 2 - D ^ 2) ^ 2 + 4 * (A - D) ^ 2) := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (A - D)])
  have h2 : D ^ 2 - A ^ 2 ≤ Real.sqrt ((A ^ 2 - D ^ 2) ^ 2 + 4 * (A - D) ^ 2) := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs, show (D ^ 2 - A ^ 2) ^ 2 = (A ^ 2 - D ^ 2) ^ 2 by ring]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (A - D)])
  refine ⟨by simp only [Λ]; linarith, by simp only [Λ]; linarith, ?_⟩
  rw [show (Λ - (A ^ 2 + 1)) * (Λ - (D ^ 2 + 1)) = (Real.sqrt ((A ^ 2 - D ^ 2) ^ 2 +
      4 * (A - D) ^ 2) ^ 2 - (A ^ 2 - D ^ 2) ^ 2) / 4 by simp only [Λ]; ring, Real.sq_sqrt hΔ]
  ring

private lemma norm_sq_polarGameDeriv_le_eigen {a : ℝ} (z v : EuclideanSpace ℝ (Fin 2)) :
    let s := ‖z‖ ^ 2
    let A := a * (5 * s ^ 2 - 75 / 16 * s + 9 / 16)
    let D := a * (s ^ 2 - 25 / 16 * s + 9 / 16)
    let Λ := (A ^ 2 + D ^ 2 + 2 + Real.sqrt ((A ^ 2 - D ^ 2) ^ 2 + 4 * (A - D) ^ 2)) / 2
    ‖polarGameDeriv a z v‖ ^ 2 ≤ Λ * ‖v‖ ^ 2 := by
  intro s A D Λ
  obtain ⟨hΛp, hΛr, hdet⟩ := eigen_facts (A := A) (D := D)
  by_cases hz : z = 0
  · subst hz
    have hnorm : ‖polarGameDeriv a 0 v‖ ^ 2 = (A ^ 2 + 1) * ‖v‖ ^ 2 := by
      rw [polarGameDeriv_apply, show polarRadialPoly a (‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) = A
          by simp [polarRadialPoly, A, s]]
      simp only [smul_zero, add_zero]
      rw [norm_sub_sq_real, real_inner_smul_left, inner_self_rot90, mul_zero, mul_zero,
        sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_rot90]; ring
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (by dsimp only [Λ] at hΛp ⊢; linarith) (sq_nonneg _)
  · rw [polarGameDeriv_norm_sq_eq a hz v, coord_norm_sq_eq hz v,
      show (A * (⟪z, v⟫_ℝ / ‖z‖) + ⟪rot90 z, v⟫_ℝ / ‖z‖) ^ 2 +
          (D * (⟪rot90 z, v⟫_ℝ / ‖z‖) - ⟪z, v⟫_ℝ / ‖z‖) ^ 2 =
        (A ^ 2 + 1) * (⟪z, v⟫_ℝ / ‖z‖) ^ 2 + 2 * (A - D) * (⟪z, v⟫_ℝ / ‖z‖) *
          (⟪rot90 z, v⟫_ℝ / ‖z‖) + (D ^ 2 + 1) * (⟪rot90 z, v⟫_ℝ / ‖z‖) ^ 2 by ring]
    exact quad_form_am_gm hΛp hΛr hdet.ge

private lemma eigen_le_polarGameL_sq_of_mem_box {a : ℝ} (ha : 0 ≤ a)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ polarGameBox) :
    let s := ‖z‖ ^ 2
    let A := a * (5 * s ^ 2 - 75 / 16 * s + 9 / 16)
    let D := a * (s ^ 2 - 25 / 16 * s + 9 / 16)
    (A ^ 2 + D ^ 2 + 2 + Real.sqrt ((A ^ 2 - D ^ 2) ^ 2 + 4 * (A - D) ^ 2)) / 2 ≤
      polarGameL a ^ 2 := by
  intro s A D
  rw [mem_polarGameBox_iff] at hz
  have hs0 : 0 ≤ s := sq_nonneg ‖z‖
  have hsmax : s ≤ 121 / 50 := by
    have hnorm : s = (z 0) ^ 2 + (z 1) ^ 2 := norm_sq_eq_coords z
    have h0 : (z 0) ^ 2 ≤ (11 / 10) ^ 2 := by nlinarith [abs_le.mp hz.1]
    have h1 : (z 1) ^ 2 ≤ (11 / 10) ^ 2 := by nlinarith [abs_le.mp hz.2]
    linarith
  set A₁ : ℝ := 5 * s ^ 2 - 75 / 16 * s + 9 / 16
  set D₁ : ℝ := s ^ 2 - 25 / 16 * s + 9 / 16
  have hquad : ∀ {c₀ r d M : ℝ}, 0 ≤ c₀ → d ≤ M → 2 * r ≤ 121 / 50 →
      c₀ * (121 / 50 - r) ^ 2 - d = M → |c₀ * (s - r) ^ 2 - d| ≤ M := by
    intro c₀ r d M hc₀ hdM hr hM
    have habs : |s - r| ≤ 121 / 50 - r := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (s - r) ^ 2 ≤ (121 / 50 - r) ^ 2 := by rw [← sq_abs (s - r)]; gcongr
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (s - r)], by rw [← hM]; gcongr⟩
  have hA₁abs : |A₁| ≤ 74003 / 4000 := by
    rw [show A₁ = 5 * (s - 15 / 32) ^ 2 - 549 / 1024 by simp only [A₁]; ring]
    exact hquad (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD₁abs : |D₁| ≤ 52753 / 20000 := by
    rw [show D₁ = 1 * (s - 25 / 32) ^ 2 - 49 / 1024 by simp only [D₁]; ring]
    exact hquad (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB₁abs : |A₁ - D₁| ≤ 158631 / 10000 := by
    rw [show A₁ - D₁ = 4 * (s - 25 / 64) ^ 2 - 625 / 1024 by simp only [A₁, D₁]; ring]
    exact hquad (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set A₀ := a * (74003 / 4000); set D₀ := a * (52753 / 20000)
  have hmul : ∀ {x y : ℝ}, |x| ≤ y → |a * x| ≤ a * y := fun h ↦ by
    rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left h ha
  have hAabs : |A| ≤ A₀ := hmul hA₁abs
  have hDabs : |D| ≤ D₀ := hmul hD₁abs
  have hBabs : |A - D| ≤ A₀ - D₀ := by
    rw [show A - D = a * (A₁ - D₁) by simp [A, D, A₁, D₁]; ring,
      show A₀ - D₀ = a * (158631 / 10000) by simp [A₀, D₀]; ring]; exact hmul hB₁abs
  have hSabs : |A + D| ≤ A₀ + D₀ := le_trans (abs_add_le A D) (add_le_add hAabs hDabs)
  have hAsq : A ^ 2 ≤ A₀ ^ 2 := by rw [← sq_abs A]; gcongr
  have hDsq : D ^ 2 ≤ D₀ ^ 2 := by rw [← sq_abs D]; gcongr
  have hΔle : (A ^ 2 - D ^ 2) ^ 2 + 4 * (A - D) ^ 2 ≤
      (A₀ ^ 2 - D₀ ^ 2) ^ 2 + 4 * (A₀ - D₀) ^ 2 := by
    have hdiff : (A - D) ^ 2 ≤ (A₀ - D₀) ^ 2 := by rw [← sq_abs (A - D)]; gcongr
    have hsum : (A + D) ^ 2 ≤ (A₀ + D₀) ^ 2 := by rw [← sq_abs (A + D)]; gcongr
    rw [show (A ^ 2 - D ^ 2) ^ 2 + 4 * (A - D) ^ 2 = (A - D) ^ 2 * ((A + D) ^ 2 + 4) by ring,
      show (A₀ ^ 2 - D₀ ^ 2) ^ 2 + 4 * (A₀ - D₀) ^ 2 = (A₀ - D₀) ^ 2 * ((A₀ + D₀) ^ 2 + 4) by ring]
    exact mul_le_mul hdiff (by linarith) (by positivity) (sq_nonneg _)
  rw [show polarGameL a ^ 2 = (A₀ ^ 2 + D₀ ^ 2 + 2 + Real.sqrt ((A₀ ^ 2 - D₀ ^ 2) ^ 2 +
    4 * (A₀ - D₀) ^ 2)) / 2 by rw [polarGameL_def]; exact Real.sq_sqrt (by positivity)]
  linarith [Real.sqrt_le_sqrt hΔle]

/-- On `polarGameBox`, `‖fderiv ℝ (polarGameOp a) z‖ ≤ polarGameL a` whenever `0 ≤ a`. -/
theorem norm_fderiv_polarGameOp_le_on_box {a : ℝ} (ha : 0 ≤ a)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ polarGameBox) :
    ‖fderiv ℝ (polarGameOp a) z‖ ≤ polarGameL a := by
  refine ContinuousLinearMap.opNorm_le_bound _ (polarGameL_pos a).le fun v ↦ ?_
  rw [fderiv_polarGameOp_apply]
  have hsq : ‖polarGameDeriv a z v‖ ^ 2 ≤ (polarGameL a * ‖v‖) ^ 2 := by
    calc ‖polarGameDeriv a z v‖ ^ 2 ≤ _ * ‖v‖ ^ 2 := norm_sq_polarGameDeriv_le_eigen z v
      _ ≤ polarGameL a ^ 2 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (eigen_le_polarGameL_sq_of_mem_box ha hz) (sq_nonneg _)
      _ = (polarGameL a * ‖v‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (polarGameL_pos a).le (norm_nonneg _))

/-- `polarGameOp a` is `polarGameL a`-Lipschitz on `polarGameBox` for every `0 ≤ a`. -/
theorem lipschitzOnWith_polarGameOp {a : ℝ} (ha : 0 ≤ a) :
    LipschitzOnWith (Real.toNNReal (polarGameL a)) (polarGameOp a) polarGameBox := by
  refine convex_polarGameBox.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun z _ ↦ differentiable_polarGameOp a z) fun z hz ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (polarGameL_pos a).le]
  exact norm_fderiv_polarGameOp_le_on_box ha hz

/-- `polarGameL a` is the exact least Lipschitz constant of `polarGameOp a` on `polarGameBox`
for every `0 ≤ a`. -/
theorem isLeast_lipschitzOnWith_polarGameOp {a : ℝ} (ha : 0 ≤ a) :
    IsLeast {L : ℝ≥0 | LipschitzOnWith L (polarGameOp a) polarGameBox}
      (Real.toNNReal (polarGameL a)) := by
  refine ⟨lipschitzOnWith_polarGameOp ha, fun L hL ↦ ?_⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (polarGameL_pos a).le]
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [show polarGameL 0 = 1 by simp [polarGameL_def]]
    have hlip := hL.norm_sub_le (by simp; norm_num : (!₂[(1 : ℝ), 0]) ∈ polarGameBox)
      (by simp; norm_num : (0 : EuclideanSpace ℝ (Fin 2)) ∈ polarGameBox)
    have h1 : ‖polarGameOp 0 !₂[1, 0] - polarGameOp 0 0‖ = 1 := by
      simp [polarGameOp, polarGamePsi, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h2 : ‖(!₂[(1 : ℝ), 0] - 0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rwa [h1, h2, mul_one] at hlip
  · let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[11 / 10, 11 / 10]
    have hz₀ : z₀ ∈ polarGameBox := by simp only [z₀, mem_polarGameBox_iff]; norm_num
    have hnz₀ : ‖z₀‖ ^ 2 = 121 / 50 := by rw [norm_sq_vec2]; norm_num
    have hz₀pos : 0 < ‖z₀‖ := by rw [← Real.sqrt_sq (norm_nonneg z₀), hnz₀]; positivity
    have hz₀ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀pos
    set A₀ := a * (74003 / 4000); set D₀ := a * (52753 / 20000)
    set Δ := (A₀ ^ 2 - D₀ ^ 2) ^ 2 + 4 * (A₀ - D₀) ^ 2
    set Λ := (A₀ ^ 2 + D₀ ^ 2 + 2 + Real.sqrt Δ) / 2
    have hADpos : 0 < A₀ - D₀ := by
      rw [show A₀ - D₀ = a * (158631 / 10000) by simp only [A₀, D₀]; ring]; positivity
    have hAplusDpos : 0 < A₀ + D₀ := by
      rw [show A₀ + D₀ = a * (26423 / 1250) by simp only [A₀, D₀]; ring]; positivity
    have hsqrtΔ : Real.sqrt Δ = (A₀ - D₀) * Real.sqrt ((A₀ + D₀) ^ 2 + 4) := by
      rw [show Δ = (A₀ - D₀) ^ 2 * ((A₀ + D₀) ^ 2 + 4) by simp only [Δ]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hADpos.le]
    let u₁ : ℝ := A₀ - D₀; let u₂ : ℝ := Λ - (A₀ ^ 2 + 1)
    have hu₂eq : u₂ = (A₀ - D₀) * (Real.sqrt ((A₀ + D₀) ^ 2 + 4) - (A₀ + D₀)) / 2 := by
      have h1 : Λ - (A₀ ^ 2 + 1) = (D₀ ^ 2 - A₀ ^ 2 + Real.sqrt Δ) / 2 := by simp only [Λ]; ring
      change Λ - (A₀ ^ 2 + 1) = _; rw [h1, hsqrtΔ]; ring
    have hu₂pos : 0 < u₂ := by
      rw [hu₂eq]
      exact div_pos (mul_pos hADpos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by linarith)))) zero_lt_two
    have hu₂lt : u₂ < u₁ := by
      rw [hu₂eq]
      have hsq : Real.sqrt ((A₀ + D₀) ^ 2 + 4) < (A₀ + D₀) + 2 :=
        (Real.sqrt_lt' (by positivity)).mpr (by nlinarith [hAplusDpos])
      have : u₁ = A₀ - D₀ := rfl
      nlinarith
    let v₀ : EuclideanSpace ℝ (Fin 2) := (u₁ / ‖z₀‖) • z₀ + (u₂ / ‖z₀‖) • rot90 z₀
    have hv₀0 : 0 < v₀ 0 := by
      have hv0 : v₀ 0 = (u₁ + u₂) * (11 / 10) / ‖z₀‖ := by
        simp only [v₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_apply_zero,
          show z₀ 0 = 11 / 10 from rfl, show z₀ 1 = 11 / 10 from rfl]; ring
      rw [hv0]; exact div_pos (mul_pos (by linarith) (by norm_num)) hz₀pos
    have hv₀1 : 0 < v₀ 1 := by
      have hv1 : v₀ 1 = (u₁ - u₂) * (11 / 10) / ‖z₀‖ := by
        simp only [v₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_apply_one,
          show z₀ 0 = 11 / 10 from rfl, show z₀ 1 = 11 / 10 from rfl]; ring
      rw [hv1]; exact div_pos (mul_pos (sub_pos.mpr hu₂lt) (by norm_num)) hz₀pos
    have hzv : ⟪z₀, v₀⟫_ℝ / ‖z₀‖ = u₁ := by
      dsimp only [v₀]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_self_rot90,
        mul_zero, add_zero, real_inner_self_eq_norm_sq]; field_simp [hz₀pos.ne']
    have hrv : ⟪rot90 z₀, v₀⟫_ℝ / ‖z₀‖ = u₂ := by
      dsimp only [v₀]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_rot90_self,
        mul_zero, zero_add, real_inner_self_eq_norm_sq, norm_sq_rot90]; field_simp [hz₀pos.ne']
    have hnorm_v₀ : ‖v₀‖ ^ 2 = u₁ ^ 2 + u₂ ^ 2 := by rw [coord_norm_sq_eq hz₀ne v₀, hzv, hrv]
    have hv₀pos : 0 < ‖v₀‖ := by rw [← Real.sqrt_sq (norm_nonneg v₀), hnorm_v₀]; positivity
    have hLnorm : ‖polarGameDeriv a z₀ v₀‖ = polarGameL a * ‖v₀‖ := by
      have hLsq : polarGameL a ^ 2 = Λ := by rw [polarGameL_def]; exact Real.sq_sqrt (by positivity)
      have hDsq : ‖polarGameDeriv a z₀ v₀‖ ^ 2 = Λ * ‖v₀‖ ^ 2 := by
        have hpol := polarGameDeriv_norm_sq_eq a hz₀ne v₀
        dsimp only at hpol; rw [hnz₀, hzv, hrv] at hpol
        rw [show a * (5 * (121 / 50 : ℝ) ^ 2 - 75 / 16 * (121 / 50) + 9 / 16) = A₀ by
              simp only [A₀]; ring,
            show a * ((121 / 50 : ℝ) ^ 2 - 25 / 16 * (121 / 50) + 9 / 16) = D₀ by
              simp only [D₀]; ring] at hpol
        obtain ⟨_, _, hprod⟩ := eigen_facts (A := A₀) (D := D₀)
        have hzero : u₂ * (D₀ ^ 2 + 1 - Λ) = -u₁ ^ 2 := by
          rw [show u₁ = A₀ - D₀ from rfl, show u₂ = Λ - (A₀ ^ 2 + 1) from rfl]
          dsimp only [Λ, Δ] at hprod ⊢; linear_combination -hprod
        have h1 : A₀ ^ 2 + 1 - Λ = -u₂ := by simp only [u₂]; ring
        have hpol2 : (A₀ * u₁ + u₂) ^ 2 + (D₀ * u₂ - u₁) ^ 2 = Λ * (u₁ ^ 2 + u₂ ^ 2) := by
          have hsub : (A₀ * u₁ + u₂) ^ 2 + (D₀ * u₂ - u₁) ^ 2 - Λ * (u₁ ^ 2 + u₂ ^ 2) = 0 :=
            calc _ = u₁ ^ 2 * (A₀ ^ 2 + 1 - Λ) + 2 * (A₀ - D₀) * u₁ * u₂ +
                  u₂ * (u₂ * (D₀ ^ 2 + 1 - Λ)) := by ring
              _ = u₁ ^ 2 * (-u₂) + 2 * u₁ * u₁ * u₂ + u₂ * (-u₁ ^ 2) := by rw [h1, hzero]
              _ = 0 := by ring
          linarith
        rw [hpol, hnorm_v₀, hpol2]
      rw [← Real.sqrt_sq (norm_nonneg _), hDsq, ← hLsq, ← mul_pow,
        Real.sqrt_sq (mul_nonneg (polarGameL_pos a).le (norm_nonneg _))]
    let t₀ := min (1 / v₀ 0) (1 / v₀ 1)
    have ht₀pos : 0 < t₀ := lt_min (one_div_pos.mpr hv₀0) (one_div_pos.mpr hv₀1)
    have hmem_ray : ∀ t ∈ Ioo 0 t₀, z₀ - t • v₀ ∈ polarGameBox := fun t ⟨ht0, htt0⟩ ↦ by
      have hcoord : ∀ c, 0 < c → t ≤ 1 / c → |11 / 10 - t * c| ≤ 11 / 10 := fun c hc htc ↦
        abs_le.mpr ⟨by linarith [(le_div_iff₀ hc).mp htc], by linarith [mul_pos ht0 hc]⟩
      exact ⟨by simpa [z₀] using hcoord (v₀ 0) hv₀0 (le_trans htt0.le (min_le_left _ _)),
        by simpa [z₀] using hcoord (v₀ 1) hv₀1 (le_trans htt0.le (min_le_right _ _))⟩
    have hray : HasDerivAt (fun t : ℝ ↦ polarGameOp a (z₀ - t • v₀))
        (-(polarGameDeriv a z₀ v₀)) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ z₀ - t • v₀) (-v₀) 0 := by
        convert (hasDerivAt_const (0 : ℝ) z₀).sub ((hasDerivAt_id (0 : ℝ)).smul_const v₀) using 1
        · ext t; simp
        · simp
      simpa only [Function.comp_def, zero_smul, sub_zero, map_neg] using
        (hasFDerivAt_polarGameOp a (z₀ - (0 : ℝ) • v₀)).comp_hasDerivAt (0 : ℝ) hline
    have hnorm_tend : Tendsto (fun t : ℝ ↦
        ‖t⁻¹ • (polarGameOp a z₀ - polarGameOp a (z₀ - t • v₀))‖)
        (𝓝[>] 0) (𝓝 (polarGameL a * ‖v₀‖)) := by
      rw [← hLnorm]; have htend := hray.tendsto_slope_zero_right.norm; rw [norm_neg] at htend
      refine htend.congr fun t ↦ ?_
      simp only [zero_add, zero_smul, sub_zero]
      rw [show t⁻¹ • (polarGameOp a (z₀ - t • v₀) - polarGameOp a z₀) =
          -(t⁻¹ • (polarGameOp a z₀ - polarGameOp a (z₀ - t • v₀))) by rw [← smul_neg, neg_sub],
        norm_neg]
    have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖t⁻¹ • (polarGameOp a z₀ - polarGameOp a (z₀ - t • v₀))‖ ≤ (L : ℝ) * ‖v₀‖ := by
      filter_upwards [Ioo_mem_nhdsGT ht₀pos] with t ht
      have hlip := hL.norm_sub_le hz₀ (hmem_ray t ht)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
      rw [show z₀ - (z₀ - t • v₀) = t • v₀ by abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1] at hlip
      calc t⁻¹ * ‖polarGameOp a z₀ - polarGameOp a (z₀ - t • v₀)‖
          ≤ t⁻¹ * ((L : ℝ) * (t * ‖v₀‖)) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht.1.le)
        _ = (L : ℝ) * ‖v₀‖ := by field_simp [ht.1.ne']
    exact le_of_mul_le_mul_right (le_of_tendsto hnorm_tend hle_ev) hv₀pos

private lemma polarGameL_eval_aux {a m k C D : ℝ} (hD : 0 < D)
    (h1 : (a * (74003 / 4000)) ^ 2 + (a * (52753 / 20000)) ^ 2 + 2 = 2 * C / D ^ 2)
    (h2 : ((a * (74003 / 4000)) ^ 2 - (a * (52753 / 20000)) ^ 2) ^ 2 +
      4 * (a * (74003 / 4000) - a * (52753 / 20000)) ^ 2 = (2 * k / D ^ 2) ^ 2 * m)
    (hk : 0 ≤ k) :
    polarGameL a = Real.sqrt (k * Real.sqrt m + C) / D := by
  rw [polarGameL_def]; dsimp only; rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by
    positivity)]
  rw [show (2 * C / D ^ 2 + 2 * k / D ^ 2 * Real.sqrt m) / 2 = (k * Real.sqrt m + C) / D ^ 2 by
    field_simp [hD.ne']; ring, Real.sqrt_div' _ (sq_nonneg D), Real.sqrt_sq hD.le]

theorem polarGameL_one :
    polarGameL 1 = Real.sqrt (2538096 * Real.sqrt 704424929 + 70246989617) / 20000 :=
  polarGameL_eval_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem polarGameL_three_quarters :
    polarGameL (3 / 4) = Real.sqrt (7614288 * Real.sqrt 6383574361 + 635022906553) / 80000 :=
  polarGameL_eval_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem polarGameL_one_third :
    polarGameL (1 / 3) = Real.sqrt (2538096 * Real.sqrt 754424929 + 73446989617) / 60000 :=
  polarGameL_eval_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma polarGame_bracket_of_sqrt_bounds {L ρ k m C D a_lo a_hi c₁ c₂ : ℝ}
    (hD : 0 < D) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ : ρ < 0) (hk : 0 ≤ k) (ha_hi : 0 < a_hi)
    (hmlo : a_lo ^ 2 < m) (hmhi : m < a_hi ^ 2) (hL : L = Real.sqrt (k * Real.sqrt m + C) / D)
    (hLlo : (1 / (c₂ * (-ρ))) ^ 2 < (k * a_lo + C) / D ^ 2)
    (hLhi : (k * a_hi + C) / D ^ 2 < (1 / (c₁ * (-ρ))) ^ 2) :
    -1 / (c₁ * L) < ρ ∧ ρ < -1 / (c₂ * L) := by
  have hsqrt_lo : a_lo < Real.sqrt m := Real.lt_sqrt_of_sq_lt hmlo
  have hsqrt_hi : Real.sqrt m < a_hi := (Real.sqrt_lt' ha_hi).mpr hmhi
  have h1 : 0 < k * a_lo + C := (div_pos_iff_of_pos_right (sq_pos_of_pos hD)).mp
    (lt_trans (sq_pos_of_pos (one_div_pos.mpr (mul_pos hc₂ (neg_pos.mpr hρ)))) hLlo)
  have hLpos : 0 < L := by rw [hL]; exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) hD
  have hLsq : L ^ 2 = (k * Real.sqrt m + C) / D ^ 2 := by
    rw [hL, div_pow, Real.sq_sqrt (by nlinarith)]
  have hLlt : L < 1 / (c₁ * (-ρ)) := lt_of_pow_lt_pow_left₀ 2
    (one_div_pos.mpr (mul_pos hc₁ (neg_pos.mpr hρ))).le (lt_of_le_of_lt (by rw [hLsq]; gcongr) hLhi)
  have hLgt : 1 / (c₂ * (-ρ)) < L := lt_of_pow_lt_pow_left₀ 2 hLpos.le
    (lt_of_lt_of_le hLlo (by rw [hLsq]; gcongr))
  refine ⟨?_, ?_⟩
  · have hmul := (lt_div_iff₀ (mul_pos hc₁ (neg_pos.mpr hρ))).mp hLlt
    rw [neg_div, neg_lt]; exact (lt_div_iff₀ (mul_pos hc₁ hLpos)).mpr (by linarith)
  · have hmul := (div_lt_iff₀ (mul_pos hc₂ (neg_pos.mpr hρ))).mp hLgt
    rw [neg_div, lt_neg]; exact (div_lt_iff₀ (mul_pos hc₂ hLpos)).mpr (by linarith)

/-- Example 3, Case (i): for `a = 1`, `ρ ∈ (-1/L, -1/(2L))`. -/
theorem polarGame_case_one :
    -1 / polarGameL 1 < polarGameRho 1 ∧ polarGameRho 1 < -1 / (2 * polarGameL 1) := by
  simpa using polarGame_bracket_of_sqrt_bounds (a_lo := 26541) (a_hi := 26542) (c₁ := 1) (c₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by rw [polarGameRho_one]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) polarGameL_one
    (by rw [polarGameRho_one]; norm_num) (by rw [polarGameRho_one]; norm_num)

/-- Example 3, Case (ii): for `a = 3/4`, `ρ ∈ (-1/(2L), -1/(3L))`. -/
theorem polarGame_case_two :
    -1 / (2 * polarGameL (3 / 4)) < polarGameRho (3 / 4) ∧
      polarGameRho (3 / 4) < -1 / (3 * polarGameL (3 / 4)) :=
  polarGame_bracket_of_sqrt_bounds (a_lo := 79897) (a_hi := 79898) (c₁ := 2) (c₂ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by rw [polarGameRho_three_quarters]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) polarGameL_three_quarters
    (by rw [polarGameRho_three_quarters]; norm_num) (by rw [polarGameRho_three_quarters]; norm_num)

/-- Example 3, Case (iii): for `a = 1/3`, `ρ ∈ (-1/(8L), -1/(10L))`. -/
theorem polarGame_case_three :
    -1 / (8 * polarGameL (1 / 3)) < polarGameRho (1 / 3) ∧
      polarGameRho (1 / 3) < -1 / (10 * polarGameL (1 / 3)) :=
  polarGame_bracket_of_sqrt_bounds (a_lo := 27466) (a_hi := 27467) (c₁ := 8) (c₂ := 10)
    (by norm_num) (by norm_num) (by norm_num) (by rw [polarGameRho_one_third]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) polarGameL_one_third
    (by rw [polarGameRho_one_third]; norm_num) (by rw [polarGameRho_one_third]; norm_num)

end Papers.arxiv_2302_09831

end
