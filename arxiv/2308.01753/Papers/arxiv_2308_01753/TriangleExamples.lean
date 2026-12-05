module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01753.NearOptimality
public import Papers.arxiv_2308_01753.PlanarLP

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Equilateral Triangle Examples (`exam:lip_tri` and `exam:nice_tri`)

Formalization of Section 5 (examples `exam:lip_tri` and `exam:nice_tri`) of Sande and Wind,
*"Minimal Convex Environmental Contours"* (`arXiv:2308.01753`), under standard Lean axioms:

- **Equilateral triangle and optimality/uniqueness**: the inscribed regular triangle
  `equilateralTri` with vertices `triVert 0, 1, 2` on $S^1$, its support function
  `equilateralTri_innerSupportFun`, exact mean radius $3\sqrt{3}/(2\pi)$
  (`meanRadius_equilateralTri`), and the sharp lower bound and uniqueness theorem
  `eq_equilateralTri_of_mem_contFeasible_vertices` for any convex body reaching outreach $\ge 1$
  in the three vertex directions.
- **Three-spike $3$-Lipschitz constraint (`exam:lip_tri`)**: `spikeTriConstraint`, its
  $3$-Lipschitz bound `spikeTriConstraint_lipschitz`, feasibility of `equilateralTri`
  (`equilateralTri_mem_contFeasible_spikeTri`), exact optimal value `contOptVal_spikeTri`, and
  unique optimality `contNearOpt_spikeTri_zero`.
- **Support-function $(\sqrt{3}/2)$-Lipschitz constraint (`exam:nice_tri`)**:
  `niceTriConstraint`, its trigonometric formula `niceTriConstraint_eq_cos_max`, sharp
  $(\sqrt{3}/2)$-Lipschitz constant `niceTriConstraint_lipschitz`, exact optimal value
  `contOptVal_niceTri`, unique optimality `contNearOpt_niceTri_zero`, and automatic continuous
  feasibility of outer discrete approximations `BPrimeBody_mem_contFeasible_niceTri`.

## Main declarations

- `triVert`, `triVertUnit`, `equilateralTri`, `equilateralTri_innerSupportFun`,
  `meanRadius_equilateralTri`, `meanRadius_ge_of_one_le_innerSupportFun_triVert`,
  `eq_equilateralTri_of_mem_contFeasible_vertices`.
- `spikeTriConstraint`, `spikeTriConstraint_lipschitz`,
  `equilateralTri_mem_contFeasible_spikeTri`, `contOptVal_spikeTri`, `contNearOpt_spikeTri_zero`.
- `niceTriConstraint`, `niceTriConstraint_eq_cos_max`, `niceTriConstraint_lipschitz`,
  `equilateralTri_mem_contFeasible_niceTri`, `contOptVal_niceTri`, `contNearOpt_niceTri_zero`,
  `BPrimeBody_mem_contFeasible_niceTri` (all in `Papers.«arxiv-2308.01753»`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`, Section 5):

- `\label{exam:lip_tri}`: `equilateralTri`, `meanRadius_equilateralTri`,
  `eq_equilateralTri_of_mem_contFeasible_vertices`, `spikeTriConstraint`,
  `spikeTriConstraint_lipschitz`, `equilateralTri_mem_contFeasible_spikeTri`,
  `contOptVal_spikeTri`, `contNearOpt_spikeTri_zero`.
- `\label{exam:nice_tri}`: `niceTriConstraint`, `niceTriConstraint_eq_cos_max`,
  `niceTriConstraint_lipschitz`, `equilateralTri_mem_contFeasible_niceTri`,
  `contOptVal_niceTri`, `contNearOpt_niceTri_zero`, `BPrimeBody_mem_contFeasible_niceTri`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2308_01753

/-! ### 1. Equilateral Triangle Vertices, Support Function, and Mean Radius -/

section EquilateralTriangle

private lemma inner_euclideanFinTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_euclideanFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanFinTwo]
  ring

private lemma uniformSphereMeasure_finTwo_eq_integral
    (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (hf : Continuous f) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (planarUnitDir θ) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcoe : ∀ θ : ℝ,
      TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) = planarUnitDir θ := fun θ ↦ by
    ext k
    rw [TauCeti.circleSphereHomeomorph_coe, planarUnitDir_def]
  rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable hf.aestronglyMeasurable,
    AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ congrArg f (hcoe θ)

private lemma exists_planarUnitDir_of_sphere (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ α : ℝ, planarUnitDir α = v := by
  have hv_sq : v.1 0 ^ 2 + v.1 1 ^ 2 = 1 := by
    rw [← norm_sq_euclideanFinTwo, norm_eq_of_mem_sphere v, one_pow]
  have hv0_le : |v.1 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (v.1 1)]
  have hv0_mem := abs_le.mp hv0_le
  have hcos : Real.cos (Real.arccos (v.1 0)) = v.1 0 := Real.cos_arccos hv0_mem.1 hv0_mem.2
  have hsin_sq : Real.sin (Real.arccos (v.1 0)) ^ 2 = v.1 1 ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (Real.arccos (v.1 0))
    rw [hcos] at h
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.arccos (v.1 0)) := by
    rw [Real.sin_arccos]
    exact Real.sqrt_nonneg _
  by_cases hv1 : 0 ≤ v.1 1
  · refine ⟨Real.arccos (v.1 0), Subtype.ext ?_⟩
    ext i; fin_cases i
    · simpa using hcos
    · change Real.sin (Real.arccos (v.1 0)) = v.1 1
      nlinarith
  · push Not at hv1
    refine ⟨-Real.arccos (v.1 0), Subtype.ext ?_⟩
    ext i; fin_cases i
    · change Real.cos (-Real.arccos (v.1 0)) = v.1 0
      rw [Real.cos_neg, hcos]
    · change Real.sin (-Real.arccos (v.1 0)) = v.1 1
      rw [Real.sin_neg]
      nlinarith

private lemma sqrt_three_mul_half : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
  rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]

private lemma continuous_planarUnitDir_coe : Continuous fun θ : ℝ ↦ (planarUnitDir θ).1 := by
  have heq : (fun θ : ℝ ↦ (planarUnitDir θ).1) =
      fun θ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
    ext θ i
    rw [planarUnitDir_def]
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin)

/-- The three vertices of the inscribed unit-circle equilateral triangle in $\mathbb{R}^2$. -/
def triVert (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  match k with
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2]
  | 2 => WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)]

/-- Definitional unfolding of `triVert`. -/
theorem triVert_def (k : Fin 3) :
    triVert k = match k with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2]
      | 2 => WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)] := (rfl)

/-- Evaluation of `triVert 0`. -/
@[simp, grind =]
theorem triVert_zero : triVert 0 = WithLp.toLp 2 ![1, 0] := (rfl)

/-- Evaluation of `triVert 1`. -/
@[simp, grind =]
theorem triVert_one : triVert 1 = WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2] := (rfl)

/-- Evaluation of `triVert 2`. -/
@[simp, grind =]
theorem triVert_two : triVert 2 = WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)] := (rfl)

/-- Each vertex `triVert k` agrees with `(planarUnitDir (2 * Real.pi * (k : ℝ) / 3)).1`. -/
theorem triVert_eq_planarUnitDir (k : Fin 3) :
    triVert k = (planarUnitDir (2 * Real.pi * (k : ℝ) / 3)).1 := by
  fin_cases k
  · ext i; fin_cases i <;> simp [planarUnitDir_def]
  · have hcos : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / 3) = -(1 / 2) := by
      rw [Nat.cast_one, mul_one,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsin : Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / 3) = Real.sqrt 3 / 2 := by
      rw [Nat.cast_one, mul_one,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    ext i; fin_cases i
    · change -(1 / 2) = Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / 3)
      exact hcos.symm
    · change Real.sqrt 3 / 2 = Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / 3)
      exact hsin.symm
  · have hcos : Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / 3) = -(1 / 2) := by
      rw [Nat.cast_ofNat,
        show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
    have hsin : Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / 3) = -(Real.sqrt 3 / 2) := by
      rw [Nat.cast_ofNat,
        show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_three]
    ext i; fin_cases i
    · change -(1 / 2) = Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / 3)
      exact hcos.symm
    · change -(Real.sqrt 3 / 2) = Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / 3)
      exact hsin.symm

/-- Every vertex `triVert k` has unit norm. -/
@[simp, grind =]
theorem norm_triVert (k : Fin 3) : ‖triVert k‖ = 1 := by
  rw [triVert_eq_planarUnitDir]
  exact norm_eq_of_mem_sphere (planarUnitDir _)

/-- The unit sphere element corresponding to `triVert k`. -/
def triVertUnit (k : Fin 3) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨triVert k, mem_sphere_zero_iff_norm.mpr (norm_triVert k)⟩

/-- Definitional unfolding of `triVertUnit`. -/
theorem triVertUnit_def (k : Fin 3) :
    triVertUnit k = ⟨triVert k, mem_sphere_zero_iff_norm.mpr (norm_triVert k)⟩ := (rfl)

/-- Underlying vector of `triVertUnit k`. -/
@[simp, grind =]
theorem coe_triVertUnit (k : Fin 3) :
    (triVertUnit k : EuclideanSpace ℝ (Fin 2)) = triVert k := (rfl)

/-- The regular equilateral triangle $\mathrm{conv}\{v_0, v_1, v_2\}$ inscribed in $S^1$. -/
def equilateralTri : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := convexHull ℝ (Set.range triVert)
  convex' := convex_convexHull ℝ (Set.range triVert)
  isCompact' := (Set.finite_range triVert).isCompact.convexHull
  nonempty' := (Set.range_nonempty triVert).convexHull

/-- Definitional unfolding of `equilateralTri`. -/
theorem equilateralTri_def :
    (equilateralTri : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ (Set.range triVert) := (rfl)

/-- Underlying set of `equilateralTri`. -/
@[simp, grind =]
theorem coe_equilateralTri :
    (equilateralTri : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ (Set.range triVert) := (rfl)

/-- Membership criterion for `equilateralTri`. -/
@[simp, grind =]
theorem mem_equilateralTri {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ equilateralTri ↔ x ∈ convexHull ℝ (Set.range triVert) := (Iff.rfl)

/-- Every vertex `triVert k` belongs to `equilateralTri`. -/
theorem triVert_mem_equilateralTri (k : Fin 3) : triVert k ∈ equilateralTri :=
  subset_convexHull ℝ (Set.range triVert) ⟨k, rfl⟩

/-- Support function of `equilateralTri`:
$H_{\mathrm{equilateralTri}}(u) = \max_{k \in \{0,1,2\}} \langle v_k, u \rangle$. -/
theorem equilateralTri_innerSupportFun (u : EuclideanSpace ℝ (Fin 2)) :
    equilateralTri.innerSupportFun u =
      max ⟪triVert 0, u⟫_ℝ (max ⟪triVert 1, u⟫_ℝ ⟪triVert 2, u⟫_ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [ConvexBody.innerSupportFun_le_iff]
    have hsub : convexHull ℝ (Set.range triVert) ⊆
        halfspaceLe u (max ⟪triVert 0, u⟫_ℝ (max ⟪triVert 1, u⟫_ℝ ⟪triVert 2, u⟫_ℝ)) := by
      refine convexHull_min ?_ (convex_halfspaceLe u _)
      rintro _ ⟨k, rfl⟩
      rw [mem_halfspaceLe, real_inner_comm]
      fin_cases k
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    intro x hx
    rw [real_inner_comm]
    exact hsub hx
  · refine max_le (equilateralTri.inner_le_innerSupportFun u (triVert_mem_equilateralTri 0))
      (max_le (equilateralTri.inner_le_innerSupportFun u (triVert_mem_equilateralTri 1))
        (equilateralTri.inner_le_innerSupportFun u (triVert_mem_equilateralTri 2)))

/-- Trigonometric formula for `equilateralTri.innerSupportFun` along `planarUnitDir θ`. -/
theorem equilateralTri_innerSupportFun_planarUnitDir (θ : ℝ) :
    equilateralTri.innerSupportFun (planarUnitDir θ).1 =
      max (Real.cos θ)
        (max (Real.cos (θ - 2 * Real.pi / 3)) (Real.cos (θ - 4 * Real.pi / 3))) := by
  rw [equilateralTri_innerSupportFun]
  have h0 : ⟪triVert 0, (planarUnitDir θ).1⟫_ℝ = Real.cos θ := by
    rw [triVert_eq_planarUnitDir 0, inner_planarUnitDir_self]
    simp [Real.cos_neg]
  have h1 : ⟪triVert 1, (planarUnitDir θ).1⟫_ℝ = Real.cos (θ - 2 * Real.pi / 3) := by
    rw [triVert_eq_planarUnitDir 1, inner_planarUnitDir_self, ← Real.cos_neg]
    congr 1; simp
  have h2 : ⟪triVert 2, (planarUnitDir θ).1⟫_ℝ = Real.cos (θ - 4 * Real.pi / 3) := by
    rw [triVert_eq_planarUnitDir 2, inner_planarUnitDir_self, ← Real.cos_neg]
    congr 1; simp; ring
  rw [h0, h1, h2]

private lemma cos_sub_two_pi_div_three_le_cos {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 3)) (Real.pi / 3)) :
    Real.cos (θ - 2 * Real.pi / 3) ≤ Real.cos θ := by
  have hdiff : Real.cos θ - Real.cos (θ - 2 * Real.pi / 3) =
      Real.sqrt 3 * Real.sin (Real.pi / 3 - θ) := by
    rw [Real.cos_sub, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
      Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hsin : 0 ≤ Real.sin (Real.pi / 3 - θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_pos])
  linarith [mul_nonneg (Real.sqrt_nonneg 3) hsin]

private lemma cos_sub_four_pi_div_three_le_cos {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 3)) (Real.pi / 3)) :
    Real.cos (θ - 4 * Real.pi / 3) ≤ Real.cos θ := by
  have hdiff : Real.cos θ - Real.cos (θ - 4 * Real.pi / 3) =
      Real.sqrt 3 * Real.sin (Real.pi / 3 + θ) := by
    rw [Real.cos_sub, show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three,
      Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hsin : 0 ≤ Real.sin (Real.pi / 3 + θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  linarith [mul_nonneg (Real.sqrt_nonneg 3) hsin]

private lemma equilateralTri_innerSupportFun_eq_cos_on_arc {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 3)) (Real.pi / 3)) :
    equilateralTri.innerSupportFun (planarUnitDir θ).1 = Real.cos θ := by
  rw [equilateralTri_innerSupportFun_planarUnitDir]
  exact max_eq_left (max_le (cos_sub_two_pi_div_three_le_cos hθ)
    (cos_sub_four_pi_div_three_le_cos hθ))

private lemma equilateralTri_innerSupportFun_periodic_shift (θ : ℝ) :
    equilateralTri.innerSupportFun (planarUnitDir (θ + 2 * Real.pi / 3)).1 =
      equilateralTri.innerSupportFun (planarUnitDir θ).1 := by
  rw [equilateralTri_innerSupportFun_planarUnitDir, equilateralTri_innerSupportFun_planarUnitDir]
  have h1 : Real.cos (θ + 2 * Real.pi / 3) = Real.cos (θ - 4 * Real.pi / 3) := by
    rw [show θ + 2 * Real.pi / 3 = (θ - 4 * Real.pi / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have h2 : Real.cos (θ + 2 * Real.pi / 3 - 2 * Real.pi / 3) = Real.cos θ := by ring_nf
  have h3 : Real.cos (θ + 2 * Real.pi / 3 - 4 * Real.pi / 3) =
      Real.cos (θ - 2 * Real.pi / 3) := by ring_nf
  rw [h1, h2, h3]
  rw [max_comm (Real.cos (θ - 2 * Real.pi / 3)) (Real.cos (θ - 4 * Real.pi / 3)),
    ← max_assoc, max_comm (Real.cos (θ - 4 * Real.pi / 3)) (Real.cos θ), max_assoc]

/-- Mean radius of `equilateralTri` is $3\sqrt{3} / (2\pi)$. -/
@[simp, grind =]
theorem meanRadius_equilateralTri :
    equilateralTri.meanRadius = 3 * Real.sqrt 3 / (2 * Real.pi) := by
  let g : ℝ → ℝ := fun θ ↦ equilateralTri.innerSupportFun (planarUnitDir θ).1
  have hg_cont : Continuous g :=
    equilateralTri.continuous_innerSupportFun.comp continuous_planarUnitDir_coe
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp [g]; rw [planarUnitDir_add_two_pi]
  have hshift := hg_per.intervalIntegral_add_eq 0 (-(Real.pi / 3))
  rw [zero_add, add_comm (-(Real.pi / 3)) (2 * Real.pi),
    show 2 * Real.pi + -(Real.pi / 3) = 5 * Real.pi / 3 by ring] at hshift
  have hsplit : ∫ θ in (-(Real.pi / 3))..5 * Real.pi / 3, g θ =
      (∫ θ in (-(Real.pi / 3))..Real.pi / 3, g θ) +
      (∫ θ in (Real.pi / 3)..Real.pi, g θ) +
      (∫ θ in Real.pi..5 * Real.pi / 3, g θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-(Real.pi / 3)) (Real.pi / 3))
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 3) (5 * Real.pi / 3))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 3) Real.pi)
      (hg_cont.intervalIntegrable (μ := volume) Real.pi (5 * Real.pi / 3))
    linarith
  have harc0 : ∫ θ in (-(Real.pi / 3))..Real.pi / 3, g θ = Real.sqrt 3 := by
    have hcongr : ∫ θ in (-(Real.pi / 3))..Real.pi / 3, g θ =
        ∫ θ in (-(Real.pi / 3))..Real.pi / 3, Real.cos θ :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact equilateralTri_innerSupportFun_eq_cos_on_arc hθ
    rw [hcongr, integral_cos, Real.sin_pi_div_three, Real.sin_neg, Real.sin_pi_div_three]
    ring
  have harc1 : ∫ θ in (Real.pi / 3)..Real.pi, g θ = Real.sqrt 3 := by
    have h := intervalIntegral.integral_comp_add_right g (2 * Real.pi / 3)
      (a := -(Real.pi / 3)) (b := Real.pi / 3)
    simp_rw [show ∀ θ : ℝ, g (θ + 2 * Real.pi / 3) = g θ from
      equilateralTri_innerSupportFun_periodic_shift] at h
    rw [show -(Real.pi / 3) + 2 * Real.pi / 3 = Real.pi / 3 by ring,
      show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring] at h
    exact h.symm.trans harc0
  have harc2 : ∫ θ in Real.pi..5 * Real.pi / 3, g θ = Real.sqrt 3 := by
    have h := intervalIntegral.integral_comp_add_right g (2 * Real.pi / 3)
      (a := Real.pi / 3) (b := Real.pi)
    simp_rw [show ∀ θ : ℝ, g (θ + 2 * Real.pi / 3) = g θ from
      equilateralTri_innerSupportFun_periodic_shift] at h
    rw [show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring,
      show Real.pi + 2 * Real.pi / 3 = 5 * Real.pi / 3 by ring] at h
    exact h.symm.trans harc1
  rw [ConvexBody.meanRadius_def,
    uniformSphereMeasure_finTwo_eq_integral _ equilateralTri.continuous_innerSupportFun_on_sphere]
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ = 3 * Real.sqrt 3 / (2 * Real.pi)
  rw [hshift, hsplit, harc0, harc1, harc2]
  field_simp [Real.pi_ne_zero]
  ring

end EquilateralTriangle

/-! ### 2. Optimality and Uniqueness from Three Vertex Outreach Constraints -/

section TriangleUniqueness

private def triArcLower (k : Fin 3) : ℝ := 2 * Real.pi * (k : ℝ) / 3 - Real.pi / 3

private def triArcUpper (k : Fin 3) : ℝ := 2 * Real.pi * (k : ℝ) / 3 + Real.pi / 3

private lemma inner_planarUnitDir_add (x : EuclideanSpace ℝ (Fin 2)) (α φ : ℝ) :
    ⟪x, (planarUnitDir (α + φ)).1⟫_ℝ =
      ⟪x, (planarUnitDir α).1⟫_ℝ * Real.cos φ + ⟪x, planarTangentDir α⟫_ℝ * Real.sin φ := by
  rw [inner_euclideanFinTwo, inner_euclideanFinTwo, inner_euclideanFinTwo]
  simp only [planarUnitDir_zero_coord, planarUnitDir_one_coord,
    planarTangentDir_zero_coord, planarTangentDir_one_coord, Real.cos_add, Real.sin_add]
  ring

private lemma integral_inner_planarUnitDir_arc (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    ∫ θ in triArcLower k..triArcUpper k, ⟪x, (planarUnitDir θ).1⟫_ℝ =
      ⟪x, triVert k⟫_ℝ * Real.sqrt 3 := by
  let α : ℝ := 2 * Real.pi * (k : ℝ) / 3
  have hsh := intervalIntegral.integral_comp_add_left
    (fun θ ↦ ⟪x, (planarUnitDir θ).1⟫_ℝ) α (a := -(Real.pi / 3)) (b := Real.pi / 3)
  rw [show α + -(Real.pi / 3) = triArcLower k by rfl,
    show α + Real.pi / 3 = triArcUpper k by rfl] at hsh
  rw [← hsh]
  simp_rw [inner_planarUnitDir_add x α]
  have hint1 : IntervalIntegrable (fun φ ↦ ⟪x, (planarUnitDir α).1⟫_ℝ * Real.cos φ) volume
      (-(Real.pi / 3)) (Real.pi / 3) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun φ ↦ ⟪x, planarTangentDir α⟫_ℝ * Real.sin φ) volume
      (-(Real.pi / 3)) (Real.pi / 3) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin, Real.sin_pi_div_three, Real.sin_neg, Real.sin_pi_div_three,
    Real.cos_neg, Real.cos_pi_div_three, ← triVert_eq_planarUnitDir k]
  ring

private lemma sum_arc_integrals_eq_meanRadius (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    (∑ k : Fin 3,
      ∫ θ in triArcLower k..triArcUpper k, K.innerSupportFun (planarUnitDir θ).1) =
      2 * Real.pi * K.meanRadius := by
  let g : ℝ → ℝ := fun θ ↦ K.innerSupportFun (planarUnitDir θ).1
  have hg_cont : Continuous g :=
    K.continuous_innerSupportFun.comp continuous_planarUnitDir_coe
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp [g]; rw [planarUnitDir_add_two_pi]
  have hshift := hg_per.intervalIntegral_add_eq 0 (-(Real.pi / 3))
  rw [zero_add, add_comm (-(Real.pi / 3)) (2 * Real.pi),
    show 2 * Real.pi + -(Real.pi / 3) = 5 * Real.pi / 3 by ring] at hshift
  have hsplit : ∫ θ in (-(Real.pi / 3))..5 * Real.pi / 3, g θ =
      (∫ θ in (-(Real.pi / 3))..Real.pi / 3, g θ) +
      (∫ θ in (Real.pi / 3)..Real.pi, g θ) +
      (∫ θ in Real.pi..5 * Real.pi / 3, g θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-(Real.pi / 3)) (Real.pi / 3))
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 3) (5 * Real.pi / 3))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 3) Real.pi)
      (hg_cont.intervalIntegrable (μ := volume) Real.pi (5 * Real.pi / 3))
    linarith
  have hsum : ∑ k : Fin 3, ∫ θ in triArcLower k..triArcUpper k, g θ =
      (∫ θ in (-(Real.pi / 3))..Real.pi / 3, g θ) +
      (∫ θ in (Real.pi / 3)..Real.pi, g θ) +
      (∫ θ in Real.pi..5 * Real.pi / 3, g θ) := by
    rw [Fin.sum_univ_three]
    have h0 : triArcLower 0 = -(Real.pi / 3) ∧ triArcUpper 0 = Real.pi / 3 := by
      simp [triArcLower, triArcUpper]
    have h1 : triArcLower 1 = Real.pi / 3 ∧ triArcUpper 1 = Real.pi := by
      simp [triArcLower, triArcUpper]; constructor <;> ring
    have h2 : triArcLower 2 = Real.pi ∧ triArcUpper 2 = 5 * Real.pi / 3 := by
      simp [triArcLower, triArcUpper]; constructor <;> ring
    rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  rw [ConvexBody.meanRadius_def,
    uniformSphereMeasure_finTwo_eq_integral _ K.continuous_innerSupportFun_on_sphere]
  have hfull : ∫ θ in (0 : ℝ)..2 * Real.pi, g θ = 2 * Real.pi *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ) := by
    field_simp [Real.pi_ne_zero]
  rw [← hfull, hshift, hsplit]
  exact hsum

/-- Any convex body reaching outreach $\ge 1$ in the three vertex directions `triVert 0, 1, 2`
has mean radius at least $3\sqrt{3} / (2\pi)$. -/
theorem meanRadius_ge_of_one_le_innerSupportFun_triVert
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hvert : ∀ k : Fin 3, 1 ≤ K.innerSupportFun (triVert k)) :
    3 * Real.sqrt 3 / (2 * Real.pi) ≤ K.meanRadius := by
  have harc : ∀ k : Fin 3,
      Real.sqrt 3 ≤ ∫ θ in triArcLower k..triArcUpper k, K.innerSupportFun (planarUnitDir θ).1 := by
    intro k
    obtain ⟨p, hpK, hp_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (triVert k)
    have hp_ge : 1 ≤ ⟪p, triVert k⟫_ℝ := (hvert k).trans_eq hp_eq.symm
    have hle_int : ∫ θ in triArcLower k..triArcUpper k, ⟪p, (planarUnitDir θ).1⟫_ℝ ≤
        ∫ θ in triArcLower k..triArcUpper k, K.innerSupportFun (planarUnitDir θ).1 := by
      refine intervalIntegral.integral_mono_on
        (by simp [triArcLower, triArcUpper]; linarith [Real.pi_pos])
        ((continuous_const.inner continuous_planarUnitDir_coe).intervalIntegrable _ _)
        ((K.continuous_innerSupportFun.comp continuous_planarUnitDir_coe).intervalIntegrable _ _)
        fun θ _ ↦ K.inner_le_innerSupportFun (planarUnitDir θ).1 hpK
    rw [integral_inner_planarUnitDir_arc] at hle_int
    have hsqrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hsum : 3 * Real.sqrt 3 ≤ 2 * Real.pi * K.meanRadius := by
    rw [← sum_arc_integrals_eq_meanRadius]
    calc 3 * Real.sqrt 3 = ∑ _ : Fin 3, Real.sqrt 3 := by simp
      _ ≤ ∑ k : Fin 3,
            ∫ θ in triArcLower k..triArcUpper k, K.innerSupportFun (planarUnitDir θ).1 :=
          Finset.sum_le_sum fun k _ ↦ harc k
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [div_le_iff₀ hpi]
  linarith

/-- Uniqueness theorem for `equilateralTri`: if a convex body $K \subset \mathbb{R}^2$ has
outreach $\ge 1$ in the three vertex directions `triVert 0, 1, 2` and mean radius
$\le 3\sqrt{3} / (2\pi)$, then $K = \mathrm{equilateralTri}$. -/
theorem eq_equilateralTri_of_mem_contFeasible_vertices
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hvert : ∀ k : Fin 3, 1 ≤ K.innerSupportFun (triVert k))
    (hmr : K.meanRadius ≤ 3 * Real.sqrt 3 / (2 * Real.pi)) :
    K = equilateralTri := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    Classical.choose (K.exists_mem_inner_eq_innerSupportFun (triVert k))
  have hp : ∀ k : Fin 3, p k ∈ K ∧ ⟪p k, triVert k⟫_ℝ = K.innerSupportFun (triVert k) := fun k ↦
    Classical.choose_spec (K.exists_mem_inner_eq_innerSupportFun (triVert k))
  have harc_ge : ∀ k : Fin 3,
      Real.sqrt 3 ≤ ⟪p k, triVert k⟫_ℝ * Real.sqrt 3 ∧
        ⟪p k, triVert k⟫_ℝ * Real.sqrt 3 ≤
          ∫ θ in triArcLower k..triArcUpper k, K.innerSupportFun (planarUnitDir θ).1 := by
    intro k
    refine ⟨?_, ?_⟩
    · have := (hvert k).trans_eq (hp k).2.symm
      nlinarith [Real.sqrt_nonneg 3]
    · rw [← integral_inner_planarUnitDir_arc (p k) k]
      refine intervalIntegral.integral_mono_on
        (by simp [triArcLower, triArcUpper]; linarith [Real.pi_pos])
        ((continuous_const.inner continuous_planarUnitDir_coe).intervalIntegrable _ _)
        ((K.continuous_innerSupportFun.comp continuous_planarUnitDir_coe).intervalIntegrable _ _)
        fun θ _ ↦ K.inner_le_innerSupportFun (planarUnitDir θ).1 (hp k).1
  have hsum_le : ∑ k : Fin 3,
      ∫ θ in triArcLower k..triArcUpper k, K.innerSupportFun (planarUnitDir θ).1 ≤
      3 * Real.sqrt 3 := by
    rw [sum_arc_integrals_eq_meanRadius]
    have h2pi := (mul_le_mul_of_nonneg_left hmr Real.two_pi_pos.le)
    have hcancel : 2 * Real.pi * (3 * Real.sqrt 3 / (2 * Real.pi)) = 3 * Real.sqrt 3 := by
      field_simp [Real.pi_ne_zero]
    linarith
  have harc_eq : ∀ k : Fin 3,
      ⟪p k, triVert k⟫_ℝ * Real.sqrt 3 = Real.sqrt 3 ∧
        ∫ θ in triArcLower k..triArcUpper k, ⟪p k, (planarUnitDir θ).1⟫_ℝ =
          ∫ θ in triArcLower k..triArcUpper k, K.innerSupportFun (planarUnitDir θ).1 := by
    have hdiff_zero : ∑ k : Fin 3,
        ((∫ θ in triArcLower k..triArcUpper k, K.innerSupportFun (planarUnitDir θ).1) -
          Real.sqrt 3) = 0 := by
      have h1 : 3 * Real.sqrt 3 ≤ ∑ k : Fin 3,
          ∫ θ in triArcLower k..triArcUpper k, K.innerSupportFun (planarUnitDir θ).1 := by
        calc 3 * Real.sqrt 3 = ∑ _ : Fin 3, Real.sqrt 3 := by simp
          _ ≤ _ := Finset.sum_le_sum fun k _ ↦ (harc_ge k).1.trans (harc_ge k).2
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      linarith
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr ((harc_ge k).1.trans (harc_ge k).2)).mp hdiff_zero
    intro k
    have hk := sub_eq_zero.mp (hterm_zero k (Finset.mem_univ k))
    have hlo := (harc_ge k).1
    have hhi := (harc_ge k).2
    rw [integral_inner_planarUnitDir_arc]
    exact ⟨by linarith, by linarith⟩
  have ha_eq : ∀ k : Fin 3, ⟪p k, triVert k⟫_ℝ = 1 := fun k ↦ by
    have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    exact mul_right_cancel₀ hsqrt ((harc_eq k).1.trans (one_mul (Real.sqrt 3)).symm)
  have hcont_K : Continuous fun θ : ℝ ↦ K.innerSupportFun (planarUnitDir θ).1 :=
    K.continuous_innerSupportFun.comp continuous_planarUnitDir_coe
  have hfun_eq : ∀ k : Fin 3, ∀ θ ∈ Icc (triArcLower k) (triArcUpper k),
      K.innerSupportFun (planarUnitDir θ).1 = ⟪p k, (planarUnitDir θ).1⟫_ℝ := by
    intro k θ hθ
    by_contra hne
    have hlt : ⟪p k, (planarUnitDir θ).1⟫_ℝ < K.innerSupportFun (planarUnitDir θ).1 :=
      lt_of_le_of_ne (K.inner_le_innerSupportFun _ (hp k).1) (Ne.symm hne)
    have hcont_p : Continuous fun t : ℝ ↦ ⟪p k, (planarUnitDir t).1⟫_ℝ :=
      continuous_const.inner continuous_planarUnitDir_coe
    have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by simp [triArcLower, triArcUpper]; linarith [Real.pi_pos])
      hcont_p.continuousOn hcont_K.continuousOn
      (fun t _ ↦ K.inner_le_innerSupportFun _ (hp k).1) ⟨θ, hθ, hlt⟩
    linarith [(harc_eq k).2]
  let b : Fin 3 → ℝ := fun k ↦ ⟪p k, planarTangentDir (2 * Real.pi * (k : ℝ) / 3)⟫_ℝ
  have hp_decomp : ∀ k : Fin 3,
      p k = triVert k + b k • planarTangentDir (2 * Real.pi * (k : ℝ) / 3) := fun k ↦ by
    conv_lhs => rw [eq_inner_smul_planarUnitDir_add_inner_smul_planarTangentDir
      (p k) (2 * Real.pi * (k : ℝ) / 3), ← triVert_eq_planarUnitDir k, ha_eq k, one_smul]
  have hp_inner : ∀ (k : Fin 3) (θ : ℝ),
      ⟪p k, (planarUnitDir θ).1⟫_ℝ =
        Real.cos (θ - 2 * Real.pi * (k : ℝ) / 3) +
          b k * Real.sin (θ - 2 * Real.pi * (k : ℝ) / 3) := fun k θ ↦ by
    rw [hp_decomp k, inner_add_left, real_inner_smul_left, triVert_eq_planarUnitDir k,
      inner_planarUnitDir_self, inner_planarTangentDir_planarUnitDir, ← Real.cos_neg]
    congr 2; ring
  have hpi3_0 : Real.pi / 3 ∈ Icc (triArcLower 0) (triArcUpper 0) := by
    simp [triArcLower, triArcUpper]; linarith [Real.pi_pos]
  have hpi3_1 : Real.pi / 3 ∈ Icc (triArcLower 1) (triArcUpper 1) := by
    simp [triArcLower, triArcUpper]; constructor <;> linarith [Real.pi_pos]
  have hpi_1 : Real.pi ∈ Icc (triArcLower 1) (triArcUpper 1) := by
    simp [triArcLower, triArcUpper]; constructor <;> linarith [Real.pi_pos]
  have hpi_2 : Real.pi ∈ Icc (triArcLower 2) (triArcUpper 2) := by
    simp [triArcLower, triArcUpper]; constructor <;> linarith [Real.pi_pos]
  have h5pi3_2 : 5 * Real.pi / 3 ∈ Icc (triArcLower 2) (triArcUpper 2) := by
    simp [triArcLower, triArcUpper]; constructor <;> linarith [Real.pi_pos]
  have hnpi3_0 : -(Real.pi / 3) ∈ Icc (triArcLower 0) (triArcUpper 0) := by
    simp [triArcLower, triArcUpper]; linarith [Real.pi_pos]
  have heq01 : ⟪p 0, (planarUnitDir (Real.pi / 3)).1⟫_ℝ =
      ⟪p 1, (planarUnitDir (Real.pi / 3)).1⟫_ℝ :=
    (hfun_eq 0 (Real.pi / 3) hpi3_0).symm.trans (hfun_eq 1 (Real.pi / 3) hpi3_1)
  have heq12 : ⟪p 1, (planarUnitDir Real.pi).1⟫_ℝ = ⟪p 2, (planarUnitDir Real.pi).1⟫_ℝ :=
    (hfun_eq 1 Real.pi hpi_1).symm.trans (hfun_eq 2 Real.pi hpi_2)
  have heq20 : ⟪p 2, (planarUnitDir (5 * Real.pi / 3)).1⟫_ℝ =
      ⟪p 0, (planarUnitDir (-(Real.pi / 3))).1⟫_ℝ := by
    have hper : planarUnitDir (5 * Real.pi / 3) = planarUnitDir (-(Real.pi / 3)) := by
      rw [show 5 * Real.pi / 3 = -(Real.pi / 3) + 2 * Real.pi by ring, planarUnitDir_add_two_pi]
    rw [← hfun_eq 2 (5 * Real.pi / 3) h5pi3_2, hper, hfun_eq 0 (-(Real.pi / 3)) hnpi3_0]
  rw [hp_inner 0, hp_inner 1] at heq01
  rw [hp_inner 1, hp_inner 2] at heq12
  rw [hp_inner 2, hp_inner 0] at heq20
  have hk0 : ((0 : Fin 3) : ℝ) = 0 := by norm_num
  have hk1 : ((1 : Fin 3) : ℝ) = 1 := by norm_num
  have hk2 : ((2 : Fin 3) : ℝ) = 2 := by norm_num
  rw [hk0, hk1, mul_zero, zero_div, sub_zero, mul_one] at heq01
  rw [hk1, hk2, mul_one] at heq12
  rw [hk2, hk0, mul_zero, zero_div, sub_zero] at heq20
  have harg1 : Real.pi / 3 - 2 * Real.pi / 3 = -(Real.pi / 3) := by ring
  have harg2 : Real.pi - 2 * Real.pi / 3 = Real.pi / 3 := by ring
  have harg3 : Real.pi - 2 * Real.pi * 2 / 3 = -(Real.pi / 3) := by ring
  have harg4 : 5 * Real.pi / 3 - 2 * Real.pi * 2 / 3 = Real.pi / 3 := by ring
  rw [harg1, Real.cos_neg, Real.sin_neg] at heq01
  rw [harg2, harg3, Real.cos_neg, Real.sin_neg] at heq12
  rw [harg4, Real.cos_neg, Real.sin_neg] at heq20
  have hsin_pos : Real.sin (Real.pi / 3) ≠ 0 := by
    rw [Real.sin_pi_div_three]; exact div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) two_ne_zero
  have hb01 : b 0 + b 1 = 0 := by
    have h : (b 0 + b 1) * Real.sin (Real.pi / 3) = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_right hsin_pos
  have hb12 : b 1 + b 2 = 0 := by
    have h : (b 1 + b 2) * Real.sin (Real.pi / 3) = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_right hsin_pos
  have hb20 : b 2 + b 0 = 0 := by
    have h : (b 2 + b 0) * Real.sin (Real.pi / 3) = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_right hsin_pos
  have hb0 : b 0 = 0 := by linarith
  have hb1 : b 1 = 0 := by linarith
  have hb2 : b 2 = 0 := by linarith
  have hp_eq_vert : ∀ k : Fin 3, p k = triVert k := fun k ↦ by
    have hbk : b k = 0 := by fin_cases k <;> assumption
    rw [hp_decomp k, hbk, zero_smul, add_zero]
  have hsup_eq_sphere : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      K.innerSupportFun u.1 = equilateralTri.innerSupportFun u.1 := by
    intro u
    obtain ⟨α, rfl⟩ := exists_planarUnitDir_of_sphere u
    let n : ℤ := ⌊(α + Real.pi / 3) / (2 * Real.pi)⌋
    let θ : ℝ := α - (n : ℝ) * (2 * Real.pi)
    have hper : planarUnitDir α = planarUnitDir θ := by
      have h := planarUnitDir_add_int_mul_two_pi (-n) α
      rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h
      exact h.symm
    have hθ_ge : -(Real.pi / 3) ≤ θ := by
      have hle := (le_div_iff₀ Real.two_pi_pos).mp
        (Int.floor_le ((α + Real.pi / 3) / (2 * Real.pi)))
      dsimp only [θ, n]; linarith
    have hθ_lt : θ < 5 * Real.pi / 3 := by
      have hlt := (div_lt_iff₀ Real.two_pi_pos).mp
        (Int.lt_floor_add_one ((α + Real.pi / 3) / (2 * Real.pi)))
      dsimp only [θ, n]; linarith
    rw [hper]
    rcases le_or_gt θ (Real.pi / 3) with h0 | h0
    · have hmem : θ ∈ Icc (triArcLower 0) (triArcUpper 0) :=
        ⟨by dsimp [triArcLower]; norm_num; linarith,
          by dsimp [triArcUpper]; norm_num; linarith⟩
      rw [hfun_eq 0 θ hmem, hp_eq_vert 0, equilateralTri_innerSupportFun_eq_cos_on_arc
        ⟨hθ_ge, h0⟩, triVert_eq_planarUnitDir 0, inner_planarUnitDir_self]
      simp [Real.cos_neg]
    · rcases le_or_gt θ Real.pi with h1 | h1
      · have hmem : θ ∈ Icc (triArcLower 1) (triArcUpper 1) :=
          ⟨by dsimp [triArcLower]; norm_num; linarith,
            by dsimp [triArcUpper]; norm_num; linarith⟩
        rw [hfun_eq 1 θ hmem, hp_eq_vert 1, triVert_eq_planarUnitDir 1, inner_planarUnitDir_self]
        have hsh : planarUnitDir θ = planarUnitDir ((θ - 2 * Real.pi / 3) + 2 * Real.pi / 3) := by
          congr 1; ring
        rw [hsh, equilateralTri_innerSupportFun_periodic_shift,
          equilateralTri_innerSupportFun_eq_cos_on_arc ⟨by linarith, by linarith⟩,
          ← Real.cos_neg]
        congr 1; rw [hk1]; ring
      · have hmem : θ ∈ Icc (triArcLower 2) (triArcUpper 2) :=
          ⟨by dsimp [triArcLower]; linarith, by dsimp [triArcUpper]; linarith⟩
        rw [hfun_eq 2 θ hmem, hp_eq_vert 2, triVert_eq_planarUnitDir 2, inner_planarUnitDir_self]
        have hsh1 : planarUnitDir θ =
            planarUnitDir ((θ - 4 * Real.pi / 3) + 2 * Real.pi / 3 + 2 * Real.pi / 3) := by
          congr 1; ring
        rw [hsh1, equilateralTri_innerSupportFun_periodic_shift,
          equilateralTri_innerSupportFun_periodic_shift,
          equilateralTri_innerSupportFun_eq_cos_on_arc ⟨by linarith, by linarith⟩,
          ← Real.cos_neg]
        congr 1; rw [hk2]; ring
  apply ConvexBody.ext
  rw [coe_eq_iInter_halfspaceLe K, coe_eq_iInter_halfspaceLe equilateralTri]
  refine iInter_congr fun u ↦ ?_
  rw [hsup_eq_sphere u]

end TriangleUniqueness

/-! ### 3. Three-Spike 3-Lipschitz Constraint (`exam:lip_tri`) -/

section SpikeTriangleExample

/-- Three-spike $3$-Lipschitz outreach constraint from `exam:lip_tri`:
$C(u) = \max_{k \in \{0,1,2\}} (1 - 3 \|u - v_k\|)$. -/
def spikeTriConstraint (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  max (1 - 3 * ‖u.1 - triVert 0‖)
    (max (1 - 3 * ‖u.1 - triVert 1‖) (1 - 3 * ‖u.1 - triVert 2‖))

/-- Definitional unfolding of `spikeTriConstraint`. -/
theorem spikeTriConstraint_def (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    spikeTriConstraint u = max (1 - 3 * ‖u.1 - triVert 0‖)
      (max (1 - 3 * ‖u.1 - triVert 1‖) (1 - 3 * ‖u.1 - triVert 2‖)) := (rfl)

/-- Evaluation of `spikeTriConstraint`. -/
@[simp, grind =]
theorem spikeTriConstraint_apply (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    spikeTriConstraint u = max (1 - 3 * ‖u.1 - triVert 0‖)
      (max (1 - 3 * ‖u.1 - triVert 1‖) (1 - 3 * ‖u.1 - triVert 2‖)) := (rfl)

/-- `spikeTriConstraint` is $3$-Lipschitz on $S^1$. -/
theorem spikeTriConstraint_lipschitz (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    |spikeTriConstraint u - spikeTriConstraint v| ≤ 3 * ‖u.1 - v.1‖ := by
  have hk : ∀ k : Fin 3,
      |(1 - 3 * ‖u.1 - triVert k‖) - (1 - 3 * ‖v.1 - triVert k‖)| ≤ 3 * ‖u.1 - v.1‖ := fun k ↦ by
    have hdiff : (1 - 3 * ‖u.1 - triVert k‖) - (1 - 3 * ‖v.1 - triVert k‖) =
        3 * (‖v.1 - triVert k‖ - ‖u.1 - triVert k‖) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa [sub_sub_sub_cancel_right, norm_sub_rev] using
      abs_norm_sub_norm_le (v.1 - triVert k) (u.1 - triVert k)
  rw [spikeTriConstraint_apply, spikeTriConstraint_apply]
  exact (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (hk 0) ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (hk 1) (hk 2))))

/-- At every triangle vertex direction `triVertUnit k`, `spikeTriConstraint` equals `1`. -/
theorem spikeTriConstraint_triVertUnit (k : Fin 3) :
    spikeTriConstraint (triVertUnit k) = 1 := by
  rw [spikeTriConstraint_apply]
  have hle : ∀ j : Fin 3, 1 - 3 * ‖(triVertUnit k).1 - triVert j‖ ≤ 1 := fun j ↦
    sub_le_self 1 (mul_nonneg (by norm_num) (norm_nonneg _))
  have hself : 1 - 3 * ‖(triVertUnit k).1 - triVert k‖ = 1 := by simp
  refine le_antisymm (max_le (hle 0) (max_le (hle 1) (hle 2))) ?_
  fin_cases k
  · exact hself.symm.le.trans (le_max_left _ _)
  · exact hself.symm.le.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact hself.symm.le.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- `equilateralTri` is continuously feasible for `spikeTriConstraint`. -/
theorem equilateralTri_mem_contFeasible_spikeTri :
    equilateralTri ∈ contFeasible spikeTriConstraint := by
  rw [mem_contFeasible]
  intro u
  rw [spikeTriConstraint_apply, equilateralTri_innerSupportFun]
  have hcomp : ∀ k : Fin 3, 1 - 3 * ‖u.1 - triVert k‖ ≤ ⟪triVert k, u.1⟫_ℝ := fun k ↦ by
    have hsq : ‖u.1 - triVert k‖ ^ 2 = 2 - 2 * ⟪triVert k, u.1⟫_ℝ := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere u, norm_triVert, real_inner_comm]
      ring
    have hr_nn : 0 ≤ ‖u.1 - triVert k‖ := norm_nonneg _
    have hr_le : ‖u.1 - triVert k‖ ≤ 2 := by
      calc ‖u.1 - triVert k‖ ≤ ‖u.1‖ + ‖triVert k‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_eq_of_mem_sphere u, norm_triVert]
        _ = 2 := by norm_num
    nlinarith
  exact max_le ((hcomp 0).trans (le_max_left _ _))
    (max_le ((hcomp 1).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((hcomp 2).trans ((le_max_right _ _).trans (le_max_right _ _))))

/-- Optimal continuous value for `spikeTriConstraint` is $3\sqrt{3} / (2\pi)$. -/
theorem contOptVal_spikeTri :
    contOptVal spikeTriConstraint = 3 * Real.sqrt 3 / (2 * Real.pi) := by
  refine le_antisymm ?_ ?_
  · have hle := contOptVal_le_meanRadius equilateralTri_mem_contFeasible_spikeTri
    rwa [meanRadius_equilateralTri] at hle
  · have hne : (ConvexBody.meanRadius '' contFeasible spikeTriConstraint).Nonempty :=
      ⟨_, equilateralTri, equilateralTri_mem_contFeasible_spikeTri, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨K, hK, rfl⟩
    refine meanRadius_ge_of_one_le_innerSupportFun_triVert fun k ↦ ?_
    have h := hK (triVertUnit k)
    rwa [spikeTriConstraint_triVertUnit, coe_triVertUnit] at h

/-- `equilateralTri` is the unique optimal contour in $\mathcal{C}^0$ for `spikeTriConstraint`. -/
theorem contNearOpt_spikeTri_zero :
    contNearOpt spikeTriConstraint 0 = {equilateralTri} := by
  ext K
  rw [mem_contNearOpt, Set.mem_singleton_iff]
  refine ⟨fun ⟨hK_feas, hK_opt⟩ ↦ ?_, fun hK ↦ ?_⟩
  · refine eq_equilateralTri_of_mem_contFeasible_vertices (fun k ↦ ?_) ?_
    · have h := hK_feas (triVertUnit k)
      rwa [spikeTriConstraint_triVertUnit, coe_triVertUnit] at h
    · linarith [contOptVal_spikeTri]
  · rw [hK]
    exact ⟨equilateralTri_mem_contFeasible_spikeTri,
      by rw [meanRadius_equilateralTri, contOptVal_spikeTri, sub_self]⟩

end SpikeTriangleExample

/-! ### 4. Support-Function Constraint (`exam:nice_tri`) -/

section NiceTriangleExample

/-- Smooth-triangle outreach constraint `niceTriConstraint u = equilateralTri.innerSupportFun u.1`
from `exam:nice_tri`. -/
def niceTriConstraint (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  equilateralTri.innerSupportFun u.1

/-- Definitional unfolding of `niceTriConstraint`. -/
theorem niceTriConstraint_def (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    niceTriConstraint u = equilateralTri.innerSupportFun u.1 := (rfl)

/-- Evaluation of `niceTriConstraint`. -/
@[simp, grind =]
theorem niceTriConstraint_apply (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    niceTriConstraint u = equilateralTri.innerSupportFun u.1 := (rfl)

/-- Trigonometric formula for `niceTriConstraint` along `planarUnitDir θ`:
$C(u(\theta)) = \max\{\cos\theta, \cos(\theta - 2\pi/3), \cos(\theta - 4\pi/3)\}$. -/
theorem niceTriConstraint_eq_cos_max (θ : ℝ) :
    niceTriConstraint (planarUnitDir θ) =
      max (Real.cos θ)
        (max (Real.cos (θ - 2 * Real.pi / 3)) (Real.cos (θ - 4 * Real.pi / 3))) :=
  equilateralTri_innerSupportFun_planarUnitDir θ

private lemma norm_planarUnitDir_sub_eq (a b : ℝ) :
    ‖(planarUnitDir a).1 - (planarUnitDir b).1‖ = 2 * |Real.sin ((a - b) / 2)| := by
  have hsq : ‖(planarUnitDir a).1 - (planarUnitDir b).1‖ ^ 2 =
      (2 * Real.sin ((a - b) / 2)) ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere (planarUnitDir a),
      norm_eq_of_mem_sphere (planarUnitDir b), inner_planarUnitDir_self]
    have hcos : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have h := Real.sin_sq_eq_half_sub ((a - b) / 2)
      rw [two_mul, add_halves] at h
      linarith
    linarith
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hsqrt

private lemma abs_sin_le_sqrt_three_div_two_of_abs_le {x : ℝ} (hx : |x| ≤ Real.pi / 3) :
    |Real.sin x| ≤ Real.sqrt 3 / 2 := by
  have hpi : |x| ≤ Real.pi := hx.trans (by linarith [Real.pi_pos])
  have habs : |Real.sin x| = Real.sin |x| := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 ((le_abs_self x).trans hpi))]
    · rw [abs_of_nonpos h0, ← abs_neg (Real.sin x), ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
          ((neg_le_abs x).trans hpi))]
  rw [habs, ← Real.sin_pi_div_three]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos, abs_nonneg x]) (by linarith [Real.pi_pos]) hx

private lemma abs_sin_half_sub_le_sin_half_add {α β : ℝ}
    (hα : α ∈ Icc 0 (2 * Real.pi / 3)) (hβ : β ∈ Icc 0 (2 * Real.pi / 3)) :
    |Real.sin ((α - β) / 2)| ≤ Real.sin ((α + β) / 2) := by
  let x : ℝ := (α + β) / 2
  let y : ℝ := (α - β) / 2
  have hx_nn : 0 ≤ x := by dsimp [x]; linarith [hα.1, hβ.1]
  have hx_le : x ≤ 2 * Real.pi / 3 := by dsimp [x]; linarith [hα.2, hβ.2]
  have hy_abs1 : |y| ≤ x :=
    abs_le.mpr ⟨by dsimp [x, y]; linarith [hα.1], by dsimp [x, y]; linarith [hβ.1]⟩
  have hy_abs2 : |y| ≤ 2 * Real.pi / 3 - x :=
    abs_le.mpr ⟨by dsimp [x, y]; linarith [hβ.2], by dsimp [x, y]; linarith [hα.2]⟩
  have hy_pi : |y| ≤ Real.pi := hy_abs1.trans (hx_le.trans (by linarith [Real.pi_pos]))
  have habs_sin : |Real.sin y| = Real.sin |y| := by
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 ((le_abs_self y).trans hy_pi))]
    · rw [abs_of_nonpos h0, ← abs_neg (Real.sin y), ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
          ((neg_le_abs y).trans hy_pi))]
  rw [habs_sin]
  rcases le_or_gt x (Real.pi / 2) with hx2 | hx2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, abs_nonneg y]) hx2 hy_abs1
  · rw [← Real.sin_pi_sub x]
    have hpi_x_le : Real.pi - x ≤ Real.pi / 2 := by linarith
    have hy_le_pix : |y| ≤ Real.pi - x := by linarith [Real.pi_pos]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, abs_nonneg y]) hpi_x_le hy_le_pix

private lemma niceTriConstraint_lipschitz_same_arc {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Icc (-(Real.pi / 3)) (Real.pi / 3))
    (h2 : θ₂ ∈ Icc (-(Real.pi / 3)) (Real.pi / 3)) :
    |niceTriConstraint (planarUnitDir θ₁) - niceTriConstraint (planarUnitDir θ₂)| ≤
      (Real.sqrt 3 / 2) * ‖(planarUnitDir θ₁).1 - (planarUnitDir θ₂).1‖ := by
  rw [niceTriConstraint_apply, niceTriConstraint_apply,
    equilateralTri_innerSupportFun_eq_cos_on_arc h1,
    equilateralTri_innerSupportFun_eq_cos_on_arc h2,
    Real.cos_sub_cos, norm_planarUnitDir_sub_eq]
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hmid : |(θ₁ + θ₂) / 2| ≤ Real.pi / 3 :=
    abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hsin := abs_sin_le_sqrt_three_div_two_of_abs_le hmid
  have h2sin : 0 ≤ 2 * |Real.sin ((θ₁ - θ₂) / 2)| := mul_nonneg zero_le_two (abs_nonneg _)
  calc 2 * |Real.sin ((θ₁ + θ₂) / 2)| * |Real.sin ((θ₁ - θ₂) / 2)|
      = |Real.sin ((θ₁ + θ₂) / 2)| * (2 * |Real.sin ((θ₁ - θ₂) / 2)|) := by ring
    _ ≤ (Real.sqrt 3 / 2) * (2 * |Real.sin ((θ₁ - θ₂) / 2)|) :=
        mul_le_mul_of_nonneg_right hsin h2sin

private lemma niceTriConstraint_lipschitz_adj_arc {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Icc (-(Real.pi / 3)) (Real.pi / 3))
    (h2 : θ₂ ∈ Icc (Real.pi / 3) Real.pi) :
    |niceTriConstraint (planarUnitDir θ₁) - niceTriConstraint (planarUnitDir θ₂)| ≤
      (Real.sqrt 3 / 2) * ‖(planarUnitDir θ₁).1 - (planarUnitDir θ₂).1‖ := by
  let β : ℝ := Real.pi / 3 - θ₁
  let α : ℝ := θ₂ - Real.pi / 3
  have hα : α ∈ Icc 0 (2 * Real.pi / 3) :=
    ⟨by dsimp [α]; linarith [h2.1], by dsimp [α]; linarith [h2.2]⟩
  have hβ : β ∈ Icc 0 (2 * Real.pi / 3) :=
    ⟨by dsimp [β]; linarith [h1.2], by dsimp [β]; linarith [h1.1]⟩
  have hθ₁_eq : niceTriConstraint (planarUnitDir θ₁) = Real.cos (Real.pi / 3 - β) := by
    rw [niceTriConstraint_apply, equilateralTri_innerSupportFun_eq_cos_on_arc h1]
    congr 1; dsimp [β]; ring
  have hθ₂_eq : niceTriConstraint (planarUnitDir θ₂) = Real.cos (Real.pi / 3 - α) := by
    rw [niceTriConstraint_apply]
    have hsh : planarUnitDir θ₂ = planarUnitDir ((θ₂ - 2 * Real.pi / 3) + 2 * Real.pi / 3) := by
      congr 1; ring
    rw [hsh, equilateralTri_innerSupportFun_periodic_shift,
      equilateralTri_innerSupportFun_eq_cos_on_arc ⟨by linarith [h2.1], by linarith [h2.2]⟩,
      ← Real.cos_neg]
    congr 1; dsimp [α]; ring
  rw [hθ₁_eq, hθ₂_eq, Real.cos_sub_cos, norm_planarUnitDir_sub_eq]
  have harg1 : ((Real.pi / 3 - β) + (Real.pi / 3 - α)) / 2 = Real.pi / 3 - (α + β) / 2 := by ring
  have harg2 : ((Real.pi / 3 - β) - (Real.pi / 3 - α)) / 2 = (α - β) / 2 := by ring
  have harg3 : (θ₁ - θ₂) / 2 = -((α + β) / 2) := by dsimp [α, β]; ring
  rw [harg1, harg2, harg3, Real.sin_neg, abs_neg,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hα.1, hβ.1]) (by linarith [hα.2, hβ.2, Real.pi_pos])),
    abs_mul, abs_mul, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hmid : |Real.pi / 3 - (α + β) / 2| ≤ Real.pi / 3 :=
    abs_le.mpr ⟨by linarith [hα.2, hβ.2], by linarith [hα.1, hβ.1]⟩
  have h1_bound := abs_sin_le_sqrt_three_div_two_of_abs_le hmid
  have h2_bound := abs_sin_half_sub_le_sin_half_add hα hβ
  calc 2 * |Real.sin (Real.pi / 3 - (α + β) / 2)| * |Real.sin ((α - β) / 2)|
      = 2 * (|Real.sin (Real.pi / 3 - (α + β) / 2)| * |Real.sin ((α - β) / 2)|) := by ring
    _ ≤ 2 * ((Real.sqrt 3 / 2) * Real.sin ((α + β) / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h1_bound h2_bound (abs_nonneg _) (by positivity)) zero_le_two
    _ = (Real.sqrt 3 / 2) * (2 * Real.sin ((α + β) / 2)) := by ring

private lemma niceTriConstraint_neg (θ : ℝ) :
    niceTriConstraint (planarUnitDir (-θ)) = niceTriConstraint (planarUnitDir θ) := by
  rw [niceTriConstraint_eq_cos_max, niceTriConstraint_eq_cos_max, Real.cos_neg]
  have h1 : Real.cos (-θ - 2 * Real.pi / 3) = Real.cos (θ - 4 * Real.pi / 3) := by
    rw [← Real.cos_neg, show -(-θ - 2 * Real.pi / 3) = (θ - 4 * Real.pi / 3) + 2 * Real.pi by
      ring, Real.cos_add_two_pi]
  have h2 : Real.cos (-θ - 4 * Real.pi / 3) = Real.cos (θ - 2 * Real.pi / 3) := by
    rw [← Real.cos_neg, show -(-θ - 4 * Real.pi / 3) = (θ - 2 * Real.pi / 3) + 2 * Real.pi by
      ring, Real.cos_add_two_pi]
  rw [h1, h2, max_comm (Real.cos (θ - 4 * Real.pi / 3)) (Real.cos (θ - 2 * Real.pi / 3))]

private lemma niceTriConstraint_shift_two_pi_div_three (θ : ℝ) :
    niceTriConstraint (planarUnitDir (θ + 2 * Real.pi / 3)) =
      niceTriConstraint (planarUnitDir θ) :=
  equilateralTri_innerSupportFun_periodic_shift θ

/-- `niceTriConstraint` is $(\sqrt{3}/2)$-Lipschitz on $S^1$. -/
theorem niceTriConstraint_lipschitz (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    |niceTriConstraint u - niceTriConstraint v| ≤ (Real.sqrt 3 / 2) * ‖u.1 - v.1‖ := by
  let shiftAngle : ℝ → ℝ := fun α ↦
    α - (⌊(α + Real.pi / 3) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  have hshift_eq : ∀ α : ℝ, planarUnitDir α = planarUnitDir (shiftAngle α) := fun α ↦ by
    have h := planarUnitDir_add_int_mul_two_pi (-⌊(α + Real.pi / 3) / (2 * Real.pi)⌋) α
    rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h
    exact h.symm
  have hshift_mem : ∀ α : ℝ, shiftAngle α ∈ Ico (-(Real.pi / 3)) (5 * Real.pi / 3) := fun α ↦ by
    have hle := (le_div_iff₀ Real.two_pi_pos).mp
      (Int.floor_le ((α + Real.pi / 3) / (2 * Real.pi)))
    have hlt := (div_lt_iff₀ Real.two_pi_pos).mp
      (Int.lt_floor_add_one ((α + Real.pi / 3) / (2 * Real.pi)))
    exact ⟨by dsimp [shiftAngle]; linarith, by dsimp [shiftAngle]; linarith⟩
  obtain ⟨α₁, hα₁⟩ := exists_planarUnitDir_of_sphere u
  obtain ⟨α₂, hα₂⟩ := exists_planarUnitDir_of_sphere v
  rw [← hα₁, ← hα₂, hshift_eq α₁, hshift_eq α₂]
  have hmain : ∀ θ₁ ∈ Icc (-(Real.pi / 3)) (Real.pi / 3),
      ∀ θ₂ ∈ Ico (-(Real.pi / 3)) (5 * Real.pi / 3),
      |niceTriConstraint (planarUnitDir θ₁) - niceTriConstraint (planarUnitDir θ₂)| ≤
        (Real.sqrt 3 / 2) * ‖(planarUnitDir θ₁).1 - (planarUnitDir θ₂).1‖ := by
    intro θ₁ h1 θ₂ h2
    rcases le_or_gt θ₂ (Real.pi / 3) with h2a | h2a
    · exact niceTriConstraint_lipschitz_same_arc h1 ⟨h2.1, h2a⟩
    · rcases le_or_gt θ₂ Real.pi with h2b | h2b
      · exact niceTriConstraint_lipschitz_adj_arc h1 ⟨h2a.le, h2b⟩
      · have hrefl_eq : |niceTriConstraint (planarUnitDir θ₁) -
            niceTriConstraint (planarUnitDir θ₂)| =
            |niceTriConstraint (planarUnitDir (-θ₁)) -
              niceTriConstraint (planarUnitDir (2 * Real.pi - θ₂))| := by
          have h2pi : planarUnitDir (2 * Real.pi - θ₂) = planarUnitDir (-θ₂) := by
            rw [show 2 * Real.pi - θ₂ = -θ₂ + 2 * Real.pi by ring, planarUnitDir_add_two_pi]
          rw [h2pi, niceTriConstraint_neg, niceTriConstraint_neg]
        have hrefl_norm : ‖(planarUnitDir θ₁).1 - (planarUnitDir θ₂).1‖ =
            ‖(planarUnitDir (-θ₁)).1 - (planarUnitDir (2 * Real.pi - θ₂)).1‖ := by
          rw [norm_planarUnitDir_sub_eq, norm_planarUnitDir_sub_eq]
          have harg : (-θ₁ - (2 * Real.pi - θ₂)) / 2 = -((θ₁ - θ₂) / 2 + Real.pi) := by ring
          rw [harg, Real.sin_neg, abs_neg, Real.sin_add_pi, abs_neg]
        rw [hrefl_eq, hrefl_norm]
        exact niceTriConstraint_lipschitz_adj_arc ⟨by linarith [h1.2], by linarith [h1.1]⟩
          ⟨by linarith [h2.2], by linarith [h2b]⟩
  have hnorm_shift : ∀ a b c : ℝ,
      ‖(planarUnitDir a).1 - (planarUnitDir b).1‖ =
        ‖(planarUnitDir (a + c)).1 - (planarUnitDir (b + c)).1‖ := fun a b c ↦ by
    rw [norm_planarUnitDir_sub_eq, norm_planarUnitDir_sub_eq]
    congr 3; ring
  have h1_mem := hshift_mem α₁
  have h2_mem := hshift_mem α₂
  set θ₁ := shiftAngle α₁
  set θ₂ := shiftAngle α₂
  rcases le_or_gt θ₁ (Real.pi / 3) with h1a | h1a
  · exact hmain θ₁ ⟨h1_mem.1, h1a⟩ θ₂ h2_mem
  · rcases le_or_gt θ₁ Real.pi with h1b | h1b
    · let θ₁' := θ₁ - 2 * Real.pi / 3
      let θ₂' := shiftAngle (θ₂ - 2 * Real.pi / 3)
      have hc1 : niceTriConstraint (planarUnitDir θ₁) = niceTriConstraint (planarUnitDir θ₁') := by
        rw [show θ₁ = θ₁' + 2 * Real.pi / 3 by dsimp [θ₁']; ring,
          niceTriConstraint_shift_two_pi_div_three]
      have hc2 : niceTriConstraint (planarUnitDir θ₂) = niceTriConstraint (planarUnitDir θ₂') := by
        conv_rhs => dsimp only [θ₂']; rw [← hshift_eq]
        conv_lhs => rw [show θ₂ = (θ₂ - 2 * Real.pi / 3) + 2 * Real.pi / 3 by ring,
          niceTriConstraint_shift_two_pi_div_three]
      have hn : ‖(planarUnitDir θ₁).1 - (planarUnitDir θ₂).1‖ =
          ‖(planarUnitDir θ₁').1 - (planarUnitDir θ₂').1‖ := by
        conv_rhs => dsimp only [θ₂']; rw [← hshift_eq]
        exact hnorm_shift θ₁ θ₂ (-(2 * Real.pi / 3))
      rw [hc1, hc2, hn]
      exact hmain θ₁' ⟨by dsimp [θ₁']; linarith, by dsimp [θ₁']; linarith⟩ θ₂'
        (hshift_mem (θ₂ - 2 * Real.pi / 3))
    · let θ₁' := θ₁ - 4 * Real.pi / 3
      let θ₂' := shiftAngle (θ₂ - 4 * Real.pi / 3)
      have hc1 : niceTriConstraint (planarUnitDir θ₁) = niceTriConstraint (planarUnitDir θ₁') := by
        rw [show θ₁ = (θ₁' + 2 * Real.pi / 3) + 2 * Real.pi / 3 by dsimp [θ₁']; ring,
          niceTriConstraint_shift_two_pi_div_three, niceTriConstraint_shift_two_pi_div_three]
      have hc2 : niceTriConstraint (planarUnitDir θ₂) = niceTriConstraint (planarUnitDir θ₂') := by
        conv_rhs => dsimp only [θ₂']; rw [← hshift_eq]
        conv_lhs =>
          rw [show θ₂ = ((θ₂ - 4 * Real.pi / 3) + 2 * Real.pi / 3) + 2 * Real.pi / 3 by ring,
            niceTriConstraint_shift_two_pi_div_three, niceTriConstraint_shift_two_pi_div_three]
      have hn : ‖(planarUnitDir θ₁).1 - (planarUnitDir θ₂).1‖ =
          ‖(planarUnitDir θ₁').1 - (planarUnitDir θ₂').1‖ := by
        conv_rhs => dsimp only [θ₂']; rw [← hshift_eq]
        exact hnorm_shift θ₁ θ₂ (-(4 * Real.pi / 3))
      rw [hc1, hc2, hn]
      exact hmain θ₁' ⟨by dsimp [θ₁']; linarith, by dsimp [θ₁']; linarith [h1_mem.2]⟩ θ₂'
        (hshift_mem (θ₂ - 4 * Real.pi / 3))

/-- At every triangle vertex direction `triVertUnit k`, `niceTriConstraint` equals `1`. -/
theorem niceTriConstraint_triVertUnit (k : Fin 3) :
    niceTriConstraint (triVertUnit k) = 1 := by
  rw [niceTriConstraint_apply, coe_triVertUnit, equilateralTri_innerSupportFun]
  have hle : ∀ j : Fin 3, ⟪triVert j, triVert k⟫_ℝ ≤ 1 := fun j ↦ by
    have h := real_inner_le_norm (triVert j) (triVert k)
    rwa [norm_triVert, norm_triVert, mul_one] at h
  have hself : ⟪triVert k, triVert k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_triVert, one_pow]
  refine le_antisymm (max_le (hle 0) (max_le (hle 1) (hle 2))) ?_
  fin_cases k
  · exact (hself.symm.le).trans (le_max_left _ _)
  · exact (hself.symm.le).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hself.symm.le).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- `equilateralTri` is continuously feasible for `niceTriConstraint`. -/
theorem equilateralTri_mem_contFeasible_niceTri :
    equilateralTri ∈ contFeasible niceTriConstraint := by
  rw [mem_contFeasible]
  intro u
  rw [niceTriConstraint_apply]

/-- Optimal continuous value for `niceTriConstraint` is $3\sqrt{3} / (2\pi)$. -/
theorem contOptVal_niceTri :
    contOptVal niceTriConstraint = 3 * Real.sqrt 3 / (2 * Real.pi) := by
  refine le_antisymm ?_ ?_
  · have hle := contOptVal_le_meanRadius equilateralTri_mem_contFeasible_niceTri
    rwa [meanRadius_equilateralTri] at hle
  · have hne : (ConvexBody.meanRadius '' contFeasible niceTriConstraint).Nonempty :=
      ⟨_, equilateralTri, equilateralTri_mem_contFeasible_niceTri, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨K, hK, rfl⟩
    refine meanRadius_ge_of_one_le_innerSupportFun_triVert fun k ↦ ?_
    have h := hK (triVertUnit k)
    rwa [niceTriConstraint_triVertUnit, coe_triVertUnit] at h

/-- `equilateralTri` is the unique optimal contour in $\mathcal{C}^0$ for `niceTriConstraint`. -/
theorem contNearOpt_niceTri_zero :
    contNearOpt niceTriConstraint 0 = {equilateralTri} := by
  ext K
  rw [mem_contNearOpt, Set.mem_singleton_iff]
  refine ⟨fun ⟨hK_feas, hK_opt⟩ ↦ ?_, fun hK ↦ ?_⟩
  · refine eq_equilateralTri_of_mem_contFeasible_vertices (fun k ↦ ?_) ?_
    · have h := hK_feas (triVertUnit k)
      rwa [niceTriConstraint_triVertUnit, coe_triVertUnit] at h
    · linarith [contOptVal_niceTri]
  · rw [hK]
    exact ⟨equilateralTri_mem_contFeasible_niceTri,
      by rw [meanRadius_equilateralTri, contOptVal_niceTri, sub_self]⟩

/-- For `niceTriConstraint = equilateralTri.innerSupportFun`, every outer LP-feasible
polyhedron `BPrimeBody u B` automatically contains `equilateralTri` and hence is continuously
feasible without inflation. -/
theorem BPrimeBody_mem_contFeasible_niceTri {m : ℕ}
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    {p : Fin m → EuclideanSpace ℝ (Fin 2)} {B : Fin m → ℝ}
    (hpB : IsLPFeasible niceTriConstraint u p B)
    (hne : (BPrime u B).Nonempty)
    (hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ i : Fin m, 0 < ⟪v.1, (u i).1⟫_ℝ) :
    BPrimeBody u B hne hspan ∈ contFeasible niceTriConstraint := by
  have hle : equilateralTri ≤ BPrimeBody u B hne hspan := by
    intro x hx
    rw [mem_BPrimeBody]
    intro i
    rw [real_inner_comm]
    have h1 := equilateralTri.inner_le_innerSupportFun (u i).1 hx
    have h2 : niceTriConstraint (u i) ≤ B i := (hpB.1 i).trans (hpB.2 i i)
    rw [niceTriConstraint_apply] at h2
    exact h1.trans h2
  rw [mem_contFeasible]
  intro v
  rw [niceTriConstraint_apply]
  exact ConvexBody.innerSupportFun_mono hle v.1

end NiceTriangleExample

end Papers.arxiv_2308_01753

end
