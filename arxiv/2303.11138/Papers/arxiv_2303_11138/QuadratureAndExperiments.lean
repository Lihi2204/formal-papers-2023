module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Morrison, Benjamin P. Russo,
   Yingzhao Lian, Rushikesh Kamalapurkar, "Fault Detection via Occupation Kernel Principal
   Component Analysis", arXiv:2303.11138 (v2), https://arxiv.org/abs/2303.11138, DOI:
   https://doi.org/10.1109/LCSYS.2023.3287568. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11138.OKPCA
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Composite Simpson Quadrature and Dynamical System Experiments

This module formalizes Section 4 (Experiments) of Morrison, Russo, Lian, and Kamalapurkar,
*Fault Detection via Occupation Kernel Principal Component Analysis* (`arXiv:2303.11138v2`),
together with the irregular-grid composite Simpson quadrature and discretized OKPCA reconstruction
error from the authors' companion implementation (`genSimpsonsRuleWeights.m` and
`OKPCAReconstructionError.m`).

## Main declarations

* `Papers.arxiv_2303_11138.simpsonLeftWeight`,
  `Papers.arxiv_2303_11138.simpsonMidWeight`,
  `Papers.arxiv_2303_11138.simpsonRightWeight`,
  `Papers.arxiv_2303_11138.compositeSimpsonWeights`,
  `Papers.arxiv_2303_11138.compositeSimpson_exact_quadratic`: irregular-grid composite
  Simpson quadrature weights for odd-length trajectory samples (`2 * m + 1` nodes) and exactness
  on quadratic polynomials.
* `Papers.arxiv_2303_11138.quadratureGramMatrix`,
  `Papers.arxiv_2303_11138.posSemidef_quadratureGramMatrix`,
  `Papers.arxiv_2303_11138.quadratureOKPCAReconstructionError`,
  `Papers.arxiv_2303_11138.quadratureOKPCAReconstructionError_train_eq`,
  `Papers.arxiv_2303_11138.quadratureOKPCAReconstructionError_nonneg`: positive semidefiniteness
  of the quadrature-discretized occupation-kernel Gram matrix on variable-length irregularly
  sampled trajectories, evaluation on training trajectories, and nonnegativity of the discretized
  Hoffman reconstruction error.
* `Papers.arxiv_2303_11138.exists_unique_global_dissipative_ode`: global existence, uniqueness,
  and ball forward-invariance on `[0, T]` for $C^1$ dissipative autonomous vector fields.
* `Papers.arxiv_2303_11138.academicNominalField`,
  `Papers.arxiv_2303_11138.academicFaultyField`,
  `Papers.arxiv_2303_11138.academicNominal_exists_unique_global_solution`,
  `Papers.arxiv_2303_11138.academicFaulty_exists_unique_global_solution`,
  `Papers.arxiv_2303_11138.academicNominal_trajectory_ne_academicFaulty`: Experiment 1 nominal
  and faulty 2D nonlinear systems, $C^\infty$ regularity, energy dissipation, unit-disk
  invariance, global well-posedness on `[0, T]`, and trajectory separation from `(1, 0)`.
* `Papers.arxiv_2303_11138.quadClosedLoopField`,
  `Papers.arxiv_2303_11138.contDiffAt_quadClosedLoopField`,
  `Papers.arxiv_2303_11138.quadClosedLoopField_exists_unique_local`,
  `Papers.arxiv_2303_11138.quad_models_pairwise_distinct`,
  `Papers.arxiv_2303_11138.quad_trajectories_pairwise_distinct`: Experiment 2 17-state
  PID-controlled quadrotor dynamics under nominal, major-fault, and minor-fault gain regimes,
  $C^\infty$ regularity on `{z | z 5 < 9.81}`, local well-posedness for all initial conditions
  in the unit-box domain, and pairwise distinctness of vector fields and local trajectories.

## Source correspondence

From `main.tex` and
`code/`:

* Section 1 (`main.tex:61, 76`) and `code/OKPCA/lib/genSimpsonsRuleWeights.m`:
  `simpsonLeftWeight`, `simpsonMidWeight`, `simpsonRightWeight`, `compositeSimpsonWeights`,
  `compositeSimpson_exact_quadratic`.
* `code/OKPCA/lib/OKPCAReconstructionError.m`: `quadOccInner`, `quadratureGramMatrix`,
  `posSemidef_quadratureGramMatrix`, `posSemidef_centeredQuadratureGramMatrix`,
  `quadratureOKPCAReconstructionError`, `quadratureOKPCAReconstructionError_train_eq`,
  `quadratureOKPCAReconstructionError_eq_hoffmanRecError`,
  `quadratureOKPCAReconstructionError_nonneg`.
* Section 4, Experiment 1 (`main.tex:231-301`) and
  `code/OKPCA/examples/Academic/academicExample.m`: `academicNominalField`,
  `academicFaultyField`, `contDiff_academicNominalField`, `contDiff_academicFaultyField`,
  `inner_self_academicNominalField_le`, `inner_self_academicFaultyField_le`,
  `academicNominal_exists_unique_global_solution`, `academicFaulty_exists_unique_global_solution`,
  `academicNominal_trajectory_ne_academicFaulty`.
* Section 4, Experiment 2 (`main.tex:302-342`) and
  `code/OKPCA/examples/{Quadrotor,RevisedQuadrotorForExp2}` (`quadOpenLoop.m`, `quadControl.m`,
  `normalModel.m`, `faultyModel.m`):
  `quadClosedLoopField`, `quadDomain`, `contDiffAt_quadClosedLoopField`,
  `quadClosedLoopField_exists_unique_local`, `quad_models_pairwise_distinct`,
  `quad_trajectories_pairwise_distinct`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11138

open PaperLib
open scoped Real InnerProductSpace ComplexOrder _root_.Matrix Topology NNReal

/-! ### Irregular-Grid Composite Simpson Quadrature & Discretized OKPCA -/

section SimpsonQuadrature

/-- Left-node weight `η_i = (2 h_a^3 - h_b^3 + 3 h_b h_a^2) / (6 h_a (h_b + h_a))` on a single
irregular Simpson panel with subinterval widths `h_a = t_{2i+1} - t_{2i}` and
`h_b = t_{2i+2} - t_{2i+1}`. -/
def simpsonLeftWeight (ha hb : ℝ) : ℝ :=
  (2 * ha ^ 3 - hb ^ 3 + 3 * hb * ha ^ 2) / (6 * ha * (hb + ha))

/-- Midpoint-node weight `β_i = (h_b^3 + h_a^3 + 3 h_b h_a (h_b + h_a)) / (6 h_b h_a)` on a
single irregular Simpson panel. -/
def simpsonMidWeight (ha hb : ℝ) : ℝ :=
  (hb ^ 3 + ha ^ 3 + 3 * hb * ha * (hb + ha)) / (6 * hb * ha)

/-- Right-node weight `α_i = (2 h_b^3 - h_a^3 + 3 h_a h_b^2) / (6 h_b (h_b + h_a))` on a single
irregular Simpson panel. -/
def simpsonRightWeight (ha hb : ℝ) : ℝ :=
  (2 * hb ^ 3 - ha ^ 3 + 3 * ha * hb ^ 2) / (6 * hb * (hb + ha))

/-- On a uniform grid `h_a = h_b = h` (`h ≠ 0`), the single-panel Simpson weights reduce to
`(h / 3, 4 * h / 3, h / 3)`. -/
theorem simpsonPanel_uniform_weights {h : ℝ} (hh : h ≠ 0) :
    simpsonLeftWeight h h = h / 3 ∧
      simpsonMidWeight h h = 4 * h / 3 ∧
      simpsonRightWeight h h = h / 3 := by
  simp only [simpsonLeftWeight, simpsonMidWeight, simpsonRightWeight]
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hh]; ring

/-- Closed-form integral of a quadratic polynomial `c₀ + c₁ * t + c₂ * t ^ 2` on `[a, b]`. -/
theorem integral_quadratic (c₀ c₁ c₂ a b : ℝ) :
    ∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ c₀ + c₁ * t) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₀ + c₁ * t).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₂ * t ^ 2).intervalIntegrable a b
  have h1' : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₁ * t).intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable a b) h1',
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  simp only [smul_eq_mul]
  ring

/-- A single irregular Simpson panel `(t₀, t₁, t₂)` integrates every quadratic polynomial
`p(t) = c₀ + c₁ * t + c₂ * t ^ 2` exactly on `[t₀, t₂]`. -/
theorem simpsonPanel_exact_quadratic {t₀ t₁ t₂ : ℝ}
    (ha : t₁ - t₀ ≠ 0) (hb : t₂ - t₁ ≠ 0) (hab : (t₂ - t₁) + (t₁ - t₀) ≠ 0)
    (c₀ c₁ c₂ : ℝ) :
    simpsonLeftWeight (t₁ - t₀) (t₂ - t₁) * (c₀ + c₁ * t₀ + c₂ * t₀ ^ 2) +
      simpsonMidWeight (t₁ - t₀) (t₂ - t₁) * (c₀ + c₁ * t₁ + c₂ * t₁ ^ 2) +
      simpsonRightWeight (t₁ - t₀) (t₂ - t₁) * (c₀ + c₁ * t₂ + c₂ * t₂ ^ 2) =
      ∫ t in t₀..t₂, (c₀ + c₁ * t + c₂ * t ^ 2) := by
  rw [integral_quadratic]
  simp only [simpsonLeftWeight, simpsonMidWeight, simpsonRightWeight]
  field_simp [ha, hb, hab]
  ring

/-- Composite irregular-grid Simpson quadrature weights for `2 * m + 1` time nodes `t`,
accumulated across `m` panels `i = 0, …, m - 1`. -/
def compositeSimpsonWeights {m : ℕ} (t : Fin (2 * m + 1) → ℝ) (k : Fin (2 * m + 1)) : ℝ :=
  ∑ i : Fin m,
    let ha := t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩
    let hb := t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩
    (if k.1 = 2 * i.1 then simpsonLeftWeight ha hb else 0) +
    (if k.1 = 2 * i.1 + 1 then simpsonMidWeight ha hb else 0) +
    (if k.1 = 2 * i.1 + 2 then simpsonRightWeight ha hb else 0)

private lemma sum_fin_ite_val {n r : ℕ} (hr : r < n) (c : ℝ) :
    (∑ k : Fin n, if k.1 = r then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨r, hr⟩]
  · simp
  · intro k _ hk
    have hne : k.1 ≠ r := fun h ↦ hk (Fin.ext h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Decomposition of the composite Simpson quadrature sum `∑ k, w k * f (t k)` as the sum of
single-panel Simpson rules over `i : Fin m`. -/
theorem sum_compositeSimpsonWeights_mul {m : ℕ} (t : Fin (2 * m + 1) → ℝ) (f : ℝ → ℝ) :
    (∑ k : Fin (2 * m + 1), compositeSimpsonWeights t k * f (t k)) =
      ∑ i : Fin m,
        let ha := t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩
        let hb := t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩
        simpsonLeftWeight ha hb * f (t ⟨2 * i.1, by omega⟩) +
          simpsonMidWeight ha hb * f (t ⟨2 * i.1 + 1, by omega⟩) +
          simpsonRightWeight ha hb * f (t ⟨2 * i.1 + 2, by omega⟩) := by
  simp only [compositeSimpsonWeights, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 :
      (∑ k : Fin (2 * m + 1),
        (if k.1 = 2 * i.1 then
          simpsonLeftWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
            (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩)
        else 0) * f (t k)) =
        simpsonLeftWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
          (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩) * f (t ⟨2 * i.1, by omega⟩) := by
    have hcongr :
        (∑ k : Fin (2 * m + 1),
          (if k.1 = 2 * i.1 then
            simpsonLeftWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
              (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩)
          else 0) * f (t k)) =
          ∑ k : Fin (2 * m + 1),
            if k.1 = 2 * i.1 then
              simpsonLeftWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
                (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩) *
                f (t ⟨2 * i.1, by omega⟩)
            else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · obtain ⟨kv, hkv⟩ := k
        subst hk
        rfl
      · simp
    rw [hcongr, sum_fin_ite_val (by omega)]
  have h2 :
      (∑ k : Fin (2 * m + 1),
        (if k.1 = 2 * i.1 + 1 then
          simpsonMidWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
            (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩)
        else 0) * f (t k)) =
        simpsonMidWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
          (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩) *
          f (t ⟨2 * i.1 + 1, by omega⟩) := by
    have hcongr :
        (∑ k : Fin (2 * m + 1),
          (if k.1 = 2 * i.1 + 1 then
            simpsonMidWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
              (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩)
          else 0) * f (t k)) =
          ∑ k : Fin (2 * m + 1),
            if k.1 = 2 * i.1 + 1 then
              simpsonMidWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
                (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩) *
                f (t ⟨2 * i.1 + 1, by omega⟩)
            else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · obtain ⟨kv, hkv⟩ := k
        subst hk
        rfl
      · simp
    rw [hcongr, sum_fin_ite_val (by omega)]
  have h3 :
      (∑ k : Fin (2 * m + 1),
        (if k.1 = 2 * i.1 + 2 then
          simpsonRightWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
            (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩)
        else 0) * f (t k)) =
        simpsonRightWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
          (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩) *
          f (t ⟨2 * i.1 + 2, by omega⟩) := by
    have hcongr :
        (∑ k : Fin (2 * m + 1),
          (if k.1 = 2 * i.1 + 2 then
            simpsonRightWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
              (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩)
          else 0) * f (t k)) =
          ∑ k : Fin (2 * m + 1),
            if k.1 = 2 * i.1 + 2 then
              simpsonRightWeight (t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩)
                (t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩) *
                f (t ⟨2 * i.1 + 2, by omega⟩)
            else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · obtain ⟨kv, hkv⟩ := k
        subst hk
        rfl
      · simp
    rw [hcongr, sum_fin_ite_val (by omega)]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h1, h2, h3]

/-- **Exactness of irregular-grid composite Simpson's rule on quadratic polynomials**: for any
strictly increasing time grid `t : Fin (2 * m + 1) → ℝ`, `compositeSimpsonWeights t` integrates
every quadratic polynomial `p(x) = c₀ + c₁ * x + c₂ * x ^ 2` with zero quadrature error on
`[t 0, t (Fin.last (2 * m))]`. -/
theorem compositeSimpson_exact_quadratic {m : ℕ} {t : Fin (2 * m + 1) → ℝ} (ht : StrictMono t)
    (c₀ c₁ c₂ : ℝ) :
    (∑ k : Fin (2 * m + 1), compositeSimpsonWeights t k * (c₀ + c₁ * t k + c₂ * t k ^ 2)) =
      ∫ x in (t 0)..(t (Fin.last (2 * m))), (c₀ + c₁ * x + c₂ * x ^ 2) := by
  rw [sum_compositeSimpsonWeights_mul t (fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2)]
  let a : ℕ → ℝ := fun k ↦ if hk : 2 * k < 2 * m + 1 then t ⟨2 * k, hk⟩ else t (Fin.last (2 * m))
  have ha0 : a 0 = t 0 := by
    simp [a]
  have ham : a m = t (Fin.last (2 * m)) := by
    simp [a, Fin.last]
  have hpanel :
      (∑ i : Fin m,
        let ha := t ⟨2 * i.1 + 1, by omega⟩ - t ⟨2 * i.1, by omega⟩
        let hb := t ⟨2 * i.1 + 2, by omega⟩ - t ⟨2 * i.1 + 1, by omega⟩
        simpsonLeftWeight ha hb * (c₀ + c₁ * t ⟨2 * i.1, by omega⟩ +
          c₂ * t ⟨2 * i.1, by omega⟩ ^ 2) +
        simpsonMidWeight ha hb * (c₀ + c₁ * t ⟨2 * i.1 + 1, by omega⟩ +
          c₂ * t ⟨2 * i.1 + 1, by omega⟩ ^ 2) +
        simpsonRightWeight ha hb * (c₀ + c₁ * t ⟨2 * i.1 + 2, by omega⟩ +
          c₂ * t ⟨2 * i.1 + 2, by omega⟩ ^ 2)) =
        ∑ k ∈ Finset.range m, ∫ x in (a k)..(a (k + 1)), (c₀ + c₁ * x + c₂ * x ^ 2) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < m := Finset.mem_range.mp hk
    rw [dite_eq_left hk']
    have hlt1 : t ⟨2 * k, by omega⟩ < t ⟨2 * k + 1, by omega⟩ :=
      ht (by simp [Fin.lt_def])
    have hlt2 : t ⟨2 * k + 1, by omega⟩ < t ⟨2 * k + 2, by omega⟩ :=
      ht (by simp [Fin.lt_def])
    have ha_ne : t ⟨2 * k + 1, by omega⟩ - t ⟨2 * k, by omega⟩ ≠ 0 :=
      sub_ne_zero.mpr hlt1.ne'
    have hb_ne : t ⟨2 * k + 2, by omega⟩ - t ⟨2 * k + 1, by omega⟩ ≠ 0 :=
      sub_ne_zero.mpr hlt2.ne'
    have hab_ne :
        (t ⟨2 * k + 2, by omega⟩ - t ⟨2 * k + 1, by omega⟩) +
          (t ⟨2 * k + 1, by omega⟩ - t ⟨2 * k, by omega⟩) ≠ 0 := by
      linarith
    have hak : a k = t ⟨2 * k, by omega⟩ := by
      dsimp only [a]
      rw [dite_eq_left (by omega)]
    have hak1 : a (k + 1) = t ⟨2 * k + 2, by omega⟩ := by
      dsimp only [a]
      rw [dite_eq_left (by omega)]
      congr 1
    rw [hak, hak1]
    exact simpsonPanel_exact_quadratic ha_ne hb_ne hab_ne c₀ c₁ c₂
  rw [hpanel,
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ (by fun_prop : Continuous fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2).intervalIntegrable
        (a k) (a (k + 1))),
    ha0, ham]

/-- Quadrature-discretized occupation-kernel inner product
`∑ r₁, ∑ r₂, w₁ r₁ * w₂ r₂ * k (x₁ r₁) (x₂ r₂)` for sampled trajectories of lengths `L₁, L₂`. -/
@[expose]
def quadOccInner {X : Type*} (k : X → X → ℝ) {L₁ L₂ : ℕ}
    (w₁ : Fin L₁ → ℝ) (x₁ : Fin L₁ → X) (w₂ : Fin L₂ → ℝ) (x₂ : Fin L₂ → X) : ℝ :=
  ∑ r₁ : Fin L₁, ∑ r₂ : Fin L₂, w₁ r₁ * w₂ r₂ * k (x₁ r₁) (x₂ r₂)

/-- Quadrature-discretized occupation-kernel Gram matrix `G_{i, j} = quadOccInner k (w i) (x i)
(w j) (x j)` for variable-length sampled trajectories. -/
@[expose]
def quadratureGramMatrix {X : Type*} (k : X → X → ℝ) {M : ℕ}
    (L : Fin M → ℕ) (w : ∀ j : Fin M, Fin (L j) → ℝ) (x : ∀ j : Fin M, Fin (L j) → X) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ quadOccInner k (w i) (x i) (w j) (x j)

/-- Entrywise evaluation of `quadratureGramMatrix`. -/
@[simp, grind =]
theorem quadratureGramMatrix_apply {X : Type*} (k : X → X → ℝ) {M : ℕ}
    (L : Fin M → ℕ) (w : ∀ j : Fin M, Fin (L j) → ℝ) (x : ∀ j : Fin M, Fin (L j) → X)
    (i j : Fin M) :
    quadratureGramMatrix k L w x i j = quadOccInner k (w i) (x i) (w j) (x j) := rfl

/-- Realization of `quadOccInner` as the inner product of discrete weighted occupation vectors in
the Kolmogorov RKHS of any positive-semidefinite kernel `k`. -/
theorem quadOccInner_eq_inner_kolmogorov {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {L₁ L₂ : ℕ}
    (w₁ : Fin L₁ → ℝ) (x₁ : Fin L₁ → X) (w₂ : Fin L₂ → ℝ) (x₂ : Fin L₂ → X) :
    quadOccInner k w₁ x₁ w₂ x₂ =
      ⟪∑ r₁ : Fin L₁, w₁ r₁ • Matrix.PosSemidef.kolmogorovFeature hk (x₁ r₁),
        ∑ r₂ : Fin L₂, w₂ r₂ • Matrix.PosSemidef.kolmogorovFeature hk (x₂ r₂)⟫_ℝ := by
  rw [quadOccInner, sum_inner]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right,
    Matrix.PosSemidef.inner_kolmogorovFeature hk, mul_assoc]

/-- **Positive semidefiniteness of the quadrature-discretized Gram matrix**: for any positive
semidefinite kernel `k`, any sample lengths `L j`, and any quadrature weights `w j`,
`quadratureGramMatrix k L w x` is positive semidefinite. -/
theorem posSemidef_quadratureGramMatrix {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {M : ℕ}
    (L : Fin M → ℕ) (w : ∀ j : Fin M, Fin (L j) → ℝ) (x : ∀ j : Fin M, Fin (L j) → X) :
    (quadratureGramMatrix k L w x).PosSemidef := by
  have heq :
      quadratureGramMatrix k L w x =
        Matrix.gram ℝ (fun j : Fin M ↦
          ∑ r : Fin (L j), w j r • Matrix.PosSemidef.kolmogorovFeature hk (x j r)) := by
    ext i j
    rw [quadratureGramMatrix_apply, Matrix.gram_apply, quadOccInner_eq_inner_kolmogorov hk]
  rw [heq]
  exact TauCeti.posSemidef_gram ℝ _

/-- Double centering preserves positive semidefiniteness of `quadratureGramMatrix`. -/
theorem posSemidef_centeredQuadratureGramMatrix {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {M : ℕ}
    (L : Fin M → ℕ) (w : ∀ j : Fin M, Fin (L j) → ℝ) (x : ∀ j : Fin M, Fin (L j) → X) :
    (Matrix.centerGram (quadratureGramMatrix k L w x)).PosSemidef :=
  PaperLib.Matrix.PosSemidef.centerGram (posSemidef_quadratureGramMatrix hk L w x)

/-- Quadrature-discretized OKPCA reconstruction error for a test trajectory `(L_te, w_te, x_te)`
relative to training trajectories `(L, w, x)` and eigenvectors `α : Fin N → Fin M → ℝ` of
`Matrix.centerGram (quadratureGramMatrix k L w x)`. -/
@[expose]
def quadratureOKPCAReconstructionError {X : Type*} (k : X → X → ℝ) {M N : ℕ}
    (L : Fin M → ℕ) (w : ∀ j : Fin M, Fin (L j) → ℝ) (x : ∀ j : Fin M, Fin (L j) → X)
    (α : Fin N → Fin M → ℝ) {L_te : ℕ} (w_te : Fin L_te → ℝ) (x_te : Fin L_te → X) : ℝ :=
  let G := quadratureGramMatrix k L w x
  let teTe := quadOccInner k w_te x_te w_te x_te
  let teTr : Fin M → ℝ := fun j ↦ quadOccInner k w_te x_te (w j) (x j)
  let normPhiTildeSq :=
    teTe - (2 / (M : ℝ)) * (∑ j : Fin M, teTr j) +
      (1 / ((M : ℝ) ^ 2)) * (∑ i : Fin M, ∑ j : Fin M, G i j)
  let projCoord : Fin N → ℝ := fun r ↦
    ∑ j : Fin M,
      (teTr j - (1 / (M : ℝ)) * (∑ n : Fin M, G n j) -
        (1 / (M : ℝ)) * (∑ l : Fin M, teTr l) +
        (1 / ((M : ℝ) ^ 2)) * (∑ n : Fin M, ∑ l : Fin M, G n l)) * α r j
  normPhiTildeSq - ∑ r : Fin N, (projCoord r) ^ 2

/-- Evaluation of `quadratureOKPCAReconstructionError` on a training trajectory `i : Fin M`
expressed directly in terms of the quadrature Gram matrix `G = quadratureGramMatrix k L w x`. -/
theorem quadratureOKPCAReconstructionError_train_eq {X : Type*} (k : X → X → ℝ) {M N : ℕ}
    (L : Fin M → ℕ) (w : ∀ j : Fin M, Fin (L j) → ℝ) (x : ∀ j : Fin M, Fin (L j) → X)
    (α : Fin N → Fin M → ℝ) (i : Fin M) :
    let G := quadratureGramMatrix k L w x
    quadratureOKPCAReconstructionError k L w x α (w i) (x i) =
      (G i i - (2 / (M : ℝ)) * (∑ j : Fin M, G i j) +
        (1 / ((M : ℝ) ^ 2)) * (∑ a : Fin M, ∑ b : Fin M, G a b)) -
        ∑ r : Fin N,
          (∑ j : Fin M,
            (G i j - (1 / (M : ℝ)) * (∑ n : Fin M, G n j) -
              (1 / (M : ℝ)) * (∑ l : Fin M, G i l) +
              (1 / ((M : ℝ) ^ 2)) * (∑ n : Fin M, ∑ l : Fin M, G n l)) * α r j) ^ 2 :=
  rfl

/-- Identity equating `quadratureOKPCAReconstructionError` with `InnerProductSpace.hoffmanRecError`
on the discrete Kolmogorov feature vectors `ψ_j = ∑ r, w j r • kolmogorovFeature hk (x j r)`. -/
theorem quadratureOKPCAReconstructionError_eq_hoffmanRecError {X : Type*}
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {M N : ℕ} [NeZero M]
    (L : Fin M → ℕ) (w : ∀ j : Fin M, Fin (L j) → ℝ) (x : ∀ j : Fin M, Fin (L j) → X)
    {α : Fin N → Fin M → ℝ} {lam : Fin N → ℝ}
    (heig : ∀ r, Matrix.centerGram (quadratureGramMatrix k L w x) *ᵥ α r = lam r • α r)
    (hlam : ∀ r, lam r ≠ 0) {L_te : ℕ} (w_te : Fin L_te → ℝ) (x_te : Fin L_te → X) :
    let ψ : Fin M → Matrix.PosSemidef.KolmogorovSpace hk := fun j ↦
      ∑ r : Fin (L j), w j r • Matrix.PosSemidef.kolmogorovFeature hk (x j r)
    let ψ_te : Matrix.PosSemidef.KolmogorovSpace hk :=
      ∑ r : Fin L_te, w_te r • Matrix.PosSemidef.kolmogorovFeature hk (x_te r)
    quadratureOKPCAReconstructionError k L w x α w_te x_te =
      InnerProductSpace.hoffmanRecError
        (fun r ↦ ∑ j : Fin M, α r j • ψ j)
        (ψ_te - InnerProductSpace.familyMean ψ) := by
  intro ψ ψ_te
  have hG : quadratureGramMatrix k L w x = Matrix.gram ℝ ψ := by
    ext i j
    rw [quadratureGramMatrix_apply, Matrix.gram_apply, quadOccInner_eq_inner_kolmogorov hk]
  have heig' : ∀ r, Matrix.centerGram (Matrix.gram ℝ ψ) *ᵥ α r = lam r • α r := by
    rwa [← hG]
  have hnorm_sq :
      ‖ψ_te - InnerProductSpace.familyMean ψ‖ ^ 2 =
        quadOccInner k w_te x_te w_te x_te -
          (2 / (M : ℝ)) * (∑ j : Fin M, quadOccInner k w_te x_te (w j) (x j)) +
          (1 / ((M : ℝ) ^ 2)) * (∑ i : Fin M, ∑ j : Fin M, quadratureGramMatrix k L w x i j) := by
    rw [InnerProductSpace.norm_sq_sub_familyMean_eq]
    have hself : ⟪ψ_te, ψ_te⟫_ℝ = quadOccInner k w_te x_te w_te x_te :=
      (quadOccInner_eq_inner_kolmogorov hk w_te x_te w_te x_te).symm
    have hcross (j : Fin M) : ⟪ψ_te, ψ j⟫_ℝ = quadOccInner k w_te x_te (w j) (x j) :=
      (quadOccInner_eq_inner_kolmogorov hk w_te x_te (w j) (x j)).symm
    have hgram (i j : Fin M) : ⟪ψ i, ψ j⟫_ℝ = quadratureGramMatrix k L w x i j := by
      rw [quadratureGramMatrix_apply, quadOccInner_eq_inner_kolmogorov hk]
    simp_rw [hself, hcross, hgram, Fintype.card_fin]
    ring
  have hcoord (r : Fin N) :
      ⟪ψ_te - InnerProductSpace.familyMean ψ, ∑ j : Fin M, α r j • ψ j⟫_ℝ =
        ∑ j : Fin M,
          (quadOccInner k w_te x_te (w j) (x j) -
            (1 / (M : ℝ)) * (∑ n : Fin M, quadratureGramMatrix k L w x n j) -
            (1 / (M : ℝ)) * (∑ l : Fin M, quadOccInner k w_te x_te (w l) (x l)) +
            (1 / ((M : ℝ) ^ 2)) *
              (∑ n : Fin M, ∑ l : Fin M, quadratureGramMatrix k L w x n l)) * α r j := by
    have hsum : ∑ j, α r j = 0 := Matrix.sum_eq_zero_of_centerGram_mulVec_eq (heig' r) (hlam r)
    rw [InnerProductSpace.inner_sub_familyMean_sum_smul_eq ψ ψ_te hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ⟪ψ_te, ψ j⟫_ℝ = quadOccInner k w_te x_te (w j) (x j) :=
      (quadOccInner_eq_inner_kolmogorov hk w_te x_te (w j) (x j)).symm
    have h2 (n : Fin M) : ⟪ψ n, ψ j⟫_ℝ = quadratureGramMatrix k L w x n j := by
      rw [quadratureGramMatrix_apply, quadOccInner_eq_inner_kolmogorov hk]
    have h3 (l : Fin M) : ⟪ψ_te, ψ l⟫_ℝ = quadOccInner k w_te x_te (w l) (x l) :=
      (quadOccInner_eq_inner_kolmogorov hk w_te x_te (w l) (x l)).symm
    have h4 (n l : Fin M) : ⟪ψ n, ψ l⟫_ℝ = quadratureGramMatrix k L w x n l := by
      rw [quadratureGramMatrix_apply, quadOccInner_eq_inner_kolmogorov hk]
    simp_rw [h1, h2, h3, h4, Fintype.card_fin]
    ring
  rw [quadratureOKPCAReconstructionError, InnerProductSpace.hoffmanRecError_def, hnorm_sq]
  simp_rw [hcoord]

/-- **Nonnegativity of quadrature-discretized OKPCA reconstruction error** when the eigenvectors
`α r` of the centered quadrature Gram matrix satisfy `lam r * (α r ⬝ᵥ α r) = 1` and are pairwise
orthogonal. -/
theorem quadratureOKPCAReconstructionError_nonneg {X : Type*}
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {M N : ℕ} [NeZero M]
    (L : Fin M → ℕ) (w : ∀ j : Fin M, Fin (L j) → ℝ) (x : ∀ j : Fin M, Fin (L j) → X)
    {α : Fin N → Fin M → ℝ} {lam : Fin N → ℝ}
    (heig : ∀ r, Matrix.centerGram (quadratureGramMatrix k L w x) *ᵥ α r = lam r • α r)
    (horth : Pairwise fun r₁ r₂ ↦ α r₁ ⬝ᵥ α r₂ = 0)
    (hnorm : ∀ r, lam r * (α r ⬝ᵥ α r) = 1)
    {L_te : ℕ} (w_te : Fin L_te → ℝ) (x_te : Fin L_te → X) :
    0 ≤ quadratureOKPCAReconstructionError k L w x α w_te x_te := by
  have hlam : ∀ r, lam r ≠ 0 := fun r ↦ left_ne_zero_of_mul_eq_one (hnorm r)
  rw [quadratureOKPCAReconstructionError_eq_hoffmanRecError hk L w x heig hlam w_te x_te]
  let ψ : Fin M → Matrix.PosSemidef.KolmogorovSpace hk := fun j ↦
    ∑ r : Fin (L j), w j r • Matrix.PosSemidef.kolmogorovFeature hk (x j r)
  have hG : quadratureGramMatrix k L w x = Matrix.gram ℝ ψ := by
    ext i j
    rw [quadratureGramMatrix_apply, Matrix.gram_apply, quadOccInner_eq_inner_kolmogorov hk]
  have heig' : ∀ r, Matrix.centerGram (Matrix.gram ℝ ψ) *ᵥ α r = lam r • α r := by
    rwa [← hG]
  have hv_orth : Orthonormal ℝ (fun r ↦ ∑ j : Fin M, α r j • ψ j) :=
    InnerProductSpace.orthonormal_sum_smul_of_centerGram_eigenvectors ψ α lam heig' horth hnorm
  exact InnerProductSpace.hoffmanRecError_nonneg hv_orth _

end SimpsonQuadrature

/-! ### Global Existence & Uniqueness for Dissipative $C^1$ Autonomous ODEs -/

section DissipativeODE

private lemma norm_sq_antitone_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → E} (hdiss : ∀ x : E, ⟪x, f x⟫_ℝ ≤ 0)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → E}
    (hγ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ (f (γ t)) (Set.Icc a b) t) :
    ∀ t ∈ Set.Icc a b, ‖γ t‖ ≤ ‖γ a‖ := by
  have hcont : ContinuousOn γ (Set.Icc a b) := fun t ht ↦ (hγ t ht).continuousWithinAt
  have hg_cont : ContinuousOn (fun t ↦ ⟪γ t, γ t⟫_ℝ) (Set.Icc a b) := hcont.inner hcont
  have hg_deriv :
      ∀ t ∈ interior (Set.Icc a b),
        HasDerivWithinAt (fun s ↦ ⟪γ s, γ s⟫_ℝ)
          (⟪γ t, f (γ t)⟫_ℝ + ⟪f (γ t), γ t⟫_ℝ) (interior (Set.Icc a b)) t := by
    intro t ht
    rw [interior_Icc] at ht ⊢
    have h1 : HasDerivWithinAt γ (f (γ t)) (Set.Ioo a b) t :=
      (hγ t (Set.Ioo_subset_Icc_self ht)).mono Set.Ioo_subset_Icc_self
    exact h1.inner ℝ h1
  have hg_nonpos :
      ∀ t ∈ interior (Set.Icc a b), ⟪γ t, f (γ t)⟫_ℝ + ⟪f (γ t), γ t⟫_ℝ ≤ 0 := by
    intro t _
    have hcomm : ⟪f (γ t), γ t⟫_ℝ = ⟪γ t, f (γ t)⟫_ℝ := real_inner_comm _ _
    linarith [hdiss (γ t)]
  have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hg_deriv hg_nonpos
  intro t ht
  have hle := hant ⟨le_rfl, hab⟩ ht ht.1
  dsimp only at hle
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hle
  nlinarith [norm_nonneg (γ t), norm_nonneg (γ a)]

private lemma hasDerivWithinAt_Icc_piecewise {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {γ₁ γ₂ : ℝ → E} (h12 : γ₁ b = γ₂ b)
    (hγ₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ₁ (f (γ₁ t)) (Set.Icc a b) t)
    (hγ₂ : ∀ t ∈ Set.Icc b c, HasDerivWithinAt γ₂ (f (γ₂ t)) (Set.Icc b c) t) :
    let γ : ℝ → E := fun t ↦ if t ≤ b then γ₁ t else γ₂ t
    ∀ t ∈ Set.Icc a c, HasDerivWithinAt γ (f (γ t)) (Set.Icc a c) t := by
  intro γ t ht
  rcases lt_trichotomy t b with ht_lt | rfl | ht_gt
  · have hγt : γ t = γ₁ t := ite_eq_left_iff.mpr fun h ↦ absurd ht_lt.le h
    have hsub : Set.Icc a c ∩ Set.Iio b ⊆ Set.Icc a b := fun s hs ↦ ⟨hs.1.1, hs.2.le⟩
    have heq : Set.EqOn γ γ₁ (Set.Icc a c ∩ Set.Iio b) :=
      fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.2.le h
    have hd : HasDerivWithinAt γ (f (γ t)) (Set.Icc a c ∩ Set.Iio b) t := by
      rw [hγt]
      exact ((hγ₁ t (hsub ⟨ht, ht_lt⟩)).mono hsub).congr heq hγt
    exact (hasDerivWithinAt_inter (Iio_mem_nhds ht_lt)).mp hd
  · have hγt : γ t = γ₁ t := ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
    have heq₁ : Set.EqOn γ γ₁ (Set.Icc a t) :=
      fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
    have hd₁ : HasDerivWithinAt γ (f (γ t)) (Set.Icc a t) t := by
      rw [hγt]
      exact (hγ₁ t ⟨hab, le_rfl⟩).congr heq₁ hγt
    have heq₂ : Set.EqOn γ γ₂ (Set.Icc t c) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact hγt.trans h12
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
    have hd₂ : HasDerivWithinAt γ (f (γ t)) (Set.Icc t c) t := by
      rw [hγt, h12]
      exact (hγ₂ t ⟨le_rfl, hbc⟩).congr heq₂ (hγt.trans h12)
    simpa only [Set.Icc_union_Icc_eq_Icc hab hbc] using hd₁.union hd₂
  · have hγt : γ t = γ₂ t := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_gt)
    have hsub : Set.Icc a c ∩ Set.Ioi b ⊆ Set.Icc b c := fun s hs ↦ ⟨hs.2.le, hs.1.2⟩
    have heq : Set.EqOn γ γ₂ (Set.Icc a c ∩ Set.Ioi b) :=
      fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.2)
    have hd : HasDerivWithinAt γ (f (γ t)) (Set.Icc a c ∩ Set.Ioi b) t := by
      rw [hγt]
      exact ((hγ₂ t (hsub ⟨ht, ht_gt⟩)).mono hsub).congr heq hγt
    exact (hasDerivWithinAt_inter (Ioi_mem_nhds ht_gt)).mp hd

/-- **Global existence, uniqueness, and ball forward-invariance for dissipative $C^1$ autonomous
ODEs**: if `f : E → E` is $C^1$ on a finite-dimensional real inner product space `E` and satisfies
`⟪x, f x⟫_ℝ ≤ 0` for all `x : E`, then for every horizon `T ≥ 0` and every initial condition
`x₀ : E`, there exists an integral curve `γ : ℝ → E` on `[0, T]` with `γ 0 = x₀` and
`‖γ t‖ ≤ ‖x₀‖` for all `t ∈ [0, T]`, and any two solutions on `[0, T]` with the same initial
condition coincide on `[0, T]`. -/
theorem exists_unique_global_dissipative_ode {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {f : E → E} (hf : ContDiff ℝ 1 f) (hdiss : ∀ x : E, ⟪x, f x⟫_ℝ ≤ 0)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : E) :
    (∃ γ : ℝ → E, γ 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (f (γ t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖γ t‖ ≤ ‖x₀‖)) ∧
    (∀ γ₁ γ₂ : ℝ → E, γ₁ 0 = x₀ → γ₂ 0 = x₀ →
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ₁ (f (γ₁ t)) (Set.Icc 0 T) t) →
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ₂ (f (γ₂ t)) (Set.Icc 0 T) t) →
      Set.EqOn γ₁ γ₂ (Set.Icc 0 T)) := by
  let R : ℝ := ‖x₀‖
  have hR : 0 ≤ R := norm_nonneg x₀
  have hx₀ : ‖x₀‖ ≤ R := le_rfl
  have hcomp : IsCompact (Metric.closedBall (0 : E) (R + 1)) := isCompact_closedBall 0 (R + 1)
  have hconv : Convex ℝ (Metric.closedBall (0 : E) (R + 1)) := convex_closedBall 0 (R + 1)
  obtain ⟨K, hLip⟩ :=
    hf.contDiffOn.exists_lipschitzOnWith one_ne_zero hconv hcomp
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuous.continuousOn
  let L : ℝ≥0 := ⟨max C 1, le_trans zero_le_one (le_max_right C 1)⟩
  have hL_bound : ∀ x ∈ Metric.closedBall (0 : E) (R + 1), ‖f x‖ ≤ L := by
    intro x hx
    exact (hC x hx).trans (le_max_left C 1)
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨n, hn⟩ := exists_nat_gt (T * (L : ℝ))
  let N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  let h : ℝ := T / (N : ℝ)
  have hh_nonneg : 0 ≤ h := div_nonneg hT hN_pos.le
  have hLh : (L : ℝ) * h ≤ 1 := by
    have hlt : T * (L : ℝ) < N := by
      push_cast [N]
      linarith
    have hdiv : T * (L : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hlt.le
    calc
      (L : ℝ) * h = T * (L : ℝ) / (N : ℝ) := by
        dsimp only [h]
        ring
      _ ≤ 1 := hdiv
  have hind :
      ∀ k : ℕ, ∃ γ : ℝ → E, γ 0 = x₀ ∧
        (∀ t ∈ Set.Icc 0 ((k : ℝ) * h),
          HasDerivWithinAt γ (f (γ t)) (Set.Icc 0 ((k : ℝ) * h)) t) ∧
        (∀ t ∈ Set.Icc 0 ((k : ℝ) * h), ‖γ t‖ ≤ R) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ x₀, rfl, ?_, ?_⟩
      · intro t ht
        have ht0 : t = 0 := by
          simp only [Nat.cast_zero, zero_mul, Set.mem_Icc] at ht
          linarith
        subst ht0
        simp only [Nat.cast_zero, zero_mul, Set.Icc_self, hasDerivWithinAt_iff_tendsto,
          nhdsWithin_singleton, Filter.tendsto_def, Filter.mem_pure, Set.mem_preimage]
        intro s hs
        simpa using mem_of_mem_nhds hs
      · intro t ht
        have ht0 : t = 0 := by
          simp only [Nat.cast_zero, zero_mul, Set.mem_Icc] at ht
          linarith
        subst ht0
        exact hx₀
    | succ k ih =>
      obtain ⟨γ₁, hγ₁_zero, hγ₁_deriv, hγ₁_norm⟩ := ih
      let t₁ : ℝ := (k : ℝ) * h
      let t₂ : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have ht₁_nonneg : 0 ≤ t₁ := mul_nonneg (Nat.cast_nonneg k) hh_nonneg
      have ht₁₂ : t₁ ≤ t₂ := by
        dsimp only [t₁, t₂]
        push_cast
        nlinarith
      have hsub_eq : t₂ - t₁ = h := by
        dsimp only [t₁, t₂]
        push_cast
        ring
      have hpl :
          IsPicardLindelof (fun _ x ↦ f x) (⟨t₁, le_rfl, ht₁₂⟩ : Set.Icc t₁ t₂) (0 : E)
            ⟨R + 1, by positivity⟩ ⟨R, hR⟩ L K := by
        refine
          { lipschitzOnWith := fun _ _ ↦ hLip
            continuousOn := fun _ _ ↦ continuousOn_const
            norm_le := fun _ _ x hx ↦ hL_bound x hx
            mul_max_le := ?_ }
        simp only [sub_self, hsub_eq]
        have hmax : max h 0 = h := max_eq_left hh_nonneg
        change (L : ℝ) * max h 0 ≤ (R + 1) - R
        rw [hmax]
        linarith
      have hx_mem : γ₁ t₁ ∈ Metric.closedBall (0 : E) (⟨R, hR⟩ : ℝ≥0) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hγ₁_norm t₁ ⟨ht₁_nonneg, le_rfl⟩
      obtain ⟨γ₂, hγ₂_init, hγ₂_deriv⟩ :=
        hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hx_mem
      let γ : ℝ → E := fun t ↦ if t ≤ t₁ then γ₁ t else γ₂ t
      have hγ_zero : γ 0 = x₀ := by
        dsimp only [γ]
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ht₁_nonneg nh), hγ₁_zero]
      have hγ_deriv : ∀ t ∈ Set.Icc 0 t₂, HasDerivWithinAt γ (f (γ t)) (Set.Icc 0 t₂) t :=
        hasDerivWithinAt_Icc_piecewise ht₁_nonneg ht₁₂ hγ₂_init.symm hγ₁_deriv hγ₂_deriv
      have hγ_norm : ∀ t ∈ Set.Icc 0 t₂, ‖γ t‖ ≤ R := by
        intro t ht
        have hant :=
          norm_sq_antitone_of_hasDerivWithinAt hdiss (ht₁_nonneg.trans ht₁₂) hγ_deriv t ht
        rw [hγ_zero] at hant
        exact hant.trans hx₀
      exact ⟨γ, hγ_zero, hγ_deriv, hγ_norm⟩
  have hNh : (N : ℝ) * h = T := by
    dsimp only [h]
    exact mul_div_cancel₀ T hN_pos.ne'
  refine ⟨?_, ?_⟩
  · obtain ⟨γ, hγ_zero, hγ_deriv, _⟩ := hind N
    rw [hNh] at hγ_deriv
    refine ⟨γ, hγ_zero, hγ_deriv, ?_⟩
    intro t ht
    have hant := norm_sq_antitone_of_hasDerivWithinAt hdiss hT hγ_deriv t ht
    rwa [hγ_zero] at hant
  · intro γ₁ γ₂ h1_zero h2_zero h1_deriv h2_deriv
    have h1_ball : ∀ t ∈ Set.Ico 0 T, γ₁ t ∈ Metric.closedBall (0 : E) (R + 1) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      have hant :=
        norm_sq_antitone_of_hasDerivWithinAt hdiss hT h1_deriv t (Set.Ico_subset_Icc_self ht)
      rw [h1_zero] at hant
      linarith
    have h2_ball : ∀ t ∈ Set.Ico 0 T, γ₂ t ∈ Metric.closedBall (0 : E) (R + 1) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      have hant :=
        norm_sq_antitone_of_hasDerivWithinAt hdiss hT h2_deriv t (Set.Ico_subset_Icc_self ht)
      rw [h2_zero] at hant
      linarith
    refine ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hLip)
      (fun t ht ↦ (h1_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (h1_deriv t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) h1_ball
      (fun t ht ↦ (h2_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (h2_deriv t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) h2_ball (h1_zero.trans h2_zero.symm)

end DissipativeODE

/-! ### Planar Nonlinear Dynamical Systems -/

section AcademicExperiment

/-- Nominal 2D nonlinear vector field
`f_nom(x₁, x₂) = (-x₁ + x₂ sin(π x₁ / 2), -x₂ + x₁ cos(π x₁ / 2))`. -/
@[expose]
def academicNominalField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![- x 0 + x 1 * Real.sin (Real.pi * x 0 / 2),
      - x 1 + x 0 * Real.cos (Real.pi * x 0 / 2)]

/-- Faulty 2D nonlinear vector field
`f_fault(x₁, x₂) = (-x₁ + 0.9 x₂ sin(π x₁ / 5), -x₂ + 0.8 x₁ cos(π x₂ / 3))`. -/
@[expose]
def academicFaultyField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![- x 0 + (9 / 10 : ℝ) * x 1 * Real.sin (Real.pi * x 0 / 5),
      - x 1 + (4 / 5 : ℝ) * x 0 * Real.cos (Real.pi * x 1 / 3)]

/-- Variant of the nominal 2D vector field in which the second cosine argument uses `x₂` rather
than `x₁`. -/
def academicNominalScriptField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![- x 0 + x 1 * Real.sin (Real.pi * x 0 / 2),
      - x 1 + x 0 * Real.cos (Real.pi * x 1 / 2)]

/-- Time horizon `T = 2` seconds for the planar nonlinear benchmark. -/
def academicHorizon : ℝ := 2

/-- Sampling period `Δt = 0.01` seconds for the planar nonlinear benchmark. -/
def academicSampleStep : ℝ := 1 / 100

/-- Gaussian RBF kernel width `μ = 0.6` for noise-free trials of the planar nonlinear benchmark. -/
def academicKernelWidth : ℝ := 3 / 5

/-- Number of retained eigenvectors `N = 20` for the planar nonlinear benchmark. -/
def academicNumEigenvectors : ℕ := 20

/-- Detection threshold multiplier `η = 2` for the planar nonlinear benchmark. -/
def academicThresholdMultiplier : ℝ := 2

/-- Coordinate evaluation of `academicNominalField`. -/
@[simp, grind =]
theorem academicNominalField_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    academicNominalField x i =
      if i = 0 then - x 0 + x 1 * Real.sin (Real.pi * x 0 / 2)
      else - x 1 + x 0 * Real.cos (Real.pi * x 0 / 2) := by
  fin_cases i <;> rfl

/-- Coordinate evaluation of `academicFaultyField`. -/
@[simp, grind =]
theorem academicFaultyField_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    academicFaultyField x i =
      if i = 0 then - x 0 + (9 / 10 : ℝ) * x 1 * Real.sin (Real.pi * x 0 / 5)
      else - x 1 + (4 / 5 : ℝ) * x 0 * Real.cos (Real.pi * x 1 / 3) := by
  fin_cases i <;> rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `academicNominalField` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_academicNominalField : ContDiff ℝ ⊤ academicNominalField := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i <;>
    dsimp [academicNominalField] <;>
    fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `academicFaultyField` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_academicFaultyField : ContDiff ℝ ⊤ academicFaultyField := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i <;>
    dsimp [academicFaultyField] <;>
    fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `academicNominalScriptField` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_academicNominalScriptField : ContDiff ℝ ⊤ academicNominalScriptField := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i <;>
    dsimp [academicNominalScriptField] <;>
    fun_prop

/-- **Strict energy dissipation for `academicNominalField`**:
`⟪x, academicNominalField x⟫_ℝ ≤ - (|x 0| - |x 1|) ^ 2 ≤ 0` for all `x ∈ ℝ²`. -/
theorem inner_self_academicNominalField_le (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, academicNominalField x⟫_ℝ ≤ - (|x 0| - |x 1|) ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [academicNominalField_apply, ↓reduceIte, one_ne_zero, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  have hsin : |x 1 * Real.sin (Real.pi * x 0 / 2) * x 0| ≤ |x 0| * |x 1| := by
    rw [abs_mul, abs_mul]
    calc
      |x 1| * |Real.sin (Real.pi * x 0 / 2)| * |x 0|
        ≤ |x 1| * 1 * |x 0| := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = |x 0| * |x 1| := by ring
  have hcos : |x 0 * Real.cos (Real.pi * x 0 / 2) * x 1| ≤ |x 0| * |x 1| := by
    rw [abs_mul, abs_mul]
    calc
      |x 0| * |Real.cos (Real.pi * x 0 / 2)| * |x 1|
        ≤ |x 0| * 1 * |x 1| := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = |x 0| * |x 1| := by ring
  have h1 : x 1 * Real.sin (Real.pi * x 0 / 2) * x 0 ≤ |x 0| * |x 1| :=
    (le_abs_self _).trans hsin
  have h2 : x 0 * Real.cos (Real.pi * x 0 / 2) * x 1 ≤ |x 0| * |x 1| :=
    (le_abs_self _).trans hcos
  have hsq0 : x 0 * x 0 = |x 0| ^ 2 := by rw [← sq, sq_abs]
  have hsq1 : x 1 * x 1 = |x 1| ^ 2 := by rw [← sq, sq_abs]
  nlinarith

/-- **Strict energy dissipation for `academicFaultyField`**:
`⟪x, academicFaultyField x⟫_ℝ ≤ - (|x 0| - |x 1|) ^ 2 ≤ 0` for all `x ∈ ℝ²`. -/
theorem inner_self_academicFaultyField_le (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, academicFaultyField x⟫_ℝ ≤ - (|x 0| - |x 1|) ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [academicFaultyField_apply, ↓reduceIte, one_ne_zero, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  have hsin : |(9 / 10 : ℝ) * x 1 * Real.sin (Real.pi * x 0 / 5) * x 0| ≤ |x 0| * |x 1| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
    calc
      (9 / 10 : ℝ) * |x 1| * |Real.sin (Real.pi * x 0 / 5)| * |x 0|
        ≤ 1 * |x 1| * 1 * |x 0| := by
          gcongr
          · norm_num
          · exact Real.abs_sin_le_one _
      _ = |x 0| * |x 1| := by ring
  have hcos : |(4 / 5 : ℝ) * x 0 * Real.cos (Real.pi * x 1 / 3) * x 1| ≤ |x 0| * |x 1| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    calc
      (4 / 5 : ℝ) * |x 0| * |Real.cos (Real.pi * x 1 / 3)| * |x 1|
        ≤ 1 * |x 0| * 1 * |x 1| := by
          gcongr
          · norm_num
          · exact Real.abs_cos_le_one _
      _ = |x 0| * |x 1| := by ring
  have h1 : (9 / 10 : ℝ) * x 1 * Real.sin (Real.pi * x 0 / 5) * x 0 ≤ |x 0| * |x 1| :=
    (le_abs_self _).trans hsin
  have h2 : (4 / 5 : ℝ) * x 0 * Real.cos (Real.pi * x 1 / 3) * x 1 ≤ |x 0| * |x 1| :=
    (le_abs_self _).trans hcos
  have hsq0 : x 0 * x 0 = |x 0| ^ 2 := by rw [← sq, sq_abs]
  have hsq1 : x 1 * x 1 = |x 1| ^ 2 := by rw [← sq, sq_abs]
  nlinarith

/-- **Global well-posedness and unit-disk invariance for `academicNominalField`**:
for any horizon `T ≥ 0` (in particular `T = 2`) and any initial state `x₀` in the closed unit disk
`‖x₀‖ ≤ 1` (in particular on the unit circle `‖x₀‖ = 1`), `academicNominalField` admits a unique
trajectory `γ` on `[0, T]` with `γ 0 = x₀`, and `‖γ t‖ ≤ ‖x₀‖ ≤ 1` for all `t ∈ [0, T]`. -/
theorem academicNominal_exists_unique_global_solution {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀‖ ≤ 1) :
    (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), γ 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt γ (academicNominalField (γ t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖γ t‖ ≤ ‖x₀‖ ∧ ‖γ t‖ ≤ 1)) ∧
    (∀ γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2), γ₁ 0 = x₀ → γ₂ 0 = x₀ →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt γ₁ (academicNominalField (γ₁ t)) (Set.Icc 0 T) t) →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt γ₂ (academicNominalField (γ₂ t)) (Set.Icc 0 T) t) →
      Set.EqOn γ₁ γ₂ (Set.Icc 0 T)) := by
  obtain ⟨⟨γ, h0, hderiv, hnorm⟩, huniq⟩ :=
    exists_unique_global_dissipative_ode (contDiff_academicNominalField.of_le le_top)
      (fun x ↦ (inner_self_academicNominalField_le x).trans
        (by nlinarith [sq_nonneg (|x 0| - |x 1|)]))
      hT x₀
  exact ⟨⟨γ, h0, hderiv, fun t ht ↦ ⟨hnorm t ht, (hnorm t ht).trans hx₀⟩⟩, huniq⟩

/-- **Global well-posedness and unit-disk invariance for `academicFaultyField`**:
for any horizon `T ≥ 0` (in particular `T = 2`) and any initial state `x₀` in the closed unit disk
`‖x₀‖ ≤ 1`, `academicFaultyField` admits a unique trajectory `γ` on `[0, T]` with `γ 0 = x₀`, and
`‖γ t‖ ≤ ‖x₀‖ ≤ 1` for all `t ∈ [0, T]`. -/
theorem academicFaulty_exists_unique_global_solution {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀‖ ≤ 1) :
    (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), γ 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt γ (academicFaultyField (γ t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖γ t‖ ≤ ‖x₀‖ ∧ ‖γ t‖ ≤ 1)) ∧
    (∀ γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2), γ₁ 0 = x₀ → γ₂ 0 = x₀ →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt γ₁ (academicFaultyField (γ₁ t)) (Set.Icc 0 T) t) →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt γ₂ (academicFaultyField (γ₂ t)) (Set.Icc 0 T) t) →
      Set.EqOn γ₁ γ₂ (Set.Icc 0 T)) := by
  obtain ⟨⟨γ, h0, hderiv, hnorm⟩, huniq⟩ :=
    exists_unique_global_dissipative_ode (contDiff_academicFaultyField.of_le le_top)
      (fun x ↦ (inner_self_academicFaultyField_le x).trans
        (by nlinarith [sq_nonneg (|x 0| - |x 1|)]))
      hT x₀
  exact ⟨⟨γ, h0, hderiv, fun t ht ↦ ⟨hnorm t ht, (hnorm t ht).trans hx₀⟩⟩, huniq⟩

/-- `academicNominalField` and `academicFaultyField` differ on the unit circle at `(1, 0)`. -/
theorem academicNominal_ne_academicFaulty :
    academicNominalField (WithLp.toLp 2 ![1, 0]) ≠
      academicFaultyField (WithLp.toLp 2 ![1, 0]) := by
  intro heq
  have h1 := congrFun (congrArg WithLp.ofLp heq) 1
  simp only [academicNominalField, academicFaultyField, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_zero, zero_div,
    Real.cos_zero, neg_zero, zero_add] at h1
  norm_num at h1

/-- Any solutions `γ_nom` and `γ_fault` of `academicNominalField` and `academicFaultyField` on
`[0, T]` (`T > 0`) starting at `x₀ = (1, 0)` on the unit circle fail to agree on `[0, T]`, and
in particular `γ_nom ≠ γ_fault`. -/
theorem academicNominal_trajectory_ne_academicFaulty {T : ℝ} (hT : 0 < T)
    {γ_nom γ_fault : ℝ → EuclideanSpace ℝ (Fin 2)} :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    γ_nom 0 = x₀ → γ_fault 0 = x₀ →
    (∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt γ_nom (academicNominalField (γ_nom t)) (Set.Icc 0 T) t) →
    (∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt γ_fault (academicFaultyField (γ_fault t)) (Set.Icc 0 T) t) →
    ¬ Set.EqOn γ_nom γ_fault (Set.Icc 0 T) ∧ γ_nom ≠ γ_fault := by
  intro x₀ h0_nom h0_fault hγ_nom hγ_fault
  have hne : ¬ Set.EqOn γ_nom γ_fault (Set.Icc 0 T) := by
    intro h
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hd_nom : HasDerivWithinAt γ_fault (academicNominalField (γ_nom 0)) (Set.Icc 0 T) 0 :=
      (hγ_nom 0 h0_mem).congr h.symm (by simp [h0_nom, h0_fault])
    have hd_fault : HasDerivWithinAt γ_fault (academicFaultyField (γ_fault 0)) (Set.Icc 0 T) 0 :=
      hγ_fault 0 h0_mem
    have heq_deriv := (uniqueDiffOn_Icc hT 0 h0_mem).eq_deriv (Set.Icc 0 T) hd_nom hd_fault
    rw [h0_nom, h0_fault] at heq_deriv
    exact academicNominal_ne_academicFaulty heq_deriv
  exact ⟨hne, fun heq ↦ hne (fun t _ ↦ congrFun heq t)⟩

/-- **Strict energy dissipation for `academicNominalScriptField`** (`academicExample.m`):
`⟪x, academicNominalScriptField x⟫_ℝ ≤ - (|x 0| - |x 1|) ^ 2 ≤ 0` for all `x ∈ ℝ²`. -/
theorem inner_self_academicNominalScriptField_le (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, academicNominalScriptField x⟫_ℝ ≤ - (|x 0| - |x 1|) ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [academicNominalScriptField, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  have hsin : |x 1 * Real.sin (Real.pi * x 0 / 2) * x 0| ≤ |x 0| * |x 1| := by
    rw [abs_mul, abs_mul]
    calc
      |x 1| * |Real.sin (Real.pi * x 0 / 2)| * |x 0|
        ≤ |x 1| * 1 * |x 0| := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = |x 0| * |x 1| := by ring
  have hcos : |x 0 * Real.cos (Real.pi * x 1 / 2) * x 1| ≤ |x 0| * |x 1| := by
    rw [abs_mul, abs_mul]
    calc
      |x 0| * |Real.cos (Real.pi * x 1 / 2)| * |x 1|
        ≤ |x 0| * 1 * |x 1| := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = |x 0| * |x 1| := by ring
  have h1 : x 1 * Real.sin (Real.pi * x 0 / 2) * x 0 ≤ |x 0| * |x 1| :=
    (le_abs_self _).trans hsin
  have h2 : x 0 * Real.cos (Real.pi * x 1 / 2) * x 1 ≤ |x 0| * |x 1| :=
    (le_abs_self _).trans hcos
  have hsq0 : x 0 * x 0 = |x 0| ^ 2 := by rw [← sq, sq_abs]
  have hsq1 : x 1 * x 1 = |x 1| ^ 2 := by rw [← sq, sq_abs]
  nlinarith

/-- **Global well-posedness and unit-disk invariance for `academicNominalScriptField`**. -/
theorem academicNominalScript_exists_unique_global_solution {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀‖ ≤ 1) :
    (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), γ 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt γ (academicNominalScriptField (γ t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖γ t‖ ≤ ‖x₀‖ ∧ ‖γ t‖ ≤ 1)) ∧
    (∀ γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2), γ₁ 0 = x₀ → γ₂ 0 = x₀ →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt γ₁ (academicNominalScriptField (γ₁ t)) (Set.Icc 0 T) t) →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt γ₂ (academicNominalScriptField (γ₂ t)) (Set.Icc 0 T) t) →
      Set.EqOn γ₁ γ₂ (Set.Icc 0 T)) := by
  obtain ⟨⟨γ, h0, hderiv, hnorm⟩, huniq⟩ :=
    exists_unique_global_dissipative_ode (contDiff_academicNominalScriptField.of_le le_top)
      (fun x ↦ (inner_self_academicNominalScriptField_le x).trans
        (by nlinarith [sq_nonneg (|x 0| - |x 1|)]))
      hT x₀
  exact ⟨⟨γ, h0, hderiv, fun t ht ↦ ⟨hnorm t ht, (hnorm t ht).trans hx₀⟩⟩, huniq⟩

end AcademicExperiment

/-! ### 17-State PID Quadrotor Dynamics -/

section QuadrotorExperiment

/-- Gravitational acceleration `g = 9.81` m/s². -/
def quadGravity : ℝ := 981 / 100

/-- Quadrotor mass `m = 0.579902` kg. -/
def quadMass : ℝ := 579902 / 1000000

/-- Roll moment of inertia `J_x = 0.002261` kg·m². -/
def quadJx : ℝ := 2261 / 1000000

/-- Pitch moment of inertia `J_y = 0.002824` kg·m². -/
def quadJy : ℝ := 2824 / 1000000

/-- Yaw moment of inertia `J_z = 0.002097` kg·m². -/
def quadJz : ℝ := 2097 / 1000000

/-- Yaw torque input `τ_ψ = 0.00005` N·m. -/
def quadTauPsi : ℝ := 5 / 100000

/-- Nominal PID gains `(K_P, K_I, K_D) = (5, 2, 8)`. -/
def quadNominalGains : ℝ × ℝ × ℝ := (5, 2, 8)

/-- Major actuator-fault PID gains `(K_P, K_I, K_D) = (15, 12, 2)`. -/
def quadMajorFaultGains : ℝ × ℝ × ℝ := (15, 12, 2)

/-- Minor actuator-fault PID gains `(K_P, K_I, K_D) = (4, 3, 7)`. -/
def quadMinorFaultGains : ℝ × ℝ × ℝ := (4, 3, 7)

/-- Trajectory horizon `T = 15.2` seconds from `code/OKPCA/examples/Quadrotor/quadMain.m`
(a concrete finite-horizon representative of the variable-length trajectories in
`main.tex:339`). -/
def quadHorizon : ℝ := 76 / 5

/-- Sampling interval `Δt = 0.2` seconds (`5` Hz) for the quadrotor benchmark. -/
def quadSampleStep : ℝ := 1 / 5

/-- Gaussian RBF kernel width `μ = 10` for the quadrotor benchmark (`main.tex:341`). -/
def quadKernelWidth : ℝ := 10

/-- Number of retained eigenvectors `N = 100` for the quadrotor benchmark (`main.tex:341`). -/
def quadNumEigenvectors : ℕ := 100

/-- Major-fault threshold multiplier `2` for the quadrotor benchmark (`main.tex:341`). -/
def quadMajorThresholdMultiplier : ℝ := 2

/-- Minor-fault threshold multiplier `1` for the quadrotor benchmark (`main.tex:341`). -/
def quadMinorThresholdMultiplier : ℝ := 1

/-- Commanded roll angle `φ_com(z) = arctan(v cos(θ) / (g - w))`. -/
def quadPhiCom (z : EuclideanSpace ℝ (Fin 17)) : ℝ :=
  Real.arctan (z 4 * Real.cos (z 7) / (quadGravity - z 5))

/-- Commanded pitch angle `θ_com(z) = arctan(u / (w - g))`. -/
def quadThetaCom (z : EuclideanSpace ℝ (Fin 17)) : ℝ :=
  Real.arctan (z 3 / (z 5 - quadGravity))

/-- Closed-loop 17-state PID quadrotor vector field on `EuclideanSpace ℝ (Fin 17)` for PID gains
`(Kp, Ki, Kd)` regulating to the origin setpoint `(0, 0, 0)`. States `0..11` are
`(x, y, z, u, v, w, φ, θ, ψ, p, q, r)` and states `12..16` are the 5 PID integral error states
`(I_x, I_y, I_z, I_φ, I_θ)`. -/
def quadClosedLoopField (Kp Ki Kd : ℝ) (z : EuclideanSpace ℝ (Fin 17)) :
    EuclideanSpace ℝ (Fin 17) :=
  let e0 := - z 0
  let e1 := - z 1
  let e2 := - z 2
  let e3 := quadPhiCom z - z 6
  let e4 := quadThetaCom z - z 7
  let u0 := Kp * e0 + Ki * z 12 + Kd * (- z 3)
  let u1 := Kp * e1 + Ki * z 13 + Kd * (- z 4)
  let u2 := Kp * e2 + Ki * z 14 + Kd * (- z 5)
  let u3 := Kp * e3 + Ki * z 15 + Kd * (- z 9)
  let u4 := Kp * e4 + Ki * z 16 + Kd * (- z 10)
  WithLp.toLp 2
    ![z 3, z 4, z 5,
      u0, u1, u2,
      z 9, z 10, z 11,
      u3 / quadJx, u4 / quadJy, quadTauPsi / quadJz,
      e0, e1, e2, e3, e4]

/-- Regularity domain `{z : EuclideanSpace ℝ (Fin 17) | z 5 < quadGravity}` where the denominator
`g - w` in the commanded roll and pitch angles is strictly positive. -/
def quadDomain : Set (EuclideanSpace ℝ (Fin 17)) :=
  {z | z 5 < quadGravity}

/-- `quadDomain` is an open subset of `EuclideanSpace ℝ (Fin 17)`. -/
theorem isOpen_quadDomain : IsOpen quadDomain :=
  isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 17 ↦ ℝ) 5) continuous_const

/-- Every state in the unit box `[-1, 1]^12` on the 12 physical states
`(x, y, z, u, v, w, φ, θ, ψ, p, q, r)` in the augmented 17-state space lies in `quadDomain`
(since `w = z 5 ≤ 1 < 9.81`). -/
theorem mem_quadDomain_of_unitBox {z : EuclideanSpace ℝ (Fin 17)}
    (hbox : ∀ i : Fin 12, |z (i.castAdd 5)| ≤ 1) :
    z ∈ quadDomain := by
  have hw := hbox 5
  have hle : z 5 ≤ 1 := (le_abs_self _).trans hw
  change z 5 < quadGravity
  dsimp only [quadGravity]
  linarith

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `quadPhiCom` at every state `z ∈ quadDomain`. -/
theorem contDiffAt_quadPhiCom {z : EuclideanSpace ℝ (Fin 17)} (hz : z ∈ quadDomain) :
    ContDiffAt ℝ ⊤ quadPhiCom z := by
  unfold quadPhiCom
  refine Real.contDiff_arctan.contDiffAt.comp z ?_
  refine ContDiffAt.div ?_ ?_ (sub_ne_zero.mpr (by linarith [show z 5 < quadGravity from hz]))
  · fun_prop
  · fun_prop

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `quadThetaCom` at every state `z ∈ quadDomain`. -/
theorem contDiffAt_quadThetaCom {z : EuclideanSpace ℝ (Fin 17)} (hz : z ∈ quadDomain) :
    ContDiffAt ℝ ⊤ quadThetaCom z := by
  unfold quadThetaCom
  refine Real.contDiff_arctan.contDiffAt.comp z ?_
  refine ContDiffAt.div ?_ ?_ (sub_ne_zero.mpr (by linarith [show z 5 < quadGravity from hz]))
  · fun_prop
  · fun_prop

/-- **Smoothness (`ContDiffAt ℝ ⊤`) of the 17-state PID quadrotor closed-loop dynamics** at every
state `z ∈ quadDomain` for arbitrary PID gains `(Kp, Ki, Kd)`. -/
theorem contDiffAt_quadClosedLoopField (Kp Ki Kd : ℝ) {z : EuclideanSpace ℝ (Fin 17)}
    (hz : z ∈ quadDomain) :
    ContDiffAt ℝ ⊤ (quadClosedLoopField Kp Ki Kd) z := by
  have hphi := contDiffAt_quadPhiCom hz
  have htheta := contDiffAt_quadThetaCom hz
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  fin_cases i <;>
    dsimp [quadClosedLoopField] <;>
    fun_prop

/-- **Local well-posedness of the 17-state PID quadrotor ODE**: at every initial time `t₀ : ℝ`
and every initial state `z₀ ∈ quadDomain` (in particular for all initial conditions in the unit
box `[-1, 1]^12` on the 12 physical states), `quadClosedLoopField Kp Ki Kd` admits a local solution
on an open interval `(t₀ - ε, t₀ + ε)` with `ε > 0`, and any two local solutions agreeing at
`t₀` coincide on a neighborhood of `t₀`. -/
theorem quadClosedLoopField_exists_unique_local (Kp Ki Kd : ℝ) (t₀ : ℝ)
    {z₀ : EuclideanSpace ℝ (Fin 17)} (hz₀ : z₀ ∈ quadDomain) :
    (∃ α : ℝ → EuclideanSpace ℝ (Fin 17), α t₀ = z₀ ∧ ∃ ε > (0 : ℝ),
      ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
        HasDerivAt α (quadClosedLoopField Kp Ki Kd (α t)) t) ∧
    (∀ α₁ α₂ : ℝ → EuclideanSpace ℝ (Fin 17), α₁ t₀ = z₀ → α₂ t₀ = z₀ →
      (∀ᶠ t in 𝓝 t₀, HasDerivAt α₁ (quadClosedLoopField Kp Ki Kd (α₁ t)) t) →
      (∀ᶠ t in 𝓝 t₀, HasDerivAt α₂ (quadClosedLoopField Kp Ki Kd (α₂ t)) t) →
      α₁ =ᶠ[𝓝 t₀] α₂) := by
  have hc1 : ContDiffAt ℝ 1 (quadClosedLoopField Kp Ki Kd) z₀ :=
    (contDiffAt_quadClosedLoopField Kp Ki Kd hz₀).of_le le_top
  refine ⟨hc1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀, ?_⟩
  obtain ⟨K, s, hs, hLip⟩ := hc1.exists_lipschitzOnWith
  intro α₁ α₂ h1_init h2_init h1 h2
  have h1_mem : ∀ᶠ t in 𝓝 t₀, α₁ t ∈ s :=
    h1.self_of_nhds.continuousAt (h1_init.symm ▸ hs)
  have h2_mem : ∀ᶠ t in 𝓝 t₀, α₂ t ∈ s :=
    h2.self_of_nhds.continuousAt (h2_init.symm ▸ hs)
  exact ODE_solution_unique_of_eventually (Filter.Eventually.of_forall fun _ ↦ hLip)
    (h1.and h1_mem) (h2.and h2_mem) (h1_init.trans h2_init.symm)

/-- The nominal `(5, 2, 8)`, major-fault `(15, 12, 2)`, and minor-fault `(4, 3, 7)` quadrotor
vector fields are pairwise distinct on `quadDomain`. -/
theorem quad_models_pairwise_distinct :
    quadClosedLoopField quadNominalGains.1 quadNominalGains.2.1 quadNominalGains.2.2 ≠
      quadClosedLoopField quadMajorFaultGains.1 quadMajorFaultGains.2.1
        quadMajorFaultGains.2.2 ∧
    quadClosedLoopField quadNominalGains.1 quadNominalGains.2.1 quadNominalGains.2.2 ≠
      quadClosedLoopField quadMinorFaultGains.1 quadMinorFaultGains.2.1
        quadMinorFaultGains.2.2 ∧
    quadClosedLoopField quadMajorFaultGains.1 quadMajorFaultGains.2.1 quadMajorFaultGains.2.2 ≠
      quadClosedLoopField quadMinorFaultGains.1 quadMinorFaultGains.2.1
        quadMinorFaultGains.2.2 := by
  let z_test : EuclideanSpace ℝ (Fin 17) :=
    WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hval (Kp Ki Kd : ℝ) : quadClosedLoopField Kp Ki Kd z_test 3 = - Kp := by
    simp [quadClosedLoopField, z_test]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h := congrFun (congrArg WithLp.ofLp (congrFun heq z_test)) 3
    change quadClosedLoopField 5 2 8 z_test 3 = quadClosedLoopField 15 12 2 z_test 3 at h
    rw [hval, hval] at h
    norm_num at h
  · intro heq
    have h := congrFun (congrArg WithLp.ofLp (congrFun heq z_test)) 3
    change quadClosedLoopField 5 2 8 z_test 3 = quadClosedLoopField 4 3 7 z_test 3 at h
    rw [hval, hval] at h
    norm_num at h
  · intro heq
    have h := congrFun (congrArg WithLp.ofLp (congrFun heq z_test)) 3
    change quadClosedLoopField 15 12 2 z_test 3 = quadClosedLoopField 4 3 7 z_test 3 at h
    rw [hval, hval] at h
    norm_num at h

private lemma quad_trajectory_ne_of_kp_ne {Kp₁ Ki₁ Kd₁ Kp₂ Ki₂ Kd₂ t₀ : ℝ}
    (hKp : Kp₁ ≠ Kp₂) {α₁ α₂ : ℝ → EuclideanSpace ℝ (Fin 17)}
    (h1_init :
      α₁ t₀ = WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    (h2_init :
      α₂ t₀ = WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    (h1 : ∀ᶠ t in 𝓝 t₀, HasDerivAt α₁ (quadClosedLoopField Kp₁ Ki₁ Kd₁ (α₁ t)) t)
    (h2 : ∀ᶠ t in 𝓝 t₀, HasDerivAt α₂ (quadClosedLoopField Kp₂ Ki₂ Kd₂ (α₂ t)) t) :
    ¬ (α₁ =ᶠ[𝓝 t₀] α₂) := by
  intro heq
  have hd1 : HasDerivAt α₂ (quadClosedLoopField Kp₁ Ki₁ Kd₁ (α₁ t₀)) t₀ :=
    h1.self_of_nhds.congr_of_eventuallyEq heq.symm
  have hd2 : HasDerivAt α₂ (quadClosedLoopField Kp₂ Ki₂ Kd₂ (α₂ t₀)) t₀ :=
    h2.self_of_nhds
  have heq_f := hd1.unique hd2
  rw [h1_init, h2_init] at heq_f
  have h3 : - Kp₁ = - Kp₂ := by
    simpa [quadClosedLoopField] using congrFun (congrArg WithLp.ofLp heq_f) 3
  exact hKp (neg_inj.mp h3)

/-- Any local solutions `α_nom`, `α_maj`, and `α_min` at `t₀` starting at
`z_test = (1, 0, …, 0) ∈ quadDomain` under nominal `(5, 2, 8)`, major-fault `(15, 12, 2)`,
and minor-fault `(4, 3, 7)` PID gains are pairwise not eventually equal on `𝓝 t₀`. -/
theorem quad_trajectories_pairwise_distinct (t₀ : ℝ)
    {α_nom α_maj α_min : ℝ → EuclideanSpace ℝ (Fin 17)} :
    let z_test : EuclideanSpace ℝ (Fin 17) :=
      WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    α_nom t₀ = z_test → α_maj t₀ = z_test → α_min t₀ = z_test →
    (∀ᶠ t in 𝓝 t₀,
      HasDerivAt α_nom
        (quadClosedLoopField quadNominalGains.1 quadNominalGains.2.1 quadNominalGains.2.2
          (α_nom t)) t) →
    (∀ᶠ t in 𝓝 t₀,
      HasDerivAt α_maj
        (quadClosedLoopField quadMajorFaultGains.1 quadMajorFaultGains.2.1
          quadMajorFaultGains.2.2 (α_maj t)) t) →
    (∀ᶠ t in 𝓝 t₀,
      HasDerivAt α_min
        (quadClosedLoopField quadMinorFaultGains.1 quadMinorFaultGains.2.1
          quadMinorFaultGains.2.2 (α_min t)) t) →
    ¬ (α_nom =ᶠ[𝓝 t₀] α_maj) ∧ ¬ (α_nom =ᶠ[𝓝 t₀] α_min) ∧ ¬ (α_maj =ᶠ[𝓝 t₀] α_min) := by
  intro z_test hnom_init hmaj_init hmin_init hnom hmaj hmin
  refine ⟨?_, ?_, ?_⟩
  · refine quad_trajectory_ne_of_kp_ne ?_ hnom_init hmaj_init hnom hmaj
    dsimp [quadNominalGains, quadMajorFaultGains]
    norm_num
  · refine quad_trajectory_ne_of_kp_ne ?_ hnom_init hmin_init hnom hmin
    dsimp [quadNominalGains, quadMinorFaultGains]
    norm_num
  · refine quad_trajectory_ne_of_kp_ne ?_ hmaj_init hmin_init hmaj hmin
    dsimp [quadMajorFaultGains, quadMinorFaultGains]
    norm_num

end QuadrotorExperiment

end Papers.arxiv_2303_11138
