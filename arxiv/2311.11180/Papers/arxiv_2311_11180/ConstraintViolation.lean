module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kamiar Asgari, Michael J. Neely,
"Nonsmooth Projection-Free Optimization with Functional Constraints", arXiv:2311.11180,
https://arxiv.org/abs/2311.11180. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/


public import Papers.arxiv_2311_11180.CoreBounds

/-!
# Nonsmooth PF-FC: Expected Constraint Violation (Theorem 2)

This module proves Theorem 2 of Kamiar Asgari and Michael J. Neely, *Nonsmooth Projection-Free
Optimization with Functional Constraints* (`arXiv:2311.11180`):

1. General un-simplified expected constraint-violation bound (`eq:coiunstr_NOT_simpl`) for
   arbitrary positive `(η, α, β)`.
2. Explicit `O(ε)` corollary under Parameter Selection 1 (`T ≥ ε⁻²`).
3. Exact `(1 / √T) * √(A_0 + A_1 * ‖μ‖_2 + A_2 * ‖μ‖_2 ^ 2)` bound under Parameter Selection 2,
   with explicit constants `pffcConstA0`, `pffcConstA1`, and `pffcConstA2`.

## Main declarations

- **Explicit constants**: `pffcConstA0`, `pffcConstA1`, `pffcConstA2`, `pffcConstPar1`
  (and `_def` lemmas).
- **Constraint-violation guarantees**:
  `PFFCTrajectory.expected_constraint_violation_general_le`,
  `PFFCTrajectory.expected_constraint_violation_parSel1_le`,
  `PFFCTrajectory.expected_constraint_violation_parSel2_le`.

## Source correspondence

Anchored to `sn-article.tex`:
- `\label{thm:Constraints violation}`, `\label{eq:Gamma2}` (lines 846–861, 2299–2523):
  `pffcConstA0`, `pffcConstA1`, `pffcConstA2`, `pffcConstPar1`,
  `PFFCTrajectory.expected_constraint_violation_general_le`,
  `PFFCTrajectory.expected_constraint_violation_parSel1_le`,
  `PFFCTrajectory.expected_constraint_violation_parSel2_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11180

open MeasureTheory Optimization
open scoped InnerProductSpace

section Constants

/-- Constant `A_0` in the Parameter Selection 2 constraint-violation bound. -/
noncomputable def pffcConstA0 (L G D δ hStarNorm : ℝ) : ℝ :=
  47 * G * L * D ^ 2 + 47 * G * L * D * Real.sqrt (D ^ 2 + 2 * δ) +
    47 * G ^ 2 * D ^ 2 + 12 * G ^ 2 * (D ^ 2 + 2 * δ) +
    8 * G ^ 2 * D * Real.sqrt (D ^ 2 + 2 * δ) +
    8 * (G ^ 3 / L) * D * Real.sqrt (D ^ 2 + 2 * δ) +
    hStarNorm ^ 2 * (47 + 8 * (G / L) * (Real.sqrt (D ^ 2 + 2 * δ) / D))

/-- Definitional unfolding of `pffcConstA0`. -/
theorem pffcConstA0_def (L G D δ hStarNorm : ℝ) :
    pffcConstA0 L G D δ hStarNorm =
      47 * G * L * D ^ 2 + 47 * G * L * D * Real.sqrt (D ^ 2 + 2 * δ) +
        47 * G ^ 2 * D ^ 2 + 12 * G ^ 2 * (D ^ 2 + 2 * δ) +
        8 * G ^ 2 * D * Real.sqrt (D ^ 2 + 2 * δ) +
        8 * (G ^ 3 / L) * D * Real.sqrt (D ^ 2 + 2 * δ) +
        hStarNorm ^ 2 * (47 + 8 * (G / L) * (Real.sqrt (D ^ 2 + 2 * δ) / D)) := by rfl

/-- Constant `A_1` in the Parameter Selection 2 constraint-violation bound. -/
noncomputable def pffcConstA1 (L G D δ : ℝ) : ℝ :=
  16 * (G ^ 3 / L) * (D ^ 2 + 2 * δ) + 47 * G ^ 2 * D * Real.sqrt (D ^ 2 + 2 * δ)

/-- Definitional unfolding of `pffcConstA1`. -/
theorem pffcConstA1_def (L G D δ : ℝ) :
    pffcConstA1 L G D δ =
      16 * (G ^ 3 / L) * (D ^ 2 + 2 * δ) + 47 * G ^ 2 * D * Real.sqrt (D ^ 2 + 2 * δ) := by rfl

/-- Constant `A_2` in the Parameter Selection 2 constraint-violation bound. -/
noncomputable def pffcConstA2 (L G D δ : ℝ) : ℝ :=
  55 * (G ^ 3 / L) * D * Real.sqrt (D ^ 2 + 2 * δ) + 83 * G ^ 2 * D ^ 2 +
    8 * (G ^ 4 / L ^ 2) * (D ^ 2 + 2 * δ)

/-- Definitional unfolding of `pffcConstA2`. -/
theorem pffcConstA2_def (L G D δ : ℝ) :
    pffcConstA2 L G D δ =
      55 * (G ^ 3 / L) * D * Real.sqrt (D ^ 2 + 2 * δ) + 83 * G ^ 2 * D ^ 2 +
        8 * (G ^ 4 / L ^ 2) * (D ^ 2 + 2 * δ) := by rfl

/-- Explicit `ε`-independent constant in the Parameter Selection 1 `O(ε)` constraint-violation
bound. -/
noncomputable def pffcConstPar1 (L G D δ hStarNorm muNorm : ℝ) : ℝ :=
  Real.sqrt (hStarNorm ^ 2 + G ^ 2 * D ^ 2 + muNorm ^ 2 + L ^ 2 / 2 + D ^ 2 + δ +
      (L + G * muNorm) ^ 2 / 2) *
    (3 * Real.sqrt 2 + Real.sqrt 2 * G) +
    3 * muNorm + G * (L + G * muNorm)

/-- Definitional unfolding of `pffcConstPar1`. -/
theorem pffcConstPar1_def (L G D δ hStarNorm muNorm : ℝ) :
    pffcConstPar1 L G D δ hStarNorm muNorm =
      Real.sqrt (hStarNorm ^ 2 + G ^ 2 * D ^ 2 + muNorm ^ 2 + L ^ 2 / 2 + D ^ 2 + δ +
          (L + G * muNorm) ^ 2 / 2) *
        (3 * Real.sqrt 2 + Real.sqrt 2 * G) +
        3 * muNorm + G * (L + G * muNorm) := by rfl

end Constants

section Helpers

private lemma sqrt_add_le_sqrt_two_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := by
  have hnn : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hsq : 2 * (Real.sqrt a ^ 2 + Real.sqrt b ^ 2) - (Real.sqrt a + Real.sqrt b) ^ 2 =
      (Real.sqrt a - Real.sqrt b) ^ 2 := by ring
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at hsq
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

private lemma sqrt_four_sum_le {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d ≤
      Real.sqrt (4 * (a + b + c + d)) := by
  have h1 := sqrt_add_le_sqrt_two_mul ha hb
  have h2 := sqrt_add_le_sqrt_two_mul hc hd
  have h3 := sqrt_add_le_sqrt_two_mul (by positivity : 0 ≤ 2 * (a + b))
    (by positivity : 0 ≤ 2 * (c + d))
  calc Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d
      ≤ Real.sqrt (2 * (a + b)) + Real.sqrt (2 * (c + d)) := by linarith
    _ ≤ Real.sqrt (2 * (2 * (a + b) + 2 * (c + d))) := h3
    _ = Real.sqrt (4 * (a + b + c + d)) := by ring_nf

private lemma one_add_sqrt_two_sq_mul_two_le : (1 + Real.sqrt 2) ^ 2 * 2 ≤ (47 : ℝ) / 4 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith

end Helpers

namespace PFFCTrajectory

section ConstraintViolation

variable {V : Type*} {k : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- **Theorem 2 (General un-simplified expected constraint violation, `eq:coiunstr_NOT_simpl`)**:
for any `T ≥ 1` and positive `(η, α, β)`,
`E[‖[h(\bar{x}_T)]_+‖_2] ≤ √(Γ_T / T) * (√(2 / β) + √(4 / (T * β)) + √(2 * G ^ 2 / (T * η)))
+ ‖μ‖_2 / β + 2 * ‖μ‖_2 / (T * β) + G * (L + G * ‖μ‖_2) / (T * η)`. -/
theorem expected_constraint_violation_general_le {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ L D : ℝ} {Gi : Fin k → ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (hT : 1 ≤ T) (hXY : prob.X ⊆ prob.Y) (hX : Convex ℝ prob.X)
    (hη : 0 < params.η) (hα : 0 < params.α) (hβ : 0 < params.β)
    (hL : 0 ≤ L) (hGi : ∀ i : Fin k, 0 ≤ Gi i) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hf_conv : ConvexOn ℝ prob.Y prob.f)
    (hh_conv : ∀ i : Fin k, ConvexOn ℝ prob.Y (prob.h i))
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {xStar : V} (hxOpt : IsOptimalSolution prob.X prob.f prob.h xStar) {μ : Fin k → ℝ}
    (hμ : IsLagrangeMultiplier prob.X prob.f prob.h (prob.f xStar) μ) :
    let Γ := pffcGamma params.η params.α params.β L G D δ
      ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ (L + G * ‖WithLp.toLp 2 μ‖) T
    ∫ ω, ‖vecPosPart (fun i ↦ prob.h i (pffcAvg (fun t ↦ traj.x t ω) T))‖ ∂P ≤
      Real.sqrt (Γ / (T : ℝ)) *
          (Real.sqrt (2 / params.β) + Real.sqrt (4 / ((T : ℝ) * params.β)) +
            Real.sqrt (2 * G ^ 2 / ((T : ℝ) * params.η))) +
        ‖WithLp.toLp 2 μ‖ / params.β + 2 * ‖WithLp.toLp 2 μ‖ / ((T : ℝ) * params.β) +
        G * (L + G * ‖WithLp.toLp 2 μ‖) / ((T : ℝ) * params.η) := by
  intro Γ
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hh_lipG : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y,
      |prob.h i u - prob.h i v| ≤ G * ‖u - v‖ :=
    lipschitz_of_sq_sum_le hG hh_lip hG_sum
  obtain ⟨hx_prop, hy_prop⟩ := traj.adapted_and_memLp hadapt hXY hG hL
    hxOpt.1.1 hdiam hf_lip hh_lipG
  have hvec_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y,
      ‖vecEval prob.h u - vecEval prob.h v‖ ≤ G * ‖u - v‖ := fun _ hu _ hv ↦
    norm_vecEval_sub_le_of_lipschitz hG hh_lip hG_sum hu hv
  have hpt_avg : ∀ ω, ‖vecPosPart (fun i ↦ prob.h i (pffcAvg (fun t ↦ traj.x t ω) T))‖ ≤
      (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
          ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) / (T : ℝ) +
        (G / (T : ℝ)) * ∑ t ∈ Finset.range (T - 1), ‖traj.y (t + 1) ω - traj.y t ω‖ +
        G * ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ :=
    traj.norm_posPart_h_avg_le hT hG hXY hh_conv hvec_lip
  -- Integrability of LHS and all RHS terms of `hpt_avg`:
  have hxBar_mem : ∀ ω, pffcAvg (fun t ↦ traj.x t ω) T ∈ prob.Y := fun ω ↦
    pffcAvg_mem_convex traj.Y_convex hT fun t ht ↦ hXY (traj.x_mem t ht ω)
  have hx_avg_m : AEStronglyMeasurable (fun ω ↦ pffcAvg (fun t ↦ traj.x t ω) T) P := by
    rw [show (fun ω ↦ pffcAvg (fun t ↦ traj.x t ω) T) =
        fun ω ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, traj.x t ω by ext ω; rw [pffcAvg_def]]
    exact (finset_sum_aestronglyMeasurable (Finset.range T)
      (fun t ht ↦ ((hx_prop t (Finset.mem_range.mp ht)).1.mono (ℱ.le t)))).const_smul _
  have hx_avg_lp : MemLp (fun ω ↦ pffcAvg (fun t ↦ traj.x t ω) T) 2 P := by
    rw [show (fun ω ↦ pffcAvg (fun t ↦ traj.x t ω) T) =
        fun ω ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, traj.x t ω by ext ω; rw [pffcAvg_def]]
    exact (finset_sum_memLp_two (Finset.range T)
      (fun t ht ↦ (hx_prop t (Finset.mem_range.mp ht)).2)).const_smul _
  have hy_avg_lp : MemLp (fun ω ↦ pffcAvg (fun t ↦ traj.y t ω) T) 2 P := by
    rw [show (fun ω ↦ pffcAvg (fun t ↦ traj.y t ω) T) =
        fun ω ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, traj.y t ω by ext ω; rw [pffcAvg_def]]
    exact (finset_sum_memLp_two (Finset.range T)
      (fun t ht ↦ (hy_prop t (Finset.mem_range.mp ht)).2.1)).const_smul _
  have hpos_xBar_int : Integrable
      (fun ω ↦ ‖vecPosPart (fun i ↦ prob.h i (pffcAvg (fun t ↦ traj.x t ω) T))‖) P := by
    have hvec_lp : MemLp
        (fun ω ↦ vecPosPart (fun i ↦ prob.h i (pffcAvg (fun t ↦ traj.x t ω) T))) 2 P := by
      have heq : (fun ω ↦ vecPosPart (fun i ↦ prob.h i (pffcAvg (fun t ↦ traj.x t ω) T))) =
          fun ω ↦ WithLp.toLp 2 (fun i ↦ max 0 (prob.h i (pffcAvg (fun t ↦ traj.x t ω) T))) :=
        funext fun ω ↦ vecPosPart_def _
      rw [heq]
      refine memLp_toLp_two_of_coord
        (fun i ↦ (continuous_const.max continuous_id).comp_aestronglyMeasurable
          (aestronglyMeasurable_and_memLp_mcShane le_rfl traj.Y_nonempty hG (hh_lipG i)
            (hXY hxOpt.1.1) hxBar_mem hx_avg_m hx_avg_lp).1) fun i ↦ ?_
      have hi := aestronglyMeasurable_and_memLp_mcShane le_rfl traj.Y_nonempty hG (hh_lipG i)
        (hXY hxOpt.1.1) hxBar_mem hx_avg_m hx_avg_lp
      refine MemLp.mono' hi.2.norm
        ((continuous_const.max continuous_id).comp_aestronglyMeasurable hi.1)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
    exact (hvec_lp.integrable one_le_two).norm
  have hW_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 (traj.W (T - 1) ω)‖) P :=
    ((memLp_toLp_two_of_coord
      (fun i ↦ ((hy_prop (T - 1) (by omega)).2.2.2.2.2.2 i).1.mono (ℱ.le (T - 1)))
      (fun i ↦ ((hy_prop (T - 1) (by omega)).2.2.2.2.2.2 i).2)).integrable one_le_two).norm
  have hposT_int : Integrable
      (fun ω ↦ ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) P := by
    have hlp : MemLp (fun ω ↦ vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))) 2 P := by
      have heq : (fun ω ↦ vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))) =
          fun ω ↦ WithLp.toLp 2 (fun i ↦ max 0 (prob.h i (traj.y (T - 1) ω))) :=
        funext fun ω ↦ vecPosPart_def _
      rw [heq]
      refine memLp_toLp_two_of_coord
        (fun i ↦ (continuous_const.max continuous_id).comp_aestronglyMeasurable
          (((hy_prop (T - 1) (by omega)).2.2.1 i).1.mono (ℱ.le (T - 1)))) fun i ↦ ?_
      refine MemLp.mono' ((hy_prop (T - 1) (by omega)).2.2.1 i).2.norm
        ((continuous_const.max continuous_id).comp_aestronglyMeasurable
          (((hy_prop (T - 1) (by omega)).2.2.1 i).1.mono (ℱ.le (T - 1))))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
    exact (hlp.integrable one_le_two).norm
  have hstep_sum_int := finset_sum_integral (Finset.range (T - 1))
    (f := fun t ω ↦ ‖traj.y (t + 1) ω - traj.y t ω‖) fun t ht ↦ by
      have hlt := Finset.mem_range.mp ht
      exact (((hy_prop (t + 1) (by omega)).2.1.sub (hy_prop t (by omega)).2.1).integrable
        one_le_two).norm
  have hdiff_int : Integrable
      (fun ω ↦ ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖) P :=
    ((hy_avg_lp.sub hx_avg_lp).integrable one_le_two).norm
  let r₁ := fun ω ↦ (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
    ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) / (T : ℝ)
  let r₂ := fun ω ↦ (G / (T : ℝ)) *
    ∑ t ∈ Finset.range (T - 1), ‖traj.y (t + 1) ω - traj.y t ω‖
  let r₃ := fun ω ↦ G * ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖
  have hr₁ : Integrable r₁ P := (hW_int.add hposT_int).div_const (T : ℝ)
  have hr₂ : Integrable r₂ P := hstep_sum_int.1.const_mul (G / (T : ℝ))
  have hr₃ : Integrable r₃ P := hdiff_int.const_mul G
  have hint_avg := integral_mono hpos_xBar_int ((hr₁.add hr₂).add hr₃) hpt_avg
  have hrhs_eq : ∫ ω, (r₁ ω + r₂ ω + r₃ ω) ∂P =
      (∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
          ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ∂P) / (T : ℝ) +
        (G * ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P) / (T : ℝ) +
        G * ∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T - pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P := by
    have hadd123 : ∫ ω, (r₁ ω + r₂ ω + r₃ ω) ∂P = (∫ ω, (r₁ ω + r₂ ω) ∂P) + ∫ ω, r₃ ω ∂P :=
      integral_add (hr₁.add hr₂) hr₃
    have hadd12 : ∫ ω, (r₁ ω + r₂ ω) ∂P = (∫ ω, r₁ ω ∂P) + ∫ ω, r₂ ω ∂P := integral_add hr₁ hr₂
    have hr1_eq : ∫ ω, r₁ ω ∂P = (∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ +
        ‖vecPosPart (fun i ↦ prob.h i (traj.y (T - 1) ω))‖) ∂P) / (T : ℝ) := integral_div _ _
    have hr2_eq : ∫ ω, r₂ ω ∂P = (G * ∑ t ∈ Finset.range (T - 1),
        ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P) / (T : ℝ) := by
      rw [show ∫ ω, r₂ ω ∂P = (G / (T : ℝ)) *
          ∫ ω, ∑ t ∈ Finset.range (T - 1), ‖traj.y (t + 1) ω - traj.y t ω‖ ∂P from
        integral_const_mul _ _, hstep_sum_int.2, div_mul_eq_mul_div]
    have hr3_eq : ∫ ω, r₃ ω ∂P = G * ∫ ω, ‖pffcAvg (fun t ↦ traj.y t ω) T -
        pffcAvg (fun t ↦ traj.x t ω) T‖ ∂P := integral_const_mul _ _
    rw [hadd123, hadd12, hr1_eq, hr2_eq, hr3_eq]
  change ∫ ω, ‖vecPosPart (fun i ↦ prob.h i (pffcAvg (fun t ↦ traj.x t ω) T))‖ ∂P ≤
    ∫ ω, (r₁ ω + r₂ ω + r₃ ω) ∂P at hint_avg
  rw [hrhs_eq] at hint_avg
  obtain ⟨hb1, hb2, hb3⟩ := traj.three_core_bounds hadapt hT hXY hX hη hα hβ hL hGi hG hδ
    hf_conv hh_conv hdiam hf_lip hh_lip hG_sum hxOpt hμ
  have h1_mul := mul_le_mul_of_nonneg_left hb1 hG
  have h2_div := div_le_div_of_nonneg_right hb2 hTpos.le
  have h3_div := div_le_div_of_nonneg_right hb3 hTpos.le
  have hposΓ : 0 ≤ Γ := pffcGamma_nonneg hη hα hβ hδ
  have hsq1 : Real.sqrt (Γ / (T : ℝ)) * Real.sqrt (2 / params.β) =
      Real.sqrt (2 * (T : ℝ) / params.β * Γ) / (T : ℝ) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Γ / (T : ℝ)),
      show (Γ / (T : ℝ)) * (2 / params.β) = (2 * (T : ℝ) / params.β * Γ) / (T : ℝ) ^ 2 by
        field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hTpos.le]
  have hsq2 : Real.sqrt (Γ / (T : ℝ)) * Real.sqrt (4 / ((T : ℝ) * params.β)) =
      Real.sqrt (4 / params.β * Γ) / (T : ℝ) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Γ / (T : ℝ)),
      show (Γ / (T : ℝ)) * (4 / ((T : ℝ) * params.β)) = (4 / params.β * Γ) / (T : ℝ) ^ 2 by
        field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hTpos.le]
  have hsq3 : Real.sqrt (Γ / (T : ℝ)) * Real.sqrt (2 * G ^ 2 / ((T : ℝ) * params.η)) =
      G * Real.sqrt (2 / ((T : ℝ) ^ 2 * params.η) * Γ) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Γ / (T : ℝ)),
      show (Γ / (T : ℝ)) * (2 * G ^ 2 / ((T : ℝ) * params.η)) =
        G ^ 2 * (2 / ((T : ℝ) ^ 2 * params.η) * Γ) by field_simp,
      Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG]
  have hdiv_lhs : (Real.sqrt (2 * (T : ℝ) / params.β * Γ) +
        (T : ℝ) * ‖WithLp.toLp 2 μ‖ / params.β) / (T : ℝ) =
      Real.sqrt (Γ / (T : ℝ)) * Real.sqrt (2 / params.β) +
        ‖WithLp.toLp 2 μ‖ / params.β := by
    rw [add_div, ← hsq1]; congr 1; field_simp
  have halg2 : (Real.sqrt (4 / params.β * Γ) + 2 * ‖WithLp.toLp 2 μ‖ / params.β) / (T : ℝ) =
      Real.sqrt (Γ / (T : ℝ)) * Real.sqrt (4 / ((T : ℝ) * params.β)) +
        2 * ‖WithLp.toLp 2 μ‖ / ((T : ℝ) * params.β) := by
    rw [add_div, ← hsq2]; congr 1; field_simp
  have halg3 : G * (Real.sqrt (2 / ((T : ℝ) ^ 2 * params.η) * Γ) +
        (L + G * ‖WithLp.toLp 2 μ‖) / ((T : ℝ) * params.η)) =
      Real.sqrt (Γ / (T : ℝ)) * Real.sqrt (2 * G ^ 2 / ((T : ℝ) * params.η)) +
        G * (L + G * ‖WithLp.toLp 2 μ‖) / ((T : ℝ) * params.η) := by
    rw [mul_add, ← hsq3]; ring
  linarith

/-- **Theorem 2 (Parameter Selection 1)**: under `parSel1 ε` with `0 < ε` and `1 / ε ^ 2 ≤ T`,
`E[‖[h(\bar{x}_T)]_+‖_2] ≤ pffcConstPar1 L G D δ ‖h(x^*)‖_2 ‖μ‖_2 * ε`. -/
theorem expected_constraint_violation_parSel1_le {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {G δ L D ε : ℝ} {Gi : Fin k → ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ (parSel1 ε) G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (hε : 0 < ε) (hT : 1 ≤ T) (hT_eps : 1 / ε ^ 2 ≤ (T : ℝ))
    (hXY : prob.X ⊆ prob.Y) (hX : Convex ℝ prob.X)
    (hL : 0 ≤ L) (hGi : ∀ i : Fin k, 0 ≤ Gi i) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hf_conv : ConvexOn ℝ prob.Y prob.f)
    (hh_conv : ∀ i : Fin k, ConvexOn ℝ prob.Y (prob.h i))
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {xStar : V} (hxOpt : IsOptimalSolution prob.X prob.f prob.h xStar) {μ : Fin k → ℝ}
    (hμ : IsLagrangeMultiplier prob.X prob.f prob.h (prob.f xStar) μ) :
    ∫ ω, ‖vecPosPart (fun i ↦ prob.h i (pffcAvg (fun t ↦ traj.x t ω) T))‖ ∂P ≤
      pffcConstPar1 L G D δ ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ * ε := by
  have hmain := traj.expected_constraint_violation_general_le hadapt hT hXY hX
    (parSel1_η_pos hε) (parSel1_α_pos hε) (parSel1_β_pos hε)
    hL hGi hG hδ hf_conv hh_conv hdiam hf_lip hh_lip hG_sum hxOpt hμ
  simp only [parSel1_η, parSel1_α, parSel1_β] at hmain
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hinv_T : (T : ℝ)⁻¹ ≤ ε ^ 2 := by
    rw [inv_le_comm₀ hTpos (sq_pos_of_pos hε)]
    simpa only [one_div] using hT_eps
  have hinv_mul_eps : (T : ℝ)⁻¹ * ε⁻¹ ≤ ε := by
    calc (T : ℝ)⁻¹ * ε⁻¹ ≤ ε ^ 2 * ε⁻¹ := mul_le_mul_of_nonneg_right hinv_T (inv_nonneg.mpr hε.le)
      _ = ε := by field_simp
  set hN := ‖vecEval prob.h xStar‖
  set mN := ‖WithLp.toLp 2 μ‖
  set CΓ := hN ^ 2 + G ^ 2 * D ^ 2 + mN ^ 2 + L ^ 2 / 2 + D ^ 2 + δ +
    (L + G * mN) ^ 2 / 2
  have hCΓ_nn : 0 ≤ CΓ := by positivity
  have hΓ_le : pffcGamma ε ε⁻¹ ε⁻¹ L G D δ hN mN (L + G * mN) T / (T : ℝ) ≤ CΓ * ε := by
    rw [pffcGamma_def]
    have ht1 : ε⁻¹ * hN ^ 2 / (T : ℝ) ≤ hN ^ 2 * ε := by
      rw [show ε⁻¹ * hN ^ 2 / (T : ℝ) = hN ^ 2 * ((T : ℝ)⁻¹ * ε⁻¹) by ring]
      exact mul_le_mul_of_nonneg_left hinv_mul_eps (sq_nonneg _)
    have ht2 : G ^ 2 * D ^ 2 * ε⁻¹ / (T : ℝ) ≤ (G ^ 2 * D ^ 2) * ε := by
      rw [show G ^ 2 * D ^ 2 * ε⁻¹ / (T : ℝ) = (G ^ 2 * D ^ 2) * ((T : ℝ)⁻¹ * ε⁻¹) by ring]
      exact mul_le_mul_of_nonneg_left hinv_mul_eps (by positivity)
    have ht3 : ((T + 1 : ℝ) / (2 * ε⁻¹)) * mN ^ 2 / (T : ℝ) ≤ mN ^ 2 * ε := by
      have hTp1 : ((T : ℝ) + 1) / (T : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hTpos]; linarith
      calc ((T + 1 : ℝ) / (2 * ε⁻¹)) * mN ^ 2 / (T : ℝ)
          = ((((T : ℝ) + 1) / (T : ℝ)) / 2) * (mN ^ 2 * ε) := by field_simp
        _ ≤ (2 / 2) * (mN ^ 2 * ε) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hTp1 (by norm_num)) (by positivity)
        _ = mN ^ 2 * ε := by ring
    have ht4 : (T : ℝ) * L ^ 2 / (2 * ε⁻¹) / (T : ℝ) = (L ^ 2 / 2) * ε := by field_simp
    have ht5 : ε⁻¹ * D ^ 2 / 2 / (T : ℝ) ≤ (D ^ 2 / 2) * ε := by
      rw [show ε⁻¹ * D ^ 2 / 2 / (T : ℝ) = (D ^ 2 / 2) * ((T : ℝ)⁻¹ * ε⁻¹) by ring]
      exact mul_le_mul_of_nonneg_left hinv_mul_eps (by positivity)
    have ht6 : (T : ℝ) * ε * ((D ^ 2 + 2 * δ) / 2) / (T : ℝ) = (D ^ 2 / 2 + δ) * ε := by
      field_simp
    have ht7 : (L + G * mN) ^ 2 / (2 * ε) / (T : ℝ) ≤ ((L + G * mN) ^ 2 / 2) * ε := by
      rw [show (L + G * mN) ^ 2 / (2 * ε) / (T : ℝ) =
          ((L + G * mN) ^ 2 / 2) * ((T : ℝ)⁻¹ * ε⁻¹) by ring]
      exact mul_le_mul_of_nonneg_left hinv_mul_eps (by positivity)
    rw [show (ε⁻¹ * hN ^ 2 + G ^ 2 * D ^ 2 * ε⁻¹ + ((T + 1 : ℝ) / (2 * ε⁻¹)) * mN ^ 2 +
          (T : ℝ) * L ^ 2 / (2 * ε⁻¹) + ε⁻¹ * D ^ 2 / 2 +
          (T : ℝ) * ε * ((D ^ 2 + 2 * δ) / 2) + (L + G * mN) ^ 2 / (2 * ε)) / (T : ℝ) =
        ε⁻¹ * hN ^ 2 / (T : ℝ) + G ^ 2 * D ^ 2 * ε⁻¹ / (T : ℝ) +
          ((T + 1 : ℝ) / (2 * ε⁻¹)) * mN ^ 2 / (T : ℝ) +
          (T : ℝ) * L ^ 2 / (2 * ε⁻¹) / (T : ℝ) + ε⁻¹ * D ^ 2 / 2 / (T : ℝ) +
          (T : ℝ) * ε * ((D ^ 2 + 2 * δ) / 2) / (T : ℝ) + (L + G * mN) ^ 2 / (2 * ε) / (T : ℝ) by
      ring]
    have hCΓ_eq : CΓ * ε = hN ^ 2 * ε + G ^ 2 * D ^ 2 * ε + mN ^ 2 * ε + (L ^ 2 / 2) * ε +
        (D ^ 2 / 2) * ε + (D ^ 2 / 2 + δ) * ε + ((L + G * mN) ^ 2 / 2) * ε := by
      simp only [CΓ]; ring
    linarith
  have hsqrt_Γ : Real.sqrt (pffcGamma ε ε⁻¹ ε⁻¹ L G D δ hN mN (L + G * mN) T / (T : ℝ)) ≤
      Real.sqrt CΓ * Real.sqrt ε := by
    rw [← Real.sqrt_mul hCΓ_nn]
    exact Real.sqrt_le_sqrt hΓ_le
  have hsum_sq : Real.sqrt (2 / ε⁻¹) + Real.sqrt (4 / ((T : ℝ) * ε⁻¹)) +
      Real.sqrt (2 * G ^ 2 / ((T : ℝ) * ε)) ≤
      (3 * Real.sqrt 2 + Real.sqrt 2 * G) * Real.sqrt ε := by
    have ha : Real.sqrt (2 / ε⁻¹) = Real.sqrt 2 * Real.sqrt ε := by
      rw [show 2 / ε⁻¹ = 2 * ε by field_simp, Real.sqrt_mul (by norm_num)]
    have hb : Real.sqrt (4 / ((T : ℝ) * ε⁻¹)) ≤ 2 * Real.sqrt 2 * Real.sqrt ε := by
      have h1 : 4 / ((T : ℝ) * ε⁻¹) ≤ 4 * ε := by
        rw [show 4 / ((T : ℝ) * ε⁻¹) = (4 * ε) * (T : ℝ)⁻¹ by field_simp]
        calc (4 * ε) * (T : ℝ)⁻¹ ≤ (4 * ε) * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hT1) (by positivity)
          _ = 4 * ε := mul_one _
      calc Real.sqrt (4 / ((T : ℝ) * ε⁻¹))
          ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt ε := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num)]
        _ ≤ 2 * (Real.sqrt 2 * Real.sqrt ε) := by
            nlinarith [Real.sqrt_nonneg ε, show (1 : ℝ) ≤ Real.sqrt 2 by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)]
        _ = 2 * Real.sqrt 2 * Real.sqrt ε := by ring
    have hc : Real.sqrt (2 * G ^ 2 / ((T : ℝ) * ε)) ≤ (Real.sqrt 2 * G) * Real.sqrt ε := by
      have h1 : 2 * G ^ 2 / ((T : ℝ) * ε) ≤ 2 * G ^ 2 * ε := by
        rw [show 2 * G ^ 2 / ((T : ℝ) * ε) = 2 * G ^ 2 * ((T : ℝ)⁻¹ * ε⁻¹) by ring]
        exact mul_le_mul_of_nonneg_left hinv_mul_eps (by positivity)
      calc Real.sqrt (2 * G ^ 2 / ((T : ℝ) * ε))
          ≤ Real.sqrt (2 * G ^ 2 * ε) := Real.sqrt_le_sqrt h1
        _ = (Real.sqrt 2 * G) * Real.sqrt ε := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hG]
    linarith
  have hprod : Real.sqrt (pffcGamma ε ε⁻¹ ε⁻¹ L G D δ hN mN (L + G * mN) T / (T : ℝ)) *
      (Real.sqrt (2 / ε⁻¹) + Real.sqrt (4 / ((T : ℝ) * ε⁻¹)) +
        Real.sqrt (2 * G ^ 2 / ((T : ℝ) * ε))) ≤
      (Real.sqrt CΓ * (3 * Real.sqrt 2 + Real.sqrt 2 * G)) * ε := by
    calc Real.sqrt (pffcGamma ε ε⁻¹ ε⁻¹ L G D δ hN mN (L + G * mN) T / (T : ℝ)) *
          (Real.sqrt (2 / ε⁻¹) + Real.sqrt (4 / ((T : ℝ) * ε⁻¹)) +
            Real.sqrt (2 * G ^ 2 / ((T : ℝ) * ε)))
        ≤ (Real.sqrt CΓ * Real.sqrt ε) * ((3 * Real.sqrt 2 + Real.sqrt 2 * G) * Real.sqrt ε) :=
          mul_le_mul hsqrt_Γ hsum_sq (by positivity) (by positivity)
      _ = (Real.sqrt CΓ * (3 * Real.sqrt 2 + Real.sqrt 2 * G)) * (Real.sqrt ε * Real.sqrt ε) := by
          ring
      _ = (Real.sqrt CΓ * (3 * Real.sqrt 2 + Real.sqrt 2 * G)) * ε := by
          rw [Real.mul_self_sqrt hε.le]
  have hm1 : mN / ε⁻¹ = mN * ε := by field_simp
  have hm2 : 2 * mN / ((T : ℝ) * ε⁻¹) ≤ 2 * mN * ε := by
    rw [show 2 * mN / ((T : ℝ) * ε⁻¹) = (2 * mN * ε) * (T : ℝ)⁻¹ by field_simp]
    calc (2 * mN * ε) * (T : ℝ)⁻¹ ≤ (2 * mN * ε) * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hT1) (by positivity)
      _ = 2 * mN * ε := mul_one _
  have hm3 : G * (L + G * mN) / ((T : ℝ) * ε) ≤ G * (L + G * mN) * ε := by
    rw [show G * (L + G * mN) / ((T : ℝ) * ε) =
        G * (L + G * mN) * ((T : ℝ)⁻¹ * ε⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left hinv_mul_eps (by positivity)
  rw [pffcConstPar1_def]
  linarith

/-- **Theorem 2 (Parameter Selection 2)**: under `parSel2 L G D δ T` with `1 ≤ T`, `0 < L`,
`0 < G`, `0 < D`, `0 ≤ δ`,
`E[‖[h(\bar{x}_T)]_+‖_2] ≤ (1 / √T) * √(A_0 + A_1 * ‖μ‖_2 + A_2 * ‖μ‖_2 ^ 2)`. -/
theorem expected_constraint_violation_parSel2_le {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {G δ L D : ℝ} {Gi : Fin k → ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ (parSel2 L G D δ T) G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (hT : 1 ≤ T) (hXY : prob.X ⊆ prob.Y) (hX : Convex ℝ prob.X)
    (hL : 0 < L) (hGi : ∀ i : Fin k, 0 ≤ Gi i) (hG : 0 < G) (hD : 0 < D) (hδ : 0 ≤ δ)
    (hf_conv : ConvexOn ℝ prob.Y prob.f)
    (hh_conv : ∀ i : Fin k, ConvexOn ℝ prob.Y (prob.h i))
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {xStar : V} (hxOpt : IsOptimalSolution prob.X prob.f prob.h xStar) {μ : Fin k → ℝ}
    (hμ : IsLagrangeMultiplier prob.X prob.f prob.h (prob.f xStar) μ) :
    ∫ ω, ‖vecPosPart (fun i ↦ prob.h i (pffcAvg (fun t ↦ traj.x t ω) T))‖ ∂P ≤
      (1 / Real.sqrt (T : ℝ)) * Real.sqrt
        (pffcConstA0 L G D δ ‖vecEval prob.h xStar‖ +
          pffcConstA1 L G D δ * ‖WithLp.toLp 2 μ‖ +
          pffcConstA2 L G D δ * ‖WithLp.toLp 2 μ‖ ^ 2) := by
  have hmain := traj.expected_constraint_violation_general_le hadapt hT hXY hX
    (parSel2_η_pos hL hD hδ hT) (parSel2_α_pos hL hD hT) (parSel2_β_pos hG hD hT)
    hL.le hGi hG.le hδ hf_conv hh_conv hdiam hf_lip hh_lip hG_sum hxOpt hμ
  simp only [parSel2_η, parSel2_α, parSel2_β] at hmain
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hsqrtT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  set S := Real.sqrt (D ^ 2 + 2 * δ)
  have hSpos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_mul : Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ)) = Real.sqrt (T : ℝ) * S :=
    Real.sqrt_mul hTpos.le _
  have hsqT : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTpos.le
  have hsqS : S ^ 2 = D ^ 2 + 2 * δ := Real.sq_sqrt (by positivity)
  set η := L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ))
  set α := L * Real.sqrt (T : ℝ) / D
  set β := Real.sqrt (T : ℝ) / (G * D)
  set hN := ‖vecEval prob.h xStar‖
  set mN := ‖WithLp.toLp 2 μ‖
  set Γ := pffcGamma η α β L G D δ hN mN (L + G * mN) T
  have hηpos : 0 < η := parSel2_η_pos (G := G) hL hD hδ hT
  have hαpos : 0 < α := parSel2_α_pos (G := G) (δ := δ) hL hD hT
  have hβpos : 0 < β := parSel2_β_pos (L := L) (δ := δ) hG hD hT
  have hΓ_nn : 0 ≤ Γ := pffcGamma_nonneg hηpos hαpos hβpos hδ
  -- Step (eq:coiunstr_simpl): combine the square-root and linear terms via Cauchy-Schwarz.
  have hsimpl : Real.sqrt (Γ / (T : ℝ)) *
        (Real.sqrt (2 / β) + Real.sqrt (4 / ((T : ℝ) * β)) +
          Real.sqrt (2 * G ^ 2 / ((T : ℝ) * η))) +
        mN / β + 2 * mN / ((T : ℝ) * β) + G * (L + G * mN) / ((T : ℝ) * η) ≤
      Real.sqrt ((Γ / (T : ℝ)) * (47 / β + 8 * G ^ 2 / ((T : ℝ) * η)) +
        36 * mN ^ 2 / β ^ 2 + 4 * G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2)) := by
    have h4_le : 4 / ((T : ℝ) * β) ≤ 4 / β :=
      div_le_div_of_nonneg_left (by norm_num) hβpos (by nlinarith)
    have h2_m : 2 * mN / ((T : ℝ) * β) ≤ 2 * mN / β :=
      div_le_div_of_nonneg_left (by positivity) hβpos (by nlinarith)
    have hadd_b : Real.sqrt (2 / β) + Real.sqrt (4 / ((T : ℝ) * β)) ≤
        (1 + Real.sqrt 2) * Real.sqrt (2 / β) := by
      have h1 : Real.sqrt (4 / ((T : ℝ) * β)) ≤ Real.sqrt 2 * Real.sqrt (2 / β) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * (2 / β) = 4 / β by ring]
        exact Real.sqrt_le_sqrt h4_le
      linarith
    have h4sqrt : Real.sqrt (Γ / (T : ℝ)) * ((1 + Real.sqrt 2) * Real.sqrt (2 / β)) +
          Real.sqrt (Γ / (T : ℝ)) * Real.sqrt (2 * G ^ 2 / ((T : ℝ) * η)) +
          3 * mN / β + G * (L + G * mN) / ((T : ℝ) * η) =
        Real.sqrt ((Γ / (T : ℝ)) * ((1 + Real.sqrt 2) ^ 2 * (2 / β))) +
          Real.sqrt ((Γ / (T : ℝ)) * (2 * G ^ 2 / ((T : ℝ) * η))) +
          Real.sqrt (9 * mN ^ 2 / β ^ 2) +
          Real.sqrt (G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2)) := by
      have hA : Real.sqrt (Γ / (T : ℝ)) * ((1 + Real.sqrt 2) * Real.sqrt (2 / β)) =
          Real.sqrt ((Γ / (T : ℝ)) * ((1 + Real.sqrt 2) ^ 2 * (2 / β))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by positivity)]
      have hB : Real.sqrt (Γ / (T : ℝ)) * Real.sqrt (2 * G ^ 2 / ((T : ℝ) * η)) =
          Real.sqrt ((Γ / (T : ℝ)) * (2 * G ^ 2 / ((T : ℝ) * η))) := by
        rw [← Real.sqrt_mul (by positivity)]
      have hC : 3 * mN / β = Real.sqrt (9 * mN ^ 2 / β ^ 2) := by
        rw [show 9 * mN ^ 2 / β ^ 2 = (3 * mN / β) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have hD' : G * (L + G * mN) / ((T : ℝ) * η) =
          Real.sqrt (G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2)) := by
        rw [show G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2) =
            (G * (L + G * mN) / ((T : ℝ) * η)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [hA, hB, hC, hD']
    have hle1 : Real.sqrt (Γ / (T : ℝ)) * (Real.sqrt (2 / β) + Real.sqrt (4 / ((T : ℝ) * β)) +
          Real.sqrt (2 * G ^ 2 / ((T : ℝ) * η))) +
        mN / β + 2 * mN / ((T : ℝ) * β) + G * (L + G * mN) / ((T : ℝ) * η) ≤
        Real.sqrt (Γ / (T : ℝ)) * ((1 + Real.sqrt 2) * Real.sqrt (2 / β)) +
          Real.sqrt (Γ / (T : ℝ)) * Real.sqrt (2 * G ^ 2 / ((T : ℝ) * η)) +
          3 * mN / β + G * (L + G * mN) / ((T : ℝ) * η) := by
      have hmul := mul_le_mul_of_nonneg_left hadd_b (Real.sqrt_nonneg (Γ / (T : ℝ)))
      have h3m : mN / β + 2 * mN / β = 3 * mN / β := by ring
      rw [mul_add]
      linarith only [hmul, h2_m, h3m]
    have h4sum := sqrt_four_sum_le
      (by positivity : 0 ≤ (Γ / (T : ℝ)) * ((1 + Real.sqrt 2) ^ 2 * (2 / β)))
      (by positivity : 0 ≤ (Γ / (T : ℝ)) * (2 * G ^ 2 / ((T : ℝ) * η)))
      (by positivity : 0 ≤ 9 * mN ^ 2 / β ^ 2)
      (by positivity : 0 ≤ G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2))
    have h47 : 4 * ((Γ / (T : ℝ)) * ((1 + Real.sqrt 2) ^ 2 * (2 / β)) +
          (Γ / (T : ℝ)) * (2 * G ^ 2 / ((T : ℝ) * η)) +
          9 * mN ^ 2 / β ^ 2 + G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2)) ≤
        (Γ / (T : ℝ)) * (47 / β + 8 * G ^ 2 / ((T : ℝ) * η)) +
          36 * mN ^ 2 / β ^ 2 + 4 * G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2) := by
      have hrew : 4 * ((Γ / (T : ℝ)) * ((1 + Real.sqrt 2) ^ 2 * (2 / β))) =
          ((1 + Real.sqrt 2) ^ 2 * 2) * (4 * (Γ / ((T : ℝ) * β))) := by ring
      have hrew2 : (Γ / (T : ℝ)) * (47 / β) = ((47 : ℝ) / 4) * (4 * (Γ / ((T : ℝ) * β))) := by
        ring
      have hdist : (Γ / (T : ℝ)) * (47 / β + 8 * G ^ 2 / ((T : ℝ) * η)) =
          (Γ / (T : ℝ)) * (47 / β) + 4 * ((Γ / (T : ℝ)) * (2 * G ^ 2 / ((T : ℝ) * η))) := by
        ring
      have h36' : 4 * (9 * mN ^ 2 / β ^ 2) = 36 * mN ^ 2 / β ^ 2 := by ring
      have h4' : 4 * (G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2)) =
          4 * G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2) := by ring
      have hmul47 := mul_le_mul_of_nonneg_right one_add_sqrt_two_sq_mul_two_le
        (by positivity : 0 ≤ 4 * (Γ / ((T : ℝ) * β)))
      linarith only [hrew, hrew2, hdist, h36', h4', hmul47]
    exact le_trans hle1 (le_trans (h4sqrt ▸ h4sum) (Real.sqrt_le_sqrt h47))
  -- Step (eq:Gamma2): simplify Γ/T and plug in α, η, β:
  have hΓ_over_T : Γ / (T : ℝ) ≤ (1 / Real.sqrt (T : ℝ)) *
      (L * D + L * S + G * D + hN ^ 2 / (G * D) + mN * G * S +
        mN ^ 2 * (G * D + G ^ 2 / (2 * L) * S)) := by
    have hTp1 : ((T : ℝ) + 1) / (2 * β * (T : ℝ)) ≤ 1 / β := by
      rw [div_le_div_iff₀ (by positivity) hβpos]
      nlinarith
    have hΓ2 : Γ / (T : ℝ) ≤ β * hN ^ 2 / (T : ℝ) + G ^ 2 * D ^ 2 * β / (T : ℝ) + mN ^ 2 / β +
        L ^ 2 / (2 * α) + α * D ^ 2 / (2 * (T : ℝ)) + η * (D ^ 2 + 2 * δ) / 2 +
        (L + G * mN) ^ 2 / (2 * (T : ℝ) * η) := by
      have hm_le := mul_le_mul_of_nonneg_right hTp1 (sq_nonneg mN)
      have hsplit : Γ / (T : ℝ) = β * hN ^ 2 / (T : ℝ) + G ^ 2 * D ^ 2 * β / (T : ℝ) +
          (((T : ℝ) + 1) / (2 * β * (T : ℝ))) * mN ^ 2 + L ^ 2 / (2 * α) +
          α * D ^ 2 / (2 * (T : ℝ)) + η * (D ^ 2 + 2 * δ) / 2 +
          (L + G * mN) ^ 2 / (2 * (T : ℝ) * η) := by
        simp only [Γ, pffcGamma_def]
        field_simp
      have hm1 : (1 / β) * mN ^ 2 = mN ^ 2 / β := by ring
      linarith only [hsplit, hm_le, hm1]
    have h1 : β * hN ^ 2 / (T : ℝ) = (1 / Real.sqrt (T : ℝ)) * (hN ^ 2 / (G * D)) := by
      simp only [β]; field_simp; rw [hsqT]; ring
    have h2 : G ^ 2 * D ^ 2 * β / (T : ℝ) = (1 / Real.sqrt (T : ℝ)) * (G * D) := by
      simp only [β]; field_simp; rw [hsqT]
    have h3 : mN ^ 2 / β = (1 / Real.sqrt (T : ℝ)) * (mN ^ 2 * (G * D)) := by
      simp only [β]; field_simp
    have h4 : L ^ 2 / (2 * α) = (1 / Real.sqrt (T : ℝ)) * (L * D / 2) := by
      simp only [α]; field_simp
    have h5 : α * D ^ 2 / (2 * (T : ℝ)) = (1 / Real.sqrt (T : ℝ)) * (L * D / 2) := by
      simp only [α]; field_simp; rw [hsqT]
    have h6 : η * (D ^ 2 + 2 * δ) / 2 = (1 / Real.sqrt (T : ℝ)) * (L * S / 2) := by
      simp only [η]; rw [hsqrt_mul]; field_simp; rw [hsqS]
    have h7 : (L + G * mN) ^ 2 / (2 * (T : ℝ) * η) = (1 / Real.sqrt (T : ℝ)) *
        (L * S / 2 + mN * G * S + mN ^ 2 * (G ^ 2 / (2 * L) * S)) := by
      simp only [η]; rw [hsqrt_mul]; field_simp; rw [hsqT]; ring
    linarith
  have hinside_le : (Γ / (T : ℝ)) * (47 / β + 8 * G ^ 2 / ((T : ℝ) * η)) +
        36 * mN ^ 2 / β ^ 2 + 4 * G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2) ≤
      (1 / (T : ℝ)) * (pffcConstA0 L G D δ hN + pffcConstA1 L G D δ * mN +
        pffcConstA2 L G D δ * mN ^ 2) := by
    have hcoeff_eq : 47 / β + 8 * G ^ 2 / ((T : ℝ) * η) =
        (1 / Real.sqrt (T : ℝ)) * (47 * G * D + 8 * G ^ 2 * S / L) := by
      simp only [β, η]; rw [hsqrt_mul]; field_simp; rw [hsqT]; ring
    have hm1 := mul_le_mul_of_nonneg_right hΓ_over_T
      (by positivity : 0 ≤ 47 / β + 8 * G ^ 2 / ((T : ℝ) * η))
    rw [hcoeff_eq] at hm1
    have hprod_T : (1 / Real.sqrt (T : ℝ)) * (L * D + L * S + G * D + hN ^ 2 / (G * D) +
          mN * G * S + mN ^ 2 * (G * D + G ^ 2 / (2 * L) * S)) *
          ((1 / Real.sqrt (T : ℝ)) * (47 * G * D + 8 * G ^ 2 * S / L)) =
        (1 / (T : ℝ)) * ((L * D + L * S + G * D + hN ^ 2 / (G * D) +
          mN * G * S + mN ^ 2 * (G * D + G ^ 2 / (2 * L) * S)) *
          (47 * G * D + 8 * G ^ 2 * S / L)) := by
      have hsq : (1 / Real.sqrt (T : ℝ)) * (1 / Real.sqrt (T : ℝ)) = 1 / (T : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hTpos.le]
      calc _ = ((1 / Real.sqrt (T : ℝ)) * (1 / Real.sqrt (T : ℝ))) *
              ((L * D + L * S + G * D + hN ^ 2 / (G * D) +
                mN * G * S + mN ^ 2 * (G * D + G ^ 2 / (2 * L) * S)) *
              (47 * G * D + 8 * G ^ 2 * S / L)) := by ring
        _ = _ := by rw [hsq]
    have h36 : 36 * mN ^ 2 / β ^ 2 = (1 / (T : ℝ)) * (36 * G ^ 2 * D ^ 2 * mN ^ 2) := by
      simp only [β]; field_simp; rw [hsqT]
    have h4 : 4 * G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2) =
        (1 / (T : ℝ)) * (4 * G ^ 2 * (L + G * mN) ^ 2 * S ^ 2 / L ^ 2) := by
      simp only [η]; rw [hsqrt_mul]; field_simp; rw [hsqT]
    have hbig : (L * D + L * S + G * D + hN ^ 2 / (G * D) +
          mN * G * S + mN ^ 2 * (G * D + G ^ 2 / (2 * L) * S)) *
          (47 * G * D + 8 * G ^ 2 * S / L) +
        36 * G ^ 2 * D ^ 2 * mN ^ 2 + 4 * G ^ 2 * (L + G * mN) ^ 2 * S ^ 2 / L ^ 2 ≤
        pffcConstA0 L G D δ hN + pffcConstA1 L G D δ * mN + pffcConstA2 L G D δ * mN ^ 2 := by
      rw [pffcConstA0_def, pffcConstA1_def, pffcConstA2_def]
      have hmargin : 0 ≤ (47 / 2 : ℝ) * (G ^ 3 / L) * D * S * mN ^ 2 := by positivity
      have heq_main : (L * D + L * S + G * D + hN ^ 2 / (G * D) +
            mN * G * S + mN ^ 2 * (G * D + G ^ 2 / (2 * L) * S)) *
            (47 * G * D + 8 * G ^ 2 * S / L) +
          36 * G ^ 2 * D ^ 2 * mN ^ 2 + 4 * G ^ 2 * (L + G * mN) ^ 2 * S ^ 2 / L ^ 2 +
          (47 / 2 : ℝ) * (G ^ 3 / L) * D * S * mN ^ 2 =
          (47 * G * L * D ^ 2 + 47 * G * L * D * S + 47 * G ^ 2 * D ^ 2 + 12 * G ^ 2 * S ^ 2 +
            8 * G ^ 2 * D * S + 8 * (G ^ 3 / L) * D * S + hN ^ 2 * (47 + 8 * (G / L) * (S / D))) +
          (16 * (G ^ 3 / L) * S ^ 2 + 47 * G ^ 2 * D * S) * mN +
          (55 * (G ^ 3 / L) * D * S + 83 * G ^ 2 * D ^ 2 +
            8 * (G ^ 4 / L ^ 2) * S ^ 2) * mN ^ 2 := by
        field_simp; ring
      change _ ≤ (47 * G * L * D ^ 2 + 47 * G * L * D * S + 47 * G ^ 2 * D ^ 2 +
          12 * G ^ 2 * (D ^ 2 + 2 * δ) + 8 * G ^ 2 * D * S + 8 * (G ^ 3 / L) * D * S +
          hN ^ 2 * (47 + 8 * (G / L) * (S / D))) +
          (16 * (G ^ 3 / L) * (D ^ 2 + 2 * δ) + 47 * G ^ 2 * D * S) * mN +
          (55 * (G ^ 3 / L) * D * S + 83 * G ^ 2 * D ^ 2 +
            8 * (G ^ 4 / L ^ 2) * (D ^ 2 + 2 * δ)) * mN ^ 2
      rw [← hsqS]
      linarith
    have hmul_Tinv := mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ 1 / (T : ℝ))
    rw [mul_add, mul_add] at hmul_Tinv
    rw [hcoeff_eq]
    linarith only [hm1, hprod_T, h36, h4, hmul_Tinv]
  have hsqrt_final : Real.sqrt ((Γ / (T : ℝ)) * (47 / β + 8 * G ^ 2 / ((T : ℝ) * η)) +
        36 * mN ^ 2 / β ^ 2 + 4 * G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2)) ≤
      (1 / Real.sqrt (T : ℝ)) * Real.sqrt (pffcConstA0 L G D δ hN +
        pffcConstA1 L G D δ * mN + pffcConstA2 L G D δ * mN ^ 2) := by
    have hA_nn : 0 ≤ pffcConstA0 L G D δ hN + pffcConstA1 L G D δ * mN +
        pffcConstA2 L G D δ * mN ^ 2 := by
      rw [pffcConstA0_def, pffcConstA1_def, pffcConstA2_def]; positivity
    calc Real.sqrt ((Γ / (T : ℝ)) * (47 / β + 8 * G ^ 2 / ((T : ℝ) * η)) +
          36 * mN ^ 2 / β ^ 2 + 4 * G ^ 2 * (L + G * mN) ^ 2 / ((T : ℝ) ^ 2 * η ^ 2))
        ≤ Real.sqrt ((1 / (T : ℝ)) * (pffcConstA0 L G D δ hN +
            pffcConstA1 L G D δ * mN + pffcConstA2 L G D δ * mN ^ 2)) :=
          Real.sqrt_le_sqrt hinside_le
      _ = (1 / Real.sqrt (T : ℝ)) * Real.sqrt (pffcConstA0 L G D δ hN +
            pffcConstA1 L G D δ * mN + pffcConstA2 L G D δ * mN ^ 2) := by
          rw [Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv, ← one_div]
  exact le_trans hmain (le_trans hsimpl hsqrt_final)

end ConstraintViolation


end PFFCTrajectory

end Papers.arxiv_2311_11180
