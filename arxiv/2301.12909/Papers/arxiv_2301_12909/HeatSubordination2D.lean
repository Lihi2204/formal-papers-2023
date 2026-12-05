module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sana, Bankim C. Mandal,
   "Dirichlet-Neumann Waveform Relaxation Algorithm for Time Fractional Diffusion Equation in
   Heterogeneous Media", arXiv:2301.12909, https://arxiv.org/abs/2301.12909. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12909.Convergence1DWave
public import PaperLib.Analysis.LaplaceTransform.StretchedExpLaplace

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Dirichlet Sine Heat Semigroup, Efros Subordination, and Lemma `lemma_3` (`0 < ν ≤ 1 / 2`)

Formalizes the 2D Dirichlet sine-heat semigroup (`dirichletSineHeatKernel_mul_sin`,
`integral_dirichletSineHeatKernel_semigroup`), Efros subordination (`efros_stableSubDensity`,
`efros_stretchedExpGeomKernel`), the space-time subordinated heat operator `heatSubordOp`, and
Lemma `lemma_3` (`lemma_3_general`, `lemma_3`, `heatExpOp_le`) from Sana and Mandal
(`arXiv:2301.12909v1`), under standard Lean axioms.

## Source correspondence (`Proof_DNWR2D.tex`)
* `Proof_DNWR2D.tex:16-56`: `lemma_3_general`, `lemma_3`
* `Proof_DNWR2D.tex:78-81`: `heatExpOp_le`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2301_12909

/-! ### 1. Dirichlet Sine Heat Semigroup and Orthogonality -/

section SineSemigroup

lemma summable_exp_neg_mul_sq_succ {τ : ℝ} (hτ : 0 < τ) :
    Summable fun n : ℕ ↦ Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr hτ))).comp_injective (fun _ _ h ↦ by omega)).of_nonneg_of_le
    (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
  dsimp only [Function.comp_def]; rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

/-- Spatial symmetry of `dirichletSineHeatKernel` in its spatial arguments. -/
theorem dirichletSineHeatKernel_symm (τ y η : ℝ) :
    dirichletSineHeatKernel τ y η = dirichletSineHeatKernel τ η y := by
  rw [dirichletSineHeatKernel_def, dirichletSineHeatKernel_def,
    ← UnitAddTorus.periodicHeatKernel2Pi_neg τ (y - η), neg_sub, add_comm y η]

lemma continuous_dirichletSineHeatKernel {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    Continuous (dirichletSineHeatKernel τ y) := by
  have h_eq : dirichletSineHeatKernel τ y = fun z ↦
      (2 * π)⁻¹ * UnitAddTorus.torusHeatKernel 1 (τ / (4 * π ^ 2))
        (fun _ ↦ (((y - z) / (2 * π) : ℝ) : UnitAddCircle)) -
      (2 * π)⁻¹ * UnitAddTorus.torusHeatKernel 1 (τ / (4 * π ^ 2))
        (fun _ ↦ (((y + z) / (2 * π) : ℝ) : UnitAddCircle)) := by
    ext z; rw [dirichletSineHeatKernel_def,
      UnitAddTorus.periodicHeatKernel2Pi_eq_torusHeatKernel hτ,
      UnitAddTorus.periodicHeatKernel2Pi_eq_torusHeatKernel hτ]
  rw [h_eq]; refine Continuous.sub ?_ ?_ <;>
    exact continuous_const.mul ((UnitAddTorus.continuous_torusHeatKernel (by positivity)).comp
      (continuous_pi fun _ ↦ continuous_quotient_mk'.comp
        ((by fun_prop : Continuous fun z : ℝ ↦ _).div_const (2 * π))))

lemma abs_dirichletSineHeatKernel_le {τ : ℝ} (hτ : 0 < τ) (z η : ℝ) :
    |dirichletSineHeatKernel τ z η| ≤
      (2 / π) * ∑' k : ℕ, Real.exp (-τ * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  rw [dirichletSineHeatKernel_eq_tsum_sin hτ z η, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpt : ∀ k : ℕ, ‖Real.exp (-τ * ((k + 1 : ℕ) : ℝ) ^ 2) *
      Real.sin (((k + 1 : ℕ) : ℝ) * z) * Real.sin (((k + 1 : ℕ) : ℝ) * η)‖ ≤
      Real.exp (-τ * ((k + 1 : ℕ) : ℝ) ^ 2) := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-τ * ((k + 1 : ℕ) : ℝ) ^ 2) *
            |Real.sin (((k + 1 : ℕ) : ℝ) * z)| * |Real.sin (((k + 1 : ℕ) : ℝ) * η)|
        ≤ Real.exp (-τ * ((k + 1 : ℕ) : ℝ) ^ 2) * 1 * 1 := by
          gcongr <;> exact Real.abs_sin_le_one _
      _ = Real.exp (-τ * ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hs := ((summable_exp_neg_mul_sq_succ hτ).of_norm_bounded hpt).norm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hpt (summable_exp_neg_mul_sq_succ hτ))

private lemma intervalIntegral_cos_int_mul_pi (k : ℤ) :
    ∫ η in (0 : ℝ)..π, Real.cos ((k : ℝ) * η) = if k = 0 then π else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk]
    have hderiv : ∀ η ∈ uIcc (0 : ℝ) π,
        HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * η)) η :=
      fun η _ ↦ (((Real.hasDerivAt_sin ((k : ℝ) * η)).comp η (by
        simpa using (hasDerivAt_id η).const_mul (k : ℝ))).div_const (k : ℝ)).congr_deriv
        (by field_simp [Int.cast_ne_zero.mpr hk])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [Real.sin_int_mul_pi]

/-- $L^2(0, \pi)$ orthogonality of the Dirichlet sine eigenbasis `{sin ((n + 1) η)}`. -/
theorem integral_sin_mul_sin_Ioc (m n : ℕ) :
    ∫ η in Ioc 0 π, Real.sin (((m + 1 : ℕ) : ℝ) * η) * Real.sin (((n + 1 : ℕ) : ℝ) * η) =
      if m = n then π / 2 else 0 := by
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hid : (fun η : ℝ ↦
        Real.sin (((m + 1 : ℕ) : ℝ) * η) * Real.sin (((n + 1 : ℕ) : ℝ) * η)) =
      fun η : ℝ ↦ (1 / 2 : ℝ) *
        (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * η) - Real.cos (((m + n + 2 : ℤ) : ℤ) * η)) := by
    ext η
    have hm1 : (((m + 1 : ℕ) : ℝ) * η) - (((n + 1 : ℕ) : ℝ) * η) =
        (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * η := by push_cast; ring
    have hm2 : (((m + 1 : ℕ) : ℝ) * η) + (((n + 1 : ℕ) : ℝ) * η) =
        (((m + n + 2 : ℤ) : ℤ) : ℝ) * η := by push_cast; ring
    rw [← hm1, ← hm2, Real.cos_sub, Real.cos_add]; ring
  have hc : ∀ c : ℤ, IntervalIntegrable (fun η : ℝ ↦ Real.cos ((c : ℝ) * η)) volume 0 π :=
    fun _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hid, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hc _) (hc _),
    intervalIntegral_cos_int_mul_pi ((m : ℤ) - (n : ℤ)),
    intervalIntegral_cos_int_mul_pi ((m + n + 2 : ℤ)),
    ite_eq_right (by omega : ((m : ℤ) + (n : ℤ) + 2 : ℤ) ≠ 0), sub_zero]
  have hiff : ((m : ℤ) - (n : ℤ) = 0) ↔ m = n := by omega
  by_cases hmn : m = n
  · rw [ite_eq_left (hiff.mpr hmn), ite_eq_left hmn]; ring
  · rw [ite_eq_right (mt hiff.mp hmn), ite_eq_right hmn]; ring

private lemma tsum_lintegral_Ioc_pi_ne_top {f : ℕ → ℝ → ℝ} {B : ℕ → ℝ}
    (hB_nn : ∀ k, 0 ≤ B k) (hB_sum : Summable B) (hbd : ∀ k z, |f k z| ≤ B k) :
    (∑' k : ℕ, ∫⁻ z in Ioc 0 π, ‖f k z‖ₑ) ≠ ⊤ := by
  have hle : ∀ k : ℕ, (∫⁻ z in Ioc 0 π, ‖f k z‖ₑ) ≤ ENNReal.ofReal (π * B k) := fun k ↦ by
    refine (setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun z _ ↦ ?_)).trans_eq
      (by rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (hB_nn k), mul_comm π])
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hbd k z)
  have htop : (∑' k : ℕ, ENNReal.ofReal (π * B k)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg Real.pi_pos.le (hB_nn k))
      (hB_sum.mul_left π)]
    exact ENNReal.ofReal_lt_top
  exact ((tsum_le_tsum hle).trans_lt htop).ne

/-- Eigenfunction action of `dirichletSineHeatKernel` on the sine mode `sin ((n + 1) η)`. -/
theorem dirichletSineHeatKernel_mul_sin {τ : ℝ} (hτ : 0 < τ) (y : ℝ) (n : ℕ) :
    ∫ η in Ioc 0 π, dirichletSineHeatKernel τ y η * Real.sin (((n + 1 : ℕ) : ℝ) * η) =
      Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.sin (((n + 1 : ℕ) : ℝ) * y) := by
  let f : ℕ → ℝ → ℝ := fun m η ↦ Real.exp (-τ * ((m + 1 : ℕ) : ℝ) ^ 2) *
    Real.sin (((m + 1 : ℕ) : ℝ) * y) *
    (Real.sin (((m + 1 : ℕ) : ℝ) * η) * Real.sin (((n + 1 : ℕ) : ℝ) * η))
  have hf_sum : (∑' m : ℕ, ∫⁻ η in Ioc 0 π, ‖f m η‖ₑ) ≠ ⊤ :=
    tsum_lintegral_Ioc_pi_ne_top (fun _ ↦ (Real.exp_pos _).le) (summable_exp_neg_mul_sq_succ hτ)
      fun m η ↦ by
        dsimp [f]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc _ ≤ Real.exp (-τ * ((m + 1 : ℕ) : ℝ) ^ 2) * 1 * (1 * 1) := by
              gcongr <;> exact Real.abs_sin_le_one _
          _ = _ := by ring
  have hcongr : (fun η : ℝ ↦ dirichletSineHeatKernel τ y η * Real.sin (((n + 1 : ℕ) : ℝ) * η)) =
      fun η : ℝ ↦ (2 / π) * ∑' m : ℕ, f m η := by
    ext η; rw [dirichletSineHeatKernel_eq_tsum_sin hτ y η, mul_assoc, ← tsum_mul_right]
    congr 1; exact tsum_congr fun m ↦ by dsimp [f]; ring
  rw [hcongr, integral_const_mul, MeasureTheory.integral_tsum
    (fun m ↦ Continuous.aestronglyMeasurable (by dsimp [f]; fun_prop)) hf_sum]
  simp_rw [show ∀ m : ℕ, (∫ η in Ioc 0 π, f m η) = Real.exp (-τ * ((m + 1 : ℕ) : ℝ) ^ 2) *
      Real.sin (((m + 1 : ℕ) : ℝ) * y) * (if m = n then π / 2 else 0) from fun m ↦ by
    dsimp [f]; rw [integral_const_mul, integral_sin_mul_sin_Ioc m n]]
  rw [tsum_eq_single n (fun m hm ↦ by simp [hm]), ite_eq_left rfl]; field_simp [Real.pi_ne_zero]

/-- Chapman--Kolmogorov semigroup identity for `dirichletSineHeatKernel` on `(0, π)`. -/
theorem integral_dirichletSineHeatKernel_semigroup {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (y η : ℝ) :
    ∫ z in Ioc 0 π, dirichletSineHeatKernel τ₁ y z * dirichletSineHeatKernel τ₂ z η =
      dirichletSineHeatKernel (τ₁ + τ₂) y η := by
  let C₂ := (2 / π) * ∑' k : ℕ, Real.exp (-τ₂ * ((k + 1 : ℕ) : ℝ) ^ 2)
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (abs_dirichletSineHeatKernel_le hτ₂ 0 η)
  let f : ℕ → ℝ → ℝ := fun n z ↦ Real.exp (-τ₁ * ((n + 1 : ℕ) : ℝ) ^ 2) *
    Real.sin (((n + 1 : ℕ) : ℝ) * y) *
    (dirichletSineHeatKernel τ₂ η z * Real.sin (((n + 1 : ℕ) : ℝ) * z))
  have hf_sum : (∑' n : ℕ, ∫⁻ z in Ioc 0 π, ‖f n z‖ₑ) ≠ ⊤ :=
    tsum_lintegral_Ioc_pi_ne_top (fun _ ↦ mul_nonneg hC₂_nn (Real.exp_pos _).le)
      ((summable_exp_neg_mul_sq_succ hτ₁).mul_left C₂) fun n z ↦ by
        dsimp [f]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          dirichletSineHeatKernel_symm]
        calc _ ≤ Real.exp (-τ₁ * ((n + 1 : ℕ) : ℝ) ^ 2) * 1 * (C₂ * 1) := by
              gcongr <;>
                first | exact Real.abs_sin_le_one _ | exact abs_dirichletSineHeatKernel_le hτ₂ z η
          _ = _ := by ring
  have hcongr : (fun z : ℝ ↦ dirichletSineHeatKernel τ₁ y z * dirichletSineHeatKernel τ₂ z η) =
      fun z : ℝ ↦ (2 / π) * ∑' n : ℕ, f n z := by
    ext z; rw [dirichletSineHeatKernel_eq_tsum_sin hτ₁ y z, mul_assoc, ← tsum_mul_right]
    congr 1; exact tsum_congr fun n ↦ by dsimp [f]; rw [dirichletSineHeatKernel_symm τ₂ z η]; ring
  have hf_cont : ∀ n, Continuous (f n) := fun n ↦ by
    dsimp [f]
    exact continuous_const.mul ((continuous_dirichletSineHeatKernel hτ₂ η).mul (by fun_prop))
  rw [hcongr, integral_const_mul, MeasureTheory.integral_tsum
      (fun n ↦ (hf_cont n).aestronglyMeasurable) hf_sum,
    dirichletSineHeatKernel_eq_tsum_sin (add_pos hτ₁ hτ₂) y η]
  congr 1; refine tsum_congr fun n ↦ ?_; dsimp [f]
  rw [integral_const_mul, dirichletSineHeatKernel_mul_sin hτ₂ η n, neg_add, add_mul, Real.exp_add]
  ring

lemma measurable_dirichletSineHeatKernel_pos {lam : ℝ} (hlam : 0 < lam) :
    Measurable fun p : ℝ × ℝ × ℝ ↦
      if 0 < p.1 then dirichletSineHeatKernel (lam * p.1) p.2.1 p.2.2 else 0 := by
  let S : ℕ → ℝ × ℝ × ℝ → ℝ := fun N p ↦ if 0 < p.1 then (2 / π) * ∑ n ∈ Finset.range N,
    Real.exp (-(lam * p.1) * ((n + 1 : ℕ) : ℝ) ^ 2) *
      Real.sin (((n + 1 : ℕ) : ℝ) * p.2.1) * Real.sin (((n + 1 : ℕ) : ℝ) * p.2.2) else 0
  have hS_meas : ∀ N : ℕ, Measurable (S N) := fun N ↦
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ by fun_prop)) measurable_const
  refine measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  by_cases hp : 0 < p.1
  · simp only [S, hp, ↓reduceIte, dirichletSineHeatKernel_eq_tsum_sin (mul_pos hlam hp)]
    refine tendsto_const_nhds.mul ((summable_exp_neg_mul_sq_succ (mul_pos hlam hp)).of_norm_bounded
      fun n ↦ ?_).hasSum.tendsto_sum_nat
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(lam * p.1) * ((n + 1 : ℕ) : ℝ) ^ 2) *
            |Real.sin (((n + 1 : ℕ) : ℝ) * p.2.1)| * |Real.sin (((n + 1 : ℕ) : ℝ) * p.2.2)|
        ≤ Real.exp (-(lam * p.1) * ((n + 1 : ℕ) : ℝ) ^ 2) * 1 * 1 := by
          gcongr <;> exact Real.abs_sin_le_one _
      _ = Real.exp (-(lam * p.1) * ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
  · simp [S, hp]

end SineSemigroup

/-! ### 2. `stableSubDensity (4 * ν)` Integrability, Scaling, and Efros Subordination -/

section EfrosSubordination

lemma stretchedExpGeomKernel_unif_bound' {α l₁ l₂ σ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ τ : ℝ,
      ‖σ ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) τ‖ ≤ u n := by
  have hcos : 0 < Real.cos (Real.pi * (2 * α / 2) / 2) := by
    rw [show Real.pi * (2 * α / 2) / 2 = α * π / 2 by ring]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let C₀ : ℝ := Real.Gamma ((2 * α) / 2)⁻¹ /
    (Real.pi * (2 * α / 2) * (Real.cos (Real.pi * (2 * α / 2) / 2)) ^ (1 / α))
  have hC₀_nn : 0 ≤ C₀ := by
    have := Real.Gamma_pos_of_pos (inv_pos.mpr (by linarith : 0 < 2 * α / 2)); positivity
  let C : ℝ := C₀ * l₂ ^ (-1 / α)
  let u : ℕ → ℝ := fun n ↦ if n = 0 then C₀ * l₁ ^ (-1 / α) else C * ((n : ℝ) ^ (1 / α))⁻¹
  refine ⟨u, (summable_nat_add_iff 1).mp ((summable_nat_add_iff 1).mpr
    ((Real.summable_nat_rpow_inv.mpr (one_lt_one_div hα₀ hα₁)).mul_left C) |>.congr
      fun _ ↦ by simp [u]), fun n τ ↦ ?_⟩
  have hln : 0 < l₁ + (n : ℝ) * l₂ := by positivity
  have hsd := stableSubDensity_le (by linarith : 0 < 2 * α) (by linarith : 2 * α < 2) hln τ
  rw [stableSubScale_of_pos (by linarith) (by linarith) hln,
    show (2 : ℝ) / (2 * α) = 1 / α by field_simp [hα₀.ne'], Real.mul_rpow hln.le hcos.le] at hsd
  have hsd_le : stableSubDensity (2 * α) (l₁ + n * l₂) τ ≤ C₀ * (l₁ + n * l₂) ^ (-1 / α) := by
    refine hsd.trans_eq ?_; dsimp only [C₀]
    rw [show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg hln.le]; field_simp
  have hnorm : ‖σ ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) τ‖ ≤
      stableSubDensity (2 * α) (l₁ + n * l₂) τ := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (stableSubDensity_nonneg _ _ _)]
    exact mul_le_of_le_one_left (stableSubDensity_nonneg _ _ _) (pow_le_one₀ (abs_nonneg _) hσ)
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [u] using hnorm.trans hsd_le
  · have hpow_le := Real.rpow_le_rpow_of_nonpos
      (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hl₂)
      (show (n : ℝ) * l₂ ≤ l₁ + n * l₂ by linarith)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα₀.le : -1 / α ≤ 0)
    have hpow_eq : ((n : ℝ) * l₂) ^ (-1 / α) = l₂ ^ (-1 / α) * ((n : ℝ) ^ (1 / α))⁻¹ := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) hl₂.le, show -1 / α = -(1 / α) by ring,
        Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hl₂.le, mul_comm]
    simpa [u, hn, C, hpow_eq, mul_assoc] using
      (hnorm.trans hsd_le).trans (mul_le_mul_of_nonneg_left hpow_le hC₀_nn)

/-- Uniform global boundedness on `ℝ` of `stretchedExpGeomKernel α l₁ l₂ σ`. -/
theorem stretchedExpGeomKernel_bounded {α l₁ l₂ σ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) :
    ∃ M ≥ 0, ∀ τ : ℝ, |stretchedExpGeomKernel α l₁ l₂ σ τ| ≤ M := by
  obtain ⟨u, hu_sum, hu_bd⟩ := stretchedExpGeomKernel_unif_bound' hα₀ hα₁ hl₁ hl₂ hσ
  refine ⟨∑' n : ℕ, u n, tsum_nonneg fun n ↦ (norm_nonneg _).trans (hu_bd n 0), fun τ ↦ ?_⟩
  have hs := hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hu_bd n τ)
  rw [stretchedExpGeomKernel_def, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n ↦ hu_bd n τ) hu_sum)

private lemma abs_stretchedExpGeomKernel_le_one {α l₁ l₂ σ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (τ : ℝ) :
    |stretchedExpGeomKernel α l₁ l₂ σ τ| ≤ stretchedExpGeomKernel α l₁ l₂ 1 τ := by
  obtain ⟨u, hu_sum, hu_bd⟩ := stretchedExpGeomKernel_unif_bound' hα₀ hα₁ hl₁ hl₂ hσ
  obtain ⟨u₁, hu₁_sum, hu₁_bd⟩ :=
    stretchedExpGeomKernel_unif_bound' hα₀ hα₁ hl₁ hl₂ (σ := 1) (by norm_num)
  have hs := hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hu_bd n τ)
  have hs₁ : Summable fun n : ℕ ↦ (1 : ℝ) ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) τ :=
    hu₁_sum.of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg zero_le_one n) (stableSubDensity_nonneg _ _ _))
      (fun n ↦ by simpa [Real.norm_of_nonneg (stableSubDensity_nonneg _ _ _)] using hu₁_bd n τ)
  rw [stretchedExpGeomKernel_def, stretchedExpGeomKernel_def, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n ↦ ?_) hs₁)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (stableSubDensity_nonneg _ _ _),
    one_pow, one_mul]
  exact mul_le_of_le_one_left (stableSubDensity_nonneg _ _ _) (pow_le_one₀ (abs_nonneg _) hσ)

lemma stableSubDensity_bounded {α l : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hl : 0 < l) :
    ∃ M ≥ 0, ∀ τ : ℝ, |stableSubDensity α l τ| ≤ M := by
  refine ⟨Real.Gamma (α / 2)⁻¹ / (Real.pi * (α / 2) * stableSubScale α l), ?_, fun τ ↦ ?_⟩
  · have := Real.Gamma_pos_of_pos (inv_pos.mpr (half_pos hα₀))
    have := stableSubScale_pos hα₀ hα₂ hl; positivity
  · rw [abs_of_nonneg (stableSubDensity_nonneg α l τ)]; exact stableSubDensity_le hα₀ hα₂ hl τ

private lemma stableSubDensity_param_cov_eq {ν τ₁ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2)
    (hτ₁ : 0 < τ₁) (F : ℝ → ℝ) :
    (IntegrableOn (fun τ ↦ stableSubDensity (4 * ν) τ τ₁ * F τ) (Ioi 0) volume ↔
      IntegrableOn (fun y ↦ (2 * ν * τ₁ ^ (2 * ν - 1)) *
        (y ^ (-2 * ν) * stableSubDensity (4 * ν) 1 y * F (τ₁ ^ (2 * ν) * y ^ (-2 * ν))))
        (Ioi 0) volume) ∧
    ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * F τ = 2 * ν * τ₁ ^ (2 * ν - 1) *
      ∫ y in Ioi 0, y ^ (-2 * ν) * stableSubDensity (4 * ν) 1 y *
        F (τ₁ ^ (2 * ν) * y ^ (-2 * ν)) := by
  let φ : ℝ → ℝ := fun y ↦ τ₁ ^ (2 * ν) * y ^ (-2 * ν)
  let φ' : ℝ → ℝ := fun y ↦ τ₁ ^ (2 * ν) * (-2 * ν * y ^ (-2 * ν - 1))
  have h2ν : 0 < 2 * ν := by linarith
  have hφ_img : φ '' Ioi 0 = Ioi 0 := by
    ext τ; refine ⟨fun ⟨y, hy, hyτ⟩ ↦ hyτ ▸ mul_pos (by positivity) (Real.rpow_pos_of_pos hy _),
      fun hτ ↦ ⟨(τ / τ₁ ^ (2 * ν)) ^ (-1 / (2 * ν)),
        Real.rpow_pos_of_pos (div_pos hτ (by positivity)) _, ?_⟩⟩
    dsimp only [φ]; rw [← Real.rpow_mul (div_pos hτ (by positivity)).le,
      show (-1 / (2 * ν)) * (-2 * ν) = 1 by field_simp [h2ν.ne'], Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hτ₁ (2 * ν)).ne']
  have hφ_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' y) (Ioi 0) y := fun y hy ↦
    ((Real.hasDerivAt_rpow_const (p := -2 * ν) (Or.inl hy.ne')).const_mul _).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := fun y₁ hy₁ y₂ hy₂ h ↦ by
    have hc := congrArg (fun z ↦ z ^ (-1 / (2 * ν))) (mul_left_cancel₀ (by positivity) h)
    rwa [← Real.rpow_mul hy₁.le, ← Real.rpow_mul hy₂.le,
      show (-2 * ν) * (-1 / (2 * ν)) = 1 by field_simp [h2ν.ne'],
      Real.rpow_one, Real.rpow_one] at hc
  have hterm_eq : ∀ y ∈ Ioi (0 : ℝ),
      |φ' y| • (stableSubDensity (4 * ν) (φ y) τ₁ * F (φ y)) = (2 * ν * τ₁ ^ (2 * ν - 1)) *
        (y ^ (-2 * ν) * stableSubDensity (4 * ν) 1 y * F (τ₁ ^ (2 * ν) * y ^ (-2 * ν))) := by
    intro y hy
    have hscale := stableSubDensity_scale_eq (by linarith : 0 < 4 * ν) (by linarith : 4 * ν < 2)
      (mul_pos (Real.rpow_pos_of_pos hτ₁ (2 * ν)) (Real.rpow_pos_of_pos hy (-2 * ν))) hτ₁
    have hpow2 : (φ y) ^ (-2 / (4 * ν)) = y / τ₁ := by
      dsimp only [φ]
      rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hy _).le, ← Real.rpow_mul hτ₁.le,
        ← Real.rpow_mul hy.le, show (2 * ν) * (-2 / (4 * ν)) = -1 by field_simp [h2ν.ne']; norm_num,
        show (-2 * ν) * (-2 / (4 * ν)) = 1 by field_simp [h2ν.ne']; norm_num,
        Real.rpow_neg_one, Real.rpow_one, mul_comm, ← div_eq_mul_inv]
    have hpow1 : (φ y) ^ (2 / (4 * ν)) = τ₁ / y := by
      rw [show (2 / (4 * ν) : ℝ) = -(-2 / (4 * ν)) by ring,
        Real.rpow_neg (mul_pos (Real.rpow_pos_of_pos hτ₁ _) (Real.rpow_pos_of_pos hy _)).le,
        hpow2, inv_div]
    rw [hpow1, hpow2, div_div_eq_mul_div, mul_div_cancel_left₀ _ hτ₁.ne'] at hscale
    have habs : |φ' y| = 2 * ν * τ₁ ^ (2 * ν) * y ^ (-2 * ν - 1) := by
      rw [show φ' y = -(2 * ν * τ₁ ^ (2 * ν) * y ^ (-2 * ν - 1)) by dsimp [φ']; ring, abs_neg,
        abs_of_pos (mul_pos (mul_pos h2ν (by positivity)) (Real.rpow_pos_of_pos hy _))]
    have hτ_pow : τ₁ ^ (2 * ν) / τ₁ = τ₁ ^ (2 * ν - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hτ₁, sub_eq_add_neg]
    have hy_pow : y ^ (-2 * ν - 1) * y = y ^ (-2 * ν) := by
      conv_rhs => rw [show -2 * ν = (-2 * ν - 1) + 1 by ring]
      rw [Real.rpow_add hy, Real.rpow_one]
    rw [smul_eq_mul, hscale, habs]
    calc _ = 2 * ν * (τ₁ ^ (2 * ν) / τ₁) * (y ^ (-2 * ν - 1) * y) *
          stableSubDensity (4 * ν) 1 y * F (τ₁ ^ (2 * ν) * y ^ (-2 * ν)) := by ring
      _ = _ := by rw [hτ_pow, hy_pow]; ring
  have hint_iff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hφ_deriv hφ_inj (fun τ ↦ stableSubDensity (4 * ν) τ τ₁ * F τ)
  have hint_val := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hφ_deriv hφ_inj (fun τ ↦ stableSubDensity (4 * ν) τ τ₁ * F τ)
  rw [hφ_img] at hint_iff hint_val
  refine ⟨hint_iff.trans (integrableOn_congr_fun hterm_eq measurableSet_Ioi), ?_⟩
  rw [hint_val, setIntegral_congr_fun measurableSet_Ioi hterm_eq, integral_const_mul]

/-- Explicit parametric scaling constant for `∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁`. -/
def stableSubDensityParamConst (ν : ℝ) : ℝ :=
  2 * ν * ∫ y in Ioi 0, y ^ (-2 * ν) * stableSubDensity (4 * ν) 1 y

/-- Definitional unfolding of `stableSubDensityParamConst`. -/
theorem stableSubDensityParamConst_def (ν : ℝ) :
    stableSubDensityParamConst ν =
      2 * ν * ∫ y in Ioi 0, y ^ (-2 * ν) * stableSubDensity (4 * ν) 1 y := by rfl

/-- Nonnegativity of `stableSubDensityParamConst ν` for `0 < ν`. -/
theorem stableSubDensityParamConst_nonneg (ν : ℝ) (hν₀ : 0 < ν) :
    0 ≤ stableSubDensityParamConst ν :=
  mul_nonneg (by linarith) (setIntegral_nonneg measurableSet_Ioi fun y hy ↦
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hy).le _) (stableSubDensity_nonneg _ _ _))

/-- $L^1(0, \infty)$ parametric integrability and exact scaling formula for
`τ ↦ stableSubDensity (4 * ν) τ τ₁` when `0 < ν < 1 / 2` and `0 < τ₁`. -/
theorem integrableOn_stableSubDensity_param {ν τ₁ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2)
    (hτ₁ : 0 < τ₁) :
    IntegrableOn (fun τ ↦ stableSubDensity (4 * ν) τ τ₁) (Ioi 0) volume ∧
      ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ =
        stableSubDensityParamConst ν * τ₁ ^ (2 * ν - 1) := by
  have hc := stableSubDensity_param_cov_eq hν₀ hν₁ hτ₁ (fun _ ↦ 1)
  have hbase : IntegrableOn (fun y ↦ y ^ (-(2 * ν)) * stableSubDensity (4 * ν) 1 y)
      (Ioi 0) volume :=
    integrableOn_rpow_neg_mul_stableSubDensity (by linarith : 0 < 4 * ν)
      (by linarith : 4 * ν < 2) one_pos (by linarith : 0 < 2 * ν)
  have hcmul : IntegrableOn
      (fun y ↦ 2 * ν * τ₁ ^ (2 * ν - 1) * (y ^ (-(2 * ν)) * stableSubDensity (4 * ν) 1 y))
      (Ioi 0) volume := hbase.const_mul (2 * ν * τ₁ ^ (2 * ν - 1))
  have hi : IntegrableOn
      (fun y ↦ 2 * ν * τ₁ ^ (2 * ν - 1) * (y ^ (-2 * ν) * stableSubDensity (4 * ν) 1 y * 1))
      (Ioi 0) volume :=
    hcmul.congr_fun (fun y _ ↦ by dsimp only; rw [show -(2 * ν) = -2 * ν by ring, mul_one])
      measurableSet_Ioi
  refine ⟨by simpa only [mul_one] using hc.1.mpr hi, ?_⟩
  have heq := hc.2; simp only [mul_one] at heq; rw [heq, stableSubDensityParamConst_def]; ring

private lemma continuousOn_integral_stableSubDensity_param {ν M : ℝ} (hν₀ : 0 < ν)
    (hν₁ : ν < 1 / 2) {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_bd : ∀ τ : ℝ, |K τ| ≤ M) :
    ContinuousOn (fun τ₁ ↦ ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K τ) (Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun τ₁ hτ₁ ↦ (stableSubDensity_param_cov_eq hν₀ hν₁ hτ₁ K).2)
  refine ContinuousOn.mul (continuousOn_const.mul
    (continuousOn_id.rpow_const fun _ hτ₁ ↦ Or.inl (mem_Ioi.mp hτ₁).ne'))
    fun τ₀ hτ₀ ↦ ContinuousAt.continuousWithinAt ?_
  have hdom : Integrable (fun y ↦ M * (y ^ (-2 * ν) * stableSubDensity (4 * ν) 1 y))
      (volume.restrict (Ioi 0)) := by
    simpa only [neg_mul] using (integrableOn_rpow_neg_mul_stableSubDensity
      (by linarith : 0 < 4 * ν) (by linarith : 4 * ν < 2) one_pos
      (by linarith : 0 < 2 * ν)).const_mul M
  refine continuousAt_of_dominated
    (F := fun τ₁ y ↦ y ^ (-2 * ν) * stableSubDensity (4 * ν) 1 y *
      K (τ₁ ^ (2 * ν) * y ^ (-2 * ν)))
    (bound := fun y ↦ M * (y ^ (-2 * ν) * stableSubDensity (4 * ν) 1 y))
    (Eventually.of_forall fun τ₁ ↦ (((measurable_id.pow_const _).mul
      (measurable_stableSubDensity _ _)).mul (hK_cont.measurable.comp
        (measurable_const.mul (measurable_id.pow_const _)))).aestronglyMeasurable)
    (Eventually.of_forall fun τ₁ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ by
      have hy_nn := mul_nonneg (Real.rpow_pos_of_pos hy (-2 * ν)).le
        (stableSubDensity_nonneg (4 * ν) 1 y)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy_nn, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hK_bd _) hy_nn) hdom
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y _ ↦
      continuousAt_const.mul (hK_cont.continuousAt.comp
        ((continuousAt_id.rpow_const (Or.inl (mem_Ioi.mp hτ₀).ne')).mul continuousAt_const)))

lemma tonelli_laplace_stableSubDensity_param {ν s M : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2)
    (hs : 0 < s) {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_bd : ∀ τ ∈ Ioi (0 : ℝ), |K τ| ≤ M) :
    IntegrableOn (fun τ₁ ↦ Real.exp (-(s * τ₁)) *
        ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K τ) (Ioi 0) volume ∧
      ∫ τ₁ in Ioi 0, Real.exp (-(s * τ₁)) *
          ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K τ =
        ∫ τ in Ioi 0, Real.exp (-(s ^ (2 * ν) * τ)) * K τ := by
  have h4ν₀ : 0 < 4 * ν := by linarith
  have h4ν₂ : 4 * ν < 2 := by linarith
  let G₀ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(s * p.1)) * stableSubDensity (4 * ν) p.2 p.1
  have hG₀_meas : AEStronglyMeasurable G₀
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ((Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Real.exp (-(s * p.1)))).mul
      ((measurable_uncurry_stableSubDensity h4ν₀ h4ν₂).comp measurable_swap)).aestronglyMeasurable
  have hG₀_int : Integrable G₀
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hG₀_meas]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦
      (integrableOn_stableSubDensity (4 * ν) τ).mono'
        (((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(s * x))).mul
          (continuous_stableSubDensity _ _)).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ₁ hτ₁ ↦ by
          have hnn := stableSubDensity_nonneg (4 * ν) τ τ₁
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
          exact mul_le_of_le_one_left hnn (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg hs.le (mem_Ioi.mp hτ₁).le)))), ?_⟩
    exact ((integrableOn_exp_mul_Ioi (a := -(s ^ (2 * ν)))
      (neg_neg_iff_pos.mpr (Real.rpow_pos_of_pos hs _)) 0).congr_fun
      (fun τ _ ↦ by rw [neg_mul]) measurableSet_Ioi).congr_fun (fun τ hτ ↦ by
        rw [setIntegral_congr_fun measurableSet_Ioi fun τ₁ _ ↦ Real.norm_of_nonneg
            (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg (4 * ν) τ τ₁)),
          laplace_stableSubDensity h4ν₀ h4ν₂ hτ hs.le,
          show 4 * ν / 2 = 2 * ν by ring, mul_comm τ (s ^ (2 * ν))]) measurableSet_Ioi
  let G : ℝ × ℝ → ℝ := fun p ↦ G₀ p * K p.2
  have hG_int : Integrable G
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (hG₀_int.norm.const_mul M).mono'
      (hG₀_meas.mul (hK_meas.comp measurable_snd).aestronglyMeasurable) (by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hK_bd p.2 hp.2) (abs_nonneg _)).trans_eq (mul_comm _ M))
  have hleft_eq : (fun τ₁ : ℝ ↦ ∫ τ in Ioi (0 : ℝ), G (τ₁, τ)) =
      fun τ₁ ↦ Real.exp (-(s * τ₁)) * ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K τ := by
    ext τ₁; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by dsimp [G, G₀]; ring
  refine ⟨hleft_eq ▸ hG_int.integral_prod_left, ?_⟩
  rw [← hleft_eq, integral_integral_swap hG_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  have hpull : (∫ τ₁ in Ioi (0 : ℝ), G (τ₁, τ)) =
      K τ * ∫ τ₁ in Ioi (0 : ℝ), Real.exp (-(s * τ₁)) * stableSubDensity (4 * ν) τ τ₁ := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp [G, G₀]; ring
  rw [hpull, laplace_stableSubDensity h4ν₀ h4ν₂ hτ hs.le,
    show 4 * ν / 2 = 2 * ν by ring, mul_comm (K τ), mul_comm τ (s ^ (2 * ν))]

private lemma efros_eq_of_laplace {ν M τ₁ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2)
    (hτ₁ : 0 < τ₁) {K R : ℝ → ℝ} (hK_cont : Continuous K) (hK_bd : ∀ τ : ℝ, |K τ| ≤ M)
    (hR_cont : ContinuousOn R (Ioi 0))
    (hR_int : IntegrableOn (fun u ↦ Real.exp (-(1 * u)) * R u) (Ioi 0) volume)
    (hlap : ∀ s ≥ (1 : ℝ), ∫ τ in Ioi 0, Real.exp (-(s ^ (2 * ν) * τ)) * K τ =
      ∫ u in Ioi 0, Real.exp (-(s * u)) * R u) :
    ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K τ = R τ₁ :=
  eq_of_laplace_eq_of_continuousOn
    (continuousOn_integral_stableSubDensity_param hν₀ hν₁ hK_cont hK_bd) hR_cont
    (tonelli_laplace_stableSubDensity_param hν₀ hν₁ one_pos hK_cont.measurable
      (fun τ _ ↦ hK_bd τ)).1 hR_int (fun s hs ↦ by
      rw [(tonelli_laplace_stableSubDensity_param hν₀ hν₁ (lt_of_lt_of_le one_pos hs)
        hK_cont.measurable (fun τ _ ↦ hK_bd τ)).2, hlap s hs]) hτ₁

/-- **Efros subordination identity for `stableSubDensity`** (`0 < ν < 1 / 2`, `l, τ₁ > 0`). -/
theorem efros_stableSubDensity {ν l τ₁ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2)
    (hl : 0 < l) (hτ₁ : 0 < τ₁) :
    ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * stableSubDensity 1 l τ =
      stableSubDensity (2 * ν) l τ₁ := by
  obtain ⟨M, _, hM⟩ := stableSubDensity_bounded one_pos (by norm_num) hl
  refine efros_eq_of_laplace hν₀ hν₁ hτ₁ (continuous_stableSubDensity 1 l) hM
    (continuous_stableSubDensity (2 * ν) l).continuousOn ?_ fun s hs ↦ ?_
  · refine (integrableOn_stableSubDensity (2 * ν) l).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (measurable_stableSubDensity _ _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
        have hnn := stableSubDensity_nonneg (2 * ν) l u
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
        exact mul_le_of_le_one_left hnn
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg zero_le_one (mem_Ioi.mp hu).le))))
  · have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs
    rw [laplace_stableSubDensity one_pos (by norm_num) hl (Real.rpow_pos_of_pos hs_pos _).le,
      laplace_stableSubDensity (by linarith) (by linarith) hl hs_pos.le,
      ← Real.rpow_mul hs_pos.le, show 2 * ν * (1 / 2 : ℝ) = 2 * ν / 2 by ring]

/-- **Efros subordination identity for `stretchedExpGeomKernel`** (`0 < ν < 1 / 2`). -/
theorem efros_stretchedExpGeomKernel {ν l₁ l₂ σ τ₁ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (hτ₁ : 0 < τ₁) :
    ∫ τ in Ioi 0,
        stableSubDensity (4 * ν) τ τ₁ * stretchedExpGeomKernel (1 / 2) l₁ l₂ σ τ =
      stretchedExpGeomKernel ν l₁ l₂ σ τ₁ := by
  obtain ⟨M, _, hM⟩ :=
    stretchedExpGeomKernel_bounded (α := 1 / 2) (by norm_num) (by norm_num) hl₁ hl₂ hσ
  refine efros_eq_of_laplace hν₀ hν₁ hτ₁
    (continuous_stretchedExpGeomKernel (by norm_num) (by norm_num) hl₁ hl₂ hσ) hM
    (continuous_stretchedExpGeomKernel hν₀ (by linarith) hl₁ hl₂ hσ).continuousOn
    (integrableOn_exp_neg_mul_stretchedExpGeomKernel hν₀ (by linarith) hl₁ hl₂ hσ one_pos)
    fun s hs ↦ ?_
  have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs
  rw [laplace_stretchedExpGeomKernel (by norm_num) (by norm_num) hl₁ hl₂ hσ
      (Real.rpow_pos_of_pos hs_pos _),
    laplace_stretchedExpGeomKernel hν₀ (by linarith) hl₁ hl₂ hσ hs_pos,
    ← Real.rpow_mul hs_pos.le, show (2 * ν) * (1 / 2 : ℝ) = ν by ring]

end EfrosSubordination

/-! ### 3. Space-Time Subordinated Heat Operator, `lemma_3`, and Composition Laws -/

section HeatSubordOp

/-- Space-time subordinated Dirichlet heat operator `heatSubordOp ν lam K g t y` on `(0, π)`. -/
def heatSubordOp (ν lam : ℝ) (K : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  if ν = 1 / 2 then
    ∫ τ in Ioc 0 t, K τ * ∫ η in Ioc 0 π, dirichletSineHeatKernel (lam * τ) y η * g (t - τ) η
  else
    ∫ τ₁ in Ioc 0 t, ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K τ *
      ∫ η in Ioc 0 π, dirichletSineHeatKernel (lam * τ) y η * g (t - τ₁) η

theorem heatSubordOp_def (ν lam : ℝ) (K : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) :
    heatSubordOp ν lam K g t y = if ν = 1 / 2 then
      ∫ τ in Ioc 0 t, K τ * ∫ η in Ioc 0 π, dirichletSineHeatKernel (lam * τ) y η * g (t - τ) η
    else ∫ τ₁ in Ioc 0 t, ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K τ *
      ∫ η in Ioc 0 π, dirichletSineHeatKernel (lam * τ) y η * g (t - τ₁) η := by rfl

theorem heatSubordOp_half (lam : ℝ) (K : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) :
    heatSubordOp (1 / 2) lam K g t y =
      ∫ τ in Ioc 0 t, K τ * ∫ η in Ioc 0 π, dirichletSineHeatKernel (lam * τ) y η * g (t - τ) η :=
  by rw [heatSubordOp_def, ite_eq_left rfl]

theorem heatSubordOp_of_ne_half {ν : ℝ} (hν : ν ≠ 1 / 2) (lam : ℝ) (K : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (t y : ℝ) :
    heatSubordOp ν lam K g t y =
      ∫ τ₁ in Ioc 0 t, ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K τ *
        ∫ η in Ioc 0 π, dirichletSineHeatKernel (lam * τ) y η * g (t - τ₁) η := by
  rw [heatSubordOp_def, ite_eq_right hν]

/-- Space-time subordinated operator for `stretchedExpGeomKernel (1 / 2) l₁ l₂ σ`. -/
def heatGKernelOp (ν lam l₁ l₂ σ : ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  heatSubordOp ν lam (stretchedExpGeomKernel (1 / 2) l₁ l₂ σ) g t y

theorem heatGKernelOp_def (ν lam l₁ l₂ σ : ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) :
    heatGKernelOp ν lam l₁ l₂ σ g t y =
      heatSubordOp ν lam (stretchedExpGeomKernel (1 / 2) l₁ l₂ σ) g t y := by rfl

/-- Space-time subordinated exponential shift operator `heatExpOp`. -/
def heatExpOp (ν lam l : ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  heatSubordOp ν lam (stableSubDensity 1 l) g t y

theorem heatExpOp_def (ν lam l : ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) :
    heatExpOp ν lam l g t y = heatSubordOp ν lam (stableSubDensity 1 l) g t y := by rfl

/-- $(n + 1)$-st Fourier sine coefficient of `y ↦ g t y` on `(0, π)`. -/
def sineCoeff (g : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (2 / π) * ∫ y in Ioc 0 π, g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)

theorem sineCoeff_def (g : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    sineCoeff g n t = (2 / π) * ∫ y in Ioc 0 π, g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y) := by
  rfl

private lemma abs_setIntegral_le_integral_abs {f : ℝ → ℝ} {s : Set ℝ} :
    |∫ x in s, f x| ≤ ∫ x in s, |f x| := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict s) f

lemma exists_clampStrip {T : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))) :
    ∃ g' : ℝ → ℝ → ℝ, Measurable (Function.uncurry g') ∧
      Function.uncurry g =ᵐ[volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)] Function.uncurry g' ∧
      (∀ t y, |g' t y| ≤ linftyStripNorm T g) := by
  let m := hg.aestronglyMeasurable.mk (Function.uncurry g)
  let g' : ℝ → ℝ → ℝ := fun t y ↦
    if (t, y) ∈ Ioc 0 T ×ˢ Ioc 0 π ∧ |m (t, y)| ≤ linftyStripNorm T g then m (t, y) else 0
  have hm_meas := hg.aestronglyMeasurable.measurable_mk
  refine ⟨g', hm_meas.ite ((measurableSet_Ioc.prod measurableSet_Ioc).inter
    (measurableSet_le (continuous_abs.measurable.comp hm_meas) measurable_const))
    measurable_const, ?_, fun t y ↦ ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc),
      hg.aestronglyMeasurable.ae_eq_mk, ae_abs_le_linftyStripNorm hg] with p hp hpm hpbd
    change Function.uncurry g p =
      if p ∈ Ioc 0 T ×ˢ Ioc 0 π ∧ |m p| ≤ linftyStripNorm T g then m p else 0
    have hpbd' : |m p| ≤ linftyStripNorm T g := by dsimp only [m]; rw [← hpm]; exact hpbd
    rw [ite_eq_left ⟨hp, hpbd'⟩, hpm]
  · dsimp only [g']; split_ifs with h
    · exact h.2
    · simpa only [abs_zero] using linftyStripNorm_nonneg T g

/-- `heatSubordOp` is invariant on `(0, T] × ℝ` under a.e. modifications of `g`. -/
theorem heatSubordOp_congr_ae {T : ℝ} (ν lam : ℝ) (K : ℝ → ℝ) {g₁ g₂ : ℝ → ℝ → ℝ}
    (hae : Function.uncurry g₁ =ᵐ[volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)] Function.uncurry g₂)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (y : ℝ) :
    heatSubordOp ν lam K g₁ t y = heatSubordOp ν lam K g₂ t y := by
  have hae' : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      ∀ᵐ η ∂(volume.restrict (Ioc 0 π)), g₁ s η = g₂ s η := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hae; exact Measure.ae_ae_of_ae_prod hae
  have hshift : ∀ᵐ τ₁ ∂(volume.restrict (Ioc 0 t)),
      ∀ᵐ η ∂(volume.restrict (Ioc 0 π)), g₁ (t - τ₁) η = g₂ (t - τ₁) η := by
    rw [← Measure.restrict_congr_set (s := Ioo 0 t) (t := Ioc 0 t) Ioo_ae_eq_Ioc,
      ae_restrict_iff' measurableSet_Ioo]
    rw [ae_restrict_iff' measurableSet_Ioc] at hae'
    filter_upwards [(Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hae']
      with τ₁ hτ₁ hmem
    exact hτ₁ ⟨sub_pos.mpr hmem.2, (sub_lt_self t hmem.1).le.trans ht.2⟩
  by_cases hν : ν = 1 / 2
  · subst hν; rw [heatSubordOp_half, heatSubordOp_half]
    refine integral_congr_ae (hshift.mono fun _ hτ ↦ congrArg _
      (integral_congr_ae (hτ.mono fun _ h ↦ by dsimp only; rw [h])))
  · rw [heatSubordOp_of_ne_half hν, heatSubordOp_of_ne_half hν]
    refine integral_congr_ae (hshift.mono fun _ hτ₁ ↦
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
        congrArg _ (integral_congr_ae (hτ₁.mono fun _ h ↦ by dsimp only; rw [h])))

/-- Vanishing of `heatSubordOp ν lam K g t y` for `t ≤ 0`. -/
theorem heatSubordOp_of_nonpos (ν lam : ℝ) (K : ℝ → ℝ) (g : ℝ → ℝ → ℝ) {t : ℝ}
    (ht : t ≤ 0) (y : ℝ) : heatSubordOp ν lam K g t y = 0 := by
  rw [heatSubordOp_def, Ioc_eq_empty_of_le ht]; split_ifs <;> simp

/-- Spatial Dirichlet sine heat integral `∫ η in (0, π], G(lam * τ, y, η) g(s, η)` (`τ > 0`). -/
noncomputable def heatSpatial (lam : ℝ) (g : ℝ → ℝ → ℝ) (s y τ : ℝ) : ℝ :=
  if 0 < τ then ∫ η in Ioc 0 π, dirichletSineHeatKernel (lam * τ) y η * g s η else 0

theorem heatSpatial_def (lam : ℝ) (g : ℝ → ℝ → ℝ) (s y τ : ℝ) :
    heatSpatial lam g s y τ =
      if 0 < τ then ∫ η in Ioc 0 π, dirichletSineHeatKernel (lam * τ) y η * g s η else 0 := by
  rfl

lemma stronglyMeasurable_heatSpatial {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) :
    StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ heatSpatial lam g q.1.1 q.1.2 q.2) := by
  let F : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun p ↦
    (if 0 < p.1.2 then dirichletSineHeatKernel (lam * p.1.2) p.1.1.2 p.2 else 0) * g p.1.1.1 p.2
  have hF_meas : Measurable F :=
    ((measurable_dirichletSineHeatKernel_pos hlam).comp
      ((measurable_snd.comp measurable_fst).prodMk
        (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd))).mul
      (hg.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ heatSpatial lam g q.1.1 q.1.2 q.2) =
      fun q ↦ ∫ η in Ioc 0 π, F (q, η) := by
    ext q; by_cases hq : 0 < q.2 <;> simp [heatSpatial, F, hq]
  exact heq ▸ hF_meas.stronglyMeasurable.integral_prod_right'

lemma heatSubordOp_half_eq_hs (lam : ℝ) (K : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) :
    heatSubordOp (1 / 2) lam K g t y =
      ∫ τ in Ioc 0 t, K τ * heatSpatial lam g (t - τ) y τ := by
  rw [heatSubordOp_half]
  exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by rw [heatSpatial, ite_eq_left hτ.1]

lemma heatSubordOp_ne_half_eq_hs {ν : ℝ} (hν : ν ≠ 1 / 2) (lam : ℝ) (K : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (t y : ℝ) :
    heatSubordOp ν lam K g t y = ∫ τ₁ in Ioc 0 t, ∫ τ in Ioi 0,
      stableSubDensity (4 * ν) τ τ₁ * K τ * heatSpatial lam g (t - τ₁) y τ := by
  rw [heatSubordOp_of_ne_half hν]
  refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
    setIntegral_congr_fun measurableSet_Ioi fun _ (hτ : 0 < _) ↦ by rw [heatSpatial, ite_eq_left hτ]

lemma integrableOn_heatKernel_mul_slice {lam τ M : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    (s y : ℝ) {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_bd : ∀ η ∈ Ioc 0 π, |g s η| ≤ M) :
    IntegrableOn (fun η ↦ dirichletSineHeatKernel (lam * τ) y η * g s η) (Ioc 0 π) volume := by
  have hk : IntegrableOn (dirichletSineHeatKernel (lam * τ) y) (Ioc 0 π) volume :=
    ((continuous_dirichletSineHeatKernel (mul_pos hlam hτ) y).continuousOn.integrableOn_Icc
      (a := 0) (b := π) (μ := volume)).mono_set Ioc_subset_Icc_self
  refine (hk.norm.const_mul M).mono' (hk.aestronglyMeasurable.mul
      (hg_meas.comp ((measurable_const (a := s)).prodMk measurable_id)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun η hη ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hg_bd η hη) (abs_nonneg _)).trans_eq (mul_comm _ M))

lemma abs_heatSpatial_le {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (s : ℝ)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_bd : ∀ η ∈ Ioc 0 π, |g s η| ≤ M) (y τ : ℝ) : |heatSpatial lam g s y τ| ≤ M := by
  by_cases hτ : 0 < τ
  · rw [heatSpatial, ite_eq_left hτ]
    have hint := integrableOn_heatKernel_mul_slice hlam hτ s y hg_meas hg_bd
    have hk : IntegrableOn (dirichletSineHeatKernel (lam * τ) y) (Ioc 0 π) volume :=
      ((continuous_dirichletSineHeatKernel (mul_pos hlam hτ) y).continuousOn.integrableOn_Icc
        (a := 0) (b := π) (μ := volume)).mono_set Ioc_subset_Icc_self
    calc |∫ η in Ioc 0 π, dirichletSineHeatKernel (lam * τ) y η * g s η|
        ≤ ∫ η in Ioc 0 π, |dirichletSineHeatKernel (lam * τ) y η * g s η| :=
          abs_setIntegral_le_integral_abs
      _ ≤ ∫ η in Ioc 0 π, M * |dirichletSineHeatKernel (lam * τ) y η| :=
          setIntegral_mono_on hint.norm (hk.norm.const_mul M) measurableSet_Ioc fun η hη ↦ by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_left (hg_bd η hη) (abs_nonneg _)).trans_eq (mul_comm _ M)
      _ = M * ∫ η in Ioc 0 π, |dirichletSineHeatKernel (lam * τ) y η| := integral_const_mul _ _
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left
          (integral_abs_dirichletSineHeatKernel_Ioc_le_one (mul_pos hlam hτ) y) hM
      _ = M := mul_one M
  · simpa [heatSpatial, hτ] using hM

lemma integrableOn_rpow_sub_one_Ioc {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    IntegrableOn (fun x : ℝ ↦ x ^ (r - 1)) (Ioc 0 t) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))

lemma measurable_heatSubordOp {ν lam : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) {K : ℝ → ℝ} (hK_meas : Measurable K) {g : ℝ → ℝ → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (heatSubordOp ν lam K g)) := by
  have hsm_hs := stronglyMeasurable_heatSpatial hlam hg_meas
  have hG_set : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ Ioc 0 q.1.1} :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  by_cases hν : ν = 1 / 2
  · subst hν
    let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      if q.2 ∈ Ioc 0 q.1.1 then K q.2 * heatSpatial lam g (q.1.1 - q.2) q.1.2 q.2 else 0
    have hG_meas : Measurable G := Measurable.ite hG_set
      ((hK_meas.comp measurable_snd).mul (hsm_hs.measurable.comp
        ((((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd))) measurable_const
    have heq : Function.uncurry (heatSubordOp (1 / 2) lam K g) =
        fun p : ℝ × ℝ ↦ ∫ τ, G (p, τ) := by
      ext p; rw [Function.uncurry_apply_pair, heatSubordOp_half_eq_hs,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext τ; by_cases hτ : τ ∈ Ioc 0 p.1
      · rw [indicator_of_mem hτ]; dsimp only [G]; rw [ite_eq_left hτ]
      · rw [indicator_of_notMem hτ]; dsimp only [G]; rw [ite_eq_right hτ]
    exact heq ▸ hG_meas.stronglyMeasurable.integral_prod_right'.measurable
  · have h4ν₂ : 4 * ν < 2 := by linarith [lt_of_le_of_ne hν₁ hν]
    let G₀ : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun r ↦ if 0 < r.2 then
      stableSubDensity (4 * ν) r.2 r.1.2 * K r.2 * heatSpatial lam g (r.1.1.1 - r.1.2) r.1.1.2 r.2
      else 0
    have hG₀_meas : Measurable G₀ :=
      Measurable.ite (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd)
        ((((measurable_uncurry_stableSubDensity (by linarith) h4ν₂).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
            (hK_meas.comp measurable_snd)).mul (hsm_hs.measurable.comp
              ((((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
                (measurable_snd.comp measurable_fst)).prodMk
                  (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
                    measurable_snd))) measurable_const
    let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ if q.2 ∈ Ioc 0 q.1.1 then ∫ τ, G₀ (q, τ) else 0
    have hG_meas : Measurable G :=
      Measurable.ite hG_set hG₀_meas.stronglyMeasurable.integral_prod_right'.measurable
        measurable_const
    have heq : Function.uncurry (heatSubordOp ν lam K g) = fun p : ℝ × ℝ ↦ ∫ τ₁, G (p, τ₁) := by
      ext p; rw [Function.uncurry_apply_pair, heatSubordOp_ne_half_eq_hs hν,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext τ₁; by_cases hτ₁ : τ₁ ∈ Ioc 0 p.1
      · rw [indicator_of_mem hτ₁]; dsimp only [G]
        rw [ite_eq_left hτ₁, ← integral_indicator measurableSet_Ioi]; congr 1
      · rw [indicator_of_notMem hτ₁]; dsimp only [G]; rw [ite_eq_right hτ₁]
    exact heq ▸ hG_meas.stronglyMeasurable.integral_prod_right'.measurable

lemma heatSubord_half_integrable_and_le {lam t M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    {K K_pos : ℝ → ℝ} (hK_meas : Measurable K) (hKp_int : IntegrableOn K_pos (Ioc 0 t) volume)
    (hK_le : ∀ τ ∈ Ioc 0 t, |K τ| ≤ K_pos τ) {g' : ℝ → ℝ → ℝ}
    (hg'_meas : Measurable (Function.uncurry g')) (hg'_bd : ∀ s y, |g' s y| ≤ M) (y : ℝ) :
    IntegrableOn (fun τ ↦ K τ * heatSpatial lam g' (t - τ) y τ) (Ioc 0 t) volume ∧
      |∫ τ in Ioc 0 t, K τ * heatSpatial lam g' (t - τ) y τ| ≤ M * ∫ τ in Ioc 0 t, K_pos τ := by
  have hpt : ∀ τ ∈ Ioc 0 t, |K τ * heatSpatial lam g' (t - τ) y τ| ≤ M * K_pos τ := fun τ hτ ↦ by
    rw [abs_mul]
    exact (mul_le_mul (hK_le τ hτ) (abs_heatSpatial_le hlam hM (t - τ) hg'_meas
      (fun _ _ ↦ hg'_bd _ _) y τ) (abs_nonneg _) ((abs_nonneg _).trans (hK_le τ hτ))).trans_eq
      (mul_comm _ M)
  have hint : IntegrableOn (fun τ ↦ K τ * heatSpatial lam g' (t - τ) y τ) (Ioc 0 t) volume :=
    (hKp_int.norm.const_mul M).mono' (hK_meas.aestronglyMeasurable.mul
      ((stronglyMeasurable_heatSpatial hlam hg'_meas).measurable.comp ((((measurable_const (a := t)
        ).sub measurable_id).prodMk (measurable_const (a := y))).prodMk
          measurable_id)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg ((abs_nonneg _).trans (hK_le τ hτ))]
        exact hpt τ hτ)
  exact ⟨hint, abs_setIntegral_le_integral_abs.trans
    ((setIntegral_mono_on hint.norm (hKp_int.const_mul M) measurableSet_Ioc hpt).trans_eq
      (integral_const_mul _ _))⟩

lemma heatSubord_tau_integrable_and_le {ν lam τ₁ M M_pos : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2) (hlam : 0 < lam) (hτ₁ : 0 < τ₁) (hM : 0 ≤ M)
    {K K_pos : ℝ → ℝ} (hK_meas : Measurable K) (hKp_meas : Measurable K_pos)
    (hKp_bd : ∀ τ, 0 ≤ K_pos τ ∧ K_pos τ ≤ M_pos) (hK_le : ∀ τ ∈ Ioi (0 : ℝ), |K τ| ≤ K_pos τ)
    (s : ℝ) {g' : ℝ → ℝ → ℝ} (hg'_meas : Measurable (Function.uncurry g'))
    (hg'_bd : ∀ η ∈ Ioc 0 π, |g' s η| ≤ M) (y : ℝ) :
    IntegrableOn (fun τ ↦ stableSubDensity (4 * ν) τ τ₁ * K τ * heatSpatial lam g' s y τ)
        (Ioi 0) volume ∧
      |∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K τ * heatSpatial lam g' s y τ| ≤
        M * ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K_pos τ := by
  have hsd_meas : Measurable fun τ ↦ stableSubDensity (4 * ν) τ τ₁ :=
    (measurable_uncurry_stableSubDensity (by linarith) (by linarith)).comp
      (measurable_id.prodMk (measurable_const (a := τ₁)))
  have hint_Kp : IntegrableOn (fun τ ↦ stableSubDensity (4 * ν) τ τ₁ * K_pos τ) (Ioi 0) volume :=
    ((integrableOn_stableSubDensity_param hν₀ hν₁ hτ₁).1.const_mul M_pos).mono'
      (hsd_meas.mul hKp_meas).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ by
        have hsd := stableSubDensity_nonneg (4 * ν) τ τ₁
        rw [Real.norm_of_nonneg (mul_nonneg hsd (hKp_bd τ).1)]
        exact (mul_le_mul_of_nonneg_left (hKp_bd τ).2 hsd).trans_eq (mul_comm _ M_pos))
  have hpt : ∀ τ ∈ Ioi (0 : ℝ),
      |stableSubDensity (4 * ν) τ τ₁ * K τ * heatSpatial lam g' s y τ| ≤
        M * (stableSubDensity (4 * ν) τ τ₁ * K_pos τ) := fun τ hτ ↦ by
    have hsd := stableSubDensity_nonneg (4 * ν) τ τ₁
    rw [abs_mul, abs_mul, abs_of_nonneg hsd]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hK_le τ hτ) hsd)
      (abs_heatSpatial_le hlam hM s hg'_meas hg'_bd y τ) (abs_nonneg _)
      (mul_nonneg hsd (hKp_bd τ).1)).trans_eq (mul_comm _ M)
  have hint : IntegrableOn (fun τ ↦
      stableSubDensity (4 * ν) τ τ₁ * K τ * heatSpatial lam g' s y τ) (Ioi 0) volume :=
    (hint_Kp.const_mul M).mono' ((hsd_meas.mul hK_meas).mul
      ((stronglyMeasurable_heatSpatial hlam hg'_meas).measurable.comp
        ((measurable_const (a := (s, y))).prodMk measurable_id))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ by
        rw [Real.norm_eq_abs]; exact hpt τ hτ)
  exact ⟨hint, abs_setIntegral_le_integral_abs.trans
    ((setIntegral_mono_on hint.norm (hint_Kp.const_mul M) measurableSet_Ioi hpt).trans_eq
      (integral_const_mul _ _))⟩

lemma heatSubord_tau1_integrable {ν lam t M M_K : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2)
    (hlam : 0 < lam) (ht : 0 ≤ t) (hM : 0 ≤ M) (hMK : 0 ≤ M_K)
    {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_bd : ∀ τ ∈ Ioi (0 : ℝ), |K τ| ≤ M_K)
    {g' : ℝ → ℝ → ℝ} (hg'_meas : Measurable (Function.uncurry g'))
    (hg'_bd : ∀ s y, |g' s y| ≤ M) (y : ℝ) :
    IntegrableOn (fun τ₁ ↦ ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K τ *
      heatSpatial lam g' (t - τ₁) y τ) (Ioc 0 t) volume := by
  have hmeas_F : Measurable fun p : ℝ × ℝ ↦
      stableSubDensity (4 * ν) p.2 p.1 * K p.2 * heatSpatial lam g' (t - p.1) y p.2 :=
    (((measurable_uncurry_stableSubDensity (by linarith) (by linarith)).comp measurable_swap).mul
      (hK_meas.comp measurable_snd)).mul
      ((stronglyMeasurable_heatSpatial hlam hg'_meas).measurable.comp
        ((((measurable_const (a := t)).sub measurable_fst).prodMk
          (measurable_const (a := y))).prodMk measurable_snd))
  refine ((integrableOn_rpow_sub_one_Ioc (by linarith : 0 < 2 * ν) ht).const_mul
    (M * M_K * stableSubDensityParamConst ν)).mono'
    (hmeas_F.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ₁ hτ₁ ↦ ?_)
  have hle := (heatSubord_tau_integrable_and_le hν₀ hν₁ hlam hτ₁.1 hM hK_meas measurable_const
    (fun _ ↦ ⟨hMK, le_rfl⟩) hK_bd (t - τ₁) hg'_meas (fun η _ ↦ hg'_bd (t - τ₁) η) y).2
  rw [integral_mul_const, (integrableOn_stableSubDensity_param hν₀ hν₁ hτ₁.1).2] at hle
  rw [Real.norm_eq_abs]; exact hle.trans_eq (by ring)

private lemma heatSubordOp_memLp_and_bound {ν lam t B M_K M_pos : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (_ht : 0 < t) (hB : 0 ≤ B)
    {K K_pos : ℝ → ℝ} (hK_meas : Measurable K) (hK_bd : ∀ τ, |K τ| ≤ M_K)
    (hKp_meas : Measurable K_pos) (hKp_bd : ∀ τ, 0 ≤ K_pos τ ∧ K_pos τ ≤ M_pos)
    (hK_le : ∀ τ ∈ Ioi (0 : ℝ), |K τ| ≤ K_pos τ)
    (h_half : ν = 1 / 2 → ∫ τ in Ioc 0 t, K_pos τ ≤ B)
    (h_lt : ν < 1 / 2 → ∃ K_eff : ℝ → ℝ,
      (∀ τ₁ ∈ Ioc 0 t, ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * K_pos τ = K_eff τ₁) ∧
      IntegrableOn K_eff (Ioc 0 t) volume ∧ ∫ τ₁ in Ioc 0 t, K_eff τ₁ ≤ B)
    {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) ⊤ (volume.restrict (Ioc 0 t ×ˢ Ioc 0 π))) :
    MemLp (Function.uncurry (heatSubordOp ν lam K g)) ⊤
      (volume.restrict (Ioc 0 t ×ˢ Ioc 0 π)) ∧
    linftyStripNorm t (heatSubordOp ν lam K g) ≤ B * linftyStripNorm t g := by
  obtain ⟨g', hg'_meas, hg'_ae, hg'_bd⟩ := exists_clampStrip hg
  let M := linftyStripNorm t g
  have hM : 0 ≤ M := linftyStripNorm_nonneg t g
  have hMK : 0 ≤ M_K := (abs_nonneg _).trans (hK_bd 0)
  have hcongr :
      Function.uncurry (heatSubordOp ν lam K g) =ᵐ[volume.restrict (Ioc 0 t ×ˢ Ioc 0 π)]
        Function.uncurry (heatSubordOp ν lam K g') :=
    ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦
      heatSubordOp_congr_ae ν lam K hg'_ae hp.1 p.2
  have hpt : ∀ p ∈ Ioc 0 t ×ˢ Ioc 0 π, |heatSubordOp ν lam K g' p.1 p.2| ≤ B * M := by
    intro p hp; by_cases hν : ν = 1 / 2
    · have hν_eq := hν; subst hν; rw [heatSubordOp_half_eq_hs]
      have hKp_Ioc : IntegrableOn K_pos (Ioc 0 t) volume :=
        (integrableOn_const (C := M_pos) (hs := measure_Ioc_lt_top.ne)).mono'
          hKp_meas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ ↦ by
            rw [Real.norm_of_nonneg (hKp_bd τ).1]; exact (hKp_bd τ).2)
      calc |∫ τ in Ioc 0 p.1, K τ * heatSpatial lam g' (p.1 - τ) p.2 τ|
          ≤ M * ∫ τ in Ioc 0 p.1, K_pos τ := (heatSubord_half_integrable_and_le hlam hM hK_meas
            (hKp_Ioc.mono_set (Ioc_subset_Ioc_right hp.1.2)) (fun τ hτ ↦ hK_le τ hτ.1)
            hg'_meas hg'_bd p.2).2
        _ ≤ M * ∫ τ in Ioc 0 t, K_pos τ := mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hKp_Ioc (ae_of_all _ fun τ ↦ (hKp_bd τ).1)
              (Ioc_subset_Ioc_right hp.1.2).eventuallySubset) hM
        _ ≤ M * B := mul_le_mul_of_nonneg_left (h_half hν_eq) hM
        _ = B * M := mul_comm M B
    · have hν_lt : ν < 1 / 2 := lt_of_le_of_ne hν₁ hν
      obtain ⟨K_eff, hKeff_eq, hKeff_int, hKeff_le⟩ := h_lt hν_lt
      rw [heatSubordOp_ne_half_eq_hs hν]
      have hint_t := heatSubord_tau1_integrable hν₀ hν_lt hlam hp.1.1.le hM hMK hK_meas
        (fun τ _ ↦ hK_bd τ) hg'_meas hg'_bd p.2
      calc |∫ τ₁ in Ioc 0 p.1, ∫ τ in Ioi 0,
            stableSubDensity (4 * ν) τ τ₁ * K τ * heatSpatial lam g' (p.1 - τ₁) p.2 τ|
          ≤ ∫ τ₁ in Ioc 0 p.1, |∫ τ in Ioi 0,
              stableSubDensity (4 * ν) τ τ₁ * K τ * heatSpatial lam g' (p.1 - τ₁) p.2 τ| :=
            abs_setIntegral_le_integral_abs
        _ ≤ ∫ τ₁ in Ioc 0 p.1, M * K_eff τ₁ := setIntegral_mono_on hint_t.norm
            ((hKeff_int.mono_set (Ioc_subset_Ioc_right hp.1.2)).const_mul M) measurableSet_Ioc
            fun τ₁ hτ₁ ↦ by
              have hle := (heatSubord_tau_integrable_and_le hν₀ hν_lt hlam hτ₁.1 hM hK_meas
                hKp_meas hKp_bd hK_le (p.1 - τ₁) hg'_meas
                (fun η _ ↦ hg'_bd (p.1 - τ₁) η) p.2).2
              rwa [hKeff_eq τ₁ ⟨hτ₁.1, hτ₁.2.trans hp.1.2⟩] at hle
        _ ≤ ∫ τ₁ in Ioc 0 t, M * K_eff τ₁ := setIntegral_mono_set (hKeff_int.const_mul M)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun τ₁ hτ₁ ↦ mul_nonneg hM (by
              rw [← hKeff_eq τ₁ hτ₁]
              exact setIntegral_nonneg measurableSet_Ioi fun τ _ ↦
                mul_nonneg (stableSubDensity_nonneg _ _ _) (hKp_bd τ).1))
            (Ioc_subset_Ioc_right hp.1.2).eventuallySubset
        _ = (∫ τ₁ in Ioc 0 t, K_eff τ₁) * M := by rw [integral_const_mul, mul_comm]
        _ ≤ B * M := mul_le_mul_of_nonneg_right hKeff_le hM
  refine ⟨(memLp_top_of_bound
      (measurable_heatSubordOp hν₀ hν₁ hlam hK_meas hg'_meas).aestronglyMeasurable
      (B * M) (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ by
        rw [Real.norm_eq_abs, Function.uncurry_def]; exact hpt p hp)).ae_eq hcongr.symm,
    linftyStripNorm_le_of_ae_le (mul_nonneg hB hM)
      (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ by
        rw [heatSubordOp_congr_ae ν lam K hg'_ae hp.1 p.2]; exact hpt p hp)⟩

/-- $L^\infty$ strip invariance of `heatSubordOp` for bounded measurable kernels `K`. -/
theorem memLp_heatSubordOp {ν lam T M : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam)
    (hT : 0 < T) {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_bd : ∀ τ : ℝ, |K τ| ≤ M)
    {g : ℝ → ℝ → ℝ} (hg : MemLp (Function.uncurry g) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))) :
    MemLp (Function.uncurry (heatSubordOp ν lam K g)) ⊤
      (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hK_bd 0)
  by_cases hν : ν = 1 / 2
  · subst hν
    exact (heatSubordOp_memLp_and_bound (by norm_num) le_rfl hlam hT (mul_nonneg hM hT.le)
      hK_meas hK_bd measurable_const (fun _ ↦ ⟨hM, le_rfl⟩) (fun τ _ ↦ hK_bd τ) (fun _ ↦ by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_comm])
      (fun h ↦ absurd rfl h.ne) hg).1
  · have hν_lt : ν < 1 / 2 := lt_of_le_of_ne hν₁ hν
    let dom := fun τ₁ : ℝ ↦ M * stableSubDensityParamConst ν * τ₁ ^ (2 * ν - 1)
    have hdom_int := (integrableOn_rpow_sub_one_Ioc (by linarith : 0 < 2 * ν) hT.le).const_mul
      (M * stableSubDensityParamConst ν)
    have hB_nn : 0 ≤ ∫ τ₁ in Ioc 0 T, dom τ₁ := setIntegral_nonneg measurableSet_Ioc fun τ₁ hτ₁ ↦
      mul_nonneg (mul_nonneg hM (stableSubDensityParamConst_nonneg ν hν₀))
        (Real.rpow_nonneg hτ₁.1.le _)
    exact (heatSubordOp_memLp_and_bound hν₀ hν₁ hlam hT hB_nn hK_meas hK_bd measurable_const
      (fun _ ↦ ⟨hM, le_rfl⟩) (fun τ _ ↦ hK_bd τ) (fun h ↦ absurd h hν) (fun _ ↦ ⟨dom,
        fun τ₁ hτ₁ ↦ by
          rw [integral_mul_const, (integrableOn_stableSubDensity_param hν₀ hν_lt hτ₁.1).2]
          dsimp [dom]; ring,
        hdom_int, le_rfl⟩) hg).1

/-- Scalar homogeneity of `heatSubordOp` with respect to `g`. -/
theorem heatSubordOp_const_mul_g (ν lam : ℝ) (K : ℝ → ℝ) (c : ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) :
    heatSubordOp ν lam K (fun r z ↦ c * g r z) t y = c * heatSubordOp ν lam K g t y := by
  have hinner : ∀ τ s, (∫ η in Ioc 0 π, dirichletSineHeatKernel (lam * τ) y η * (c * g s η)) =
      c * ∫ η in Ioc 0 π, dirichletSineHeatKernel (lam * τ) y η * g s η := fun τ s ↦ by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  by_cases hν : ν = 1 / 2
  · subst hν; rw [heatSubordOp_half, heatSubordOp_half, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by rw [hinner]; ring
  · rw [heatSubordOp_of_ne_half hν, heatSubordOp_of_ne_half hν, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ₁ _ ↦ ?_; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by rw [hinner]; ring

/-- Additivity of `heatSubordOp` in `g` on `(0, T] × ℝ` for bounded measurable `K`. -/
theorem heatSubordOp_add_g {ν lam T M_K : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_bd : ∀ τ : ℝ, |K τ| ≤ M_K)
    {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : MemLp (Function.uncurry g₁) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    (hg₂ : MemLp (Function.uncurry g₂) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (y : ℝ) :
    heatSubordOp ν lam K (fun r z ↦ g₁ r z + g₂ r z) t y =
      heatSubordOp ν lam K g₁ t y + heatSubordOp ν lam K g₂ t y := by
  obtain ⟨g₁', hg₁'_meas, hg₁'_ae, hg₁'_bd⟩ := exists_clampStrip hg₁
  obtain ⟨g₂', hg₂'_meas, hg₂'_ae, hg₂'_bd⟩ := exists_clampStrip hg₂
  have hM₁ := linftyStripNorm_nonneg T g₁; have hM₂ := linftyStripNorm_nonneg T g₂
  have hM_K : 0 ≤ M_K := (abs_nonneg _).trans (hK_bd 0)
  have hadd_ae : Function.uncurry (fun r z ↦ g₁ r z + g₂ r z) =ᵐ[
      volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)] Function.uncurry (fun r z ↦ g₁' r z + g₂' r z) :=
    hg₁'_ae.mp (hg₂'_ae.mono fun p h2 h1 ↦ by
      change g₁ p.1 p.2 + g₂ p.1 p.2 = g₁' p.1 p.2 + g₂' p.1 p.2
      rw [show g₁ p.1 p.2 = g₁' p.1 p.2 from h1, show g₂ p.1 p.2 = g₂' p.1 p.2 from h2])
  rw [heatSubordOp_congr_ae ν lam K hadd_ae ht y,
    heatSubordOp_congr_ae ν lam K hg₁'_ae ht y, heatSubordOp_congr_ae ν lam K hg₂'_ae ht y]
  have hhs_add : ∀ τ > 0, ∀ r, heatSpatial lam (fun x z ↦ g₁' x z + g₂' x z) r y τ =
      heatSpatial lam g₁' r y τ + heatSpatial lam g₂' r y τ := fun τ hτ r ↦ by
    simp only [heatSpatial, ite_eq_left hτ]
    rw [← integral_add
      (integrableOn_heatKernel_mul_slice hlam hτ r y hg₁'_meas (fun η _ ↦ hg₁'_bd r η))
      (integrableOn_heatKernel_mul_slice hlam hτ r y hg₂'_meas (fun η _ ↦ hg₂'_bd r η))]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  by_cases hν : ν = 1 / 2
  · subst hν; rw [heatSubordOp_half_eq_hs, heatSubordOp_half_eq_hs, heatSubordOp_half_eq_hs,
      ← integral_add
        (heatSubord_half_integrable_and_le hlam hM₁ hK_meas (integrableOn_const (C := M_K)
          (hs := measure_Ioc_lt_top.ne)) (fun τ _ ↦ hK_bd τ) hg₁'_meas hg₁'_bd y).1
        (heatSubord_half_integrable_and_le hlam hM₂ hK_meas (integrableOn_const (C := M_K)
          (hs := measure_Ioc_lt_top.ne)) (fun τ _ ↦ hK_bd τ) hg₂'_meas hg₂'_bd y).1]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by rw [hhs_add τ hτ.1, mul_add]
  · have hν_lt : ν < 1 / 2 := lt_of_le_of_ne hν₁ hν
    rw [heatSubordOp_ne_half_eq_hs hν, heatSubordOp_ne_half_eq_hs hν,
      heatSubordOp_ne_half_eq_hs hν, ← integral_add
        (heatSubord_tau1_integrable hν₀ hν_lt hlam ht.1.le hM₁ hM_K hK_meas (fun τ _ ↦ hK_bd τ)
          hg₁'_meas hg₁'_bd y)
        (heatSubord_tau1_integrable hν₀ hν_lt hlam ht.1.le hM₂ hM_K hK_meas (fun τ _ ↦ hK_bd τ)
          hg₂'_meas hg₂'_bd y)]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ₁ hτ₁ ↦ ?_
    rw [← integral_add
      (heatSubord_tau_integrable_and_le hν₀ hν_lt hlam hτ₁.1 hM₁ hK_meas measurable_const
        (fun _ ↦ ⟨hM_K, le_rfl⟩) (fun τ _ ↦ hK_bd τ) (t - τ₁) hg₁'_meas
        (fun η _ ↦ hg₁'_bd _ η) y).1
      (heatSubord_tau_integrable_and_le hν₀ hν_lt hlam hτ₁.1 hM₂ hK_meas measurable_const
        (fun _ ↦ ⟨hM_K, le_rfl⟩) (fun τ _ ↦ hK_bd τ) (t - τ₁) hg₂'_meas
        (fun η _ ↦ hg₂'_bd _ η) y).1]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by rw [hhs_add τ hτ, mul_add]

/-- Subtractivity of `heatSubordOp` in `g` on `(0, T] × ℝ` for bounded measurable `K`. -/
theorem heatSubordOp_sub_g {ν lam T M_K : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_bd : ∀ τ : ℝ, |K τ| ≤ M_K)
    {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : MemLp (Function.uncurry g₁) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    (hg₂ : MemLp (Function.uncurry g₂) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (y : ℝ) :
    heatSubordOp ν lam K (fun r z ↦ g₁ r z - g₂ r z) t y =
      heatSubordOp ν lam K g₁ t y - heatSubordOp ν lam K g₂ t y := by
  have heq : (fun r z ↦ g₁ r z - g₂ r z) = fun r z ↦ g₁ r z + (-1 : ℝ) * g₂ r z :=
    funext₂ fun _ _ ↦ by ring
  have hg₂_neg : MemLp (Function.uncurry fun r z ↦ (-1 : ℝ) * g₂ r z) ⊤
      (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) := hg₂.const_smul (-1 : ℝ)
  rw [heq, heatSubordOp_add_g hν₀ hν₁ hlam hK_meas hK_bd hg₁ hg₂_neg ht y,
    heatSubordOp_const_mul_g]; ring

/-- Finite-sum linearity of `heatSubordOp` in `g` on `(0, T] × ℝ` for bounded measurable `K`. -/
theorem heatSubordOp_sum_g {ι : Type*} (s : Finset ι) {ν lam T M_K : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam)
    {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_bd : ∀ τ : ℝ, |K τ| ≤ M_K) {F : ι → ℝ → ℝ → ℝ}
    (hF : ∀ j ∈ s, MemLp (Function.uncurry (F j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (y : ℝ) :
    heatSubordOp ν lam K (fun r z ↦ ∑ j ∈ s, F j r z) t y =
      ∑ j ∈ s, heatSubordOp ν lam K (F j) t y := by
  classical
  have hsum_mem : ∀ S : Finset ι,
      (∀ j ∈ S, MemLp (Function.uncurry (F j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))) →
      MemLp (Function.uncurry (fun r z ↦ ∑ j ∈ S, F j r z)) ⊤
        (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) := fun S hS ↦ by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact MemLp.zero
    | insert b S' hb ih' =>
      rw [show Function.uncurry (fun r z ↦ ∑ j ∈ insert b S', F j r z) =
        Function.uncurry (F b) + Function.uncurry (fun r z ↦ ∑ j ∈ S', F j r z) from
          funext fun ⟨r, z⟩ ↦ Finset.sum_insert hb]
      exact (hS b (Finset.mem_insert_self b S')).add
        (ih' fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp [heatSubordOp_def]
  | insert a s ha ih =>
    have hs_mem := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    rw [show (fun r z ↦ ∑ j ∈ insert a s, F j r z) = fun r z ↦ F a r z + ∑ j ∈ s, F j r z from
        funext₂ fun _ _ ↦ Finset.sum_insert ha,
      heatSubordOp_add_g hν₀ hν₁ hlam hK_meas hK_bd (hF a (Finset.mem_insert_self a s))
        (hsum_mem s hs_mem) ht y, Finset.sum_insert ha, ih hs_mem]

lemma exp_tail_rewrite (α l t : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) (hl : 0 ≤ l)
    (ht : 0 < t) :
    -(1 - α) * (α / t) ^ (α / (1 - α)) * l ^ (1 / (1 - α)) =
      -(fracLambda α * (l / t ^ α) ^ (1 / (1 - α))) := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  rw [fracLambda_def, Real.div_rpow hα₀.le ht.le,
    Real.div_rpow hl (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
    show α * (1 / (1 - α)) = α / (1 - α) by ring]
  ring

/-- Generalized Lemma `\ref{lemma_3}` (`Proof_DNWR2D.tex:16-25`) for arbitrary `|σ| ≤ 1`. -/
theorem lemma_3_general {α lam l₁ l₂ σ t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2)
    (hlam : 0 < lam) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (ht : 0 < t)
    {g : ℝ → ℝ → ℝ} (hg : MemLp (Function.uncurry g) ⊤ (volume.restrict (Ioc 0 t ×ˢ Ioc 0 π))) :
    linftyStripNorm t (heatGKernelOp α lam l₁ l₂ σ g) ≤
      (1 + fracLT α t / l₂) *
        Real.exp (-fracLambda α * (l₁ / t ^ α) ^ (1 / (1 - α))) * linftyStripNorm t g := by
  obtain ⟨M, _, hM⟩ :=
    stretchedExpGeomKernel_bounded (α := 1 / 2) (by norm_num) (by norm_num) hl₁ hl₂ hσ
  obtain ⟨Mp, _, hMp⟩ :=
    stretchedExpGeomKernel_bounded (α := 1 / 2) (by norm_num) (by norm_num) hl₁ hl₂
      (σ := 1) (by norm_num)
  have hKc := continuous_stretchedExpGeomKernel (α := 1 / 2) (by norm_num) (by norm_num) hl₁ hl₂ hσ
  have hKpc := continuous_stretchedExpGeomKernel (α := 1 / 2) (by norm_num) (by norm_num)
    hl₁ hl₂ (σ := 1) (by norm_num)
  have hB_nn : 0 ≤ (1 + fracLT α t / l₂) *
      Real.exp (-fracLambda α * (l₁ / t ^ α) ^ (1 / (1 - α))) :=
    mul_nonneg (add_nonneg zero_le_one (div_nonneg (fracLT_nonneg hα₀ (by linarith) ht.le) hl₂.le))
      (Real.exp_pos _).le
  rw [show heatGKernelOp α lam l₁ l₂ σ g =
    heatSubordOp α lam (stretchedExpGeomKernel (1 / 2) l₁ l₂ σ) g from rfl]
  refine (heatSubordOp_memLp_and_bound hα₀ hα₁ hlam ht hB_nn hKc.measurable hM hKpc.measurable
    (fun τ ↦ ⟨stretchedExpGeomKernel_nonneg zero_le_one, (le_abs_self _).trans (hMp τ)⟩)
    (fun τ _ ↦ abs_stretchedExpGeomKernel_le_one (by norm_num) (by norm_num) hl₁ hl₂ hσ τ)
    (fun hhalf ↦ ?_) (fun hlt ↦ ?_) hg).2
  · subst hhalf
    have hbd := (estimate_1_signed (α := 1 / 2) (by norm_num) (by norm_num) hl₁ hl₂
      (σ := 1) (by norm_num) ht).2.2.2
    simpa only [abs_of_nonneg (stretchedExpGeomKernel_nonneg zero_le_one), neg_mul] using hbd
  · refine ⟨stretchedExpGeomKernel α l₁ l₂ 1,
      fun τ₁ hτ₁ ↦ efros_stretchedExpGeomKernel hα₀ hlt hl₁ hl₂ (σ := 1) (by norm_num) hτ₁.1,
      integrableOn_stretchedExpGeomKernel_Ioc hα₀ (by linarith) hl₁ hl₂ (by norm_num), ?_⟩
    have hbd := (estimate_1_signed hα₀ (by linarith) hl₁ hl₂ (σ := 1) (by norm_num) ht).2.2.2
    simpa only [abs_of_nonneg (stretchedExpGeomKernel_nonneg zero_le_one), neg_mul] using hbd

/-- **Lemma `lemma_3`** (`Proof_DNWR2D.tex:16-25`, `σ = -1`, `l₁ < l₂`). -/
theorem lemma_3 {α lam l₁ l₂ t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2)
    (hlam : 0 < lam) (hl₁ : 0 < l₁) (hl₁₂ : l₁ < l₂) (ht : 0 < t) {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) ⊤ (volume.restrict (Ioc 0 t ×ˢ Ioc 0 π))) :
    linftyStripNorm t (heatGKernelOp α lam l₁ l₂ (-1) g) ≤
      (1 + fracLT α t / l₂) *
        Real.exp (-fracLambda α * (l₁ / t ^ α) ^ (1 / (1 - α))) * linftyStripNorm t g :=
  lemma_3_general hα₀ hα₁ hlam hl₁ (hl₁.trans hl₁₂) (by norm_num) ht hg

/-- Strip $L^\infty$ contraction bound for `heatExpOp α lam l g` (`Proof_DNWR2D.tex:78-81`). -/
theorem heatExpOp_le {α lam l t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2)
    (hlam : 0 < lam) (hl : 0 < l) (ht : 0 < t) {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) ⊤ (volume.restrict (Ioc 0 t ×ˢ Ioc 0 π))) :
    linftyStripNorm t (heatExpOp α lam l g) ≤
      Real.exp (-fracLambda α * (l / t ^ α) ^ (1 / (1 - α))) * linftyStripNorm t g := by
  obtain ⟨M, _, hM⟩ := stableSubDensity_bounded one_pos (by norm_num) hl
  rw [show heatExpOp α lam l g = heatSubordOp α lam (stableSubDensity 1 l) g from rfl]
  refine (heatSubordOp_memLp_and_bound hα₀ hα₁ hlam ht (Real.exp_pos _).le
    (measurable_stableSubDensity 1 l) hM (measurable_stableSubDensity 1 l)
    (fun τ ↦ ⟨stableSubDensity_nonneg _ _ _, (le_abs_self _).trans (hM τ)⟩)
    (fun τ _ ↦ (abs_of_nonneg (stableSubDensity_nonneg 1 l τ)).le) (fun hhalf ↦ ?_)
    (fun hlt ↦ ?_) hg).2
  · subst hhalf
    have hbd := integral_stableSubDensity_Ioc_le_exp (α := 1 / 2) (by norm_num) (by norm_num) hl ht
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      exp_tail_rewrite (1 / 2) l t (by norm_num) (by norm_num) hl.le ht] at hbd
    simpa only [neg_mul] using hbd
  · refine ⟨stableSubDensity (2 * α) l,
      fun τ₁ hτ₁ ↦ efros_stableSubDensity hα₀ hlt hl hτ₁.1,
      (integrableOn_stableSubDensity (2 * α) l).mono_set Ioc_subset_Ioi_self, ?_⟩
    have hbd := integral_stableSubDensity_Ioc_le_exp hα₀ (by linarith) hl ht
    rw [exp_tail_rewrite α l t hα₀ (by linarith) hl.le ht] at hbd
    simpa only [neg_mul] using hbd

end HeatSubordOp

end Papers.arxiv_2301_12909

end
