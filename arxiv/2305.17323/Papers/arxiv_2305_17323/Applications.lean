/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Danlin Li, "Some
   primal-dual theory for subgradient methods for strongly convex optimization",
   arXiv:2305.17323, https://arxiv.org/abs/2305.17323, DOI:
   https://doi.org/10.1007/s10107-025-02201-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17323.Convergence

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Papers.arxiv_2305_17323.ExpBound

/-!
# Rate Specializations, Step-Weight Optimization, and Tikhonov Perturbation

Formalizes Section 3.1 Remarks 3–4 and 6–8 (`super-results.tex:330–405`) and the classic
subgradient primal–dual bound `(eq:easy-bound)` (`super-intro.tex:49–54`) of Grimmer–Li (*Some
Primal-Dual Theory for Subgradient Methods for Strongly Convex Optimization*, `arXiv:2305.17323`):

1. **Classic subgradient `(eq:easy-bound)` and `O(1/T)` linear-weight convergence
   (`super-intro.tex:49–54`, `super-results.tex:330–340`, Remark 3)**:
   `primalDual_rate_classic_subgrad`, `primalDual_rate_classic_subgrad_linear`,
   `primalDual_rate_linear_unconstrained`, `primalDual_rate_linear_unconstrained_det`,
   `primalDual_rate_linear_unconstrained_det_zero_reg`,
   `primalDual_rate_linear_deterministic_of_slater`.
2. **Linear convergence of smooth proximal gradient descent (`super-results.tex:342–346`,
   Remark 4)**: `hasSubgradQuadGrowthAt_of_hasLipschitzGrad_proximal`,
   `primalDual_rate_smooth_geometric`.
3. **One-step optimal dual weight (`super-results.tex:355–359`, Remark 6, `(eq:optimal-lambda)`)**:
   `optimalNextWeight`, `oneStepRateBound`, `oneStepRateBound_sub_optimal_eq`,
   `isMinOn_oneStepRateBound_optimalNextWeight`, `hasDerivAt_oneStepRateBound_optimalNextWeight`,
   `sum_mul_alpha_div_totalDualWeight_succ_eq_oneStepRateBound`,
   `optimalNextWeight_seq_eq_and_isMin`.
4. **Computable early-divergence bound (`super-results.tex:384–396`, Remark 7, `(eq:checkable)`)**:
   `switchGap_le_norm_subgrad_sq_div_two_mul`, `checkable_primalDual_rate`.
5. **Tikhonov quadratic perturbation (`super-results.tex:399–405`, Remark 8)**:
   `tikhonovPerturb`, `strongConvexOn_tikhonovPerturb`, `tikhonovPerturb_min_le`,
   `suboptimality_le_of_tikhonovPerturb`, `suboptimality_le_mul_eps_of_tikhonovPerturb`,
   `hasSubgradQuadGrowthAt_tikhonovPerturb`, `blowupConst_tikhonovPerturb_eq_sum`,
   `primalDual_rate_tikhonovPerturb_linear`.

## Source correspondence
* `super-intro.tex`: `(eq:easy-bound)` (`49–54`).
* `super-results.tex`: Section 3.1, Remarks 3, 4, 6, 7, 8
  (`330–405`).

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17323

open Optimization

private lemma convex_epigraph_zero {H : Type*} [AddCommMonoid H] [Module ℝ H] :
    Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

private lemma tendsto_slope_comp_add_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {grad x d : H} (hf : HasFDerivAt φ (innerSL ℝ grad) x) :
    Tendsto (slope (fun t : ℝ ↦ φ (x + t • d)) 0) (𝓝[>] 0) (𝓝 ⟪grad, d⟫_ℝ) := by
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hφ : HasDerivAt (fun t : ℝ ↦ φ (x + t • d)) ⟪grad, d⟫_ℝ 0 := by
    have hf' : HasFDerivAt φ (innerSL ℝ grad) (x + (0 : ℝ) • d) := by simpa using hf
    simpa [Function.comp_def, innerSL_apply_apply] using hf'.comp_hasDerivAt (0 : ℝ) hpath
  exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ.hasDerivWithinAt

private lemma mem_subdifferential_of_convexOn_of_hasFDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → ℝ} {grad : H} {x : H}
    (hconv : ConvexOn ℝ Set.univ φ) (hfd : HasFDerivAt φ (innerSL ℝ grad) x) :
    grad ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro z
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      slope (fun s : ℝ ↦ φ (x + s • (z - x))) 0 t ≤ φ z - φ x := fun t ht ↦ by
    have hc := hconv.2 (mem_univ x) (mem_univ z) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • z = x + t • (z - x) by module, smul_eq_mul, smul_eq_mul] at hc
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero]
    rw [div_le_iff₀ ht.1]; nlinarith
  have hle : ⟪grad, z - x⟫_ℝ ≤ φ z - φ x := le_of_tendsto
    (tendsto_slope_comp_add_smul (d := z - x) hfd)
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)
  rw [innerₗ_apply_apply, real_inner_comm]; linarith

private lemma linear_rate_le {μ L₀ C₀ : ℝ} {T : ℕ} (hμ : 0 < μ) (hT : 0 < T) :
    (L₀ ^ 2 * (∑ k ∈ Finset.range T, ((k : ℝ) + 1) * (2 / (μ * ((k : ℝ) + 2)))) + C₀) /
        totalDualWeight (fun k ↦ (k : ℝ) + 1) T ≤
      4 * L₀ ^ 2 / (μ * ((T : ℝ) + 1)) + 2 * C₀ / ((T : ℝ) * ((T : ℝ) + 1)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hΛ : totalDualWeight (fun k ↦ (k : ℝ) + 1) T = (T : ℝ) * ((T : ℝ) + 1) / 2 :=
    totalDualWeight_linear T
  have hΛ_pos : 0 < (T : ℝ) * ((T : ℝ) + 1) / 2 := by positivity
  have hsum := sum_linear_weight_mul_alpha_le hμ.le T
  have hnum : L₀ ^ 2 * (∑ k ∈ Finset.range T, ((k : ℝ) + 1) * (2 / (μ * ((k : ℝ) + 2)))) + C₀ ≤
      L₀ ^ 2 * (2 * (T : ℝ) / μ) + C₀ := by
    gcongr
  rw [hΛ]
  refine (div_le_div_of_nonneg_right hnum hΛ_pos.le).trans_eq ?_
  field_simp [hμ.ne', hT_pos.ne', (by positivity : (T : ℝ) + 1 ≠ 0)]
  ring

/-! ### 1. Classic `(eq:easy-bound)` and `O(1/T)` linear-weight convergence (`Remark 3`) -/

section ClassicSubgradBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Classic subgradient primal–dual bound `(eq:easy-bound)` (`super-intro.tex:49–52`)**:
for unconstrained unregularized deterministic subgradient descent (`m = 0`, `r = 0`) with
`α_k = λ_k / (μ ∑_{i=0}^k λ_i)` and uniform subgradient bound `‖g₀(x_k)‖ ≤ M` along the
iterates, `primalGap + dualGap + (μ / 2) * ‖x_{T+1} - xOpt‖² ≤
M² * (∑_{k=0}^T λ_k α_k) / ∑_{k=0}^T λ_k`. -/
theorem primalDual_rate_classic_subgrad {f₀ : H → ℝ} {g₀ : H → H} {α lam : ℕ → ℝ}
    {μ M : ℝ} {x₀ xOpt : H} (hμ : 0 < μ) (hf₀ : StrongConvexOn Set.univ μ f₀)
    (hg₀_sub : ∀ x, g₀ x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f₀ z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsMinOn f₀ Set.univ xOpt)
    (hM : ∀ k : ℕ, ‖g₀ (primalIter (0 : H → EReal) (fun _ z (_ : Unit) ↦ g₀ z)
      (fun _ ↦ (0 : Fin 1)) α x₀ (fun _ ↦ ()) k)‖ ≤ M) (T : ℕ) :
    let f : Fin 1 → H → ℝ := fun _ ↦ f₀
    let g : Fin 1 → H → Unit → H := fun _ z _ ↦ g₀ z
    let s : H → Fin 1 := fun _ ↦ 0
    let ω₀ : ℕ → Unit := fun _ ↦ ()
    let x := primalIter 0 g s α x₀ ω₀
    let Λ := totalDualWeight lam (T + 1)
    ((∑ k ∈ Finset.range (T + 1), lam k * f₀ (x k)) / Λ - f₀ xOpt) +
        dualGap f g 0 s lam μ x (primalRegSubgrad 0 g s α x₀ ω₀) ω₀ xOpt (T + 1) +
        (μ / 2) * ‖x (T + 1) - xOpt‖ ^ 2 ≤
      M ^ 2 * (∑ k ∈ Finset.range (T + 1), lam k * α k) / Λ := by
  dsimp only
  let μ₀ : Measure Unit := Measure.dirac ()
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let f : Fin 1 → H → ℝ := fun _ ↦ f₀
  let g : Fin 1 → H → Unit → H := fun _ z _ ↦ g₀ z
  let s : H → Fin 1 := fun _ ↦ 0
  let ω₀ : ℕ → Unit := fun _ ↦ ()
  have hopt' : IsConstrainedOpt f 0 xOpt := ⟨fun j ↦ Fin.elim0 j, by simp, by simp,
    fun z _ ↦ by simpa using EReal.coe_le_coe_iff.2 (hopt (Set.mem_univ z))⟩
  have hC : HasSubgradQuadGrowth μ₀ f g 0 s xOpt 0 M 0 α x₀ := fun k ξ ↦ by
    rw [show ξ = ω₀ from Subsingleton.elim ξ ω₀]
    refine ⟨le_rfl, fun _ ↦ ⟨?_, ?_⟩,
      fun hs_ne ↦ absurd (Fin.eq_zero (s (primalIter 0 g s α x₀ ω₀ k))) hs_ne⟩
    · simp only [g, add_zero]
      exact integrable_const _
    · simp only [g, add_zero, integral_const, probReal_univ, one_smul, zero_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM k) 2
  have hbdd : BddAbove {k : ℕ | 1 < (0 : ℝ) * α k} := by
    have hempty : {k : ℕ | 1 < (0 : ℝ) * α k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk ↦ by norm_num at hk
    rw [hempty]
    exact bddAbove_empty
  have hrate := primalDual_rate_unconstrained_det_zero_reg (f := f) (g := g) (s := s) (α := α)
    (lam := lam) (xSL := xOpt) (nSL := 0) ω₀ hμ (fun _ ↦ hf₀) (isSwitchingMap_zero f s)
    (fun _ _ _ _ ↦ rfl) (fun _ z ↦ hg₀_sub z) hα hlam hstep hopt' hC hbdd (Nat.succ_pos T)
  dsimp only at hrate
  have hC0 : blowupConst P f g 0 s α lam x₀ xOpt 0 xOpt 0 0 = 0 :=
    blowupConst_eq_zero_of_le P f g 0 s α lam x₀ xOpt 0 xOpt 0 fun _ ↦ by norm_num
  have hprimal : primalGap f₀ 0 s lam (primalIter 0 g s α x₀ ω₀) xOpt 0 (T + 1) =
      (∑ k ∈ Finset.range (T + 1), lam k * f₀ (primalIter 0 g s α x₀ ω₀ k)) /
        totalDualWeight lam (T + 1) - f₀ xOpt := by
    simp [primalGap_def, feasibleDualWeight_def, unnormPrimalVal_def, totalDualWeight_def, s]
  dsimp only [P] at hC0
  rw [hC0, add_zero] at hrate
  rwa [← hprimal]

/-- **Classic subgradient `O(1/T)` linear-weight specialization (`super-intro.tex:53–54`)**:
with `α_k = 2 / (μ * (k + 2))` and `λ_k = k + 1`, `primalGap + dualGap + (μ / 2) *
‖x_{T+1} - xOpt‖² ≤ 4 M² / (μ * (T + 2))`. -/
theorem primalDual_rate_classic_subgrad_linear {f₀ : H → ℝ} {g₀ : H → H} {μ M : ℝ}
    {x₀ xOpt : H} (hμ : 0 < μ) (hf₀ : StrongConvexOn Set.univ μ f₀)
    (hg₀_sub : ∀ x, g₀ x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f₀ z : EReal)) x)
    (hopt : IsMinOn f₀ Set.univ xOpt)
    (hM : ∀ k : ℕ, ‖g₀ (primalIter (0 : H → EReal) (fun _ z (_ : Unit) ↦ g₀ z)
      (fun _ ↦ (0 : Fin 1)) (fun k ↦ 2 / (μ * ((k : ℝ) + 2))) x₀ (fun _ ↦ ()) k)‖ ≤ M)
    (T : ℕ) :
    let f : Fin 1 → H → ℝ := fun _ ↦ f₀
    let g : Fin 1 → H → Unit → H := fun _ z _ ↦ g₀ z
    let s : H → Fin 1 := fun _ ↦ 0
    let ω₀ : ℕ → Unit := fun _ ↦ ()
    let α : ℕ → ℝ := fun k ↦ 2 / (μ * ((k : ℝ) + 2))
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let x := primalIter 0 g s α x₀ ω₀
    let Λ := totalDualWeight lam (T + 1)
    ((∑ k ∈ Finset.range (T + 1), lam k * f₀ (x k)) / Λ - f₀ xOpt) +
        dualGap f g 0 s lam μ x (primalRegSubgrad 0 g s α x₀ ω₀) ω₀ xOpt (T + 1) +
        (μ / 2) * ‖x (T + 1) - xOpt‖ ^ 2 ≤
      4 * M ^ 2 / (μ * ((T : ℝ) + 2)) := by
  dsimp only
  have hclassic := primalDual_rate_classic_subgrad (α := fun k ↦ 2 / (μ * ((k : ℝ) + 2)))
    (lam := fun k ↦ (k : ℝ) + 1) hμ hf₀ hg₀_sub (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun t ↦ by
      simpa only [totalCurv_def, totalDualWeight_def, add_zero] using
        linear_stepWeight_eq hμ.ne' t)
    hopt hM T
  dsimp only at hclassic
  have hlin := linear_rate_le (L₀ := M) (C₀ := 0) (T := T + 1) hμ (Nat.succ_pos T)
  rw [add_zero, Nat.cast_add, Nat.cast_one, mul_zero, zero_div, add_zero] at hlin
  have hlin' : M ^ 2 * (∑ k ∈ Finset.range (T + 1), ((k : ℝ) + 1) * (2 / (μ * ((k : ℝ) + 2)))) /
      totalDualWeight (fun k ↦ (k : ℝ) + 1) (T + 1) ≤ 4 * M ^ 2 / (μ * ((T : ℝ) + 2)) := by
    simpa [add_assoc, one_add_one_eq_two] using hlin
  exact hclassic.trans hlin'

end ClassicSubgradBound

section LinearScheduleRates

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace Ω]

/-- **Remark 3 unconstrained `O(1/T)` primal–dual rate (`super-results.tex:331–333`)**:
with `α_k = 2 / (μ * (k + 2))` and `λ_k = k + 1` (`m = 0`),
`E[primalGap_T + dualGap_T + (μ / 2) * ‖x_T - xOpt‖²] ≤
4 L₀² / (μ (T + 1)) + 2 C₀ / (T (T + 1))`. -/
theorem primalDual_rate_linear_unconstrained {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin 1 → H → ℝ} {g : Fin 1 → H → Ω → H} {r : H → EReal}
    {s : H → Fin 1} {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hs : IsSwitchingMap f s) (hs_meas : Measurable s)
    (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hC_Opt : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ L₁
      (fun k ↦ 2 / (μ * ((k : ℝ) + 2))) x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * (2 / (μ * ((k : ℝ) + 2)))}) {T : ℕ} (hT : 0 < T) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    let α : ℕ → ℝ := fun k ↦ 2 / (μ * ((k : ℝ) + 2))
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let C₀ := blowupConst P f g r s α lam x₀ xOpt nOpt xSL nSL L₁
    ∫ ω, (primalGap (f 0) r s lam (primalIter r g s α x₀ ω) xOpt nOpt T +
        dualGap f g r s lam μ (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω
          xOpt T + (μ / 2) * ‖primalIter r g s α x₀ ω T - xOpt‖ ^ 2) ∂P ≤
      4 * L₀ ^ 2 / (μ * ((T : ℝ) + 1)) + 2 * C₀ / ((T : ℝ) * ((T : ℝ) + 1)) := by
  have hmain := primalDual_rate_unconstrained (xSL := xSL) (nSL := nSL)
    (α := fun k ↦ 2 / (μ * ((k : ℝ) + 2))) (lam := fun k ↦ (k : ℝ) + 1)
    hr hconv hlsc hμ hf hs hs_meas hg_meas hg_int hg_sub
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun t ↦ by
      simpa only [totalCurv_def, totalDualWeight_def, add_zero] using
        linear_stepWeight_eq hμ.ne' t)
    hopt hnOpt hC_Opt hbdd hT
  exact hmain.trans (linear_rate_le hμ hT)

end LinearScheduleRates

section LinearScheduleDeterministic

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Deterministic Remark 3 unconstrained `O(1/T)` primal–dual rate**:
with `α_k = 2 / (μ * (k + 2))` and `λ_k = k + 1` (`m = 0`), without measurability, topology,
or measure hypotheses. -/
theorem primalDual_rate_linear_unconstrained_det [CompleteSpace H]
    {f : Fin 1 → H → ℝ} {g : Fin 1 → H → Ω → H} {r : H → EReal}
    {s : H → Fin 1} {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ}
    (ω₀ : ℕ → Ω) (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hs : IsSwitchingMap f s) (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x,
      g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s
      xOpt nOpt L₀ L₁ (fun k ↦ 2 / (μ * ((k : ℝ) + 2))) x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * (2 / (μ * ((k : ℝ) + 2)))}) {T : ℕ} (hT : 0 < T) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
    let α : ℕ → ℝ := fun k ↦ 2 / (μ * ((k : ℝ) + 2))
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let C₀ := blowupConst P f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁
    primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T +
        dualGap f g r s lam μ (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀
          xOpt T + (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤
      4 * L₀ ^ 2 / (μ * ((T : ℝ) + 1)) + 2 * C₀ / ((T : ℝ) * ((T : ℝ) + 1)) := by
  have hmain := primalDual_rate_unconstrained_det (xSL := xSL) (nSL := nSL)
    (α := fun k ↦ 2 / (μ * ((k : ℝ) + 2))) (lam := fun k ↦ (k : ℝ) + 1)
    ω₀ hr hconv hlsc hμ hf hs hg_det hg_sub
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun t ↦ by
      simpa only [totalCurv_def, totalDualWeight_def, add_zero] using
        linear_stepWeight_eq hμ.ne' t)
    hopt hnOpt hC_Opt hbdd hT
  exact hmain.trans (linear_rate_le hμ hT)

/-- **Deterministic Remark 3 unconstrained `O(1/T)` primal–dual rate (`r = 0`)**,
requiring neither `[CompleteSpace H]` nor measurability, topology, or measure hypotheses. -/
theorem primalDual_rate_linear_unconstrained_det_zero_reg
    {f : Fin 1 → H → ℝ} {g : Fin 1 → H → Ω → H}
    {s : H → Fin 1} {μ : ℝ} {x₀ xOpt xSL nSL : H} {L₀ L₁ : ℝ}
    (ω₀ : ℕ → Ω) (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hs : IsSwitchingMap f s) (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x,
      g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hopt : IsConstrainedOpt f 0 xOpt)
    (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) 0 s
      xOpt 0 L₀ L₁ (fun k ↦ 2 / (μ * ((k : ℝ) + 2))) x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * (2 / (μ * ((k : ℝ) + 2)))}) {T : ℕ} (hT : 0 < T) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
    let α : ℕ → ℝ := fun k ↦ 2 / (μ * ((k : ℝ) + 2))
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let C₀ := blowupConst P f g_unit 0 s α lam x₀ xOpt 0 xSL nSL L₁
    primalGap (f 0) 0 s lam (primalIter 0 g s α x₀ ω₀) xOpt 0 T +
        dualGap f g 0 s lam μ (primalIter 0 g s α x₀ ω₀) (primalRegSubgrad 0 g s α x₀ ω₀) ω₀
          xOpt T + (μ / 2) * ‖primalIter 0 g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤
      4 * L₀ ^ 2 / (μ * ((T : ℝ) + 1)) + 2 * C₀ / ((T : ℝ) * ((T : ℝ) + 1)) := by
  have hmain := primalDual_rate_unconstrained_det_zero_reg (xSL := xSL) (nSL := nSL)
    (α := fun k ↦ 2 / (μ * ((k : ℝ) + 2))) (lam := fun k ↦ (k : ℝ) + 1)
    ω₀ hμ hf hs hg_det hg_sub
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun t ↦ by
      simpa only [totalCurv_def, totalDualWeight_def, add_zero] using
        linear_stepWeight_eq hμ.ne' t)
    hopt hC_Opt hbdd hT
  exact hmain.trans (linear_rate_le hμ hT)

/-- **Remark 3 constrained deterministic `O(1/T)` rate (`super-results.tex:334–338`)**:
with `α_k = 2 / (μ * (k + 2))`, `λ_k = k + 1`, and deterministic subgradients, once
`rate_ub := 4 L₀² / (μ (T + 1)) + 2 C₀ / (T (T + 1)) < τSL`,
`primalGap_T + dualGap_T + (μ / 2) * ‖x_T - xOpt‖² ≤
((2 gapSL + τSL) / (τSL - rate_ub)) * rate_ub`. -/
theorem primalDual_rate_linear_deterministic_of_slater [CompleteSpace H]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hs : IsSwitchingMap f s) (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂) (ω₀ : ℕ → Ω)
    (hg_sub : ∀ i x,
      g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hSL : IsSlaterPoint f r xSL) (hnSL : nSL ∈ TauCeti.subdifferential (innerₗ H) r xSL)
    (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s
      xOpt nOpt L₀ L₁ (fun k ↦ 2 / (μ * ((k : ℝ) + 2))) x₀)
    (hC_SL : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s
      xSL nSL L₀ L₁ (fun k ↦ 2 / (μ * ((k : ℝ) + 2))) x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * (2 / (μ * ((k : ℝ) + 2)))}) {T : ℕ} (hT : 0 < T)
    (hmargin_ub : 4 * L₀ ^ 2 / (μ * ((T : ℝ) + 1)) +
        2 * blowupConst (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())) f
          (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s (fun k ↦ 2 / (μ * ((k : ℝ) + 2)))
          (fun k ↦ (k : ℝ) + 1) x₀ xOpt nOpt xSL nSL L₁ / ((T : ℝ) * ((T : ℝ) + 1)) <
        slaterMargin f xSL) :
    let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
    let α : ℕ → ℝ := fun k ↦ 2 / (μ * ((k : ℝ) + 2))
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let τSL := slaterMargin f xSL
    let gapSL := relaxedObj (f 0) r xSL nSL xSL - sInf (Set.range (relaxedObj (f 0) r xSL nSL))
    let C₀ := blowupConst P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁
    let rate_ub := 4 * L₀ ^ 2 / (μ * ((T : ℝ) + 1)) + 2 * C₀ / ((T : ℝ) * ((T : ℝ) + 1))
    primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T +
        dualGap f g r s lam μ (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀
          xOpt T + (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤
      ((2 * gapSL + τSL) / (τSL - rate_ub)) * rate_ub := by
  dsimp only
  let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
  let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
  let α : ℕ → ℝ := fun k ↦ 2 / (μ * ((k : ℝ) + 2))
  let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let τSL := slaterMargin f xSL
  let gapSL := relaxedObj (f 0) r xSL nSL xSL - sInf (Set.range (relaxedObj (f 0) r xSL nSL))
  let C₀ := blowupConst P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁
  let rate := (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) + C₀) / totalDualWeight lam T
  let rate_ub := 4 * L₀ ^ 2 / (μ * ((T : ℝ) + 1)) + 2 * C₀ / ((T : ℝ) * ((T : ℝ) + 1))
  have hΛ_pos : 0 < totalDualWeight lam T := totalDualWeight_pos hT fun _ _ ↦ by positivity
  have hτSL : 0 < τSL := slaterMargin_pos_of_isSlaterPoint hSL
  have hgap : 0 ≤ gapSL := sub_nonneg.2 (sInf_range_relaxedObj_le_self hμ (hf 0) (hg_sub 0 xSL))
  have hrate_le : rate ≤ rate_ub := linear_rate_le hμ hT
  have hrate_nn : 0 ≤ rate := by
    have hC0_nn : 0 ≤ C₀ := blowupConst_nonneg hopt hnOpt hs fun _ ↦ by positivity
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range T, lam k * α k :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hsum_nn) hC0_nn) hΛ_pos.le
  have hmargin : L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) + C₀ < τSL * totalDualWeight lam T :=
    (div_lt_iff₀ hΛ_pos).1 (hrate_le.trans_lt hmargin_ub) |>.trans_eq (by ring)
  have hdet := primalDual_rate_deterministic_of_slater (α := α) (lam := lam) ω₀ hr hconv hlsc hμ
    hf hs hg_det hg_sub (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun t ↦ by
      simpa only [α, lam, totalCurv_def, totalDualWeight_def, add_zero] using
        linear_stepWeight_eq hμ.ne' t)
    hopt hnOpt hSL hnSL hC_Opt hC_SL hbdd hT hmargin
  dsimp only at hdet
  have hK_le : (2 * gapSL + τSL) / (τSL - rate) ≤ (2 * gapSL + τSL) / (τSL - rate_ub) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  exact hdet.trans ((mul_le_mul_of_nonneg_right hK_le hrate_nn).trans
    (mul_le_mul_of_nonneg_left hrate_le (div_nonneg (by linarith) (by linarith))))

end LinearScheduleDeterministic

/-! ### 2. Linear convergence of smooth proximal gradient descent (`super-results.tex:342–346`) -/

section SmoothProximalGradient

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Remark 4 Assumption C verification (`super-results.tex:343`, footnote 2)**:
for unconstrained (`m = 0`) `β`-smooth `f 0` with deterministic gradient oracle `g 0 x ξ = grad₀ x`
and `IsOptSubgradient f r xOpt nOpt`, `relaxedObj (f 0) r xOpt nOpt` is `β`-smooth with global
minimizer `xOpt`, so `HasSubgradQuadGrowthAt` holds with `L₀ = 0` and `L₁ = 2 * β`. -/
theorem hasSubgradQuadGrowthAt_of_hasLipschitzGrad_proximal [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {f : Fin 1 → H → ℝ} {grad₀ : H → H}
    {g : Fin 1 → H → Ω → H} {r : H → EReal} {s : H → Fin 1} {xOpt nOpt : H} {β : ℝ}
    (hf₀ : TauCeti.HasLipschitzGrad β (f 0) grad₀) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hg_det : ∀ x ξ, g 0 x ξ = grad₀ x) (x : H) :
    HasSubgradQuadGrowthAt μ₀ f g r s xOpt nOpt 0 (2 * β) x := by
  have hβ0 : 0 ≤ β := hf₀.nonneg
  let φ : H → ℝ := relaxedObj (f 0) r xOpt nOpt
  have hφ_sm : TauCeti.HasLipschitzGrad β φ (fun z ↦ grad₀ z + nOpt) := by
    refine ⟨hβ0, fun z ↦ ?_, fun z w ↦ by simpa [add_sub_add_right_eq_sub] using hf₀.lipschitz z w⟩
    have hlin : HasFDerivAt (fun w : H ↦ ⟪nOpt, w - xOpt⟫_ℝ) (innerSL ℝ nOpt) z :=
      ((innerSL ℝ nOpt).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const xOpt)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    exact (((hf₀.hasFDerivAt z).add_const (r xOpt).toReal).add hlin).congr_fderiv (by ext w; simp)
  have hφ_min : IsMinOn φ Set.univ xOpt := fun z _ ↦
    hnOpt.apply_le (fun j ↦ Fin.elim0 j)
  have hgrad_sq := hφ_sm.norm_grad_sq_le_two_mul_sub_of_isMin hφ_min x
  refine ⟨by positivity, fun _ ↦ ⟨?_, ?_⟩, fun hs_ne ↦ absurd (Fin.eq_zero (s x)) hs_ne⟩
  · rw [show (fun ξ ↦ ‖g 0 x ξ + nOpt‖ ^ 2) = fun _ ↦ ‖grad₀ x + nOpt‖ ^ 2 from
      funext fun ξ ↦ by rw [hg_det x ξ]]
    exact integrable_const _
  · rw [show (fun ξ ↦ ‖g 0 x ξ + nOpt‖ ^ 2) = fun _ ↦ ‖grad₀ x + nOpt‖ ^ 2 from
      funext fun ξ ↦ by rw [hg_det x ξ], integral_const, probReal_univ, one_smul,
      zero_pow two_ne_zero, zero_add, switchGap_zero, relaxedObj_self]
    exact hgrad_sq.trans_eq (by dsimp only [φ]; rw [relaxedObj_self])

/-- **Remark 4 linear convergence of smooth proximal gradient (`super-results.tex:342–346`)**:
for `m = 0`, `μ`-strongly convex `β`-smooth `f 0` (`0 < μ < 2 β`), deterministic gradient oracle
`g 0 x ξ = grad₀ x`, and stepsizes `α₀ = 1 / μ`, `α_k = 1 / (2 β)` (`k ≥ 1`),
`primalGap_T + dualGap_T + (μ / 2) * ‖x_T - xOpt‖² ≤ (2 β / μ) * δ₀(xOpt) * (1 - μ / (2 β))^T`
for every `T = t + 1 > 0`. -/
theorem primalDual_rate_smooth_geometric [CompleteSpace H]
    {f : Fin 1 → H → ℝ} {grad₀ : H → H} {g : Fin 1 → H → Ω → H} {r : H → EReal}
    {s : H → Fin 1} {μ β : ℝ} {x₀ xOpt nOpt : H}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hβ : μ < 2 * β)
    (hf : IsUniformlyStronglyConvex f μ) (hf₀ : TauCeti.HasLipschitzGrad β (f 0) grad₀)
    (hs : IsSwitchingMap f s) (hg_det : ∀ x ξ, g 0 x ξ = grad₀ x)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (ω₀ : ℕ → Ω) (t : ℕ) :
    let L₁ : ℝ := 2 * β
    let α : ℕ → ℝ := fun k ↦ if k = 0 then 1 / μ else 1 / L₁
    let lam : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ k
    primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt (t + 1) +
        dualGap f g r s lam μ (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀
          xOpt (t + 1) + (μ / 2) * ‖primalIter r g s α x₀ ω₀ (t + 1) - xOpt‖ ^ 2 ≤
      (L₁ / μ) * switchGap f r xOpt nOpt 0 x₀ * (1 - μ / L₁) ^ (t + 1) := by
  dsimp only
  let L₁ : ℝ := 2 * β
  let α : ℕ → ℝ := fun k ↦ if k = 0 then 1 / μ else 1 / L₁
  let lam : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (μ / L₁) * (1 - μ / L₁)⁻¹ ^ k
  let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
  let g_unit : Fin 1 → H → Unit → H := fun i z _ ↦ g i z (ω₀ 0)
  have hL₁_pos : 0 < L₁ := hμ.trans hβ
  have hsub_pos : 0 < 1 - μ / L₁ := sub_pos.2 ((div_lt_one hL₁_pos).2 hβ)
  have hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f g_unit r s xOpt nOpt 0 L₁ α x₀ :=
    fun k ξ ↦ hasSubgradQuadGrowthAt_of_hasLipschitzGrad_proximal hf₀ hnOpt
      (fun x _ ↦ by dsimp [g_unit]; exact hg_det x (ω₀ 0)) _
  have hset_sub : {k : ℕ | 1 < L₁ * α k} ⊆ {0} := fun k hk ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, α] at hk ⊢
    by_contra hne
    simp only [hne, ↓reduceIte, mul_one_div, div_self hL₁_pos.ne'] at hk
    exact lt_irrefl 1 hk
  have hbdd : BddAbove {k : ℕ | 1 < L₁ * α k} := bddAbove_singleton.mono hset_sub
  have hcut : divergenceCutoff L₁ α = 0 := by
    have h1 : (1 : ℝ) < L₁ * α 0 := by
      simp only [α, ↓reduceIte, mul_one_div]
      exact (one_lt_div hμ).2 hβ
    have heq : {k : ℕ | 1 < L₁ * α k} = {0} :=
      Set.Subset.antisymm hset_sub (Set.singleton_subset_iff.2 h1)
    classical
    rw [divergenceCutoff_def, heq, ite_eq_left_iff.2 (fun h ↦ absurd bddAbove_singleton h),
      csSup_singleton]
  have hC0 : blowupConst P_unit f g_unit r s α lam x₀ xOpt nOpt xOpt nOpt L₁ =
      (L₁ / μ - 1) * switchGap f r xOpt nOpt 0 x₀ := by
    rw [blowupConst_eq_sum_range_of_bddAbove P_unit f g_unit r s α lam x₀ xOpt nOpt xOpt nOpt hbdd]
    have hrange : Finset.range (divergenceCutoff L₁ α + 1) = {0} := by rw [hcut]; rfl
    rw [hrange, Finset.sum_singleton, blowupTerm_def]
    simp only [lam, α, ↓reduceIte, primalIter_zero, Fin.eq_zero (s x₀), max_self, one_mul,
      mul_one_div]
    have hmax : max (L₁ / μ - 1) 0 = L₁ / μ - 1 :=
      max_eq_left (sub_nonneg.2 ((one_le_div hμ).2 hβ.le))
    rw [hmax]
    simp_rw [integral_const, probReal_univ, one_smul]
  have hg_sub : ∀ (i : Fin 1) (x : H),
      g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x := by
    intro i x
    obtain rfl := Fin.eq_zero i
    rw [hg_det x (ω₀ 0)]
    exact mem_subdifferential_of_convexOn_of_hasFDerivAt
      ((hf 0).convexOn (fun _ ↦ by positivity)) (hf₀.hasFDerivAt x)
  have hrate := primalDual_rate_unconstrained_det (xSL := xOpt) (nSL := nOpt) ω₀ hr hconv hlsc
    hμ hf hs (fun i x ξ₁ ξ₂ ↦ by obtain rfl := Fin.eq_zero i; rw [hg_det x ξ₁, hg_det x ξ₂])
    hg_sub (α := α) (lam := lam)
    (fun k ↦ by dsimp [α]; split_ifs <;> positivity)
    (fun k ↦ geometricWeight_pos hμ hβ k)
    (fun k ↦ by
      simpa only [α, lam, totalCurv_def, totalDualWeight_def, add_zero] using
        geometric_stepWeight_eq hμ hβ k)
    hopt hnOpt hC_Opt hbdd (Nat.succ_pos t)
  dsimp only [P_unit, g_unit] at hrate hC0
  rw [zero_pow two_ne_zero, zero_mul, zero_add] at hrate
  refine hrate.trans_eq ?_
  rw [hC0, totalDualWeight_geometric hμ hβ t]
  have h1 : (L₁ / μ - 1) = (L₁ / μ) * (1 - μ / L₁) := by
    field_simp [hμ.ne', hL₁_pos.ne']
  rw [h1, inv_pow, div_inv_eq_mul, pow_succ]
  ring

end SmoothProximalGradient

/-! ### 3. One-step optimal dual weight (`super-results.tex:355–359`, `(eq:optimal-lambda)`) -/

section OptimalDualWeight

/-- **Optimal next dual weight `λ_T` from `(eq:optimal-lambda)` (`super-results.tex:358`)**:
given `S = ∑_{k < T} λ_k` and `S_α = ∑_{k < T} λ_k α_k`,
`optimalNextWeight μ S S_α = (S * S_α) / ((2 / μ) * S - S_α)`. -/
def optimalNextWeight (μ S S_α : ℝ) : ℝ :=
  (S * S_α) / ((2 / μ) * S - S_α)

/-- Definitional unfolding of `optimalNextWeight`. -/
theorem optimalNextWeight_def (μ S S_α : ℝ) :
    optimalNextWeight μ S S_α = (S * S_α) / ((2 / μ) * S - S_α) := rfl

/-- One-step normalized convergence rate factor
`(S_α + λ_T² / (μ (S + λ_T))) / (S + λ_T)` as a function of `λ_T` (`super-results.tex:356`). -/
def oneStepRateBound (μ S S_α lam_T : ℝ) : ℝ :=
  (S_α + lam_T ^ 2 / (μ * (S + lam_T))) / (S + lam_T)

/-- Definitional unfolding of `oneStepRateBound`. -/
theorem oneStepRateBound_def (μ S S_α lam_T : ℝ) :
    oneStepRateBound μ S S_α lam_T = (S_α + lam_T ^ 2 / (μ * (S + lam_T))) / (S + lam_T) := rfl

/-- Nonnegativity of `optimalNextWeight` when `0 < S`, `0 ≤ S_α`, and `S_α < (2 / μ) * S`. -/
theorem optimalNextWeight_nonneg {μ S S_α : ℝ} (hS : 0 < S) (hSα : 0 ≤ S_α)
    (hlt : S_α < (2 / μ) * S) : 0 ≤ optimalNextWeight μ S S_α :=
  div_nonneg (mul_nonneg hS.le hSα) (sub_pos.2 hlt).le

/-- Positivity of `optimalNextWeight` when `0 < S`, `0 < S_α`, and `S_α < (2 / μ) * S`. -/
theorem optimalNextWeight_pos {μ S S_α : ℝ} (hS : 0 < S) (hSα : 0 < S_α)
    (hlt : S_α < (2 / μ) * S) : 0 < optimalNextWeight μ S S_α :=
  div_pos (mul_pos hS hSα) (sub_pos.2 hlt)

/-- **Exact completing-the-square excess identity for `oneStepRateBound` (`(eq:optimal-lambda)`)**:
`oneStepRateBound μ S S_α lam_T - oneStepRateBound μ S S_α (optimalNextWeight μ S S_α) =
  (1 / μ) * (S / (S + lam_T) - (2 * S - μ * S_α) / (2 * S)) ^ 2`. -/
theorem oneStepRateBound_sub_optimal_eq {μ S S_α lam_T : ℝ} (hμ : μ ≠ 0) (hS : S ≠ 0)
    (hden : (2 / μ) * S - S_α ≠ 0) (hulam : S + lam_T ≠ 0) :
    oneStepRateBound μ S S_α lam_T - oneStepRateBound μ S S_α (optimalNextWeight μ S S_α) =
      (1 / μ) * (S / (S + lam_T) - (2 * S - μ * S_α) / (2 * S)) ^ 2 := by
  have hden_eq : (2 / μ) * S - S_α = (2 * S - μ * S_α) / μ := by field_simp [hμ]
  have hden' : 2 * S - μ * S_α ≠ 0 := fun h0 ↦ hden (by rw [hden_eq, h0, zero_div])
  have hden'' : S * 2 - S_α * μ ≠ 0 := by rwa [mul_comm S 2, mul_comm S_α μ]
  have hopt_eq : optimalNextWeight μ S S_α = S * S_α * μ / (2 * S - μ * S_α) := by
    rw [optimalNextWeight_def, hden_eq, div_div_eq_mul_div]
  have hu_opt : S + optimalNextWeight μ S S_α = 2 * S ^ 2 / (2 * S - μ * S_α) := by
    rw [hopt_eq, add_div' _ _ _ hden']
    congr 1; ring
  rw [oneStepRateBound_def, oneStepRateBound_def, hu_opt, hopt_eq]
  have hS2 : 2 * S ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hS)
  field_simp [hμ, hS, hden', hden'', hulam, hS2]
  ring

/-- **Global optimality of `optimalNextWeight` (`(eq:optimal-lambda)`, `super-results.tex:358`)**:
for `0 < μ`, `0 < S`, and `S_α < (2 / μ) * S`, `optimalNextWeight μ S S_α` minimizes
`oneStepRateBound μ S S_α` over all `lam_T ≥ 0`. -/
theorem isMinOn_oneStepRateBound_optimalNextWeight {μ S S_α : ℝ} (hμ : 0 < μ) (hS : 0 < S)
    (hlt : S_α < (2 / μ) * S) :
    IsMinOn (oneStepRateBound μ S S_α) (Set.Ici 0) (optimalNextWeight μ S S_α) := by
  intro lam_T hlam
  have hden : (2 / μ) * S - S_α ≠ 0 := (sub_pos.2 hlt).ne'
  have hulam : S + lam_T ≠ 0 := (add_pos_of_pos_of_nonneg hS hlam).ne'
  have hex := oneStepRateBound_sub_optimal_eq (lam_T := lam_T) hμ.ne' hS.ne' hden hulam
  change oneStepRateBound μ S S_α (optimalNextWeight μ S S_α) ≤ oneStepRateBound μ S S_α lam_T
  rw [← sub_nonneg, hex]
  positivity

/-- **Zero-derivative stationarity (`super-results.tex:356`, footnote 4)**:
the derivative of `lam_T ↦ oneStepRateBound μ S S_α lam_T` vanishes at
`optimalNextWeight μ S S_α`. -/
theorem hasDerivAt_oneStepRateBound_optimalNextWeight {μ S S_α : ℝ} (hμ : 0 < μ) (hS : 0 < S)
    (hSα : 0 ≤ S_α) (hlt : S_α < (2 / μ) * S) :
    HasDerivAt (oneStepRateBound μ S S_α) 0 (optimalNextWeight μ S S_α) := by
  let w := optimalNextWeight μ S S_α
  have hw_nn : 0 ≤ w := optimalNextWeight_nonneg hS hSα hlt
  have hS_pos : 0 < S + w := add_pos_of_pos_of_nonneg hS hw_nn
  have h1 : HasDerivAt (fun x : ℝ ↦ S + x) 1 w := by
    simpa using (hasDerivAt_id w).const_add S
  have h2 := (hasDerivAt_pow 2 w).fun_div (h1.const_mul μ) (mul_pos hμ hS_pos).ne'
  have h3 := ((hasDerivAt_const w S_α).fun_add h2).fun_div h1 hS_pos.ne'
  change HasDerivAt (oneStepRateBound μ S S_α) 0 w
  refine h3.congr_deriv ?_
  have hden : (2 / μ) * S - S_α ≠ 0 := (sub_pos.2 hlt).ne'
  have hden_eq : (2 / μ) * S - S_α = (2 * S - μ * S_α) / μ := by field_simp [hμ.ne']
  have hden' : 2 * S - μ * S_α ≠ 0 := fun h0 ↦ hden (by rw [hden_eq, h0, zero_div])
  have hnum : (2 * S - μ * S_α) * w = S * S_α * μ := by
    dsimp only [w]
    rw [optimalNextWeight_def, hden_eq, div_div_eq_mul_div]
    field_simp [hden']
  have hSw : S + w ≠ 0 := hS_pos.ne'
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, zero_add]
  have halg :
      ((2 * w * (μ * (S + w)) - w ^ 2 * μ) / (μ * (S + w)) ^ 2 * (S + w) -
          (S_α + w ^ 2 / (μ * (S + w)))) / (S + w) ^ 2 =
        ((2 * S - μ * S_α) * w - S * S_α * μ) / (μ * (S + w) ^ 3) := by
    field_simp [hμ.ne', hSw]
    ring
  rw [halg, hnum, sub_self, zero_div]

/-- Under the step-weight coupling `totalCurv lam μ (T + 1) * α T = lam T`, the updated
rate numerator-to-weight ratio `(∑ k < T + 1, lam k * α k) / totalDualWeight lam (T + 1)` equals
`oneStepRateBound μ (totalDualWeight lam T) (∑ k < T, lam k * α k) (lam T)`. -/
theorem sum_mul_alpha_div_totalDualWeight_succ_eq_oneStepRateBound {lam α : ℕ → ℝ} {μ : ℝ}
    {T : ℕ} (hμ : μ ≠ 0) (hW : totalDualWeight lam (T + 1) ≠ 0)
    (hstep : totalCurv lam μ (T + 1) * α T = lam T) :
    (∑ k ∈ Finset.range (T + 1), lam k * α k) / totalDualWeight lam (T + 1) =
      oneStepRateBound μ (totalDualWeight lam T) (∑ k ∈ Finset.range T, lam k * α k) (lam T) := by
  have hS : totalDualWeight lam (T + 1) = totalDualWeight lam T + lam T :=
    totalDualWeight_succ lam T
  have hcurv : totalCurv lam μ (T + 1) = μ * (totalDualWeight lam T + lam T) := by
    rw [totalCurv_def, hS]
  have hden : μ * (totalDualWeight lam T + lam T) ≠ 0 := mul_ne_zero hμ (hS ▸ hW)
  have hαT : α T = lam T / (μ * (totalDualWeight lam T + lam T)) :=
    eq_div_of_mul_eq hden (by rw [mul_comm, ← hcurv]; exact hstep)
  rw [oneStepRateBound_def, Finset.sum_range_succ, hS, hαT]
  congr 1
  ring

/-- Sequence-level optimality of `optimalNextWeight` (`super-results.tex:355–359`,
`(eq:optimal-lambda)`): given positive weights `lam k > 0` and stepsizes `α k > 0` satisfying
`totalCurv lam μ (k + 1) * α k = lam k` for `k < T` (`0 < T`), the denominator
`∑ k < T, lam k * (2 / μ - α k)` equals `(2 / μ) * totalDualWeight lam T - ∑ k < T, lam k * α k`
and is strictly positive, `lam_opt := optimalNextWeight μ (totalDualWeight lam T) (∑ k < T, lam k
* α k)` matches `(eq:optimal-lambda)` and is strictly positive, and setting `lam T := lam_opt` with
`α T := lam_opt / (μ * (totalDualWeight lam T + lam_opt))` minimizes the next-step rate factor
`(∑ k < T + 1, lam' k * α' k) / totalDualWeight lam' (T + 1)` over all `lam_T ≥ 0`. -/
theorem optimalNextWeight_seq_eq_and_isMin {lam α : ℕ → ℝ} {μ : ℝ} {T : ℕ}
    (hμ : 0 < μ) (hT : 0 < T) (hlam : ∀ k < T, 0 < lam k) (hα : ∀ k < T, 0 < α k)
    (hstep : ∀ k < T, totalCurv lam μ (k + 1) * α k = lam k) :
    let S := totalDualWeight lam T
    let S_α := ∑ k ∈ Finset.range T, lam k * α k
    let lam_opt := optimalNextWeight μ S S_α
    let α_opt_T := lam_opt / (μ * (S + lam_opt))
    (∑ k ∈ Finset.range T, lam k * (2 / μ - α k)) = (2 / μ) * S - S_α ∧
      0 < ∑ k ∈ Finset.range T, lam k * (2 / μ - α k) ∧
      lam_opt = (S * S_α) / (∑ k ∈ Finset.range T, lam k * (2 / μ - α k)) ∧
      0 < lam_opt ∧
      ∀ lam_T : ℝ, 0 ≤ lam_T →
        let α_T := lam_T / (μ * (S + lam_T))
        (∑ k ∈ Finset.range (T + 1),
            Function.update lam T lam_opt k * Function.update α T α_opt_T k) /
            totalDualWeight (Function.update lam T lam_opt) (T + 1) ≤
          (∑ k ∈ Finset.range (T + 1),
            Function.update lam T lam_T k * Function.update α T α_T k) /
            totalDualWeight (Function.update lam T lam_T) (T + 1) := by
  dsimp only
  set S := totalDualWeight lam T
  set S_α := ∑ k ∈ Finset.range T, lam k * α k
  set lam_opt := optimalNextWeight μ S S_α
  have hden_eq : (∑ k ∈ Finset.range T, lam k * (2 / μ - α k)) = (2 / μ) * S - S_α := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← totalDualWeight_def, mul_comm _ (2 / μ)]
  have hS_pos : 0 < S := totalDualWeight_pos hT hlam
  have hSα_pos : 0 < S_α := Finset.sum_pos
    (fun k hk ↦ mul_pos (hlam k (Finset.mem_range.1 hk)) (hα k (Finset.mem_range.1 hk)))
    (Finset.nonempty_range_iff.2 hT.ne')
  have hα_le : ∀ k < T, α k ≤ 1 / μ := fun k hk ↦ by
    have hcurv : μ * lam k ≤ totalCurv lam μ (k + 1) := by
      rw [totalCurv_succ]
      have hnn : 0 ≤ totalCurv lam μ k :=
        totalCurv_nonneg hμ.le fun i hi ↦ (hlam i (hi.trans hk)).le
      linarith
    have hmul : (μ * lam k) * α k ≤ lam k :=
      (mul_le_mul_of_nonneg_right hcurv (hα k hk).le).trans_eq (hstep k hk)
    have hμα : μ * α k ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ (hlam k hk)
      simpa [one_mul, mul_assoc, mul_comm (lam k)] using hmul
    exact (le_div_iff₀' hμ).2 hμα
  have hSα_lt : S_α < (2 / μ) * S := by
    have h1 : S_α ≤ (1 / μ) * S := by
      dsimp only [S, S_α]
      rw [totalDualWeight_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [mul_comm (1 / μ) (lam k)]
      exact mul_le_mul_of_nonneg_left (hα_le k (Finset.mem_range.1 hk))
        (hlam k (Finset.mem_range.1 hk)).le
    have hlt12 : (1 / μ) * S < (2 / μ) * S := by
      refine mul_lt_mul_of_pos_right ?_ hS_pos
      exact div_lt_div_of_pos_right one_lt_two hμ
    exact h1.trans_lt hlt12
  have hden_pos : 0 < (2 / μ) * S - S_α := sub_pos.2 hSα_lt
  have hlam_opt_pos : 0 < lam_opt := optimalNextWeight_pos hS_pos hSα_pos hSα_lt
  have hrate_upd : ∀ w : ℝ, 0 ≤ w →
      let lam' := Function.update lam T w
      let α' := Function.update α T (w / (μ * (S + w)))
      (∑ k ∈ Finset.range (T + 1), lam' k * α' k) / totalDualWeight lam' (T + 1) =
        oneStepRateBound μ S S_α w := fun w hw ↦ by
    dsimp only
    have hlam'_T : totalDualWeight (Function.update lam T w) T = S := by
      dsimp only [S]
      rw [totalDualWeight_def, totalDualWeight_def]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.mem_range.1 hk).ne]
    have hW_pos : 0 < totalDualWeight (Function.update lam T w) (T + 1) := by
      rw [totalDualWeight_succ, hlam'_T, Function.update_self]
      exact add_pos_of_pos_of_nonneg hS_pos hw
    have hstep_T : totalCurv (Function.update lam T w) μ (T + 1) *
        Function.update α T (w / (μ * (S + w))) T = Function.update lam T w T := by
      rw [totalCurv_def, totalDualWeight_succ, hlam'_T, Function.update_self, Function.update_self]
      have hdenw : μ * (S + w) ≠ 0 := (mul_pos hμ (add_pos_of_pos_of_nonneg hS_pos hw)).ne'
      rw [mul_div_cancel₀ _ hdenw]
    have hsum_T : (∑ k ∈ Finset.range T,
        Function.update lam T w k * Function.update α T (w / (μ * (S + w))) k) = S_α := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ T := (Finset.mem_range.1 hk).ne
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    rw [sum_mul_alpha_div_totalDualWeight_succ_eq_oneStepRateBound hμ.ne' hW_pos.ne' hstep_T,
      hlam'_T, hsum_T, Function.update_self]
  refine ⟨hden_eq, hden_eq ▸ hden_pos, ?_, hlam_opt_pos, fun lam_T hlam_T ↦ ?_⟩
  · dsimp only [lam_opt]
    rw [optimalNextWeight_def, hden_eq]
  · rw [hrate_upd lam_opt hlam_opt_pos.le, hrate_upd lam_T hlam_T]
    exact isMinOn_oneStepRateBound_optimalNextWeight hμ hS_pos hSα_lt hlam_T

end OptimalDualWeight

/-! ### 4. Computable early-divergence bound (`super-results.tex:384–396`, Remark 7) -/

section CheckableBound

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Footnote 5 initial gap bound (`super-results.tex:390–395`)**:
when `r = 0`, `n_y = 0`, `0 < μ`, `StrongConvexOn Set.univ μ (f idx)`, and
`v ∈ ∂(f idx)(x)`, `switchGap f 0 y 0 idx x ≤ ‖v‖ ^ 2 / (2 * μ)`. -/
theorem switchGap_le_norm_subgrad_sq_div_two_mul {f : Fin (m + 1) → H → ℝ} {y x v : H}
    {idx : Fin (m + 1)} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ (f idx))
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f idx z : EReal)) x) :
    switchGap f 0 y 0 idx x ≤ ‖v‖ ^ 2 / (2 * μ) := by
  have hsc := strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential hf hv y
  have hcs : -⟪v, y - x⟫_ℝ ≤ ‖v‖ * ‖y - x‖ := by
    rw [← inner_neg_left, ← norm_neg v]; exact real_inner_le_norm _ _
  have hsq : 0 ≤ μ / 2 * (‖y - x‖ - ‖v‖ / μ) ^ 2 := by positivity
  have hexp : μ / 2 * (‖y - x‖ - ‖v‖ / μ) ^ 2 =
      μ / 2 * ‖y - x‖ ^ 2 - ‖v‖ * ‖y - x‖ + ‖v‖ ^ 2 / (2 * μ) := by
    field_simp [hμ.ne']; ring
  have hgap_eq : switchGap f 0 y 0 idx x = f idx x - f idx y := by
    by_cases h0 : idx = 0
    · subst h0; simp [switchGap_zero, relaxedObj_def]
    · simp [switchGap_of_ne_zero _ _ _ _ h0]
  rw [hgap_eq]
  linarith

/-- **Remark 7 computable early-divergence rate (`(eq:checkable)`, `super-results.tex:386–395`)**:
in deterministic unregularized (`r = 0`, `nOpt = nSL = 0`) settings with `λ₀ = 1`, `α₀ = 1 / μ`,
`α_k ≤ 1 / L₁` for all `k ≥ 1`, `L₀² ≤ G²`, and positive feasible dual weight,
`(feasibleDualWeight / Λ_T) * (primalGap_T + dualGap_T) ≤
  (G² ∑_{k < T} λ_k α_k + (1 / (α₁ μ) - 1) * (‖g_{s(x₀)}(x₀; ω₀ 0)‖² / (2 μ))) / Λ_T`. -/
theorem checkable_primalDual_rate {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ L₀ L₁ G : ℝ} {x₀ xOpt : H} (ω₀ : ℕ → Ω)
    (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x,
      g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hlam0 : lam 0 = 1) (hα0 : α 0 = 1 / μ)
    (hL₁_step : ∀ k : ℕ, 1 ≤ k → L₁ * α k ≤ 1) (hG : L₀ ^ 2 ≤ G ^ 2)
    (hopt : IsConstrainedOpt f 0 xOpt)
    (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) 0 s
      xOpt 0 L₀ L₁ α x₀)
    {T : ℕ} (hT : 0 < T)
    (hfeas : 0 < feasibleDualWeight s lam (primalIter 0 g s α x₀ ω₀) T) :
    let Λ := totalDualWeight lam T
    (feasibleDualWeight s lam (primalIter 0 g s α x₀ ω₀) T / Λ) *
        (primalGap (f 0) 0 s lam (primalIter 0 g s α x₀ ω₀) xOpt 0 T +
          dualGap f g 0 s lam μ (primalIter 0 g s α x₀ ω₀)
            (primalRegSubgrad 0 g s α x₀ ω₀) ω₀ xOpt T) ≤
      (G ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        (1 / (α 1 * μ) - 1) * (‖g (s x₀) x₀ (ω₀ 0)‖ ^ 2 / (2 * μ))) / Λ := by
  dsimp only
  let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
  let g_unit : Fin (m + 1) → H → Unit → H := fun i z _ ↦ g i z (ω₀ 0)
  let Λ := totalDualWeight lam T
  have hΛ_pos : 0 < Λ := totalDualWeight_pos hT fun i _ ↦ hlam i
  have hα1 : α 1 ≤ 1 / μ := alpha_le_inv_mu hμ (fun i _ ↦ (hlam i).le) (hlam 1) (hstep 1)
  have hnOpt : IsOptSubgradient f 0 xOpt 0 :=
    ⟨(TauCeti.mem_subdifferential_iff (innerₗ H)).2 ⟨by simp, by simp, fun _ ↦ by simp⟩,
      fun z hz ↦ by simpa [relaxedObj_def] using hopt.apply_le hz⟩
  have hset_sub : {k : ℕ | 1 < L₁ * α k} ⊆ {0} := fun k hk ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hk ⊢
    by_contra hne
    exact (hL₁_step k (Nat.one_le_iff_ne_zero.2 hne)).not_gt hk
  have hbdd : BddAbove {k : ℕ | 1 < L₁ * α k} := bddAbove_singleton.mono hset_sub
  have hcut_le : divergenceCutoff L₁ α ≤ 0 := by
    classical
    rw [divergenceCutoff_def, ite_eq_left_iff.2 (fun h ↦ absurd hbdd h)]
    by_cases hempty : {k : ℕ | 1 < L₁ * α k} = ∅
    · simp [hempty]
    · exact csSup_le (Set.nonempty_iff_ne_empty.2 hempty) fun k hk ↦
        Nat.le_zero.2 (Set.mem_singleton_iff.1 (hset_sub hk))
  have hcut0 : divergenceCutoff L₁ α = 0 := Nat.le_zero.1 hcut_le
  have hL₁_le : L₁ ≤ 1 / α 1 := (le_div_iff₀ (hα 1)).2 (hL₁_step 1 le_rfl)
  have hcoeff1 : L₁ / μ - 1 ≤ 1 / (α 1 * μ) - 1 := by
    have : L₁ / μ ≤ 1 / (α 1 * μ) := by
      calc L₁ / μ ≤ (1 / α 1) / μ := div_le_div_of_nonneg_right hL₁_le hμ.le
        _ = 1 / (α 1 * μ) := by ring
    linarith
  have hcoeff2 : 0 ≤ 1 / (α 1 * μ) - 1 := by
    have hprod : α 1 * μ ≤ 1 := (le_div_iff₀ hμ).1 hα1
    have hpos : 0 < α 1 * μ := mul_pos (hα 1) hμ
    linarith [(one_le_div hpos).2 hprod]
  have hδ_Opt := switchGap_le_norm_subgrad_sq_div_two_mul (y := xOpt) hμ (hf (s x₀))
    (hg_sub (s x₀) x₀)
  have hC0_le : blowupConst P_unit f g_unit 0 s α lam x₀ xOpt 0 xOpt 0 L₁ ≤
      (1 / (α 1 * μ) - 1) * (‖g (s x₀) x₀ (ω₀ 0)‖ ^ 2 / (2 * μ)) := by
    rw [blowupConst_eq_sum_range_of_bddAbove P_unit f g_unit 0 s α lam x₀ xOpt 0 xOpt 0 hbdd,
      hcut0, zero_add, Finset.range_one, Finset.sum_singleton, blowupTerm_def]
    simp only [hlam0, hα0, primalIter_zero, one_mul, mul_one_div, max_self]
    simp_rw [integral_const, probReal_univ, one_smul]
    have hmax1 : max (L₁ / μ - 1) 0 ≤ 1 / (α 1 * μ) - 1 := max_le hcoeff1 hcoeff2
    exact mul_le_mul hmax1 hδ_Opt
      (switchGap_nonneg_of_isOptSubgradient hopt hnOpt
        (fun h0 ↦ (hs.eq_zero_iff _).1 h0) (fun hne ↦ hs.apply_pos_of_ne_zero hne)) hcoeff2
  have hrate := primalDual_rate_of_feasibleDualWeight_pos_det_zero_reg
    (xSL := xOpt) (nSL := 0) ω₀ hμ hf hs hg_det hg_sub hα hlam hstep hopt hC_Opt hbdd hT hfeas
  dsimp only [P_unit, g_unit, Λ] at hrate hC0_le ⊢
  have hdist_nn : 0 ≤ (μ / 2) * ‖primalIter 0 g s α x₀ ω₀ T - xOpt‖ ^ 2 := by positivity
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range T, lam k * α k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k).le (hα k).le
  have hnum_le : L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
      blowupConst P_unit f g_unit 0 s α lam x₀ xOpt 0 xOpt 0 L₁ ≤
      G ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        (1 / (α 1 * μ) - 1) * (‖g (s x₀) x₀ (ω₀ 0)‖ ^ 2 / (2 * μ)) :=
    add_le_add (mul_le_mul_of_nonneg_right hG hsum_nn) hC0_le
  exact (le_add_of_nonneg_right hdist_nn).trans
    (hrate.trans (div_le_div_of_nonneg_right hnum_le hΛ_pos.le))

end CheckableBound

/-! ### 5. Tikhonov quadratic perturbation (`super-results.tex:399–405`, Remark 8) -/

section TikhonovPerturbation

/-- **Tikhonov quadratic perturbation `f̃₀(x) = f₀(x) + (ε / (2 D²)) ‖x - x₀‖²`
(`super-results.tex:401`)**. -/
def tikhonovPerturb {H : Type*} [NormedAddCommGroup H] (f₀ : H → ℝ) (ε D : ℝ) (x₀ x : H) : ℝ :=
  f₀ x + (ε / (2 * D ^ 2)) * ‖x - x₀‖ ^ 2

/-- Definitional unfolding of `tikhonovPerturb`. -/
theorem tikhonovPerturb_def {H : Type*} [NormedAddCommGroup H] (f₀ : H → ℝ) (ε D : ℝ) (x₀ x : H) :
    tikhonovPerturb f₀ ε D x₀ x = f₀ x + (ε / (2 * D ^ 2)) * ‖x - x₀‖ ^ 2 := rfl

/-- Evaluating `tikhonovPerturb` at `x₀` recovers `f₀ x₀`. -/
@[simp, grind =] theorem tikhonovPerturb_self {H : Type*} [NormedAddCommGroup H] (f₀ : H → ℝ)
    (ε D : ℝ) (x₀ : H) :
    tikhonovPerturb f₀ ε D x₀ x₀ = f₀ x₀ := by
  simp [tikhonovPerturb_def]

/-- **Minimum value bound under Tikhonov perturbation (`super-results.tex:402`)**:
for any global minimizer `xTildeOpt` of `tikhonovPerturb f₀ ε D x₀` and reference `xOpt`,
`tikhonovPerturb f₀ ε D x₀ xTildeOpt ≤ f₀ xOpt + ε * ‖xOpt - x₀‖² / (2 D²)`. -/
theorem tikhonovPerturb_min_le {H : Type*} [NormedAddCommGroup H] {f₀ : H → ℝ} {ε D : ℝ}
    {x₀ xTildeOpt xOpt : H} (hmin : IsMinOn (tikhonovPerturb f₀ ε D x₀) Set.univ xTildeOpt) :
    tikhonovPerturb f₀ ε D x₀ xTildeOpt ≤ f₀ xOpt + ε * ‖xOpt - x₀‖ ^ 2 / (2 * D ^ 2) := by
  refine (hmin (Set.mem_univ xOpt)).trans_eq ?_
  simp only [tikhonovPerturb_def]
  ring

/-- **Suboptimality transfer (`super-results.tex:402`)**: if `0 ≤ ε` and `xTildeOpt` globally
minimizes `tikhonovPerturb f₀ ε D x₀`, then for every `x : H`,
`f₀ x - f₀ xOpt ≤ (tikhonovPerturb f₀ ε D x₀ x - tikhonovPerturb f₀ ε D x₀ xTildeOpt) +
  ε * ‖xOpt - x₀‖² / (2 D²)`. -/
theorem suboptimality_le_of_tikhonovPerturb {H : Type*} [NormedAddCommGroup H] {f₀ : H → ℝ}
    {ε D : ℝ} (hε : 0 ≤ ε) {x₀ xTildeOpt xOpt : H}
    (hmin : IsMinOn (tikhonovPerturb f₀ ε D x₀) Set.univ xTildeOpt) (x : H) :
    f₀ x - f₀ xOpt ≤
      (tikhonovPerturb f₀ ε D x₀ x - tikhonovPerturb f₀ ε D x₀ xTildeOpt) +
        ε * ‖xOpt - x₀‖ ^ 2 / (2 * D ^ 2) := by
  have hm := tikhonovPerturb_min_le (xOpt := xOpt) hmin
  have hpen : 0 ≤ (ε / (2 * D ^ 2)) * ‖x - x₀‖ ^ 2 := by positivity
  simp only [tikhonovPerturb_def] at hm ⊢
  linarith

/-- **Remark 8 `ε`-minimizer transfer (`super-results.tex:402`)**: if `0 ≤ ε`, `xTildeOpt`
globally minimizes `tikhonovPerturb f₀ ε D x₀`, and `x` is an `ε`-minimizer of
`tikhonovPerturb f₀ ε D x₀`, then `f₀ x - f₀ xOpt ≤ (1 + ‖xOpt - x₀‖² / (2 D²)) * ε`. -/
theorem suboptimality_le_mul_eps_of_tikhonovPerturb {H : Type*} [NormedAddCommGroup H]
    {f₀ : H → ℝ} {ε D : ℝ} (hε : 0 ≤ ε) {x₀ xTildeOpt xOpt x : H}
    (hmin : IsMinOn (tikhonovPerturb f₀ ε D x₀) Set.univ xTildeOpt)
    (heps : tikhonovPerturb f₀ ε D x₀ x - tikhonovPerturb f₀ ε D x₀ xTildeOpt ≤ ε) :
    f₀ x - f₀ xOpt ≤ (1 + ‖xOpt - x₀‖ ^ 2 / (2 * D ^ 2)) * ε := by
  have h := suboptimality_le_of_tikhonovPerturb hε hmin (xOpt := xOpt) x
  linarith [show ε + ε * ‖xOpt - x₀‖ ^ 2 / (2 * D ^ 2) =
    (1 + ‖xOpt - x₀‖ ^ 2 / (2 * D ^ 2)) * ε by ring]

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- When `f₀` is convex on `Set.univ`, `tikhonovPerturb f₀ ε D x₀` is
`(ε / D²)`-strongly convex (`super-results.tex:404`). -/
theorem strongConvexOn_tikhonovPerturb {f₀ : H → ℝ} (hf₀ : ConvexOn ℝ Set.univ f₀)
    (ε D : ℝ) (x₀ : H) :
    StrongConvexOn Set.univ (ε / D ^ 2) (tikhonovPerturb f₀ ε D x₀) := by
  have hquad := strongConvexOn_quadAnchor (H := H) 0 (ε / D ^ 2) x₀
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hf₀.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := hquad.2 (mem_univ x) (mem_univ y) ha hb hab
  have hq : ∀ z : H, ε / (2 * D ^ 2) * ‖z - x₀‖ ^ 2 = (ε / D ^ 2) / 2 * ‖z - x₀‖ ^ 2 :=
    fun z ↦ by ring
  simp only [tikhonovPerturb_def, quadAnchor_def, zero_add, smul_eq_mul] at h1 h2 ⊢
  rw [hq x, hq y, hq (a • x + b • y)]
  linarith

/-- **Remark 8 Assumption C verification (`super-results.tex:404`)**:
for `M`-Lipschitz convex `f₀` (`m = 0`, `r = 0`) with deterministic subgradient `g₀ x ∈ ∂f₀(x)`
and minimizer `xTildeOpt` of `tikhonovPerturb f₀ ε D x₀`, `HasSubgradQuadGrowthAt` holds with
`L₀ = √(6 M²)` (`L₀² = 6 M²`) and `L₁ = 6 (ε / D²)` over `Measure.dirac ()`, without
`[CompleteSpace H]`. -/
theorem hasSubgradQuadGrowthAt_tikhonovPerturb {f₀ : H → ℝ} {g₀ : H → H} {M : ℝ≥0}
    {ε D : ℝ} (hε : 0 < ε) (hD : D ≠ 0) (hf₀_lip : LipschitzWith M f₀)
    (hf₀_conv : ConvexOn ℝ Set.univ f₀)
    (hg₀_sub : ∀ x : H, g₀ x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f₀ z : EReal)) x)
    {x₀ xTildeOpt : H} (hmin : IsMinOn (tikhonovPerturb f₀ ε D x₀) Set.univ xTildeOpt)
    (s : H → Fin 1) (x : H) :
    HasSubgradQuadGrowthAt (Measure.dirac ()) (fun _ ↦ tikhonovPerturb f₀ ε D x₀)
      (fun _ z (_ : Unit) ↦ g₀ z + (ε / D ^ 2) • (z - x₀)) (0 : H → EReal) s xTildeOpt 0
      (Real.sqrt (6 * (M : ℝ) ^ 2)) (6 * (ε / D ^ 2)) x := by
  let f₁ : H → ℝ := f₀
  let f₂ : H → ℝ := fun z ↦ (ε / (2 * D ^ 2)) * ‖z - x₀‖ ^ 2
  let grad₂ : H → H := fun z ↦ (ε / D ^ 2) • (z - x₀)
  have hf₂_eq : f₂ = quadAnchor 0 (ε / D ^ 2) x₀ := by
    ext w; simp only [f₂, quadAnchor_def, zero_add]; ring
  have hf₂_sm : TauCeti.HasLipschitzGrad (ε / D ^ 2) f₂ grad₂ := by
    refine ⟨by positivity, fun z ↦ ?_, fun z w ↦ ?_⟩
    · rw [hf₂_eq]
      refine (hasFDerivAt_quadAnchor 0 (ε / D ^ 2) x₀ z).congr_fderiv ?_
      ext u; simp [grad₂, innerSL_apply_apply]
    · simp only [grad₂, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ ε / D ^ 2), le_refl]
  have hf₂_conv : ConvexOn ℝ Set.univ f₂ := by
    rw [hf₂_eq]
    exact (strongConvexOn_quadAnchor 0 (ε / D ^ 2) x₀).convexOn (fun _ ↦ by positivity)
  have h0_sub : (0 : H) ∈ TauCeti.subdifferential (innerₗ H)
      (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) xTildeOpt := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    simp only [innerₗ_apply_apply, inner_zero_right, add_zero, f₁, f₂]
    have hm : tikhonovPerturb f₀ ε D x₀ xTildeOpt ≤ tikhonovPerturb f₀ ε D x₀ z :=
      hmin (Set.mem_univ z)
    simp only [tikhonovPerturb_def] at hm
    linarith
  let m0 : H → ℝ := smoothSplitMinorant f₁ f₂ grad₂ xTildeOpt 0 0
  have hm0_min : IsMinOn m0 Set.univ xTildeOpt := by
    have hm0_conv : ConvexOn ℝ Set.univ m0 := by
      refine ⟨convex_univ, fun z _ w _ a b ha hb hab ↦ ?_⟩
      have hq := hf₂_conv.2 (mem_univ z) (mem_univ w) ha hb hab
      simp only [m0, smoothSplitMinorant_def, smul_eq_mul, add_zero] at hq ⊢
      have hlin : ⟪(0 : H) - grad₂ xTildeOpt, a • z + b • w - xTildeOpt⟫_ℝ =
          a * ⟪(0 : H) - grad₂ xTildeOpt, z - xTildeOpt⟫_ℝ +
            b * ⟪(0 : H) - grad₂ xTildeOpt, w - xTildeOpt⟫_ℝ := by
        have hcomb : a • z + b • w - xTildeOpt = a • (z - xTildeOpt) + b • (w - xTildeOpt) := by
          calc a • z + b • w - xTildeOpt
              = a • z + b • w - (a + b) • xTildeOpt := by rw [hab, one_smul]
            _ = a • (z - xTildeOpt) + b • (w - xTildeOpt) := by module
        rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hca : a * f₁ xTildeOpt + b * f₁ xTildeOpt = f₁ xTildeOpt := by
        rw [← add_mul, hab, one_mul]
      linarith
    have hm0_fd : HasFDerivAt m0 (innerSL ℝ (0 : H)) xTildeOpt := by
      have hlin : HasFDerivAt (fun z : H ↦ ⟪(0 : H) - grad₂ xTildeOpt, z - xTildeOpt⟫_ℝ)
          (innerSL ℝ ((0 : H) - grad₂ xTildeOpt)) xTildeOpt :=
        ((innerSL ℝ ((0 : H) - grad₂ xTildeOpt)).hasFDerivAt.comp xTildeOpt
          ((hasFDerivAt_id xTildeOpt).sub_const xTildeOpt)).congr_fderiv
          (ContinuousLinearMap.comp_id _)
      have htot := (((hf₂_sm.hasFDerivAt xTildeOpt).add_const (f₁ xTildeOpt)).add hlin).add_const 0
      refine htot.congr_fderiv ?_
      ext u; simp
    intro z _
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) m0).1
      (mem_subdifferential_of_convexOn_of_hasFDerivAt hm0_conv hm0_fd) z
    simp only [innerₗ_apply_apply, inner_zero_right, add_zero] at hsub
    exact hsub
  have hm0_sm : TauCeti.HasLipschitzGrad (ε / D ^ 2) m0 (fun z ↦ grad₂ z + (0 - grad₂ xTildeOpt)) :=
    hasLipschitzGrad_smoothSplitMinorant f₁ hf₂_sm xTildeOpt 0 0
  have hgrad_sq := hm0_sm.norm_grad_sq_le_two_mul_sub_of_isMin hm0_min x
  have hm0_le : m0 x ≤ tikhonovPerturb f₀ ε D x₀ x := by
    have hle := smoothSplitMinorant_le_of_convexOn (n_y := (0 : H)) 0 hf₀_conv
      (hf₂_sm.hasFDerivAt xTildeOpt) (by simpa only [sub_zero] using h0_sub) x
    simpa only [m0, f₁, f₂, tikhonovPerturb_def, add_zero, inner_zero_left] using hle
  have hm0_self : m0 xTildeOpt = tikhonovPerturb f₀ ε D x₀ xTildeOpt := by
    simp only [m0, smoothSplitMinorant_self, add_zero, f₁, f₂, tikhonovPerturb_def]
    ring
  have hg_sub_x : g₀ x + grad₂ x ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f₀).1 (hg₀_sub x) w
    have h2 := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f₂).1
      (mem_subdifferential_of_convexOn_of_hasFDerivAt hf₂_conv (hf₂_sm.hasFDerivAt x)) w
    simp only [innerₗ_apply_apply] at h1 h2 ⊢
    rw [inner_add_right]
    linarith
  have hx_norm : ‖(g₀ x + grad₂ x) - grad₂ x‖ ≤ (M : ℝ) :=
    norm_sub_grad_le_of_lipschitzWith hf₀_lip (hf₂_sm.hasFDerivAt x) hg_sub_x
  have hy_norm : ‖(0 : H) - grad₂ xTildeOpt‖ ≤ (M : ℝ) :=
    norm_sub_grad_le_of_lipschitzWith hf₀_lip (hf₂_sm.hasFDerivAt xTildeOpt) h0_sub
  have h3 : ∀ a b c : H, ‖a + b - c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 :=
    fun a b c ↦ by
      have hsq : ‖a + b - c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ c).trans (add_le_add (norm_add_le a b) le_rfl)) 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
  have hbd : ‖g₀ x + grad₂ x‖ ^ 2 ≤
      Real.sqrt (6 * (M : ℝ) ^ 2) ^ 2 +
        6 * (ε / D ^ 2) * (tikhonovPerturb f₀ ε D x₀ x - tikhonovPerturb f₀ ε D x₀ xTildeOpt) := by
    have hsplit : g₀ x + grad₂ x = (grad₂ x + (0 - grad₂ xTildeOpt)) +
        ((g₀ x + grad₂ x) - grad₂ x) - ((0 : H) - grad₂ xTildeOpt) := by abel
    have h3_app : ‖g₀ x + grad₂ x‖ ^ 2 ≤
        3 * ‖grad₂ x + (0 - grad₂ xTildeOpt)‖ ^ 2 + 3 * ‖(g₀ x + grad₂ x) - grad₂ x‖ ^ 2 +
          3 * ‖(0 : H) - grad₂ xTildeOpt‖ ^ 2 := by
      calc ‖g₀ x + grad₂ x‖ ^ 2
          = ‖(grad₂ x + (0 - grad₂ xTildeOpt)) + ((g₀ x + grad₂ x) - grad₂ x) -
              ((0 : H) - grad₂ xTildeOpt)‖ ^ 2 := by rw [← hsplit]
        _ ≤ _ := h3 _ _ _
    have hx_sq : ‖(g₀ x + grad₂ x) - grad₂ x‖ ^ 2 ≤ (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
    have hy_sq : ‖(0 : H) - grad₂ xTildeOpt‖ ^ 2 ≤ (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hy_norm 2
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [show (0 : ℝ) ≤ ε / D ^ 2 by positivity]
  refine ⟨by positivity, fun _ ↦ ⟨integrable_const _, ?_⟩,
    fun hs_ne ↦ absurd (Fin.eq_zero (s x)) hs_ne⟩
  simpa only [add_zero, integral_const, probReal_univ, one_smul, switchGap_zero,
    relaxedObj_def, Pi.zero_apply, EReal.toReal_zero, inner_zero_left, sub_zero] using hbd

/-- **Remark 8 finite blowup sum (`super-results.tex:404`)**:
for `tikhonovPerturb f₀ ε D x₀` with `L₁ = 6 μ`, `μ = ε / D²`, and linear stepsizes
`α_k = 2 / (μ (k + 2))`, `1 < 6 μ α_k` holds iff `k < 10`, so `blowupConst` reduces to the
10-term finite sum `∑ k < 10, (k + 1) * (12 / (k + 2) - 1) * (f̃₀(x_k) - f̃₀(xTildeOpt))`. -/
theorem blowupConst_tikhonovPerturb_eq_sum {f₀ : H → ℝ} {g₀ : H → H} {ε D : ℝ}
    (hε : 0 < ε) (hD : D ≠ 0) {x₀ xTildeOpt : H} :
    let P := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let f : Fin 1 → H → ℝ := fun _ ↦ tikhonovPerturb f₀ ε D x₀
    let g : Fin 1 → H → Unit → H := fun _ z _ ↦ g₀ z + (ε / D ^ 2) • (z - x₀)
    let s : H → Fin 1 := fun _ ↦ 0
    let μ := ε / D ^ 2
    let α : ℕ → ℝ := fun k ↦ 2 / (μ * ((k : ℝ) + 2))
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    blowupConst P f g 0 s α lam x₀ xTildeOpt 0 xTildeOpt 0 (6 * μ) =
      ∑ k ∈ Finset.range 10, ((k : ℝ) + 1) * (12 / ((k : ℝ) + 2) - 1) *
        (tikhonovPerturb f₀ ε D x₀ (primalIter 0 g s α x₀ (fun _ ↦ ()) k) -
          tikhonovPerturb f₀ ε D x₀ xTildeOpt) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
  let f : Fin 1 → H → ℝ := fun _ ↦ tikhonovPerturb f₀ ε D x₀
  let g : Fin 1 → H → Unit → H := fun _ z _ ↦ g₀ z + (ε / D ^ 2) • (z - x₀)
  let s : H → Fin 1 := fun _ ↦ 0
  let μ := ε / D ^ 2
  let α : ℕ → ℝ := fun k ↦ 2 / (μ * ((k : ℝ) + 2))
  let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hμ : 0 < μ := div_pos hε (sq_pos_of_ne_zero hD)
  have hmul_eq : ∀ k : ℕ, (6 * μ) * α k = 12 / ((k : ℝ) + 2) := fun k ↦ by
    dsimp only [α]
    field_simp [hμ.ne']
    ring
  have hlt_iff : ∀ k : ℕ, 1 < (6 * μ) * α k ↔ k < 10 := fun k ↦ by
    rw [hmul_eq k, one_lt_div (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    constructor <;> intro hk
    · exact_mod_cast (by linarith : (k : ℝ) < 10)
    · have hk' : (k : ℝ) < 10 := by exact_mod_cast hk
      linarith
  have hbdd : BddAbove {k : ℕ | 1 < (6 * μ) * α k} :=
    ⟨9, fun k hk ↦ Nat.lt_succ_iff.1 ((hlt_iff k).1 hk)⟩
  have hcut : divergenceCutoff (6 * μ) α = 9 := by
    classical
    rw [divergenceCutoff_def, ite_eq_left_iff.2 (fun h ↦ absurd hbdd h)]
    refine le_antisymm ?_ (le_csSup hbdd ((hlt_iff 9).2 (by decide)))
    exact csSup_le ⟨0, (hlt_iff 0).2 (by decide)⟩ fun k hk ↦
      Nat.lt_succ_iff.1 ((hlt_iff k).1 hk)
  rw [blowupConst_eq_sum_range_of_bddAbove P f g 0 s α lam x₀ xTildeOpt 0 xTildeOpt 0 hbdd, hcut]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : 1 < (6 * μ) * α k := (hlt_iff k).2 (Finset.mem_range.1 hk)
  rw [blowupTerm_def, hmul_eq k, max_eq_left (sub_pos.2 (hmul_eq k ▸ hlt)).le]
  simp_rw [show ∀ ω : ℕ → Unit, ω = fun _ ↦ () from fun ω ↦ Subsingleton.elim ω _,
    integral_const, probReal_univ, one_smul]
  simp only [lam, s, switchGap_zero, relaxedObj_def, f, g, α, μ, Pi.zero_apply,
    EReal.toReal_zero, add_zero, inner_zero_left, max_self]

/-- **Remark 8 `O(M² D² / (ε T))` rate for Tikhonov-perturbed optimization
(`super-results.tex:404`)**:
applying the linear schedule `α_k = 2 D² / (ε (k + 2))`, `λ_k = k + 1` to
`tikhonovPerturb f₀ ε D x₀` yields
`primalGap_T + dualGap_T + (ε / (2 D²)) * ‖x_T - xTildeOpt‖² ≤
  24 M² D² / (ε (T + 1)) + 2 C₀ / (T (T + 1))` for all `0 < T` (without `[CompleteSpace H]`). -/
theorem primalDual_rate_tikhonovPerturb_linear {f₀ : H → ℝ} {g₀ : H → H} {M : ℝ≥0} {ε D : ℝ}
    (hε : 0 < ε) (hD : D ≠ 0) (hf₀_lip : LipschitzWith M f₀)
    (hf₀_conv : ConvexOn ℝ Set.univ f₀)
    (hg₀_sub : ∀ x : H, g₀ x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f₀ z : EReal)) x)
    {x₀ xTildeOpt : H} (hmin : IsMinOn (tikhonovPerturb f₀ ε D x₀) Set.univ xTildeOpt)
    {T : ℕ} (hT : 0 < T) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let f : Fin 1 → H → ℝ := fun _ ↦ tikhonovPerturb f₀ ε D x₀
    let g : Fin 1 → H → Unit → H := fun _ z _ ↦ g₀ z + (ε / D ^ 2) • (z - x₀)
    let s : H → Fin 1 := fun _ ↦ 0
    let ω₀ : ℕ → Unit := fun _ ↦ ()
    let μ := ε / D ^ 2
    let α : ℕ → ℝ := fun k ↦ 2 / (μ * ((k : ℝ) + 2))
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let C₀ := blowupConst P f g 0 s α lam x₀ xTildeOpt 0 xTildeOpt 0 (6 * μ)
    primalGap (f 0) 0 s lam (primalIter 0 g s α x₀ ω₀) xTildeOpt 0 T +
        dualGap f g 0 s lam μ (primalIter 0 g s α x₀ ω₀)
          (primalRegSubgrad 0 g s α x₀ ω₀) ω₀ xTildeOpt T +
        (μ / 2) * ‖primalIter 0 g s α x₀ ω₀ T - xTildeOpt‖ ^ 2 ≤
      24 * (M : ℝ) ^ 2 * D ^ 2 / (ε * ((T : ℝ) + 1)) + 2 * C₀ / ((T : ℝ) * ((T : ℝ) + 1)) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
  let f : Fin 1 → H → ℝ := fun _ ↦ tikhonovPerturb f₀ ε D x₀
  let g : Fin 1 → H → Unit → H := fun _ z _ ↦ g₀ z + (ε / D ^ 2) • (z - x₀)
  let s : H → Fin 1 := fun _ ↦ 0
  let ω₀ : ℕ → Unit := fun _ ↦ ()
  let μ := ε / D ^ 2
  let α : ℕ → ℝ := fun k ↦ 2 / (μ * ((k : ℝ) + 2))
  let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hμ : 0 < μ := div_pos hε (sq_pos_of_ne_zero hD)
  have hf_sc : IsUniformlyStronglyConvex f μ :=
    fun _ ↦ strongConvexOn_tikhonovPerturb hf₀_conv ε D x₀
  have hopt : IsConstrainedOpt f 0 xTildeOpt := ⟨fun j ↦ Fin.elim0 j, by simp, by simp,
    fun z _ ↦ by simpa using EReal.coe_le_coe_iff.2 (hmin (Set.mem_univ z))⟩
  have hC : HasSubgradQuadGrowth (Measure.dirac ()) f g 0 s xTildeOpt 0
      (Real.sqrt (6 * (M : ℝ) ^ 2)) (6 * μ) α x₀ :=
    fun k ξ ↦ hasSubgradQuadGrowthAt_tikhonovPerturb hε hD hf₀_lip hf₀_conv hg₀_sub hmin s _
  have hbdd : BddAbove {k : ℕ | 1 < (6 * μ) * α k} :=
    bddAbove_cutoff_of_tendsto_zero (by
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun k : ℕ ↦ μ * ((k : ℝ) + 2)) atTop atTop :=
        Tendsto.const_mul_atTop hμ h1
      simpa [α, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h2))
      (6 * μ)
  have hg_sub : ∀ (i : Fin 1) (x : H),
      g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x := by
    intro i x; rw [Fin.eq_zero i]
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f₀).1 (hg₀_sub x) w
    have hfd := hasFDerivAt_quadAnchor 0 μ x₀ x
    have h2 := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (quadAnchor 0 μ x₀)).1
      (mem_subdifferential_of_convexOn_of_hasFDerivAt
        ((strongConvexOn_quadAnchor 0 μ x₀).convexOn (fun _ ↦ by positivity)) hfd) w
    simp only [innerₗ_apply_apply, quadAnchor_def, zero_add] at h1 h2 ⊢
    dsimp only [g]
    rw [inner_add_right]
    have hq1 : (ε / (2 * D ^ 2)) * ‖w - x₀‖ ^ 2 = μ / 2 * ‖w - x₀‖ ^ 2 := by dsimp [μ]; ring
    have hq2 : (ε / (2 * D ^ 2)) * ‖x - x₀‖ ^ 2 = μ / 2 * ‖x - x₀‖ ^ 2 := by dsimp [μ]; ring
    dsimp only [f, tikhonovPerturb_def]
    linarith
  have hrate := primalDual_rate_linear_unconstrained_det_zero_reg
    (xSL := xTildeOpt) (nSL := 0) ω₀ hμ hf_sc (isSwitchingMap_zero f s) (fun _ _ _ _ ↦ rfl)
    hg_sub hopt hC hbdd hT
  dsimp only [P, f, g, s, ω₀, μ, α, lam] at hrate ⊢
  refine hrate.trans_eq ?_
  have hsq : Real.sqrt (6 * (M : ℝ) ^ 2) ^ 2 = 6 * (M : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  rw [hsq]
  have hT1 : (T : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hε.ne', hD, hT1]
  ring

end TikhonovPerturbation

end Papers.arxiv_2305_17323
end
end

