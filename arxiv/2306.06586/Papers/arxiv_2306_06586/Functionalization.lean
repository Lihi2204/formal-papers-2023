module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukun Yue, "Two novel numerical methods for
   gradient flows: generalizations of the Invariant Energy Quadratization method",
   arXiv:2306.06586 (v1), https://arxiv.org/abs/2306.06586. Original paper copyright (c) 2023
   Yukun Yue, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/
public import Papers.arxiv_2306_06586.GradientFlow

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Invariant Energy Functionalization for Gradient Flows

This module formalizes Section 3 (*Invariant Energy Functionalization*) of Yukun Yue, *"Two novel
numerical methods for gradient flows: generalizations of the Invariant Energy Quadratization
method"* (`arXiv:2306.06586v1`), covering the continuous IEF system and modified-energy dissipation
law, the semi-discrete linear IEF scheme and Schur elimination, discrete energy stability,
cumulative potential dissipation bounds and `[0, 2π]²` sharpness counterexamples, and the
odd-monomial family `g(r) = r^(2k + 1)` with exact IEQ recovery at `k = 0`.

## Main declarations

- `iefProduct`, `hasDerivAt_iefProduct`, `deriv_iefProduct`, `iefModifiedEnergy`,
  `iefModifiedEnergy_eq_unitFreeEnergy_add`, `iefModifiedEnergy_self_eq_ieqModifiedEnergy`,
  `IsIEFFlowSolution`, `ief_chain_rule_factor`, `isIEFFlowSolution_iff_isUnitGradientFlowSolution`,
  `hasDerivAt_iefModifiedEnergy_of_isIEFFlowSolution`,
  `deriv_iefModifiedEnergy_nonpos_of_isIEFFlowSolution`, `hasDerivAt_iefModifiedEnergy_l2FlowOp`,
  `hasDerivAt_iefModifiedEnergy_hMinusOneFlowOp`.
- `IsIEFStep`, `IsIEFStep.mu_eq_linear`, `isIEFStep_iff_eliminated`,
  `iefModifiedEnergy_sub_eq_of_isIEFStep`, `iefModifiedEnergy_sub_le_mul_integral_of_isIEFStep`,
  `iefModifiedEnergy_le_of_isIEFStep`, `IsIEFTrajectory`, `ief_cumulative_dissipation_le_sub`,
  `ief_cumulative_dissipation_hMinusOneFlowOp_le_sub`, `ief_cumulative_dissipation_l2FlowOp_le_sub`,
  `ief_cumulative_dissipation_le_init_of_nonneg`,
  `ief_cumulative_dissipation_hMinusOneFlowOp_le_init_of_nonneg`,
  `ief_cumulative_dissipation_l2FlowOp_le_init_of_nonneg`.
- `iefMonomial`, `iefMonomialProd`, `iefMonomialProd_eq_pow`, `hasDerivAt_iefMonomial`,
  `deriv_iefMonomial`, `deriv_iefMonomial_nonneg`, `strictMonoOn_iefMonomialProd`,
  `bijOn_iefMonomialProd_Ici_zero`, `iefMonomialAux`, `iefMonomialWeight`, `iefMonomialAux_pos`,
  `iefMonomialProd_iefMonomialAux`, `deriv_iefMonomialProd_mul_iefMonomialWeight`,
  `hasDerivAt_iefMonomialAux`, `IsIEFMonomialStep`, `isIEFStep_iefMonomial_iff_isIEFMonomialStep`,
  `isIEFStep_iefMonomial_zero_iff_isIEQStepWithWeight`,
  `IsIEFTrajectory.g_eq_r_of_iefMonomial_zero`,
  `IsIEFTrajectory.iefModifiedEnergy_nonneg_of_iefMonomial_zero`,
  `ief_monomial_zero_cumulative_dissipation_le_init`, `ief_cor32_monomial_k3_l2_counterexample`,
  `ief_cor32_unshifted_index_sinCos_counterexample`.

## Source correspondence

- `arXiv:2306.06586v1`, Section 3.1, eqs. (3.1a)–(3.1d), (3.2) (`main.tex:405–435`): `iefProduct`,
  `iefModifiedEnergy`, `IsIEFFlowSolution`, `isIEFFlowSolution_iff_isUnitGradientFlowSolution`,
  `hasDerivAt_iefModifiedEnergy_of_isIEFFlowSolution`.
- `arXiv:2306.06586v1`, Section 3.2, eqs. (3.3a)–(3.3d), (3.4) (`main.tex:436–530`): `IsIEFStep`,
  `IsIEFStep.mu_eq_linear`,
  `iefModifiedEnergy_le_of_isIEFStep`, `IsIEFTrajectory`, `ief_cumulative_dissipation_le_sub`,
  `ief_cumulative_dissipation_le_init_of_nonneg`, `ief_cor32_monomial_k3_l2_counterexample`,
  `ief_cor32_unshifted_index_sinCos_counterexample`.
- `arXiv:2306.06586v1`, Section 3.3, eqs. (3.7), (3.8a)–(3.8d), (3.9) (`main.tex:531–599`):
  `iefMonomial`, `iefMonomialProd`, `bijOn_iefMonomialProd_Ici_zero`, `iefMonomialAux`,
  `iefMonomialWeight`, `IsIEFMonomialStep`, `isIEFStep_iefMonomial_iff_isIEFMonomialStep`,
  `isIEFStep_iefMonomial_zero_iff_isIEQStepWithWeight`,
  `ief_monomial_zero_cumulative_dissipation_le_init`.

## Formalization Notes

- Statement discrepancy in `arXiv:2306.06586v1`, Corollary 3.2 (`main.tex:515–529`): (1)
  telescoping gives `≤ -Ê^N + Ê^0` unconditionally (`ief_cumulative_dissipation_le_sub`), whereas
  `-Ê^N + Ê^0 ≤ Ê^0` requires `0 ≤ Ê^N` (`ief_cumulative_dissipation_le_init_of_nonneg`),
  automatic at `k = 0` (`ief_monomial_zero_cumulative_dissipation_le_init`) but violated for
  `g(r) = r^7` (`k = 3`, `main.tex:532, 795`) with `doubleWellPotential`, `A₁ = 55 / 64`, and
  `𝒢 = -I` (`ief_cor32_monomial_k3_l2_counterexample`); (2) eqs. (3.3a)–(3.3d) determine
  `μ^{n+1}` for `0 ≤ n < N` rather than `μ^0` (`main.tex:483, 570–575`), and including `n = 0`
  with `μ^0 = -Δ φ^0` on `φ^0 = sinCosMode2D` violates `≤ Ê^0` for both `𝒢 = -I` and `𝒢 = Δ`
  (`ief_cor32_unshifted_index_sinCos_counterexample`).
- Formalization notes on minor notation typos (`arXiv:2306.06586v1`, `main.tex:407, 458`):
  `main.tex:407` writes `A` once for `A₁`, and `main.tex:458` writes `δr / δQ` for `δr / δφ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06586

open Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis.PDE
  PeriodicBoxGreen Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Continuous IEF Reformulation and Modified Energy Dissipation -/

section ContinuousIEF

variable {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
  {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)} {g_aux : ℝ → ℝ}
  {φ μ r g dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t t₀ : ℝ}

/-- Scalar product auxiliary function `s(r) = r * g(r)`. -/
@[expose]
def iefProduct (g : ℝ → ℝ) (r : ℝ) : ℝ := r * g r
theorem iefProduct_def (g : ℝ → ℝ) : iefProduct g = fun r ↦ r * g r := rfl
@[simp, grind =] theorem iefProduct_apply (g : ℝ → ℝ) (r : ℝ) : iefProduct g r = r * g r := rfl

/-- Product-rule `HasDerivAt` for `iefProduct g`. -/
theorem hasDerivAt_iefProduct {g : ℝ → ℝ} {g' r : ℝ} (hg : HasDerivAt g g' r) :
    HasDerivAt (iefProduct g) (r * g' + g r) r := by
  rw [iefProduct_def]
  exact ((hasDerivAt_id r).fun_mul hg).congr_deriv (by dsimp only [id_eq]; ring)

/-- Pointwise `deriv` formula `deriv (iefProduct g) r = r * deriv g r + g r` when `g` is
differentiable at `r`. -/
theorem deriv_iefProduct {g : ℝ → ℝ} {r : ℝ} (hg : DifferentiableAt ℝ g r) :
    deriv (iefProduct g) r = r * deriv g r + g r := (hasDerivAt_iefProduct hg.hasDerivAt).deriv

/-- Modified free energy `(1 / 2) * ∫ ‖spatialGrad φ x‖² + ∫ g x * r x` on `euclideanBox a b`. -/
@[expose]
def iefModifiedEnergy (a b : EuclideanSpace ℝ (Fin d))
    (φ r g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) + ∫ x in euclideanBox a b, g x * r x
theorem iefModifiedEnergy_def (a b : EuclideanSpace ℝ (Fin d))
    (φ r g : EuclideanSpace ℝ (Fin d) → ℝ) :
    iefModifiedEnergy a b φ r g = (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) +
      ∫ x in euclideanBox a b, g x * r x := rfl

/-- Consistency of `iefModifiedEnergy` with `unitFreeEnergy` when `r x * g x = F(φ x) + A₁`. -/
theorem iefModifiedEnergy_eq_unitFreeEnergy_add (a b : EuclideanSpace ℝ (Fin d)) {F : ℝ → ℝ}
    (hF : Continuous F) {A₁ : ℝ} {φ r g : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hinv : ∀ x ∈ euclideanBox a b, r x * g x = F (φ x) + A₁) :
    iefModifiedEnergy a b φ r g = unitFreeEnergy a b F φ + A₁ * volume.real (euclideanBox a b) := by
  have hcpt := isCompact_euclideanBox a b
  have hintF : IntegrableOn (fun x ↦ F (φ x)) (euclideanBox a b) volume :=
    (hF.comp hφ.continuous).continuousOn.integrableOn_compact hcpt
  have hintA : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ A₁) (euclideanBox a b) volume :=
    integrableOn_const hcpt.measure_lt_top.ne
  have hprod_eq : ∫ x in euclideanBox a b, g x * r x = ∫ x in euclideanBox a b, (F (φ x) + A₁) :=
    setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x hx ↦ by
      rw [mul_comm, hinv x hx]
  rw [iefModifiedEnergy_def, unitFreeEnergy_def, hprod_eq, integral_add hintF hintA,
    setIntegral_const, smul_eq_mul, mul_comm (volume.real _), add_assoc]

/-- When `g = r`, `iefModifiedEnergy a b φ r r` coincides with `ieqModifiedEnergy a b φ r`. -/
theorem iefModifiedEnergy_self_eq_ieqModifiedEnergy (a b : EuclideanSpace ℝ (Fin d))
    (φ r : EuclideanSpace ℝ (Fin d) → ℝ) :
    iefModifiedEnergy a b φ r r = ieqModifiedEnergy a b φ r := by
  rw [iefModifiedEnergy_def, ieqModifiedEnergy_def]; simp_rw [← sq]

/-- Scalar chain-rule factorization `(r_aux φ₀ * deriv g_aux (r_aux φ₀) + g_aux (r_aux φ₀)) * r' =
f₀` whenever `y ↦ iefProduct g_aux (r_aux y)` agrees locally with `y ↦ F y + A₁` near `φ₀`. -/
theorem ief_chain_rule_factor {F g_aux r_aux : ℝ → ℝ} {A₁ φ₀ f₀ r' : ℝ}
    (hF : HasDerivAt F f₀ φ₀) (hr : HasDerivAt r_aux r' φ₀)
    (hg : DifferentiableAt ℝ g_aux (r_aux φ₀))
    (hinv : (fun y ↦ iefProduct g_aux (r_aux y)) =ᶠ[𝓝 φ₀] fun y ↦ F y + A₁) :
    (r_aux φ₀ * deriv g_aux (r_aux φ₀) + g_aux (r_aux φ₀)) * r' = f₀ :=
  (((hasDerivAt_iefProduct hg.hasDerivAt).comp φ₀ hr).congr_of_eventuallyEq hinv.symm).unique
    (hF.add_const A₁)

/-- Continuous four-equation Invariant Energy Functionalization gradient-flow system at time `t`. -/
@[expose]
def IsIEFFlowSolution (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (g_aux : ℝ → ℝ) (φ μ r g dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : Prop :=
  ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧
    μ t x = -Δ (φ t) x + (r t x * deriv g_aux (r t x) + g t x) * dr_dφ t x ∧
    deriv (fun s ↦ r s x) t = dr_dφ t x * deriv (fun s ↦ φ s x) t ∧
    deriv (fun s ↦ g s x) t = deriv g_aux (r t x) * deriv (fun s ↦ r s x) t
theorem isIEFFlowSolution_def (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (g_aux : ℝ → ℝ) (φ μ r g dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    IsIEFFlowSolution G g_aux φ μ r g dr_dφ t = ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧
      μ t x = -Δ (φ t) x + (r t x * deriv g_aux (r t x) + g t x) * dr_dφ t x ∧
      deriv (fun s ↦ r s x) t = dr_dφ t x * deriv (fun s ↦ φ s x) t ∧
      deriv (fun s ↦ g s x) t = deriv g_aux (r t x) * deriv (fun s ↦ r s x) t := rfl
@[simp, grind =] theorem isIEFFlowSolution_iff :
    IsIEFFlowSolution G g_aux φ μ r g dr_dφ t ↔ ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧
      μ t x = -Δ (φ t) x + (r t x * deriv g_aux (r t x) + g t x) * dr_dφ t x ∧
      deriv (fun s ↦ r s x) t = dr_dφ t x * deriv (fun s ↦ φ s x) t ∧
      deriv (fun s ↦ g s x) t = deriv g_aux (r t x) * deriv (fun s ↦ r s x) t := Iff.rfl

/-- Every continuous IEF solution satisfying `g(t, x) = g_aux(r(t, x))` and
`(r * g'(r) + g_aux(r)) * dr_dφ = f(φ)` solves `IsUnitGradientFlowSolution`. -/
theorem IsIEFFlowSolution.isUnitGradientFlowSolution {f : ℝ → ℝ}
    (hief : IsIEFFlowSolution G g_aux φ μ r g dr_dφ t) (hg : ∀ x, g t x = g_aux (r t x))
    (hf : ∀ x, (r t x * deriv g_aux (r t x) + g_aux (r t x)) * dr_dφ t x = f (φ t x)) :
    IsUnitGradientFlowSolution G f φ μ t := fun x ↦
  ⟨(hief x).1, by rw [(hief x).2.1, hg x, hf x]⟩

/-- **Equivalence between `IsIEFFlowSolution` and `IsUnitGradientFlowSolution`** when
`r(s, x) = r_aux(φ(s, x))`, `g(s, x) = g_aux(r(s, x))`, and the chain-rule factorization holds. -/
theorem isIEFFlowSolution_iff_isUnitGradientFlowSolution {r_aux f : ℝ → ℝ}
    (hr : ∀ s x, r s x = r_aux (φ s x)) (hg : ∀ s x, g s x = g_aux (r s x))
    (hr_deriv : ∀ x, HasDerivAt r_aux (dr_dφ t x) (φ t x))
    (hg_diff : ∀ x, DifferentiableAt ℝ g_aux (r t x))
    (hφ_diff : ∀ x, DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hf : ∀ x, (r t x * deriv g_aux (r t x) + g_aux (r t x)) * dr_dφ t x = f (φ t x)) :
    IsIEFFlowSolution G g_aux φ μ r g dr_dφ t ↔ IsUnitGradientFlowSolution G f φ μ t := by
  refine ⟨fun hief ↦ hief.isUnitGradientFlowSolution (hg t) hf, fun hgf x ↦ ?_⟩
  obtain ⟨hφ_t, hμ_t⟩ := hgf x
  have hr_has : HasDerivAt (fun s ↦ r s x) (dr_dφ t x * deriv (fun s ↦ φ s x) t) t := by
    rw [show (fun s ↦ r s x) = r_aux ∘ fun s ↦ φ s x from funext fun s ↦ hr s x]
    exact (hr_deriv x).comp t (hφ_diff x).hasDerivAt
  have hg_has : HasDerivAt (fun s ↦ g s x) (deriv g_aux (r t x) * deriv (fun s ↦ r s x) t) t := by
    rw [show (fun s ↦ g s x) = g_aux ∘ fun s ↦ r s x from funext fun s ↦ hg s x]
    exact (hg_diff x).hasDerivAt.comp t hr_has.differentiableAt.hasDerivAt
  exact ⟨hφ_t, by rw [hμ_t, hg t x, hf x], hr_has.deriv, hg_has.deriv⟩

private lemma continuous_deriv_time_of_contDiff_one'
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) (t₀ : ℝ) :
    Continuous (fun x ↦ deriv (fun s ↦ u s x) t₀) := by
  have hEq : (fun x ↦ deriv (fun s ↦ u s x) t₀) = fun x ↦
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))))
        (fderiv ℝ (Function.uncurry u) (t₀, x)) := funext fun x ↦ by
    have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t₀ :=
      (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const x t₀)
    have hc : HasDerivAt (fun s ↦ u s x) (fderiv ℝ (Function.uncurry u) (t₀, x) (1, 0)) t₀ := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
        ((hu.differentiable one_ne_zero (t₀, x)).hasFDerivAt.comp t₀ hinl).hasDerivAt
    exact hc.deriv
  rw [hEq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp
    ((hu.fderiv_right (m := 0) le_rfl).continuous.comp (continuous_const.prodMk continuous_id))

/-- **Continuous IEF modified-energy rate identity**: along a `C²` space-time box-periodic `φ` and
`C¹` space-time `r, g` solving `IsIEFFlowSolution`, the modified energy has time derivative
`∫ x in euclideanBox a b, G (μ t₀) x * μ t₀ x` at `t₀`. -/
theorem hasDerivAt_iefModifiedEnergy_of_isIEFFlowSolution (hab : ∀ i, a i ≤ b i)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_per : ∀ t, IsBoxPeriodic a b (φ t))
    (hr : ContDiff ℝ 1 (Function.uncurry r)) (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hsol : IsIEFFlowSolution G g_aux φ μ r g dr_dφ t₀) :
    HasDerivAt (fun t ↦ iefModifiedEnergy a b (φ t) (r t) (g t))
      (∫ x in euclideanBox a b, G (μ t₀) x * μ t₀ x) t₀ := by
  have hd_sum := (hasDerivAt_half_integral_norm_spatialGrad_sq_euclideanBox hab hφ hφ_per
    t₀).fun_add (hasDerivAt_integral_mul_euclideanBox hab hg hr t₀)
  have hdt_φ := continuous_deriv_time_of_contDiff_one' (hφ.of_le (by norm_num)) t₀
  have hdt_r := continuous_deriv_time_of_contDiff_one' hr t₀
  have hdt_g := continuous_deriv_time_of_contDiff_one' hg t₀
  have hφt₀_cd : ContDiff ℝ 2 (φ t₀) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hrt₀_cont : Continuous (r t₀) := hr.continuous.comp (continuous_const.prodMk continuous_id)
  have hgt₀_cont : Continuous (g t₀) := hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hcpt := isCompact_euclideanBox a b
  have hint1 : IntegrableOn (fun x ↦ deriv (fun s ↦ φ s x) t₀ * (-Δ (φ t₀) x))
      (euclideanBox a b) volume :=
    (hdt_φ.mul (hφt₀_cd.laplacian (m := 0) (by norm_num)).continuous.neg
      ).continuousOn.integrableOn_compact hcpt
  have hint2 : IntegrableOn
      (fun x ↦ deriv (fun s ↦ g s x) t₀ * r t₀ x + g t₀ x * deriv (fun s ↦ r s x) t₀)
      (euclideanBox a b) volume :=
    ((hdt_g.mul hrt₀_cont).add (hgt₀_cont.mul hdt_r)).continuousOn.integrableOn_compact hcpt
  refine (show HasDerivAt (fun t ↦ iefModifiedEnergy a b (φ t) (r t) (g t)) _ t₀ from
    hd_sum).congr_deriv ?_
  rw [← integral_add hint1 hint2]
  refine setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x _ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := hsol x; rw [h4, h3, h1, h2]; ring

/-- **Continuous IEF modified-energy dissipation inequality** for `IsDissipativeBoxOp a b G`. -/
theorem deriv_iefModifiedEnergy_nonpos_of_isIEFFlowSolution (hab : ∀ i, a i ≤ b i)
    (hG : IsDissipativeBoxOp a b G) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_per : ∀ t, IsBoxPeriodic a b (φ t)) (hr : ContDiff ℝ 1 (Function.uncurry r))
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (hμ : ContDiff ℝ 2 (μ t₀))
    (hμ_per : IsBoxPeriodic a b (μ t₀)) (hsol : IsIEFFlowSolution G g_aux φ μ r g dr_dφ t₀) :
    deriv (fun t ↦ iefModifiedEnergy a b (φ t) (r t) (g t)) t₀ ≤ 0 := by
  rw [(hasDerivAt_iefModifiedEnergy_of_isIEFFlowSolution hab hφ hφ_per hr hg hsol).deriv]
  exact hG.integral_mul_self_nonpos hμ hμ_per

/-- Continuous IEF modified-energy rate and nonpositivity for `l2FlowOp` (`𝒢 = -I`). -/
theorem hasDerivAt_iefModifiedEnergy_l2FlowOp (hab : ∀ i, a i ≤ b i)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_per : ∀ t, IsBoxPeriodic a b (φ t))
    (hr : ContDiff ℝ 1 (Function.uncurry r)) (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hsol : IsIEFFlowSolution l2FlowOp g_aux φ μ r g dr_dφ t₀) :
    HasDerivAt (fun t ↦ iefModifiedEnergy a b (φ t) (r t) (g t))
        (-∫ x in euclideanBox a b, (μ t₀ x) ^ 2) t₀ ∧
      deriv (fun t ↦ iefModifiedEnergy a b (φ t) (r t) (g t)) t₀ ≤ 0 := by
  have hd : HasDerivAt (fun t ↦ iefModifiedEnergy a b (φ t) (r t) (g t))
      (-∫ x in euclideanBox a b, (μ t₀ x) ^ 2) t₀ := by
    rw [← integral_l2FlowOp_mul_self]
    exact hasDerivAt_iefModifiedEnergy_of_isIEFFlowSolution hab hφ hφ_per hr hg hsol
  exact ⟨hd, by rw [hd.deriv]; exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _)⟩

/-- Continuous IEF modified-energy rate and nonpositivity for `hMinusOneFlowOp` (`𝒢 = Δ`). -/
theorem hasDerivAt_iefModifiedEnergy_hMinusOneFlowOp (hab : ∀ i, a i ≤ b i)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_per : ∀ t, IsBoxPeriodic a b (φ t))
    (hr : ContDiff ℝ 1 (Function.uncurry r)) (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hμ : ContDiff ℝ 2 (μ t₀)) (hμ_per : IsBoxPeriodic a b (μ t₀))
    (hsol : IsIEFFlowSolution hMinusOneFlowOp g_aux φ μ r g dr_dφ t₀) :
    HasDerivAt (fun t ↦ iefModifiedEnergy a b (φ t) (r t) (g t))
        (-∫ x in euclideanBox a b, ‖spatialGrad (μ t₀) x‖ ^ 2) t₀ ∧
      deriv (fun t ↦ iefModifiedEnergy a b (φ t) (r t) (g t)) t₀ ≤ 0 := by
  have hd : HasDerivAt (fun t ↦ iefModifiedEnergy a b (φ t) (r t) (g t))
      (-∫ x in euclideanBox a b, ‖spatialGrad (μ t₀) x‖ ^ 2) t₀ := by
    rw [← integral_hMinusOneFlowOp_mul_self hμ hμ_per]
    exact hasDerivAt_iefModifiedEnergy_of_isIEFFlowSolution hab hφ hφ_per hr hg hsol
  exact ⟨hd, deriv_iefModifiedEnergy_nonpos_of_isIEFFlowSolution hab
    (isDissipativeBoxOp_hMinusOneFlowOp a b) hφ hφ_per hr hg hμ hμ_per hsol⟩

end ContinuousIEF

/-! ### 2. Semi-Discrete IEF Scheme, Energy Stability, and Cumulative Dissipation -/

section SemiDiscreteIEF

variable {d N : ℕ} {a b : EuclideanSpace ℝ (Fin d)} {Δt : ℝ}
  {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)} {g_aux : ℝ → ℝ}
  {P_old φ_old r_old g_old φ_new μ_new r_new g_new : EuclideanSpace ℝ (Fin d) → ℝ}
  {P φ μ r g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- First-order semi-discrete Invariant Energy Functionalization scheme step. -/
@[expose]
def IsIEFStep (Δt : ℝ) (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (g_aux : ℝ → ℝ)
    (P_old φ_old r_old g_old φ_new μ_new r_new g_new : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
    μ_new x = -Δ φ_new x + (r_new x * deriv g_aux (r_old x) + g_new x) * P_old x ∧
    r_new x - r_old x = P_old x * (φ_new x - φ_old x) ∧
    g_new x - g_old x = deriv g_aux (r_old x) * (r_new x - r_old x)
theorem isIEFStep_def (Δt : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) (g_aux : ℝ → ℝ)
    (P_old φ_old r_old g_old φ_new μ_new r_new g_new : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsIEFStep Δt G g_aux P_old φ_old r_old g_old φ_new μ_new r_new g_new =
      ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
        μ_new x = -Δ φ_new x + (r_new x * deriv g_aux (r_old x) + g_new x) * P_old x ∧
        r_new x - r_old x = P_old x * (φ_new x - φ_old x) ∧
        g_new x - g_old x = deriv g_aux (r_old x) * (r_new x - r_old x) := rfl
@[simp, grind =] theorem isIEFStep_iff :
    IsIEFStep Δt G g_aux P_old φ_old r_old g_old φ_new μ_new r_new g_new ↔
      ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
        μ_new x = -Δ φ_new x + (r_new x * deriv g_aux (r_old x) + g_new x) * P_old x ∧
        r_new x - r_old x = P_old x * (φ_new x - φ_old x) ∧
        g_new x - g_old x = deriv g_aux (r_old x) * (r_new x - r_old x) := Iff.rfl

/-- **Schur-complement linear formula for `μ_new` in terms of `φ_new`**. -/
theorem IsIEFStep.mu_eq_linear
    (hstep : IsIEFStep Δt G g_aux P_old φ_old r_old g_old φ_new μ_new r_new g_new)
    (x : EuclideanSpace ℝ (Fin d)) :
    μ_new x = -Δ φ_new x + 2 * deriv g_aux (r_old x) * (P_old x) ^ 2 * φ_new x +
      (g_old x + deriv g_aux (r_old x) * r_old x -
        2 * deriv g_aux (r_old x) * P_old x * φ_old x) * P_old x := by
  obtain ⟨_, h2, h3, h4⟩ := hstep x
  have hr : r_new x = r_old x + P_old x * (φ_new x - φ_old x) := by linarith
  have hg : g_new x = g_old x + deriv g_aux (r_old x) * (r_new x - r_old x) := by linarith
  rw [h2, hg, h3, hr]; ring

/-- Equivalence between `IsIEFStep` and the eliminated linear `(φ_new, μ_new)` system paired with
explicit affine reconstructions of `r_new` and `g_new`. -/
theorem isIEFStep_iff_eliminated :
    IsIEFStep Δt G g_aux P_old φ_old r_old g_old φ_new μ_new r_new g_new ↔
      ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
        μ_new x = -Δ φ_new x + 2 * deriv g_aux (r_old x) * (P_old x) ^ 2 * φ_new x +
          (g_old x + deriv g_aux (r_old x) * r_old x -
            2 * deriv g_aux (r_old x) * P_old x * φ_old x) * P_old x ∧
        r_new x = r_old x + P_old x * (φ_new x - φ_old x) ∧
        g_new x = g_old x + deriv g_aux (r_old x) * P_old x * (φ_new x - φ_old x) := by
  refine ⟨fun h x ↦ ⟨(h x).1, h.mu_eq_linear x, by linarith [(h x).2.2.1], ?_⟩, fun helim x ↦ ?_⟩
  · obtain ⟨_, _, h3, h4⟩ := h x
    calc g_new x = g_old x + deriv g_aux (r_old x) * (r_new x - r_old x) := by linarith
      _ = g_old x + deriv g_aux (r_old x) * P_old x * (φ_new x - φ_old x) := by rw [h3]; ring
  · obtain ⟨h1, h2, hr, hg⟩ := helim x
    exact ⟨h1, by rw [h2, hr, hg]; ring, by linarith, by rw [hr, hg]; ring⟩

/-- **Exact discrete energy-dissipation identity for `IsIEFStep`**. -/
theorem iefModifiedEnergy_sub_eq_of_isIEFStep (hab : ∀ i, a i ≤ b i) (hΔt : Δt ≠ 0)
    (hg_deriv_cont : Continuous (deriv g_aux)) (hφ_old : ContDiff ℝ 2 φ_old)
    (hφ_new : ContDiff ℝ 2 φ_new) (hφ_old_per : IsBoxPeriodic a b φ_old)
    (hφ_new_per : IsBoxPeriodic a b φ_new) (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hg_old : ContinuousOn g_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hg_new : ContinuousOn g_new (euclideanBox a b))
    (hstep : IsIEFStep Δt G g_aux P_old φ_old r_old g_old φ_new μ_new r_new g_new) :
    Δt * (∫ x in euclideanBox a b, G μ_new x * μ_new x) =
      (iefModifiedEnergy a b φ_new r_new g_new - iefModifiedEnergy a b φ_old r_old g_old) +
        (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2) +
        ∫ x in euclideanBox a b, deriv g_aux (r_old x) * (r_new x - r_old x) ^ 2 := by
  have hpw : ∀ x, Δt * (G μ_new x * μ_new x) = (φ_new x - φ_old x) * (-Δ φ_new x) +
      ((g_new x * r_new x - g_old x * r_old x) +
        deriv g_aux (r_old x) * (r_new x - r_old x) ^ 2) := fun x ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hstep x
    have hdiff : φ_new x - φ_old x = Δt * G μ_new x := by rw [← h1, mul_div_cancel₀ _ hΔt]
    have hg_eq : g_new x = g_old x + deriv g_aux (r_old x) * (r_new x - r_old x) := by linarith
    calc Δt * (G μ_new x * μ_new x) = (φ_new x - φ_old x) * μ_new x := by rw [hdiff]; ring
      _ = (φ_new x - φ_old x) * (-Δ φ_new x) + (r_new x * deriv g_aux (r_old x) + g_new x) *
            (P_old x * (φ_new x - φ_old x)) := by rw [h2]; ring
      _ = (φ_new x - φ_old x) * (-Δ φ_new x) +
            (r_new x * deriv g_aux (r_old x) + g_new x) * (r_new x - r_old x) := by rw [← h3]
      _ = (φ_new x - φ_old x) * (-Δ φ_new x) + ((g_new x * r_new x - g_old x * r_old x) +
            deriv g_aux (r_old x) * (r_new x - r_old x) ^ 2) := by rw [hg_eq]; ring
  have hcpt := isCompact_euclideanBox a b
  have hint_lap : IntegrableOn (fun x ↦ (φ_new x - φ_old x) * (-Δ φ_new x))
      (euclideanBox a b) volume :=
    ((hφ_new.continuous.sub hφ_old.continuous).mul
      (hφ_new.laplacian (m := 0) (by norm_num)).continuous.neg).continuousOn.integrableOn_compact
      hcpt
  have hint_gnrn : IntegrableOn (fun x ↦ g_new x * r_new x) (euclideanBox a b) volume :=
    (hg_new.mul hr_new).integrableOn_compact hcpt
  have hint_goro : IntegrableOn (fun x ↦ g_old x * r_old x) (euclideanBox a b) volume :=
    (hg_old.mul hr_old).integrableOn_compact hcpt
  have hint_gd : IntegrableOn (fun x ↦ deriv g_aux (r_old x) * (r_new x - r_old x) ^ 2)
      (euclideanBox a b) volume :=
    ((hg_deriv_cont.comp_continuousOn hr_old).mul
      ((hr_new.sub hr_old).pow 2)).integrableOn_compact hcpt
  rw [← integral_const_mul Δt]; simp_rw [hpw]
  have hs1 := integral_add hint_lap ((hint_gnrn.sub hint_goro).add hint_gd)
  have hs2 := integral_add (hint_gnrn.sub hint_goro) hint_gd
  have hs3 := integral_sub hint_gnrn hint_goro
  dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 hs3
  rw [hs1, hs2, hs3, integral_sub_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic
    hab hφ_new hφ_old hφ_new_per hφ_old_per, iefModifiedEnergy_def, iefModifiedEnergy_def]; ring

/-- **Stepwise discrete dissipation inequality** under `∀ s, 0 ≤ deriv g_aux s`. -/
theorem iefModifiedEnergy_sub_le_mul_integral_of_isIEFStep (hab : ∀ i, a i ≤ b i) (hΔt : Δt ≠ 0)
    (hg_nonneg : ∀ s : ℝ, 0 ≤ deriv g_aux s) (hg_deriv_cont : Continuous (deriv g_aux))
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hg_old : ContinuousOn g_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hg_new : ContinuousOn g_new (euclideanBox a b))
    (hstep : IsIEFStep Δt G g_aux P_old φ_old r_old g_old φ_new μ_new r_new g_new) :
    iefModifiedEnergy a b φ_new r_new g_new - iefModifiedEnergy a b φ_old r_old g_old ≤
      Δt * ∫ x in euclideanBox a b, G μ_new x * μ_new x := by
  have hid := iefModifiedEnergy_sub_eq_of_isIEFStep hab hΔt hg_deriv_cont
    hφ_old hφ_new hφ_old_per hφ_new_per hr_old hg_old hr_new hg_new hstep
  have hnn1 : 0 ≤ ∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∫ x in euclideanBox a b, deriv g_aux (r_old x) * (r_new x - r_old x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hg_nonneg (r_old x)) (sq_nonneg _)
  linarith

/-- **Unconditional discrete modified-energy stability of the semi-discrete IEF scheme** for any
`0 < Δt`, `∀ s, 0 ≤ deriv g_aux s`, continuous `deriv g_aux`, and dissipative box operator `G`. -/
theorem iefModifiedEnergy_le_of_isIEFStep (hab : ∀ i, a i ≤ b i) (hΔt : 0 < Δt)
    (hG : IsDissipativeBoxOp a b G) (hg_nonneg : ∀ s : ℝ, 0 ≤ deriv g_aux s)
    (hg_deriv_cont : Continuous (deriv g_aux)) (hφ_old : ContDiff ℝ 2 φ_old)
    (hφ_new : ContDiff ℝ 2 φ_new) (hφ_old_per : IsBoxPeriodic a b φ_old)
    (hφ_new_per : IsBoxPeriodic a b φ_new) (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hg_old : ContinuousOn g_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hg_new : ContinuousOn g_new (euclideanBox a b)) (hμ_new : ContDiff ℝ 2 μ_new)
    (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hstep : IsIEFStep Δt G g_aux P_old φ_old r_old g_old φ_new μ_new r_new g_new) :
    iefModifiedEnergy a b φ_new r_new g_new ≤ iefModifiedEnergy a b φ_old r_old g_old := by
  have hsub := iefModifiedEnergy_sub_le_mul_integral_of_isIEFStep hab hΔt.ne'
    hg_nonneg hg_deriv_cont hφ_old hφ_new hφ_old_per hφ_new_per hr_old hg_old hr_new hg_new hstep
  linarith [mul_nonpos_of_nonneg_of_nonpos hΔt.le (hG.integral_mul_self_nonpos hμ_new hμ_new_per)]

/-- Predicate asserting that `(P, φ, μ, r, g)` forms an `N`-step semi-discrete IEF trajectory. -/
@[expose]
def IsIEFTrajectory (Δt : ℝ) (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (g_aux : ℝ → ℝ) (P φ μ r g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ) : Prop :=
  ∀ n < N, IsIEFStep Δt G g_aux
    (P n) (φ n) (r n) (g n) (φ (n + 1)) (μ (n + 1)) (r (n + 1)) (g (n + 1))
theorem isIEFTrajectory_def (Δt : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) (g_aux : ℝ → ℝ)
    (P φ μ r g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ) :
    IsIEFTrajectory Δt G g_aux P φ μ r g N = ∀ n < N, IsIEFStep Δt G g_aux
      (P n) (φ n) (r n) (g n) (φ (n + 1)) (μ (n + 1)) (r (n + 1)) (g (n + 1)) := rfl
@[simp, grind =] theorem isIEFTrajectory_iff :
    IsIEFTrajectory Δt G g_aux P φ μ r g N ↔ ∀ n < N, IsIEFStep Δt G g_aux
      (P n) (φ n) (r n) (g n) (φ (n + 1)) (μ (n + 1)) (r (n + 1)) (g (n + 1)) := Iff.rfl

/-- **Unconditional telescoping cumulative dissipation estimate** along an `N`-step IEF trajectory:
`0 ≤ -∑ n ∈ Finset.range N, (∫ G (μ (n + 1)) x * μ (n + 1) x) * Δt ≤ -Ê^N + Ê^0`. -/
theorem ief_cumulative_dissipation_le_sub (hab : ∀ i, a i ≤ b i) (hΔt : 0 < Δt)
    (hG : IsDissipativeBoxOp a b G) (hg_nonneg : ∀ s : ℝ, 0 ≤ deriv g_aux s)
    (hg_deriv_cont : Continuous (deriv g_aux))
    (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n)) (hφ_per : ∀ n ≤ N, IsBoxPeriodic a b (φ n))
    (hr : ∀ n ≤ N, ContinuousOn (r n) (euclideanBox a b))
    (hg : ∀ n ≤ N, ContinuousOn (g n) (euclideanBox a b))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1))) (hμ_per : ∀ n < N, IsBoxPeriodic a b (μ (n + 1)))
    (htraj : IsIEFTrajectory Δt G g_aux P φ μ r g N) :
    0 ≤ -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ∧
      -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ≤
        -iefModifiedEnergy a b (φ N) (r N) (g N) + iefModifiedEnergy a b (φ 0) (r 0) (g 0) := by
  have hsum_nonpos : ∑ n ∈ Finset.range N,
      (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ≤ 0 :=
    Finset.sum_nonpos fun n hn ↦ mul_nonpos_of_nonpos_of_nonneg
      (hG.integral_mul_self_nonpos (hμ n (Finset.mem_range.mp hn))
        (hμ_per n (Finset.mem_range.mp hn))) hΔt.le
  have htel : iefModifiedEnergy a b (φ N) (r N) (g N) - iefModifiedEnergy a b (φ 0) (r 0) (g 0) ≤
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt := by
    rw [← Finset.sum_range_sub (fun n ↦ iefModifiedEnergy a b (φ n) (r n) (g n)) N]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    linarith [iefModifiedEnergy_sub_le_mul_integral_of_isIEFStep hab hΔt.ne' hg_nonneg
      hg_deriv_cont (hφ n hn.le) (hφ (n + 1) (Nat.succ_le_of_lt hn)) (hφ_per n hn.le)
      (hφ_per (n + 1) (Nat.succ_le_of_lt hn)) (hr n hn.le) (hg n hn.le)
      (hr (n + 1) (Nat.succ_le_of_lt hn)) (hg (n + 1) (Nat.succ_le_of_lt hn)) (htraj n hn)]
  exact ⟨by linarith, by linarith⟩

/-- Specialization of `ief_cumulative_dissipation_le_sub` to `hMinusOneFlowOp` (`𝒢 = Δ`). -/
theorem ief_cumulative_dissipation_hMinusOneFlowOp_le_sub (hab : ∀ i, a i ≤ b i) (hΔt : 0 < Δt)
    (hg_nonneg : ∀ s : ℝ, 0 ≤ deriv g_aux s) (hg_deriv_cont : Continuous (deriv g_aux))
    (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n)) (hφ_per : ∀ n ≤ N, IsBoxPeriodic a b (φ n))
    (hr : ∀ n ≤ N, ContinuousOn (r n) (euclideanBox a b))
    (hg : ∀ n ≤ N, ContinuousOn (g n) (euclideanBox a b))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1))) (hμ_per : ∀ n < N, IsBoxPeriodic a b (μ (n + 1)))
    (htraj : IsIEFTrajectory Δt hMinusOneFlowOp g_aux P φ μ r g N) :
    0 ≤ ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) * Δt ∧
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) * Δt ≤
        -iefModifiedEnergy a b (φ N) (r N) (g N) + iefModifiedEnergy a b (φ 0) (r 0) (g 0) := by
  have h := ief_cumulative_dissipation_le_sub hab hΔt (isDissipativeBoxOp_hMinusOneFlowOp a b)
    hg_nonneg hg_deriv_cont hφ hφ_per hr hg hμ hμ_per htraj
  rwa [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun n hn ↦ by
    rw [integral_hMinusOneFlowOp_mul_self (hμ n (Finset.mem_range.mp hn))
      (hμ_per n (Finset.mem_range.mp hn)), neg_mul, neg_neg]] at h

/-- Specialization of `ief_cumulative_dissipation_le_sub` to `l2FlowOp` (`𝒢 = -I`). -/
theorem ief_cumulative_dissipation_l2FlowOp_le_sub (hab : ∀ i, a i ≤ b i) (hΔt : 0 < Δt)
    (hg_nonneg : ∀ s : ℝ, 0 ≤ deriv g_aux s) (hg_deriv_cont : Continuous (deriv g_aux))
    (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n)) (hφ_per : ∀ n ≤ N, IsBoxPeriodic a b (φ n))
    (hr : ∀ n ≤ N, ContinuousOn (r n) (euclideanBox a b))
    (hg : ∀ n ≤ N, ContinuousOn (g n) (euclideanBox a b))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1))) (hμ_per : ∀ n < N, IsBoxPeriodic a b (μ (n + 1)))
    (htraj : IsIEFTrajectory Δt l2FlowOp g_aux P φ μ r g N) :
    0 ≤ ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) * Δt ∧
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) * Δt ≤
        -iefModifiedEnergy a b (φ N) (r N) (g N) + iefModifiedEnergy a b (φ 0) (r 0) (g 0) := by
  have h := ief_cumulative_dissipation_le_sub hab hΔt (isDissipativeBoxOp_l2FlowOp a b)
    hg_nonneg hg_deriv_cont hφ hφ_per hr hg hμ hμ_per htraj
  rwa [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun _ _ ↦ by
    rw [integral_l2FlowOp_mul_self, neg_mul, neg_neg]] at h

/-- **Repaired cumulative dissipation estimate bounded by initial modified energy `Ê⁰`** under
`0 ≤ iefModifiedEnergy a b (φ N) (r N) (g N)`. -/
theorem ief_cumulative_dissipation_le_init_of_nonneg (hab : ∀ i, a i ≤ b i) (hΔt : 0 < Δt)
    (hG : IsDissipativeBoxOp a b G) (hg_nonneg : ∀ s : ℝ, 0 ≤ deriv g_aux s)
    (hg_deriv_cont : Continuous (deriv g_aux))
    (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n)) (hφ_per : ∀ n ≤ N, IsBoxPeriodic a b (φ n))
    (hr : ∀ n ≤ N, ContinuousOn (r n) (euclideanBox a b))
    (hg : ∀ n ≤ N, ContinuousOn (g n) (euclideanBox a b))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1))) (hμ_per : ∀ n < N, IsBoxPeriodic a b (μ (n + 1)))
    (htraj : IsIEFTrajectory Δt G g_aux P φ μ r g N)
    (hEN_nonneg : 0 ≤ iefModifiedEnergy a b (φ N) (r N) (g N)) :
    0 ≤ -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ∧
      -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ≤
        -iefModifiedEnergy a b (φ N) (r N) (g N) + iefModifiedEnergy a b (φ 0) (r 0) (g 0) ∧
      -iefModifiedEnergy a b (φ N) (r N) (g N) + iefModifiedEnergy a b (φ 0) (r 0) (g 0) ≤
        iefModifiedEnergy a b (φ 0) (r 0) (g 0) := by
  obtain ⟨h0, hsub⟩ := ief_cumulative_dissipation_le_sub hab hΔt hG hg_nonneg hg_deriv_cont
    hφ hφ_per hr hg hμ hμ_per htraj
  exact ⟨h0, hsub, by linarith⟩

/-- Repaired `H⁻¹` (`𝒢 = Δ`) cumulative gradient estimate bounded by `Ê⁰` when `0 ≤ Ê^N`. -/
theorem ief_cumulative_dissipation_hMinusOneFlowOp_le_init_of_nonneg (hab : ∀ i, a i ≤ b i)
    (hΔt : 0 < Δt) (hg_nonneg : ∀ s : ℝ, 0 ≤ deriv g_aux s)
    (hg_deriv_cont : Continuous (deriv g_aux))
    (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n)) (hφ_per : ∀ n ≤ N, IsBoxPeriodic a b (φ n))
    (hr : ∀ n ≤ N, ContinuousOn (r n) (euclideanBox a b))
    (hg : ∀ n ≤ N, ContinuousOn (g n) (euclideanBox a b))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1))) (hμ_per : ∀ n < N, IsBoxPeriodic a b (μ (n + 1)))
    (htraj : IsIEFTrajectory Δt hMinusOneFlowOp g_aux P φ μ r g N)
    (hEN_nonneg : 0 ≤ iefModifiedEnergy a b (φ N) (r N) (g N)) :
    0 ≤ ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) * Δt ∧
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) * Δt ≤
        iefModifiedEnergy a b (φ 0) (r 0) (g 0) := by
  obtain ⟨h0, hsub⟩ := ief_cumulative_dissipation_hMinusOneFlowOp_le_sub hab hΔt
    hg_nonneg hg_deriv_cont hφ hφ_per hr hg hμ hμ_per htraj
  exact ⟨h0, by linarith⟩

/-- Repaired `L²` (`𝒢 = -I`) cumulative norm estimate bounded by `Ê⁰` when `0 ≤ Ê^N`. -/
theorem ief_cumulative_dissipation_l2FlowOp_le_init_of_nonneg (hab : ∀ i, a i ≤ b i) (hΔt : 0 < Δt)
    (hg_nonneg : ∀ s : ℝ, 0 ≤ deriv g_aux s) (hg_deriv_cont : Continuous (deriv g_aux))
    (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n)) (hφ_per : ∀ n ≤ N, IsBoxPeriodic a b (φ n))
    (hr : ∀ n ≤ N, ContinuousOn (r n) (euclideanBox a b))
    (hg : ∀ n ≤ N, ContinuousOn (g n) (euclideanBox a b))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1))) (hμ_per : ∀ n < N, IsBoxPeriodic a b (μ (n + 1)))
    (htraj : IsIEFTrajectory Δt l2FlowOp g_aux P φ μ r g N)
    (hEN_nonneg : 0 ≤ iefModifiedEnergy a b (φ N) (r N) (g N)) :
    0 ≤ ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) * Δt ∧
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) * Δt ≤
        iefModifiedEnergy a b (φ 0) (r 0) (g 0) := by
  obtain ⟨h0, hsub⟩ := ief_cumulative_dissipation_l2FlowOp_le_sub hab hΔt
    hg_nonneg hg_deriv_cont hφ hφ_per hr hg hμ hμ_per htraj
  exact ⟨h0, by linarith⟩

end SemiDiscreteIEF

/-! ### 3. Odd-Monomial IEF Family and Exact IEQ Recovery at `k = 0` -/

section OddMonomialIEF

variable {d k N : ℕ} {a b : EuclideanSpace ℝ (Fin d)} {Δt A₁ : ℝ} {F f : ℝ → ℝ}
  {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
  {P_old φ_old r_old g_old φ_new μ_new r_new g_new : EuclideanSpace ℝ (Fin d) → ℝ}
  {P φ μ r g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Odd-monomial IEF auxiliary function `iefMonomial k r = r ^ (2 * k + 1)` for `k : ℕ`. -/
@[expose]
def iefMonomial (k : ℕ) (r : ℝ) : ℝ := r ^ (2 * k + 1)
theorem iefMonomial_def (k : ℕ) (r : ℝ) : iefMonomial k r = r ^ (2 * k + 1) := rfl
/-- Even-power product auxiliary function `iefMonomialProd k r = r * iefMonomial k r`. -/
@[expose]
def iefMonomialProd (k : ℕ) (r : ℝ) : ℝ := r * iefMonomial k r
theorem iefMonomialProd_def (k : ℕ) (r : ℝ) : iefMonomialProd k r = r * iefMonomial k r := rfl
/-- Power identity `iefMonomialProd k r = r ^ (2 * k + 2)`. -/
theorem iefMonomialProd_eq_pow (k : ℕ) (r : ℝ) : iefMonomialProd k r = r ^ (2 * k + 2) := by
  rw [iefMonomialProd_def, iefMonomial_def, ← pow_succ']
@[simp, grind =] theorem iefMonomial_zero_right (k : ℕ) : iefMonomial k 0 = 0 := by
  rw [iefMonomial_def, zero_pow (by omega)]
@[simp, grind =] theorem iefMonomial_one_right (k : ℕ) : iefMonomial k 1 = 1 := by
  rw [iefMonomial_def, one_pow]
@[simp, grind =] theorem iefMonomialProd_zero_right (k : ℕ) : iefMonomialProd k 0 = 0 := by
  rw [iefMonomialProd_def, zero_mul]
@[simp, grind =] theorem iefMonomialProd_one_right (k : ℕ) : iefMonomialProd k 1 = 1 := by
  rw [iefMonomialProd_eq_pow, one_pow]
@[simp, grind =] theorem iefMonomial_zero_left (r : ℝ) : iefMonomial 0 r = r := by
  rw [iefMonomial_def]; simp

/-- Pointwise derivative `HasDerivAt (iefMonomial k) ((2 * k + 1 : ℝ) * r ^ (2 * k)) r`. -/
theorem hasDerivAt_iefMonomial (k : ℕ) (r : ℝ) :
    HasDerivAt (iefMonomial k) ((2 * k + 1 : ℝ) * r ^ (2 * k)) r := by
  rw [show iefMonomial k = fun x : ℝ ↦ x ^ (2 * k + 1) from funext (iefMonomial_def k)]
  convert hasDerivAt_pow (2 * k + 1) r using 1; push_cast; rfl
/-- Global differentiability of `iefMonomial k` on `ℝ`. -/
theorem differentiable_iefMonomial (k : ℕ) : Differentiable ℝ (iefMonomial k) :=
  fun r ↦ (hasDerivAt_iefMonomial k r).differentiableAt
@[simp, grind =] theorem deriv_iefMonomial (k : ℕ) (r : ℝ) :
    deriv (iefMonomial k) r = (2 * k + 1 : ℝ) * r ^ (2 * k) := (hasDerivAt_iefMonomial k r).deriv
/-- Continuity of `deriv (iefMonomial k)` on `ℝ`. -/
theorem continuous_deriv_iefMonomial (k : ℕ) : Continuous (deriv (iefMonomial k)) := by
  rw [show deriv (iefMonomial k) = fun r : ℝ ↦ (2 * k + 1 : ℝ) * r ^ (2 * k) from
    funext (deriv_iefMonomial k)]
  exact continuous_const.mul (continuous_pow (2 * k))
/-- Global nonnegativity `0 ≤ deriv (iefMonomial k) r` for every `k : ℕ` and `r : ℝ`. -/
theorem deriv_iefMonomial_nonneg (k : ℕ) (r : ℝ) : 0 ≤ deriv (iefMonomial k) r := by
  rw [deriv_iefMonomial, pow_mul]; have := pow_nonneg (sq_nonneg r) k; positivity

/-- Pointwise derivative `HasDerivAt (iefMonomialProd k) ((2 * k + 2 : ℝ) * r ^ (2 * k + 1)) r`. -/
theorem hasDerivAt_iefMonomialProd (k : ℕ) (r : ℝ) :
    HasDerivAt (iefMonomialProd k) ((2 * k + 2 : ℝ) * r ^ (2 * k + 1)) r := by
  rw [show iefMonomialProd k = fun x : ℝ ↦ x ^ (2 * k + 2) from funext (iefMonomialProd_eq_pow k)]
  convert hasDerivAt_pow (2 * k + 2) r using 1; push_cast; rfl
@[simp, grind =] theorem deriv_iefMonomialProd (k : ℕ) (r : ℝ) :
    deriv (iefMonomialProd k) r = (2 * k + 2 : ℝ) * r ^ (2 * k + 1) :=
  (hasDerivAt_iefMonomialProd k r).deriv
/-- Nonnegativity `0 ≤ iefMonomialProd k r` for all `r : ℝ`. -/
theorem iefMonomialProd_nonneg (k : ℕ) (r : ℝ) : 0 ≤ iefMonomialProd k r := by
  rw [iefMonomialProd_eq_pow, show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
  exact pow_nonneg (sq_nonneg r) (k + 1)
/-- Strict monotonicity of `iefMonomialProd k` on `[0, ∞)`. -/
theorem strictMonoOn_iefMonomialProd (k : ℕ) :
    StrictMonoOn (iefMonomialProd k) (Ici (0 : ℝ)) := fun _ ha _ _ hab ↦ by
  rw [iefMonomialProd_eq_pow, iefMonomialProd_eq_pow]; exact pow_lt_pow_left₀ hab ha (by omega)
/-- `iefMonomialProd k` (`r ↦ r ^ (2 * k + 2)`) restricts to a bijection on `[0, ∞)`. -/
theorem bijOn_iefMonomialProd_Ici_zero (k : ℕ) :
    BijOn (iefMonomialProd k) (Ici (0 : ℝ)) (Ici (0 : ℝ)) := by
  refine ⟨fun r _ ↦ iefMonomialProd_nonneg k r, (strictMonoOn_iefMonomialProd k).injOn,
    fun y hy ↦ ⟨y ^ (1 / (2 * k + 2 : ℝ)), Real.rpow_nonneg hy _, ?_⟩⟩
  have hm : (2 * k + 2 : ℝ) ≠ 0 := by positivity
  rw [iefMonomialProd_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul hy,
    show 1 / (2 * k + 2 : ℝ) * ((2 * k + 2 : ℕ) : ℝ) = 1 by push_cast; field_simp [hm],
    Real.rpow_one]

/-- Odd-monomial IEF scalar auxiliary variable `(F φ + A₁) ^ (1 / (2 * k + 2))`. -/
@[expose]
def iefMonomialAux (k : ℕ) (F : ℝ → ℝ) (A₁ φ : ℝ) : ℝ := (F φ + A₁) ^ (1 / (2 * k + 2 : ℝ))
theorem iefMonomialAux_def (k : ℕ) (F : ℝ → ℝ) (A₁ φ : ℝ) :
    iefMonomialAux k F A₁ φ = (F φ + A₁) ^ (1 / (2 * k + 2 : ℝ)) := rfl
/-- Odd-monomial IEF chain-rule weight
`f φ / ((2 * k + 2) * (F φ + A₁) ^ ((2 * k + 1) / (2 * k + 2)))`. -/
@[expose]
def iefMonomialWeight (k : ℕ) (F f : ℝ → ℝ) (A₁ φ : ℝ) : ℝ :=
  f φ / ((2 * k + 2 : ℝ) * (F φ + A₁) ^ ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ)))
theorem iefMonomialWeight_def (k : ℕ) (F f : ℝ → ℝ) (A₁ φ : ℝ) :
    iefMonomialWeight k F f A₁ φ =
      f φ / ((2 * k + 2 : ℝ) * (F φ + A₁) ^ ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ))) := rfl
/-- At `k = 0`, `iefMonomialAux 0 F A₁` coincides identically with `ieqAux F A₁`. -/
theorem iefMonomialAux_zero_eq_ieqAux (F : ℝ → ℝ) (A₁ φ : ℝ) :
    iefMonomialAux 0 F A₁ φ = ieqAux F A₁ φ := by
  rw [iefMonomialAux_def, ieqAux_apply, Real.sqrt_eq_rpow]; norm_num
/-- At `k = 0`, `iefMonomialWeight 0 F f A₁` coincides identically with `ieqWeight F f A₁`. -/
theorem iefMonomialWeight_zero_eq_ieqWeight (F f : ℝ → ℝ) (A₁ φ : ℝ) :
    iefMonomialWeight 0 F f A₁ φ = ieqWeight F f A₁ φ := by
  rw [iefMonomialWeight_def, ieqWeight_apply, Real.sqrt_eq_rpow]; norm_num
/-- Strict positivity of `iefMonomialAux k F A₁ φ` when `0 < F φ + A₁`. -/
theorem iefMonomialAux_pos (k : ℕ) {φ : ℝ} (hpos : 0 < F φ + A₁) :
    0 < iefMonomialAux k F A₁ φ := by rw [iefMonomialAux_def]; exact Real.rpow_pos_of_pos hpos _
/-- Exact inversion `iefMonomialProd k (iefMonomialAux k F A₁ φ) = F φ + A₁` when `0 < F φ + A₁`. -/
@[simp, grind =] theorem iefMonomialProd_iefMonomialAux (k : ℕ) {φ : ℝ} (hpos : 0 < F φ + A₁) :
    iefMonomialProd k (iefMonomialAux k F A₁ φ) = F φ + A₁ := by
  have hm : (2 * k + 2 : ℝ) ≠ 0 := by positivity
  rw [iefMonomialProd_eq_pow, iefMonomialAux_def, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    show 1 / (2 * k + 2 : ℝ) * ((2 * k + 2 : ℕ) : ℝ) = 1 by push_cast; field_simp [hm],
    Real.rpow_one]
/-- Nonlinear factorization identity
`deriv (iefMonomialProd k) (iefMonomialAux k F A₁ φ) * iefMonomialWeight k F f A₁ φ = f φ` when
`0 < F φ + A₁`. -/
@[grind =] theorem deriv_iefMonomialProd_mul_iefMonomialWeight (k : ℕ) {φ : ℝ}
    (hpos : 0 < F φ + A₁) :
    deriv (iefMonomialProd k) (iefMonomialAux k F A₁ φ) * iefMonomialWeight k F f A₁ φ = f φ := by
  have hm : (2 * k + 2 : ℝ) ≠ 0 := by positivity
  have hrpow : (iefMonomialAux k F A₁ φ) ^ (2 * k + 1) =
      (F φ + A₁) ^ ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ)) := by
    rw [iefMonomialAux_def, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
  have hden := (Real.rpow_pos_of_pos hpos ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ))).ne'
  rw [deriv_iefMonomialProd, hrpow, iefMonomialWeight_def]; field_simp [hm, hden]
/-- Expanded IEF factorization identity at `r = iefMonomialAux k F A₁ φ` when `0 < F φ + A₁`. -/
@[grind =] theorem iefMonomial_factor_mul_iefMonomialWeight (k : ℕ) {φ : ℝ}
    (hpos : 0 < F φ + A₁) :
    (iefMonomialAux k F A₁ φ * deriv (iefMonomial k) (iefMonomialAux k F A₁ φ) +
      iefMonomial k (iefMonomialAux k F A₁ φ)) * iefMonomialWeight k F f A₁ φ = f φ := by
  rw [← deriv_iefProduct (differentiable_iefMonomial k _),
    show iefProduct (iefMonomial k) = iefMonomialProd k from rfl]
  exact deriv_iefMonomialProd_mul_iefMonomialWeight k hpos
/-- Chain-rule derivative `HasDerivAt (iefMonomialAux k F A₁) (iefMonomialWeight k F f A₁ φ) φ`
when `0 < F φ + A₁` and `F` has derivative `f φ` at `φ`. -/
theorem hasDerivAt_iefMonomialAux (k : ℕ) {φ : ℝ} (hpos : 0 < F φ + A₁)
    (hF : HasDerivAt F (f φ) φ) :
    HasDerivAt (iefMonomialAux k F A₁) (iefMonomialWeight k F f A₁ φ) φ := by
  have hm : (2 * k + 2 : ℝ) ≠ 0 := by positivity
  rw [show iefMonomialAux k F A₁ = fun x ↦ (F x + A₁) ^ (1 / (2 * k + 2 : ℝ)) from
    funext (iefMonomialAux_def k F A₁), iefMonomialWeight_def]
  convert ((hF.add_const A₁).rpow_const (p := 1 / (2 * k + 2 : ℝ)) (Or.inl hpos.ne')) using 1
  rw [show 1 / (2 * k + 2 : ℝ) - 1 = -((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ)) by field_simp [hm]; ring,
    Real.rpow_neg hpos.le]
  have hden := (Real.rpow_pos_of_pos hpos ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ))).ne'
  field_simp [hm, hden]

/-- Odd-monomial specialized semi-discrete IEF scheme step. -/
@[expose]
def IsIEFMonomialStep (k : ℕ) (Δt : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (P_old φ_old r_old g_old φ_new μ_new r_new g_new : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
    μ_new x = -Δ φ_new x + ((2 * k + 1 : ℝ) * (r_old x) ^ (2 * k) * r_new x + g_new x) * P_old x ∧
    r_new x - r_old x = P_old x * (φ_new x - φ_old x) ∧
    g_new x - g_old x = (2 * k + 1 : ℝ) * (r_old x) ^ (2 * k) * (r_new x - r_old x)
theorem isIEFMonomialStep_def (k : ℕ) (Δt : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (P_old φ_old r_old g_old φ_new μ_new r_new g_new : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsIEFMonomialStep k Δt G P_old φ_old r_old g_old φ_new μ_new r_new g_new =
      ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
        μ_new x = -Δ φ_new x +
          ((2 * k + 1 : ℝ) * (r_old x) ^ (2 * k) * r_new x + g_new x) * P_old x ∧
        r_new x - r_old x = P_old x * (φ_new x - φ_old x) ∧
        g_new x - g_old x = (2 * k + 1 : ℝ) * (r_old x) ^ (2 * k) * (r_new x - r_old x) := rfl
@[simp, grind =] theorem isIEFMonomialStep_iff :
    IsIEFMonomialStep k Δt G P_old φ_old r_old g_old φ_new μ_new r_new g_new ↔
      ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
        μ_new x = -Δ φ_new x +
          ((2 * k + 1 : ℝ) * (r_old x) ^ (2 * k) * r_new x + g_new x) * P_old x ∧
        r_new x - r_old x = P_old x * (φ_new x - φ_old x) ∧
        g_new x - g_old x =
          (2 * k + 1 : ℝ) * (r_old x) ^ (2 * k) * (r_new x - r_old x) := Iff.rfl

/-- Equivalence between `IsIEFStep` at `iefMonomial k` and `IsIEFMonomialStep k`. -/
theorem isIEFStep_iefMonomial_iff_isIEFMonomialStep :
    IsIEFStep Δt G (iefMonomial k) P_old φ_old r_old g_old φ_new μ_new r_new g_new ↔
      IsIEFMonomialStep k Δt G P_old φ_old r_old g_old φ_new μ_new r_new g_new :=
  forall_congr' fun x ↦ by rw [deriv_iefMonomial, mul_comm (r_new x)]

/-- Unconditional discrete modified-energy stability of `IsIEFMonomialStep k` for any `0 < Δt`. -/
theorem iefModifiedEnergy_le_of_isIEFMonomialStep (hab : ∀ i, a i ≤ b i) (hΔt : 0 < Δt)
    (hG : IsDissipativeBoxOp a b G) (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hg_old : ContinuousOn g_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hg_new : ContinuousOn g_new (euclideanBox a b)) (hμ_new : ContDiff ℝ 2 μ_new)
    (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hstep : IsIEFMonomialStep k Δt G P_old φ_old r_old g_old φ_new μ_new r_new g_new) :
    iefModifiedEnergy a b φ_new r_new g_new ≤ iefModifiedEnergy a b φ_old r_old g_old :=
  iefModifiedEnergy_le_of_isIEFStep hab hΔt hG (deriv_iefMonomial_nonneg k)
    (continuous_deriv_iefMonomial k) hφ_old hφ_new hφ_old_per hφ_new_per
    hr_old hg_old hr_new hg_new hμ_new hμ_new_per
    (isIEFStep_iefMonomial_iff_isIEFMonomialStep.mpr hstep)

/-- **Exact single-step recovery of IEQ at `k = 0`**: when `g_old = r_old`, an `iefMonomial 0`
step is equivalent to `g_new = r_new` together with `IsIEQStepWithWeight`. -/
theorem isIEFStep_iefMonomial_zero_iff_isIEQStepWithWeight (hg_old : g_old = r_old) :
    IsIEFStep Δt G (iefMonomial 0) P_old φ_old r_old g_old φ_new μ_new r_new g_new ↔
      g_new = r_new ∧ IsIEQStepWithWeight Δt G P_old φ_old r_old φ_new μ_new r_new := by
  subst hg_old; constructor
  · intro hstep
    have hgn : g_new = r_new := funext fun x ↦ by
      have h4 := (hstep x).2.2.2; rw [deriv_iefMonomial] at h4; norm_num at h4; linarith
    refine ⟨hgn, fun x ↦ ?_⟩
    obtain ⟨h1, h2, h3, _⟩ := hstep x; rw [hgn, deriv_iefMonomial] at h2
    exact ⟨h1, by norm_num at h2; linarith, h3⟩
  · rintro ⟨rfl, hieq⟩ x; obtain ⟨h1, h2, h3⟩ := hieq x
    rw [deriv_iefMonomial]; exact ⟨h1, by rw [h2]; ring, h3, by ring⟩

/-- With explicit `iefMonomialWeight 0` weight and `g_old = r_old`, an `iefMonomial 0` step is
equivalent to `g_new = r_new` together with `IsIEQStep`. -/
theorem isIEFStep_iefMonomial_zero_weight_iff_isIEQStep (hg_old : g_old = r_old) :
    IsIEFStep Δt G (iefMonomial 0) (fun x ↦ iefMonomialWeight 0 F f A₁ (φ_old x))
        φ_old r_old g_old φ_new μ_new r_new g_new ↔
      g_new = r_new ∧ IsIEQStep Δt G F f A₁ φ_old r_old φ_new μ_new r_new := by
  simp_rw [iefMonomialWeight_zero_eq_ieqWeight, isIEQStep_def]
  exact isIEFStep_iefMonomial_zero_iff_isIEQStepWithWeight hg_old

/-- **Inductive preservation of `g n = r n` along any `k = 0` IEF trajectory** with `g 0 = r 0`. -/
theorem IsIEFTrajectory.g_eq_r_of_iefMonomial_zero
    (htraj : IsIEFTrajectory Δt G (iefMonomial 0) P φ μ r g N) (hg0 : g 0 = r 0) :
    ∀ n ≤ N, g n = r n := by
  intro n hn; induction n with
  | zero => exact hg0
  | succ m ih => exact ((isIEFStep_iefMonomial_zero_iff_isIEQStepWithWeight
      (ih (Nat.le_of_succ_le hn))).mp (htraj m (Nat.lt_of_succ_le hn))).1

/-- **Unconditional nonnegativity of `iefModifiedEnergy` along any `k = 0` IEF trajectory**
initialized with `g 0 = r 0`. -/
theorem IsIEFTrajectory.iefModifiedEnergy_nonneg_of_iefMonomial_zero
    (a b : EuclideanSpace ℝ (Fin d))
    (htraj : IsIEFTrajectory Δt G (iefMonomial 0) P φ μ r g N) (hg0 : g 0 = r 0) :
    ∀ n ≤ N, 0 ≤ iefModifiedEnergy a b (φ n) (r n) (g n) := fun n hn ↦ by
  rw [htraj.g_eq_r_of_iefMonomial_zero hg0 n hn, iefModifiedEnergy_self_eq_ieqModifiedEnergy,
    ieqModifiedEnergy_def]
  exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
    (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Unconditional `≤ Ê⁰` cumulative dissipation bound at `k = 0` (`iefMonomial 0`)** when
`g 0 = r 0`. -/
theorem ief_monomial_zero_cumulative_dissipation_le_init (hab : ∀ i, a i ≤ b i) (hΔt : 0 < Δt)
    (hG : IsDissipativeBoxOp a b G)
    (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n)) (hφ_per : ∀ n ≤ N, IsBoxPeriodic a b (φ n))
    (hr : ∀ n ≤ N, ContinuousOn (r n) (euclideanBox a b))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1))) (hμ_per : ∀ n < N, IsBoxPeriodic a b (μ (n + 1)))
    (hg0 : g 0 = r 0) (htraj : IsIEFTrajectory Δt G (iefMonomial 0) P φ μ r g N) :
    0 ≤ -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ∧
      -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ≤
        -iefModifiedEnergy a b (φ N) (r N) (g N) + iefModifiedEnergy a b (φ 0) (r 0) (g 0) ∧
      -iefModifiedEnergy a b (φ N) (r N) (g N) + iefModifiedEnergy a b (φ 0) (r 0) (g 0) ≤
        iefModifiedEnergy a b (φ 0) (r 0) (g 0) :=
  ief_cumulative_dissipation_le_init_of_nonneg hab hΔt hG
    (deriv_iefMonomial_nonneg 0) (continuous_deriv_iefMonomial 0) hφ hφ_per hr
    (fun n hn ↦ (htraj.g_eq_r_of_iefMonomial_zero hg0 n hn).symm ▸ hr n hn)
    hμ hμ_per htraj (htraj.iefModifiedEnergy_nonneg_of_iefMonomial_zero a b hg0 N le_rfl)

/-- Unconditional `H⁻¹` (`𝒢 = Δ`) cumulative gradient estimate bounded by `Ê⁰` at `k = 0`. -/
theorem ief_monomial_zero_cumulative_dissipation_hMinusOneFlowOp_le_init (hab : ∀ i, a i ≤ b i)
    (hΔt : 0 < Δt) (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n)) (hφ_per : ∀ n ≤ N, IsBoxPeriodic a b (φ n))
    (hr : ∀ n ≤ N, ContinuousOn (r n) (euclideanBox a b))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1))) (hμ_per : ∀ n < N, IsBoxPeriodic a b (μ (n + 1)))
    (hg0 : g 0 = r 0) (htraj : IsIEFTrajectory Δt hMinusOneFlowOp (iefMonomial 0) P φ μ r g N) :
    0 ≤ ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) * Δt ∧
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) * Δt ≤
        iefModifiedEnergy a b (φ 0) (r 0) (g 0) :=
  ief_cumulative_dissipation_hMinusOneFlowOp_le_init_of_nonneg hab hΔt
    (deriv_iefMonomial_nonneg 0) (continuous_deriv_iefMonomial 0) hφ hφ_per hr
    (fun n hn ↦ (htraj.g_eq_r_of_iefMonomial_zero hg0 n hn).symm ▸ hr n hn)
    hμ hμ_per htraj (htraj.iefModifiedEnergy_nonneg_of_iefMonomial_zero a b hg0 N le_rfl)

/-- Unconditional `L²` (`𝒢 = -I`) cumulative norm estimate bounded by `Ê⁰` at `k = 0`. -/
theorem ief_monomial_zero_cumulative_dissipation_l2FlowOp_le_init (hab : ∀ i, a i ≤ b i)
    (hΔt : 0 < Δt) (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n)) (hφ_per : ∀ n ≤ N, IsBoxPeriodic a b (φ n))
    (hr : ∀ n ≤ N, ContinuousOn (r n) (euclideanBox a b))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1))) (hμ_per : ∀ n < N, IsBoxPeriodic a b (μ (n + 1)))
    (hg0 : g 0 = r 0) (htraj : IsIEFTrajectory Δt l2FlowOp (iefMonomial 0) P φ μ r g N) :
    0 ≤ ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) * Δt ∧
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) * Δt ≤
        iefModifiedEnergy a b (φ 0) (r 0) (g 0) :=
  ief_cumulative_dissipation_l2FlowOp_le_init_of_nonneg hab hΔt
    (deriv_iefMonomial_nonneg 0) (continuous_deriv_iefMonomial 0) hφ hφ_per hr
    (fun n hn ↦ (htraj.g_eq_r_of_iefMonomial_zero hg0 n hn).symm ▸ hr n hn)
    hμ hμ_per htraj (htraj.iefModifiedEnergy_nonneg_of_iefMonomial_zero a b hg0 N le_rfl)

end OddMonomialIEF

/-! ### 4. Sharpness Counterexamples for Cumulative Potential Estimates -/

section SharpnessCounterexamples

private lemma spatialGrad_const {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  ext i; rw [spatialGrad_apply, PiLp.zero_apply, partialDeriv_const]

/-- **Sharpness of `0 ≤ Ê^N` on `[0, 2π]²` for the odd-monomial IEF scheme (`k = 3`, `g(r) = r⁷`)**:
using `doubleWellPotential`, `doubleWellDeriv`, shift `A₁ = 55 / 64 > 0`, `l2FlowOp` (`𝒢 = -I`),
and `Δt = 2048 / 63 > 0`, there exists a smooth `2π`-periodic `1`-step IEF trajectory initialized
by `iefMonomialAux 3`, `iefMonomial 3`, and `iefMonomialWeight 3` such that `0 < Ê⁰`, `Ê¹ < 0`,
`-Ê¹ + Ê⁰ > Ê⁰`, and `(∫ (μ 1 x)²) * Δt > Ê⁰` (hence also for the unshifted `n = 0, 1` sum for any
`μ₀`). -/
theorem ief_cor32_monomial_k3_l2_counterexample :
    ∃ (A₁ Δt : ℝ) (P φ μ r g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < A₁ ∧ (∀ y : ℝ, 0 < doubleWellPotential y + A₁) ∧ 0 < Δt ∧
      (∀ n ≤ 1, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ IsBoxPeriodic 0 (twoPiVec 2) (φ n) ∧
        ContDiff ℝ (⊤ : ℕ∞) (r n) ∧ ContDiff ℝ (⊤ : ℕ∞) (g n)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (μ 1) ∧ IsBoxPeriodic 0 (twoPiVec 2) (μ 1) ∧
      (∀ x, r 0 x = iefMonomialAux 3 doubleWellPotential A₁ (φ 0 x) ∧
        g 0 x = iefMonomial 3 (r 0 x) ∧
        P 0 x = iefMonomialWeight 3 doubleWellPotential doubleWellDeriv A₁ (φ 0 x)) ∧
      IsIEFTrajectory Δt l2FlowOp (iefMonomial 3) P φ μ r g 1 ∧
      0 < iefModifiedEnergy 0 (twoPiVec 2) (φ 0) (r 0) (g 0) ∧
      iefModifiedEnergy 0 (twoPiVec 2) (φ 1) (r 1) (g 1) < 0 ∧
      iefModifiedEnergy 0 (twoPiVec 2) (φ 0) (r 0) (g 0) <
        -iefModifiedEnergy 0 (twoPiVec 2) (φ 1) (r 1) (g 1) +
          iefModifiedEnergy 0 (twoPiVec 2) (φ 0) (r 0) (g 0) ∧
      iefModifiedEnergy 0 (twoPiVec 2) (φ 0) (r 0) (g 0) <
        ∑ n ∈ Finset.range 1, (∫ x in euclideanBox 0 (twoPiVec 2), (μ (n + 1) x) ^ 2) * Δt ∧
      (∀ μ₀ : EuclideanSpace ℝ (Fin 2) → ℝ,
        iefModifiedEnergy 0 (twoPiVec 2) (φ 0) (r 0) (g 0) <
          (∫ x in euclideanBox 0 (twoPiVec 2), (μ₀ x) ^ 2) * Δt +
            (∫ x in euclideanBox 0 (twoPiVec 2), (μ 1 x) ^ 2) * Δt) := by
  let P : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ -3 / 64
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n _ ↦ if n = 0 then 1 / 2 else 277 / 42
  let μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ -3 / 16
  let r : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n _ ↦ if n = 0 then 1 else 5 / 7
  let g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n _ ↦ if n = 0 then 1 else -1
  have hφ0 : φ 0 = fun _ ↦ (1 / 2 : ℝ) := rfl
  have hr0 : r 0 = fun _ ↦ (1 : ℝ) := rfl
  have hg0 : g 0 = fun _ ↦ (1 : ℝ) := rfl
  have hφ1 : φ 1 = fun _ ↦ (277 / 42 : ℝ) := rfl
  have hr1 : r 1 = fun _ ↦ (5 / 7 : ℝ) := rfl
  have hg1 : g 1 = fun _ ↦ (-1 : ℝ) := rfl
  have hV := volume_real_euclideanBox_zero_twoPiVec_pos 2
  have hE0 : iefModifiedEnergy 0 (twoPiVec 2) (φ 0) (r 0) (g 0) =
      volume.real (euclideanBox 0 (twoPiVec 2)) := by
    rw [iefModifiedEnergy_def, hφ0, hr0, hg0]; simp_rw [spatialGrad_const, norm_zero]
    simp [smul_eq_mul]
  have hE1 : iefModifiedEnergy 0 (twoPiVec 2) (φ 1) (r 1) (g 1) =
      -(5 / 7 : ℝ) * volume.real (euclideanBox 0 (twoPiVec 2)) := by
    rw [iefModifiedEnergy_def, hφ1, hr1, hg1]; simp_rw [spatialGrad_const, norm_zero]
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]; ring
  have hμ1_int : (∫ x in euclideanBox 0 (twoPiVec 2), (μ 1 x) ^ 2) * (2048 / 63 : ℝ) =
      (8 / 7 : ℝ) * volume.real (euclideanBox 0 (twoPiVec 2)) := by
    simp_rw [μ]; rw [setIntegral_const, smul_eq_mul]; ring
  refine ⟨55 / 64, 2048 / 63, P, φ, μ, r, g, by norm_num,
    fun y ↦ by linarith [doubleWellPotential_nonneg y], by norm_num,
    fun _ _ ↦ ⟨contDiff_const, IsBoxPeriodic.const _ _ _, contDiff_const, contDiff_const⟩,
    contDiff_const, IsBoxPeriodic.const _ _ _, ?_, ?_, by linarith, by linarith, by linarith,
    by rw [Finset.sum_range_one, hμ1_int, hE0]; linarith, fun μ₀ ↦ ?_⟩
  · intro x
    have hF : doubleWellPotential (1 / 2) + (55 / 64 : ℝ) = 1 := by
      rw [doubleWellPotential_apply]; norm_num
    have hf : doubleWellDeriv (1 / 2) = -3 / 8 := by rw [doubleWellDeriv_apply]; norm_num
    exact ⟨by simp only [hr0, hφ0, iefMonomialAux_def, hF, Real.one_rpow],
      by simp only [hg0, hr0, iefMonomial_def, one_pow],
      by simp only [P, hφ0, iefMonomialWeight_def, hF, hf, Real.one_rpow]; norm_num⟩
  · intro n hn; obtain rfl : n = 0 := Nat.lt_one_iff.mp hn; intro x
    have hlap : Δ (φ 1) x = 0 := by rw [hφ1]; simp
    rw [hlap]
    simp only [hφ0, hφ1, hr0, hr1, hg0, hg1, μ, P, l2FlowOp_apply, deriv_iefMonomial]; norm_num
  · have hnn : 0 ≤ (∫ x in euclideanBox 0 (twoPiVec 2), (μ₀ x) ^ 2) * (2048 / 63 : ℝ) :=
      mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)
    rw [hμ1_int, hE0]; linarith

/-- **Sharpness of the shifted summation index (`μ (n + 1)` vs `μ n`) on non-constant smooth
periodic fields**: on `euclideanBox 0 (twoPiVec 2)` with `φ₀ = sinCosMode2D`, `F = 0`, `f = 0`,
`A₁ = 1`, exact IEF initialization `(r 0, g 0, P 0)` via `iefMonomialAux k`, `iefMonomial k`, and
`iefMonomialWeight k`, and exact initial chemical potential
`μ₀ = unitChemicalPotential 0 φ₀ = -Δ φ₀`, there exist `0 < Δt` and `C^∞` `2π`-periodic `1`-step IEF
trajectories for both `l2FlowOp` (`𝒢 = -I`) and `hMinusOneFlowOp` (`𝒢 = Δ`) at every monomial
degree `k : ℕ` such that `0 ≤ Ê¹` and `0 < Ê⁰`, yet the unshifted `n = 0, 1` sums strictly exceed
`Ê⁰` for both operators. -/
theorem ief_cor32_unshifted_index_sinCos_counterexample (k : ℕ) :
    ∃ (Δt : ℝ) (P φ_l2 φ_h1 μ_l2 μ_h1 r g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < Δt ∧ φ_l2 0 = sinCosMode2D ∧ φ_h1 0 = sinCosMode2D ∧
      μ_l2 0 = unitChemicalPotential 0 (φ_l2 0) ∧ μ_h1 0 = unitChemicalPotential 0 (φ_h1 0) ∧
      (∀ x, r 0 x = iefMonomialAux k 0 1 (φ_l2 0 x) ∧
        g 0 x = iefMonomial k (r 0 x) ∧
        P 0 x = iefMonomialWeight k 0 0 1 (φ_l2 0 x)) ∧
      (∀ n ≤ 1, ContDiff ℝ (⊤ : ℕ∞) (φ_l2 n) ∧ IsBoxPeriodic 0 (twoPiVec 2) (φ_l2 n) ∧
        ContDiff ℝ (⊤ : ℕ∞) (φ_h1 n) ∧ IsBoxPeriodic 0 (twoPiVec 2) (φ_h1 n) ∧
        ContDiff ℝ (⊤ : ℕ∞) (μ_l2 n) ∧ IsBoxPeriodic 0 (twoPiVec 2) (μ_l2 n) ∧
        ContDiff ℝ (⊤ : ℕ∞) (μ_h1 n) ∧ IsBoxPeriodic 0 (twoPiVec 2) (μ_h1 n) ∧
        ContDiff ℝ (⊤ : ℕ∞) (r n) ∧ IsBoxPeriodic 0 (twoPiVec 2) (r n) ∧
        ContDiff ℝ (⊤ : ℕ∞) (g n) ∧ IsBoxPeriodic 0 (twoPiVec 2) (g n)) ∧
      IsIEFTrajectory Δt l2FlowOp (iefMonomial k) P φ_l2 μ_l2 r g 1 ∧
      IsIEFTrajectory Δt hMinusOneFlowOp (iefMonomial k) P φ_h1 μ_h1 r g 1 ∧
      0 ≤ iefModifiedEnergy 0 (twoPiVec 2) (φ_l2 1) (r 1) (g 1) ∧
      0 ≤ iefModifiedEnergy 0 (twoPiVec 2) (φ_h1 1) (r 1) (g 1) ∧
      0 < iefModifiedEnergy 0 (twoPiVec 2) (φ_h1 0) (r 0) (g 0) ∧
      iefModifiedEnergy 0 (twoPiVec 2) (φ_l2 0) (r 0) (g 0) <
        ∑ n ∈ Finset.range 2, (∫ x in euclideanBox 0 (twoPiVec 2), (μ_l2 n x) ^ 2) * Δt ∧
      iefModifiedEnergy 0 (twoPiVec 2) (φ_h1 0) (r 0) (g 0) <
        ∑ n ∈ Finset.range 2,
          (∫ x in euclideanBox 0 (twoPiVec 2), ‖spatialGrad (μ_h1 n) x‖ ^ 2) * Δt := by
  have hab : ∀ i : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) i ≤ twoPiVec 2 i :=
    fun _ ↦ by simp [Real.pi_pos.le]
  let D : ℝ := ∫ x in euclideanBox 0 (twoPiVec 2), ‖spatialGrad sinCosMode2D x‖ ^ 2
  have hD_pos : 0 < D := integral_norm_spatialGrad_sinCosMode2D_sq_pos
  have hV_pos := volume_real_euclideanBox_zero_twoPiVec_pos 2
  have hL2_mode : ∫ x in euclideanBox 0 (twoPiVec 2), (sinCosMode2D x) ^ 2 = (1 / 2 : ℝ) * D := by
    have hgreen := integral_mul_laplacian_self_euclideanBox_of_isBoxPeriodic hab
      (contDiff_sinCosMode2D.of_le (by simp)) isBoxPeriodic_sinCosMode2D
    simp_rw [laplacian_sinCosMode2D, show ∀ x, sinCosMode2D x * (-2 * sinCosMode2D x) =
      -2 * (sinCosMode2D x) ^ 2 from fun _ ↦ by ring, integral_const_mul] at hgreen
    dsimp only [D]; linarith
  let E₀_val : ℝ := (1 / 2 : ℝ) * D + volume.real (euclideanBox 0 (twoPiVec 2))
  have hE0_pos : 0 < E₀_val := by dsimp only [E₀_val]; linarith
  let Δt : ℝ := (E₀_val + 1) / (2 * D)
  have hΔt_pos : 0 < Δt := div_pos (by linarith) (by linarith)
  let c_l2 : ℝ := 1 / (1 + 2 * Δt)
  let c_h1 : ℝ := 1 / (1 + 4 * Δt)
  let P : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
  let φ_l2 : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n ↦ if n = 0 then sinCosMode2D else fun x ↦ c_l2 * sinCosMode2D x
  let φ_h1 : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n ↦ if n = 0 then sinCosMode2D else fun x ↦ c_h1 * sinCosMode2D x
  let μ_l2 : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n ↦ if n = 0 then fun x ↦ 2 * sinCosMode2D x else fun x ↦ (2 * c_l2) * sinCosMode2D x
  let μ_h1 : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n ↦ if n = 0 then fun x ↦ 2 * sinCosMode2D x else fun x ↦ (2 * c_h1) * sinCosMode2D x
  let r : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
  let g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
  have hμ0_eq : (fun x ↦ 2 * sinCosMode2D x) = unitChemicalPotential 0 sinCosMode2D := by
    ext x; simp [unitChemicalPotential_apply, laplacian_sinCosMode2D]
  have hE0_eq : iefModifiedEnergy 0 (twoPiVec 2) sinCosMode2D (r 0) (g 0) = E₀_val := by
    rw [iefModifiedEnergy_def]; simp only [r, g, mul_one, setIntegral_const, smul_eq_mul, E₀_val, D]
  have hlap_mul : ∀ (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      Δ (fun y ↦ a * sinCosMode2D y) x = -2 * a * sinCosMode2D x := fun a x ↦ by
    have hsm : Δ (a • sinCosMode2D) x = a • Δ sinCosMode2D x :=
      laplacian_smul a (contDiff_sinCosMode2D.contDiffAt.of_le (by simp))
    change Δ (a • sinCosMode2D) x = _; rw [hsm, laplacian_sinCosMode2D, smul_eq_mul]; ring
  have hcd_mul : ∀ a : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ a * sinCosMode2D x) ∧
      IsBoxPeriodic 0 (twoPiVec 2) (fun x ↦ a * sinCosMode2D x) := fun a ↦
    ⟨contDiff_const.mul contDiff_sinCosMode2D,
      (IsBoxPeriodic.const _ _ a).mul isBoxPeriodic_sinCosMode2D⟩
  have hnn_E : ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      0 ≤ iefModifiedEnergy 0 (twoPiVec 2) u (r 1) (g 1) := fun u ↦ by
    rw [iefModifiedEnergy_def]
    exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
      (integral_nonneg fun _ ↦ by simp [g, r])
  refine ⟨Δt, P, φ_l2, φ_h1, μ_l2, μ_h1, r, g, hΔt_pos, rfl, rfl, hμ0_eq, hμ0_eq,
    fun _ ↦ ⟨by simp [r, iefMonomialAux_def], by simp [g, r], by simp [P, iefMonomialWeight_def]⟩,
    ?_, ?_, ?_, hnn_E _, hnn_E _, by change 0 < iefModifiedEnergy _ _ sinCosMode2D _ _; linarith,
    ?_, ?_⟩
  · intro n _
    by_cases hn0 : n = 0 <;> simp only [φ_l2, φ_h1, μ_l2, μ_h1, r, g, hn0, ↓reduceIte]
    · exact ⟨contDiff_sinCosMode2D, isBoxPeriodic_sinCosMode2D,
        contDiff_sinCosMode2D, isBoxPeriodic_sinCosMode2D, (hcd_mul 2).1, (hcd_mul 2).2,
        (hcd_mul 2).1, (hcd_mul 2).2, contDiff_const, IsBoxPeriodic.const _ _ _,
        contDiff_const, IsBoxPeriodic.const _ _ _⟩
    · exact ⟨(hcd_mul _).1, (hcd_mul _).2, (hcd_mul _).1, (hcd_mul _).2,
        (hcd_mul _).1, (hcd_mul _).2, (hcd_mul _).1, (hcd_mul _).2, contDiff_const,
        IsBoxPeriodic.const _ _ _, contDiff_const, IsBoxPeriodic.const _ _ _⟩
  · intro n hn; obtain rfl : n = 0 := Nat.lt_one_iff.mp hn; intro x
    have hc : 1 + 2 * Δt ≠ 0 := by linarith
    change (c_l2 * sinCosMode2D x - sinCosMode2D x) / Δt = l2FlowOp (μ_l2 1) x ∧
      μ_l2 1 x = -Δ (fun y ↦ c_l2 * sinCosMode2D y) x + _ * 0 ∧ (1 : ℝ) - 1 = 0 * _ ∧
      (1 : ℝ) - 1 = _ * ((1 : ℝ) - 1)
    rw [show μ_l2 1 = fun y ↦ (2 * c_l2) * sinCosMode2D y from rfl, l2FlowOp_apply, hlap_mul]
    simp only [mul_zero, zero_mul, add_zero, sub_self]
    exact ⟨by dsimp only [c_l2]; field_simp [hΔt_pos.ne', hc]; ring, by ring, trivial, trivial⟩
  · intro n hn; obtain rfl : n = 0 := Nat.lt_one_iff.mp hn; intro x
    have hc : 1 + 4 * Δt ≠ 0 := by linarith
    change (c_h1 * sinCosMode2D x - sinCosMode2D x) / Δt = hMinusOneFlowOp (μ_h1 1) x ∧
      μ_h1 1 x = -Δ (fun y ↦ c_h1 * sinCosMode2D y) x + _ * 0 ∧ (1 : ℝ) - 1 = 0 * _ ∧
      (1 : ℝ) - 1 = _ * ((1 : ℝ) - 1)
    rw [show μ_h1 1 = fun y ↦ (2 * c_h1) * sinCosMode2D y from rfl, hMinusOneFlowOp_apply,
      hlap_mul, hlap_mul]
    simp only [mul_zero, zero_mul, add_zero, sub_self]
    exact ⟨by dsimp only [c_h1]; field_simp [hΔt_pos.ne', hc]; ring, by ring, trivial, trivial⟩
  · change iefModifiedEnergy 0 (twoPiVec 2) sinCosMode2D (r 0) (g 0) < _
    rw [Finset.sum_range_succ, Finset.sum_range_one, hE0_eq]
    have h0_val : (∫ x in euclideanBox 0 (twoPiVec 2), (μ_l2 0 x) ^ 2) * Δt = E₀_val + 1 := by
      change (∫ x in euclideanBox 0 (twoPiVec 2), (2 * sinCosMode2D x) ^ 2) * Δt = E₀_val + 1
      simp_rw [show ∀ x, (2 * sinCosMode2D x) ^ 2 = (4 : ℝ) * (sinCosMode2D x) ^ 2 from
        fun _ ↦ by ring]
      rw [integral_const_mul, hL2_mode]; dsimp only [Δt]; field_simp [hD_pos.ne']; ring
    linarith [mul_nonneg
      (setIntegral_nonneg (μ := volume) (isClosed_euclideanBox 0 (twoPiVec 2)).measurableSet
        fun x _ ↦ sq_nonneg (μ_l2 1 x)) hΔt_pos.le]
  · change iefModifiedEnergy 0 (twoPiVec 2) sinCosMode2D (r 0) (g 0) < _
    rw [Finset.sum_range_succ, Finset.sum_range_one, hE0_eq]
    have hgrad_two : ∀ x, ‖spatialGrad (fun y ↦ 2 * sinCosMode2D y) x‖ ^ 2 =
        (4 : ℝ) * ‖spatialGrad sinCosMode2D x‖ ^ 2 := fun x ↦ by
      have hsg : spatialGrad (fun y ↦ 2 * sinCosMode2D y) x =
          (2 : ℝ) • spatialGrad sinCosMode2D x := by
        ext i; rw [spatialGrad_apply, PiLp.smul_apply, spatialGrad_apply]
        exact partialDeriv_const_smul i (2 : ℝ)
          ((contDiff_sinCosMode2D.of_le (by simp)).differentiable one_ne_zero x)
      rw [hsg, norm_smul, Real.norm_eq_abs]; norm_num; ring
    have h0_val : (∫ x in euclideanBox 0 (twoPiVec 2), ‖spatialGrad (μ_h1 0) x‖ ^ 2) * Δt =
        2 * (E₀_val + 1) := by
      change (∫ x in euclideanBox 0 (twoPiVec 2),
        ‖spatialGrad (fun y ↦ 2 * sinCosMode2D y) x‖ ^ 2) * Δt = 2 * (E₀_val + 1)
      simp_rw [hgrad_two]; rw [integral_const_mul]
      change ((4 : ℝ) * D) * Δt = 2 * (E₀_val + 1)
      dsimp only [Δt]; field_simp [hD_pos.ne']; ring
    linarith [mul_nonneg
      (setIntegral_nonneg (μ := volume) (isClosed_euclideanBox 0 (twoPiVec 2)).measurableSet
        fun x _ ↦ sq_nonneg ‖spatialGrad (μ_h1 1) x‖) hΔt_pos.le]

end SharpnessCounterexamples

end Papers.arxiv_2306_06586

