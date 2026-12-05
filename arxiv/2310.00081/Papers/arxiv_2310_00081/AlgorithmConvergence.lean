module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington de Oliveira, Valentina Sessa,
   David Sossa, "Computing critical angles between two convex cones", arXiv:2310.00081,
   https://arxiv.org/abs/2310.00081v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00081.ConeFamilies
public import Papers.arxiv_2310_00081.DinkelbachBcp
public import Papers.arxiv_2310_00081.FractionalProgram
public import Papers.arxiv_2310_00081.LiscCones
public import Papers.arxiv_2310_00081.PartialLinearization
public import Papers.arxiv_2310_00081.PolyhedralCones
public import Papers.arxiv_2310_00081.Stationarity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Sequences

/-!
# Sequential Regularized Partial Linearization and Global Convergence

This module formalizes Algorithm 1 (Sequential Regularized Partial Linearization), its Armijo line
search well-definedness, global subsequential convergence to stationary points and critical pairs,
source-errata counterexamples, and an end-to-end polyhedral convergence witness from Sections 5 and
6 of Welington de Oliveira, Valentina Sessa, and David Sossa, *"Computing critical angles between
two convex cones"* (`arXiv:2310.00081v1`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_00081.linGradX_eq_gradient_bcpObj`,
  `Papers.arxiv_2310_00081.linGradY_eq_gradient_bcpObj`.
- `Papers.arxiv_2310_00081.IsArmijoStep`, `Papers.arxiv_2310_00081.IsSrplStop`,
  `Papers.arxiv_2310_00081.isMaxfracStationary_of_isSrplStop`,
  `Papers.arxiv_2310_00081.exists_isArmijoStep`, `Papers.arxiv_2310_00081.armijoExp`,
  `Papers.arxiv_2310_00081.armijoStep`, `Papers.arxiv_2310_00081.isArmijoStep_armijoStep`,
  `Papers.arxiv_2310_00081.not_isArmijoStep_of_lt_armijoExp`,
  `Papers.arxiv_2310_00081.armijoStep_mem_Ioc`, `Papers.arxiv_2310_00081.IsSrplSequence`,
  `Papers.arxiv_2310_00081.srplStepSol`, `Papers.arxiv_2310_00081.srplIter`,
  `Papers.arxiv_2310_00081.isSrplSequence_srplIter`,
  `Papers.arxiv_2310_00081.IsSrplSequence.mem_spectraplexProd`.
- `Papers.arxiv_2310_00081.isMaxfracStationary_of_mapClusterPt`,
  `Papers.arxiv_2310_00081.exists_mapClusterPt_isMaxfracStationary`,
  `Papers.arxiv_2310_00081.isCriticalPair_of_mapClusterPt`.
- `Papers.arxiv_2310_00081.errata_beta_gt_one_counterexample`,
  `Papers.arxiv_2310_00081.errata_row_index_formula_counterexample`,
  `Papers.arxiv_2310_00081.nonnegOrthant_schurCone_srpl_convergence_witness`.

## Source correspondence

`main.tex`:
- Section 5, lines 839–1025 (Algorithm 1 , Armijo backtracking line search,
  Theorem 4 , and asymptotic critical-pair corollary on lines 1020–1023).
- Section 6.1, lines 1061–1100 (`n = 5` nonnegative orthant and Schur cone specialization with
  `μ₁ = 0.01`, `μ₂ = 2.6`) and Section 6.3, lines 1268–1289 (`n = 3` upper-triangular indexing).

## Formalization Notes

- In Algorithm 1 Step 0 (`arXiv:2310.00081v1`, line 844) and Theorem 4 (line 988), the initial trial
  step size is constrained only by `β > 0`. Adding `β ≤ 1` guarantees `t_k = β ρ^{ℓ_k} ∈ (0, 1]` and
  keeps every iterate in `spectraplexProd X Y`; `errata_beta_gt_one_counterexample` demonstrates
  that `β = 2 > 0` can step outside the symmetric cone at `k = 0` and break Armijo termination at
  `k = 1`. See `README.md#formalization-notes`.
- In Section 6.3 (`arXiv:2310.00081v1`, line 1272), `errata_row_index_formula_counterexample`
  records the concrete `n = 3` witness comparing `2k - j_k(j_k - 1)/2` with the intended 1-based row
  index `k - j_k(j_k - 1)/2` (`symmTriIdxEquiv_one_based`). See `README.md#formalization-notes`.
-/

public section

open Set Filter
open scoped InnerProductSpace BigOperators Topology

namespace Papers.arxiv_2310_00081

/-! ### 1. Bridge Between `linGradX`/`linGradY` and `bcpObj` Partial Gradients -/

section BcpGradBridge
/-- Identification `linGradX G H xk yk = ∇_x f_{δ_k}(x^k, y^k)` when `G xk ≠ 0` (`\eqref{gradx}`).
-/
theorem linGradX_eq_gradient_bcpObj {X Y V : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [AddCommMonoid Y]
    [Module ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {xk : X} {yk : Y} (hGx : G xk ≠ 0) :
    linGradX G H xk yk = gradient (fun x' ↦ bcpObj G H (fracObj G H xk yk) x' yk) xk := by
  rw [linGradX_eq_sub, gradient_bcpObj_left G H _ yk hGx]
/-- Identification `linGradY G H xk yk = ∇_y f_{δ_k}(x^k, y^k)` when `H yk ≠ 0` (`\eqref{grady}`).
-/
theorem linGradY_eq_gradient_bcpObj {X Y V : Type*} [AddCommMonoid X] [Module ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {xk : X} {yk : Y} (hHy : H yk ≠ 0) :
    linGradY G H xk yk = gradient (fun y' ↦ bcpObj G H (fracObj G H xk yk) xk y') yk := by
  rw [linGradY_eq_sub, gradient_bcpObj_right G H _ xk hHy,
    mul_right_comm (fracObj G H xk yk) ‖G xk‖ ‖H yk‖⁻¹]
end BcpGradBridge

/-! ### 2. Algorithm 1: Armijo Backtracking and SRPL Sequences -/

section ArmijoAndStop

section BasicArmijo
variable {X Y V : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Armijo sufficient-decrease condition at `(xk, yk)` along `(d₁, d₂)` with step `t`
(Algorithm 1, Step 3, lines 877–879). -/
def IsArmijoStep (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (α : ℝ)
    (xk : X) (yk : Y) (d₁ : X) (d₂ : Y) (t : ℝ) : Prop :=
  fracObj G H (xk + t • d₁) (yk + t • d₂) ≤
    fracObj G H xk yk +
      α * t * ((linModelX G H xk yk d₁ + linModelY G H xk yk d₂) / (‖G xk‖ * ‖H yk‖))
/-- Definitional unfolding of `IsArmijoStep`. -/
theorem isArmijoStep_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (α : ℝ)
    (xk : X) (yk : Y) (d₁ : X) (d₂ : Y) (t : ℝ) :
    IsArmijoStep G H α xk yk d₁ d₂ t =
      (fracObj G H (xk + t • d₁) (yk + t • d₂) ≤ fracObj G H xk yk +
        α * t * ((linModelX G H xk yk d₁ + linModelY G H xk yk d₂) / (‖G xk‖ * ‖H yk‖))) := by rfl
/-- Characterization of `IsArmijoStep`. -/
@[simp, grind =] theorem isArmijoStep_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {α : ℝ}
    {xk d₁ : X} {yk d₂ : Y} {t : ℝ} :
    IsArmijoStep G H α xk yk d₁ d₂ t ↔
      fracObj G H (xk + t • d₁) (yk + t • d₂) ≤ fracObj G H xk yk +
        α * t * ((linModelX G H xk yk d₁ + linModelY G H xk yk d₂) / (‖G xk‖ * ‖H yk‖)) := by rfl
/-- Smallest nonnegative Armijo exponent `ℓ_k` (defaulting to `0` if none exists; Algorithm 1,
Step 3, line 876). -/
noncomputable def armijoExp (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (β α ρ : ℝ)
    (xk : X) (yk : Y) (d₁ : X) (d₂ : Y) : ℕ :=
  sInf {ℓ : ℕ | IsArmijoStep G H α xk yk d₁ d₂ (β * ρ ^ ℓ)}
/-- Definitional unfolding of `armijoExp`. -/
theorem armijoExp_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (β α ρ : ℝ)
    (xk : X) (yk : Y) (d₁ : X) (d₂ : Y) :
    armijoExp G H β α ρ xk yk d₁ d₂ =
      sInf {ℓ : ℕ | IsArmijoStep G H α xk yk d₁ d₂ (β * ρ ^ ℓ)} := by rfl
/-- Armijo step size `t_k = β * ρ ^ ℓ_k` (Algorithm 1, Step 3, line 876). -/
noncomputable def armijoStep (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (β α ρ : ℝ)
    (xk : X) (yk : Y) (d₁ : X) (d₂ : Y) : ℝ :=
  β * ρ ^ armijoExp G H β α ρ xk yk d₁ d₂
/-- Definitional unfolding of `armijoStep`. -/
theorem armijoStep_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (β α ρ : ℝ)
    (xk : X) (yk : Y) (d₁ : X) (d₂ : Y) :
    armijoStep G H β α ρ xk yk d₁ d₂ = β * ρ ^ armijoExp G H β α ρ xk yk d₁ d₂ := by rfl
/-- `armijoStep` satisfies `IsArmijoStep` whenever an Armijo exponent exists. -/
theorem isArmijoStep_armijoStep {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {β α ρ : ℝ} {xk d₁ : X}
    {yk d₂ : Y} (hex : ∃ ℓ : ℕ, IsArmijoStep G H α xk yk d₁ d₂ (β * ρ ^ ℓ)) :
    IsArmijoStep G H α xk yk d₁ d₂ (armijoStep G H β α ρ xk yk d₁ d₂) := by
  obtain ⟨ℓ, hℓ⟩ := hex; rw [armijoStep_def, armijoExp_def]
  exact Nat.sInf_mem (s := {m : ℕ | IsArmijoStep G H α xk yk d₁ d₂ (β * ρ ^ m)}) ⟨ℓ, hℓ⟩
/-- Minimality of `armijoExp`: every `m < armijoExp` fails `IsArmijoStep`. -/
theorem not_isArmijoStep_of_lt_armijoExp {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {β α ρ : ℝ}
    {xk d₁ : X} {yk d₂ : Y} {m : ℕ} (hm : m < armijoExp G H β α ρ xk yk d₁ d₂) :
    ¬IsArmijoStep G H α xk yk d₁ d₂ (β * ρ ^ m) := by
  rw [armijoExp_def] at hm; exact fun hmem ↦ hm.not_ge (Nat.sInf_le hmem)
/-- Under `0 < β ≤ 1` and `0 < ρ < 1`, `armijoStep` lies in `Set.Ioc 0 1`. -/
theorem armijoStep_mem_Ioc {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {β α ρ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (xk : X) (yk : Y) (d₁ : X) (d₂ : Y) :
    armijoStep G H β α ρ xk yk d₁ d₂ ∈ Set.Ioc 0 1 := by
  rw [armijoStep_def, Set.mem_Ioc]
  exact ⟨mul_pos hβ₀ (pow_pos hρ₀ _),
    (mul_le_of_le_one_right hβ₀.le (pow_le_one₀ hρ₀.le hρ₁.le)).trans hβ₁⟩
end BasicArmijo

section StopCriterion
variable {X Y V : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Stopping condition `L_1^k(\tilde x^k - x^k) = 0 ∧ L_2^k(\tilde y^k - y^k) = 0` of Algorithm 1
(Step 3, line 876). -/
def IsSrplStop (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) (xTilde : X) (yTilde : Y) :
    Prop :=
  linModelX G H xk yk (xTilde - xk) = 0 ∧ linModelY G H xk yk (yTilde - yk) = 0
/-- Definitional unfolding of `IsSrplStop`. -/
theorem isSrplStop_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y)
    (xTilde : X) (yTilde : Y) :
    IsSrplStop G H xk yk xTilde yTilde =
      (linModelX G H xk yk (xTilde - xk) = 0 ∧ linModelY G H xk yk (yTilde - yk) = 0) := by rfl
/-- Characterization of `IsSrplStop`. -/
@[simp, grind =] theorem isSrplStop_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {xk xTilde : X} {yk yTilde : Y} :
    IsSrplStop G H xk yk xTilde yTilde ↔
      linModelX G H xk yk (xTilde - xk) = 0 ∧ linModelY G H xk yk (yTilde - yk) = 0 := by rfl
end StopCriterion

/-- **Finite-termination stationarity (Algorithm 1, Step 3 & Propositions 5–6)**: if `IsSrplStop`
holds at a feasible pair `(xk, yk) ∈ spectraplexProd X Y`, then `(xk, yk)` is stationary for
`\eqref{maxfrac}`. -/
theorem isMaxfracStationary_of_isSrplStop {X Y V : Type*}
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {xk xTilde : X} {yk yTilde : Y} (hxy : (xk, yk) ∈ spectraplexProd X Y)
    (hxT : IsSubprobXSolution G H μ₁ xk yk xTilde) (hyT : IsSubprobYSolution G H μ₂ xk yk yTilde)
    (hstop : IsSrplStop G H xk yk xTilde yTilde) :
    IsMaxfracStationary G H xk yk := by
  rw [isSrplStop_iff] at hstop
  exact (isMaxfracStationary_iff_isSubprobSolution hG hH hμ₁ hμ₂ hxy).mpr
    ⟨(isSubprobXSolution_of_linModelX_eq_zero hμ₁ hxy.1 hxT hstop.1).1,
      (isSubprobYSolution_of_linModelY_eq_zero hμ₂ hxy.2 hyT hstop.2).1⟩

private lemma hasDerivAt_fracObj_line {X Y V : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x d₁ : X) (y d₂ : Y) {θ : ℝ}
    (hGx : G (x + θ • d₁) ≠ 0) (hHy : H (y + θ • d₂) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ fracObj G H (x + t • d₁) (y + t • d₂))
      ((linModelX G H (x + θ • d₁) (y + θ • d₂) d₁ +
        linModelY G H (x + θ • d₁) (y + θ • d₂) d₂) /
        (‖G (x + θ • d₁)‖ * ‖H (y + θ • d₂)‖)) θ := by
  have hx_d : HasDerivAt (fun t : ℝ ↦ x + t • d₁) d₁ θ := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id θ).smul_const d₁).const_add x
  have hy_d : HasDerivAt (fun t : ℝ ↦ y + t • d₂) d₂ θ := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id θ).smul_const d₂).const_add y
  refine ((hasFDerivAt_fracObj_prod G H (p := (x + θ • d₁, y + θ • d₂)) hGx hHy).comp θ
    (hx_d.hasFDerivAt.prodMk hy_d.hasFDerivAt)).hasDerivAt.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  change ⟪WithLp.toLp 2 _, WithLp.toLp 2 (d₁, d₂)⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  change ⟪(‖G (x + θ • d₁)‖ * ‖H (y + θ • d₂)‖)⁻¹ • G.adjoint (H (y + θ • d₂)) -
      (fracObj G H (x + θ • d₁) (y + θ • d₂) / ‖G (x + θ • d₁)‖ ^ 2) •
        G.adjoint (G (x + θ • d₁)), d₁⟫_ℝ +
    ⟪(‖G (x + θ • d₁)‖ * ‖H (y + θ • d₂)‖)⁻¹ • H.adjoint (G (x + θ • d₁)) -
      (fracObj G H (x + θ • d₁) (y + θ • d₂) / ‖H (y + θ • d₂)‖ ^ 2) •
        H.adjoint (H (y + θ • d₂)), d₂⟫_ℝ = _
  rw [← gradient_fracObj_left G H hGx hHy, ← gradient_fracObj_right G H hGx hHy,
    inner_gradient_fracObj_left_eq hGx hHy, inner_gradient_fracObj_right_eq hGx hHy,
    ← mul_add, inv_mul_eq_div]
private lemma linModel_sum_neg_of_not_stop {X Y V : Type*}
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {xk xTilde : X} {yk yTilde : Y} (hxy : (xk, yk) ∈ spectraplexProd X Y)
    (hxT : IsSubprobXSolution G H μ₁ xk yk xTilde) (hyT : IsSubprobYSolution G H μ₂ xk yk yTilde)
    (hnot : ¬IsSrplStop G H xk yk xTilde yTilde) :
    linModelX G H xk yk (xTilde - xk) + linModelY G H xk yk (yTilde - yk) < 0 := by
  have hx_le : linModelX G H xk yk (xTilde - xk) ≤ 0 :=
    (linModelX_sub_le hxy.1 hxT).trans (by nlinarith [sq_nonneg ‖xTilde - xk‖])
  have hy_le : linModelY G H xk yk (yTilde - yk) ≤ 0 :=
    (linModelY_sub_le hxy.2 hyT).trans (by nlinarith [sq_nonneg ‖yTilde - yk‖])
  by_contra hge; exact hnot ⟨by linarith, by linarith⟩
/-- **Well-definedness of Armijo backtracking (Algorithm 1, Step 3)**: if `¬IsSrplStop`, there
exists `ℓ : ℕ` such that `β * ρ ^ ℓ` satisfies `IsArmijoStep` (valid for any `α < 1`, covering
Step 0's `0 < α < 1`). -/
theorem exists_isArmijoStep {X Y V : Type*}
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {β α ρ μ₁ μ₂ : ℝ} (hβ : 0 < β) (hα : α < 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) {xk xTilde : X} {yk yTilde : Y}
    (hxy : (xk, yk) ∈ spectraplexProd X Y) (hxT : IsSubprobXSolution G H μ₁ xk yk xTilde)
    (hyT : IsSubprobYSolution G H μ₂ xk yk yTilde) (hnot : ¬IsSrplStop G H xk yk xTilde yTilde) :
    ∃ ℓ : ℕ, IsArmijoStep G H α xk yk (xTilde - xk) (yTilde - yk) (β * ρ ^ ℓ) := by
  set d₁ := xTilde - xk; set d₂ := yTilde - yk
  have hGx : G xk ≠ 0 := map_ne_zero_of_mem_spectraplex hG hxy.1
  have hHy : H yk ≠ 0 := map_ne_zero_of_mem_spectraplex hH hxy.2
  have hden : 0 < ‖G xk‖ * ‖H yk‖ := mul_pos (norm_pos_iff.mpr hGx) (norm_pos_iff.mpr hHy)
  set s := (linModelX G H xk yk d₁ + linModelY G H xk yk d₂) / (‖G xk‖ * ‖H yk‖)
  have hs_neg : s < 0 :=
    div_neg_of_neg_of_pos (linModel_sum_neg_of_not_stop hμ₁ hμ₂ hxy hxT hyT hnot) hden
  have hderiv : HasDerivAt (fun t : ℝ ↦ fracObj G H (xk + t • d₁) (yk + t • d₂)) s 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_fracObj_line G H xk d₁ yk d₂ (θ := 0)
      (by simpa only [zero_smul, add_zero] using hGx)
      (by simpa only [zero_smul, add_zero] using hHy)
  have ht_pos : ∀ ℓ : ℕ, 0 < β * ρ ^ ℓ := fun ℓ ↦ mul_pos hβ (pow_pos hρ₀ ℓ)
  have ht_zero : Tendsto (fun ℓ : ℕ ↦ β * ρ ^ ℓ) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).const_mul β
  have ht_nhds : Tendsto (fun ℓ : ℕ ↦ β * ρ ^ ℓ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero
      (Eventually.of_forall fun ℓ ↦ ht_pos ℓ)
  have hev : ∀ᶠ ℓ : ℕ in atTop,
      (β * ρ ^ ℓ)⁻¹ * (fracObj G H (xk + (β * ρ ^ ℓ) • d₁) (yk + (β * ρ ^ ℓ) • d₂) -
        fracObj G H xk yk) < α * s := by
    simpa only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul] using
      (hderiv.tendsto_slope_zero_right.comp ht_nhds).eventually
        (Iio_mem_nhds (by nlinarith : s < α * s))
  obtain ⟨ℓ, hℓ⟩ := hev.exists; refine ⟨ℓ, isArmijoStep_iff.mpr ?_⟩
  have hmul := mul_lt_mul_of_pos_left hℓ (ht_pos ℓ)
  rw [← mul_assoc, mul_inv_cancel₀ (ht_pos ℓ).ne', one_mul] at hmul; linarith
end ArmijoAndStop

section SrplSequences
variable {X Y V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Relational iterate specification for Algorithm 1, covering any choice of
Step-2 subproblem solutions `(xyTilde k)` at each step `k : ℕ` for `μ₁, μ₂ ≥ 0`. -/
def IsSrplSequence (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (β α ρ μ₁ μ₂ : ℝ)
    (xy xyTilde : ℕ → X × Y) : Prop :=
  xy 0 ∈ spectraplexProd X Y ∧
    (∀ k, IsSubprobXSolution G H μ₁ (xy k).1 (xy k).2 (xyTilde k).1 ∧
      IsSubprobYSolution G H μ₂ (xy k).1 (xy k).2 (xyTilde k).2) ∧
    ∀ k,
      (IsSrplStop G H (xy k).1 (xy k).2 (xyTilde k).1 (xyTilde k).2 → xy (k + 1) = xy k) ∧
      (¬IsSrplStop G H (xy k).1 (xy k).2 (xyTilde k).1 (xyTilde k).2 →
        let t := armijoStep G H β α ρ (xy k).1 (xy k).2
          ((xyTilde k).1 - (xy k).1) ((xyTilde k).2 - (xy k).2)
        xy (k + 1) = ((xy k).1 + t • ((xyTilde k).1 - (xy k).1),
          (xy k).2 + t • ((xyTilde k).2 - (xy k).2)))
/-- Definitional unfolding of `IsSrplSequence`. -/
theorem isSrplSequence_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (β α ρ μ₁ μ₂ : ℝ)
    (xy xyTilde : ℕ → X × Y) :
    IsSrplSequence G H β α ρ μ₁ μ₂ xy xyTilde =
      (xy 0 ∈ spectraplexProd X Y ∧
        (∀ k, IsSubprobXSolution G H μ₁ (xy k).1 (xy k).2 (xyTilde k).1 ∧
          IsSubprobYSolution G H μ₂ (xy k).1 (xy k).2 (xyTilde k).2) ∧
        ∀ k,
          (IsSrplStop G H (xy k).1 (xy k).2 (xyTilde k).1 (xyTilde k).2 → xy (k + 1) = xy k) ∧
          (¬IsSrplStop G H (xy k).1 (xy k).2 (xyTilde k).1 (xyTilde k).2 →
            let t := armijoStep G H β α ρ (xy k).1 (xy k).2
              ((xyTilde k).1 - (xy k).1) ((xyTilde k).2 - (xy k).2)
            xy (k + 1) = ((xy k).1 + t • ((xyTilde k).1 - (xy k).1),
              (xy k).2 + t • ((xyTilde k).2 - (xy k).2)))) := by rfl
/-- Canonical Step-2 subproblem solver pair `(xTilde, yTilde)` at `p = (xk, yk)`. -/
noncomputable def srplStepSol [Nontrivial X] [Nontrivial Y]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₁ μ₂ : ℝ) (p : X × Y) : X × Y :=
  (Classical.choose (exists_isSubprobXSolution G H μ₁ p.1 p.2),
    Classical.choose (exists_isSubprobYSolution G H μ₂ p.1 p.2))
/-- Definitional unfolding of `srplStepSol`. -/
theorem srplStepSol_def [Nontrivial X] [Nontrivial Y] (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    (μ₁ μ₂ : ℝ) (p : X × Y) : srplStepSol G H μ₁ μ₂ p =
      (Classical.choose (exists_isSubprobXSolution G H μ₁ p.1 p.2),
        Classical.choose (exists_isSubprobYSolution G H μ₂ p.1 p.2)) := by rfl
/-- `srplStepSol` solves both Step-2 subproblems `\eqref{lin1}` and `\eqref{lin2}`. -/
theorem isSubprobSolution_srplStepSol [Nontrivial X] [Nontrivial Y]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₁ μ₂ : ℝ) (p : X × Y) :
    IsSubprobXSolution G H μ₁ p.1 p.2 (srplStepSol G H μ₁ μ₂ p).1 ∧
      IsSubprobYSolution G H μ₂ p.1 p.2 (srplStepSol G H μ₁ μ₂ p).2 :=
  ⟨Classical.choose_spec (exists_isSubprobXSolution G H μ₁ p.1 p.2),
    Classical.choose_spec (exists_isSubprobYSolution G H μ₂ p.1 p.2)⟩
/-- Constructive trajectory `(x^k, y^k)` of Algorithm 1 starting from `p₀ = (x^0, y^0)`
(holding the iterate constant after finite termination). -/
noncomputable def srplIter [Nontrivial X] [Nontrivial Y]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (β α ρ μ₁ μ₂ : ℝ) (p₀ : X × Y) : ℕ → X × Y
  | 0 => p₀
  | k + 1 =>
    let p := srplIter G H β α ρ μ₁ μ₂ p₀ k
    let pTilde := srplStepSol G H μ₁ μ₂ p
    @ite _ (IsSrplStop G H p.1 p.2 pTilde.1 pTilde.2) (Classical.propDecidable _) p
      (let t := armijoStep G H β α ρ p.1 p.2 (pTilde.1 - p.1) (pTilde.2 - p.2);
        (p.1 + t • (pTilde.1 - p.1), p.2 + t • (pTilde.2 - p.2)))
/-- Initial value `srplIter ... p₀ 0 = p₀`. -/
@[simp, grind =] theorem srplIter_zero [Nontrivial X] [Nontrivial Y] (G : X →ₗ[ℝ] V)
    (H : Y →ₗ[ℝ] V) (β α ρ μ₁ μ₂ : ℝ) (p₀ : X × Y) : srplIter G H β α ρ μ₁ μ₂ p₀ 0 = p₀ := by rfl
/-- One-step recurrence of `srplIter`. -/
theorem srplIter_succ [Nontrivial X] [Nontrivial Y]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (β α ρ μ₁ μ₂ : ℝ) (p₀ : X × Y) (k : ℕ) :
    srplIter G H β α ρ μ₁ μ₂ p₀ (k + 1) =
      (let p := srplIter G H β α ρ μ₁ μ₂ p₀ k
        let pTilde := srplStepSol G H μ₁ μ₂ p
        @ite _ (IsSrplStop G H p.1 p.2 pTilde.1 pTilde.2) (Classical.propDecidable _) p
          (let t := armijoStep G H β α ρ p.1 p.2 (pTilde.1 - p.1) (pTilde.2 - p.2);
            (p.1 + t • (pTilde.1 - p.1), p.2 + t • (pTilde.2 - p.2)))) := by rfl
private lemma srplIter_succ_of_stop [Nontrivial X] [Nontrivial Y]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {β α ρ μ₁ μ₂ : ℝ} {p₀ : X × Y} {k : ℕ}
    (hs : IsSrplStop G H (srplIter G H β α ρ μ₁ μ₂ p₀ k).1 (srplIter G H β α ρ μ₁ μ₂ p₀ k).2
      (srplStepSol G H μ₁ μ₂ (srplIter G H β α ρ μ₁ μ₂ p₀ k)).1
      (srplStepSol G H μ₁ μ₂ (srplIter G H β α ρ μ₁ μ₂ p₀ k)).2) :
    srplIter G H β α ρ μ₁ μ₂ p₀ (k + 1) = srplIter G H β α ρ μ₁ μ₂ p₀ k := by
  rw [srplIter_succ]; dsimp only; split_ifs; rfl
private lemma srplIter_succ_of_not_stop [Nontrivial X] [Nontrivial Y]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {β α ρ μ₁ μ₂ : ℝ} {p₀ : X × Y} {k : ℕ}
    (hn : ¬IsSrplStop G H (srplIter G H β α ρ μ₁ μ₂ p₀ k).1 (srplIter G H β α ρ μ₁ μ₂ p₀ k).2
      (srplStepSol G H μ₁ μ₂ (srplIter G H β α ρ μ₁ μ₂ p₀ k)).1
      (srplStepSol G H μ₁ μ₂ (srplIter G H β α ρ μ₁ μ₂ p₀ k)).2) :
    let p := srplIter G H β α ρ μ₁ μ₂ p₀ k
    let pTilde := srplStepSol G H μ₁ μ₂ p
    let t := armijoStep G H β α ρ p.1 p.2 (pTilde.1 - p.1) (pTilde.2 - p.2)
    srplIter G H β α ρ μ₁ μ₂ p₀ (k + 1) =
      (p.1 + t • (pTilde.1 - p.1), p.2 + t • (pTilde.2 - p.2)) := by
  rw [srplIter_succ]; dsimp only; split_ifs; rfl
/-- Every constructive trajectory `srplIter` initialized in `spectraplexProd X Y` satisfies
`IsSrplSequence`. -/
theorem isSrplSequence_srplIter [Nontrivial X] [Nontrivial Y]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (β α ρ μ₁ μ₂ : ℝ) {p₀ : X × Y}
    (hp₀ : p₀ ∈ spectraplexProd X Y) :
    IsSrplSequence G H β α ρ μ₁ μ₂ (srplIter G H β α ρ μ₁ μ₂ p₀)
      (fun k ↦ srplStepSol G H μ₁ μ₂ (srplIter G H β α ρ μ₁ μ₂ p₀ k)) :=
  ⟨hp₀, fun _ ↦ isSubprobSolution_srplStepSol G H μ₁ μ₂ _,
    fun _ ↦ ⟨srplIter_succ_of_stop, srplIter_succ_of_not_stop⟩⟩
/-- **Feasibility invariance of Algorithm 1**: under `0 < β ≤ 1` and `0 < ρ < 1`, every iterate
`xy k` of an `IsSrplSequence` remains in `spectraplexProd X Y`. -/
theorem IsSrplSequence.mem_spectraplexProd {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {β α ρ μ₁ μ₂ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {xy xyTilde : ℕ → X × Y} (hseq : IsSrplSequence G H β α ρ μ₁ μ₂ xy xyTilde) (k : ℕ) :
    xy k ∈ spectraplexProd X Y := by
  induction k with
  | zero => exact hseq.1
  | succ k ih =>
    by_cases hstop : IsSrplStop G H (xy k).1 (xy k).2 (xyTilde k).1 (xyTilde k).2
    · rwa [(hseq.2.2 k).1 hstop]
    · rw [(hseq.2.2 k).2 hstop, mem_spectraplexProd_iff]
      set t := armijoStep G H β α ρ (xy k).1 (xy k).2
        ((xyTilde k).1 - (xy k).1) ((xyTilde k).2 - (xy k).2)
      obtain ⟨ht₀, ht₁⟩ := armijoStep_mem_Ioc (G := G) (H := H) (α := α) hβ₀ hβ₁ hρ₀ hρ₁
        (xy k).1 (xy k).2 ((xyTilde k).1 - (xy k).1) ((xyTilde k).2 - (xy k).2)
      rw [show (xy k).1 + t • ((xyTilde k).1 - (xy k).1) =
          (1 - t) • (xy k).1 + t • (xyTilde k).1 by module,
        show (xy k).2 + t • ((xyTilde k).2 - (xy k).2) =
          (1 - t) • (xy k).2 + t • (xyTilde k).2 by module]
      exact ⟨convex_spectraplex ih.1 (isSubprobXSolution_iff.mp (hseq.2.1 k).1).1
          (sub_nonneg.mpr ht₁) ht₀.le (sub_add_cancel 1 t),
        convex_spectraplex ih.2 (isSubprobYSolution_iff.mp (hseq.2.1 k).2).1
          (sub_nonneg.mpr ht₁) ht₀.le (sub_add_cancel 1 t)⟩
end SrplSequences

/-! ### 3. Global Subsequential Convergence (`Theorem 4`, ) -/

section GlobalConvergence
variable {X Y V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] in
private lemma neg_one_le_fracObj (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    -1 ≤ fracObj G H x y := by
  rw [fracObj_apply]
  rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg (G x)) (norm_nonneg (H y))) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · rw [le_div_iff₀ hpos, neg_one_mul]
    exact neg_le_of_abs_le (abs_real_inner_le_norm (G x) (H y))
private lemma isSrplStop_of_isMaxfracStationary
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) {xk xTilde : X} {yk yTilde : Y}
    (hxy : (xk, yk) ∈ spectraplexProd X Y) (hxT : IsSubprobXSolution G H μ₁ xk yk xTilde)
    (hyT : IsSubprobYSolution G H μ₂ xk yk yTilde) (hstat : IsMaxfracStationary G H xk yk) :
    IsSrplStop G H xk yk xTilde yTilde := by
  obtain ⟨hxk_sol, hyk_sol⟩ :=
    (isMaxfracStationary_iff_isSubprobSolution hG hH hμ₁ hμ₂ hxy).mp hstat
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hμ₁ with rfl | hμ₁_pos
    · have h1 : subprobObjX G H 0 xk yk xTilde ≤ subprobObjX G H 0 xk yk xk :=
        (isSubprobXSolution_iff.mp hxT).2 hxy.1
      have h2 : subprobObjX G H 0 xk yk xk ≤ subprobObjX G H 0 xk yk xTilde :=
        (isSubprobXSolution_iff.mp hxk_sol).2 (isSubprobXSolution_iff.mp hxT).1
      simp only [subprobObjX_def, zero_div, zero_mul, add_zero] at h1 h2
      rw [linModelX_sub]; linarith
    · rw [unique_isSubprobXSolution hμ₁_pos hxT hxk_sol, sub_self, linModelX_def, map_zero,
        inner_zero_left]
  · rcases eq_or_lt_of_le hμ₂ with rfl | hμ₂_pos
    · have h1 : subprobObjY G H 0 xk yk yTilde ≤ subprobObjY G H 0 xk yk yk :=
        (isSubprobYSolution_iff.mp hyT).2 hxy.2
      have h2 : subprobObjY G H 0 xk yk yk ≤ subprobObjY G H 0 xk yk yTilde :=
        (isSubprobYSolution_iff.mp hyk_sol).2 (isSubprobYSolution_iff.mp hyT).1
      simp only [subprobObjY_def, zero_div, zero_mul, add_zero] at h1 h2
      rw [linModelY_sub]; linarith
    · rw [unique_isSubprobYSolution hμ₂_pos hyT hyk_sol, sub_self, linModelY_def, map_zero,
        inner_zero_left]
omit [FiniteDimensional ℝ V] in
private lemma tendsto_fracObj_seq {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {u : ℕ → X} {v : ℕ → Y}
    {xBar : X} {yBar : Y} (hu : Tendsto u atTop (𝓝 xBar)) (hv : Tendsto v atTop (𝓝 yBar))
    (hGx : G xBar ≠ 0) (hHy : H yBar ≠ 0) :
    Tendsto (fun n ↦ fracObj G H (u n) (v n)) atTop (𝓝 (fracObj G H xBar yBar)) := by
  have hGu := (G.continuous_of_finiteDimensional.tendsto xBar).comp hu
  have hHv := (H.continuous_of_finiteDimensional.tendsto yBar).comp hv
  exact (hGu.inner hHv).div (hGu.norm.mul hHv.norm)
    (mul_ne_zero (norm_ne_zero_iff.mpr hGx) (norm_ne_zero_iff.mpr hHy))
omit [FiniteDimensional ℝ V] in
private lemma tendsto_linModelX_seq {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {u w : ℕ → X} {v : ℕ → Y}
    {xBar z : X} {yBar : Y} (hu : Tendsto u atTop (𝓝 xBar)) (hv : Tendsto v atTop (𝓝 yBar))
    (hw : Tendsto w atTop (𝓝 z)) (hGx : G xBar ≠ 0) (hHy : H yBar ≠ 0) :
    Tendsto (fun n ↦ linModelX G H (u n) (v n) (w n)) atTop (𝓝 (linModelX G H xBar yBar z)) := by
  simp_rw [linModelX_def]
  have hGu := (G.continuous_of_finiteDimensional.tendsto xBar).comp hu
  have hHv := (H.continuous_of_finiteDimensional.tendsto yBar).comp hv
  exact ((G.continuous_of_finiteDimensional.tendsto z).comp hw).inner (hHv.sub
    ((((tendsto_fracObj_seq hu hv hGx hHy).mul
      (hGu.norm.inv₀ (norm_ne_zero_iff.mpr hGx))).mul hHv.norm).smul hGu))
omit [FiniteDimensional ℝ V] in
private lemma tendsto_linModelY_seq {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {u : ℕ → X} {v w : ℕ → Y}
    {xBar : X} {yBar z : Y} (hu : Tendsto u atTop (𝓝 xBar)) (hv : Tendsto v atTop (𝓝 yBar))
    (hw : Tendsto w atTop (𝓝 z)) (hGx : G xBar ≠ 0) (hHy : H yBar ≠ 0) :
    Tendsto (fun n ↦ linModelY G H (u n) (v n) (w n)) atTop (𝓝 (linModelY G H xBar yBar z)) := by
  simp_rw [linModelY_def]
  have hGu := (G.continuous_of_finiteDimensional.tendsto xBar).comp hu
  have hHv := (H.continuous_of_finiteDimensional.tendsto yBar).comp hv
  exact ((H.continuous_of_finiteDimensional.tendsto z).comp hw).inner (hGu.sub
    ((((tendsto_fracObj_seq hu hv hGx hHy).mul hGu.norm).mul
      (hHv.norm.inv₀ (norm_ne_zero_iff.mpr hHy))).smul hHv))
omit [FiniteDimensional ℝ V] in
private lemma tendsto_armijoSlope_seq {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {u w₁ : ℕ → X} {v w₂ : ℕ → Y}
    {xBar z₁ : X} {yBar z₂ : Y} (hu : Tendsto u atTop (𝓝 xBar)) (hv : Tendsto v atTop (𝓝 yBar))
    (hw₁ : Tendsto w₁ atTop (𝓝 z₁)) (hw₂ : Tendsto w₂ atTop (𝓝 z₂))
    (hGx : G xBar ≠ 0) (hHy : H yBar ≠ 0) :
    Tendsto (fun n ↦ (linModelX G H (u n) (v n) (w₁ n) + linModelY G H (u n) (v n) (w₂ n)) /
        (‖G (u n)‖ * ‖H (v n)‖)) atTop
      (𝓝 ((linModelX G H xBar yBar z₁ + linModelY G H xBar yBar z₂) / (‖G xBar‖ * ‖H yBar‖))) := by
  have hGu := (G.continuous_of_finiteDimensional.tendsto xBar).comp hu
  have hHv := (H.continuous_of_finiteDimensional.tendsto yBar).comp hv
  exact ((tendsto_linModelX_seq hu hv hw₁ hGx hHy).add
    (tendsto_linModelY_seq hu hv hw₂ hGx hHy)).div (hGu.norm.mul hHv.norm)
    (mul_ne_zero (norm_ne_zero_iff.mpr hGx) (norm_ne_zero_iff.mpr hHy))
/-- **Global subsequential convergence (`Theorem 4`, , lines 988–1018)**: under
`0 < β ≤ 1`, `0 < α < 1`, `0 < ρ < 1`, and `0 ≤ μ₁, μ₂`, every accumulation point `(xBar, yBar)`
of any sequence generated by Algorithm 1 (`IsSrplSequence`) is a stationary point of
`\eqref{maxfrac}`. -/
theorem isMaxfracStationary_of_mapClusterPt
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {β α ρ μ₁ μ₂ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {xy xyTilde : ℕ → X × Y} (hseq : IsSrplSequence G H β α ρ μ₁ μ₂ xy xyTilde)
    {xBar : X} {yBar : Y} (hacc : MapClusterPt (xBar, yBar) atTop xy) :
    IsMaxfracStationary G H xBar yBar := by
  classical
  have hxy_mem : ∀ k, xy k ∈ spectraplexProd X Y := hseq.mem_spectraplexProd hβ₀ hβ₁ hρ₀ hρ₁
  have hxyT_mem : ∀ k, xyTilde k ∈ spectraplexProd X Y := fun k ↦
    ⟨(isSubprobXSolution_iff.mp (hseq.2.1 k).1).1, (isSubprobYSolution_iff.mp (hseq.2.1 k).2).1⟩
  obtain ⟨τ₁, hτ₁, hxy_τ₁⟩ := hacc.tendsto_subseq
  have hxBar_mem : (xBar, yBar) ∈ spectraplexProd X Y :=
    isClosed_spectraplexProd.mem_of_tendsto hxy_τ₁ (Eventually.of_forall fun n ↦ hxy_mem (τ₁ n))
  by_cases hfin : ∃ k₀, IsSrplStop G H (xy k₀).1 (xy k₀).2 (xyTilde k₀).1 (xyTilde k₀).2
  · obtain ⟨k₀, hk₀⟩ := hfin
    have hstat₀ := isMaxfracStationary_of_isSrplStop hG hH hμ₁ hμ₂ (hxy_mem k₀)
      (hseq.2.1 k₀).1 (hseq.2.1 k₀).2 hk₀
    have hconst : ∀ m : ℕ, xy (k₀ + m) = xy k₀ := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        have hstop_m := isSrplStop_of_isMaxfracStationary hG hH
          hμ₁ hμ₂ (hxy_mem (k₀ + m)) (hseq.2.1 (k₀ + m)).1 (hseq.2.1 (k₀ + m)).2
          (show IsMaxfracStationary G H (xy (k₀ + m)).1 (xy (k₀ + m)).2 from ih ▸ hstat₀)
        rw [Nat.add_succ, ((hseq.2.2 (k₀ + m)).1 hstop_m).trans ih]
    have hev : (xy ∘ τ₁) =ᶠ[atTop] fun _ ↦ xy k₀ := by
      filter_upwards [Filter.eventually_ge_atTop k₀] with n hn
      simpa only [Function.comp_apply, Nat.add_sub_of_le (hn.trans (hτ₁.id_le n))] using
        hconst (τ₁ n - k₀)
    simpa only [← tendsto_nhds_unique hxy_τ₁ (tendsto_const_nhds.congr' hev.symm)] using hstat₀
  · push Not at hfin
    let d₁ := fun k ↦ (xyTilde k).1 - (xy k).1; let d₂ := fun k ↦ (xyTilde k).2 - (xy k).2
    let s : ℕ → ℝ := fun k ↦
      (linModelX G H (xy k).1 (xy k).2 (d₁ k) + linModelY G H (xy k).1 (xy k).2 (d₂ k)) /
        (‖G (xy k).1‖ * ‖H (xy k).2‖)
    let t : ℕ → ℝ := fun k ↦ armijoStep G H β α ρ (xy k).1 (xy k).2 (d₁ k) (d₂ k)
    let φ : ℕ → ℝ := fun k ↦ fracObj G H (xy k).1 (xy k).2
    have hdecr : ∀ k, φ (k + 1) ≤ φ k + α * (t k * s k) ∧ 0 < t k ∧ s k < 0 := fun k ↦ by
      have hex := exists_isArmijoStep hG hH hβ₀ hα₁ hρ₀ hρ₁ hμ₁ hμ₂ (hxy_mem k)
        (hseq.2.1 k).1 (hseq.2.1 k).2 (hfin k)
      have harm := isArmijoStep_iff.mp (isArmijoStep_armijoStep hex)
      have hxy_succ := (hseq.2.2 k).2 (hfin k)
      have ht_pos := (armijoStep_mem_Ioc (G := G) (H := H) (α := α) hβ₀ hβ₁ hρ₀ hρ₁
        (xy k).1 (xy k).2 (d₁ k) (d₂ k)).1
      have hden_pos : 0 < ‖G (xy k).1‖ * ‖H (xy k).2‖ :=
        mul_pos (norm_pos_iff.mpr (map_ne_zero_of_mem_spectraplex hG (hxy_mem k).1))
          (norm_pos_iff.mpr (map_ne_zero_of_mem_spectraplex hH (hxy_mem k).2))
      exact ⟨by dsimp only [φ]; rw [hxy_succ, ← mul_assoc]; exact harm, ht_pos,
        div_neg_of_neg_of_pos (linModel_sum_neg_of_not_stop hμ₁ hμ₂ (hxy_mem k)
          (hseq.2.1 k).1 (hseq.2.1 k).2 (hfin k)) hden_pos⟩
    have hanti : Antitone φ := antitone_nat_of_succ_le fun k ↦ by
      obtain ⟨h1, ht_k, hs_k⟩ := hdecr k; nlinarith [mul_neg_of_pos_of_neg ht_k hs_k]
    have hbdd : BddBelow (Set.range φ) :=
      ⟨-1, by rintro _ ⟨k, rfl⟩; exact neg_one_le_fracObj _ _ _ _⟩
    have hφ_lim : Tendsto φ atTop (𝓝 (⨅ k, φ k)) := tendsto_atTop_ciInf hanti hbdd
    have hφ_diff : Tendsto (fun k ↦ φ k - φ (k + 1)) atTop (𝓝 0) := by
      simpa only [sub_self, Pi.sub_apply] using
        hφ_lim.sub ((tendsto_add_atTop_iff_nat 1).mpr hφ_lim)
    have h_ats : Tendsto (fun k ↦ (-α) * (t k * s k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ_diff
        (fun k ↦ by obtain ⟨_, ht_k, hs_k⟩ := hdecr k; nlinarith [mul_neg_of_pos_of_neg ht_k hs_k])
        (fun k ↦ by obtain ⟨h1, _, _⟩ := hdecr k; linarith)
    have hts : Tendsto (fun k ↦ t k * s k) atTop (𝓝 0) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hα₀.ne'), one_mul, mul_zero]
        using h_ats.const_mul (-α)⁻¹
    obtain ⟨⟨xTilde, yTilde⟩, hxyT_bar, τ₂, hτ₂, hxyT_τ₂⟩ :=
      isCompact_spectraplexProd.tendsto_subseq (fun n ↦ hxyT_mem (τ₁ n))
    let ψ : ℕ → ℕ := τ₁ ∘ τ₂; have hψ : StrictMono ψ := hτ₁.comp hτ₂
    have hu : Tendsto (fun n ↦ (xy (ψ n)).1) atTop (𝓝 xBar) :=
      (continuous_fst.tendsto _).comp (hxy_τ₁.comp hτ₂.tendsto_atTop)
    have hv : Tendsto (fun n ↦ (xy (ψ n)).2) atTop (𝓝 yBar) :=
      (continuous_snd.tendsto _).comp (hxy_τ₁.comp hτ₂.tendsto_atTop)
    have huT : Tendsto (fun n ↦ (xyTilde (ψ n)).1) atTop (𝓝 xTilde) :=
      (continuous_fst.tendsto _).comp hxyT_τ₂
    have hvT : Tendsto (fun n ↦ (xyTilde (ψ n)).2) atTop (𝓝 yTilde) :=
      (continuous_snd.tendsto _).comp hxyT_τ₂
    have hGxBar : G xBar ≠ 0 := map_ne_zero_of_mem_spectraplex hG hxBar_mem.1
    have hHyBar : H yBar ≠ 0 := map_ne_zero_of_mem_spectraplex hH hxBar_mem.2
    have hxT_sol : IsSubprobXSolution G H μ₁ xBar yBar xTilde := by
      refine isSubprobXSolution_iff.mpr ⟨hxyT_bar.1, fun x hx ↦ ?_⟩
      have hLHS : Tendsto (fun n ↦ subprobObjX G H μ₁ (xy (ψ n)).1 (xy (ψ n)).2
          (xyTilde (ψ n)).1) atTop (𝓝 (subprobObjX G H μ₁ xBar yBar xTilde)) := by
        simpa only [subprobObjX_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply] using
          (tendsto_linModelX_seq hu hv huT hGxBar hHyBar).add
            (tendsto_const_nhds.mul (((huT.sub hu).norm).pow 2))
      have hRHS : Tendsto (fun n ↦ subprobObjX G H μ₁ (xy (ψ n)).1 (xy (ψ n)).2 x) atTop
          (𝓝 (subprobObjX G H μ₁ xBar yBar x)) := by
        simpa only [subprobObjX_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply] using
          (tendsto_linModelX_seq hu hv tendsto_const_nhds hGxBar hHyBar).add
            (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hu).norm).pow 2))
      exact le_of_tendsto_of_tendsto hLHS hRHS
        (Eventually.of_forall fun n ↦ (isSubprobXSolution_iff.mp (hseq.2.1 (ψ n)).1).2 hx)
    have hyT_sol : IsSubprobYSolution G H μ₂ xBar yBar yTilde := by
      refine isSubprobYSolution_iff.mpr ⟨hxyT_bar.2, fun y hy ↦ ?_⟩
      have hLHS : Tendsto (fun n ↦ subprobObjY G H μ₂ (xy (ψ n)).1 (xy (ψ n)).2
          (xyTilde (ψ n)).2) atTop (𝓝 (subprobObjY G H μ₂ xBar yBar yTilde)) := by
        simpa only [subprobObjY_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply] using
          (tendsto_linModelY_seq hu hv hvT hGxBar hHyBar).add
            (tendsto_const_nhds.mul (((hvT.sub hv).norm).pow 2))
      have hRHS : Tendsto (fun n ↦ subprobObjY G H μ₂ (xy (ψ n)).1 (xy (ψ n)).2 y) atTop
          (𝓝 (subprobObjY G H μ₂ xBar yBar y)) := by
        simpa only [subprobObjY_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply] using
          (tendsto_linModelY_seq hu hv tendsto_const_nhds hGxBar hHyBar).add
            (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hv).norm).pow 2))
      exact le_of_tendsto_of_tendsto hLHS hRHS
        (Eventually.of_forall fun n ↦ (isSubprobYSolution_iff.mp (hseq.2.1 (ψ n)).2).2 hy)
    set sBar := (linModelX G H xBar yBar (xTilde - xBar) +
      linModelY G H xBar yBar (yTilde - yBar)) / (‖G xBar‖ * ‖H yBar‖)
    have hdenBar_pos : 0 < ‖G xBar‖ * ‖H yBar‖ :=
      mul_pos (norm_pos_iff.mpr hGxBar) (norm_pos_iff.mpr hHyBar)
    have hs_sub : Tendsto (fun n ↦ s (ψ n)) atTop (𝓝 sBar) :=
      tendsto_armijoSlope_seq hu hv (huT.sub hu) (hvT.sub hv) hGxBar hHyBar
    have hstop_bar : IsSrplStop G H xBar yBar xTilde yTilde := by
      by_contra hnot_bar
      have hsBar_neg : sBar < 0 := div_neg_of_neg_of_pos
        (linModel_sum_neg_of_not_stop hμ₁ hμ₂ hxBar_mem hxT_sol hyT_sol hnot_bar) hdenBar_pos
      have hts_sub : Tendsto (fun n ↦ t (ψ n) * s (ψ n)) atTop (𝓝 0) := hts.comp hψ.tendsto_atTop
      have ht_sub : Tendsto (fun n ↦ t (ψ n)) atTop (𝓝 0) := by
        have hdiv : Tendsto (fun n ↦ (t (ψ n) * s (ψ n)) / s (ψ n)) atTop (𝓝 (0 / sBar)) :=
          hts_sub.div hs_sub hsBar_neg.ne
        rw [zero_div] at hdiv; refine hdiv.congr' ?_
        filter_upwards [hs_sub.eventually_ne hsBar_neg.ne] with n hsn
        exact mul_div_cancel_right₀ (t (ψ n)) hsn
      let ℓ : ℕ → ℕ := fun n ↦
        armijoExp G H β α ρ (xy (ψ n)).1 (xy (ψ n)).2 (d₁ (ψ n)) (d₂ (ψ n))
      let t' : ℕ → ℝ := fun n ↦ t (ψ n) / ρ
      have ht'_pos : ∀ n, 0 < t' n := fun n ↦ div_pos (hdecr (ψ n)).2.1 hρ₀
      have ht'_zero : Tendsto t' atTop (𝓝 0) := by simpa only [zero_div] using ht_sub.div_const ρ
      let gSlope : ℕ → ℝ → ℝ := fun n θ ↦
        (linModelX G H ((xy (ψ n)).1 + θ • d₁ (ψ n)) ((xy (ψ n)).2 + θ • d₂ (ψ n)) (d₁ (ψ n)) +
          linModelY G H ((xy (ψ n)).1 + θ • d₁ (ψ n)) ((xy (ψ n)).2 + θ • d₂ (ψ n)) (d₂ (ψ n))) /
          (‖G ((xy (ψ n)).1 + θ • d₁ (ψ n))‖ * ‖H ((xy (ψ n)).2 + θ • d₂ (ψ n))‖)
      let θseq : ℕ → ℝ := fun n ↦
        if h : ∃ θ ∈ Set.Ioo 0 (t' n), α * s (ψ n) < gSlope n θ then Classical.choose h else 0
      have hθ_bdd : ∀ n, 0 ≤ θseq n ∧ θseq n ≤ t' n := fun n ↦ by
        dsimp only [θseq]; split_ifs with h
        · exact ⟨(Classical.choose_spec h).1.1.le, (Classical.choose_spec h).1.2.le⟩
        · exact ⟨le_rfl, (ht'_pos n).le⟩
      have hθ_zero : Tendsto θseq atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'_zero
          (fun n ↦ (hθ_bdd n).1) (fun n ↦ (hθ_bdd n).2)
      have hev_mvt : ∀ᶠ n in atTop, α * s (ψ n) < gSlope n (θseq n) := by
        filter_upwards [ht_sub.eventually (Iio_mem_nhds hβ₀),
          ht'_zero.eventually (Iio_mem_nhds zero_lt_one)] with n htn_lt ht'n_lt
        have hℓ_pos : 1 ≤ ℓ n := by
          by_contra h0; have hℓ0 : ℓ n = 0 := by omega
          have hteq : t (ψ n) = β := by
            change armijoStep G H β α ρ _ _ _ _ = β
            rw [armijoStep_def, show armijoExp G H β α ρ _ _ _ _ = 0 from hℓ0, pow_zero, mul_one]
          exact lt_irrefl β (hteq ▸ htn_lt)
        have ht'_eq : t' n = β * ρ ^ (ℓ n - 1) := by
          dsimp only [t', t]; rw [armijoStep_def]
          change (β * ρ ^ ℓ n) / ρ = β * ρ ^ (ℓ n - 1)
          conv_lhs => rw [← Nat.sub_add_cancel hℓ_pos, pow_succ, ← mul_assoc]
          exact mul_div_cancel_right₀ _ hρ₀.ne'
        have hnot_arm : ¬IsArmijoStep G H α (xy (ψ n)).1 (xy (ψ n)).2
            (d₁ (ψ n)) (d₂ (ψ n)) (t' n) := by
          rw [ht'_eq]; exact not_isArmijoStep_of_lt_armijoExp (Nat.sub_lt hℓ_pos zero_lt_one)
        rw [isArmijoStep_iff, not_le] at hnot_arm
        have hseg : ∀ θ ∈ Set.Icc 0 (t' n),
            HasDerivAt (fun τ : ℝ ↦ fracObj G H ((xy (ψ n)).1 + τ • d₁ (ψ n))
                ((xy (ψ n)).2 + τ • d₂ (ψ n))) (gSlope n θ) θ := fun θ hθ ↦ by
          have hθ₁ : θ ≤ 1 := hθ.2.trans ht'n_lt.le
          have hx_θ : (xy (ψ n)).1 + θ • d₁ (ψ n) ∈ spectraplex X := by
            rw [show (xy (ψ n)).1 + θ • d₁ (ψ n) =
              (1 - θ) • (xy (ψ n)).1 + θ • (xyTilde (ψ n)).1 by dsimp only [d₁]; module]
            exact convex_spectraplex (hxy_mem (ψ n)).1 (hxyT_mem (ψ n)).1
              (sub_nonneg.mpr hθ₁) hθ.1 (sub_add_cancel 1 θ)
          have hy_θ : (xy (ψ n)).2 + θ • d₂ (ψ n) ∈ spectraplex Y := by
            rw [show (xy (ψ n)).2 + θ • d₂ (ψ n) =
              (1 - θ) • (xy (ψ n)).2 + θ • (xyTilde (ψ n)).2 by dsimp only [d₂]; module]
            exact convex_spectraplex (hxy_mem (ψ n)).2 (hxyT_mem (ψ n)).2
              (sub_nonneg.mpr hθ₁) hθ.1 (sub_add_cancel 1 θ)
          exact hasDerivAt_fracObj_line G H (xy (ψ n)).1 (d₁ (ψ n)) (xy (ψ n)).2 (d₂ (ψ n))
            (map_ne_zero_of_mem_spectraplex hG hx_θ) (map_ne_zero_of_mem_spectraplex hH hy_θ)
        have hcont_seg : ContinuousOn (fun τ : ℝ ↦ fracObj G H ((xy (ψ n)).1 + τ • d₁ (ψ n))
            ((xy (ψ n)).2 + τ • d₂ (ψ n))) (Set.Icc 0 (t' n)) :=
          fun θ hθ ↦ (hseg θ hθ).continuousAt.continuousWithinAt
        obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := exists_hasDerivAt_eq_slope
          (fun τ : ℝ ↦ fracObj G H ((xy (ψ n)).1 + τ • d₁ (ψ n)) ((xy (ψ n)).2 + τ • d₂ (ψ n)))
          (gSlope n) (ht'_pos n) hcont_seg (fun θ hθ ↦ hseg θ (Set.Ioo_subset_Icc_self hθ))
        have hgt : α * s (ψ n) < gSlope n θ₀ := by
          rw [hθ₀_eq, zero_smul, add_zero, zero_smul, add_zero, sub_zero, lt_div_iff₀ (ht'_pos n)]
          linarith
        have hex_θ : ∃ θ ∈ Set.Ioo 0 (t' n), α * s (ψ n) < gSlope n θ := ⟨θ₀, hθ₀_mem, hgt⟩
        dsimp only [θseq]; split_ifs; exact (Classical.choose_spec hex_θ).2
      have hu_θ : Tendsto (fun n ↦ (xy (ψ n)).1 + θseq n • d₁ (ψ n)) atTop (𝓝 xBar) := by
        simpa only [zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] using
          hu.add (hθ_zero.smul (huT.sub hu))
      have hv_θ : Tendsto (fun n ↦ (xy (ψ n)).2 + θseq n • d₂ (ψ n)) atTop (𝓝 yBar) := by
        simpa only [zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] using
          hv.add (hθ_zero.smul (hvT.sub hv))
      have hg_lim : Tendsto (fun n ↦ gSlope n (θseq n)) atTop (𝓝 sBar) :=
        tendsto_armijoSlope_seq hu_θ hv_θ (huT.sub hu) (hvT.sub hv) hGxBar hHyBar
      have hle_bar : α * sBar ≤ sBar :=
        le_of_tendsto_of_tendsto (hs_sub.const_mul α) hg_lim (hev_mvt.mono fun _ h ↦ h.le)
      nlinarith
    exact isMaxfracStationary_of_isSrplStop hG hH hμ₁ hμ₂ hxBar_mem hxT_sol hyT_sol hstop_bar
/-- **Existence of stationary accumulation points (`Theorem 4` & `Proposition 1`)**: every
`IsSrplSequence` under `0 < β ≤ 1`, `0 < α < 1`, `0 < ρ < 1`, and `0 ≤ μ₁, μ₂` admits at least
one accumulation point `(xBar, yBar)`, and `(xBar, yBar)` is stationary for `\eqref{maxfrac}`. -/
theorem exists_mapClusterPt_isMaxfracStationary
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {β α ρ μ₁ μ₂ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hα₀ : 0 < α) (hα₁ : α < 1) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) {xy xyTilde : ℕ → X × Y}
    (hseq : IsSrplSequence G H β α ρ μ₁ μ₂ xy xyTilde) :
    ∃ xBar : X, ∃ yBar : Y, MapClusterPt (xBar, yBar) atTop xy ∧
      IsMaxfracStationary G H xBar yBar := by
  obtain ⟨⟨xBar, yBar⟩, _, φ, hφ, hlim⟩ :=
    isCompact_spectraplexProd.tendsto_subseq (hseq.mem_spectraplexProd hβ₀ hβ₁ hρ₀ hρ₁)
  have hacc : MapClusterPt (xBar, yBar) atTop xy :=
    Filter.NeBot.mono Filter.map_neBot (le_inf hlim (Filter.map_mono hφ.tendsto_atTop))
  exact ⟨xBar, yBar, hacc, isMaxfracStationary_of_mapClusterPt hG hH hβ₀ hβ₁ hα₀ hα₁ hρ₀ hρ₁
    hμ₁ hμ₂ hseq hacc⟩
/-- **Asymptotic critical-pair computation (lines 1020–1023, `Theorem 4` + `Corollary 3`)**: every
accumulation point `(xBar, yBar)` of an `IsSrplSequence` is stationary for `BCP_{δ̄}` at
`δ̄ = fracObj G H xBar yBar` and induces a critical pair
`(‖G xBar‖⁻¹ • G xBar, ‖H yBar‖⁻¹ • H yBar)` of `(P, Q)`. -/
theorem isCriticalPair_of_mapClusterPt
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {β α ρ μ₁ μ₂ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hα₀ : 0 < α) (hα₁ : α < 1) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) {xy xyTilde : ℕ → X × Y}
    (hseq : IsSrplSequence G H β α ρ μ₁ μ₂ xy xyTilde) {xBar : X} {yBar : Y}
    (hacc : MapClusterPt (xBar, yBar) atTop xy) :
    IsBcpStationary G H (fracObj G H xBar yBar) xBar yBar ∧
      IsCriticalPair P Q (‖G xBar‖⁻¹ • G xBar) (‖H yBar‖⁻¹ • H yBar) := by
  have hbcp := (isBcpStationary_iff_isMaxfracStationary hG hH).mpr
    (isMaxfracStationary_of_mapClusterPt hG hH hβ₀ hβ₁ hα₀ hα₁ hρ₀ hρ₁ hμ₁ hμ₂ hseq hacc)
  exact ⟨hbcp, hbcp.isCriticalPair hG hH⟩
end GlobalConvergence

/-! ### 4. Source-Errata Counterexamples and Section 6.1 Polyhedral Witness -/

section ErrataAndWitnesses
private lemma diagTwo_linGrads {x y : CommJordan.DiagJordan 2}
    (hx : ‖(CommJordan.DiagJordan.toLpLinearIsometryEquiv 2).toLinearMap x‖ ≠ 0)
    (hy : ‖(CommJordan.DiagJordan.toLpLinearIsometryEquiv 2).toLinearMap y‖ = 1) :
    let G := (CommJordan.DiagJordan.toLpLinearIsometryEquiv 2).toLinearMap
    linGradX G G x y = ⟨y.toLp - (⟪G x, G y⟫_ℝ / ‖G x‖ ^ 2) • x.toLp⟩ ∧
      linGradY G G x y = ⟨x.toLp - ⟪G x, G y⟫_ℝ • y.toLp⟩ := by
  intro G; have hx' : ‖G x‖ ≠ 0 := hx
  have hadj : ∀ v : EuclideanSpace ℝ (Fin 2), G.adjoint v = ⟨v⟩ :=
    fun v ↦ ext_inner_left ℝ fun _ ↦ by rw [LinearMap.adjoint_inner_right]; rfl
  exact ⟨by rw [linGradX_def, hadj]; congr 3; rw [fracObj_apply, hy]; field_simp [hx'],
    by rw [linGradY_def, hadj]; congr 3; rw [fracObj_apply, hy]; field_simp [hx']⟩
/-- **Counterexample for `β > 1` in Algorithm 1 Step 0 & Theorem 4 (`README.md#formalization-notes`,
lines 844, 988)**:
on `P = Q = ℝ²_+` with `β = 2 > 0`, `α = 1 / 4`, `ρ = 1 / 2`, `μ₁ = μ₂ = 1 / 10`, and feasible
non-stationary initial point `(x₀, y₀) = ((1/2, 1/2), (1, 0))`, Step 3 at `k = 0` accepts `ℓ₀ = 0`
(`t₀ = 2`) and steps to `x₁ = (-1/2, 3/2) ∉ K_X`; at `k = 1`, `L_1^1(d_1^1) = 3 / 10 > 0`, no
`ℓ : ℕ` satisfies the Armijo condition, and totalized `srplIter` oscillates in a 2-cycle with
non-stationary cluster point `(x₀, y₀)`. -/
theorem errata_beta_gt_one_counterexample :
    let G := (CommJordan.DiagJordan.toLpLinearIsometryEquiv 2).toLinearMap
    let x₀ : CommJordan.DiagJordan 2 := ⟨!₂[(1 / 2 : ℝ), 1 / 2]⟩
    let y₀ : CommJordan.DiagJordan 2 := ⟨!₂[(1 : ℝ), 0]⟩
    let xTilde₀ : CommJordan.DiagJordan 2 := ⟨!₂[(0 : ℝ), 1]⟩
    let x₁ : CommJordan.DiagJordan 2 := ⟨!₂[(-1 / 2 : ℝ), 3 / 2]⟩
    let β : ℝ := 2; let α : ℝ := 1 / 4; let ρ : ℝ := 1 / 2
    let μ₁ : ℝ := 1 / 10; let μ₂ : ℝ := 1 / 10
    IsLiscRep G (ProperCone.nonnegOrthant (Fin 2)) ∧
      (x₀, y₀) ∈ spectraplexProd (CommJordan.DiagJordan 2) (CommJordan.DiagJordan 2) ∧
      (0 < β ∧ 0 < α ∧ α < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < μ₁ ∧ 0 < μ₂) ∧
      ¬IsMaxfracStationary G G x₀ y₀ ∧
      ((∀ x, IsSubprobXSolution G G μ₁ x₀ y₀ x ↔ x = xTilde₀) ∧
        (∀ y, IsSubprobYSolution G G μ₂ x₀ y₀ y ↔ y = y₀) ∧
        ¬IsSrplStop G G x₀ y₀ xTilde₀ y₀ ∧
        armijoExp G G β α ρ x₀ y₀ (xTilde₀ - x₀) (y₀ - y₀) = 0 ∧
        armijoStep G G β α ρ x₀ y₀ (xTilde₀ - x₀) (y₀ - y₀) = 2 ∧
        srplIter G G β α ρ μ₁ μ₂ (x₀, y₀) 1 = (x₁, y₀) ∧
        x₁ ∉ symmetricCone (CommJordan.DiagJordan 2)) ∧
      ((∀ x, IsSubprobXSolution G G μ₁ x₁ y₀ x ↔ x = xTilde₀) ∧
        (∀ y, IsSubprobYSolution G G μ₂ x₁ y₀ y ↔ y = y₀) ∧
        linModelX G G x₁ y₀ (xTilde₀ - x₁) = 3 / 10 ∧
        ¬IsSrplStop G G x₁ y₀ xTilde₀ y₀ ∧
        (¬∃ ℓ : ℕ, IsArmijoStep G G α x₁ y₀ (xTilde₀ - x₁) (y₀ - y₀) (β * ρ ^ ℓ)) ∧
        MapClusterPt (x₀, y₀) atTop (srplIter G G β α ρ μ₁ μ₂ (x₀, y₀))) := by
  intro G x₀ y₀ xTilde₀ x₁ β α ρ μ₁ μ₂
  classical
  have hG : ∀ z : CommJordan.DiagJordan 2, G z = z.toLp := fun _ ↦ rfl
  have hLisc := isLiscRep_nonnegOrthant 2
  have hx₀_mem : x₀ ∈ spectraplex (CommJordan.DiagJordan 2) :=
    mem_spectraplex_diagJordan_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [x₀],
      by norm_num [Fin.sum_univ_two, x₀]⟩
  have hy₀_mem : y₀ ∈ spectraplex (CommJordan.DiagJordan 2) :=
    mem_spectraplex_diagJordan_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [y₀],
      by norm_num [Fin.sum_univ_two, y₀]⟩
  have hy₀_norm : ‖G y₀‖ = 1 := by
    rw [hG, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_two, y₀]
  have hx₀_sq : ‖G x₀‖ ^ 2 = 1 / 2 := by
    rw [hG, EuclideanSpace.real_norm_sq_eq]; norm_num [Fin.sum_univ_two, x₀]
  have hx₀_pos : 0 < ‖G x₀‖ := norm_pos_iff.mpr (map_ne_zero_of_mem_spectraplex hLisc hx₀_mem)
  have hx₁_sq : ‖G x₁‖ ^ 2 = 5 / 2 := by
    rw [hG, EuclideanSpace.real_norm_sq_eq]; norm_num [Fin.sum_univ_two, x₁]
  have hx₁_pos : 0 < ‖G x₁‖ := by nlinarith [norm_nonneg (G x₁)]
  have hip₀ : ⟪G x₀, G y₀⟫_ℝ = 1 / 2 := by simp [hG, PiLp.inner_apply, Fin.sum_univ_two, x₀, y₀]
  have hip₁ : ⟪G x₁, G y₀⟫_ℝ = -1 / 2 := by simp [hG, PiLp.inner_apply, Fin.sum_univ_two, x₁, y₀]
  obtain ⟨hgx₀_raw, hgy₀_raw⟩ := diagTwo_linGrads hx₀_pos.ne' hy₀_norm
  have hgx₀ : linGradX G G x₀ y₀ = ⟨!₂[(1 / 2 : ℝ), -1 / 2]⟩ := by
    rw [hgx₀_raw, hip₀, hx₀_sq]
    exact CommJordan.DiagJordan.ext (by ext i; fin_cases i <;> norm_num [x₀, y₀])
  have hgy₀ : linGradY G G x₀ y₀ = ⟨!₂[(0 : ℝ), 1 / 2]⟩ := by
    rw [hgy₀_raw, hip₀]
    exact CommJordan.DiagJordan.ext (by ext i; fin_cases i <;> norm_num [x₀, y₀])
  obtain ⟨hgx₁_raw, hgy₁_raw⟩ := diagTwo_linGrads hx₁_pos.ne' hy₀_norm
  have hgx₁ : linGradX G G x₁ y₀ = ⟨!₂[(9 / 10 : ℝ), 3 / 10]⟩ := by
    rw [hgx₁_raw, hip₁, hx₁_sq]
    exact CommJordan.DiagJordan.ext (by ext i; fin_cases i <;> norm_num [x₁, y₀])
  have hgy₁ : linGradY G G x₁ y₀ = ⟨!₂[(0 : ℝ), 3 / 2]⟩ := by
    rw [hgy₁_raw, hip₁]
    exact CommJordan.DiagJordan.ext (by ext i; fin_cases i <;> norm_num [x₁, y₀])
  have hxT₀_iff : ∀ x, IsSubprobXSolution G G μ₁ x₀ y₀ x ↔ x = xTilde₀ := fun x ↦ by
    rw [isSubprobXSolution_diagJordan_iff (by norm_num), ← eq_projSpectraplexDiag_of_eq_max
      (x := xTilde₀) (μ := -9 / 2)
      (fun i ↦ by rw [hgx₀]; fin_cases i <;> norm_num [xTilde₀, x₀, μ₁])
      (by norm_num [Fin.sum_univ_two, xTilde₀])]
  have hyT₀_iff : ∀ y, IsSubprobYSolution G G μ₂ x₀ y₀ y ↔ y = y₀ := fun y ↦ by
    rw [isSubprobYSolution_diagJordan_iff (by norm_num), ← eq_projSpectraplexDiag_of_eq_max
      (x := y₀) (μ := 0) (fun i ↦ by rw [hgy₀]; fin_cases i <;> norm_num [y₀, μ₂])
      (by norm_num [Fin.sum_univ_two, y₀])]
  have hnstat₀ : ¬IsMaxfracStationary G G x₀ y₀ := by
    rw [isMaxfracStationary_iff_isSubprobSolution hLisc hLisc (by norm_num : 0 ≤ μ₁)
      (by norm_num : 0 ≤ μ₂) ⟨hx₀_mem, hy₀_mem⟩, hxT₀_iff]
    rintro ⟨heq, _⟩; have h0 := congrArg (fun z ↦ z.toLp 0) heq; norm_num [x₀, xTilde₀] at h0
  have hL1_0 : linModelX G G x₀ y₀ (xTilde₀ - x₀) = -1 / 2 := by
    rw [linModelX_eq_inner_linGradX, hgx₀]; change ⟪(xTilde₀ - x₀).toLp, _⟫_ℝ = _
    simp [PiLp.inner_apply, Fin.sum_univ_two, xTilde₀, x₀]; norm_num
  have hnstop₀ : ¬IsSrplStop G G x₀ y₀ xTilde₀ y₀ := by rw [isSrplStop_iff, hL1_0]; norm_num
  have hx₀_step : x₀ + (2 : ℝ) • (xTilde₀ - x₀) = x₁ :=
    CommJordan.DiagJordan.ext (by ext i; fin_cases i <;> norm_num [x₀, xTilde₀, x₁])
  have harm₀ : IsArmijoStep G G α x₀ y₀ (xTilde₀ - x₀) (y₀ - y₀) (β * ρ ^ 0) := by
    rw [isArmijoStep_iff, show β * ρ ^ 0 = (2 : ℝ) by norm_num [β, ρ], hx₀_step, sub_self,
      smul_zero, add_zero, hL1_0, linModelY_def, map_zero, inner_zero_left, fracObj_apply,
      fracObj_apply, hip₁, hip₀, hy₀_norm, mul_one, mul_one,
      show (1 / 2 : ℝ) / ‖G x₀‖ + α * 2 * ((-1 / 2 + 0) / ‖G x₀‖) = (1 / 4) / ‖G x₀‖ by
        dsimp [α]; ring]
    linarith [div_neg_of_neg_of_pos (by norm_num : (-1 / 2 : ℝ) < 0) hx₁_pos,
      div_pos (by norm_num : (0 : ℝ) < 1 / 4) hx₀_pos]
  have hexp₀ : armijoExp G G β α ρ x₀ y₀ (xTilde₀ - x₀) (y₀ - y₀) = 0 := by
    rw [armijoExp_def]; exact Nat.eq_zero_of_le_zero (Nat.sInf_le harm₀)
  have hstep_val₀ : armijoStep G G β α ρ x₀ y₀ (xTilde₀ - x₀) (y₀ - y₀) = 2 := by
    rw [armijoStep_def, hexp₀]; norm_num [β]
  have hx₁_nmem : x₁ ∉ symmetricCone (CommJordan.DiagJordan 2) := by
    rw [mem_symmetricCone_diagJordan_iff]; intro h; have h0 := h 0; norm_num [x₁] at h0
  have hxT₁_iff : ∀ x, IsSubprobXSolution G G μ₁ x₁ y₀ x ↔ x = xTilde₀ := fun x ↦ by
    rw [isSubprobXSolution_diagJordan_iff (by norm_num), ← eq_projSpectraplexDiag_of_eq_max
      (x := xTilde₀) (μ := 5 / 2)
      (fun i ↦ by rw [hgx₁]; fin_cases i <;> norm_num [xTilde₀, x₁, μ₁])
      (by norm_num [Fin.sum_univ_two, xTilde₀])]
  have hyT₁_iff : ∀ y, IsSubprobYSolution G G μ₂ x₁ y₀ y ↔ y = y₀ := fun y ↦ by
    rw [isSubprobYSolution_diagJordan_iff (by norm_num), ← eq_projSpectraplexDiag_of_eq_max
      (x := y₀) (μ := 0) (fun i ↦ by rw [hgy₁]; fin_cases i <;> norm_num [y₀, μ₂])
      (by norm_num [Fin.sum_univ_two, y₀])]
  have hL1_1 : linModelX G G x₁ y₀ (xTilde₀ - x₁) = 3 / 10 := by
    rw [linModelX_eq_inner_linGradX, hgx₁]; change ⟪(xTilde₀ - x₁).toLp, _⟫_ℝ = _
    simp [PiLp.inner_apply, Fin.sum_univ_two, xTilde₀, x₁]; norm_num
  have hnstop₁ : ¬IsSrplStop G G x₁ y₀ xTilde₀ y₀ := by rw [isSrplStop_iff, hL1_1]; norm_num
  have hno_arm₁ : ¬∃ ℓ : ℕ, IsArmijoStep G G α x₁ y₀ (xTilde₀ - x₁) (y₀ - y₀) (β * ρ ^ ℓ) := by
    rintro ⟨ℓ, hℓ⟩; set t : ℝ := β * ρ ^ ℓ; let xt := x₁ + t • (xTilde₀ - x₁)
    have ht_pos : 0 < t := mul_pos (by norm_num [β]) (pow_pos (by norm_num [ρ]) ℓ)
    have hxt_ip : ⟪G xt, G y₀⟫_ℝ = (t - 1) / 2 := by
      change ⟪(x₁ + t • (xTilde₀ - x₁)).toLp, y₀.toLp⟫_ℝ = _
      simp [PiLp.inner_apply, Fin.sum_univ_two, x₁, xTilde₀, y₀]; ring
    have hxt_sq : ‖G xt‖ ^ 2 = 5 / 2 - 2 * t + t ^ 2 / 2 := by
      rw [hG, EuclideanSpace.real_norm_sq_eq]
      change ∑ i : Fin 2, (x₁ + t • (xTilde₀ - x₁)).toLp.ofLp i ^ 2 = _
      simp [Fin.sum_univ_two, x₁, xTilde₀]; ring
    have hxt_sq_pos : 0 < ‖G xt‖ ^ 2 := by rw [hxt_sq]; nlinarith [sq_nonneg (t - 2)]
    have hxt_pos : 0 < ‖G xt‖ := by nlinarith [norm_nonneg (G xt)]
    have hℓ' : ((t - 1) / 2) / ‖G xt‖ ≤ (-1 / 2 + 3 * t / 40) / ‖G x₁‖ := by
      change IsArmijoStep G G α x₁ y₀ (xTilde₀ - x₁) (y₀ - y₀) t at hℓ
      rw [isArmijoStep_iff, show x₁ + t • (xTilde₀ - x₁) = xt from rfl, sub_self, smul_zero,
        add_zero, hL1_1, linModelY_def, map_zero, inner_zero_left, fracObj_apply, fracObj_apply,
        hxt_ip, hip₁, hy₀_norm, mul_one, mul_one,
        show (-1 / 2 : ℝ) / ‖G x₁‖ + α * t * ((3 / 10 + 0) / ‖G x₁‖) =
          (-1 / 2 + 3 * t / 40) / ‖G x₁‖ by dsimp [α]; ring] at hℓ; exact hℓ
    rcases ℓ with _ | _ | m
    · rw [show t = 2 by norm_num [t, β, ρ]] at hℓ'
      linarith [div_pos (by norm_num : (0 : ℝ) < (2 - 1) / 2) hxt_pos,
        div_neg_of_neg_of_pos (by norm_num : (-1 / 2 + 3 * (2 : ℝ) / 40) < 0) hx₁_pos]
    · rw [show t = 1 by norm_num [t, β, ρ], show ((1 : ℝ) - 1) / 2 = 0 by norm_num, zero_div] at hℓ'
      linarith [div_neg_of_neg_of_pos (by norm_num : (-1 / 2 + 3 * (1 : ℝ) / 40) < 0) hx₁_pos]
    · have ht_le : t ≤ 1 / 2 := by
        have hm : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc t = (1 / 2 : ℝ) * (1 / 2) ^ m := by dsimp [t, β, ρ]; ring
          _ ≤ 1 / 2 := by linarith
      rw [div_le_div_iff₀ hxt_pos hx₁_pos] at hℓ'
      have hsq_le : ((1 / 2 - 3 * t / 40) * ‖G xt‖) ^ 2 ≤ (((1 - t) / 2) * ‖G x₁‖) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hxt_pos.le) (by linarith) 2
      rw [mul_pow, mul_pow, hxt_sq, hx₁_sq] at hsq_le
      have hpoly : (1 / 2 - 3 * t / 40) ^ 2 * (5 / 2 - 2 * t + t ^ 2 / 2) -
          ((1 - t) / 2) ^ 2 * (5 / 2) =
          t * (9 / 16 - 43 / 128 * t - 39 / 800 * t ^ 2 + 9 / 3200 * t ^ 3) := by ring
      have ht2 : t ^ 2 ≤ 1 / 4 ∧ 0 ≤ t ^ 3 := ⟨by nlinarith, by positivity⟩
      linarith [mul_pos ht_pos
        (by linarith : 0 < 9 / 16 - 43 / 128 * t - 39 / 800 * t ^ 2 + 9 / 3200 * t ^ 3)]
  have hsol₀ : srplStepSol G G μ₁ μ₂ (x₀, y₀) = (xTilde₀, y₀) :=
    Prod.ext ((hxT₀_iff _).mp (isSubprobSolution_srplStepSol G G μ₁ μ₂ (x₀, y₀)).1)
      ((hyT₀_iff _).mp (isSubprobSolution_srplStepSol G G μ₁ μ₂ (x₀, y₀)).2)
  have hsol₁ : srplStepSol G G μ₁ μ₂ (x₁, y₀) = (xTilde₀, y₀) :=
    Prod.ext ((hxT₁_iff _).mp (isSubprobSolution_srplStepSol G G μ₁ μ₂ (x₁, y₀)).1)
      ((hyT₁_iff _).mp (isSubprobSolution_srplStepSol G G μ₁ μ₂ (x₁, y₀)).2)
  have hnext₀ : ∀ k, srplIter G G β α ρ μ₁ μ₂ (x₀, y₀) k = (x₀, y₀) →
      srplIter G G β α ρ μ₁ μ₂ (x₀, y₀) (k + 1) = (x₁, y₀) := fun k hk ↦ by
    have hstep := srplIter_succ_of_not_stop (G := G) (H := G) (β := β) (α := α) (ρ := ρ)
      (μ₁ := μ₁) (μ₂ := μ₂) (p₀ := (x₀, y₀)) (k := k) (by rw [hk, hsol₀]; exact hnstop₀)
    dsimp only at hstep
    rw [hk, hsol₀, hstep_val₀, hx₀_step, sub_self, smul_zero, add_zero] at hstep; exact hstep
  have hnext₁ : ∀ k, srplIter G G β α ρ μ₁ μ₂ (x₀, y₀) k = (x₁, y₀) →
      srplIter G G β α ρ μ₁ μ₂ (x₀, y₀) (k + 1) = (x₀, y₀) := fun k hk ↦ by
    have hexp₁ : armijoExp G G β α ρ x₁ y₀ (xTilde₀ - x₁) (y₀ - y₀) = 0 := by
      rw [armijoExp_def, show {ℓ : ℕ | IsArmijoStep G G α x₁ y₀ (xTilde₀ - x₁) (y₀ - y₀)
        (β * ρ ^ ℓ)} = ∅ from Set.eq_empty_of_forall_notMem fun ℓ hℓ ↦ hno_arm₁ ⟨ℓ, hℓ⟩,
        Nat.sInf_empty]
    have hstep_val₁ : armijoStep G G β α ρ x₁ y₀ (xTilde₀ - x₁) (y₀ - y₀) = 2 := by
      rw [armijoStep_def, hexp₁]; norm_num [β]
    have hx₁_step : x₁ + (2 : ℝ) • (xTilde₀ - x₁) = x₀ :=
      CommJordan.DiagJordan.ext (by ext i; fin_cases i <;> norm_num [x₀, xTilde₀, x₁])
    have hstep := srplIter_succ_of_not_stop (G := G) (H := G) (β := β) (α := α) (ρ := ρ)
      (μ₁ := μ₁) (μ₂ := μ₂) (p₀ := (x₀, y₀)) (k := k) (by rw [hk, hsol₁]; exact hnstop₁)
    dsimp only at hstep
    rw [hk, hsol₁, hstep_val₁, hx₁_step, sub_self, smul_zero, add_zero] at hstep; exact hstep
  have heven : ∀ m, srplIter G G β α ρ μ₁ μ₂ (x₀, y₀) (2 * m) = (x₀, y₀) := fun m ↦ by
    induction m with | zero => rfl | succ m ih => exact hnext₁ (2 * m + 1) (hnext₀ (2 * m) ih)
  have hacc : MapClusterPt (x₀, y₀) atTop (srplIter G G β α ρ μ₁ μ₂ (x₀, y₀)) := by
    have hφ : StrictMono (fun m : ℕ ↦ 2 * m) := fun _ _ h ↦ by dsimp only; omega
    have hlim : Tendsto (srplIter G G β α ρ μ₁ μ₂ (x₀, y₀) ∘ fun m ↦ 2 * m) atTop (𝓝 (x₀, y₀)) :=
      tendsto_const_nhds.congr fun m ↦ (heven m).symm
    exact Filter.NeBot.mono Filter.map_neBot (le_inf hlim (Filter.map_mono hφ.tendsto_atTop))
  exact ⟨hLisc, ⟨hx₀_mem, hy₀_mem⟩, by norm_num [β, α, ρ, μ₁, μ₂], hnstat₀,
    ⟨hxT₀_iff, hyT₀_iff, hnstop₀, hexp₀, hstep_val₀, hnext₀ 0 rfl, hx₁_nmem⟩,
    ⟨hxT₁_iff, hyT₁_iff, hL1_1, hnstop₁, hno_arm₁, hacc⟩⟩
/-- **Counterexample & sharp repair for Section 6.3 row index (`README.md#formalization-notes`, line
1272)**: on
`nonnegSymmMap 3` (`n = 3`), the basis images `H(e₁) = E_{1,1}` and `H(e₃) = E_{2,2}` correspond to
`(i₁, j₁) = (1, 1)` and `(i₃, j₃) = (2, 2)`, whereas the printed formula `2 * k - j_k * (j_k - 1)/2`
yields `2 > j₁` at `k = 1` (violating `i_k ≤ j_k`) and `5 > 3` at `k = 3` (exceeding matrix order
`n = 3`); the repaired formula `symmTriIdxEquiv_one_based` gives `1 ≤ i_k ≤ j_k ≤ n` for all `n, k`.
-/
theorem errata_row_index_formula_counterexample :
    nonnegSymmMap 3 (CommJordan.DiagJordan.basisIdem 0) = Matrix.SymmFrobenius.symmSingle 0 0 ∧
      nonnegSymmMap 3 (CommJordan.DiagJordan.basisIdem 2) = Matrix.SymmFrobenius.symmSingle 1 1 ∧
      ((symmTriIdxEquiv 3 0).1.1.1 + 1 = 1 ∧ (symmTriIdxEquiv 3 0).1.2.1 + 1 = 1) ∧
      ((symmTriIdxEquiv 3 2).1.1.1 + 1 = 2 ∧ (symmTriIdxEquiv 3 2).1.2.1 + 1 = 2) ∧
      (let k := 1; let j := 1
        (1 ≤ j ∧ j ≤ 3 ∧ k ≤ j * (j + 1) / 2 ∧ ∀ ℓ, 1 ≤ ℓ → k ≤ ℓ * (ℓ + 1) / 2 → j ≤ ℓ) ∧
          2 * k - j * (j - 1) / 2 = 2 ∧ j < 2 * k - j * (j - 1) / 2) ∧
      (let k := 3; let j := 2
        (1 ≤ j ∧ j ≤ 3 ∧ k ≤ j * (j + 1) / 2 ∧ ∀ ℓ, 1 ≤ ℓ → k ≤ ℓ * (ℓ + 1) / 2 → j ≤ ℓ) ∧
          2 * k - j * (j - 1) / 2 = 5 ∧ 3 < 2 * k - j * (j - 1) / 2) ∧
      ∀ (n : ℕ) (k : Fin (n * (n + 1) / 2)),
        let u := symmTriIdxEquiv n k
        let k₁ := k.1 + 1; let i₁ := u.1.1.1 + 1; let j₁ := u.1.2.1 + 1
        i₁ = k₁ - j₁ * (j₁ - 1) / 2 ∧
          (∀ ℓ, 1 ≤ ℓ → k₁ ≤ ℓ * (ℓ + 1) / 2 → j₁ ≤ ℓ) ∧
          1 ≤ i₁ ∧ i₁ ≤ j₁ ∧ j₁ ≤ n := by
  have h0 : symmTriIdxEquiv 3 0 = ⟨(0, 0), by decide⟩ := by
    have h1 := symmTriIdxEquiv_one_based (n := 3) (0 : Fin 6)
    have hj_val : (symmTriIdxEquiv 3 0).1.2.1 = 0 := by
      have hj := (symmTriIdxEquiv 3 0).1.2.2
      rcases (by omega : (symmTriIdxEquiv 3 0).1.2.1 = 0 ∨ (symmTriIdxEquiv 3 0).1.2.1 = 1 ∨
          (symmTriIdxEquiv 3 0).1.2.1 = 2) with h | h | h <;> simp [h] at h1; exact h
    have hi_val : (symmTriIdxEquiv 3 0).1.1.1 = 0 := by simp [hj_val] at h1; omega
    exact Subtype.ext (Prod.ext (Fin.ext hi_val) (Fin.ext hj_val))
  have h2 : symmTriIdxEquiv 3 2 = ⟨(1, 1), by decide⟩ := by
    have h1 := symmTriIdxEquiv_one_based (n := 3) (2 : Fin 6)
    have hj := (symmTriIdxEquiv 3 2).1.2.2
    have hj_val : (symmTriIdxEquiv 3 2).1.2.1 = 1 := by
      rcases (by omega : (symmTriIdxEquiv 3 2).1.2.1 = 0 ∨ (symmTriIdxEquiv 3 2).1.2.1 = 1 ∨
          (symmTriIdxEquiv 3 2).1.2.1 = 2) with h | h | h <;> simp [h] at h1; exact h
    have hi_val : (symmTriIdxEquiv 3 2).1.1.1 = 1 := by simp [hj_val] at h1; omega
    exact Subtype.ext (Prod.ext (Fin.ext hi_val) (Fin.ext hj_val))
  have hmap0 : nonnegSymmMap 3 (CommJordan.DiagJordan.basisIdem 0) =
      Matrix.SymmFrobenius.symmSingle 0 0 := by
    refine Matrix.SymmFrobenius.toMatrix_injective <| Matrix.ext fun a b ↦ ?_
    rw [(nonnegSymmMap_and_adjoint_three (CommJordan.DiagJordan.basisIdem 0) 0).1,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    fin_cases a <;> fin_cases b <;> simp [CommJordan.DiagJordan.basisIdem_apply]
  have hmap2 : nonnegSymmMap 3 (CommJordan.DiagJordan.basisIdem 2) =
      Matrix.SymmFrobenius.symmSingle 1 1 := by
    refine Matrix.SymmFrobenius.toMatrix_injective <| Matrix.ext fun a b ↦ ?_
    rw [(nonnegSymmMap_and_adjoint_three (CommJordan.DiagJordan.basisIdem 2) 0).1,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    fin_cases a <;> fin_cases b <;> simp [CommJordan.DiagJordan.basisIdem_apply]
  refine ⟨hmap0, hmap2, by simp [h0], by simp [h2],
    ⟨⟨by omega, by omega, by omega, fun _ h1 _ ↦ h1⟩, by omega, by omega⟩,
    ⟨⟨by omega, by omega, by omega, fun ℓ _ _ ↦ by
      by_contra hlt; have hℓ1 : ℓ = 1 := by omega
      subst hℓ1; omega⟩, by omega, by omega⟩, fun n k ↦ ?_⟩
  obtain ⟨hi_eq, hj_lt, _⟩ := symmTriIdxEquiv_one_based k
  have hle_ij := (symmTriIdxEquiv n k).2; have hj_lt_n := (symmTriIdxEquiv n k).1.2.2
  refine ⟨hi_eq, fun ℓ _ hkℓ ↦ ?_, by omega, by omega, by omega⟩
  by_contra hlt
  have hdiv := Nat.div_le_div_right (c := 2) (Nat.mul_le_mul
    (by omega : ℓ ≤ (symmTriIdxEquiv n k).1.2.1)
    (by omega : ℓ + 1 ≤ (symmTriIdxEquiv n k).1.2.1 + 1))
  rw [Nat.add_sub_cancel, mul_comm ((symmTriIdxEquiv n k).1.2.1 + 1)] at hj_lt; omega
/-- **End-to-end Section 6.1 polyhedral convergence witness (`n = 5`, `μ₁ = 0.01`, `μ₂ = 2.6`)**:
instantiates `srplIter` on `P = ProperCone.nonnegOrthant (Fin 5)` and `Q = schurCone 5` from the
uniform simplex point `(x₀, y₀)`, proving feasibility of all iterates, existence of a stationary
accumulation point, and stationarity / critical-pair induction at every accumulation point. -/
theorem nonnegOrthant_schurCone_srpl_convergence_witness :
    let G := (CommJordan.DiagJordan.toLpLinearIsometryEquiv 5).toLinearMap
    let H := schurMap 5
    let x₀ : CommJordan.DiagJordan 5 := ⟨WithLp.toLp 2 fun _ ↦ (1 / 5 : ℝ)⟩
    let y₀ : CommJordan.DiagJordan 4 := ⟨WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ)⟩
    let xy := srplIter G H 1 (1 / 2) (1 / 2) (1 / 100) (26 / 10) (x₀, y₀)
    IsLiscRep G (ProperCone.nonnegOrthant (Fin 5)) ∧ IsLiscRep H (schurCone 5) ∧
      (∀ k, xy k ∈ spectraplexProd (CommJordan.DiagJordan 5) (CommJordan.DiagJordan 4)) ∧
      (∃ xBar yBar, MapClusterPt (xBar, yBar) atTop xy ∧ IsMaxfracStationary G H xBar yBar) ∧
      ∀ xBar yBar, MapClusterPt (xBar, yBar) atTop xy →
        IsMaxfracStationary G H xBar yBar ∧
          IsBcpStationary G H (fracObj G H xBar yBar) xBar yBar ∧
          IsCriticalPair (ProperCone.nonnegOrthant (Fin 5)) (schurCone 5)
            (‖G xBar‖⁻¹ • G xBar) (‖H yBar‖⁻¹ • H yBar) := by
  intro G H x₀ y₀ xy; have hG := isLiscRep_nonnegOrthant 5; have hH := isLiscRep_schurCone 5
  have hx₀ : x₀ ∈ spectraplex (CommJordan.DiagJordan 5) :=
    mem_spectraplex_diagJordan_iff.mpr ⟨fun _ ↦ by norm_num [x₀], by norm_num [x₀]⟩
  have hy₀ : y₀ ∈ spectraplex (CommJordan.DiagJordan 4) :=
    mem_spectraplex_diagJordan_iff.mpr ⟨fun _ ↦ by norm_num [y₀], by norm_num [y₀]⟩
  have hseq :=
    isSrplSequence_srplIter G H 1 (1 / 2) (1 / 2) (1 / 100) (26 / 10) (p₀ := (x₀, y₀)) ⟨hx₀, hy₀⟩
  refine ⟨hG, hH, hseq.mem_spectraplexProd zero_lt_one le_rfl (by norm_num) (by norm_num),
    exists_mapClusterPt_isMaxfracStationary hG hH zero_lt_one le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hseq, fun xBar yBar hacc ↦
      ⟨isMaxfracStationary_of_mapClusterPt hG hH zero_lt_one le_rfl (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hseq hacc,
      isCriticalPair_of_mapClusterPt hG hH zero_lt_one le_rfl (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hseq hacc⟩⟩
end ErrataAndWitnesses
end Papers.arxiv_2310_00081
