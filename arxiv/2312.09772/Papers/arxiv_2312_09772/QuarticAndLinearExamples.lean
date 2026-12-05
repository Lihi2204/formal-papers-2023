module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf, Jan Nordström, "The
   crucial role of Lagrange multipliers in a space-time symmetry preserving discretization
   scheme for IVPs", arXiv:2312.09772, https://arxiv.org/abs/2312.09772v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf and Jan Nordström,
"The crucial role of Lagrange multipliers in a space-time symmetry preserving discretization
scheme for IVPs", arXiv:2312.09772 (v1), https://arxiv.org/abs/2312.09772v1.
Original paper copyright (c) 2023 Alexander Rothkopf and Jan Nordström, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2312_09772/README.md.
-/

public import Papers.arxiv_2312_09772.DiscreteNoetherConservation

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Concrete `SBP21` / `SBP42` Instantiations and Quartic / Linear Potential Examples

This module formalizes Section 3.1 and the concrete operator specializations of Alexander Rothkopf
and Jan Nordström, *"The crucial role of Lagrange multipliers in a space-time symmetry preserving
discretization scheme for IVPs"* (`arXiv:2312.09772v1`, lines 287–339):

1. **General-potential `SBP21` ($N \ge 2$) and `SBP42` ($N \ge 8$) physical critical-point
   theorems**: `sbp21_physical_critical_conservation_and_residuals` and
   `sbp42_physical_critical_conservation_and_residuals`.
2. **Quartic potential model $V(x) = \kappa x^4$** (,
   , , lines 289–337):
   - `quarticPotential` ($V(x) = \kappa x^4$),
   - `quarticDiscreteIvpAction` ($\mathds{E}_{\mathrm{IVP}}^{\mathrm{qrt}}$),
   - `quarticDiscreteNoetherCharge` ($\mathbf{Q}_t = (D\mathbf{t})\circ(1 + 2\kappa\mathbf{x}^4)
     + \lambda_2\mathfrak{d}_1 + \lambda_6\mathfrak{d}_{N_\gamma}$),
   - `quarticDiscreteNoetherDeviation` ($\Delta\mathbf{E} = \mathbf{Q}_t - \dot t_i(1 + 2\kappa
     x_i^4)\mathbf{1}$),
   - `quarticDiscreteTemporalGeodesicResidual` ($\Delta\mathbf{G}^t = D((1 + 2\kappa\mathbf{x}^4)
     \circ D\mathbf{t}) + \lambda_6 D\mathfrak{d}_{N_\gamma}$),
   - `quarticDiscreteSpatialGeodesicResidual` ($\Delta\mathbf{G}^x = D(D\mathbf{x}) +
     (4\kappa\mathbf{x}^3)\circ(D\mathbf{t})^2 - \lambda_8 D\mathfrak{d}_{N_\gamma}$),
   - exact conservation and residual localization on `SBP21` and `SBP42`, including the paper's
     benchmark configuration $N_\gamma = 32$, $[\gamma_i, \gamma_f] = [0, 1]$, $t_i = 0$, $x_i = 1$,
     $\dot t_i = 1$, $\dot x_i = 1/10$ with continuum charge $1 + 2\kappa$.
3. **Linear potential model $V(x) = \alpha x$** (lines 289 and 338): `linearPotential` and exact
   discrete Noether charge conservation at $1 + 2\alpha x_i$ on `SBP21` and `SBP42` (including
   $\alpha = 1/4$).

## Main declarations

* `Papers.arxiv_2312_09772.sbp21_physical_critical_conservation_and_residuals`,
  `Papers.arxiv_2312_09772.sbp42_physical_critical_conservation_and_residuals`.
* `Papers.arxiv_2312_09772.quarticPotential`,
  `Papers.arxiv_2312_09772.quarticDiscreteIvpAction`,
  `Papers.arxiv_2312_09772.quarticDiscreteNoetherCharge`,
  `Papers.arxiv_2312_09772.quarticDiscreteNoetherDeviation`,
  `Papers.arxiv_2312_09772.quarticDiscreteTemporalGeodesicResidual`,
  `Papers.arxiv_2312_09772.quarticDiscreteSpatialGeodesicResidual`,
  `Papers.arxiv_2312_09772.quartic_sbp21_benchmark_conservation`,
  `Papers.arxiv_2312_09772.quartic_sbp42_benchmark_conservation`.
* `Papers.arxiv_2312_09772.linearPotential`,
  `Papers.arxiv_2312_09772.linear_sbp21_noether_conservation`,
  `Papers.arxiv_2312_09772.linear_sbp42_noether_conservation`.

## Source correspondence

* `main.tex` (`arXiv:2312.09772v1`):
  - Section 3.1,  (lines 289–308): `quarticPotential`,
    `quarticDiscreteIvpAction`, `quarticDiscreteNoetherCharge`, `quarticDiscreteNoetherDeviation`,
    `quartic_sbp21_benchmark_conservation`, `quartic_sbp42_benchmark_conservation`.
  - Section 3.1,  and  (lines 324–337):
    `quarticDiscreteTemporalGeodesicResidual`, `quarticDiscreteSpatialGeodesicResidual`,
    `sbp21_physical_critical_conservation_and_residuals`,
    `sbp42_physical_critical_conservation_and_residuals`.
  - Section 3.1, linear potential remark (lines 289 and 338): `linearPotential`,
    `linear_sbp21_noether_conservation`, `linear_sbp42_noether_conservation`.

## Formalization Notes

None beyond the general spatial boundary-residual characterization in
`Papers.arxiv_2312_09772.DiscreteNoetherConservation`.
-/

@[expose] public section

namespace Papers.arxiv_2312_09772

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### General-potential `SBP21` and `SBP42` instantiations -/

section ConcreteOperators

/-- **Concrete `SBP21` physical critical-point theorem ($N \ge 2$).** On `uniformGrid N γi γf` with
$\gamma_i < \gamma_f$ and classical second-order `(sbp21Weights N γi γf, sbp21Diff N γi γf)` (red
circles in Figure 1 of the paper), every physical critical point for a differentiable potential $V$
satisfies vanishing initial multipliers, exact Noether charge conservation $\Delta\mathbf{E} = 0$,
exact modified temporal geodesic equation $\Delta\mathbf{G}^t = 0$, and vanishing spatial residual
$\Delta\mathbf{G}^x_k = 0$ for all $k < N - 1$. -/
theorem sbp21_physical_critical_conservation_and_residuals {N : ℕ} [NeZero N]
    {γi γf : ℝ} (hN : 2 ≤ N) (hγ : γi < γf)
    {c m : ℝ} {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    {ti tDoti xi xDoti : ℝ} {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hcrit : IsDiscreteIvpCriticalPoint c m V (sbp21Weights N γi γf) (sbp21Diff N γi γf)
      ti tDoti xi xDoti t x t x lam) :
    (lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0) ∧
      lam 4 = -continuumNoetherCharge c m V tDoti xi ∧
      discreteNoetherDeviation c m V (sbp21Weights N γi γf) (sbp21Diff N γi γf)
        tDoti xi t x lam = 0 ∧
      discreteTemporalGeodesicResidual c m V (sbp21Weights N γi γf) (sbp21Diff N γi γf)
        t x lam = 0 ∧
      ∀ k : Fin N, k.1 < N - 1 →
        discreteSpatialGeodesicResidual m V (sbp21Weights N γi γf) (sbp21Diff N γi γf)
          t x lam k = 0 := by
  have hG := isClosedGrid_uniformGrid hN hγ
  have hF := isFSBPOperator_sbp21 hN hγ
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun s : ℝ ↦ s} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hid : (fun s : ℝ ↦ s) ∈ Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun s : ℝ ↦ s} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hker := fun u hu ↦ (sbp21Diff_mulVec_eq_zero_iff hN hγ u).mp hu
  exact ⟨initial_multipliers_eq_zero_of_physical_critical hG hF h1 hid hV hcrit,
    lam_four_eq_neg_continuumNoetherCharge_of_physical_critical hG hF h1 hid hV hcrit,
    discreteNoetherDeviation_eq_zero_of_physical_critical hG hF h1 hid hker hV hcrit,
    discreteTemporalGeodesicResidual_eq_zero_of_physical_critical hG hF h1 hid hV hcrit,
    fun _ hk ↦ discreteSpatialGeodesicResidual_apply_eq_zero_of_lt hG hF h1 hid hV hcrit hk⟩

/-- **Concrete `SBP42` physical critical-point theorem ($N \ge 8$).** On `uniformGrid N γi γf` with
$\gamma_i < \gamma_f$ and Strand's fourth-order `(sbp42Weights N γi γf, sbp42Diff N γi γf)` (blue
crosses in Figure 1 of the paper), every physical critical point for a differentiable potential $V$
satisfies vanishing initial multipliers, exact Noether charge conservation $\Delta\mathbf{E} = 0$,
exact modified temporal geodesic equation $\Delta\mathbf{G}^t = 0$, and vanishing spatial residual
$\Delta\mathbf{G}^x_k = 0$ for all $k < N - 1$. -/
theorem sbp42_physical_critical_conservation_and_residuals {N : ℕ} [NeZero N]
    {γi γf : ℝ} (hN : 8 ≤ N) (hγ : γi < γf)
    {c m : ℝ} {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    {ti tDoti xi xDoti : ℝ} {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hcrit : IsDiscreteIvpCriticalPoint c m V (sbp42Weights N γi γf) (sbp42Diff N γi γf)
      ti tDoti xi xDoti t x t x lam) :
    (lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0) ∧
      lam 4 = -continuumNoetherCharge c m V tDoti xi ∧
      discreteNoetherDeviation c m V (sbp42Weights N γi γf) (sbp42Diff N γi γf)
        tDoti xi t x lam = 0 ∧
      discreteTemporalGeodesicResidual c m V (sbp42Weights N γi γf) (sbp42Diff N γi γf)
        t x lam = 0 ∧
      ∀ k : Fin N, k.1 < N - 1 →
        discreteSpatialGeodesicResidual m V (sbp42Weights N γi γf) (sbp42Diff N γi γf)
          t x lam k = 0 := by
  have hG := isClosedGrid_uniformGrid (N := N) (by omega) hγ
  have hF := isFSBPOperator_sbp42 hN hγ
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈
      Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun s : ℝ ↦ s, fun s : ℝ ↦ s ^ 2} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hid : (fun s : ℝ ↦ s) ∈
      Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun s : ℝ ↦ s, fun s : ℝ ↦ s ^ 2} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hker := fun u hu ↦ (sbp42Diff_mulVec_eq_zero_iff hN hγ u).mp hu
  exact ⟨initial_multipliers_eq_zero_of_physical_critical hG hF h1 hid hV hcrit,
    lam_four_eq_neg_continuumNoetherCharge_of_physical_critical hG hF h1 hid hV hcrit,
    discreteNoetherDeviation_eq_zero_of_physical_critical hG hF h1 hid hker hV hcrit,
    discreteTemporalGeodesicResidual_eq_zero_of_physical_critical hG hF h1 hid hV hcrit,
    fun _ hk ↦ discreteSpatialGeodesicResidual_apply_eq_zero_of_lt hG hF h1 hid hV hcrit hk⟩

end ConcreteOperators

/-! ### Section 3.1: Quartic potential $V(x) = \kappa x^4$ and linear potential $V(x) = \alpha x$ -/

section QuarticAndLinearPotentials

/-- The quartic scalar potential $V(x) = \kappa x^4$ studied in Section 3.1 (line 289). -/
def quarticPotential (κ x : ℝ) : ℝ := κ * x ^ 4

/-- Definitional formula for `quarticPotential`. -/
theorem quarticPotential_def (κ x : ℝ) : quarticPotential κ x = κ * x ^ 4 := rfl

theorem differentiable_quarticPotential (κ : ℝ) : Differentiable ℝ (quarticPotential κ) := by
  rw [show quarticPotential κ = fun x ↦ κ * x ^ 4 by ext x; rfl]
  exact (differentiable_id.pow 4).const_mul κ

@[simp]
theorem deriv_quarticPotential (κ x : ℝ) : deriv (quarticPotential κ) x = 4 * κ * x ^ 3 := by
  have hd : HasDerivAt (fun y : ℝ ↦ κ * y ^ 4) (4 * κ * x ^ 3) x := by
    refine ((hasDerivAt_pow 4 x).const_mul κ).congr_deriv ?_
    push_cast; ring
  exact hd.deriv

/-- The quartic discrete IVP action $\mathds{E}_{\mathrm{IVP}}^{\mathrm{qrt}}$
(, lines 290–296) with $c = 1$ and $m = 1$. -/
noncomputable def quarticDiscreteIvpAction {N : ℕ} [NeZero N] (κ : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : Fin N → ℝ) (lam : Fin 8 → ℝ) : ℝ :=
  discreteIvpAction 1 1 (quarticPotential κ) p D ti tDoti xi xDoti t1 x1 t2 x2 lam

/-- The quartic discrete Noether charge $\mathbf{Q}_t = (D\mathbf{t})\circ(1 + 2\kappa\mathbf{x}^4)
+ \lambda_2\mathfrak{d}_1 + \lambda_6\mathfrak{d}_{N_\gamma}$ (line 302). -/
noncomputable def quarticDiscreteNoetherCharge {N : ℕ} [NeZero N] (κ : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) : Fin N → ℝ :=
  discreteNoetherCharge 1 1 (quarticPotential κ) p D t x lam

/-- Nodewise formula for `quarticDiscreteNoetherCharge` matching line 302. -/
theorem quarticDiscreteNoetherCharge_apply {N : ℕ} [NeZero N] (κ : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) (k : Fin N) :
    quarticDiscreteNoetherCharge κ p D t x lam k =
      (D *ᵥ t) k * (1 + 2 * κ * x k ^ 4) +
        lam 1 * discreteDirac p 0 k + lam 5 * discreteDirac p (lastGridIdx N) k := by
  change discreteNoetherCharge 1 1 (quarticPotential κ) p D t x lam k = _
  rw [discreteNoetherCharge_apply, effectiveMetricG00_def, quarticPotential_def]
  ring

/-- The quartic discrete Noether charge deviation $\Delta\mathbf{E}$ (line 306). -/
noncomputable def quarticDiscreteNoetherDeviation {N : ℕ} [NeZero N] (κ : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (tDoti xi : ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) : Fin N → ℝ :=
  discreteNoetherDeviation 1 1 (quarticPotential κ) p D tDoti xi t x lam

/-- Nodewise formula for `quarticDiscreteNoetherDeviation` matching line 306. -/
theorem quarticDiscreteNoetherDeviation_apply {N : ℕ} [NeZero N] (κ : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (tDoti xi : ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) (k : Fin N) :
    quarticDiscreteNoetherDeviation κ p D tDoti xi t x lam k =
      quarticDiscreteNoetherCharge κ p D t x lam k - tDoti * (1 + 2 * κ * xi ^ 4) := by
  change discreteNoetherDeviation 1 1 (quarticPotential κ) p D tDoti xi t x lam k = _
  rw [discreteNoetherDeviation_apply, continuumNoetherCharge_def, effectiveMetricG00_def,
    quarticPotential_def]
  change quarticDiscreteNoetherCharge κ p D t x lam k - (1 ^ 2 + 2 * (κ * xi ^ 4) / 1) * tDoti = _
  ring

/-- The quartic modified discrete temporal geodesic residual $\Delta\mathbf{G}^t$
(, line 326). -/
noncomputable def quarticDiscreteTemporalGeodesicResidual {N : ℕ} [NeZero N] (κ : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) : Fin N → ℝ :=
  discreteTemporalGeodesicResidual 1 1 (quarticPotential κ) p D t x lam

/-- The quartic modified discrete spatial geodesic residual $\Delta\mathbf{G}^x$
(, line 332). -/
noncomputable def quarticDiscreteSpatialGeodesicResidual {N : ℕ} [NeZero N] (κ : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) : Fin N → ℝ :=
  discreteSpatialGeodesicResidual 1 (quarticPotential κ) p D t x lam

/-- **Quartic potential `SBP21` benchmark theorem (Section 3.1, lines 289–337).** On the paper's
32-node uniform mesh on $[0, 1]$ with $t_i = 0$, $x_i = 1$, $\dot t_i = 1$, and $\dot x_i = 1/10$,
every physical critical point of $\mathds{E}_{\mathrm{IVP}}^{\mathrm{qrt}}$ for `SBP21` has
$\lambda_1 = \lambda_2 = \lambda_3 = \lambda_4 = 0$, $\lambda_5 = -(1 + 2\kappa)$, exact Noether
charge conservation $\mathbf{Q}_t[k] = 1 + 2\kappa$ at every node $k$, $\Delta\mathbf{G}^t = 0$,
and $\Delta\mathbf{G}^x_k = 0$ for all $k < 31$. -/
theorem quartic_sbp21_benchmark_conservation (κ : ℝ) {t x : Fin 32 → ℝ} {lam : Fin 8 → ℝ}
    (hcrit : IsDiscreteIvpCriticalPoint 1 1 (quarticPotential κ)
      (sbp21Weights 32 0 1) (sbp21Diff 32 0 1) 0 1 1 (1 / 10 : ℝ) t x t x lam) :
    (lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0) ∧
      lam 4 = -(1 + 2 * κ) ∧
      (∀ k : Fin 32,
        quarticDiscreteNoetherCharge κ (sbp21Weights 32 0 1) (sbp21Diff 32 0 1) t x lam k =
          1 + 2 * κ) ∧
      quarticDiscreteTemporalGeodesicResidual κ (sbp21Weights 32 0 1) (sbp21Diff 32 0 1)
        t x lam = 0 ∧
      ∀ k : Fin 32, k.1 < 31 →
        quarticDiscreteSpatialGeodesicResidual κ (sbp21Weights 32 0 1) (sbp21Diff 32 0 1)
          t x lam k = 0 := by
  obtain ⟨hlams, hlam4, hdev, hgt, hgx⟩ :=
    sbp21_physical_critical_conservation_and_residuals (by omega : 2 ≤ 32) zero_lt_one
      (differentiable_quarticPotential κ) hcrit
  have hQcont : continuumNoetherCharge 1 1 (quarticPotential κ) 1 1 = 1 + 2 * κ := by
    rw [continuumNoetherCharge_def, effectiveMetricG00_def, quarticPotential_def]; ring
  refine ⟨hlams, by rwa [hQcont] at hlam4, fun k ↦ ?_, hgt, fun k hk ↦ hgx k (by omega)⟩
  have hk := congr_fun hdev k
  rw [discreteNoetherDeviation_apply, Pi.zero_apply, sub_eq_zero, hQcont] at hk
  exact hk

/-- **Quartic potential `SBP42` benchmark theorem (Section 3.1, lines 289–337).** On the paper's
32-node uniform mesh on $[0, 1]$ with $t_i = 0$, $x_i = 1$, $\dot t_i = 1$, and $\dot x_i = 1/10$,
every physical critical point of $\mathds{E}_{\mathrm{IVP}}^{\mathrm{qrt}}$ for Strand's
fourth-order operator `SBP42` satisfies the exact same conservation and residual laws as `SBP21`. -/
theorem quartic_sbp42_benchmark_conservation (κ : ℝ) {t x : Fin 32 → ℝ} {lam : Fin 8 → ℝ}
    (hcrit : IsDiscreteIvpCriticalPoint 1 1 (quarticPotential κ)
      (sbp42Weights 32 0 1) (sbp42Diff 32 0 1) 0 1 1 (1 / 10 : ℝ) t x t x lam) :
    (lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0) ∧
      lam 4 = -(1 + 2 * κ) ∧
      (∀ k : Fin 32,
        quarticDiscreteNoetherCharge κ (sbp42Weights 32 0 1) (sbp42Diff 32 0 1) t x lam k =
          1 + 2 * κ) ∧
      quarticDiscreteTemporalGeodesicResidual κ (sbp42Weights 32 0 1) (sbp42Diff 32 0 1)
        t x lam = 0 ∧
      ∀ k : Fin 32, k.1 < 31 →
        quarticDiscreteSpatialGeodesicResidual κ (sbp42Weights 32 0 1) (sbp42Diff 32 0 1)
          t x lam k = 0 := by
  obtain ⟨hlams, hlam4, hdev, hgt, hgx⟩ :=
    sbp42_physical_critical_conservation_and_residuals (by omega : 8 ≤ 32) zero_lt_one
      (differentiable_quarticPotential κ) hcrit
  have hQcont : continuumNoetherCharge 1 1 (quarticPotential κ) 1 1 = 1 + 2 * κ := by
    rw [continuumNoetherCharge_def, effectiveMetricG00_def, quarticPotential_def]; ring
  refine ⟨hlams, by rwa [hQcont] at hlam4, fun k ↦ ?_, hgt, fun k hk ↦ hgx k (by omega)⟩
  have hk := congr_fun hdev k
  rw [discreteNoetherDeviation_apply, Pi.zero_apply, sub_eq_zero, hQcont] at hk
  exact hk

/-- The linear scalar potential $V(x) = \alpha x$ noted in Section 3.1 (lines 289 and 338, where
$\alpha = 1/4$ is chosen as a concrete benchmark strength). -/
def linearPotential (α x : ℝ) : ℝ := α * x

/-- Definitional formula for `linearPotential`. -/
theorem linearPotential_def (α x : ℝ) : linearPotential α x = α * x := rfl

theorem differentiable_linearPotential (α : ℝ) : Differentiable ℝ (linearPotential α) := by
  rw [show linearPotential α = fun x ↦ α * x by ext x; rfl]
  exact differentiable_id.const_mul α

/-- **Linear potential Noether conservation (`SBP21`, line 338).** For $V(x) = \alpha x$ (in
particular $\alpha = 1/4$) and $c = m = 1$, every physical critical point on `uniformGrid N γi γf`
($N \ge 2$, $\gamma_i < \gamma_f$) preserves the modified discrete Noether charge identically at
its continuum value $\dot t_i(1 + 2\alpha x_i)$ across the entire grid. -/
theorem linear_sbp21_noether_conservation {N : ℕ} [NeZero N] {γi γf : ℝ} (hN : 2 ≤ N)
    (hγ : γi < γf) (α ti tDoti xi xDoti : ℝ) {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hcrit : IsDiscreteIvpCriticalPoint 1 1 (linearPotential α)
      (sbp21Weights N γi γf) (sbp21Diff N γi γf) ti tDoti xi xDoti t x t x lam)
    (k : Fin N) :
    discreteNoetherCharge 1 1 (linearPotential α)
        (sbp21Weights N γi γf) (sbp21Diff N γi γf) t x lam k =
      (1 + 2 * α * xi) * tDoti := by
  obtain ⟨-, -, hdev, -, -⟩ :=
    sbp21_physical_critical_conservation_and_residuals hN hγ
      (differentiable_linearPotential α) hcrit
  have hk := congr_fun hdev k
  rw [discreteNoetherDeviation_apply, Pi.zero_apply, sub_eq_zero,
    continuumNoetherCharge_def, effectiveMetricG00_def, linearPotential_def] at hk
  linarith [show (1 ^ 2 + 2 * (α * xi) / 1) * tDoti = (1 + 2 * α * xi) * tDoti by ring]

/-- **Linear potential Noether conservation (`SBP42`, line 338).** For $V(x) = \alpha x$ (in
particular $\alpha = 1/4$) and $c = m = 1$, every physical critical point on `uniformGrid N γi γf`
($N \ge 8$, $\gamma_i < \gamma_f$) preserves the modified discrete Noether charge identically at
its continuum value $\dot t_i(1 + 2\alpha x_i)$ across the entire grid. -/
theorem linear_sbp42_noether_conservation {N : ℕ} [NeZero N] {γi γf : ℝ} (hN : 8 ≤ N)
    (hγ : γi < γf) (α ti tDoti xi xDoti : ℝ) {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hcrit : IsDiscreteIvpCriticalPoint 1 1 (linearPotential α)
      (sbp42Weights N γi γf) (sbp42Diff N γi γf) ti tDoti xi xDoti t x t x lam)
    (k : Fin N) :
    discreteNoetherCharge 1 1 (linearPotential α)
        (sbp42Weights N γi γf) (sbp42Diff N γi γf) t x lam k =
      (1 + 2 * α * xi) * tDoti := by
  obtain ⟨-, -, hdev, -, -⟩ :=
    sbp42_physical_critical_conservation_and_residuals hN hγ
      (differentiable_linearPotential α) hcrit
  have hk := congr_fun hdev k
  rw [discreteNoetherDeviation_apply, Pi.zero_apply, sub_eq_zero,
    continuumNoetherCharge_def, effectiveMetricG00_def, linearPotential_def] at hk
  linarith [show (1 ^ 2 + 2 * (α * xi) / 1) * tDoti = (1 + 2 * α * xi) * tDoti by ring]

end QuarticAndLinearPotentials

end Papers.arxiv_2312_09772
