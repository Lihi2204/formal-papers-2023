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

public import Papers.arxiv_2312_09772.DiscreteVariational

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Discrete Noether Charge Conservation and Modified Discrete Geodesic Equations

This module formalizes the general-potential conservation laws, modified discrete geodesic
equations, and saddle-point existence results of Sections 3 and 4 of Alexander Rothkopf and
Jan Nordström, *"The crucial role of Lagrange multipliers in a space-time symmetry preserving
discretization scheme for IVPs"* (`arXiv:2312.09772v1`):

1. **Discrete Noether charge and modified discrete geodesic residuals** (Section 3,
   , , lines 285 and 301–337):
   `discreteNoetherCharge` ($\mathbf{Q}_t$), `discreteNoetherDeviation` ($\Delta\mathbf{E}$),
   `discreteTemporalGeodesicResidual` ($\Delta\mathbf{G}^t$), and `discreteSpatialGeodesicResidual`
   ($\Delta\mathbf{G}^x$).
2. **Universal conservation and modified geodesic theorems at physical critical points** (Sections
   3 and 4, lines 318–343): for any closed grid, any $\mathcal{F}$-exact diagonal-norm FSBP
   operator exact on $\{1, \mathrm{id}\}$, and any differentiable potential $V$, every physical
   critical point ($t_1 = t_2 = t$, $x_1 = x_2 = x$) satisfies
   $\lambda_1 = \lambda_2 = \lambda_3 = \lambda_4 = 0$ (`lam 0`..`lam 3`),
   $\lambda_5 = -Q_t(t_i, \dot t_i, x_i)$ (`lam 4`), exact conservation of `discreteNoetherCharge`
   at the continuum value everywhere on the grid (when $\ker D$ consists of constants), identical
   vanishing of `discreteTemporalGeodesicResidual` everywhere, and exact localization of
   `discreteSpatialGeodesicResidual` to a single `discreteDirac` multiple at `lastGridIdx N`
   (hence vanishing at every node $k < N - 1$, including the penultimate node $N - 2$).
3. **Constrained SBP saddle-point bijectivity, free-particle critical points, and necessity of
   connecting multipliers**: `sbpInitialConstrainedMap`, `bijective_sbpInitialConstrainedMap`,
   `isDiscreteIvpCriticalPoint_zero_potential`, and
   `not_isDiscreteIvpCriticalPoint_zero_lam_of_ne_zero`.

## Main declarations

* `Papers.arxiv_2312_09772.discreteNoetherCharge`,
  `Papers.arxiv_2312_09772.discreteNoetherDeviation`,
  `Papers.arxiv_2312_09772.discreteTemporalGeodesicResidual`,
  `Papers.arxiv_2312_09772.discreteSpatialGeodesicResidual`.
* `Papers.arxiv_2312_09772.initial_multipliers_eq_zero_of_physical_critical`,
  `Papers.arxiv_2312_09772.isDiscreteIvpCriticalPoint_physical_iff_of_isFSBPOperator`,
  `Papers.arxiv_2312_09772.lam_four_eq_neg_continuumNoetherCharge_of_physical_critical`,
  `Papers.arxiv_2312_09772.discreteNoetherCharge_eq_continuum_of_physical_critical`,
  `Papers.arxiv_2312_09772.discreteNoetherDeviation_eq_zero_of_physical_critical`,
  `Papers.arxiv_2312_09772.discreteTemporalGeodesicResidual_eq_zero_of_physical_critical`,
  `Papers.arxiv_2312_09772`
  `discreteSpatialGeodesicResidual_eq_smul_discreteDirac_of_physical_critical`,
  `Papers.arxiv_2312_09772.discreteSpatialGeodesicResidual_apply_eq_zero_of_ne`,
  `Papers.arxiv_2312_09772.discreteSpatialGeodesicResidual_apply_eq_zero_of_lt`.
* `Papers.arxiv_2312_09772.sbpInitialConstrainedMap`,
  `Papers.arxiv_2312_09772.sbpInitialConstrainedMap_eq_zero_iff`,
  `Papers.arxiv_2312_09772.bijective_sbpInitialConstrainedMap`,
  `Papers.arxiv_2312_09772.isDiscreteIvpCriticalPoint_zero_potential`,
  `Papers.arxiv_2312_09772.not_isDiscreteIvpCriticalPoint_zero_lam_of_ne_zero`.

## Source correspondence

* `main.tex` (`arXiv:2312.09772v1`):
  - Section 3, discrete lifting and Noether charge (lines 285 and 301–321):
    `discreteNoetherCharge`, `discreteNoetherDeviation`,
    `initial_multipliers_eq_zero_of_physical_critical`,
    `lam_four_eq_neg_continuumNoetherCharge_of_physical_critical`,
    `discreteNoetherCharge_eq_continuum_of_physical_critical`,
    `discreteNoetherDeviation_eq_zero_of_physical_critical`.
  - Section 3.1 and Section 4,  and  (lines
    322–343): `discreteTemporalGeodesicResidual`, `discreteSpatialGeodesicResidual`,
    `discreteTemporalGeodesicResidual_eq_zero_of_physical_critical`,
    `discreteSpatialGeodesicResidual_eq_smul_discreteDirac_of_physical_critical`,
    `discreteSpatialGeodesicResidual_apply_eq_zero_of_ne`,
    `discreteSpatialGeodesicResidual_apply_eq_zero_of_lt`.

## Formalization Notes

* Formalization note on Section 3.1 (, lines 330–334): for the spatial
  discrete geodesic residual $\Delta\mathbf{G}^x$, lines 330–334 note that the correction at the
  final grid point remained undetermined in the paper's numerical exploration. Theorem
  `discreteSpatialGeodesicResidual_eq_smul_discreteDirac_of_physical_critical` derives the exact
  closed-form identity $\Delta\mathbf{G}^x = \big((D\mathbf{x})_{N-1} - \lambda_7 -
  \lambda_8 p_{N-1}^{-1}\big)\mathfrak{d}_{N_\gamma}$ (`lam 6` for $\lambda_7$, `lam 7` for
  $\lambda_8$), proving both the vanishing at every node $k < N - 1$ (including $N - 2$) and the
  exact value of the final-step residual.
-/

@[expose] public section

namespace Papers.arxiv_2312_09772

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Discrete Noether charge and modified discrete geodesic residuals -/

section DiscreteObservables

/-- Discrete modified temporal Noether charge vector
$\mathbf{Q}_t = (D\mathbf{t}) \circ g_{00}(\mathbf{x}) + \lambda_2 \mathfrak{d}_1 +
\lambda_6 \mathfrak{d}_{N_\gamma}$ (Section 3.1, line 302; `lam 1` is $\lambda_2$ and `lam 5` is
$\lambda_6$). -/
noncomputable def discreteNoetherCharge {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) : Fin N → ℝ :=
  (fun k ↦ (D *ᵥ t) k * effectiveMetricG00 c m V (x k)) +
    lam 1 • discreteDirac p 0 + lam 5 • discreteDirac p (lastGridIdx N)

/-- Definitional formula for `discreteNoetherCharge`. -/
theorem discreteNoetherCharge_def {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) :
    discreteNoetherCharge c m V p D t x lam =
      (fun k ↦ (D *ᵥ t) k * effectiveMetricG00 c m V (x k)) +
        lam 1 • discreteDirac p 0 + lam 5 • discreteDirac p (lastGridIdx N) := rfl

@[simp, grind =]
theorem discreteNoetherCharge_apply {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) (k : Fin N) :
    discreteNoetherCharge c m V p D t x lam k =
      (D *ᵥ t) k * effectiveMetricG00 c m V (x k) +
        lam 1 * discreteDirac p 0 k + lam 5 * discreteDirac p (lastGridIdx N) k := rfl

/-- Nodewise deviation $\Delta\mathbf{E} = \mathbf{Q}_t - Q_t(\dot t_i, x_i)\mathbf{1}$ of
`discreteNoetherCharge` from the prescribed continuum Noether charge (Section 3.1, line 306). -/
noncomputable def discreteNoetherDeviation {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (tDoti xi : ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) : Fin N → ℝ :=
  discreteNoetherCharge c m V p D t x lam - fun _ ↦ continuumNoetherCharge c m V tDoti xi

/-- Definitional formula for `discreteNoetherDeviation`. -/
theorem discreteNoetherDeviation_def {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (tDoti xi : ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) :
    discreteNoetherDeviation c m V p D tDoti xi t x lam =
      discreteNoetherCharge c m V p D t x lam -
        fun _ ↦ continuumNoetherCharge c m V tDoti xi := rfl

@[simp, grind =]
theorem discreteNoetherDeviation_apply {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (tDoti xi : ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) (k : Fin N) :
    discreteNoetherDeviation c m V p D tDoti xi t x lam k =
      discreteNoetherCharge c m V p D t x lam k - continuumNoetherCharge c m V tDoti xi := rfl

/-- Modified discrete temporal geodesic residual
$\Delta\mathbf{G}^t = D\big(g_{00}(\mathbf{x}) \circ (D\mathbf{t})\big) +
\lambda_6 D\mathfrak{d}_{N_\gamma}$ (, line 326; `lam 5` is
$\lambda_6$). -/
noncomputable def discreteTemporalGeodesicResidual {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) : Fin N → ℝ :=
  D *ᵥ (fun k ↦ effectiveMetricG00 c m V (x k) * (D *ᵥ t) k) +
    lam 5 • (D *ᵥ discreteDirac p (lastGridIdx N))

/-- Definitional formula for `discreteTemporalGeodesicResidual`. -/
theorem discreteTemporalGeodesicResidual_def {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) :
    discreteTemporalGeodesicResidual c m V p D t x lam =
      D *ᵥ (fun k ↦ effectiveMetricG00 c m V (x k) * (D *ᵥ t) k) +
        lam 5 • (D *ᵥ discreteDirac p (lastGridIdx N)) := rfl

@[simp, grind =]
theorem discreteTemporalGeodesicResidual_apply {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) (k : Fin N) :
    discreteTemporalGeodesicResidual c m V p D t x lam k =
      (D *ᵥ (fun i ↦ effectiveMetricG00 c m V (x i) * (D *ᵥ t) i)) k +
        lam 5 * (D *ᵥ discreteDirac p (lastGridIdx N)) k := rfl

/-- Modified discrete spatial geodesic residual
$\Delta\mathbf{G}^x = D(D\mathbf{x}) + \frac{V'(\mathbf{x})}{m} \circ (D\mathbf{t})^2 -
\lambda_8 D\mathfrak{d}_{N_\gamma}$ (, line 332; `lam 7` is
$\lambda_8$). -/
noncomputable def discreteSpatialGeodesicResidual {N : ℕ} [NeZero N] (m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) : Fin N → ℝ :=
  D *ᵥ (D *ᵥ x) + (fun k ↦ (deriv V (x k) / m) * (D *ᵥ t) k ^ 2) -
    lam 7 • (D *ᵥ discreteDirac p (lastGridIdx N))

/-- Definitional formula for `discreteSpatialGeodesicResidual`. -/
theorem discreteSpatialGeodesicResidual_def {N : ℕ} [NeZero N] (m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) :
    discreteSpatialGeodesicResidual m V p D t x lam =
      D *ᵥ (D *ᵥ x) + (fun k ↦ (deriv V (x k) / m) * (D *ᵥ t) k ^ 2) -
        lam 7 • (D *ᵥ discreteDirac p (lastGridIdx N)) := rfl

@[simp, grind =]
theorem discreteSpatialGeodesicResidual_apply {N : ℕ} [NeZero N] (m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) (k : Fin N) :
    discreteSpatialGeodesicResidual m V p D t x lam k =
      (D *ᵥ (D *ᵥ x)) k + (deriv V (x k) / m) * (D *ᵥ t) k ^ 2 -
        lam 7 * (D *ᵥ discreteDirac p (lastGridIdx N)) k := rfl

end DiscreteObservables

/-! ### Main conservation and modified geodesic theorems at physical critical points -/

section SharedSBPAlgebra

private lemma one_dotProduct_diagonal_mulVec_diff {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFSBPOperator F grid p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (u : Fin N → ℝ) :
    (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ u)) =
      u (lastGridIdx N) - u 0 := by
  have hibp := hF.discrete_ibp_endpoints (NeZero.pos N) (fun _ : Fin N ↦ (1 : ℝ)) u
  have hzero : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ u)) = 0 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      hF.mulVec_one_eq_zero h1, zero_dotProduct]
  have h0 : (⟨0, NeZero.pos N⟩ : Fin N) = 0 := Fin.ext (by simp)
  have hlast : (⟨N - 1, by have := NeZero.pos N; omega⟩ : Fin N) = lastGridIdx N := Fin.ext rfl
  rw [hzero, add_zero, one_mul, one_mul, h0, hlast] at hibp
  exact hibp

private lemma two_mul_dotProduct_diagonal_mulVec_diff {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFSBPOperator F grid p D) (u : Fin N → ℝ) :
    2 * (u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ u))) =
      u (lastGridIdx N) * u (lastGridIdx N) - u 0 * u 0 := by
  have hibp := hF.discrete_ibp_endpoints (NeZero.pos N) u u
  have hsymm : u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ u)) = u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ u)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h0 : (⟨0, NeZero.pos N⟩ : Fin N) = 0 := Fin.ext (by simp)
  have hlast : (⟨N - 1, by have := NeZero.pos N; omega⟩ : Fin N) = lastGridIdx N := Fin.ext rfl
  rw [hsymm, h0, hlast] at hibp
  linarith

private lemma eq_zero_of_diagonal_mulVec_eq_zero {N : ℕ} {p v : Fin N → ℝ}
    (hp : ∀ i, 0 < p i) (hv : Matrix.diagonal p *ᵥ v = 0) : v = 0 := by
  ext i
  have hi := congr_fun hv i
  rw [Matrix.mulVec_diagonal, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left (hp i).ne'

private lemma satInitialMatrix_add_smul_last_identity {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hN : 2 ≤ N) (hF : IsFSBPOperator F grid p D) (w : Fin N → ℝ) (μVal μDer : ℝ) :
    (satInitialMatrix p D)ᵀ *ᵥ (Matrix.diagonal p *ᵥ w) +
        μVal • Pi.single (lastGridIdx N) 1 +
        μDer • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) =
      (w (lastGridIdx N) + μDer * (p (lastGridIdx N))⁻¹ + μVal) • Pi.single (lastGridIdx N) 1 -
        Matrix.diagonal p *ᵥ (D *ᵥ (w + μDer • discreteDirac p (lastGridIdx N))) := by
  have hlast : (⟨N - 1, by omega⟩ : Fin N) = lastGridIdx N := Fin.ext rfl
  have hsat := transpose_satInitialMatrix_mulVec_diagonal hF hN w
  have htr := transpose_mulVec_single_last_eq hF hN
  rw [hlast] at hsat htr
  rw [hsat, htr, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end SharedSBPAlgebra

section PhysicalCriticalPointTheorems

/-- **Vanishing of all four initial-condition Lagrange multipliers at any physical critical point.**
For any closed grid, any FSBP operator exact on $\{1, \mathrm{id}\}$, and any differentiable
potential $V$, every physical critical point $(\mathbf{t}, \mathbf{x}, \mathbf{t}, \mathbf{x},
\lambda)$ of `discreteIvpAction` satisfies $\lambda_1 = \lambda_2 = \lambda_3 = \lambda_4 = 0$
(`lam 0 = lam 1 = lam 2 = lam 3 = 0`), proving in full generality the numerical observation
$\lambda_2 = 0$ of Section 3.1 (line 320). -/
theorem initial_multipliers_eq_zero_of_physical_critical {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {c m : ℝ} {V : ℝ → ℝ} {ti tDoti xi xDoti : ℝ} {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F)
    (hV : Differentiable ℝ V)
    (hcrit : IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x lam) :
    lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, hgt1, hgt2, hgx1, hgx2⟩ :=
    (isDiscreteIvpCriticalPoint_iff c m hV p D ti tDoti xi xDoti t x t x lam).mp hcrit
  have h0 : (0 : Fin N) = ⟨0, hG.pos⟩ := Fin.ext (by simp)
  have hsum_t : lam 0 • Pi.single ⟨0, hG.pos⟩ 1 +
      lam 1 • (Dᵀ *ᵥ Pi.single ⟨0, hG.pos⟩ 1) = 0 := by
    have hadd := congr_arg₂ (· + ·) hgt1 hgt2
    rw [add_zero, h0] at hadd
    rw [← hadd]; abel
  have hsum_x : lam 2 • Pi.single ⟨0, hG.pos⟩ 1 +
      lam 3 • (Dᵀ *ᵥ Pi.single ⟨0, hG.pos⟩ 1) = 0 := by
    have hadd := congr_arg₂ (· + ·) hgx1 hgx2
    rw [add_zero, h0] at hadd
    rw [← hadd]; abel
  obtain ⟨hl0, hl1⟩ :=
    eq_zero_of_smul_single_zero_add_transpose_mulVec_single_zero hF hG h1 hid hsum_t
  obtain ⟨hl2, hl3⟩ :=
    eq_zero_of_smul_single_zero_add_transpose_mulVec_single_zero hF hG h1 hid hsum_x
  exact ⟨hl0, hl1, hl2, hl3⟩

/-- Under an FSBP operator exact on $\{1, \mathrm{id}\}$ on a closed grid, physical-limit
criticality of $(\mathbf{t}, \mathbf{x}, \mathbf{t}, \mathbf{x}, \lambda)$ is unconditionally
equivalent to the 4 initial conditions, vanishing of `lam 0..3`, and the 2 physical gradient
stationarity equations. -/
theorem isDiscreteIvpCriticalPoint_physical_iff_of_isFSBPOperator {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F)
    (c m : ℝ) {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    (ti tDoti xi xDoti : ℝ) (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) :
    IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x lam ↔
      t 0 = ti ∧
      (D *ᵥ t) 0 = tDoti ∧
      x 0 = xi ∧
      (D *ᵥ x) 0 = xDoti ∧
      lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧
      discreteBvpGradT c m V p D ti t x +
          lam 4 • Pi.single (lastGridIdx N) 1 +
          lam 5 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) = 0 ∧
      discreteBvpGradX m V p D ti xi t x +
          lam 6 • Pi.single (lastGridIdx N) 1 +
          lam 7 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) = 0 := by
  rw [← isDiscreteIvpCriticalPoint_physical_iff c m hV p D ti tDoti xi xDoti t x lam]
  exact ⟨fun h ↦ ⟨h, initial_multipliers_eq_zero_of_physical_critical hG hF h1 hid hV h⟩,
    fun h ↦ h.1⟩

private lemma physical_noether_balance {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {c m : ℝ} {V : ℝ → ℝ} {ti tDoti xi xDoti : ℝ} {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F)
    (hV : Differentiable ℝ V)
    (hcrit : IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x lam) :
    let Q := discreteNoetherCharge c m V p D t x lam
    Q 0 = continuumNoetherCharge c m V tDoti xi ∧
      lam 4 = -continuumNoetherCharge c m V tDoti xi ∧
      D *ᵥ Q = 0 ∧
      discreteTemporalGeodesicResidual c m V p D t x lam = D *ᵥ Q := by
  intro Q
  obtain ⟨ht0, hdt0, hx0, -, -, hl1, -, -, hgt, -⟩ :=
    (isDiscreteIvpCriticalPoint_physical_iff_of_isFSBPOperator hG hF h1 hid c m hV
      ti tDoti xi xDoti t x lam).mp hcrit
  let w : Fin N → ℝ := fun k ↦ effectiveMetricG00 c m V (x k) * (D *ᵥ t) k
  have ht0' : t ⟨0, hG.pos⟩ = ti := by rwa [show (⟨0, hG.pos⟩ : Fin N) = 0 from Fin.ext (by simp)]
  have hsat_t : satInitialDiff p D ti t = D *ᵥ t :=
    satInitialDiff_eq_mulVec_of_init hG.pos p D ti ht0'
  have hQ_eq : Q = w + lam 5 • discreteDirac p (lastGridIdx N) := by
    ext k
    simp only [Q, discreteNoetherCharge_apply, hl1, zero_mul, add_zero, w, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hQ0 : Q 0 = continuumNoetherCharge c m V tDoti xi := by
    rw [hQ_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      discreteDirac_apply_of_ne p (zero_ne_lastGridIdx hG.two_le), mul_zero, add_zero]
    simp only [w, hx0, hdt0, continuumNoetherCharge_def]
  have hQ_last : Q (lastGridIdx N) = w (lastGridIdx N) + lam 5 * (p (lastGridIdx N))⁻¹ := by
    rw [hQ_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, discreteDirac_apply_self]
  have hPDQ : Matrix.diagonal p *ᵥ (D *ᵥ Q) =
      (Q (lastGridIdx N) + lam 4) • Pi.single (lastGridIdx N) 1 := by
    have hw_eq : (fun k ↦ effectiveMetricG00 c m V (x k) * satInitialDiff p D ti t k) = w := by
      rw [hsat_t]
    rw [discreteBvpGradT_def, hw_eq,
      satInitialMatrix_add_smul_last_identity hG.two_le hF w (lam 4) (lam 5),
      ← hQ_eq, ← hQ_last] at hgt
    exact (sub_eq_zero.mp hgt).symm
  have hone := one_dotProduct_diagonal_mulVec_diff hF h1 Q
  rw [hPDQ, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, mul_one] at hone
  have hlam4 : lam 4 = -Q 0 := by linarith
  let ΔE : Fin N → ℝ := Q - fun _ ↦ Q 0
  have hD_ΔE : D *ᵥ ΔE = D *ᵥ Q := by
    rw [Matrix.mulVec_sub,
      show (fun _ : Fin N ↦ Q 0) = Q 0 • (fun _ : Fin N ↦ (1 : ℝ)) by ext; simp,
      Matrix.mulVec_smul, hF.mulVec_one_eq_zero h1, smul_zero, sub_zero]
  have hPD_ΔE : Matrix.diagonal p *ᵥ (D *ᵥ ΔE) =
      ΔE (lastGridIdx N) • Pi.single (lastGridIdx N) 1 := by
    rw [hD_ΔE, hPDQ, show Q (lastGridIdx N) + lam 4 = ΔE (lastGridIdx N) by simp [ΔE, hlam4]; ring]
  have henergy := two_mul_dotProduct_diagonal_mulVec_diff hF ΔE
  rw [hPD_ΔE, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul,
    show ΔE 0 = 0 from sub_self (Q 0), mul_zero, sub_zero] at henergy
  have hΔE_last_zero : ΔE (lastGridIdx N) = 0 := mul_self_eq_zero.mp (by linarith)
  rw [hΔE_last_zero, zero_smul] at hPD_ΔE
  have hDQ : D *ᵥ Q = 0 := hD_ΔE ▸ eq_zero_of_diagonal_mulVec_eq_zero hF.weight_pos hPD_ΔE
  exact ⟨hQ0, hlam4.trans (congr_arg Neg.neg hQ0), hDQ, by
    rw [discreteTemporalGeodesicResidual_def, hQ_eq, Matrix.mulVec_add, Matrix.mulVec_smul]⟩

/-- **Exact value of the connecting time multiplier $\lambda_5$ (`lam 4`).** At every physical
critical point on a closed grid with an FSBP operator exact on $\{1, \mathrm{id}\}$,
`lam 4 = -continuumNoetherCharge c m V tDoti xi`. -/
theorem lam_four_eq_neg_continuumNoetherCharge_of_physical_critical {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {c m : ℝ} {V : ℝ → ℝ} {ti tDoti xi xDoti : ℝ} {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F)
    (hV : Differentiable ℝ V)
    (hcrit : IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x lam) :
    lam 4 = -continuumNoetherCharge c m V tDoti xi :=
  (physical_noether_balance hG hF h1 hid hV hcrit).2.1

/-- **Exact nodewise conservation of the discrete Noether charge at the continuum value.** For any
closed grid, any FSBP operator exact on $\{1, \mathrm{id}\}$ whose kernel consists only of constant
grid vectors, and any differentiable potential $V$, at every physical critical point of
`discreteIvpAction` the modified discrete Noether charge `discreteNoetherCharge` equals
`continuumNoetherCharge c m V tDoti xi` at every grid node $k \in \mathrm{Fin}\;N$ (Section 3.1,
lines 318–321). -/
theorem discreteNoetherCharge_eq_continuum_of_physical_critical {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {c m : ℝ} {V : ℝ → ℝ} {ti tDoti xi xDoti : ℝ} {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F)
    (hker : ∀ u, D *ᵥ u = 0 → ∃ a, u = fun _ ↦ a) (hV : Differentiable ℝ V)
    (hcrit : IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x lam) (k : Fin N) :
    discreteNoetherCharge c m V p D t x lam k = continuumNoetherCharge c m V tDoti xi := by
  obtain ⟨hQ0, -, hDQ, -⟩ := physical_noether_balance hG hF h1 hid hV hcrit
  obtain ⟨a, ha⟩ := hker (discreteNoetherCharge c m V p D t x lam) hDQ
  rw [congr_fun ha k, (congr_fun ha 0).symm.trans hQ0]

/-- **Identical vanishing of the discrete Noether charge deviation $\Delta\mathbf{E} = 0$.** Under
the hypotheses of `discreteNoetherCharge_eq_continuum_of_physical_critical`,
`discreteNoetherDeviation` vanishes identically across the entire grid (Section 3.1, line 306 and
Figure 1 left). -/
theorem discreteNoetherDeviation_eq_zero_of_physical_critical {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {c m : ℝ} {V : ℝ → ℝ} {ti tDoti xi xDoti : ℝ} {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F)
    (hker : ∀ u, D *ᵥ u = 0 → ∃ a, u = fun _ ↦ a) (hV : Differentiable ℝ V)
    (hcrit : IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x lam) :
    discreteNoetherDeviation c m V p D tDoti xi t x lam = 0 := by
  ext k
  rw [discreteNoetherDeviation_apply,
    discreteNoetherCharge_eq_continuum_of_physical_critical hG hF h1 hid hker hV hcrit k,
    sub_self, Pi.zero_apply]

/-- **Exact vanishing of the modified discrete temporal geodesic residual
$\Delta\mathbf{G}^t = 0$.** At every physical critical point on a closed grid with an FSBP operator
exact on $\{1, \mathrm{id}\}$ and differentiable potential $V$, `discreteTemporalGeodesicResidual`
vanishes at every grid node (, lines 325–328). -/
theorem discreteTemporalGeodesicResidual_eq_zero_of_physical_critical {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {c m : ℝ} {V : ℝ → ℝ} {ti tDoti xi xDoti : ℝ} {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F) (hV : Differentiable ℝ V)
    (hcrit : IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x lam) :
    discreteTemporalGeodesicResidual c m V p D t x lam = 0 := by
  obtain ⟨-, -, hDQ, hres⟩ := physical_noether_balance hG hF h1 hid hV hcrit
  exact hres.trans hDQ

/-- **Exact closed-form localization of the modified discrete spatial geodesic residual
$\Delta\mathbf{G}^x$.** At every physical critical point on a closed grid with an FSBP operator
exact on $\{1, \mathrm{id}\}$ and differentiable potential $V$, `discreteSpatialGeodesicResidual`
equals $\big((D\mathbf{x})_{N-1} - \lambda_7 - \lambda_8 p_{N-1}^{-1}\big)\mathfrak{d}_{N_\gamma}$
(, lines 330–337). -/
theorem discreteSpatialGeodesicResidual_eq_smul_discreteDirac_of_physical_critical
    {N : ℕ} [NeZero N] {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {c m : ℝ} {V : ℝ → ℝ} {ti tDoti xi xDoti : ℝ}
    {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F) (hV : Differentiable ℝ V)
    (hcrit : IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x lam) :
    discreteSpatialGeodesicResidual m V p D t x lam =
      ((D *ᵥ x) (lastGridIdx N) - lam 6 - lam 7 * (p (lastGridIdx N))⁻¹) •
        discreteDirac p (lastGridIdx N) := by
  obtain ⟨ht0, -, hx0, -, -, -, -, -, -, hgx⟩ :=
    (isDiscreteIvpCriticalPoint_physical_iff_of_isFSBPOperator hG hF h1 hid c m hV
      ti tDoti xi xDoti t x lam).mp hcrit
  have h0 : (⟨0, hG.pos⟩ : Fin N) = 0 := Fin.ext (by simp)
  have hsat_t : satInitialDiff p D ti t = D *ᵥ t :=
    satInitialDiff_eq_mulVec_of_init hG.pos p D ti (h0.symm ▸ ht0)
  have hsat_x : satInitialDiff p D xi x = D *ᵥ x :=
    satInitialDiff_eq_mulVec_of_init hG.pos p D xi (h0.symm ▸ hx0)
  have hlast : (⟨N - 1, by have := hG.two_le; omega⟩ : Fin N) = lastGridIdx N := Fin.ext rfl
  have hsat_adj := transpose_satInitialMatrix_mulVec_diagonal hF hG.two_le (D *ᵥ x)
  have htr_last := transpose_mulVec_single_last_eq hF hG.two_le
  rw [hlast] at hsat_adj htr_last
  rw [discreteBvpGradX_def, hsat_t, hsat_x, hsat_adj, htr_last] at hgx
  have hP_res : Matrix.diagonal p *ᵥ discreteSpatialGeodesicResidual m V p D t x lam =
      ((D *ᵥ x) (lastGridIdx N) - lam 6 - lam 7 * (p (lastGridIdx N))⁻¹) •
        Pi.single (lastGridIdx N) 1 := by
    ext k
    have hk := congr_fun hgx k
    simp only [discreteSpatialGeodesicResidual_apply, Matrix.mulVec_diagonal, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
    linarith
  have hmul := congr_arg (fun v ↦ Matrix.diagonal (fun i ↦ (p i)⁻¹) *ᵥ v) hP_res
  rw [Matrix.mulVec_smul, diagonal_inv_mulVec_single] at hmul
  refine (?_ : discreteSpatialGeodesicResidual m V p D t x lam = _).trans hmul
  ext k
  simp [Matrix.mulVec_diagonal, inv_mul_cancel_left₀ (hF.weight_pos k).ne']

/-- At every physical critical point, `discreteSpatialGeodesicResidual` vanishes at every grid node
$k \neq \mathrm{lastGridIdx}\;N$. -/
theorem discreteSpatialGeodesicResidual_apply_eq_zero_of_ne {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {c m : ℝ} {V : ℝ → ℝ} {ti tDoti xi xDoti : ℝ} {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F) (hV : Differentiable ℝ V)
    (hcrit : IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x lam)
    {k : Fin N} (hk : k ≠ lastGridIdx N) :
    discreteSpatialGeodesicResidual m V p D t x lam k = 0 := by
  rw [discreteSpatialGeodesicResidual_eq_smul_discreteDirac_of_physical_critical
    hG hF h1 hid hV hcrit, Pi.smul_apply, discreteDirac_apply_of_ne p hk, smul_zero]

/-- At every physical critical point, `discreteSpatialGeodesicResidual` vanishes at every grid node
$k$ with $k.1 < N - 1$ (in particular at the penultimate node $k.1 = N - 2$, matching Section 3.1
line 330). -/
theorem discreteSpatialGeodesicResidual_apply_eq_zero_of_lt {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {c m : ℝ} {V : ℝ → ℝ} {ti tDoti xi xDoti : ℝ} {t x : Fin N → ℝ} {lam : Fin 8 → ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F) (hV : Differentiable ℝ V)
    (hcrit : IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x lam)
    {k : Fin N} (hk : k.1 < N - 1) :
    discreteSpatialGeodesicResidual m V p D t x lam k = 0 :=
  discreteSpatialGeodesicResidual_apply_eq_zero_of_ne hG hF h1 hid hV hcrit
    (fun h ↦ hk.ne (congr_arg Fin.val h))

end PhysicalCriticalPointTheorems

/-! ### Constrained SBP saddle-point bijectivity and `V = 0` critical point -/

section SaddlePointAndFreeParticle

/-- Linear saddle-point operator associated with a single constrained discrete coordinate and its
two right-endpoint Lagrange multipliers:
$(\mathbf{v}, \mu_{\mathrm{val}}, \mu_{\mathrm{der}}) \mapsto
(v_0,\;(D\mathbf{v})_0,\;\bar{D}^T P \bar{D}\mathbf{v} + \mu_{\mathrm{val}} e_{N-1} +
\mu_{\mathrm{der}} D^T e_{N-1})$. -/
noncomputable def sbpInitialConstrainedMap {N : ℕ} [NeZero N]
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    ((Fin N → ℝ) × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × (Fin N → ℝ)) where
  toFun z :=
    (z.1 0,
      (D *ᵥ z.1) 0,
      (satInitialMatrix p D)ᵀ *ᵥ (Matrix.diagonal p *ᵥ (satInitialMatrix p D *ᵥ z.1)) +
        z.2.1 • Pi.single (lastGridIdx N) 1 +
        z.2.2 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1))
  map_add' z₁ z₂ := by
    refine Prod.ext rfl (Prod.ext (by simp [Matrix.mulVec_add]) ?_)
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_smul]
    abel
  map_smul' r z := by
    refine Prod.ext rfl (Prod.ext (by simp [Matrix.mulVec_smul]) ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Matrix.mulVec_smul, smul_add,
      smul_smul, smul_eq_mul]

/-- Definitional formula for `sbpInitialConstrainedMap`. -/
theorem sbpInitialConstrainedMap_def {N : ℕ} [NeZero N]
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (z : (Fin N → ℝ) × ℝ × ℝ) :
    sbpInitialConstrainedMap p D z =
      (z.1 0,
        (D *ᵥ z.1) 0,
        (satInitialMatrix p D)ᵀ *ᵥ (Matrix.diagonal p *ᵥ (satInitialMatrix p D *ᵥ z.1)) +
          z.2.1 • Pi.single (lastGridIdx N) 1 +
          z.2.2 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1)) := rfl

@[simp, grind =]
theorem sbpInitialConstrainedMap_apply {N : ℕ} [NeZero N]
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) (μVal μDer : ℝ) :
    sbpInitialConstrainedMap p D (v, μVal, μDer) =
      (v 0,
        (D *ᵥ v) 0,
        (satInitialMatrix p D)ᵀ *ᵥ (Matrix.diagonal p *ᵥ (satInitialMatrix p D *ᵥ v)) +
          μVal • Pi.single (lastGridIdx N) 1 +
          μDer • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1)) := rfl

private lemma eq_zero_of_mulVec_eq_zero_and_zero_eq {N : ℕ} [NeZero N]
    {D : Matrix (Fin N) (Fin N) ℝ} (hker : ∀ u, D *ᵥ u = 0 → ∃ a, u = fun _ ↦ a)
    {u : Fin N → ℝ} (hDu : D *ᵥ u = 0) (hu0 : u 0 = 0) : u = 0 := by
  obtain ⟨a, ha⟩ := hker u hDu
  ext k
  rw [congr_fun ha k, (congr_fun ha 0).symm.trans hu0, Pi.zero_apply]

/-- **Kernel triviality of `sbpInitialConstrainedMap`.** For $N \ge 2$ and any FSBP operator with
$1 \in \mathcal{F}$ whose differentiation kernel consists only of constants,
`sbpInitialConstrainedMap p D z = 0` holds if and only if `z = 0`. -/
theorem sbpInitialConstrainedMap_eq_zero_iff {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hN : 2 ≤ N) (hF : IsFSBPOperator F grid p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hker : ∀ u, D *ᵥ u = 0 → ∃ a, u = fun _ ↦ a) (z : (Fin N → ℝ) × ℝ × ℝ) :
    sbpInitialConstrainedMap p D z = 0 ↔ z = 0 := by
  constructor
  · rcases z with ⟨v, μVal, μDer⟩
    intro hz
    rw [sbpInitialConstrainedMap_apply] at hz
    have hv0 : v 0 = 0 := congr_arg Prod.fst hz
    have hDv0 : (D *ᵥ v) 0 = 0 := congr_arg (fun y ↦ y.2.1) hz
    have hgrad :
        (satInitialMatrix p D)ᵀ *ᵥ (Matrix.diagonal p *ᵥ (satInitialMatrix p D *ᵥ v)) +
          μVal • Pi.single (lastGridIdx N) 1 +
          μDer • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) = 0 :=
      congr_arg (fun y ↦ y.2.2) hz
    have hv0' : v ⟨0, NeZero.pos N⟩ = 0 := by
      rwa [show (⟨0, NeZero.pos N⟩ : Fin N) = 0 from Fin.ext (by simp)]
    have hsat_v : satInitialMatrix p D *ᵥ v = D *ᵥ v := by
      have hsub := satInitialDiff_sub_eq_satInitialMatrix_mulVec p D 0 v 0
      rw [sub_zero, show satInitialDiff p D 0 0 = 0 by ext; simp [satInitialDiff_apply], sub_zero,
        satInitialDiff_eq_mulVec_of_init (NeZero.pos N) p D 0 hv0'] at hsub
      exact hsub.symm
    rw [hsat_v, satInitialMatrix_add_smul_last_identity hN hF (D *ᵥ v) μVal μDer] at hgrad
    let q : Fin N → ℝ := D *ᵥ v + μDer • discreteDirac p (lastGridIdx N)
    have hq0 : q 0 = 0 := by simp [q, hDv0, zero_ne_lastGridIdx hN]
    have hq_last : q (lastGridIdx N) =
        (D *ᵥ v) (lastGridIdx N) + μDer * (p (lastGridIdx N))⁻¹ := by simp [q]
    have hPDq : Matrix.diagonal p *ᵥ (D *ᵥ q) =
        (q (lastGridIdx N) + μVal) • Pi.single (lastGridIdx N) 1 := by
      rw [← hq_last] at hgrad
      exact (sub_eq_zero.mp hgrad).symm
    have hone_q := one_dotProduct_diagonal_mulVec_diff hF h1 q
    rw [hPDq, hq0, sub_zero, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul,
      mul_one] at hone_q
    have hμVal : μVal = 0 := by linarith
    rw [hμVal, add_zero] at hPDq
    have henergy_q := two_mul_dotProduct_diagonal_mulVec_diff hF q
    rw [hPDq, hq0, mul_zero, sub_zero, dotProduct_smul, dotProduct_single, mul_one,
      smul_eq_mul] at henergy_q
    have hq_last_zero : q (lastGridIdx N) = 0 := mul_self_eq_zero.mp (by linarith)
    rw [hq_last_zero, zero_smul] at hPDq
    have hq_zero : q = 0 := eq_zero_of_mulVec_eq_zero_and_zero_eq hker
      (eq_zero_of_diagonal_mulVec_eq_zero hF.weight_pos hPDq) hq0
    have hDv_eq : D *ᵥ v = -μDer • discreteDirac p (lastGridIdx N) := by
      ext k
      have hk := congr_fun hq_zero k
      simp only [q, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul] at hk ⊢
      linarith
    have hPDv : Matrix.diagonal p *ᵥ (D *ᵥ v) = -μDer • Pi.single (lastGridIdx N) 1 := by
      rw [hDv_eq, Matrix.mulVec_smul,
        diagonal_mulVec_discreteDirac (hF.weight_pos (lastGridIdx N)).ne']
    have hone_v := one_dotProduct_diagonal_mulVec_diff hF h1 v
    rw [hPDv, hv0, sub_zero, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul,
      mul_one] at hone_v
    have hv_last : v (lastGridIdx N) = -μDer := hone_v.symm
    have henergy_v := two_mul_dotProduct_diagonal_mulVec_diff hF v
    rw [hPDv, hv0, mul_zero, sub_zero, dotProduct_smul, dotProduct_single, smul_eq_mul,
      mul_one, hv_last] at henergy_v
    have hμDer : μDer = 0 := neg_eq_zero.mp (mul_self_eq_zero.mp (by linarith))
    rw [hμDer, neg_zero, zero_smul] at hDv_eq
    have hv_zero : v = 0 := eq_zero_of_mulVec_eq_zero_and_zero_eq hker hDv_eq hv0
    simp [hv_zero, hμVal, hμDer]
  · rintro rfl
    exact (sbpInitialConstrainedMap p D).map_zero

/-- **Universal bijectivity of `sbpInitialConstrainedMap`.** For $N \ge 2$ and any FSBP operator
with $1 \in \mathcal{F}$ whose differentiation kernel consists only of constants,
`sbpInitialConstrainedMap p D` is a linear bijection between `((Fin N → ℝ) × ℝ × ℝ)` and
`(ℝ × ℝ × (Fin N → ℝ))`. -/
theorem bijective_sbpInitialConstrainedMap {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hN : 2 ≤ N) (hF : IsFSBPOperator F grid p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hker : ∀ u, D *ᵥ u = 0 → ∃ a, u = fun _ ↦ a) :
    Function.Bijective (sbpInitialConstrainedMap p D) := by
  let swapEquiv : ((Fin N → ℝ) × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × (Fin N → ℝ)) :=
    { toFun := fun z ↦ (z.2.1, z.2.2, z.1)
      invFun := fun y ↦ (y.2.2, y.1, y.2.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hinj : Function.Injective (sbpInitialConstrainedMap p D) :=
    LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun z hz ↦
      (sbpInitialConstrainedMap_eq_zero_iff hN hF h1 hker z).mp hz
  let endo := swapEquiv.symm.toLinearMap.comp (sbpInitialConstrainedMap p D)
  have hendo_surj : Function.Surjective endo :=
    LinearMap.injective_iff_surjective.mp (swapEquiv.symm.injective.comp hinj)
  refine ⟨hinj, fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := hendo_surj (swapEquiv.symm y)
  exact ⟨z, swapEquiv.symm.injective hz⟩

/-- **Explicit free-particle ($V = 0$) discrete physical critical point.** On any closed grid
spanning $[\gamma_i, \gamma_f]$ equipped with an FSBP operator exact on $\{1, \mathrm{id}\}$, the
affine world-line trajectories $t_k = t_i + \dot t_i (\gamma_k - \gamma_i)$ and
$x_k = x_i + \dot x_i (\gamma_k - \gamma_i)$ together with the multiplier vector
$\lambda = [0, 0, 0, 0, -c^2 \dot t_i, 0, \dot x_i, 0]^T$ form a variational critical point of
`discreteIvpAction` for $V = 0$. -/
theorem isDiscreteIvpCriticalPoint_zero_potential {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F)
    (c m ti tDoti xi xDoti : ℝ) :
    let t := nodalEval grid (fun γ ↦ ti + tDoti * (γ - γi))
    let x := nodalEval grid (fun γ ↦ xi + xDoti * (γ - γi))
    let lam : Fin 8 → ℝ := ![(0 : ℝ), 0, 0, 0, -(c ^ 2 * tDoti), 0, xDoti, 0]
    IsDiscreteIvpCriticalPoint c m 0 p D ti tDoti xi xDoti t x t x lam := by
  intro t x lam
  have hmem_affine : ∀ a b : ℝ, (fun γ : ℝ ↦ a + b * (γ - γi)) ∈ F := fun a b ↦ by
    rw [show (fun γ : ℝ ↦ a + b * (γ - γi)) =
        (a - b * γi) • (fun _ : ℝ ↦ (1 : ℝ)) + b • (fun s : ℝ ↦ s) by ext; simp; ring]
    exact F.add_mem (F.smul_mem _ h1) (F.smul_mem _ hid)
  have hderiv_affine : ∀ a b : ℝ,
      nodalDeriv grid (fun γ : ℝ ↦ a + b * (γ - γi)) = fun _ ↦ b := fun a b ↦ by
    ext k; rw [nodalDeriv_apply]
    exact ((((hasDerivAt_const (grid k) b).mul ((hasDerivAt_id (grid k)).sub_const γi)).const_add a
      |>.congr_deriv (by ring))).deriv
  have hDt : D *ᵥ t = fun _ ↦ tDoti :=
    (hF.exact (hmem_affine ti tDoti)).trans (hderiv_affine ti tDoti)
  have hDx : D *ᵥ x = fun _ ↦ xDoti :=
    (hF.exact (hmem_affine xi xDoti)).trans (hderiv_affine xi xDoti)
  have ht0 : t 0 = ti := by simp [t, closedGrid_apply_zero hG]
  have hx0 : x 0 = xi := by simp [x, closedGrid_apply_zero hG]
  have h0_idx : (⟨0, hG.pos⟩ : Fin N) = 0 := Fin.ext (by simp)
  have hsat_t : satInitialDiff p D ti t = fun _ ↦ tDoti :=
    (satInitialDiff_eq_mulVec_of_init hG.pos p D ti (h0_idx.symm ▸ ht0)).trans hDt
  have hsat_x : satInitialDiff p D xi x = fun _ ↦ xDoti :=
    (satInitialDiff_eq_mulVec_of_init hG.pos p D xi (h0_idx.symm ▸ hx0)).trans hDx
  have hlast : (⟨N - 1, by have := hG.two_le; omega⟩ : Fin N) = lastGridIdx N := Fin.ext rfl
  have hadj_const : ∀ b : ℝ,
      (satInitialMatrix p D)ᵀ *ᵥ (Matrix.diagonal p *ᵥ (fun _ : Fin N ↦ b)) =
        b • Pi.single (lastGridIdx N) 1 := fun b ↦ by
    have hadj := transpose_satInitialMatrix_mulVec_diagonal hF hG.two_le (fun _ ↦ b)
    have hDc : D *ᵥ (fun _ : Fin N ↦ b) = 0 := by
      rw [show (fun _ : Fin N ↦ b) = b • (fun _ : Fin N ↦ (1 : ℝ)) by ext; simp,
        Matrix.mulVec_smul, hF.mulVec_one_eq_zero h1, smul_zero]
    rwa [hlast, hDc, Matrix.mulVec_zero, sub_zero] at hadj
  have hV0 : Differentiable ℝ (0 : ℝ → ℝ) := differentiable_const 0
  rw [isDiscreteIvpCriticalPoint_physical_iff_of_isFSBPOperator hG hF h1 hid c m hV0
    ti tDoti xi xDoti t x lam]
  refine ⟨ht0, congr_fun hDt 0, hx0, congr_fun hDx 0, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [discreteBvpGradT_zero_potential, hsat_t, hadj_const tDoti, smul_smul]; simp [lam]
  · rw [discreteBvpGradX_zero_potential, hsat_x, hadj_const xDoti]; simp [lam]

/-- **Sharpness witness: necessity of non-zero connecting Lagrange multipliers.** Whenever
$c \neq 0$ and $\dot t_i \neq 0$ on a closed grid with an FSBP operator exact on
$\{1, \mathrm{id}\}$ and differentiable potential $V$ with $V(x_i) = 0$, no physical trajectory
$(\mathbf{t}, \mathbf{x})$ can be a critical point of `discreteIvpAction` with $\lambda = 0$. -/
theorem not_isDiscreteIvpCriticalPoint_zero_lam_of_ne_zero {N : ℕ} [NeZero N]
    {F : Submodule ℝ (ℝ → ℝ)} {γi γf : ℝ} {grid p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsClosedGrid γi γf grid) (hF : IsFSBPOperator F grid p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun s : ℝ ↦ s) ∈ F)
    {c : ℝ} (hc : c ≠ 0) (m : ℝ) {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    (ti : ℝ) {tDoti : ℝ} (htDoti : tDoti ≠ 0) {xi : ℝ} (hVxi : V xi = 0)
    (xDoti : ℝ) (t x : Fin N → ℝ) :
    ¬IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x 0 := by
  intro hcrit
  have hlam4 := lam_four_eq_neg_continuumNoetherCharge_of_physical_critical hG hF h1 hid hV hcrit
  rw [Pi.zero_apply, continuumNoetherCharge_def, effectiveMetricG00_of_apply_eq_zero c m hVxi,
    zero_eq_neg] at hlam4
  exact mul_ne_zero (pow_ne_zero 2 hc) htDoti hlam4

end SaddlePointAndFreeParticle

end Papers.arxiv_2312_09772
