module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: L. Angelani and R. Garra,
"G-fractional diffusion on bounded domains in $\mathbb{R}^d$", arXiv:2301.12501 (v1),
https://arxiv.org/abs/2301.12501 (Fractal Fract. 2023, 7, 235). Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2301_12501/README.md.
-/

public import Papers.arxiv_2301_12501.FirstPassage

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Pi

/-!
# $g$-Fractional Diffusion and First-Passage Processes on Rectangular Domains

Specializes the general spectral representation and first-passage formulas of
`arXiv:2301.12501v1` (Section 4, Eqs. (4.1)–(4.11) and Figure 1) to open rectangular boxes
$\Omega = \prod_{i=1}^{d+1} (0, L_i) \subset \mathbb{R}^{d+1}$ with absorbing Dirichlet boundaries.

## Main declarations

* `Papers.arxiv_2301_12501.rectBox`, `Papers.arxiv_2301_12501.rectBoxEigenvalue`,
  `Papers.arxiv_2301_12501.rectBoxEigenbasis`,
  `Papers.arxiv_2301_12501.isDirichletLaplacianEigenbasis_rectBoxEigenbasis`: open rectangular box
  $\prod_i (0, L_i)$, separable Dirichlet eigenvalues
  $\lambda_n = \sum_{i=1}^{d+1} \pi^2 (n_i + 1)^2 / L_i^2$, and orthonormal sine eigenbasis.
* `Papers.arxiv_2301_12501.hasSum_dirichletGFractionalEvolution_rectBox`,
  `Papers.arxiv_2301_12501.dirichletGFractionalEvolution_rectBox_eq_tsum`: exact spectral
  series solution on a rectangular box.
* `Papers.arxiv_2301_12501.rectBoxPointEvolution`,
  `Papers.arxiv_2301_12501.summable_rectBoxPointEvolution_1d`: point-source Green's-function
  series $u(\mathbf{r}, t)$ for $u_0(\mathbf{r}) = \delta(\mathbf{r} - \mathbf{r}_0)$ and
  absolute convergence for $t > 0$ in dimension $d + 1 = 1$.
* `Papers.arxiv_2301_12501.modeIntegral_rectBoxEigenbasis`: exact product evaluation of spatial
  mode integrals $\Phi_n = \int_\Omega \phi_n(\mathbf{r})\,d\mathbf{r}$, yielding
  $\prod_i 2\sqrt{2 L_i} / (\pi(n_i + 1))$ when every $n_i + 1$ is odd ($n_i$ even) and $0$
  otherwise.
* `Papers.arxiv_2301_12501.rectBoxPointSurvivalProb`,
  `Papers.arxiv_2301_12501.summable_rectBoxPointSurvivalProb_series`,
  `Papers.arxiv_2301_12501.hasDerivAt_rectBoxPointSurvivalProb`,
  `Papers.arxiv_2301_12501.neg_deriv_rectBoxPointSurvivalProb_eq_rectBoxPointFptd`:
  point-source rectangular survival probability, term-by-term time differentiability for $t > 0$,
  and recovery of Eq. (4.11) via $\varphi_{\mathrm{rect}}(t) =
  -\frac{d}{dt}\mathbb{P}_{\mathrm{rect}}(t)$.
* `Papers.arxiv_2301_12501.fptd_rectBox_eq_odd_tsum`,
  `Papers.arxiv_2301_12501.rectBoxPointFptd`,
  `Papers.arxiv_2301_12501.summable_rectBoxPointFptd_series`: odd-mode FPTD series for general
  $u_0 \in L^2(\Omega)$ and for a $\delta(\mathbf{r} - \mathbf{r}_0)$ source.
* `Papers.arxiv_2301_12501.erdelyiKoberSquareFptd`,
  `Papers.arxiv_2301_12501.tendsto_erdelyiKoberSquareFptd_mul_rpow_atTop`,
  `Papers.arxiv_2301_12501.rectBox_principal_asymptotic_coeff_pos`: two-dimensional unit-square
  Erdélyi–Kober ($g(t) = t^2$) FPTD with power-law decay exponent $\delta = 1 + 2\alpha$
  (Figure 1), and positivity of the asymptotic FPTD prefactor for the principal mode.

## Source correspondence

* Section 4 (`Angelani_Garra.tex`, lines 215–317): `rectBox`,
  `rectBoxEigenvalue`, `rectBoxEigenbasis`, `isDirichletLaplacianEigenbasis_rectBoxEigenbasis`,
  `hasSum_dirichletGFractionalEvolution_rectBox`, `rectBoxPointEvolution`,
  `summable_rectBoxPointEvolution_1d`, `modeIntegral_rectBoxEigenbasis`,
  `rectBoxPointSurvivalProb`, `summable_rectBoxPointSurvivalProb_series`,
  `hasDerivAt_rectBoxPointSurvivalProb`,
  `neg_deriv_rectBoxPointSurvivalProb_eq_rectBoxPointFptd`, `fptd_rectBox_eq_odd_tsum`,
  `rectBoxPointFptd`, `summable_rectBoxPointFptd_series`, `erdelyiKoberSquareFptd`,
  `tendsto_erdelyiKoberSquareFptd_mul_rpow_atTop`, `rectBox_principal_asymptotic_coeff_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12501

noncomputable section

open Bornology Filter MeasureTheory Set TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Section 1: Rectangular Box Domain, Separable Eigenvalues, and Sine Eigenbasis -/

/-- Open rectangular box $\Omega = \prod_{i=1}^{d+1} (0, L_i) \subset \mathbb{R}^{d+1}$
(`Angelani_Garra.tex`, Section 4, line 215). -/
def rectBox {d : ℕ} (L : Fin (d + 1) → ℝ) : Opens (EuclideanSpace ℝ (Fin (d + 1))) :=
  openBox (fun _ ↦ 0) L

/-- Definitional unfolding of `Papers.arxiv_2301_12501.rectBox`. -/
lemma rectBox_def {d : ℕ} (L : Fin (d + 1) → ℝ) :
    rectBox L = openBox (fun _ ↦ 0) L := by
  rw [rectBox]

/-- Every rectangular box `rectBox L` is bounded in $\mathbb{R}^{d+1}$. -/
theorem rectBox_isBounded {d : ℕ} (L : Fin (d + 1) → ℝ) :
    IsBounded (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
  isBounded_openBox (fun _ ↦ 0) L

/-- Every rectangular box `rectBox L` with strictly positive side lengths $L_i > 0$ is nonempty. -/
theorem rectBox_nonempty {d : ℕ} {L : Fin (d + 1) → ℝ} (hL : ∀ i, 0 < L i) :
    (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty :=
  (nonempty_openBox_iff (fun _ ↦ 0) L).mpr hL

/-- Separable Dirichlet Laplacian eigenvalue
$\lambda_k = \sum_{i=1}^{d+1} \pi^2 (k_i + 1)^2 / L_i^2$ on `rectBox L`, indexed by
$k : \mathrm{Fin}(d + 1) \to \mathbb{N}$ (frequencies $n_i = k_i + 1 \ge 1$; `Angelani_Garra.tex`,
Eqs. (4.2)–(4.3) `\label{eigenval}`). -/
def rectBoxEigenvalue {d : ℕ} (L : Fin (d + 1) → ℝ) (k : Fin (d + 1) → ℕ) : ℝ :=
  openBoxDirichletEigenvalue (fun _ ↦ 0) L k

/-- Definitional unfolding of `Papers.arxiv_2301_12501.rectBoxEigenvalue`. -/
lemma rectBoxEigenvalue_def {d : ℕ} (L : Fin (d + 1) → ℝ) (k : Fin (d + 1) → ℕ) :
    rectBoxEigenvalue L k = openBoxDirichletEigenvalue (fun _ ↦ 0) L k := by
  rw [rectBoxEigenvalue]

/-- Explicit sum-of-squares formula $\lambda_k = \sum_{i=1}^{d+1} \pi^2 (k_i + 1)^2 / L_i^2$
(`Angelani_Garra.tex`, Eqs. (4.2)–(4.3)). -/
theorem rectBoxEigenvalue_eq_sum {d : ℕ} (L : Fin (d + 1) → ℝ) (k : Fin (d + 1) → ℕ) :
    rectBoxEigenvalue L k =
      ∑ i : Fin (d + 1), π ^ 2 * ((k i + 1 : ℕ) : ℝ) ^ 2 / (L i) ^ 2 := by
  rw [rectBoxEigenvalue_def, openBoxDirichletEigenvalue_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_zero, div_pow, mul_pow]
  ring

/-- Every rectangular Dirichlet eigenvalue is strictly positive when $L_i > 0$. -/
theorem rectBoxEigenvalue_pos {d : ℕ} {L : Fin (d + 1) → ℝ} (hL : ∀ i, 0 < L i)
    (k : Fin (d + 1) → ℕ) :
    0 < rectBoxEigenvalue L k :=
  openBoxDirichletEigenvalue_pos hL k

/-- Every rectangular Dirichlet eigenvalue dominates the principal mode $k = 0$ ($n_i = 1$). -/
theorem rectBoxEigenvalue_ge_principal {d : ℕ} {L : Fin (d + 1) → ℝ} (hL : ∀ i, 0 < L i)
    (k : Fin (d + 1) → ℕ) :
    rectBoxEigenvalue L 0 ≤ rectBoxEigenvalue L k := by
  rw [rectBoxEigenvalue_eq_sum, rectBoxEigenvalue_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hLi2 : 0 < (L i) ^ 2 := sq_pos_of_pos (hL i)
  refine div_le_div_of_nonneg_right ?_ hLi2.le
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg π)
  have h1 : (((0 : Fin (d + 1) → ℕ) i + 1 : ℕ) : ℝ) = 1 := by simp
  have hle : (1 : ℝ) ≤ ((k i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  nlinarith

/-- Canonical $L^2$-orthonormal sine eigenbasis on `rectBox L` (`Angelani_Garra.tex`, Eqs.
(4.1) & (4.3)). -/
def rectBoxEigenbasis {d : ℕ} {L : Fin (d + 1) → ℝ} (hL : ∀ i, 0 < L i) :
    HilbertBasis (Fin (d + 1) → ℕ) ℝ
      (Lp ℝ 2 (volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :=
  openBoxSineHilbertBasis hL

/-- Almost-everywhere product sine formula
$\phi_k(\mathbf{r}) = \prod_{i=1}^{d+1} \sqrt{2 / L_i} \sin(\pi(k_i + 1) x_i / L_i)$
(`Angelani_Garra.tex`, Eqs. (4.1) & (4.3)). -/
theorem coeFn_rectBoxEigenbasis {d : ℕ} {L : Fin (d + 1) → ℝ} (hL : ∀ i, 0 < L i)
    (k : Fin (d + 1) → ℕ) :
    ⇑(rectBoxEigenbasis hL k) =ᵐ[volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ ∏ i : Fin (d + 1),
        Real.sqrt (2 / L i) * Real.sin (π * ((k i + 1 : ℕ) : ℝ) * x i / L i) := by
  have h := coeFn_openBoxSineHilbertBasis hL k
  filter_upwards [h] with x hx
  change ((openBoxSineHilbertBasis hL) k) x = _
  rw [hx, normalizedBoxSineMode_apply, boxSineMode_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [sub_zero]
  ring_nf

/-- `rectBoxEigenbasis hL` is a weak $H^1_0$ Dirichlet Laplacian eigenbasis on `rectBox L` with
eigenvalues `rectBoxEigenvalue L`. -/
theorem isDirichletLaplacianEigenbasis_rectBoxEigenbasis {d : ℕ} {L : Fin (d + 1) → ℝ}
    (hL : ∀ i, 0 < L i) :
    IsDirichletLaplacianEigenbasis (rectBoxEigenbasis hL) (rectBoxEigenvalue L) :=
  isDirichletLaplacianEigenbasis_openBoxSineHilbertBasis hL

/-- **Spectral series solution on a rectangular domain** (`Angelani_Garra.tex`, Eq. (4.4)
`\label{urt1}`) for arbitrary initial datum $u_0 \in L^2(\Omega)$. -/
theorem hasSum_dirichletGFractionalEvolution_rectBox {d : ℕ} {L : Fin (d + 1) → ℝ}
    (hL : ∀ i, 0 < L i) {α D : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hgt : 0 ≤ g t)
    (u₀ : Lp ℝ 2 (volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    HasSum (fun k : Fin (d + 1) → ℕ ↦
        Real.mittagLefflerOne α (-(rectBoxEigenvalue L k * D * g t ^ α)) •
          ⟪rectBoxEigenbasis hL k, u₀⟫_ℝ • rectBoxEigenbasis hL k)
      (dirichletGFractionalEvolution (rectBox L) α D g u₀ t) :=
  hasSum_dirichletGFractionalEvolution (rectBox_isBounded L) (rectBox_nonempty hL)
    (isDirichletLaplacianEigenbasis_rectBoxEigenbasis hL) hα0 hα1 hD hgt u₀

/-- `tsum` spectral expansion of `dirichletGFractionalEvolution` on `rectBox L`
(`Angelani_Garra.tex`, Eq. (4.4) `\label{urt1}`). -/
theorem dirichletGFractionalEvolution_rectBox_eq_tsum {d : ℕ} {L : Fin (d + 1) → ℝ}
    (hL : ∀ i, 0 < L i) {α D : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hgt : 0 ≤ g t)
    (u₀ : Lp ℝ 2 (volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    dirichletGFractionalEvolution (rectBox L) α D g u₀ t =
      ∑' k : Fin (d + 1) → ℕ,
        Real.mittagLefflerOne α (-(rectBoxEigenvalue L k * D * g t ^ α)) •
          ⟪rectBoxEigenbasis hL k, u₀⟫_ℝ • rectBoxEigenbasis hL k :=
  (hasSum_dirichletGFractionalEvolution_rectBox hL hα0 hα1 hD hgt u₀).tsum_eq.symm

/-- **Point-source rectangular evolution series** (`Angelani_Garra.tex`, Eq. (4.7) `\label{urt2}`)
for a localized initial condition $u_0(\mathbf{r}) = \delta(\mathbf{r} - \mathbf{r}_0)$ on
$\prod_{i=1}^{d+1} (0, L_i)$:
$u(\mathbf{r}, t) = \sum_{k : \mathrm{Fin}(d+1) \to \mathbb{N}}
\left(\prod_{i=1}^{d+1} \frac{2}{L_i} \sin(\pi(k_i + 1) r_{0,i} / L_i)
\sin(\pi(k_i + 1) x_i / L_i)\right) E_\alpha(-\lambda_k D g(t)^\alpha)$. -/
def rectBoxPointEvolution {d : ℕ} (L : Fin (d + 1) → ℝ) (α D : ℝ) (g : ℝ → ℝ)
    (r₀ x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : ℝ :=
  ∑' k : Fin (d + 1) → ℕ,
    (∏ i : Fin (d + 1),
      (2 / L i) * Real.sin (π * ((k i + 1 : ℕ) : ℝ) * r₀ i / L i) *
        Real.sin (π * ((k i + 1 : ℕ) : ℝ) * x i / L i)) *
      Real.mittagLefflerOne α (-(rectBoxEigenvalue L k * D * g t ^ α))

/-- Definitional unfolding of `Papers.arxiv_2301_12501.rectBoxPointEvolution`. -/
lemma rectBoxPointEvolution_def {d : ℕ} (L : Fin (d + 1) → ℝ) (α D : ℝ) (g : ℝ → ℝ)
    (r₀ x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    rectBoxPointEvolution L α D g r₀ x t =
      ∑' k : Fin (d + 1) → ℕ,
        (∏ i : Fin (d + 1),
          (2 / L i) * Real.sin (π * ((k i + 1 : ℕ) : ℝ) * r₀ i / L i) *
            Real.sin (π * ((k i + 1 : ℕ) : ℝ) * x i / L i)) *
          Real.mittagLefflerOne α (-(rectBoxEigenvalue L k * D * g t ^ α)) := by
  rw [rectBoxPointEvolution]

/-- Absolute summability of the one-dimensional ($d = 0$) point-source Green's-function series
in Eq. (4.7) for every $t > 0$. -/
theorem summable_rectBoxPointEvolution_1d {L : Fin 1 → ℝ} (hL : 0 < L 0)
    {α D t : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (ht : 0 < t)
    (hg : IsAdmissibleScale g) (r₀ x : EuclideanSpace ℝ (Fin 1)) :
    Summable fun k : Fin 1 → ℕ ↦
      (∏ i : Fin 1,
        (2 / L i) * Real.sin (π * ((k i + 1 : ℕ) : ℝ) * r₀ i / L i) *
          Real.sin (π * ((k i + 1 : ℕ) : ℝ) * x i / L i)) *
        Real.mittagLefflerOne α (-(rectBoxEigenvalue L k * D * g t ^ α)) := by
  obtain ⟨C_ml, hC_ml, hml_bd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0
    (by linarith : α < 2) 1
  have hgt : 0 < g t := hg.pos_of_pos ht
  have hL_all : ∀ i : Fin 1, 0 < L i := fun i ↦ by fin_cases i; exact hL
  let C₀ : ℝ := (2 / L 0) * C_ml * (L 0) ^ 2 / (π ^ 2 * D * g t ^ α)
  have h1d : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective
      (fun a b h ↦ Nat.succ.inj h)
  have hdom_sum : Summable fun k : Fin 1 → ℕ ↦ C₀ * ((k 0 + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
    ((h1d.comp_injective (fun k₁ k₂ h ↦ funext fun i ↦ by fin_cases i; exact h)).mul_left C₀)
  refine Summable.of_norm_bounded hdom_sum fun k ↦ ?_
  have hlam_eq : rectBoxEigenvalue L k = π ^ 2 * ((k 0 + 1 : ℕ) : ℝ) ^ 2 / (L 0) ^ 2 := by
    rw [rectBoxEigenvalue_eq_sum, Fin.sum_univ_one]
  have hlam_pos : 0 < rectBoxEigenvalue L k := rectBoxEigenvalue_pos hL_all k
  have hξ : 0 ≤ rectBoxEigenvalue L k * D * g t ^ α :=
    mul_nonneg (mul_nonneg hlam_pos.le hD.le) (Real.rpow_nonneg hgt.le α)
  have hml_le : |Real.mittagLefflerOne α (-(rectBoxEigenvalue L k * D * g t ^ α))| ≤
      C_ml / (rectBoxEigenvalue L k * D * g t ^ α) := by
    rw [Real.mittagLefflerOne_def]
    refine (hml_bd _ hξ).trans ?_
    exact div_le_div_of_nonneg_left hC_ml.le (by positivity) (by linarith)
  have hprod_le : |∏ i : Fin 1,
      (2 / L i) * Real.sin (π * ((k i + 1 : ℕ) : ℝ) * r₀ i / L i) *
        Real.sin (π * ((k i + 1 : ℕ) : ℝ) * x i / L i)| ≤ 2 / L 0 := by
    rw [Fin.prod_univ_one, abs_mul, abs_mul, abs_of_pos (div_pos two_pos hL)]
    calc (2 / L 0) * |Real.sin (π * ((k 0 + 1 : ℕ) : ℝ) * r₀ 0 / L 0)| *
            |Real.sin (π * ((k 0 + 1 : ℕ) : ℝ) * x 0 / L 0)|
        ≤ (2 / L 0) * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = 2 / L 0 := by ring
  rw [Real.norm_eq_abs, abs_mul]
  calc |∏ i : Fin 1,
          (2 / L i) * Real.sin (π * ((k i + 1 : ℕ) : ℝ) * r₀ i / L i) *
            Real.sin (π * ((k i + 1 : ℕ) : ℝ) * x i / L i)| *
          |Real.mittagLefflerOne α (-(rectBoxEigenvalue L k * D * g t ^ α))|
      ≤ (2 / L 0) * (C_ml / (rectBoxEigenvalue L k * D * g t ^ α)) :=
        mul_le_mul hprod_le hml_le (abs_nonneg _) (by positivity)
    _ = C₀ * ((k 0 + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
        rw [hlam_eq, Real.rpow_neg (by positivity), Real.rpow_two]
        dsimp only [C₀]
        have : 0 < g t ^ α := Real.rpow_pos_of_pos hgt α
        field_simp [hL.ne', Real.pi_ne_zero, hD.ne', this.ne']

/-! ### Section 2: Spatial Mode Integrals $\Phi_n$ on a Rectangular Box -/

/-- One-dimensional spatial mode integral
$\Phi_{k_i + 1}^{(i)} = \int_0^{L_i} \sqrt{2 / L_i} \sin(\pi(k_i + 1) x / L_i)\,dx$, which
equals $2\sqrt{2 L_i} / (\pi(k_i + 1))$ when $k_i$ is even ($n_i = k_i + 1$ odd) and $0$ when
$k_i$ is odd ($n_i$ even) (`Angelani_Garra.tex`, Eqs. (4.9)–(4.10)). -/
def rectBoxOneDimModeIntegral (Lᵢ : ℝ) (kᵢ : ℕ) : ℝ :=
  if Even kᵢ then 2 * Real.sqrt (2 * Lᵢ) / (π * ((kᵢ + 1 : ℕ) : ℝ)) else 0

private lemma integral_Ioo_oneDimSineMode {Lᵢ : ℝ} (hLᵢ : 0 < Lᵢ) (kᵢ : ℕ) :
    ∫ x in Ioo 0 Lᵢ, Real.sqrt (2 / Lᵢ) * Real.sin (π * ((kᵢ + 1 : ℕ) : ℝ) * x / Lᵢ) =
      rectBoxOneDimModeIntegral Lᵢ kᵢ := by
  let c : ℝ := π * ((kᵢ + 1 : ℕ) : ℝ) / Lᵢ
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero (by positivity)) hLᵢ.ne'
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hLᵢ.le]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) Lᵢ,
      HasDerivAt (fun y : ℝ ↦ -(Real.cos (c * y) / c))
        (Real.sin (π * ((kᵢ + 1 : ℕ) : ℝ) * x / Lᵢ)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.cos (c * y)) (-Real.sin (c * x) * c) x :=
      (Real.hasDerivAt_cos (c * x)).comp x h1
    refine ((h2.div_const c).neg).congr_deriv ?_
    have hcx : c * x = π * ((kᵢ + 1 : ℕ) : ℝ) * x / Lᵢ := by
      dsimp only [c]
      ring
    rw [hcx]
    field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 Lᵢ)]
  simp only [mul_zero, Real.cos_zero]
  have hcos : Real.cos (c * Lᵢ) = (-1 : ℝ) ^ (kᵢ + 1) := by
    have hcL : c * Lᵢ = ((kᵢ + 1 : ℕ) : ℝ) * π := by
      dsimp only [c]
      field_simp [hLᵢ.ne']
    rw [hcL, Real.cos_nat_mul_pi]
  rw [hcos]
  rcases Nat.even_or_odd kᵢ with heven | hodd
  · obtain ⟨m, rfl⟩ := heven
    have hpow : (-1 : ℝ) ^ (m + m + 1) = -1 := by
      rw [show m + m + 1 = 2 * m + 1 by ring, pow_add, pow_mul]
      norm_num
    rw [hpow]
    simp only [rectBoxOneDimModeIntegral, show Even (m + m) from ⟨m, rfl⟩, ↓reduceIte]
    have hsqrt : Real.sqrt (2 / Lᵢ) * Lᵢ = Real.sqrt (2 * Lᵢ) := by
      rw [Real.sqrt_div zero_le_two, div_mul_eq_mul_div,
        div_eq_iff (Real.sqrt_ne_zero'.mpr hLᵢ), Real.sqrt_mul zero_le_two, mul_assoc,
        Real.mul_self_sqrt hLᵢ.le]
    dsimp only [c]
    calc Real.sqrt (2 / Lᵢ) *
            (-(-1 / (π * ((m + m + 1 : ℕ) : ℝ) / Lᵢ)) -
              -(1 / (π * ((m + m + 1 : ℕ) : ℝ) / Lᵢ)))
        = 2 * (Real.sqrt (2 / Lᵢ) * Lᵢ) / (π * ((m + m + 1 : ℕ) : ℝ)) := by
          field_simp [Real.pi_ne_zero, hLᵢ.ne']
          ring
      _ = 2 * Real.sqrt (2 * Lᵢ) / (π * ((m + m + 1 : ℕ) : ℝ)) := by rw [hsqrt]
  · obtain ⟨m, rfl⟩ := hodd
    have hpow : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
      norm_num
    rw [hpow]
    simp only [rectBoxOneDimModeIntegral, Nat.not_even_two_mul_add_one, ↓reduceIte]
    ring

/-- **Product evaluation of rectangular spatial mode integrals** (`Angelani_Garra.tex`, Eqs.
(4.8)–(4.10)): $\Phi_k = \prod_{i=1}^{d+1} \Phi_{k_i + 1}^{(i)}$. -/
theorem modeIntegral_rectBoxEigenbasis {d : ℕ} {L : Fin (d + 1) → ℝ} (hL : ∀ i, 0 < L i)
    (k : Fin (d + 1) → ℕ) :
    modeIntegral (rectBoxEigenbasis hL k) =
      ∏ i : Fin (d + 1), rectBoxOneDimModeIntegral (L i) (k i) := by
  rw [modeIntegral_def]
  have hae : ∫ x in (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      rectBoxEigenbasis hL k x =
      ∫ x in (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ∏ i : Fin (d + 1),
          Real.sqrt (2 / L i) * Real.sin (π * ((k i + 1 : ℕ) : ℝ) * x i / L i) :=
    integral_congr_ae (coeFn_rectBoxEigenbasis hL k)
  rw [hae]
  have hpre : (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm ⁻¹'
      (univ.pi fun i ↦ Ioo 0 (L i)) =
      (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    ext x
    simp [rectBox]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
      (volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))))
      (Measure.pi fun i ↦ volume.restrict (Ioo 0 (L i))) := by
    rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin (d + 1))).restrict_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  have hpi : ∫ x in (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      (∏ i : Fin (d + 1),
        Real.sqrt (2 / L i) * Real.sin (π * ((k i + 1 : ℕ) : ℝ) * x i / L i)) =
      ∫ y : Fin (d + 1) → ℝ,
        (∏ i : Fin (d + 1),
          Real.sqrt (2 / L i) * Real.sin (π * ((k i + 1 : ℕ) : ℝ) * y i / L i))
        ∂(Measure.pi fun i ↦ volume.restrict (Ioo 0 (L i))) :=
    hmp.integral_comp' (fun y : Fin (d + 1) → ℝ ↦ ∏ i : Fin (d + 1),
      Real.sqrt (2 / L i) * Real.sin (π * ((k i + 1 : ℕ) : ℝ) * y i / L i))
  rw [hpi]
  have hsigma : ∀ i : Fin (d + 1), SigmaFinite (volume.restrict (Ioo 0 (L i))) :=
    fun _ ↦ inferInstance
  rw [integral_fintype_prod_eq_prod
    (f := fun i (yi : ℝ) ↦
      Real.sqrt (2 / L i) * Real.sin (π * ((k i + 1 : ℕ) : ℝ) * yi / L i))]
  refine Finset.prod_congr rfl fun i _ ↦ integral_Ioo_oneDimSineMode (hL i) (k i)

/-- Vanishing of $\Phi_k$ whenever at least one frequency $n_i = k_i + 1$ is even
(`¬ Even (k i)`). -/
theorem modeIntegral_rectBoxEigenbasis_eq_zero_of_not_even {d : ℕ} {L : Fin (d + 1) → ℝ}
    (hL : ∀ i, 0 < L i) {k : Fin (d + 1) → ℕ} (hk : ∃ i, ¬ Even (k i)) :
    modeIntegral (rectBoxEigenbasis hL k) = 0 := by
  rw [modeIntegral_rectBoxEigenbasis]
  obtain ⟨i, hi⟩ := hk
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [rectBoxOneDimModeIntegral, hi]

/-- Explicit product formula for $\Phi_{2m}$ (all-odd frequencies $n_i = 2m_i + 1$). -/
theorem modeIntegral_rectBoxEigenbasis_two_mul {d : ℕ} {L : Fin (d + 1) → ℝ}
    (hL : ∀ i, 0 < L i) (m : Fin (d + 1) → ℕ) :
    modeIntegral (rectBoxEigenbasis hL (fun i ↦ 2 * m i)) =
      ∏ i : Fin (d + 1), 2 * Real.sqrt (2 * L i) / (π * ((2 * m i + 1 : ℕ) : ℝ)) := by
  rw [modeIntegral_rectBoxEigenbasis]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [rectBoxOneDimModeIntegral]

/-! ### Section 3: Odd-Mode FPTD Series and 2D Erdélyi–Kober Square-Box Example -/

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma summable_fin_prod {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (ha : Summable a) :
    ∀ n : ℕ, Summable fun m : Fin n → ℕ ↦ ∏ i : Fin n, a (m i)
  | 0 => Summable.of_finite
  | n + 1 => by
    have hrec := summable_fin_prod ha0 ha n
    have hpair : Summable fun p : ℕ × (Fin n → ℕ) ↦ a p.1 * ∏ j : Fin n, a (p.2 j) :=
      ha.mul_of_nonneg hrec ha0 fun m ↦ Finset.prod_nonneg fun j _ ↦ ha0 (m j)
    have hg_inj : Function.Injective
        (fun m : Fin (n + 1) → ℕ ↦ (m 0, fun j : Fin n ↦ m j.succ)) := by
      intro m₁ m₂ h
      funext i
      refine Fin.cases ?_ ?_ i
      · exact congrArg Prod.fst h
      · intro j
        exact congrFun (congrArg Prod.snd h) j
    exact (hpair.comp_injective hg_inj).congr fun m ↦ (Fin.prod_univ_succ fun i ↦ a (m i)).symm

private lemma summable_odd_sinProd_div_eigenvalue {d : ℕ} {L : Fin (d + 1) → ℝ}
    (hL : ∀ i, 0 < L i) (r₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    Summable fun m : Fin (d + 1) → ℕ ↦
      |∏ i : Fin (d + 1),
        Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)| /
        rectBoxEigenvalue L (fun i ↦ 2 * m i) := by
  let L_max : ℝ := Finset.univ.sup' Finset.univ_nonempty L
  have hL_max : 0 < L_max := lt_of_lt_of_le (hL 0) (Finset.le_sup' L (Finset.mem_univ 0))
  let p : ℝ := 1 + 2 / ((d + 1 : ℕ) : ℝ)
  have hp : 1 < p := by
    dsimp only [p]
    have : 0 < 2 / ((d + 1 : ℕ) : ℝ) := by positivity
    linarith
  let C₀ : ℝ := L_max ^ 2 / (((d + 1 : ℕ) : ℝ) * π ^ 2)
  have h1d : Summable fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ) ^ (-p) := by
    have hsum : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p) :=
      (Real.summable_nat_rpow.mpr (by linarith)).comp_injective (fun a b h ↦ Nat.succ.inj h)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)
  have hprod_sum : Summable fun m : Fin (d + 1) → ℕ ↦
      C₀ * ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (-p) :=
    (summable_fin_prod (fun _ ↦ by positivity) h1d (d + 1)).mul_left C₀
  refine Summable.of_nonneg_of_le
    (fun m ↦ div_nonneg (abs_nonneg _) (rectBoxEigenvalue_pos hL _).le) (fun m ↦ ?_) hprod_sum
  have hlam_pos : 0 < rectBoxEigenvalue L (fun i ↦ 2 * m i) := rectBoxEigenvalue_pos hL _
  have hprod_le : |∏ i : Fin (d + 1),
      Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)| ≤
      ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ)⁻¹ := by
    rw [Finset.abs_prod]
    exact prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      rw [abs_div, Nat.abs_cast, ← one_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Nat.cast_nonneg _)
  have hamgm : (((d + 1 : ℕ) : ℝ) * π ^ 2 / L_max ^ 2) *
      ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ)) ≤
      rectBoxEigenvalue L (fun i ↦ 2 * m i) := by
    let w : Fin (d + 1) → ℝ := fun _ ↦ (((d + 1 : ℕ) : ℝ))⁻¹
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ w i := fun _ _ ↦ by positivity
    have hw_sum : ∑ i : Fin (d + 1), w i = 1 := by
      simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by positivity)
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w
      (fun i ↦ ((2 * m i + 1 : ℕ) : ℝ) ^ (2 : ℝ)) hw_nn hw_sum
      (fun _ _ ↦ by positivity)
    have hgm_prod : ∏ i : Fin (d + 1), (((2 * m i + 1 : ℕ) : ℝ) ^ (2 : ℝ)) ^ w i =
        ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (by positivity)]
      congr 1
    rw [hgm_prod] at hgm
    have hsum_le : ((d + 1 : ℕ) : ℝ) *
        ∑ i : Fin (d + 1), w i * ((2 * m i + 1 : ℕ) : ℝ) ^ (2 : ℝ) =
        ∑ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, Real.rpow_two]
    have hlam_low : (π ^ 2 / L_max ^ 2) * ∑ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ 2 ≤
        rectBoxEigenvalue L (fun i ↦ 2 * m i) := by
      rw [rectBoxEigenvalue_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hLi_le : (L i) ^ 2 ≤ L_max ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_pos (hL i), abs_of_pos hL_max]
        exact Finset.le_sup' L (Finset.mem_univ i)
      calc (π ^ 2 / L_max ^ 2) * ((2 * m i + 1 : ℕ) : ℝ) ^ 2
          = π ^ 2 * ((2 * m i + 1 : ℕ) : ℝ) ^ 2 / L_max ^ 2 := by ring
        _ ≤ π ^ 2 * ((2 * m i + 1 : ℕ) : ℝ) ^ 2 / (L i) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (hL i)) hLi_le
    calc (((d + 1 : ℕ) : ℝ) * π ^ 2 / L_max ^ 2) *
            ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ))
        = (π ^ 2 / L_max ^ 2) * (((d + 1 : ℕ) : ℝ) *
            ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ))) := by ring
      _ ≤ (π ^ 2 / L_max ^ 2) * (((d + 1 : ℕ) : ℝ) *
            ∑ i : Fin (d + 1), w i * ((2 * m i + 1 : ℕ) : ℝ) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgm (by positivity)) (by positivity)
      _ = (π ^ 2 / L_max ^ 2) * ∑ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ 2 := by
          rw [hsum_le]
      _ ≤ rectBoxEigenvalue L (fun i ↦ 2 * m i) := hlam_low
  have hprod_pos : 0 < ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ)) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  have hlow_pos : 0 < (((d + 1 : ℕ) : ℝ) * π ^ 2 / L_max ^ 2) *
      ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ)) := by positivity
  calc |∏ i : Fin (d + 1),
          Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)| /
          rectBoxEigenvalue L (fun i ↦ 2 * m i)
      ≤ (∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ)⁻¹) /
          ((((d + 1 : ℕ) : ℝ) * π ^ 2 / L_max ^ 2) *
            ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ))) :=
        div_le_div₀ (by positivity) hprod_le hlow_pos hamgm
    _ = C₀ * ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (-p) := by
        dsimp only [C₀]
        rw [div_eq_mul_inv, mul_inv, inv_div, ← Finset.prod_inv_distrib, ← mul_assoc,
          mul_comm (∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ)⁻¹), mul_assoc,
          ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [p]
        rw [← Real.rpow_neg (by positivity), ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
        congr 1
        ring

/-- **Point-source rectangular survival probability** (`Angelani_Garra.tex`, Eqs. (4.8)–(4.11)),
obtained by integrating the point-source spectral expansion (Eq. (4.7)) over
$\Omega = \prod_{i=1}^{d+1} (0, L_i)$:
$\mathbb{P}_{\mathrm{rect}}(t) = \frac{2^{2(d+1)}}{\pi^{d+1}}
\sum_{m : \mathrm{Fin}(d+1) \to \mathbb{N}}
\left(\prod_{i=1}^{d+1} \frac{\sin(\pi(2m_i+1) r_{0,i} / L_i)}{2m_i + 1}\right)
E_\alpha(-\lambda_{2m} D g(t)^\alpha)$. -/
def rectBoxPointSurvivalProb {d : ℕ} (L : Fin (d + 1) → ℝ) (α D : ℝ) (g : ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : ℝ :=
  (2 ^ (2 * (d + 1)) / π ^ (d + 1)) *
    ∑' m : Fin (d + 1) → ℕ,
      (∏ i : Fin (d + 1),
        Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)) *
        Real.mittagLefflerOne α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α))

/-- Definitional unfolding of `Papers.arxiv_2301_12501.rectBoxPointSurvivalProb`. -/
lemma rectBoxPointSurvivalProb_def {d : ℕ} (L : Fin (d + 1) → ℝ) (α D : ℝ) (g : ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    rectBoxPointSurvivalProb L α D g r₀ t =
      (2 ^ (2 * (d + 1)) / π ^ (d + 1)) *
        ∑' m : Fin (d + 1) → ℕ,
          (∏ i : Fin (d + 1),
            Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)) *
            Real.mittagLefflerOne α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α)) := by
  rw [rectBoxPointSurvivalProb]

/-- Unconditional absolute summability of the point-source rectangular survival probability series
for every $t > 0$ and every dimension $d + 1 \ge 1$. -/
theorem summable_rectBoxPointSurvivalProb_series {d : ℕ} {L : Fin (d + 1) → ℝ}
    (hL : ∀ i, 0 < L i) {α D t : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D)
    (ht : 0 < t) (hg : IsAdmissibleScale g) (r₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    Summable fun m : Fin (d + 1) → ℕ ↦
      (∏ i : Fin (d + 1),
        Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)) *
        Real.mittagLefflerOne α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α)) := by
  obtain ⟨C_ml, hC_ml, hml_bd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0
    (by linarith : α < 2) 1
  have hgt : 0 < g t := hg.pos_of_pos ht
  have hdom : Summable fun m : Fin (d + 1) → ℕ ↦
      (C_ml / (D * g t ^ α)) *
        (|∏ i : Fin (d + 1),
          Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)| /
          rectBoxEigenvalue L (fun i ↦ 2 * m i)) :=
    (summable_odd_sinProd_div_eigenvalue hL r₀).mul_left (C_ml / (D * g t ^ α))
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  have hlam_pos : 0 < rectBoxEigenvalue L (fun i ↦ 2 * m i) := rectBoxEigenvalue_pos hL _
  have hξ : 0 ≤ rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α :=
    mul_nonneg (mul_nonneg hlam_pos.le hD.le) (Real.rpow_nonneg hgt.le α)
  have hml_le : |Real.mittagLefflerOne α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α))| ≤
      C_ml / (rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α) := by
    rw [Real.mittagLefflerOne_def]
    refine (hml_bd _ hξ).trans ?_
    exact div_le_div_of_nonneg_left hC_ml.le (by positivity) (by linarith)
  rw [Real.norm_eq_abs, abs_mul]
  calc |∏ i : Fin (d + 1),
          Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)| *
          |Real.mittagLefflerOne α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α))|
      ≤ |∏ i : Fin (d + 1),
            Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)| *
          (C_ml / (rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α)) :=
        mul_le_mul_of_nonneg_left hml_le (abs_nonneg _)
    _ = (C_ml / (D * g t ^ α)) *
          (|∏ i : Fin (d + 1),
            Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)| /
            rectBoxEigenvalue L (fun i ↦ 2 * m i)) := by ring

/-- **Term-by-term time differentiability of the point-source rectangular survival probability**
for every $t > 0$ (`Angelani_Garra.tex`, Eqs. (4.8)–(4.11)). -/
theorem hasDerivAt_rectBoxPointSurvivalProb {d : ℕ} {L : Fin (d + 1) → ℝ} (hL : ∀ i, 0 < L i)
    {α D t : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (ht : 0 < t)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (r₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    HasDerivAt (rectBoxPointSurvivalProb L α D g r₀)
      (-(2 ^ (2 * (d + 1)) * D * deriv g t * g t ^ (α - 1) / π ^ (d + 1)) *
        ∑' m : Fin (d + 1) → ℕ,
          rectBoxEigenvalue L (fun i ↦ 2 * m i) *
            (∏ i : Fin (d + 1),
              Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)) *
            Real.mittagLeffler α α
              (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α))) t := by
  obtain ⟨C_ml, hC_ml, hml_sq⟩ := Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq hα0 hα1
  let sinProd : (Fin (d + 1) → ℕ) → ℝ := fun m ↦
    ∏ i : Fin (d + 1),
      Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)
  let term : (Fin (d + 1) → ℕ) → ℝ → ℝ := fun m s ↦
    sinProd m *
      Real.mittagLefflerOne α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g s ^ α))
  let dterm : (Fin (d + 1) → ℕ) → ℝ → ℝ := fun m s ↦
    (-D * deriv g s * g s ^ (α - 1)) *
      (rectBoxEigenvalue L (fun i ↦ 2 * m i) * sinProd m *
        Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g s ^ α)))
  have hdterm_eval : ∀ m, ∀ s > 0, HasDerivAt (term m) (dterm m s) s := by
    intro m s hs
    have hd := Real.hasDerivAt_mittagLefflerOne_neg_mul_rpow_comp hα0
      (rectBoxEigenvalue L (fun i ↦ 2 * m i) * D) (hg.pos_of_pos hs) (hg.hasDerivAt hs)
    exact (hd.const_mul (sinProd m)).congr_deriv (by dsimp only [dterm]; ring)
  obtain ⟨a, b, ha0, hst, _⟩ : ∃ a b : ℝ, 0 < a ∧ t ∈ Ioo a b ∧ a < b :=
    ⟨t / 2, t + 1, half_pos ht, ⟨half_lt_self ht, lt_add_one t⟩, by linarith⟩
  obtain ⟨M_dg, hM_dg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_deriv.mono fun r hr ↦ lt_of_lt_of_le ha0 hr.1)
  let B₀ : ℝ := max M_dg 0 * g a ^ (α - 1) * (C_ml / (D * g a ^ (2 * α)))
  let bound : (Fin (d + 1) → ℕ) → ℝ := fun m ↦
    B₀ * (|sinProd m| / rectBoxEigenvalue L (fun i ↦ 2 * m i))
  have hbound : Summable bound := (summable_odd_sinProd_div_eigenvalue hL r₀).mul_left B₀
  have hdom : ∀ (m : Fin (d + 1) → ℕ) (y : ℝ), y ∈ Ioo a b → ‖dterm m y‖ ≤ bound m := by
    intro m y hy
    have hy0 : 0 < y := lt_trans ha0 hy.1
    have hgy : 0 < g y := hg.pos_of_pos hy0
    have hga : 0 < g a := hg.pos_of_pos ha0
    have hga_le : g a ≤ g y :=
      hg.strictMonoOn_Ici.monotoneOn (mem_Ici.mpr ha0.le) (mem_Ici.mpr hy0.le) hy.1.le
    have hgy_rpow : g y ^ (α - 1) ≤ g a ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hga hga_le (by linarith)
    have hdg_bd : deriv g y ≤ max M_dg 0 :=
      (le_abs_self _).trans ((hM_dg y (Ioo_subset_Icc_self hy)).trans (le_max_left _ _))
    have hlam_pos : 0 < rectBoxEigenvalue L (fun i ↦ 2 * m i) := rectBoxEigenvalue_pos hL _
    have hξ : 0 ≤ rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g y ^ α :=
      mul_nonneg (mul_nonneg hlam_pos.le hD.le) (Real.rpow_nonneg hgy.le α)
    have hml_nn : 0 ≤ Real.mittagLeffler α α
        (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g y ^ α)) :=
      (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl hξ).le
    have hml_le : Real.mittagLeffler α α
        (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g y ^ α)) ≤
        C_ml / (rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g y ^ α) ^ 2 := by
      have h1 := hml_sq (rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g y ^ α) hξ
      rw [abs_of_nonneg hml_nn] at h1
      exact h1.trans (div_le_div_of_nonneg_left hC_ml.le (by positivity) (by nlinarith))
    have h2a : (g y ^ α) ^ 2 = g y ^ (2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgy.le]
      congr 1
      ring
    have hlam_ml : D * (rectBoxEigenvalue L (fun i ↦ 2 * m i) *
        Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g y ^ α))) ≤
        (C_ml / (D * g a ^ (2 * α))) * (rectBoxEigenvalue L (fun i ↦ 2 * m i))⁻¹ := by
      calc D * (rectBoxEigenvalue L (fun i ↦ 2 * m i) *
              Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g y ^ α)))
          ≤ D * (rectBoxEigenvalue L (fun i ↦ 2 * m i) *
              (C_ml / (rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g y ^ α) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hml_le hlam_pos.le) hD.le
        _ = (C_ml / (D * g y ^ (2 * α))) * (rectBoxEigenvalue L (fun i ↦ 2 * m i))⁻¹ := by
            rw [mul_pow, mul_pow, h2a]
            field_simp [hlam_pos.ne', hD.ne', (Real.rpow_pos_of_pos hgy (2 * α)).ne']
        _ ≤ (C_ml / (D * g a ^ (2 * α))) * (rectBoxEigenvalue L (fun i ↦ 2 * m i))⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hlam_pos.le)
            refine div_le_div_of_nonneg_left hC_ml.le
              (mul_pos hD (Real.rpow_pos_of_pos hga (2 * α))) ?_
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hga.le hga_le (by linarith)) hD.le
    rw [Real.norm_eq_abs]
    dsimp only [dterm, bound, B₀]
    rw [abs_mul, abs_mul, abs_mul (-D), abs_neg, abs_of_pos hD, abs_of_pos (hg.2.2.2 y hy0),
      abs_of_pos (Real.rpow_pos_of_pos hgy _), abs_mul, abs_mul, abs_of_pos hlam_pos,
      abs_of_nonneg hml_nn]
    calc D * deriv g y * g y ^ (α - 1) *
            (rectBoxEigenvalue L (fun i ↦ 2 * m i) * |sinProd m| *
              Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g y ^ α)))
        = (deriv g y * g y ^ (α - 1) *
            (D * (rectBoxEigenvalue L (fun i ↦ 2 * m i) *
              Real.mittagLeffler α α
                (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g y ^ α))))) *
            |sinProd m| := by ring
      _ ≤ (max M_dg 0 * g a ^ (α - 1) *
            ((C_ml / (D * g a ^ (2 * α))) * (rectBoxEigenvalue L (fun i ↦ 2 * m i))⁻¹)) *
            |sinProd m| := by
          have := hg.2.2.2 y hy0
          have := Real.rpow_pos_of_pos hga α
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hdg_bd hgy_rpow (Real.rpow_nonneg hgy.le _)
              (le_max_right _ _)) hlam_ml (mul_nonneg hD.le (mul_nonneg hlam_pos.le hml_nn))
              (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hga.le _)))
            (abs_nonneg _)
      _ = max M_dg 0 * g a ^ (α - 1) * (C_ml / (D * g a ^ (2 * α))) *
            (|sinProd m| / rectBoxEigenvalue L (fun i ↦ 2 * m i)) := by ring
  have h0_sum : Summable (fun m ↦ term m t) :=
    summable_rectBoxPointSurvivalProb_series hL hα0 hα1 hD ht hg r₀
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hbound isOpen_Ioo isPreconnected_Ioo
    (fun m y hy ↦ hdterm_eval m y (lt_trans ha0 hy.1)) hdom hst h0_sum hst
  have htsum_pull : ∑' m : Fin (d + 1) → ℕ, dterm m t =
      (-D * deriv g t * g t ^ (α - 1)) *
        ∑' m : Fin (d + 1) → ℕ,
          rectBoxEigenvalue L (fun i ↦ 2 * m i) * sinProd m *
            Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α)) := by
    rw [← tsum_mul_left]
  rw [htsum_pull] at hd_tsum
  refine ((hd_tsum.const_mul (2 ^ (2 * (d + 1)) / π ^ (d +
    1))).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (rectBoxPointSurvivalProb_def L α D g r₀ s).symm)
  dsimp only [sinProd]
  ring

/-- **Point-source rectangular FPTD series** (`Angelani_Garra.tex`, Eq. (4.11) `\label{FPTD2}`) for
a localized initial particle at $\mathbf{r}_0 \in \mathbb{R}^{d+1}$ inside
$\prod_{i=1}^{d+1} (0, L_i)$:
$\varphi_{\mathrm{rect}}(t) = \frac{2^{2(d+1)} D g'(t) g(t)^{\alpha - 1}}{\pi^{d+1}}
\sum_{m : \mathrm{Fin}(d+1) \to \mathbb{N}} \lambda_{2m}
\left(\prod_{i=1}^{d+1} \frac{\sin(\pi(2m_i+1) r_{0,i} / L_i)}{2m_i + 1}\right)
E_{\alpha, \alpha}(-\lambda_{2m} D g(t)^\alpha)$. -/
def rectBoxPointFptd {d : ℕ} (L : Fin (d + 1) → ℝ) (α D : ℝ) (g : ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : ℝ :=
  (2 ^ (2 * (d + 1)) * D * deriv g t * g t ^ (α - 1) / π ^ (d + 1)) *
    ∑' m : Fin (d + 1) → ℕ,
      rectBoxEigenvalue L (fun i ↦ 2 * m i) *
        (∏ i : Fin (d + 1),
          Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)) *
        Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α))

/-- **Point-source rectangular FPTD as minus the time derivative of survival probability**
(`Angelani_Garra.tex`, Eq. (4.11) `\label{FPTD2}`):
$-\frac{d}{dt}\mathbb{P}_{\mathrm{rect}}(t) = \varphi_{\mathrm{rect}}(t)$ for every $t > 0$. -/
theorem neg_deriv_rectBoxPointSurvivalProb_eq_rectBoxPointFptd {d : ℕ}
    {L : Fin (d + 1) → ℝ} (hL : ∀ i, 0 < L i) {α D t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (ht : 0 < t)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (r₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    -deriv (rectBoxPointSurvivalProb L α D g r₀) t = rectBoxPointFptd L α D g r₀ t := by
  rw [(hasDerivAt_rectBoxPointSurvivalProb hL hα0 hα1 hD ht hg hg_deriv r₀).deriv,
    rectBoxPointFptd]
  ring

/-- Unconditional absolute summability of the multi-dimensional odd-mode FPTD series in Eq.
(4.11) for every $t > 0$ and every dimension $d + 1 \ge 1$. -/
theorem summable_rectBoxPointFptd_series {d : ℕ} {L : Fin (d + 1) → ℝ} (hL : ∀ i, 0 < L i)
    {α D t : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (ht : 0 < t)
    (hg : IsAdmissibleScale g) (r₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    Summable fun m : Fin (d + 1) → ℕ ↦
      rectBoxEigenvalue L (fun i ↦ 2 * m i) *
        (∏ i : Fin (d + 1),
          Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)) *
        Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α)) := by
  obtain ⟨C_ml, hC_ml, hml_sq⟩ := Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq hα0 hα1
  have hgt : 0 < g t := hg.pos_of_pos ht
  let L_max : ℝ := Finset.univ.sup' Finset.univ_nonempty L
  have hL_max : 0 < L_max := lt_of_lt_of_le (hL 0) (Finset.le_sup' L (Finset.mem_univ 0))
  let p : ℝ := 1 + 2 / ((d + 1 : ℕ) : ℝ)
  have hp : 1 < p := by
    dsimp only [p]
    have : 0 < 2 / ((d + 1 : ℕ) : ℝ) := by positivity
    linarith
  let C₀ : ℝ := (C_ml / (D ^ 2 * g t ^ (2 * α))) *
    (L_max ^ 2 / (((d + 1 : ℕ) : ℝ) * π ^ 2))
  have h1d : Summable fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ) ^ (-p) := by
    have hsum : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p) :=
      (Real.summable_nat_rpow.mpr (by linarith)).comp_injective (fun a b h ↦ Nat.succ.inj h)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)
  have hprod_sum : Summable fun m : Fin (d + 1) → ℕ ↦
      C₀ * ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (-p) :=
    (summable_fin_prod (fun _ ↦ by positivity) h1d (d + 1)).mul_left C₀
  refine Summable.of_norm_bounded hprod_sum fun m ↦ ?_
  have hlam_pos : 0 < rectBoxEigenvalue L (fun i ↦ 2 * m i) := rectBoxEigenvalue_pos hL _
  have hξ : 0 ≤ rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α :=
    mul_nonneg (mul_nonneg hlam_pos.le hD.le) (Real.rpow_nonneg hgt.le α)
  have hml_le : |Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α))| ≤
      C_ml / (rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α) ^ 2 := by
    refine (hml_sq _ hξ).trans ?_
    exact div_le_div_of_nonneg_left hC_ml.le (by positivity) (by nlinarith)
  have hprod_le : |∏ i : Fin (d + 1),
      Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)| ≤
      ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ)⁻¹ := by
    rw [Finset.abs_prod]
    exact prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      rw [abs_div, Nat.abs_cast, ← one_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Nat.cast_nonneg _)
  have hamgm : (((d + 1 : ℕ) : ℝ) * π ^ 2 / L_max ^ 2) *
      ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ)) ≤
      rectBoxEigenvalue L (fun i ↦ 2 * m i) := by
    let w : Fin (d + 1) → ℝ := fun _ ↦ (((d + 1 : ℕ) : ℝ))⁻¹
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ w i := fun _ _ ↦ by positivity
    have hw_sum : ∑ i : Fin (d + 1), w i = 1 := by
      simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by positivity)
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w
      (fun i ↦ ((2 * m i + 1 : ℕ) : ℝ) ^ (2 : ℝ)) hw_nn hw_sum
      (fun _ _ ↦ by positivity)
    have hgm_prod : ∏ i : Fin (d + 1), (((2 * m i + 1 : ℕ) : ℝ) ^ (2 : ℝ)) ^ w i =
        ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (by positivity)]
      congr 1
    rw [hgm_prod] at hgm
    have hsum_le : ((d + 1 : ℕ) : ℝ) *
        ∑ i : Fin (d + 1), w i * ((2 * m i + 1 : ℕ) : ℝ) ^ (2 : ℝ) =
        ∑ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, Real.rpow_two]
    have hlam_low : (π ^ 2 / L_max ^ 2) * ∑ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ 2 ≤
        rectBoxEigenvalue L (fun i ↦ 2 * m i) := by
      rw [rectBoxEigenvalue_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hLi_le : (L i) ^ 2 ≤ L_max ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_pos (hL i), abs_of_pos hL_max]
        exact Finset.le_sup' L (Finset.mem_univ i)
      calc (π ^ 2 / L_max ^ 2) * ((2 * m i + 1 : ℕ) : ℝ) ^ 2
          = π ^ 2 * ((2 * m i + 1 : ℕ) : ℝ) ^ 2 / L_max ^ 2 := by ring
        _ ≤ π ^ 2 * ((2 * m i + 1 : ℕ) : ℝ) ^ 2 / (L i) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (hL i)) hLi_le
    calc (((d + 1 : ℕ) : ℝ) * π ^ 2 / L_max ^ 2) *
            ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ))
        = (π ^ 2 / L_max ^ 2) * (((d + 1 : ℕ) : ℝ) *
            ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ))) := by ring
      _ ≤ (π ^ 2 / L_max ^ 2) * (((d + 1 : ℕ) : ℝ) *
            ∑ i : Fin (d + 1), w i * ((2 * m i + 1 : ℕ) : ℝ) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgm (by positivity)) (by positivity)
      _ = (π ^ 2 / L_max ^ 2) * ∑ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ 2 := by
          rw [hsum_le]
      _ ≤ rectBoxEigenvalue L (fun i ↦ 2 * m i) := hlam_low
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hlam_pos]
  have h2a : (g t ^ α) ^ 2 = g t ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hgt.le]
    congr 1
    ring
  have hlam_ml : rectBoxEigenvalue L (fun i ↦ 2 * m i) *
      |Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α))| ≤
      (C_ml / (D ^ 2 * g t ^ (2 * α))) * (rectBoxEigenvalue L (fun i ↦ 2 * m i))⁻¹ := by
    calc rectBoxEigenvalue L (fun i ↦ 2 * m i) *
            |Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α))|
        ≤ rectBoxEigenvalue L (fun i ↦ 2 * m i) *
            (C_ml / (rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α) ^ 2) :=
          mul_le_mul_of_nonneg_left hml_le hlam_pos.le
      _ = (C_ml / (D ^ 2 * g t ^ (2 * α))) * (rectBoxEigenvalue L (fun i ↦ 2 * m i))⁻¹ := by
          rw [mul_pow, mul_pow, h2a]
          field_simp [hlam_pos.ne', hD.ne', (Real.rpow_pos_of_pos hgt (2 * α)).ne']
  have hinv_le : (rectBoxEigenvalue L (fun i ↦ 2 * m i))⁻¹ ≤
      (L_max ^ 2 / (((d + 1 : ℕ) : ℝ) * π ^ 2)) *
        ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (-(2 / ((d + 1 : ℕ) : ℝ))) := by
    have hprod_pos : 0 < ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ)) :=
      Finset.prod_pos fun _ _ ↦ by positivity
    have hlow_pos : 0 < (((d + 1 : ℕ) : ℝ) * π ^ 2 / L_max ^ 2) *
        ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ)) := by positivity
    calc (rectBoxEigenvalue L (fun i ↦ 2 * m i))⁻¹
        ≤ ((((d + 1 : ℕ) : ℝ) * π ^ 2 / L_max ^ 2) *
            ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (2 / ((d + 1 : ℕ) : ℝ)))⁻¹ :=
          (inv_le_inv₀ hlam_pos hlow_pos).mpr hamgm
      _ = (L_max ^ 2 / (((d + 1 : ℕ) : ℝ) * π ^ 2)) *
            ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (-(2 / ((d + 1 : ℕ) : ℝ))) := by
          rw [mul_inv, inv_div, ← Finset.prod_inv_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Real.rpow_neg (by positivity)]
  calc rectBoxEigenvalue L (fun i ↦ 2 * m i) *
          |∏ i : Fin (d + 1),
            Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)| *
          |Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α))|
      = (rectBoxEigenvalue L (fun i ↦ 2 * m i) *
          |Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α))|) *
          |∏ i : Fin (d + 1),
            Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L i) / ((2 * m i + 1 : ℕ) : ℝ)| := by
        ring
    _ ≤ ((C_ml / (D ^ 2 * g t ^ (2 * α))) *
          ((L_max ^ 2 / (((d + 1 : ℕ) : ℝ) * π ^ 2)) *
            ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (-(2 / ((d + 1 : ℕ) : ℝ))))) *
          ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ)⁻¹ :=
        mul_le_mul (hlam_ml.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
          hprod_le (abs_nonneg _) (by positivity)
    _ = C₀ * ((∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (-(2 / ((d + 1 : ℕ) : ℝ)))) *
          ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ)⁻¹) := by
        dsimp only [C₀]
        ring
    _ = C₀ * ∏ i : Fin (d + 1), ((2 * m i + 1 : ℕ) : ℝ) ^ (-p) := by
        dsimp only [p]
        rw [← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
        congr 1
        ring

/-- **Odd-mode FPTD series on a rectangular box for arbitrary $u_0 \in L^2(\Omega)$**
(`Angelani_Garra.tex`, Eqs. (4.8)–(4.11)): every multi-index with at least one even frequency
($k_i$ odd) drops out because $\Phi_k = 0$. -/
theorem fptd_rectBox_eq_odd_tsum {d : ℕ} {L : Fin (d + 1) → ℝ} (hL : ∀ i, 0 < L i)
    {α D t : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (ht : 0 < t)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (u₀ : Lp ℝ 2 (volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    fptd (rectBox L) α D g u₀ t =
      D * deriv g t * g t ^ (α - 1) *
        ∑' m : Fin (d + 1) → ℕ,
          rectBoxEigenvalue L (fun i ↦ 2 * m i) *
            ⟪rectBoxEigenbasis hL (fun i ↦ 2 * m i), u₀⟫_ℝ *
            (∏ i : Fin (d + 1), 2 * Real.sqrt (2 * L i) / (π * ((2 * m i + 1 : ℕ) : ℝ))) *
            Real.mittagLeffler α α
              (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α)) := by
  rw [fptd_eq_tsum (rectBox_isBounded L) (rectBox_nonempty hL)
    (isDirichletLaplacianEigenbasis_rectBoxEigenbasis hL) (rectBoxEigenvalue_pos hL 0)
    (rectBoxEigenvalue_ge_principal hL) hα0 hα1 hD ht hg hg_deriv u₀]
  congr 1
  let g_even : (Fin (d + 1) → ℕ) → ℝ := fun m ↦
    rectBoxEigenvalue L (fun i ↦ 2 * m i) *
      ⟪rectBoxEigenbasis hL (fun i ↦ 2 * m i), u₀⟫_ℝ *
      (∏ i : Fin (d + 1), 2 * Real.sqrt (2 * L i) / (π * ((2 * m i + 1 : ℕ) : ℝ))) *
      Real.mittagLeffler α α (-(rectBoxEigenvalue L (fun i ↦ 2 * m i) * D * g t ^ α))
  let f_all : (Fin (d + 1) → ℕ) → ℝ := fun k ↦
    rectBoxEigenvalue L k * ⟪rectBoxEigenbasis hL k, u₀⟫_ℝ *
      modeIntegral (rectBoxEigenbasis hL k) *
      Real.mittagLeffler α α (-(rectBoxEigenvalue L k * D * g t ^ α))
  refine tsum_eq_tsum_of_ne_zero_bij (f := f_all) (g := g_even)
    (fun m i ↦ 2 * m.1 i)
    (fun m₁ m₂ h ↦ Subtype.ext (funext fun i ↦ Nat.mul_left_cancel two_pos (congrFun h i)))
    (fun k hk ↦ ?_) (fun m ↦ ?_)
  · by_contra hnot_range
    rw [Set.mem_range, not_exists] at hnot_range
    have hex : ∃ i, ¬ Even (k i) := by
      by_contra! hall
      have hk_even : k = fun i ↦ 2 * (hall i).choose :=
        funext fun i ↦ (hall i).choose_spec.trans (two_mul _).symm
      have hm_supp : (fun i ↦ (hall i).choose) ∈ Function.support g_even := by
        rw [Function.mem_support]
        intro hzero
        apply Function.mem_support.mp hk
        dsimp only [f_all]
        rw [hk_even, modeIntegral_rectBoxEigenbasis_two_mul hL]
        exact hzero
      exact hnot_range ⟨fun i ↦ (hall i).choose, hm_supp⟩ hk_even.symm
    have hzero : modeIntegral (rectBoxEigenbasis hL k) = 0 :=
      modeIntegral_rectBoxEigenbasis_eq_zero_of_not_even hL hex
    apply Function.mem_support.mp hk
    simp [f_all, hzero]
  · dsimp only [f_all, g_even]
    rw [modeIntegral_rectBoxEigenbasis_two_mul hL]

/-- **Two-dimensional Erdélyi–Kober square-box FPTD** (`Angelani_Garra.tex`, Figure 1 caption,
lines 301–316): specialization of `rectBoxPointFptd` to the unit square $(0, 1)^2$ ($d = 1$),
diffusivity $D = 1$, central source $\mathbf{r}_0 = (1/2, 1/2)$, and quadratic scale
$g(t) = t^2$ ($\beta = 2$). -/
def erdelyiKoberSquareFptd (α t : ℝ) : ℝ :=
  rectBoxPointFptd (fun _ : Fin 2 ↦ (1 : ℝ)) α 1 (fun s ↦ s ^ 2)
    (!₂[(1 : ℝ) / 2, 1 / 2]) t

/-- **Exact power-law tail $t^{-\delta}$ with $\delta = 1 + 2\alpha$ in the 2D Erdélyi–Kober square
box** (`Angelani_Garra.tex`, Figure 1 caption, lines 310–312): as $t \to \infty$,
$\varphi_{\mathrm{EK}}(t) \cdot t^{1 + 2\alpha}$ converges to a finite limit, confirming the
algebraic decay exponent $\delta = 1 + 2\alpha$ ($\delta > 2 \iff \alpha > 1/2$). -/
theorem tendsto_erdelyiKoberSquareFptd_mul_rpow_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun t ↦ erdelyiKoberSquareFptd α t * t ^ (1 + 2 * α)) atTop
      (𝓝 ((32 / π ^ 2) * (-(Real.Gamma (-α))⁻¹) *
        ∑' m : Fin 2 → ℕ,
          (∏ i : Fin 2,
            Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * (1 / 2)) / ((2 * m i + 1 : ℕ) : ℝ)) /
          rectBoxEigenvalue (fun _ : Fin 2 ↦ (1 : ℝ)) (fun i ↦ 2 * m i))) := by
  let L1 : Fin 2 → ℝ := fun _ ↦ 1
  have hL1 : ∀ i : Fin 2, 0 < L1 i := fun _ ↦ zero_lt_one
  let r₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ) / 2, 1 / 2]
  obtain ⟨C_ml, hC_ml, hml_sq⟩ := Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq hα0 hα1
  let sinProd : (Fin 2 → ℕ) → ℝ := fun m ↦
    ∏ i : Fin 2, Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * (1 / 2)) / ((2 * m i + 1 : ℕ) : ℝ)
  let F : (Fin 2 → ℕ) → ℝ → ℝ := fun m t ↦
    (sinProd m / rectBoxEigenvalue L1 (fun i ↦ 2 * m i)) *
      ((rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α) ^ 2 *
        Real.mittagLeffler α α (-(rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α)))
  let L_lim : (Fin 2 → ℕ) → ℝ := fun m ↦
    (sinProd m / rectBoxEigenvalue L1 (fun i ↦ 2 * m i)) * (-(Real.Gamma (-α))⁻¹)
  have h1d : Summable fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    have hsum : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
      (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective
        (fun a b h ↦ Nat.succ.inj h)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)
  let bound : (Fin 2 → ℕ) → ℝ := fun m ↦
    (C_ml / (2 * π ^ 2)) * ∏ i : Fin 2, ((2 * m i + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  have hbound : Summable bound := (summable_fin_prod (fun _ ↦ by positivity) h1d 2).mul_left _
  have hlim : Tendsto (fun t ↦ ∑' m : Fin 2 → ℕ, F m t) atTop
      (𝓝 (∑' m : Fin 2 → ℕ, L_lim m)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun m ↦ ?_) ?_
    · have hlam_pos : 0 < rectBoxEigenvalue L1 (fun i ↦ 2 * m i) := rectBoxEigenvalue_pos hL1 _
      have harg_top : Tendsto (fun t : ℝ ↦
          rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α) atTop atTop :=
        ((tendsto_rpow_atTop hα0).comp (tendsto_pow_atTop two_ne_zero)).const_mul_atTop
          (mul_pos hlam_pos zero_lt_one)
      exact ((Real.tendsto_sq_mul_mittagLeffler_self_neg_atTop hα0 hα1).comp harg_top).const_mul _
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht m
      have hlam_pos : 0 < rectBoxEigenvalue L1 (fun i ↦ 2 * m i) := rectBoxEigenvalue_pos hL1 _
      have hξ : 0 ≤ rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α :=
        mul_nonneg (mul_nonneg hlam_pos.le zero_le_one) (Real.rpow_nonneg (sq_nonneg t) α)
      have hsq_le : |(rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α) ^ 2 *
          Real.mittagLeffler α α
            (-(rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α))| ≤ C_ml := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc _ ≤ (rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α) ^ 2 *
                (C_ml / (1 + rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α) ^ 2) :=
              mul_le_mul_of_nonneg_left (hml_sq _ hξ) (sq_nonneg _)
          _ = C_ml * ((rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α) ^ 2 /
                (1 + rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α) ^ 2) := by ring
          _ ≤ C_ml * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith)) hC_ml.le
          _ = C_ml := mul_one _
      have hsin_le : |sinProd m| ≤ ∏ i : Fin 2, ((2 * m i + 1 : ℕ) : ℝ)⁻¹ := by
        rw [Finset.abs_prod]
        exact prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
          rw [abs_div, Nat.abs_cast, ← one_div]
          exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Nat.cast_nonneg _)
      have hlam_ge : 2 * π ^ 2 * (((2 * m 0 + 1 : ℕ) : ℝ) * ((2 * m 1 + 1 : ℕ) : ℝ)) ≤
          rectBoxEigenvalue L1 (fun i ↦ 2 * m i) := by
        rw [rectBoxEigenvalue_eq_sum, Fin.sum_univ_two]
        simp only [L1, one_pow, div_one]
        have hsq_amgm : 2 * (((2 * m 0 + 1 : ℕ) : ℝ) * ((2 * m 1 + 1 : ℕ) : ℝ)) ≤
            ((2 * m 0 + 1 : ℕ) : ℝ) ^ 2 + ((2 * m 1 + 1 : ℕ) : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (((2 * m 0 + 1 : ℕ) : ℝ) - ((2 * m 1 + 1 : ℕ) : ℝ))]
        nlinarith [sq_nonneg π]
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hlam_pos]
      calc |sinProd m| / rectBoxEigenvalue L1 (fun i ↦ 2 * m i) *
              |(rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α) ^ 2 *
                Real.mittagLeffler α α
                  (-(rectBoxEigenvalue L1 (fun i ↦ 2 * m i) * 1 * (t ^ 2) ^ α))|
          ≤ (∏ i : Fin 2, ((2 * m i + 1 : ℕ) : ℝ)⁻¹) /
              (2 * π ^ 2 * (((2 * m 0 + 1 : ℕ) : ℝ) * ((2 * m 1 + 1 : ℕ) : ℝ))) * C_ml :=
            mul_le_mul (div_le_div₀ (by positivity) hsin_le (by positivity) hlam_ge) hsq_le
              (abs_nonneg _) (by positivity)
        _ = (C_ml / (2 * π ^ 2)) * ∏ i : Fin 2, ((2 * m i + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
            rw [Fin.prod_univ_two, Fin.prod_univ_two,
              Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
              Real.rpow_two, Real.rpow_two]
            field_simp [Real.pi_ne_zero]
  have hmul_lim := hlim.const_mul (32 / π ^ 2)
  have htarget : (32 / π ^ 2) * ∑' m : Fin 2 → ℕ, L_lim m =
      (32 / π ^ 2) * (-(Real.Gamma (-α))⁻¹) *
        ∑' m : Fin 2 → ℕ,
          (∏ i : Fin 2,
            Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * (1 / 2)) / ((2 * m i + 1 : ℕ) : ℝ)) /
          rectBoxEigenvalue L1 (fun i ↦ 2 * m i) := by
    dsimp only [L_lim, sinProd]
    rw [tsum_mul_right]
    ring
  rw [htarget] at hmul_lim
  refine hmul_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [erdelyiKoberSquareFptd, rectBoxPointFptd]
  have hd_sq : deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t := by
    simp
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hpre : (2 ^ (2 * (1 + 1)) * 1 * deriv (fun s : ℝ ↦ s ^ 2) t * (t ^ 2) ^ (α - 1) /
      π ^ (1 + 1)) * t ^ (1 + 2 * α) = (32 / π ^ 2) * (t ^ 2) ^ (2 * α) := by
    rw [hd_sq]
    have hpow1 : (t ^ 2) ^ (α - 1) = t ^ (2 * (α - 1)) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; congr 1
    have hpow2 : (t ^ 2) ^ (2 * α) = t ^ (4 * α) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; congr 1; ring
    rw [hpow1, hpow2]
    have h1 : (2 ^ (2 * (1 + 1)) * 1 * (2 * t) * t ^ (2 * (α - 1)) / π ^ (1 + 1)) *
        t ^ (1 + 2 * α) = (32 / π ^ 2) * (t ^ (1 : ℝ) * t ^ (2 * (α - 1)) * t ^ (1 + 2 * α)) := by
      rw [Real.rpow_one]
      norm_num
      ring
    rw [h1, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 2
    ring
  rw [mul_right_comm _ _ (t ^ (1 + 2 * α)), hpre, mul_assoc (32 / π ^ 2)]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hlam_pos : 0 < rectBoxEigenvalue L1 (fun i ↦ 2 * m i) := rectBoxEigenvalue_pos hL1 _
  have hr₀_eval : ∀ i : Fin 2, r₀ i / L1 i = 1 / 2 := by
    intro i
    fin_cases i <;> simp [r₀, L1]
  have hsin_eq : (∏ i : Fin 2,
      Real.sin (π * ((2 * m i + 1 : ℕ) : ℝ) * r₀ i / L1 i) / ((2 * m i + 1 : ℕ) : ℝ)) =
      sinProd m := by
    dsimp only [sinProd]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_div_assoc, hr₀_eval i]
  dsimp only [F]
  rw [hsin_eq]
  have h2a : ((t ^ 2) ^ α) ^ 2 = (t ^ 2) ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht2.le]
    congr 1
    ring
  rw [mul_pow, mul_pow, mul_one, h2a]
  field_simp [hlam_pos.ne']
  ring

/-- **Strict positivity of the asymptotic FPTD prefactor for the principal eigenmode on a
rectangular box** (`Angelani_Garra.tex`, Eq. (3.8) `\label{FPTDasy}` and Section 4): for any
weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenbasis `(basis, κ)` with positive spectral gap
$\kappa_k \ge \kappa_0 > 0$ and initial datum $u_0 = \phi_0$ (the principal sine mode), the
asymptotic prefactor $S = -(D \Gamma(-\alpha))^{-1} \sum_{k=0}^\infty \langle e_k, \phi_0 \rangle
\Phi_k / \kappa_k = -(D \Gamma(-\alpha))^{-1} \Phi_0 / \lambda_0$ is strictly positive. -/
theorem rectBox_principal_asymptotic_coeff_pos {d : ℕ}
    {L : Fin (d + 1) → ℝ} (hL : ∀ i, 0 < L i)
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hκ_ge : ∀ k, κ₀ ≤ κ k)
    {α D : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) :
    0 < -(D * Real.Gamma (-α))⁻¹ *
      ∑' k : ℕ, ⟪basis k, rectBoxEigenbasis hL 0⟫_ℝ * modeIntegral (basis k) / κ k := by
  have hκ_pos : ∀ k, 0 < κ k := fun k ↦ lt_of_lt_of_le hκ₀ (hκ_ge k)
  have hgamma_neg : Real.Gamma (-α) < 0 := by
    have h1 : Real.Gamma (-α + 1) = -α * Real.Gamma (-α) :=
      Real.Gamma_add_one (by linarith : -α ≠ 0)
    have h2 : 0 < Real.Gamma (-α + 1) := Real.Gamma_pos_of_pos (by linarith : 0 < -α + 1)
    nlinarith
  have hpref_pos : 0 < -(D * Real.Gamma (-α))⁻¹ := by
    have hden_neg : D * Real.Gamma (-α) < 0 := mul_neg_of_pos_of_neg hD hgamma_neg
    exact neg_pos.mpr (inv_lt_zero.mpr hden_neg)
  have horth : ∀ k : ℕ, κ k ≠ rectBoxEigenvalue L 0 →
      ⟪basis k, rectBoxEigenbasis hL 0⟫_ℝ = 0 := by
    intro k hne
    obtain ⟨u₁, hv₁, he₁⟩ := isDirichletLaplacianEigenbasis_iff.mp hb k
    obtain ⟨u₂, hv₂, he₂⟩ :=
      isDirichletLaplacianEigenbasis_iff.mp (isDirichletLaplacianEigenbasis_rectBoxEigenbasis hL) 0
    have hsymm := energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := rectBox L) (c := 0)
      (ae_of_all _ fun _ ↦ Matrix.isSymm_one) (u₁ : TauCeti.W1p volume (rectBox L) 2)
      (u₂ : TauCeti.W1p volume (rectBox L) 2)
    rw [he₁ u₂, he₂ u₁, hv₁, hv₂,
      real_inner_comm ((rectBoxEigenbasis hL) 0) (basis k)] at hsymm
    have hsub :
        (κ k - rectBoxEigenvalue L 0) * ⟪(rectBoxEigenbasis hL) 0, basis k⟫_ℝ = 0 := by
      linear_combination hsymm
    rw [real_inner_comm]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  let lam₀ : ℝ := rectBoxEigenvalue L 0
  have hlam₀ : 0 < lam₀ := rectBoxEigenvalue_pos hL 0
  have hterm_eq : ∀ k : ℕ,
      ⟪basis k, rectBoxEigenbasis hL 0⟫_ℝ * modeIntegral (basis k) / κ k =
        (⟪basis k, rectBoxEigenbasis hL 0⟫_ℝ * modeIntegral (basis k)) / lam₀ := by
    intro k
    by_cases hk : κ k = lam₀
    · rw [hk]
    · have h0 : ⟪basis k, rectBoxEigenbasis hL 0⟫_ℝ = 0 := horth k hk
      rw [h0]
      field_simp [(hκ_pos k).ne', hlam₀.ne']
      ring
  have hsum_zero : HasSum
      (fun k : ℕ ↦ ⟪basis k, rectBoxEigenbasis hL 0⟫_ℝ * modeIntegral (basis k))
      (survivalProb (rectBox L) α D id (rectBoxEigenbasis hL 0) 0) := by
    refine (hasSum_survivalProb (rectBox_isBounded L) (rectBox_nonempty hL) hb hα0 hα1.le hD.le
      (le_rfl : 0 ≤ id (0 : ℝ)) (rectBoxEigenbasis hL 0)).congr_fun fun k ↦ ?_
    simp [Real.zero_rpow hα0.ne', Real.mittagLefflerOne_zero]
  have htsum_eq : ∑' k : ℕ, ⟪basis k, rectBoxEigenbasis hL 0⟫_ℝ * modeIntegral (basis k) =
      modeIntegral (rectBoxEigenbasis hL 0) := by
    rw [hsum_zero.tsum_eq,
      survivalProb_zero (rectBox_isBounded L) (rectBox_nonempty hL) hα0 hα1.le hD.le
        (rfl : id (0 : ℝ) = 0) (rectBoxEigenbasis hL 0),
      modeIntegral_def]
  have hmode_pos : 0 < modeIntegral (rectBoxEigenbasis hL 0) := by
    have h0_eq : (0 : Fin (d + 1) → ℕ) = fun i ↦ 2 * (0 : Fin (d + 1) → ℕ) i := by
      ext i
      simp
    rw [h0_eq, modeIntegral_rectBoxEigenbasis_two_mul hL 0]
    refine Finset.prod_pos fun i _ ↦ ?_
    have hLi : 0 < L i := hL i
    simp only [Pi.zero_apply]
    positivity
  have htsum_div :
      ∑' k : ℕ, ⟪basis k, rectBoxEigenbasis hL 0⟫_ℝ * modeIntegral (basis k) / κ k =
        modeIntegral (rectBoxEigenbasis hL 0) / lam₀ := by
    rw [tsum_congr hterm_eq, tsum_div_const, htsum_eq]
  rw [htsum_div]
  exact mul_pos hpref_pos (div_pos hmode_pos hlam₀)

end

end Papers.arxiv_2301_12501
