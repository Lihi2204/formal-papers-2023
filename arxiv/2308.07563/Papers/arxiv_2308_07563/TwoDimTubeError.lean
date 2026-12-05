module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean P. Carney, Milica Dussinger, Bjorn
   Engquist, "On the nature of the boundary resonance error in numerical homogenization and its
   reduction", arXiv:2308.07563 (v1), https://arxiv.org/abs/2308.07563. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07563.TubularFloquetSeries

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Tubular Homogenized Tensor & Resonance Error Decomposition (`arxiv-2308.07563`, §3.2)

This module formalizes the two-dimensional tubular homogenized tensor $\rho(\delta)$, the exact
unit-cell homogenized tensor $\overline{a} := \rho(1)$, and the sharp repaired Corollary 3.7
from Section 3.2
(`two_d_tube_error.tex`, lines 194--263):

1. `tubularTensorApprox`, `trueHomogenizedTensor2D`, `tubularResonanceError`: tubular homogenized
   tensor $\rho(\delta)$, unit-cell effective tensor $\overline{a}$, and cell resonance error
   $E(\delta) = \rho(\delta) - \overline{a}$.
2. `tubularFluctuation`, `tubularPeriodicPrimitive`, `tubularCorrectorIntegrand`, and
   `tubular_resonance_error_decomposition`: exact decomposition
   $E(\delta) = \frac{1}{\delta} P(\delta) + \frac{1}{\delta}\int_{-\delta/2}^{\delta/2}
   \zeta(x_1; \delta)\,dx_1$, even-part representation `(247)`, $2$-periodicity of $P(\delta)$ on
   centered $I_\delta$, $1$-periodicity of the uncentered primitive on $[0, \delta]$, and exact
   vanishing $E(n) = 0$ for every integer cell width $n \in \mathbb{N}_+$.
3. `tubular_tensors_diagonal_of_reflection_symm`: reflection symmetry $a(x_1, -x_2) = a(x_1, x_2)$
   implies off-diagonal vanishing $\rho_{0, 1}(\delta) = \rho_{1, 0}(\delta) = 0$ (and hence
   $\overline{a}_{0, 1} = \overline{a}_{1, 0} = 0$).

## Formalization Notes

See `Papers/arxiv_2308_07563/TwoDimCounterexamples.lean` and `README.md#formalization-notes`
for machine-checked counterexamples showing that:
- oblique $1$-periodic isotropic conductivities have $\overline{a}_{0, 1} \neq 0$ without
  reflection symmetry (`two_d_tube_error.tex`, lines 215--217);
- on centered $I_\delta = [-\delta/2, \delta/2] \times [-1/2, 1/2]$, $P(\delta)$ is genuinely
  $2$-periodic (not $1$-periodic) in $\delta$, and diagonal (not scalar isotropic) even for
  reflection-symmetric $a(x_1, x_2) = (2 + \cos(2\pi x_1))^{-1}$ (`two_d_tube_error.tex`,
  lines 207--212, 247--250).
-/

public section

open Set Function Filter MeasureTheory intervalIntegral
open scoped Matrix Topology ContDiff

namespace Papers.arxiv_2308_07563

/-! ### Tubular homogenized tensor and repaired Corollary 3.7 -/

/-- Tubular homogenized tensor approximation $\rho(\delta)$ computed on $I_\delta$
(`two_d_tube_error.tex`, line 196, and `\label{eq:hom_tensor}`). -/
noncomputable def tubularTensorApprox (a : ℝ → ℝ → ℝ) (φ : Fin 2 → ℝ → ℝ → ℝ)
    (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (1 / δ) * ∫ x₁ in (-δ / 2)..(δ / 2), ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
      ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂)

/-- True homogenized tensor $\overline{a} := \rho(1)$ computed on the unit cell $Y = [-1/2, 1/2]^2$
(`two_d_tube_error.tex`, line 199, and `\label{eq:hom_tensor}`). -/
noncomputable def trueHomogenizedTensor2D (a : ℝ → ℝ → ℝ)
    (χ : Fin 2 → ℝ → ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  tubularTensorApprox a χ 1

/-- Tubular cell resonance error tensor $E(\delta) := \rho(\delta) - \overline{a}$
(`two_d_tube_error.tex`, line 205). -/
noncomputable def tubularResonanceError (a : ℝ → ℝ → ℝ) (χ φ : Fin 2 → ℝ → ℝ → ℝ)
    (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  tubularTensorApprox a φ δ - trueHomogenizedTensor2D a χ

theorem tubularTensorApprox_apply (a : ℝ → ℝ → ℝ) (φ : Fin 2 → ℝ → ℝ → ℝ)
    (δ : ℝ) (i j : Fin 2) :
    tubularTensorApprox a φ δ i j =
      (1 / δ) * ∫ x₁ in (-δ / 2)..(δ / 2), ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
        ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂) := by rfl

theorem trueHomogenizedTensor2D_def (a : ℝ → ℝ → ℝ) (χ : Fin 2 → ℝ → ℝ → ℝ) :
    trueHomogenizedTensor2D a χ = tubularTensorApprox a χ 1 := by rfl

theorem tubularResonanceError_def (a : ℝ → ℝ → ℝ) (χ φ : Fin 2 → ℝ → ℝ → ℝ) (δ : ℝ) :
    tubularResonanceError a χ φ δ =
      tubularTensorApprox a φ δ - trueHomogenizedTensor2D a χ := by rfl

/-- Zero-mean $1$-periodic unit-cell flux fluctuation
$p_{ij}(x_1, x_2) := (a \delta_{ij} + a \partial_{x_i} \chi_j) - \overline{a}_{ij}$
(`two_d_tube_error.tex`, lines 239--241). -/
noncomputable def tubularFluctuation (a : ℝ → ℝ → ℝ) (χ : Fin 2 → ℝ → ℝ → ℝ)
    (i j : Fin 2) (x₁ x₂ : ℝ) : ℝ :=
  ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (χ j) x₁ x₂) -
    trueHomogenizedTensor2D a χ i j

/-- Centered periodic primitive tensor $P(\delta)_{ij} := \int_{-\delta/2}^{\delta/2}
\int_{-1/2}^{1/2} p_{ij}(x_1, x_2)\,dx_2\,dx_1$ (`two_d_tube_error.tex`, lines 247--248). -/
noncomputable def tubularPeriodicPrimitive (a : ℝ → ℝ → ℝ) (χ : Fin 2 → ℝ → ℝ → ℝ)
    (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    ∫ x₁ in (-δ / 2)..(δ / 2), ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
      tubularFluctuation a χ i j x₁ x₂

/-- Boundary-layer corrector cross-section tensor $\zeta_{ij}(x_1; \delta) :=
\int_{-1/2}^{1/2} a(x_1, x_2) \partial_{x_i} u_{\delta, j}(x_1, x_2)\,dx_2$
(`two_d_tube_error.tex`, line 260). -/
noncomputable def tubularCorrectorIntegrand (a : ℝ → ℝ → ℝ) (χ φ : Fin 2 → ℝ → ℝ → ℝ)
    (x₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
      a x₁ x₂ * partialCoord i (tubularCellDiff (φ j) (χ j)) x₁ x₂

theorem tubularFluctuation_def (a : ℝ → ℝ → ℝ) (χ : Fin 2 → ℝ → ℝ → ℝ)
    (i j : Fin 2) (x₁ x₂ : ℝ) :
    tubularFluctuation a χ i j x₁ x₂ =
      ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (χ j) x₁ x₂) -
        trueHomogenizedTensor2D a χ i j := by rfl

theorem tubularPeriodicPrimitive_apply (a : ℝ → ℝ → ℝ) (χ : Fin 2 → ℝ → ℝ → ℝ)
    (δ : ℝ) (i j : Fin 2) :
    tubularPeriodicPrimitive a χ δ i j =
      ∫ x₁ in (-δ / 2)..(δ / 2), ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
        tubularFluctuation a χ i j x₁ x₂ := by rfl

theorem tubularCorrectorIntegrand_apply (a : ℝ → ℝ → ℝ) (χ φ : Fin 2 → ℝ → ℝ → ℝ)
    (x₁ : ℝ) (i j : Fin 2) :
    tubularCorrectorIntegrand a χ φ x₁ i j =
      ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
        a x₁ x₂ * partialCoord i (tubularCellDiff (φ j) (χ j)) x₁ x₂ := by rfl

/-- **Repaired Corollary 3.7**
(`two_d_tube_error.tex`, lines 204--263):
for any $1$-periodic $C^1$ coercive $a$, unit-cell periodic correctors $\chi_j$, and tubular
cell correctors $\phi_{\delta, j}$ ($\delta > 0$):
1. $E(\delta) = \frac{1}{\delta} P(\delta) + \frac{1}{\delta}\int_{-\delta/2}^{\delta/2}
   \zeta(x_1; \delta)\,dx_1$;
2. $P_{ij}(\delta) = 2 \int_0^{\delta/2} \widetilde{p}_{ij, \mathrm{even}}(x_1)\,dx_1$ (formula
   `(247)`), which is **$2$-periodic** in $\delta$ on centered $I_\delta$ (and the uncentered
   primitive $\delta \mapsto \int_0^\delta \widetilde{p}_{ij}(x_1)\,dx_1$ is $1$-periodic in
   $\delta$);
3. at every positive integer $\delta = n \ge 1$, $E(n) = 0$ (`two_d_tube_error.tex`,
   lines 199--200). -/
theorem tubular_resonance_error_decomposition {a : ℝ → ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsTubularConductivity a lam Lam) {χ : Fin 2 → ℝ → ℝ → ℝ}
    (hχ : ∀ j, IsUnitCellPeriodicSolution a j (χ j)) :
    (∀ δ : ℝ, tubularPeriodicPrimitive a χ (δ + 2) = tubularPeriodicPrimitive a χ δ) ∧
      (∀ i j : Fin 2, Periodic (fun δ ↦ ∫ x₁ in (0 : ℝ)..δ,
        ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), tubularFluctuation a χ i j x₁ x₂) 1) ∧
      (∀ (δ : ℝ) (i j : Fin 2),
        let p_tilde := fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), tubularFluctuation a χ i j x₁ x₂
        tubularPeriodicPrimitive a χ δ i j =
          2 * ∫ x₁ in (0 : ℝ)..(δ / 2), (1 / 2 : ℝ) * (p_tilde x₁ + p_tilde (-x₁))) ∧
      (∀ {δ : ℝ} {φ : Fin 2 → ℝ → ℝ → ℝ},
        (∀ j, IsTubularCellSolution a δ j (φ j)) →
        tubularResonanceError a χ φ δ =
          (1 / δ) • tubularPeriodicPrimitive a χ δ +
            (1 / δ) • Matrix.of (fun i j ↦
              ∫ x₁ in (-δ / 2)..(δ / 2), tubularCorrectorIntegrand a χ φ x₁ i j)) ∧
      (∀ {n : ℕ} {φ : Fin 2 → ℝ → ℝ → ℝ}, 1 ≤ n →
        (∀ j, IsTubularCellSolution a (n : ℝ) j (φ j)) →
        tubularResonanceError a χ φ (n : ℝ) = 0) := by
  rcases (isTubularConductivity_def _ _ _).mp ha with ⟨_, _, ha_cd, ha_per1, _, _⟩
  have hptilde_props : ∀ i j : Fin 2,
      let p_tilde := fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), tubularFluctuation a χ i j x₁ x₂
      Continuous p_tilde ∧ Periodic p_tilde 1 ∧ unitPeriodMean p_tilde = 0 := by
    intro i j p_tilde
    rcases (isUnitCellPeriodicSolution_def _ _ _).mp (hχ j) with ⟨hχ_sol, hχ_per1⟩
    rcases (isTubularCellSolution_def _ _ _ _).mp hχ_sol with ⟨_, hχ_cd, _, _, _, _, _⟩
    have hp_cd : ContDiff ℝ (0 : ℕ) (Function.uncurry (tubularFluctuation a χ i j)) := by
      refine contDiff_zero.mpr ?_
      have hpc_cont : Continuous (Function.uncurry (partialCoord i (χ j))) := by
        fin_cases i
        · dsimp only
          simp only [Fin.zero_eta, funext₂ (partialCoord_def 0 (χ j)), ↓reduceIte]
          exact continuous_uncurry_partialX1 (hχ_cd.of_le one_le_two)
        · dsimp only
          simp only [Fin.mk_one, funext₂ (partialCoord_def 1 (χ j)), Fin.isValue, one_ne_zero,
            ↓reduceIte]
          exact continuous_uncurry_partialX2 (hχ_cd.of_le one_le_two)
      have hdiag_cont : Continuous (fun q : ℝ × ℝ ↦ if i = j then a q.1 q.2 else 0) := by
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]; exact ha_cd.continuous
        · simp only [hij, ↓reduceIte]; exact continuous_const
      have hfl_eq : Function.uncurry (tubularFluctuation a χ i j) =
          fun q : ℝ × ℝ ↦ ((if i = j then a q.1 q.2 else 0) +
            a q.1 q.2 * partialCoord i (χ j) q.1 q.2) - trueHomogenizedTensor2D a χ i j := by
        ext ⟨x₁, x₂⟩
        exact tubularFluctuation_def a χ i j x₁ x₂
      rw [hfl_eq]
      exact (hdiag_cont.add (ha_cd.continuous.mul hpc_cont)).sub continuous_const
    have hp_cont : Continuous p_tilde := contDiff_zero.mp hp_cd.parametric_intervalIntegral
    have hp_per : Periodic p_tilde 1 := by
      intro x₁
      dsimp only [p_tilde]
      refine intervalIntegral.integral_congr (fun x₂ _ ↦ ?_)
      rw [tubularFluctuation_def, tubularFluctuation_def]
      congr 1
      have ha_s : a (x₁ + 1) x₂ = a x₁ x₂ := ha_per1 x₁ x₂
      have hpc_s : partialCoord i (χ j) (x₁ + 1) x₂ = partialCoord i (χ j) x₁ x₂ := by
        rw [partialCoord_def, partialCoord_def]
        split_ifs
        · have hd := (hasDerivAt_partialX1 hχ_cd (by norm_num) (x₁ + 1) x₂).comp_add_const x₁ 1
          have hfn : (fun s ↦ χ j (s + 1) x₂) = fun s ↦ χ j s x₂ :=
            funext fun s ↦ hχ_per1 s x₂
          rw [hfn] at hd
          exact hd.unique (hasDerivAt_partialX1 hχ_cd (by norm_num) x₁ x₂)
        · simp only [partialX2_def, hχ_per1 x₁]
      rw [ha_s, hpc_s]
    have hp_mean : unitPeriodMean p_tilde = 0 := by
      rw [unitPeriodMean_def]
      have hshift := hp_per.intervalIntegral_add_eq (-1 / 2) 0
      have h12 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
      rw [h12, zero_add] at hshift
      rw [← hshift]
      have hsub_in : ∀ x₁, p_tilde x₁ =
          (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (χ j) x₁ x₂)) -
            trueHomogenizedTensor2D a χ i j := by
        intro x₁
        dsimp only [p_tilde]
        have hpc_c : Continuous (fun x₂ ↦
            (if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (χ j) x₁ x₂) := by
          have hc1 : Continuous (fun x₂ ↦ partialCoord i (χ j) x₁ x₂) := by
            fin_cases i
            · have hfn : (fun x₂ ↦ partialCoord (⟨0, by decide⟩ : Fin 2) (χ j) x₁ x₂) =
                  fun x₂ ↦ partialX1 (χ j) x₁ x₂ := funext fun x₂ ↦ by simp [partialCoord_def]
              rw [hfn]
              exact (continuous_uncurry_partialX1 (hχ_cd.of_le one_le_two)).comp
                (continuous_const.prodMk continuous_id)
            · have hfn : (fun x₂ ↦ partialCoord (⟨1, by decide⟩ : Fin 2) (χ j) x₁ x₂) =
                  fun x₂ ↦ partialX2 (χ j) x₁ x₂ := funext fun x₂ ↦ by simp [partialCoord_def]
              rw [hfn]
              exact (continuous_uncurry_partialX2 (hχ_cd.of_le one_le_two)).comp
                (continuous_const.prodMk continuous_id)
          have hc0 : Continuous (fun x₂ ↦ if i = j then a x₁ x₂ else 0) := by
            by_cases hij : i = j
            · simp only [hij, ↓reduceIte]
              exact ha_cd.continuous.comp (continuous_const.prodMk continuous_id)
            · simp only [hij, ↓reduceIte]; exact continuous_const
          exact hc0.add ((ha_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul hc1)
        simp_rw [tubularFluctuation_def]
        rw [intervalIntegral.integral_sub (hpc_c.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const]
        norm_num
      simp_rw [hsub_in]
      have hJ_cont : Continuous (fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
          ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (χ j) x₁ x₂)) := by
        have hfn : (fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (χ j) x₁ x₂)) =
            fun x₁ ↦ p_tilde x₁ + trueHomogenizedTensor2D a χ i j := by
          ext x₁; linarith [hsub_in x₁]
        rw [hfn]; exact hp_cont.add continuous_const
      rw [intervalIntegral.integral_sub (hJ_cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, trueHomogenizedTensor2D_def, tubularTensorApprox_apply]
      norm_num
    exact ⟨hp_cont, hp_per, hp_mean⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro δ
    ext i j
    rcases hptilde_props i j with ⟨hp_cont, hp_per, hp_mean⟩
    let p_tilde := fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), tubularFluctuation a χ i j x₁ x₂
    have hprim_per := periodic_primitive_of_unitPeriodMean_zero hp_cont hp_per hp_mean
    let Q := fun u ↦ ∫ s in (0 : ℝ)..u, p_tilde s
    have hQ_diff : ∀ u, Q u - Q (-u) = tubularPeriodicPrimitive a χ (2 * u) i j := by
      intro u
      rw [tubularPeriodicPrimitive_apply]
      have hu1 : -(2 * u) / 2 = -u := by ring
      have hu2 : (2 * u) / 2 = u := by ring
      rw [hu1, hu2]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hp_cont.intervalIntegrable (μ := volume) (-u) 0)
        (hp_cont.intervalIntegrable (μ := volume) 0 u)
      have hsymm := intervalIntegral.integral_symm (μ := volume) 0 (-u) (f := p_tilde)
      dsimp only [Q, p_tilde] at hsymm ⊢
      linarith
    have h1 : δ + 2 = 2 * (δ / 2 + 1) := by ring
    have h2 : δ = 2 * (δ / 2) := by ring
    have hneg_per : Q (-(δ / 2 + 1)) = Q (-(δ / 2)) := by
      have hm : -(δ / 2 + 1) + 1 = -(δ / 2) := by ring
      have hp := (hprim_per (-(δ / 2 + 1))).symm
      dsimp only [Q] at hp ⊢
      rwa [hm] at hp
    have hpos_per : Q (δ / 2 + 1) = Q (δ / 2) := hprim_per (δ / 2)
    calc tubularPeriodicPrimitive a χ (δ + 2) i j
        = tubularPeriodicPrimitive a χ (2 * (δ / 2 + 1)) i j := by rw [← h1]
      _ = Q (δ / 2 + 1) - Q (-(δ / 2 + 1)) := (hQ_diff (δ / 2 + 1)).symm
      _ = Q (δ / 2) - Q (-(δ / 2)) := by rw [hpos_per, hneg_per]
      _ = tubularPeriodicPrimitive a χ (2 * (δ / 2)) i j := hQ_diff (δ / 2)
      _ = tubularPeriodicPrimitive a χ δ i j := by rw [← h2]
  · intro i j
    rcases hptilde_props i j with ⟨hp_cont, hp_per, hp_mean⟩
    exact periodic_primitive_of_unitPeriodMean_zero hp_cont hp_per hp_mean
  · intro δ i j p_tilde
    rcases hptilde_props i j with ⟨hp_cont, _, _⟩
    rw [tubularPeriodicPrimitive_apply]
    change ∫ x₁ in (-δ / 2)..(δ / 2), p_tilde x₁ =
      2 * ∫ x₁ in (0 : ℝ)..(δ / 2), (1 / 2 : ℝ) * (p_tilde x₁ + p_tilde (-x₁))
    have hneg_eq : -δ / 2 = -(δ / 2) := by ring
    rw [hneg_eq]
    exact integral_symm_eq_two_mul_integral_even hp_cont (δ / 2)
  · intro δ φ hφ
    have hδ : 0 < δ := ((isTubularCellSolution_def _ _ _ _).mp (hφ 0)).1
    ext i j
    simp only [tubularResonanceError_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, trueHomogenizedTensor2D_def]
    rw [tubularTensorApprox_apply, tubularPeriodicPrimitive_apply]
    rcases (isUnitCellPeriodicSolution_def _ _ _).mp (hχ j) with ⟨hχ_sol, _⟩
    rcases (isTubularCellSolution_def _ _ _ _).mp hχ_sol with ⟨_, hχ_cd, _, _, _, _, _⟩
    have hφ_cd := ((isTubularCellSolution_def _ _ _ _).mp (hφ j)).2.1
    have hdiff_eq : tubularCellDiff (φ j) (χ j) = fun s₁ s₂ ↦ φ j s₁ s₂ - χ j s₁ s₂ :=
      funext₂ (tubularCellDiff_def (φ j) (χ j))
    have hpt : ∀ x₁ x₂,
        ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂) -
          tubularTensorApprox a χ 1 i j =
          tubularFluctuation a χ i j x₁ x₂ +
            a x₁ x₂ * partialCoord i (tubularCellDiff (φ j) (χ j)) x₁ x₂ := by
      intro x₁ x₂
      rw [tubularFluctuation_def, trueHomogenizedTensor2D_def]
      have hpc_diff : partialCoord i (tubularCellDiff (φ j) (χ j)) x₁ x₂ =
          partialCoord i (φ j) x₁ x₂ - partialCoord i (χ j) x₁ x₂ := by
        rw [hdiff_eq, partialCoord_def, partialCoord_def, partialCoord_def]
        split_ifs
        · rw [partialX1_def]
          exact ((hasDerivAt_partialX1 hφ_cd (by norm_num) x₁ x₂).sub
            (hasDerivAt_partialX1 hχ_cd (by norm_num) x₁ x₂)).deriv
        · rw [partialX2_def]
          exact ((hasDerivAt_partialX2 hφ_cd (by norm_num) x₁ x₂).sub
            (hasDerivAt_partialX2 hχ_cd (by norm_num) x₁ x₂)).deriv
      rw [hpc_diff]; ring
    have hcont_φ_in : Continuous (Function.uncurry fun x₁ x₂ ↦
        (if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂) := by
      have hc0 : Continuous (fun q : ℝ × ℝ ↦ if i = j then a q.1 q.2 else 0) := by
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]; exact ha_cd.continuous
        · simp only [hij, ↓reduceIte]; exact continuous_const
      have hc1 : Continuous (Function.uncurry (partialCoord i (φ j))) := by
        fin_cases i
        · dsimp only
          simp only [Fin.zero_eta, funext₂ (partialCoord_def 0 (φ j)), ↓reduceIte]
          exact continuous_uncurry_partialX1 (hφ_cd.of_le one_le_two)
        · dsimp only
          simp only [Fin.mk_one, funext₂ (partialCoord_def 1 (φ j)), Fin.isValue, one_ne_zero,
            ↓reduceIte]
          exact continuous_uncurry_partialX2 (hφ_cd.of_le one_le_two)
      exact hc0.add (ha_cd.continuous.mul hc1)
    have hcont_u_in : Continuous (Function.uncurry fun x₁ x₂ ↦
        a x₁ x₂ * partialCoord i (tubularCellDiff (φ j) (χ j)) x₁ x₂) := by
      have hu_cd : ContDiff ℝ 2 (Function.uncurry (tubularCellDiff (φ j) (χ j))) := by
        rw [hdiff_eq]; exact hφ_cd.sub hχ_cd
      have hc1 : Continuous (Function.uncurry (partialCoord i (tubularCellDiff (φ j) (χ j)))) := by
        fin_cases i
        · dsimp only
          simp only [Fin.zero_eta, funext₂ (partialCoord_def 0 (tubularCellDiff (φ j) (χ j))),
            ↓reduceIte]
          exact continuous_uncurry_partialX1 (hu_cd.of_le one_le_two)
        · dsimp only
          simp only [Fin.mk_one, funext₂ (partialCoord_def 1 (tubularCellDiff (φ j) (χ j))),
            Fin.isValue, one_ne_zero, ↓reduceIte]
          exact continuous_uncurry_partialX2 (hu_cd.of_le one_le_two)
      exact ha_cd.continuous.mul hc1
    have hJ_φ_cont : Continuous (fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
        ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂)) :=
      contDiff_zero.mp ((contDiff_zero.mpr hcont_φ_in).parametric_intervalIntegral)
    have hJ_u_cont : Continuous (fun x₁ ↦ tubularCorrectorIntegrand a χ φ x₁ i j) := by
      have hfn : (fun x₁ ↦ tubularCorrectorIntegrand a χ φ x₁ i j) =
          fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            a x₁ x₂ * partialCoord i (tubularCellDiff (φ j) (χ j)) x₁ x₂ :=
        funext fun x₁ ↦ tubularCorrectorIntegrand_apply a χ φ x₁ i j
      rw [hfn]
      exact contDiff_zero.mp ((contDiff_zero.mpr hcont_u_in).parametric_intervalIntegral)
    rcases hptilde_props i j with ⟨hp_cont, _, _⟩
    have hinner_eq : ∀ x₁,
        (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
          ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂)) -
          tubularTensorApprox a χ 1 i j =
        (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), tubularFluctuation a χ i j x₁ x₂) +
          tubularCorrectorIntegrand a χ φ x₁ i j := by
      intro x₁
      have hi_φ : IntervalIntegrable
          (fun x₂ ↦ (if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂)
          volume (-1 / 2) (1 / 2) :=
        (hcont_φ_in.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hi_u : IntervalIntegrable
          (fun x₂ ↦ a x₁ x₂ * partialCoord i (tubularCellDiff (φ j) (χ j)) x₁ x₂)
          volume (-1 / 2) (1 / 2) :=
        (hcont_u_in.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hi_fl : IntervalIntegrable
          (fun x₂ ↦ tubularFluctuation a χ i j x₁ x₂)
          volume (-1 / 2) (1 / 2) :=
        ((hi_φ.sub (intervalIntegrable_const (c := tubularTensorApprox a χ 1 i j))).sub
          hi_u).congr fun x₂ _ ↦ by linarith [hpt x₁ x₂]
      have hlhs : (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂)) -
            tubularTensorApprox a χ 1 i j =
          ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            (((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂) -
              tubularTensorApprox a χ 1 i j) := by
        rw [intervalIntegral.integral_sub hi_φ intervalIntegrable_const,
          intervalIntegral.integral_const]
        norm_num
      rw [hlhs, intervalIntegral.integral_congr (fun x₂ _ ↦ hpt x₁ x₂),
        tubularCorrectorIntegrand_apply, intervalIntegral.integral_add hi_fl hi_u]
    have houter : (∫ x₁ in (-δ / 2)..(δ / 2),
          (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂))) -
          δ * tubularTensorApprox a χ 1 i j =
        (∫ x₁ in (-δ / 2)..(δ / 2),
          ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), tubularFluctuation a χ i j x₁ x₂) +
          ∫ x₁ in (-δ / 2)..(δ / 2), tubularCorrectorIntegrand a χ φ x₁ i j := by
      have hlhs : (∫ x₁ in (-δ / 2)..(δ / 2),
            (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
              ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂))) -
            δ * tubularTensorApprox a χ 1 i j =
          ∫ x₁ in (-δ / 2)..(δ / 2),
            ((∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
              ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂)) -
              tubularTensorApprox a χ 1 i j) := by
        rw [intervalIntegral.integral_sub (hJ_φ_cont.intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hlhs, intervalIntegral.integral_congr (fun x₁ _ ↦ hinner_eq x₁),
        intervalIntegral.integral_add (hp_cont.intervalIntegrable _ _)
          (hJ_u_cont.intervalIntegrable _ _)]
    calc (1 / δ) * (∫ x₁ in (-δ / 2)..(δ / 2),
            ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
              ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂)) -
            tubularTensorApprox a χ 1 i j
        = (1 / δ) * ((∫ x₁ in (-δ / 2)..(δ / 2),
            ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
              ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂)) -
            δ * tubularTensorApprox a χ 1 i j) := by
          field_simp [hδ.ne']
      _ = (1 / δ) * (∫ x₁ in (-δ / 2)..(δ / 2),
            ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), tubularFluctuation a χ i j x₁ x₂) +
          (1 / δ) * ∫ x₁ in (-δ / 2)..(δ / 2), tubularCorrectorIntegrand a χ φ x₁ i j := by
          rw [houter]; ring
  · intro n φ hn hφ
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    ext i j
    simp only [tubularResonanceError_def, Matrix.sub_apply, Matrix.zero_apply,
      trueHomogenizedTensor2D_def]
    rw [tubularTensorApprox_apply a φ (n : ℝ) i j]
    have hdiff0 := fun j' ↦ tubularCellDiff_eq_zero_of_nat ha (hχ j') hn (hφ j')
    have heq_on : ∀ x₁ ∈ Icc (-(n : ℝ) / 2) ((n : ℝ) / 2),
        ∀ x₂ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          partialCoord i (φ j) x₁ x₂ = partialCoord i (χ j) x₁ x₂ := by
      intro x₁ hx₁ x₂ hx₂
      rcases (isUnitCellPeriodicSolution_def _ _ _).mp (hχ j) with ⟨hχ_sol, _⟩
      rcases (isTubularCellSolution_def _ _ _ _).mp hχ_sol with ⟨_, hχ_cd, _, _, _, _, _⟩
      have hφ_cd := ((isTubularCellSolution_def _ _ _ _).mp (hφ j)).2.1
      rw [partialCoord_def, partialCoord_def]
      split_ifs
      · have hS1_ud : UniqueDiffOn ℝ (Icc (-(n : ℝ) / 2) ((n : ℝ) / 2)) :=
          uniqueDiffOn_Icc (by linarith)
        have heq_s : EqOn (fun s ↦ φ j s x₂) (fun s ↦ χ j s x₂)
            (Icc (-(n : ℝ) / 2) ((n : ℝ) / 2)) := by
          intro s hs
          have h := hdiff0 j (s, x₂) (by rw [tubularDomain_def]; exact ⟨hs, hx₂⟩)
          rw [tubularCellDiff_def] at h
          exact sub_eq_zero.mp h
        have hd1 := ((hasDerivAt_partialX1 hφ_cd (by norm_num) x₁ x₂).hasDerivWithinAt.congr
          heq_s.symm (heq_s hx₁).symm).derivWithin (hS1_ud x₁ hx₁)
        have hd2 := (hasDerivAt_partialX1 hχ_cd (by norm_num) x₁ x₂).hasDerivWithinAt.derivWithin
          (hS1_ud x₁ hx₁)
        exact hd1.symm.trans hd2
      · have hS2_ud : UniqueDiffOn ℝ (Icc (-1 / 2 : ℝ) (1 / 2)) := uniqueDiffOn_Icc (by norm_num)
        have heq_s : EqOn (fun s ↦ φ j x₁ s) (fun s ↦ χ j x₁ s)
            (Icc (-1 / 2 : ℝ) (1 / 2)) := by
          intro s hs
          have h := hdiff0 j (x₁, s) (by rw [tubularDomain_def]; exact ⟨hx₁, hs⟩)
          rw [tubularCellDiff_def] at h
          exact sub_eq_zero.mp h
        have hd1 := ((hasDerivAt_partialX2 hφ_cd (by norm_num) x₁ x₂).hasDerivWithinAt.congr
          heq_s.symm (heq_s hx₂).symm).derivWithin (hS2_ud x₂ hx₂)
        have hd2 := (hasDerivAt_partialX2 hχ_cd (by norm_num) x₁ x₂).hasDerivWithinAt.derivWithin
          (hS2_ud x₂ hx₂)
        exact hd1.symm.trans hd2
    have hcongr_n : (∫ x₁ in (-(n : ℝ) / 2)..((n : ℝ) / 2),
          ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (φ j) x₁ x₂)) =
        ∫ x₁ in (-(n : ℝ) / 2)..((n : ℝ) / 2),
          ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (χ j) x₁ x₂) := by
      refine intervalIntegral.integral_congr (fun x₁ hx₁ ↦ ?_)
      rw [uIcc_of_le (by linarith)] at hx₁
      refine intervalIntegral.integral_congr (fun x₂ hx₂ ↦ ?_)
      rw [uIcc_of_le (by norm_num)] at hx₂
      rw [heq_on x₁ hx₁ x₂ hx₂]
    rw [hcongr_n]
    rcases hptilde_props i j with ⟨hp_cont, hp_per, hp_mean⟩
    let p_tilde := fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), tubularFluctuation a χ i j x₁ x₂
    let J_χ := fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
      ((if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (χ j) x₁ x₂)
    have hJ_eq : ∀ x₁, J_χ x₁ = p_tilde x₁ + tubularTensorApprox a χ 1 i j := by
      intro x₁
      rcases (isUnitCellPeriodicSolution_def _ _ _).mp (hχ j) with ⟨hχ_sol, _⟩
      rcases (isTubularCellSolution_def _ _ _ _).mp hχ_sol with ⟨_, hχ_cd, _, _, _, _, _⟩
      have hc : Continuous (fun x₂ ↦
          (if i = j then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord i (χ j) x₁ x₂) := by
        have hc0 : Continuous (fun x₂ ↦ if i = j then a x₁ x₂ else 0) := by
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte]
            exact ha_cd.continuous.comp (continuous_const.prodMk continuous_id)
          · simp only [hij, ↓reduceIte]; exact continuous_const
        have hc1 : Continuous (fun x₂ ↦ partialCoord i (χ j) x₁ x₂) := by
          fin_cases i
          · have hfn : (fun x₂ ↦ partialCoord (⟨0, by decide⟩ : Fin 2) (χ j) x₁ x₂) =
                fun x₂ ↦ partialX1 (χ j) x₁ x₂ := funext fun x₂ ↦ by simp [partialCoord_def]
            rw [hfn]
            exact (continuous_uncurry_partialX1 (hχ_cd.of_le one_le_two)).comp
              (continuous_const.prodMk continuous_id)
          · have hfn : (fun x₂ ↦ partialCoord (⟨1, by decide⟩ : Fin 2) (χ j) x₁ x₂) =
                fun x₂ ↦ partialX2 (χ j) x₁ x₂ := funext fun x₂ ↦ by simp [partialCoord_def]
            rw [hfn]
            exact (continuous_uncurry_partialX2 (hχ_cd.of_le one_le_two)).comp
              (continuous_const.prodMk continuous_id)
        exact hc0.add ((ha_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul hc1)
      dsimp only [p_tilde, J_χ]
      simp_rw [tubularFluctuation_def, trueHomogenizedTensor2D_def]
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const]
      norm_num
    have hpt_0n : ∀ m : ℕ, ∫ x₁ in (0 : ℝ)..(m : ℝ), p_tilde x₁ = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hp_cont.intervalIntegrable 0 m) (hp_cont.intervalIntegrable m ((m + 1 : ℕ) : ℝ)), ih,
          zero_add]
        have hp := hp_per.intervalIntegral_add_eq m 0
        have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [zero_add] at hp
        rw [hm1, hp, ← unitPeriodMean_def]
        exact hp_mean
    have hp_per_n : Periodic p_tilde (n : ℝ) := fun x₁ ↦ by
      have h := hp_per.nat_mul n x₁
      rwa [mul_one] at h
    have hpt_symm : ∫ x₁ in (-(n : ℝ) / 2)..((n : ℝ) / 2), p_tilde x₁ = 0 := by
      have hsh := hp_per_n.intervalIntegral_add_eq (-(n : ℝ) / 2) 0
      have h1 : -(n : ℝ) / 2 + (n : ℝ) = (n : ℝ) / 2 := by ring
      rw [h1, zero_add] at hsh
      exact hsh.trans (hpt_0n n)
    change (1 / (n : ℝ)) * (∫ x₁ in (-(n : ℝ) / 2)..((n : ℝ) / 2), J_χ x₁) -
      tubularTensorApprox a χ 1 i j = 0
    simp_rw [hJ_eq]
    rw [intervalIntegral.integral_add (hp_cont.intervalIntegrable _ _) intervalIntegrable_const,
      hpt_symm, zero_add, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hn_pos.ne']
    ring

/-- **Sharp Symmetry Condition for Off-Diagonal Vanishing (`two_d_tube_error.tex:215-217`)**:
if the isotropic conductivity $a$ is reflection-symmetric in $x_2$ ($a(x_1, -x_2) = a(x_1, x_2)$),
then $\rho(\delta)$ (and hence $\overline{a} = \rho(1)$) is diagonal ($\rho_{0, 1} = \rho_{1, 0} =
0$). (By contrast, oblique $1$-periodic isotropic conductivities have $\overline{a}_{0, 1} \neq 0$;
see `counterexample_isotropic_offdiag_homogenized_nonzero`.) -/
theorem tubular_tensors_diagonal_of_reflection_symm {a : ℝ → ℝ → ℝ} {lam Lam δ : ℝ}
    (ha : IsTubularConductivity a lam Lam) (hsymm : ∀ x₁ x₂, a x₁ (-x₂) = a x₁ x₂)
    {φ : Fin 2 → ℝ → ℝ → ℝ} (hφ : ∀ j, IsTubularCellSolution a δ j (φ j)) :
    tubularTensorApprox a φ δ 0 1 = 0 ∧ tubularTensorApprox a φ δ 1 0 = 0 := by
  have ha_cd := ((isTubularConductivity_def _ _ _).mp ha).2.2.1
  have hp2_refl : ∀ {f : ℝ → ℝ → ℝ}, ContDiff ℝ 1 (Function.uncurry f) →
      ∀ x₁ x₂, partialX2 (fun s₁ s₂ ↦ f s₁ (-s₂)) x₁ x₂ = -partialX2 f x₁ (-x₂) := by
    intro f hf x₁ x₂
    rw [partialX2_def]
    exact (((hasDerivAt_partialX2 hf one_ne_zero x₁ (-x₂)).comp x₂
      (hasDerivAt_id x₂).neg).congr_deriv (by ring)).deriv
  have hdiv_refl : ∀ {f : ℝ → ℝ → ℝ}, ContDiff ℝ 2 (Function.uncurry f) →
      ∀ x₁ x₂, divFlux2D a (fun s₁ s₂ ↦ f s₁ (-s₂)) x₁ x₂ = divFlux2D a f x₁ (-x₂) := by
    intro f hf x₁ x₂
    rw [divFlux2D_def, divFlux2D_def]
    have hF1 : (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 (fun u₁ u₂ ↦ f u₁ (-u₂)) s₁ s₂) =
        fun s₁ s₂ ↦ a s₁ (-s₂) * partialX1 f s₁ (-s₂) := by
      ext s₁ s₂; rw [hsymm s₁ s₂, partialX1_def, partialX1_def]
    have hF2 : (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 (fun u₁ u₂ ↦ f u₁ (-u₂)) s₁ s₂) =
        fun s₁ s₂ ↦ -(a s₁ (-s₂) * partialX2 f s₁ (-s₂)) := by
      ext s₁ s₂; rw [hsymm s₁ s₂, hp2_refl (hf.of_le one_le_two) s₁ s₂]; ring
    rw [hF1, hF2]
    have hd2_neg : partialX2 (fun s₁ s₂ ↦ -(a s₁ (-s₂) * partialX2 f s₁ (-s₂))) x₁ x₂ =
        partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 f s₁ s₂) x₁ (-x₂) := by
      let G : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ a s₁ s₂ * partialX2 f s₁ s₂
      have hG_cd : ContDiff ℝ 1 (Function.uncurry G) :=
        ha_cd.mul (contDiff_one_uncurry_partialX2 hf)
      rw [partialX2_def]
      exact ((((hasDerivAt_partialX2 hG_cd one_ne_zero x₁ (-x₂)).comp x₂
        (hasDerivAt_id x₂).neg).neg).congr_deriv (by ring)).deriv
    rw [hd2_neg, partialX1_def, partialX1_def]
  have h01 : tubularTensorApprox a φ δ 0 1 = 0 := by
    rcases (isTubularCellSolution_def _ _ _ _).mp (hφ 1) with
      ⟨hδ, hcd1, hper2_1, hbval1, hbfl1, hmean1, hpde1⟩
    let φ1_odd : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ -φ 1 x₁ (-x₂)
    have hφ1_odd_cd : ContDiff ℝ 2 (Function.uncurry φ1_odd) :=
      (hcd1.comp (contDiff_fst.prodMk contDiff_snd.neg)).neg
    have hφ1_odd_sol : IsTubularCellSolution a δ 1 φ1_odd := by
      refine (isTubularCellSolution_def _ _ _ _).mpr ⟨hδ, hφ1_odd_cd, ?_, ?_, ?_, ?_, ?_⟩
      · intro x₁ x₂
        dsimp only [φ1_odd]
        have harg : -(x₂ + 1) = (-x₂ - 1) := by ring
        have hp := hper2_1 x₁ (-x₂ - 1)
        have harg2 : -x₂ - 1 + 1 = -x₂ := by ring
        rw [harg2] at hp
        rw [harg, ← hp]
      · intro x₂; dsimp only [φ1_odd]; rw [hbval1 (-x₂)]
      · intro x₂
        have hp1_neg : ∀ s, partialX1 φ1_odd s x₂ = -partialX1 (φ 1) s (-x₂) := fun s ↦ by
          rw [partialX1_def]
          exact ((hasDerivAt_partialX1 hcd1 (by norm_num) s (-x₂)).neg).deriv
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte, add_zero, hp1_neg]
        have hb := hbfl1 (-x₂)
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte, add_zero] at hb
        rw [← hsymm (-δ / 2) x₂, ← hsymm (δ / 2) x₂]
        linarith
      · have hcongr : ∀ x₁, (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), φ1_odd x₁ x₂) =
            -∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), φ 1 x₁ x₂ := by
          intro x₁
          dsimp only [φ1_odd]
          rw [intervalIntegral.integral_neg]
          congr 1
          have hcomp := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := 1 / 2)
            (fun s ↦ φ 1 x₁ s)
          have hl1 : -(1 / 2 : ℝ) = -1 / 2 := by ring
          have hl2 : -(-1 / 2 : ℝ) = 1 / 2 := by ring
          rw [hl1, hl2] at hcomp
          exact hcomp
        simp_rw [hcongr]
        rw [intervalIntegral.integral_neg, hmean1, neg_zero]
      · intro x₁ hx₁ x₂
        have hdiv_neg : divFlux2D a φ1_odd x₁ x₂ = -divFlux2D a (φ 1) x₁ (-x₂) := by
          rw [← hdiv_refl hcd1 x₁ x₂]
          let g_r := fun s₁ s₂ ↦ φ 1 s₁ (-s₂)
          have hg_cd : ContDiff ℝ 2 (Function.uncurry g_r) :=
            hcd1.comp (contDiff_fst.prodMk contDiff_snd.neg)
          rw [divFlux2D_def, divFlux2D_def]
          have hp1_n : ∀ s₁ s₂, partialX1 φ1_odd s₁ s₂ = -partialX1 g_r s₁ s₂ := fun s₁ s₂ ↦ by
            rw [partialX1_def]
            exact ((hasDerivAt_partialX1 hg_cd (by norm_num) s₁ s₂).neg).deriv
          have hp2_n : ∀ s₁ s₂, partialX2 φ1_odd s₁ s₂ = -partialX2 g_r s₁ s₂ := fun s₁ s₂ ↦ by
            rw [partialX2_def]
            exact ((hasDerivAt_partialX2 hg_cd (by norm_num) s₁ s₂).neg).deriv
          have h1 : partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 φ1_odd s₁ s₂) x₁ x₂ =
              -partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 g_r s₁ s₂) x₁ x₂ := by
            have hd := ((hasDerivAt_partialX1 (f := fun s₁ s₂ ↦ a s₁ s₂ * partialX1 g_r s₁ s₂)
              (ha_cd.mul (contDiff_one_uncurry_partialX1 hg_cd))
              one_ne_zero x₁ x₂).neg)
            have hfn : (fun s ↦ -(a s x₂ * partialX1 g_r s x₂)) =
                fun s ↦ a s x₂ * partialX1 φ1_odd s x₂ := by ext s; rw [hp1_n]; ring
            rw [partialX1_def]
            exact (hd.congr_of_eventuallyEq
              (Eventually.of_forall (congrFun hfn.symm))).deriv
          have h2 : partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 φ1_odd s₁ s₂) x₁ x₂ =
              -partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 g_r s₁ s₂) x₁ x₂ := by
            have hd := ((hasDerivAt_partialX2 (f := fun s₁ s₂ ↦ a s₁ s₂ * partialX2 g_r s₁ s₂)
              (ha_cd.mul (contDiff_one_uncurry_partialX2 hg_cd))
              one_ne_zero x₁ x₂).neg)
            have hfn : (fun s ↦ -(a x₁ s * partialX2 g_r x₁ s)) =
                fun s ↦ a x₁ s * partialX2 φ1_odd x₁ s := by ext s; rw [hp2_n]; ring
            rw [partialX2_def]
            exact (hd.congr_of_eventuallyEq
              (Eventually.of_forall (congrFun hfn.symm))).deriv
          rw [h1, h2]; ring
        have hp_a : partialCoord 1 a x₁ x₂ = -partialCoord 1 a x₁ (-x₂) := by
          simp only [partialCoord_def, Fin.isValue, one_ne_zero, ↓reduceIte]
          have hfn : (fun s ↦ a x₁ s) = fun s ↦ a x₁ (-s) := funext fun s ↦ (hsymm x₁ s).symm
          conv_lhs => rw [partialX2_def, hfn, ← partialX2_def (fun s₁ s₂ ↦ a s₁ (-s₂)) x₁ x₂]
          exact hp2_refl ha_cd x₁ x₂
        rw [hdiv_neg, hp_a]
        linarith [hpde1 x₁ hx₁ (-x₂)]
    have heq_odd := tubularCellSolution_unique ha (hφ 1) hφ1_odd_sol
    rw [tubularTensorApprox_apply]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, zero_add, partialCoord_def]
    have hinner0 : ∀ x₁ ∈ uIcc (-δ / 2) (δ / 2),
        ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), a x₁ x₂ * partialX1 (φ 1) x₁ x₂ = 0 := by
      rw [uIcc_of_le (by linarith)]
      intro x₁ hx₁
      have hS1_ud : UniqueDiffOn ℝ (Icc (-δ / 2) (δ / 2)) := uniqueDiffOn_Icc (by linarith)
      have hp1_odd_on : ∀ x₂ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          partialX1 (φ 1) x₁ (-x₂) = -partialX1 (φ 1) x₁ x₂ := by
        intro x₂ hx₂
        have hnx₂ : -x₂ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hx₂.2], by linarith [hx₂.1]⟩
        have heq_s :
            EqOn (fun s ↦ φ 1 s (-x₂)) (fun s ↦ -φ 1 s x₂) (Icc (-δ / 2) (δ / 2)) := by
          intro s hs
          have h := heq_odd (s, -x₂) (by rw [tubularDomain_def]; exact ⟨hs, hnx₂⟩)
          dsimp only [φ1_odd] at h
          rw [neg_neg] at h
          exact h
        have hd1 := ((hasDerivAt_partialX1 hcd1 (by norm_num) x₁ (-x₂)).hasDerivWithinAt.congr
          heq_s.symm (heq_s hx₁).symm).derivWithin (hS1_ud x₁ hx₁)
        have hd2 :=
          (((hasDerivAt_partialX1 hcd1 (by norm_num) x₁ x₂).neg).hasDerivWithinAt).derivWithin
            (hS1_ud x₁ hx₁)
        exact hd1.symm.trans hd2
      let f_in := fun x₂ ↦ a x₁ x₂ * partialX1 (φ 1) x₁ x₂
      have hcomp := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := 1 / 2) f_in
      have hl1 : -(1 / 2 : ℝ) = -1 / 2 := by ring
      have hl2 : -(-1 / 2 : ℝ) = 1 / 2 := by ring
      rw [hl1, hl2] at hcomp
      have hcongr_neg : (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), f_in (-x₂)) =
          -∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), f_in x₂ := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr (fun x₂ hx₂ ↦ ?_)
        rw [uIcc_of_le (by norm_num)] at hx₂
        dsimp only [f_in]
        rw [hsymm x₁ x₂, hp1_odd_on x₂ hx₂]; ring
      linarith
    rw [intervalIntegral.integral_congr hinner0, intervalIntegral.integral_zero, mul_zero]
  have h10 : tubularTensorApprox a φ δ 1 0 = 0 := by
    rcases (isTubularCellSolution_def _ _ _ _).mp (hφ 0) with
      ⟨hδ, hcd0, hper2_0, hbval0, hbfl0, hmean0, hpde0⟩
    let φ0_ev : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ φ 0 x₁ (-x₂)
    have hφ0_ev_cd : ContDiff ℝ 2 (Function.uncurry φ0_ev) :=
      hcd0.comp (contDiff_fst.prodMk contDiff_snd.neg)
    have hφ0_ev_sol : IsTubularCellSolution a δ 0 φ0_ev := by
      refine (isTubularCellSolution_def _ _ _ _).mpr ⟨hδ, hφ0_ev_cd, ?_, ?_, ?_, ?_, ?_⟩
      · intro x₁ x₂
        dsimp only [φ0_ev]
        have hp := hper2_0 x₁ (-x₂ - 1)
        have harg1 : -(x₂ + 1) = -x₂ - 1 := by ring
        have harg2 : -x₂ - 1 + 1 = -x₂ := by ring
        rw [harg2] at hp
        rw [harg1, ← hp]
      · intro x₂; exact hbval0 (-x₂)
      · intro x₂
        have hp1_ev : ∀ s, partialX1 φ0_ev s x₂ = partialX1 (φ 0) s (-x₂) := fun s ↦ by
          rw [partialX1_def, partialX1_def]
        rw [hp1_ev, hp1_ev, ← hsymm (-δ / 2) x₂, ← hsymm (δ / 2) x₂]
        exact hbfl0 (-x₂)
      · have hcongr : ∀ x₁, (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), φ0_ev x₁ x₂) =
            ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), φ 0 x₁ x₂ := by
          intro x₁
          have hcomp := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := 1 / 2)
            (fun s ↦ φ 0 x₁ s)
          have hl1 : -(1 / 2 : ℝ) = -1 / 2 := by ring
          have hl2 : -(-1 / 2 : ℝ) = 1 / 2 := by ring
          rw [hl1, hl2] at hcomp
          exact hcomp
        simp_rw [hcongr]
        exact hmean0
      · intro x₁ hx₁ x₂
        rw [hdiv_refl hcd0 x₁ x₂, partialCoord_def]
        simp only [↓reduceIte]
        have hp := hpde0 x₁ hx₁ (-x₂)
        rw [partialCoord_def] at hp
        simp only [↓reduceIte] at hp
        have hp1_a : partialX1 a x₁ x₂ = partialX1 a x₁ (-x₂) := by
          have hfn : (fun s ↦ a s x₂) = fun s ↦ a s (-x₂) := funext fun s ↦ (hsymm s x₂).symm
          rw [partialX1_def, hfn, ← partialX1_def]
        rwa [hp1_a]
    have heq_ev := tubularCellSolution_unique ha (hφ 0) hφ0_ev_sol
    rw [tubularTensorApprox_apply]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, zero_add, partialCoord_def]
    have hinner0 : ∀ x₁ ∈ uIcc (-δ / 2) (δ / 2),
        ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), a x₁ x₂ * partialX2 (φ 0) x₁ x₂ = 0 := by
      rw [uIcc_of_le (by linarith)]
      intro x₁ hx₁
      have hS2_ud : UniqueDiffOn ℝ (Icc (-1 / 2 : ℝ) (1 / 2)) := uniqueDiffOn_Icc (by norm_num)
      have hp2_odd_on : ∀ x₂ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          partialX2 (φ 0) x₁ (-x₂) = -partialX2 (φ 0) x₁ x₂ := by
        intro x₂ hx₂
        have heq_s : EqOn (fun s ↦ φ 0 x₁ s) (fun s ↦ φ0_ev x₁ s) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
          fun s hs ↦ heq_ev (x₁, s) (by rw [tubularDomain_def]; exact ⟨hx₁, hs⟩)
        have hd1 := (hasDerivAt_partialX2 hcd0 (by norm_num) x₁ x₂).hasDerivWithinAt.derivWithin
          (hS2_ud x₂ hx₂)
        have hd2 := (((hasDerivAt_partialX2 hφ0_ev_cd (by norm_num) x₁ x₂).hasDerivWithinAt.congr
          heq_s (heq_s hx₂))).derivWithin (hS2_ud x₂ hx₂)
        have hd_ev : partialX2 φ0_ev x₁ x₂ = -partialX2 (φ 0) x₁ (-x₂) :=
          hp2_refl (hcd0.of_le one_le_two) x₁ x₂
        linarith [hd1.symm.trans hd2, hd_ev]
      let f_in := fun x₂ ↦ a x₁ x₂ * partialX2 (φ 0) x₁ x₂
      have hcomp := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := 1 / 2) f_in
      have hl1 : -(1 / 2 : ℝ) = -1 / 2 := by ring
      have hl2 : -(-1 / 2 : ℝ) = 1 / 2 := by ring
      rw [hl1, hl2] at hcomp
      have hcongr_neg : (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), f_in (-x₂)) =
          -∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), f_in x₂ := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr (fun x₂ hx₂ ↦ ?_)
        rw [uIcc_of_le (by norm_num)] at hx₂
        dsimp only [f_in]
        rw [hsymm x₁ x₂, hp2_odd_on x₂ hx₂]; ring
      linarith
    rw [intervalIntegral.integral_congr hinner0, intervalIntegral.integral_zero, mul_zero]
  exact ⟨h01, h10⟩

end Papers.arxiv_2308_07563

end
