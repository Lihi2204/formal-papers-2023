module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Sau, "Concentration and local
   smoothness of the averaging process", arXiv:2311.14176, https://arxiv.org/abs/2311.14176,
   DOI: https://doi.org/10.1214/24-ejp1154. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14176.CoupledWalks
public import Papers.arxiv_2311_14176.MixingAndDissipation
public import Papers.arxiv_2311_14176.RenewalEquation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Smoothness, Pointwise Gradient Estimates, and $L^2$ Mixing Bound

Formalizes Section 2.1 (`th:local-conv`, `eq:estimate-dir-RW`, `pr:grad-estimates`, `cor:l2-bound`),
Section 4.4 (`sec:proof-local-conv-conclusion`), and the gradient-estimate half of Section 6
(`sec:proofs-propositions`) of Federico Sau, *Concentration and local smoothness of the averaging
process* (`arXiv:2311.14176`).

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.14176».exists_rw_dirichletForm_bounds`: two-sided multi-scale estimate for the
  random-walk Dirichlet form (`eq:estimate-dir-RW`, `main.tex` lines 330–333).
* `Papers.«arxiv-2311.14176».exists_local_smoothness_lower_bound`,
  `Papers.«arxiv-2311.14176».exists_local_smoothness_bounds`,
  `Papers.«arxiv-2311.14176».exists_integral_dirichletForm_etaKernel_bounds`,
  `Papers.«arxiv-2311.14176».exists_local_smoothness_diffusive_bounds`: Theorem 2.1
  (`th:local-conv`, `eq:local-conv`, `main.tex` lines 322–328 and 788–794) and diffusive-timescale
  $\Theta(1 / N^2)$ smoothness (`main.tex` line 337).
* `Papers.«arxiv-2311.14176».exists_pointwise_grad_sq_le`,
  `Papers.«arxiv-2311.14176».exists_pointwise_grad_sq_le_of_dist`: Proposition 2.2
  (`pr:grad-estimates`, `main.tex` lines 347–353 and 853–874).
* `Papers.«arxiv-2311.14176».exists_avgLpMoment_two_pi_single_zero_le`,
  `Papers.«arxiv-2311.14176».exists_avgLpMoment_two_le`: Corollary 2.3 (`cor:l2-bound`, `main.tex`
  lines 358–364).

## Source correspondence

* `main.tex` (`arXiv:2311.14176`):
  * Theorem 2.1 (`th:local-conv`, `eq:local-conv`), `eq:estimate-dir-RW`, diffusive display (line
    337), and Section 4.4 (`sec:proof-local-conv-conclusion`).
  * Proposition 2.2 (`pr:grad-estimates`) and Section 6 (`eq:chapman-kolmogorov`, lines 853–874).
  * Corollary 2.3 (`cor:l2-bound`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14176

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped BigOperators Matrix Topology

/-! ### 1. Local Smoothness (Theorem 2.1) and Diffusive Scaling -/

/-- Two-sided multi-scale estimate on the Dirichlet form of the discrete torus heat kernel
(`eq:estimate-dir-RW`, `main.tex` lines 330–333), valid for every `1 ≤ d`, `3 ≤ N`, and `0 ≤ t`. -/
theorem exists_rw_dirichletForm_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∃ C₁' > 0, ∃ C₂' > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, 0 ≤ t →
      C₁' * torusDirichletScale d N t ≤
        torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) ∧
      torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) ≤
        C₂' * torusDirichletScale d N t :=
  exists_torusDirichletForm_heatKernelMatrix_bounds hd

/-- Uniform-in-`N` strict local-smoothness lower bound (`eq:local-conv` lower half, `main.tex`
line 325), valid for all `1 ≤ d`, `3 ≤ N`, and `0 ≤ t`. -/
theorem exists_local_smoothness_lower_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C₁ > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, 0 ≤ t →
      (1 + C₁ * min t 1) *
          torusDirichletForm d N
            (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) ≤
        ∫ ω, torusDirichletForm d N
          (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N := by
  obtain ⟨c, hc, hlb⟩ := exists_exp_min_mul_le_renewalUnknownU hd
  refine ⟨c, hc.1, fun {N} _ hN {t} ht ↦ ?_⟩
  have hdN_pos : (0 : ℝ) < (d : ℝ) * (N : ℝ) ^ d :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (Nat.cast_pos.mpr (by omega)) d)
  have h1 : 1 + c * min t 1 ≤ Real.exp (c * min 1 t) := by
    rw [min_comm t 1]
    linarith [Real.add_one_le_exp (c * min 1 t)]
  have h2 := (mul_le_mul_of_nonneg_right h1 (renewalSourceG_nonneg hd hN t)).trans (hlb hN ht)
  have h3 := mul_le_mul_of_nonneg_left h2 hdN_pos.le
  have hlhs : (d : ℝ) * (N : ℝ) ^ d * ((1 + c * min t 1) * renewalSourceG d N t) =
      (1 + c * min t 1) * torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) := by
    rw [← dirichletForm_rw_div_eq_renewalSourceG d N hd hN ht]
    field_simp [hdN_pos.ne']
  have hrhs : (d : ℝ) * (N : ℝ) ^ d * renewalUnknownU d N t =
      ∫ ω, torusDirichletForm d N
        (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N := by
    rw [← dirichletForm_avg_div_eq_renewalUnknownU d N hd hN ht]
    field_simp [hdN_pos.ne']
  rwa [hlhs, hrhs] at h3

private lemma rpow_half_add_one_eq_sqrt_pow {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    t ^ ((d : ℝ) / 2 + 1) = √t ^ (d + 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1; push_cast; ring

private lemma rpow_half_eq_sqrt_pow {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    t ^ ((d : ℝ) / 2) = √t ^ d := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1; ring

private lemma renewalUnknownU_le_one_of_nonneg {d N : ℕ} [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    renewalUnknownU d N t ≤ 1 := by
  rw [renewalUnknownU_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ht h)]
  linarith [diffKernel_le_one d N ht 0 0, diffKernel_nonneg d N ht (torusUnitVec d N) 0]

/-- Two-sided multi-scale comparison for the expected Dirichlet form of `etaKernel` against the
deterministic random-walk Dirichlet form: for every `1 ≤ d`, sufficiently large `N`, and every
`0 ≤ t`, the expected Dirichlet form of `etaKernel` exceeds the random-walk Dirichlet form by a
strict short-time gain `1 + C₁ * min t 1` below and is bounded above up to
`C₂ * exp(B * t / N ^ (d + 2))`. -/
theorem exists_local_smoothness_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∃ B > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ {t : ℝ}, 0 ≤ t →
        (1 + C₁ * min t 1) *
            torusDirichletForm d N
              (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) ≤
          ∫ ω, torusDirichletForm d N
            (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N ∧
        ∫ ω, torusDirichletForm d N
            (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N ≤
          C₂ * Real.exp (B * t / (N : ℝ) ^ (d + 2)) *
            torusDirichletForm d N
              (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) := by
  obtain ⟨C₁, hC₁, hlb⟩ := exists_local_smoothness_lower_bound hd
  obtain ⟨B, hB, C_U, hCU, N₀, hN₀, hU_le⟩ := exists_renewalMajorantU_le hd
  obtain ⟨C₁', hC₁', _, _, hrw_bd⟩ := exists_torusDirichletForm_heatKernelMatrix_bounds hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let C₂ : ℝ := max ((d : ℝ) * C_U / C₁') ((d : ℝ) * Real.exp (4 * Real.pi ^ 2) / C₁')
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨B, hB, C₁, hC₁, C₂, hC₂_pos, N₀, hN₀, fun {N} _ hN {t} ht ↦ ⟨hlb (hN₀.trans hN) ht, ?_⟩⟩
  have hN3 : 3 ≤ N := hN₀.trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hN_pos d
  have hNd2_pos : (0 : ℝ) < (N : ℝ) ^ (d + 2) := pow_pos hN_pos (d + 2)
  have hdNd_pos : (0 : ℝ) < (d : ℝ) * (N : ℝ) ^ d := mul_pos hd_pos hNd_pos
  have hrw_lb : C₁' * torusDirichletScale d N t ≤
      torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) :=
    (hrw_bd hN3 ht).1
  have havg_eq : ∫ ω, torusDirichletForm d N
      (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N =
      (d : ℝ) * (N : ℝ) ^ d * renewalUnknownU d N t := by
    have h := dirichletForm_avg_div_eq_renewalUnknownU d N hd hN3 ht
    field_simp [hd_pos.ne', hNd_pos.ne'] at h; linarith
  rw [havg_eq]
  by_cases ht1 : 1 ≤ t
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hmin_ge1 : 1 ≤ min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1)) := by
      rw [rpow_half_add_one_eq_sqrt_pow ht d]
      exact le_min (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N)))
        (one_le_pow₀ (Real.one_le_sqrt.mpr ht1))
    have hscale_eq : (d : ℝ) * (N : ℝ) ^ d *
        (C_U / min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2))) =
        ((d : ℝ) * C_U / C₁') * Real.exp (B * t / (N : ℝ) ^ (d + 2)) *
          (C₁' * torusDirichletScale d N t) := by
      rw [torusDirichletScale_def, max_eq_left hmin_ge1, Real.exp_add]
      field_simp [hC₁'.ne']
    have hu_bd : renewalUnknownU d N t ≤
        C_U / min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) :=
      (renewalUnknownU_le_renewalMajorantU hd hN3 ht).trans (hU_le hN ht_pos)
    calc
      (d : ℝ) * (N : ℝ) ^ d * renewalUnknownU d N t
        ≤ (d : ℝ) * (N : ℝ) ^ d *
            (C_U / min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1)) *
              Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2))) :=
          mul_le_mul_of_nonneg_left hu_bd hdNd_pos.le
      _ = ((d : ℝ) * C_U / C₁') * Real.exp (B * t / (N : ℝ) ^ (d + 2)) *
            (C₁' * torusDirichletScale d N t) := hscale_eq
      _ ≤ C₂ * Real.exp (B * t / (N : ℝ) ^ (d + 2)) *
            torusDirichletForm d N
              (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
            hrw_lb (mul_nonneg hC₁'.le (torusDirichletScale_nonneg d N t)) (by positivity)
  · replace ht1 : t ≤ 1 := (not_le.mp ht1).le
    have hmax1 : max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 = 1 := by
      rw [rpow_half_add_one_eq_sqrt_pow ht d]
      exact max_eq_right ((min_le_right _ _).trans
        (pow_le_one₀ (Real.sqrt_nonneg t) (Real.sqrt_le_one.mpr ht1)))
    have hτ_pos : 0 < torusRelaxationTime N := torusRelaxationTime_pos (by omega)
    have hτ_ge := sq_div_two_mul_pi_sq_le_torusRelaxationTime (N := N) (by omega)
    have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
    have hdiv_le : 2 * t / torusRelaxationTime N ≤ 4 * Real.pi ^ 2 := by
      rw [div_le_iff₀ hτ_pos]
      calc
        2 * t ≤ 2 * (N : ℝ) ^ 2 := by linarith
        _ = 4 * Real.pi ^ 2 * ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) := by
            field_simp [Real.pi_ne_zero]; ring
        _ ≤ 4 * Real.pi ^ 2 * torusRelaxationTime N :=
            mul_le_mul_of_nonneg_left hτ_ge (by positivity)
    have hexp_ge : Real.exp (-4 * Real.pi ^ 2) ≤ Real.exp (-2 * t / torusRelaxationTime N) :=
      Real.exp_le_exp.mpr (by rw [show -2 * t / torusRelaxationTime N =
        -(2 * t / torusRelaxationTime N) by ring]; linarith)
    have hscale_ge : (N : ℝ) ^ d ≤ Real.exp (4 * Real.pi ^ 2) * torusDirichletScale d N t := by
      rw [torusDirichletScale_def, hmax1, div_one]
      calc
        (N : ℝ) ^ d
          = (N : ℝ) ^ d * (Real.exp (4 * Real.pi ^ 2) * Real.exp (-4 * Real.pi ^ 2)) := by
              rw [← Real.exp_add]; norm_num
        _ ≤ (N : ℝ) ^ d *
              (Real.exp (4 * Real.pi ^ 2) * Real.exp (-2 * t / torusRelaxationTime N)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_ge (Real.exp_nonneg _)) hNd_pos.le
        _ = Real.exp (4 * Real.pi ^ 2) *
              ((N : ℝ) ^ d * Real.exp (-2 * t / torusRelaxationTime N)) := by ring
    have hexpB_ge1 : 1 ≤ Real.exp (B * t / (N : ℝ) ^ (d + 2)) :=
      Real.one_le_exp (div_nonneg (mul_nonneg hB.le ht) hNd2_pos.le)
    calc
      (d : ℝ) * (N : ℝ) ^ d * renewalUnknownU d N t
        ≤ (d : ℝ) * (N : ℝ) ^ d * 1 :=
            mul_le_mul_of_nonneg_left (renewalUnknownU_le_one_of_nonneg ht) hdNd_pos.le
      _ ≤ (d : ℝ) * (Real.exp (4 * Real.pi ^ 2) * torusDirichletScale d N t) := by
            linarith [mul_le_mul_of_nonneg_left hscale_ge hd_pos.le]
      _ = ((d : ℝ) * Real.exp (4 * Real.pi ^ 2) / C₁') * 1 *
            (C₁' * torusDirichletScale d N t) := by field_simp [hC₁'.ne']
      _ ≤ C₂ * Real.exp (B * t / (N : ℝ) ^ (d + 2)) *
            torusDirichletForm d N
              (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) :=
          mul_le_mul
            (mul_le_mul (le_max_right _ _) hexpB_ge1 zero_le_one hC₂_pos.le)
            hrw_lb (mul_nonneg hC₁'.le (torusDirichletScale_nonneg d N t)) (by positivity)

/-- Combined two-sided explicit profile bounds on the expected Dirichlet form of `etaKernel` in
terms of `torusDirichletScale`. -/
theorem exists_integral_dirichletForm_etaKernel_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∃ B > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ {t : ℝ}, 0 ≤ t →
        C₁ * torusDirichletScale d N t ≤
          ∫ ω, torusDirichletForm d N
            (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N ∧
        ∫ ω, torusDirichletForm d N
            (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N ≤
          C₂ * Real.exp (B * t / (N : ℝ) ^ (d + 2)) * torusDirichletScale d N t := by
  obtain ⟨B, hB, C₁_loc, hC₁_loc, C₂_loc, hC₂_loc, N₀, hN₀, hloc⟩ :=
    exists_local_smoothness_bounds hd
  obtain ⟨C₁', hC₁', C₂', hC₂', hrw⟩ := exists_rw_dirichletForm_bounds hd
  refine ⟨B, hB, C₁', hC₁', C₂_loc * C₂', mul_pos hC₂_loc hC₂', N₀, hN₀, fun {N} _ hN {t} ht ↦ ?_⟩
  have hN3 : 3 ≤ N := hN₀.trans hN
  obtain ⟨hloc_lb, hloc_ub⟩ := hloc hN ht
  obtain ⟨hrw_lb, hrw_ub⟩ := hrw hN3 ht
  refine ⟨hrw_lb.trans ?_, hloc_ub.trans ?_⟩
  · have h1 : 1 ≤ 1 + C₁_loc * min t 1 := by
      linarith [mul_nonneg hC₁_loc.le (le_min ht zero_le_one)]
    exact (le_mul_of_one_le_left
      (torusDirichletForm_nonneg d N _) h1).trans hloc_lb
  · calc
      C₂_loc * Real.exp (B * t / (N : ℝ) ^ (d + 2)) *
          torusDirichletForm d N
            (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x)
        ≤ C₂_loc * Real.exp (B * t / (N : ℝ) ^ (d + 2)) *
            (C₂' * torusDirichletScale d N t) :=
          mul_le_mul_of_nonneg_left hrw_ub (by positivity)
      _ = (C₂_loc * C₂') * Real.exp (B * t / (N : ℝ) ^ (d + 2)) *
            torusDirichletScale d N t := by ring

/-- Diffusive-timescale local smoothness (`main.tex` line 337): on any diffusive window
`t ∈ [a * N ^ 2, b * N ^ 2]` (`0 < a ≤ b`), the expected Dirichlet form of `etaKernel` is of exact
order `Θ(1 / N ^ 2)` for sufficiently large `N`. -/
theorem exists_local_smoothness_diffusive_bounds {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N →
        ∀ {t : ℝ}, t ∈ Set.Icc (a * (N : ℝ) ^ 2) (b * (N : ℝ) ^ 2) →
          c₁ / (N : ℝ) ^ 2 ≤
            ∫ ω, torusDirichletForm d N
              (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N ∧
          ∫ ω, torusDirichletForm d N
              (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N ≤
            c₂ / (N : ℝ) ^ 2 := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨B, hB, C₁, hC₁, C₂, hC₂, N₁, hN₁, hbd⟩ :=
    exists_integral_dirichletForm_etaKernel_bounds hd
  let m : ℝ := min 1 (√a ^ (d + 2))
  have hm_pos : 0 < m := lt_min zero_lt_one (pow_pos (Real.sqrt_pos.mpr ha) (d + 2))
  let c₁ : ℝ := C₁ * Real.exp (-4 * Real.pi ^ 2 * b)
  let c₂ : ℝ := C₂ * Real.exp (B * b) / m
  let N₀ : ℕ := max N₁ (⌈1 / √a⌉₊ + 1)
  refine ⟨c₁, by positivity, c₂, by positivity, N₀, hN₁.trans (le_max_left _ _),
    fun {N} _ hN {t} ht ↦ ?_⟩
  have hN_ge_N₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := hN₁.trans hN_ge_N₁
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have ht0 : 0 ≤ t := (mul_nonneg ha.le (sq_nonneg _)).trans ht.1
  have hsqrt_aN : 1 ≤ √a * (N : ℝ) := by
    have hceil : (⌈1 / √a⌉₊ : ℝ) ≤ N := by
      have : ⌈1 / √a⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
      exact_mod_cast (by omega : ⌈1 / √a⌉₊ ≤ N)
    have hdiv : 1 / √a ≤ N := (Nat.le_ceil _).trans hceil
    linarith [(div_le_iff₀ (Real.sqrt_pos.mpr ha)).mp hdiv]
  have ht_ge1 : 1 ≤ t := by
    have hsq : 1 ^ 2 ≤ (√a * (N : ℝ)) ^ 2 := pow_le_pow_left₀ zero_le_one hsqrt_aN 2
    rw [one_pow, mul_pow, Real.sq_sqrt ha.le] at hsq
    exact hsq.trans ht.1
  obtain ⟨hlb, hub⟩ := hbd hN_ge_N₁ ht0
  constructor
  · have hdenom_le : max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 ≤
        (N : ℝ) ^ (d + 2) :=
      max_le (min_le_left _ _) (one_le_pow₀ hN_ge1)
    have hτ_pos := torusRelaxationTime_pos (N := N) (by omega)
    have hτ_ge := sq_div_two_mul_pi_sq_le_torusRelaxationTime (N := N) (by omega)
    have hdiv : 2 * t / torusRelaxationTime N ≤ 4 * Real.pi ^ 2 * b := by
      rw [div_le_iff₀ hτ_pos]
      calc
        2 * t ≤ 2 * (b * (N : ℝ) ^ 2) := by linarith [ht.2]
        _ = (4 * Real.pi ^ 2 * b) * ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) := by
            field_simp [Real.pi_ne_zero]; ring
        _ ≤ (4 * Real.pi ^ 2 * b) * torusRelaxationTime N :=
            mul_le_mul_of_nonneg_left hτ_ge (by positivity)
    have hexp_ge : Real.exp (-4 * Real.pi ^ 2 * b) ≤ Real.exp (-2 * t / torusRelaxationTime N) :=
      Real.exp_le_exp.mpr (by rw [show -2 * t / torusRelaxationTime N =
        -(2 * t / torusRelaxationTime N) by ring]; linarith)
    calc
      c₁ / (N : ℝ) ^ 2
        = C₁ * ((N : ℝ) ^ d * Real.exp (-4 * Real.pi ^ 2 * b) / (N : ℝ) ^ (d + 2)) := by
            dsimp only [c₁]; rw [pow_add]; field_simp [hN_pos.ne']
      _ ≤ C₁ * torusDirichletScale d N t := by
            rw [torusDirichletScale_def]
            refine mul_le_mul_of_nonneg_left ?_ hC₁.le
            exact (div_le_div_of_nonneg_left (by positivity)
              (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hdenom_le).trans
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_ge (pow_nonneg hN_pos.le d)) (by positivity))
      _ ≤ _ := hlb
  · have hsqrt_ge : √a * (N : ℝ) ≤ √t := by
      rw [← Real.sqrt_sq hN_pos.le, ← Real.sqrt_mul ha.le]
      exact Real.sqrt_le_sqrt ht.1
    have hdenom_ge : m * (N : ℝ) ^ (d + 2) ≤
        max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 := by
      refine le_trans ?_ (le_max_left _ _)
      rw [rpow_half_add_one_eq_sqrt_pow ht0 d]
      refine le_min ?_ ?_
      · exact mul_le_of_le_one_left (pow_nonneg hN_pos.le _) (min_le_left 1 _)
      · calc
          m * (N : ℝ) ^ (d + 2)
            ≤ √a ^ (d + 2) * (N : ℝ) ^ (d + 2) :=
              mul_le_mul_of_nonneg_right (min_le_right 1 _) (pow_nonneg hN_pos.le _)
          _ = (√a * (N : ℝ)) ^ (d + 2) := (mul_pow _ _ _).symm
          _ ≤ √t ^ (d + 2) := pow_le_pow_left₀ (by positivity) hsqrt_ge (d + 2)
    have hexp_rel_le1 : Real.exp (-2 * t / torusRelaxationTime N) ≤ 1 := by
      have hτ_pos := torusRelaxationTime_pos (N := N) (by omega)
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ_pos.le)
    have hexp_B_le : Real.exp (B * t / (N : ℝ) ^ (d + 2)) ≤ Real.exp (B * b) := by
      refine Real.exp_le_exp.mpr ?_
      have hNd_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ d := one_le_pow₀ hN_ge1
      calc
        B * t / (N : ℝ) ^ (d + 2)
          ≤ B * (b * (N : ℝ) ^ 2) / (N : ℝ) ^ (d + 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hB.le) (by positivity)
        _ = (B * b) / (N : ℝ) ^ d := by rw [pow_add]; field_simp [hN_pos.ne']
        _ ≤ B * b := div_le_self (by positivity) hNd_ge1
    have hscale_le : torusDirichletScale d N t ≤ 1 / (m * (N : ℝ) ^ 2) := by
      rw [torusDirichletScale_def]
      calc
        (N : ℝ) ^ d * Real.exp (-2 * t / torusRelaxationTime N) /
            max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1
          ≤ ((N : ℝ) ^ d * 1) / (m * (N : ℝ) ^ (d + 2)) :=
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_rel_le1 (pow_nonneg hN_pos.le d))
              (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity)
                (mul_pos hm_pos (pow_pos hN_pos (d + 2))) hdenom_ge)
        _ = 1 / (m * (N : ℝ) ^ 2) := by rw [pow_add]; field_simp [hN_pos.ne', hm_pos.ne']
    calc
      ∫ ω, torusDirichletForm d N
          (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N
        ≤ C₂ * Real.exp (B * t / (N : ℝ) ^ (d + 2)) * torusDirichletScale d N t := hub
      _ ≤ C₂ * Real.exp (B * b) * (1 / (m * (N : ℝ) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_B_le hC₂.le) hscale_le
            (torusDirichletScale_nonneg d N t) (by positivity)
      _ = c₂ / (N : ℝ) ^ 2 := by dsimp only [c₂]; field_simp [hN_pos.ne', hm_pos.ne']

/-! ### 2. Pointwise Gradient Estimates (Proposition 2.2) -/

private lemma sq_sum_prob_le {ι : Type*} [Fintype ι] {w a : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) :
    (∑ i : ι, w i * a i) ^ 2 ≤ ∑ i : ι, w i * a i ^ 2 := by
  have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) :=
    Even.convexOn_pow (by decide : Even 2)
  simpa [smul_eq_mul] using
    hconv.map_sum_le (t := Finset.univ) (fun i _ ↦ hw0 i) hw1 (fun _ _ ↦ Set.mem_univ _)

private lemma integral_etaTransition_mul_grad_sq (d N : ℕ) [NeZero N] {s t : ℝ}
    (hs : 0 ≤ s) (_hst : s ≤ t) (z x y : Fin d → ZMod N) :
    ∫ ω, etaTransition d N 0 s ω 0 z *
        (etaTransition d N s t ω z x - etaTransition d N s t ω z y) ^ 2 ∂avgEnvLaw d N =
      heatKernelMatrix (torusSrwRate d N) s 0 z *
        ∫ ω, (etaKernel d N (t - s) z x ω - etaKernel d N (t - s) z y ω) ^ 2 ∂avgEnvLaw d N := by
  let μ := avgEnvLaw d N
  let f₁ : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ := fun M ↦ M 0 z
  let f₂ : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ := fun M ↦ (M z x - M z y) ^ 2
  have hf₁_cont : Continuous f₁ := by dsimp only [f₁]; fun_prop
  have hf₂_cont : Continuous f₂ := by dsimp only [f₂]; fun_prop
  have hmU := measurable_etaTransition d N 0 s
  have hmV := measurable_etaTransition d N s t
  have hmW := measurable_etaTransition d N 0 (t - s)
  let X : AvgEnv d N → ℝ := f₁ ∘ etaTransition d N 0 s
  let Y : AvgEnv d N → ℝ := f₂ ∘ etaTransition d N s t
  have hX_meas : Measurable X := hf₁_cont.measurable.comp hmU
  have hY_meas : Measurable Y := hf₂_cont.measurable.comp hmV
  have hind : IndepFun X Y μ :=
    (indepFun_etaTransition_of_le d N 0 le_rfl t).comp hf₁_cont.measurable hf₂_cont.measurable
  have hmap_prod : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    hind.map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply hX_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ.map Y) :=
    ⟨by rw [Measure.map_apply hY_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprod_eq : ∫ ω, X ω * Y ω ∂μ = (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) := by
    have h1 : ∫ ω, X ω * Y ω ∂μ = ∫ p : ℝ × ℝ, p.1 * p.2 ∂(μ.map (fun ω ↦ (X ω, Y ω))) := by
      symm
      exact integral_map (hX_meas.prodMk hY_meas).aemeasurable
        (continuous_fst.mul continuous_snd).aestronglyMeasurable
    have hiX : ∫ a : ℝ, a ∂(μ.map X) = ∫ ω, X ω ∂μ :=
      integral_map hX_meas.aemeasurable (f := id) aestronglyMeasurable_id
    have hiY : ∫ b : ℝ, b ∂(μ.map Y) = ∫ ω, Y ω ∂μ :=
      integral_map hY_meas.aemeasurable (f := id) aestronglyMeasurable_id
    rw [h1, hmap_prod, integral_prod_mul (f := fun a : ℝ ↦ a) (g := fun b : ℝ ↦ b), hiX, hiY]
  have hEX : ∫ ω, X ω ∂μ = heatKernelMatrix (torusSrwRate d N) s 0 z := by
    simp_rw [X, f₁, Function.comp_apply, ← etaKernel_def]
    exact integral_etaKernel_eq_heatKernelMatrix d N hs 0 z
  have hEY : ∫ ω, Y ω ∂μ =
      ∫ ω, (etaKernel d N (t - s) z x ω - etaKernel d N (t - s) z y ω) ^ 2 ∂μ := by
    simp_rw [etaKernel_def]
    change ∫ ω, f₂ (etaTransition d N s t ω) ∂μ = ∫ ω, f₂ (etaTransition d N 0 (t - s) ω) ∂μ
    rw [← integral_map hmV.aemeasurable hf₂_cont.aestronglyMeasurable,
      map_etaTransition_eq_sub d N s t,
      integral_map hmW.aemeasurable hf₂_cont.aestronglyMeasurable]
  simpa only [X, Y, f₁, f₂, Function.comp_apply] using hprod_eq.trans (by rw [hEX, hEY])

private lemma sum_integral_etaKernel_sub_sq_eq_dirichlet {d N : ℕ} [NeZero N] (hd : 1 ≤ d)
    (hN : 3 ≤ N) {r : ℝ} (hr : 0 ≤ r) {x y : Fin d → ZMod N}
    (hxy : (discreteTorusGraph d N).Adj x y) :
    ∑ z : Fin d → ZMod N,
        (∫ ω, (etaKernel d N r z x ω - etaKernel d N r z y ω) ^ 2 ∂avgEnvLaw d N) =
      (2 / ((d : ℝ) * (N : ℝ) ^ d)) *
        ∫ ω, torusDirichletForm d N
          (fun w ↦ etaKernel d N r 0 w ω / torusUniform d N w) ∂avgEnvLaw d N := by
  have hint_sq : ∀ z a b : Fin d → ZMod N,
      Integrable (fun ω ↦ etaKernel d N r z a ω * etaKernel d N r z b ω) (avgEnvLaw d N) :=
    fun z a b ↦ by
      simp_rw [etaKernel_def]
      exact integrable_comp_etaTransition d N (F := fun M ↦ M z a * M z b) (by fun_prop) 0 r
  have hterm : ∀ z : Fin d → ZMod N,
      (∫ ω, (etaKernel d N r z x ω - etaKernel d N r z y ω) ^ 2 ∂avgEnvLaw d N) =
        crwTransition d N r (z, z) (x, x) + crwTransition d N r (z, z) (y, y) -
          2 * crwTransition d N r (z, z) (x, y) := fun z ↦ by
    have hexp : (fun ω ↦ (etaKernel d N r z x ω - etaKernel d N r z y ω) ^ 2) =
        fun ω ↦ (etaKernel d N r z x ω * etaKernel d N r z x ω +
          etaKernel d N r z y ω * etaKernel d N r z y ω) -
            2 * (etaKernel d N r z x ω * etaKernel d N r z y ω) :=
      funext fun _ ↦ by ring
    rw [hexp, integral_sub (f := fun ω ↦ etaKernel d N r z x ω * etaKernel d N r z x ω +
          etaKernel d N r z y ω * etaKernel d N r z y ω)
        (g := fun ω ↦ 2 * (etaKernel d N r z x ω * etaKernel d N r z y ω))
        ((hint_sq z x x).add (hint_sq z y y)) ((hint_sq z x y).const_mul 2),
      integral_add (f := fun ω ↦ etaKernel d N r z x ω * etaKernel d N r z x ω)
        (g := fun ω ↦ etaKernel d N r z y ω * etaKernel d N r z y ω)
        (hint_sq z x x) (hint_sq z y y),
      integral_const_mul,
      integral_etaKernel_mul_eq_crwTransition d N hr z x x,
      integral_etaKernel_mul_eq_crwTransition d N hr z y y,
      integral_etaKernel_mul_eq_crwTransition d N hr z x y]
  have hdiag : ∀ a : Fin d → ZMod N,
      ∑ z : Fin d → ZMod N, crwTransition d N r (z, z) (a, a) =
        ∑ w : Fin d → ZMod N, crwTransition d N r (0, 0) (w, w) := fun a ↦ by
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun z ↦ ?_
    have hsym := crwTransition_symm d N r (z, z) (a, a)
    have htr := crwTransition_add_right d N r (a, a) (z, z) (-a)
    simpa [Equiv.subRight_apply, sub_eq_add_neg] using hsym.trans htr.symm
  have hoff : ∑ z : Fin d → ZMod N, crwTransition d N r (z, z) (x, y) =
      ∑ u : Fin d → ZMod N, crwTransition d N r (0, 0) (u + (x - y), u) := by
    refine Fintype.sum_equiv (Equiv.subLeft y) _ _ fun z ↦ ?_
    have htr := crwTransition_add_right d N r (z, z) (x, y) (-z)
    have h1 : crwTransition d N r (z + -z, z + -z) (x + -z, y + -z) =
        crwTransition d N r (0, 0) ((y - z) + (x - y), y - z) := by
      congr 2 <;> abel
    simpa [Equiv.subLeft_apply] using htr.symm.trans h1
  have hadj0 : (discreteTorusGraph d N).Adj 0 (x - y) := by
    have h1 := (discreteTorusGraph_adj_add_right d N x y (-y)).mpr hxy
    simpa [sub_eq_add_neg, SimpleGraph.adj_comm] using h1
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hdiag x, hdiag y, hoff]
  have hdir := dirichletForm_avg_div_eq_crw_diff d N hd hN hr hadj0
  calc
    (∑ w : Fin d → ZMod N, crwTransition d N r (0, 0) (w, w)) +
        (∑ w : Fin d → ZMod N, crwTransition d N r (0, 0) (w, w)) -
        2 * ∑ u : Fin d → ZMod N, crwTransition d N r (0, 0) (u + (x - y), u)
      = 2 * ((∑ w : Fin d → ZMod N, crwTransition d N r (0, 0) (w, w)) -
          ∑ u : Fin d → ZMod N, crwTransition d N r (0, 0) (u + (x - y), u)) := by ring
    _ = 2 * ((1 / ((d : ℝ) * (N : ℝ) ^ d)) *
          ∫ ω, torusDirichletForm d N
            (fun w ↦ etaKernel d N r 0 w ω / torusUniform d N w) ∂avgEnvLaw d N) := by rw [← hdir]
    _ = _ := by ring

/-- Pointwise discrete gradient estimate: for every `1 ≤ d`, sufficiently large `N`, every `0 ≤ t`,
and every adjacent pair `x, y` in `discreteTorusGraph d N`, the mean squared discrete gradient
`𝔼[(η_t(0, x) - η_t(0, y)) ^ 2]` decays at rate
`O(1 / max(min(N ^ (2 * d + 2), t ^ (d + 1)), 1) * exp(-2 * t / t_rel + B * t / N ^ (d + 2)))`. -/
theorem exists_pointwise_grad_sq_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ B > 0, ∃ C > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ {t : ℝ}, 0 ≤ t →
        ∀ {x y : Fin d → ZMod N}, (discreteTorusGraph d N).Adj x y →
          ∫ ω, (etaKernel d N t 0 x ω - etaKernel d N t 0 y ω) ^ 2 ∂avgEnvLaw d N ≤
            C / max (min ((N : ℝ) ^ (2 * d + 2)) (t ^ (d + 1))) 1 *
              Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) := by
  obtain ⟨C_hk, hC_hk, hhk⟩ := exists_heatKernelMatrix_torusSrwRate_le d
  obtain ⟨B, hB, _, _, C₂, hC₂, N₀, hN₀, hdir_bd⟩ :=
    exists_integral_dirichletForm_etaKernel_bounds hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let C : ℝ := C_hk * (2 * C₂ / (d : ℝ)) * (2 : ℝ) ^ (d + 1) * Real.exp (4 * Real.pi ^ 2)
  refine ⟨B, hB, C, by positivity, N₀, hN₀, fun {N} _ hN {t} ht {x y} hxy ↦ ?_⟩
  have hN3 : 3 ≤ N := hN₀.trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hN_pos d
  have hNd2_pos : (0 : ℝ) < (N : ℝ) ^ (d + 2) := pow_pos hN_pos (d + 2)
  let s : ℝ := min (t / 2) ((N : ℝ) ^ 2)
  have hs0 : 0 ≤ s := le_min (by linarith) (sq_nonneg _)
  have hs_le_half : s ≤ t / 2 := min_le_left _ _
  have hs_le_N2 : s ≤ (N : ℝ) ^ 2 := min_le_right _ _
  have hst : s ≤ t := hs_le_half.trans (by linarith)
  have hr0 : 0 ≤ t - s := sub_nonneg.mpr hst
  -- Step 1: Chapman-Kolmogorov + Jensen + independent increments.
  have hpt : ∀ ω : AvgEnv d N,
      (etaKernel d N t 0 x ω - etaKernel d N t 0 y ω) ^ 2 ≤
        ∑ z : Fin d → ZMod N, etaTransition d N 0 s ω 0 z *
          (etaTransition d N s t ω z x - etaTransition d N s t ω z y) ^ 2 := fun ω ↦ by
    rw [etaKernel_def, etaKernel_def, etaTransition_zero_sub_eq_sum d N hs0 hst x y ω]
    exact sq_sum_prob_le (fun z ↦ etaTransition_nonneg d N 0 s ω 0 z)
      ((isStochasticMatrix_etaTransition d N 0 s ω).row_sum 0)
  have hint_lhs : Integrable (fun ω ↦ (etaKernel d N t 0 x ω - etaKernel d N t 0 y ω) ^ 2)
      (avgEnvLaw d N) := by
    simp_rw [etaKernel_def]
    exact integrable_comp_etaTransition d N (F := fun M ↦ (M 0 x - M 0 y) ^ 2) (by fun_prop) 0 t
  have hint_z : ∀ z ∈ (Finset.univ : Finset (Fin d → ZMod N)),
      Integrable (fun ω ↦ etaTransition d N 0 s ω 0 z *
        (etaTransition d N s t ω z x - etaTransition d N s t ω z y) ^ 2) (avgEnvLaw d N) :=
    fun z _ ↦ by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact ((Matrix.measurable_apply (i := (0 : Fin d → ZMod N)) (j := z)).comp
          (measurable_etaTransition d N 0 s)).mul
          ((((Matrix.measurable_apply (i := z) (j := x)).comp
            (measurable_etaTransition d N s t)).sub
            ((Matrix.measurable_apply (i := z) (j := y)).comp
              (measurable_etaTransition d N s t))).pow_const 2) |>.aestronglyMeasurable
      · have h0z := etaTransition_nonneg d N 0 s ω 0 z
        have h1z := etaTransition_le_one d N 0 s ω 0 z
        have habs : |etaTransition d N s t ω z x - etaTransition d N s t ω z y| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith [etaTransition_nonneg d N s t ω z x,
              etaTransition_le_one d N s t ω z y],
            by linarith [etaTransition_le_one d N s t ω z x,
              etaTransition_nonneg d N s t ω z y]⟩
        have hsq1 : (etaTransition d N s t ω z x - etaTransition d N s t ω z y) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) habs
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0z (sq_nonneg _))]
        nlinarith [sq_nonneg (etaTransition d N s t ω z x - etaTransition d N s t ω z y)]
  have hstep1 : ∫ ω, (etaKernel d N t 0 x ω - etaKernel d N t 0 y ω) ^ 2 ∂avgEnvLaw d N ≤
      ∑ z : Fin d → ZMod N, heatKernelMatrix (torusSrwRate d N) s 0 z *
        ∫ ω, (etaKernel d N (t - s) z x ω - etaKernel d N (t - s) z y ω) ^ 2 ∂avgEnvLaw d N := by
    have hmono := integral_mono hint_lhs (integrable_finsetSum Finset.univ hint_z) hpt
    rw [integral_finsetSum Finset.univ hint_z] at hmono
    exact hmono.trans_eq (Finset.sum_congr rfl fun z _ ↦
      integral_etaTransition_mul_grad_sq d N hs0 hst z x y)
  -- Step 2: Heat-kernel bound + CRW reversibility + Theorem 2.1.
  let D₁ : ℝ := max (min (s ^ ((d : ℝ) / 2)) ((N : ℝ) ^ d)) 1
  let D₂ : ℝ := max (min ((N : ℝ) ^ (d + 2)) ((t - s) ^ ((d : ℝ) / 2 + 1))) 1
  have hD₁_pos : 0 < D₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD₂_pos : 0 < D₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hstep2 : ∑ z : Fin d → ZMod N, heatKernelMatrix (torusSrwRate d N) s 0 z *
        (∫ ω, (etaKernel d N (t - s) z x ω - etaKernel d N (t - s) z y ω) ^ 2 ∂avgEnvLaw d N) ≤
      (C_hk / D₁) * ((2 * C₂ / (d : ℝ)) / D₂ *
        Real.exp (-2 * (t - s) / torusRelaxationTime N + B * (t - s) / (N : ℝ) ^ (d + 2))) := by
    have hsum_le : ∑ z : Fin d → ZMod N, heatKernelMatrix (torusSrwRate d N) s 0 z *
          (∫ ω, (etaKernel d N (t - s) z x ω - etaKernel d N (t - s) z y ω) ^ 2 ∂avgEnvLaw d N) ≤
        (C_hk / D₁) * ∑ z : Fin d → ZMod N,
          ∫ ω, (etaKernel d N (t - s) z x ω - etaKernel d N (t - s) z y ω) ^ 2 ∂avgEnvLaw d N := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (hhk N hs0 0 z)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    refine hsum_le.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hC_hk.le hD₁_pos.le))
    rw [sum_integral_etaKernel_sub_sq_eq_dirichlet hd hN3 hr0 hxy]
    have hdir_ub := (hdir_bd hN hr0).2
    calc
      (2 / ((d : ℝ) * (N : ℝ) ^ d)) *
          ∫ ω, torusDirichletForm d N
            (fun w ↦ etaKernel d N (t - s) 0 w ω / torusUniform d N w) ∂avgEnvLaw d N
        ≤ (2 / ((d : ℝ) * (N : ℝ) ^ d)) *
            (C₂ * Real.exp (B * (t - s) / (N : ℝ) ^ (d + 2)) *
              torusDirichletScale d N (t - s)) :=
          mul_le_mul_of_nonneg_left hdir_ub (by positivity)
      _ = (2 * C₂ / (d : ℝ)) / D₂ *
            Real.exp (-2 * (t - s) / torusRelaxationTime N +
              B * (t - s) / (N : ℝ) ^ (d + 2)) := by
          dsimp only [D₂]; rw [torusDirichletScale_def, Real.exp_add]
          field_simp [hd_pos.ne', hNd_pos.ne']
  -- Step 3: Exponential shift `2 * s / t_rel ≤ 4 * π ^ 2` and polynomial denominator comparison.
  have hexp_shift :
      Real.exp (-2 * (t - s) / torusRelaxationTime N + B * (t - s) / (N : ℝ) ^ (d + 2)) ≤
        Real.exp (4 * Real.pi ^ 2) *
          Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hτ_pos := torusRelaxationTime_pos (N := N) (by omega)
    have hτ_ge := sq_div_two_mul_pi_sq_le_torusRelaxationTime (N := N) (by omega)
    have h2s : 2 * s / torusRelaxationTime N ≤ 4 * Real.pi ^ 2 := by
      rw [div_le_iff₀ hτ_pos]
      calc
        2 * s ≤ 2 * (N : ℝ) ^ 2 := by linarith
        _ = 4 * Real.pi ^ 2 * ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) := by
            field_simp [Real.pi_ne_zero]; ring
        _ ≤ 4 * Real.pi ^ 2 * torusRelaxationTime N :=
            mul_le_mul_of_nonneg_left hτ_ge (by positivity)
    have hBs : B * (t - s) / (N : ℝ) ^ (d + 2) ≤ B * t / (N : ℝ) ^ (d + 2) :=
      div_le_div_of_nonneg_right (by nlinarith) hNd2_pos.le
    have hrel : -2 * (t - s) / torusRelaxationTime N =
        -2 * t / torusRelaxationTime N + 2 * s / torusRelaxationTime N := by ring
    linarith
  let D_target : ℝ := max (min ((N : ℝ) ^ (2 * d + 2)) (t ^ (d + 1))) 1
  have hD_target_pos : 0 < D_target := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpoly : D_target ≤ (2 : ℝ) ^ (d + 1) * (D₁ * D₂) := by
    by_cases ht2 : t ≤ 2
    · have h1 : D_target ≤ (2 : ℝ) ^ (d + 1) :=
        max_le ((min_le_right _ _).trans (pow_le_pow_left₀ ht ht2 (d + 1)))
          (one_le_pow₀ (by norm_num))
      have h2 : 1 ≤ D₁ * D₂ :=
        one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
      nlinarith [pow_pos (zero_lt_two' ℝ) (d + 1)]
    · replace ht2 : 2 < t := not_le.mp ht2
      by_cases ht2N : t ≤ 2 * (N : ℝ) ^ 2
      · have hs_eq : s = t / 2 := min_eq_left (by linarith)
        have hrs_eq : t - s = t / 2 := by rw [hs_eq]; ring
        have hhalf_ge1 : 1 ≤ t / 2 := by linarith
        have hhalf_le_N2 : t / 2 ≤ (N : ℝ) ^ 2 := by linarith
        have hsqrt_le : √(t / 2) ≤ (N : ℝ) := Real.sqrt_le_iff.mpr ⟨hN_pos.le, hhalf_le_N2⟩
        have hD₁_ge : √(t / 2) ^ d ≤ D₁ := by
          refine le_trans ?_ (le_max_left _ _)
          rw [hs_eq, rpow_half_eq_sqrt_pow (by linarith) d]
          exact le_min le_rfl (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le d)
        have hD₂_ge : √(t / 2) ^ (d + 2) ≤ D₂ := by
          refine le_trans ?_ (le_max_left _ _)
          rw [hrs_eq, rpow_half_add_one_eq_sqrt_pow (by linarith) d]
          exact le_min (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le (d + 2)) le_rfl
        have hprod : (t / 2) ^ (d + 1) ≤ D₁ * D₂ := by
          have hsq_pow : √(t / 2) ^ d * √(t / 2) ^ (d + 2) = (t / 2) ^ (d + 1) := by
            rw [← pow_add, show d + (d + 2) = 2 * (d + 1) by omega, pow_mul,
              Real.sq_sqrt (by linarith)]
          rw [← hsq_pow]
          exact mul_le_mul hD₁_ge hD₂_ge (by positivity) hD₁_pos.le
        have htarget_le : D_target ≤ t ^ (d + 1) :=
          max_le (min_le_right _ _) (one_le_pow₀ (by linarith))
        calc
          D_target ≤ t ^ (d + 1) := htarget_le
          _ = (2 : ℝ) ^ (d + 1) * (t / 2) ^ (d + 1) := by rw [← mul_pow]; ring_nf
          _ ≤ (2 : ℝ) ^ (d + 1) * (D₁ * D₂) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
      · replace ht2N : 2 * (N : ℝ) ^ 2 < t := not_le.mp ht2N
        have hs_eq : s = (N : ℝ) ^ 2 := min_eq_right (by linarith)
        have hrs_ge : (N : ℝ) ^ 2 ≤ t - s := by rw [hs_eq]; linarith
        have hD₁_ge : (N : ℝ) ^ d ≤ D₁ := by
          refine le_trans ?_ (le_max_left _ _)
          rw [hs_eq, rpow_half_eq_sqrt_pow (sq_nonneg _) d, Real.sqrt_sq hN_pos.le, min_self]
        have hD₂_ge : (N : ℝ) ^ (d + 2) ≤ D₂ := by
          refine le_trans ?_ (le_max_left _ _)
          rw [rpow_half_add_one_eq_sqrt_pow hr0 d]
          exact le_min le_rfl (pow_le_pow_left₀ hN_pos.le (Real.le_sqrt_of_sq_le hrs_ge) (d + 2))
        have htarget_le : D_target ≤ (N : ℝ) ^ (2 * d + 2) :=
          max_le (min_le_left _ _) (one_le_pow₀ hN_ge1)
        calc
          D_target ≤ (N : ℝ) ^ (2 * d + 2) := htarget_le
          _ = 1 * ((N : ℝ) ^ d * (N : ℝ) ^ (d + 2)) := by
              rw [one_mul, ← pow_add, show d + (d + 2) = 2 * d + 2 by omega]
          _ ≤ (2 : ℝ) ^ (d + 1) * (D₁ * D₂) :=
              mul_le_mul (one_le_pow₀ (by norm_num))
                (mul_le_mul hD₁_ge hD₂_ge (by positivity) hD₁_pos.le)
                (by positivity) (by positivity)
  have hdiv_poly : 1 / (D₁ * D₂) ≤ (2 : ℝ) ^ (d + 1) / D_target := by
    rw [div_le_div_iff₀ (mul_pos hD₁_pos hD₂_pos) hD_target_pos, one_mul]
    exact hpoly
  calc
    ∫ ω, (etaKernel d N t 0 x ω - etaKernel d N t 0 y ω) ^ 2 ∂avgEnvLaw d N
      ≤ (C_hk / D₁) * ((2 * C₂ / (d : ℝ)) / D₂ *
          Real.exp (-2 * (t - s) / torusRelaxationTime N + B * (t - s) / (N : ℝ) ^ (d + 2))) :=
        hstep1.trans hstep2
    _ = (C_hk * (2 * C₂ / (d : ℝ))) * (1 / (D₁ * D₂)) *
          Real.exp (-2 * (t - s) / torusRelaxationTime N + B * (t - s) / (N : ℝ) ^ (d + 2)) := by
        field_simp [hD₁_pos.ne', hD₂_pos.ne']
    _ ≤ (C_hk * (2 * C₂ / (d : ℝ))) * ((2 : ℝ) ^ (d + 1) / D_target) *
          (Real.exp (4 * Real.pi ^ 2) *
            Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2))) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hdiv_poly (by positivity))
          hexp_shift (Real.exp_nonneg _) (by positivity)
    _ = C / D_target * Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) := by
        dsimp only [C]; ring

/-- Graph-distance variant (`dist x y = 1`) of `exists_pointwise_grad_sq_le`. -/
theorem exists_pointwise_grad_sq_le_of_dist {d : ℕ} (hd : 1 ≤ d) :
    ∃ B > 0, ∃ C > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ {t : ℝ}, 0 ≤ t →
        ∀ {x y : Fin d → ZMod N}, (discreteTorusGraph d N).dist x y = 1 →
          ∫ ω, (etaKernel d N t 0 x ω - etaKernel d N t 0 y ω) ^ 2 ∂avgEnvLaw d N ≤
            C / max (min ((N : ℝ) ^ (2 * d + 2)) (t ^ (d + 1))) 1 *
              Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) := by
  obtain ⟨B, hB, C, hC, N₀, hN₀, hbd⟩ := exists_pointwise_grad_sq_le hd
  exact ⟨B, hB, C, hC, N₀, hN₀, fun {N} _ hN {t} ht {x y} hdist ↦
    hbd hN ht (dist_eq_one_iff_adj.mp hdist)⟩

/-! ### 3. Global $L^2(\pi)$ Mixing Bound (Corollary 2.3) -/

private lemma integrableOn_and_integral_Ioi_exp_neg {α : ℝ} (hα : 0 < α) (a : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-α * s)) (Set.Ioi a) ∧
      (∫ s in Set.Ioi a, Real.exp (-α * s)) = α⁻¹ * Real.exp (-α * a) := by
  let g : ℝ → ℝ := fun s ↦ -α⁻¹ * Real.exp (-α * s)
  have hderiv : ∀ s ∈ Set.Ici a, HasDerivAt g (Real.exp (-α * s)) s := fun s _ ↦ by
    have hd := (((hasDerivAt_id' s).const_mul (-α)).exp).const_mul (-α⁻¹)
    exact hd.congr_deriv (by field_simp [hα.ne'])
  have hnn : ∀ s ∈ Set.Ioi a, 0 ≤ Real.exp (-α * s) := fun _ _ ↦ Real.exp_nonneg _
  have htend : Tendsto g atTop (𝓝 0) := by
    have hlin : Tendsto (fun s : ℝ ↦ α * s) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b / α, fun s hs ↦ by
        have := mul_le_mul_of_nonneg_left hs hα.le
        rwa [mul_div_cancel₀ _ hα.ne'] at this⟩
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-α * s)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)).congr
        fun s ↦ by simp [neg_mul]
    dsimp only [g]
    simpa [mul_comm] using hexp.const_mul (-α⁻¹)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend, ?_⟩
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
  dsimp only [g] at hint
  linarith

private lemma setIntegral_Ioc_inv_rpow_le {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    (∫ s in Set.Ioc a b, (s ^ ((d : ℝ) / 2 + 1))⁻¹) ≤
      (2 / (d : ℝ)) / a ^ ((d : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let F : ℝ → ℝ := fun s ↦ -(2 / (d : ℝ)) * s ^ (-(d : ℝ) / 2)
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt F ((s ^ ((d : ℝ) / 2 + 1))⁻¹) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hab] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
    have hd1 := (Real.hasDerivAt_rpow_const (x := s) (p := -(d : ℝ) / 2)
      (Or.inl hs_pos.ne')).const_mul (-(2 / (d : ℝ)))
    refine hd1.congr_deriv ?_
    have hexp : -(d : ℝ) / 2 - 1 = -((d : ℝ) / 2 + 1) := by ring
    rw [hexp, Real.rpow_neg hs_pos.le]
    field_simp [hd_pos.ne']
  have hint_cont : IntervalIntegrable (fun s : ℝ ↦ (s ^ ((d : ℝ) / 2 + 1))⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
    exact ((continuousAt_id.rpow_const (Or.inl hs_pos.ne')).inv₀
      (Real.rpow_pos_of_pos hs_pos _).ne').continuousWithinAt
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hb_nn : 0 ≤ (2 / (d : ℝ)) * b ^ (-(d : ℝ) / 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hb_pos.le _)
  have ha_eq : -(F a) = (2 / (d : ℝ)) / a ^ ((d : ℝ) / 2) := by
    dsimp only [F]
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg ha.le]
    ring
  dsimp only [F] at ha_eq ⊢
  linarith

/-- Global multi-scale $L^2(\pi)$ mixing upper bound from the origin: integrating Aldous–Lanoue
dissipation on `(t, ∞)` against `exists_integral_dirichletForm_etaKernel_bounds` yields the bound
for `1 ≤ d`, sufficiently large `N`, and all `0 ≤ t`. -/
theorem exists_avgLpMoment_two_pi_single_zero_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ B > 0, ∃ C > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ {t : ℝ}, 0 ≤ t →
        avgLpMoment d N 2 (Pi.single 0 1) t ≤
          C * (N : ℝ) ^ d / max (min ((N : ℝ) ^ d) (t ^ ((d : ℝ) / 2))) 1 *
            Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) := by
  obtain ⟨B, hB, _, _, C₂, hC₂, N₁, hN₁, hdir_bd⟩ :=
    exists_integral_dirichletForm_etaKernel_bounds hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let K : ℝ := 1 + 2 / (d : ℝ) + 1 / 8
  let C : ℝ := C₂ * K
  let N₀ : ℕ := max N₁ (⌈B / 8⌉₊ + 1)
  refine ⟨B, hB, C, by positivity, N₀, hN₁.trans (le_max_left _ _), fun {N} _ hN {t} ht ↦ ?_⟩
  have hN_ge_N₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := hN₁.trans hN_ge_N₁
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hN_pos d
  have hNd2_pos : (0 : ℝ) < (N : ℝ) ^ (d + 2) := pow_pos hN_pos (d + 2)
  have hτ_pos : 0 < torusRelaxationTime N := torusRelaxationTime_pos (by omega)
  have hτ_le : torusRelaxationTime N ≤ (N : ℝ) ^ 2 / 8 :=
    torusRelaxationTime_le_sq_div_eight (by omega)
  have hB_le_N : B / 8 ≤ (N : ℝ) := by
    have h1 : ⌈B / 8⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
    have h2 : (⌈B / 8⌉₊ : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈B / 8⌉₊ ≤ N)
    exact (Nat.le_ceil _).trans h2
  have hB_le_Nd : B / 8 ≤ (N : ℝ) ^ d :=
    hB_le_N.trans (by simpa using pow_le_pow_right₀ hN_ge1 hd)
  let α : ℝ := 2 / torusRelaxationTime N - B / (N : ℝ) ^ (d + 2)
  have hα_ge : 8 / (N : ℝ) ^ 2 ≤ α := by
    have h1 : 2 * (8 / (N : ℝ) ^ 2) ≤ 2 / torusRelaxationTime N := by
      rw [show 2 * (8 / (N : ℝ) ^ 2) = 16 / (N : ℝ) ^ 2 by ring,
        div_le_div_iff₀ (pow_pos hN_pos 2) hτ_pos]
      linarith
    have h2 : B / (N : ℝ) ^ (d + 2) ≤ 8 / (N : ℝ) ^ 2 := by
      rw [pow_add, div_le_div_iff₀ (mul_pos hNd_pos (pow_pos hN_pos 2)) (pow_pos hN_pos 2)]
      nlinarith [pow_pos hN_pos 2]
    dsimp only [α]; linarith
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, torusDirichletForm d N
    (fun x ↦ etaProcess d N (Pi.single 0 1) s ω x / torusUniform d N x) ∂avgEnvLaw d N
  have hφ_int : ∀ {a : ℝ}, 0 ≤ a → IntegrableOn φ (Set.Ioi a) := fun {a} ha ↦
    integrableOn_Ioi_integral_torusDirichletForm d N hN3 (isProbDist_pi_single 0) ha
  have hφ_le : ∀ {s : ℝ}, 0 ≤ s →
      φ s ≤ C₂ * ((N : ℝ) ^ d / max (min ((N : ℝ) ^ (d + 2)) (s ^ ((d : ℝ) / 2 + 1))) 1 *
        Real.exp (-α * s)) := fun {s} hs ↦ by
    have heq_s : φ s = ∫ ω, torusDirichletForm d N
        (fun x ↦ etaKernel d N s 0 x ω / torusUniform d N x) ∂avgEnvLaw d N := by
      dsimp only [φ]; congr 1; ext ω; congr 1; ext x; rw [etaProcess_pi_single]
    rw [heq_s]
    refine (hdir_bd hN_ge_N₁ hs).2.trans_eq ?_
    rw [torusDirichletScale_def]
    have hexp_eq : Real.exp (B * s / (N : ℝ) ^ (d + 2)) *
        Real.exp (-2 * s / torusRelaxationTime N) = Real.exp (-α * s) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
    calc
      C₂ * Real.exp (B * s / (N : ℝ) ^ (d + 2)) *
          ((N : ℝ) ^ d * Real.exp (-2 * s / torusRelaxationTime N) /
            max (min ((N : ℝ) ^ (d + 2)) (s ^ ((d : ℝ) / 2 + 1))) 1)
        = C₂ * ((N : ℝ) ^ d * (Real.exp (B * s / (N : ℝ) ^ (d + 2)) *
            Real.exp (-2 * s / torusRelaxationTime N)) /
            max (min ((N : ℝ) ^ (d + 2)) (s ^ ((d : ℝ) / 2 + 1))) 1) := by ring
      _ = _ := by rw [hexp_eq]; ring
  -- Tail helper for `u ≥ N ^ 2`: `∫_{Ioi u} φ ≤ C₂ * (1 / 8) * exp(-α * u)`.
  have htail_N2 : ∀ {u : ℝ}, (N : ℝ) ^ 2 ≤ u →
      (∫ s in Set.Ioi u, φ s) ≤ C₂ * (1 / 8 : ℝ) * Real.exp (-α * u) := fun {u} hu ↦ by
    have hu0 : 0 ≤ u := (sq_nonneg _).trans hu
    obtain ⟨hexp_int, hexp_val⟩ := integrableOn_and_integral_Ioi_exp_neg hα_pos u
    have hpt_u : ∀ s ∈ Set.Ioi u, φ s ≤ (C₂ / (N : ℝ) ^ 2) * Real.exp (-α * s) := fun s hs ↦ by
      have hs_ge : (N : ℝ) ^ 2 ≤ s := hu.trans (le_of_lt hs)
      have hs0 : 0 ≤ s := hu0.trans (le_of_lt hs)
      have hmax : max (min ((N : ℝ) ^ (d + 2)) (s ^ ((d : ℝ) / 2 + 1))) 1 =
          (N : ℝ) ^ (d + 2) := by
        rw [rpow_half_add_one_eq_sqrt_pow hs0 d,
          min_eq_left (pow_le_pow_left₀ hN_pos.le (Real.le_sqrt_of_sq_le hs_ge) (d + 2)),
          max_eq_left (one_le_pow₀ hN_ge1)]
      refine (hφ_le hs0).trans_eq ?_
      rw [hmax, pow_add]; field_simp [hN_pos.ne']
    have hα_inv : α⁻¹ ≤ (N : ℝ) ^ 2 / 8 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hα_pos (by norm_num)]
      have := (div_le_iff₀ (pow_pos hN_pos 2)).mp hα_ge
      linarith
    calc
      (∫ s in Set.Ioi u, φ s)
        ≤ ∫ s in Set.Ioi u, (C₂ / (N : ℝ) ^ 2) * Real.exp (-α * s) :=
          setIntegral_mono_on (hφ_int hu0) (hexp_int.const_mul _) measurableSet_Ioi hpt_u
      _ = (C₂ / (N : ℝ) ^ 2) * (α⁻¹ * Real.exp (-α * u)) := by
          rw [integral_const_mul, hexp_val]
      _ ≤ (C₂ / (N : ℝ) ^ 2) * (((N : ℝ) ^ 2 / 8) * Real.exp (-α * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα_inv (Real.exp_nonneg _))
            (by positivity)
      _ = C₂ * (1 / 8 : ℝ) * Real.exp (-α * u) := by field_simp [hN_pos.ne']
  -- Mid-tail helper for `u ∈ [1, N ^ 2]`:
  -- `∫_{Ioi u} φ ≤ C₂ * (2 / d + 1 / 8) * (N ^ d / u ^ (d / 2)) * exp(-α * u)`.
  have htail_1 : ∀ {u : ℝ}, 1 ≤ u → u ≤ (N : ℝ) ^ 2 →
      (∫ s in Set.Ioi u, φ s) ≤
        C₂ * (2 / (d : ℝ) + 1 / 8) * ((N : ℝ) ^ d / u ^ ((d : ℝ) / 2)) *
          Real.exp (-α * u) := fun {u} hu1 huN ↦ by
    have hu0 : 0 ≤ u := zero_le_one.trans hu1
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hsplit_set : Set.Ioc u ((N : ℝ) ^ 2) ∪ Set.Ioi ((N : ℝ) ^ 2) = Set.Ioi u :=
      Set.Ioc_union_Ioi_eq_Ioi huN
    have hdisj : Disjoint (Set.Ioc u ((N : ℝ) ^ 2)) (Set.Ioi ((N : ℝ) ^ 2)) :=
      Set.Ioc_disjoint_Ioi_same
    have hsplit : (∫ s in Set.Ioi u, φ s) =
        (∫ s in Set.Ioc u ((N : ℝ) ^ 2), φ s) + ∫ s in Set.Ioi ((N : ℝ) ^ 2), φ s := by
      rw [← hsplit_set, setIntegral_union hdisj measurableSet_Ioi
        ((hφ_int hu0).mono_set Set.Ioc_subset_Ioi_self)
        ((hφ_int hu0).mono_set (Set.Ioi_subset_Ioi huN))]
    have hpt_mid : ∀ s ∈ Set.Ioc u ((N : ℝ) ^ 2),
        φ s ≤ (C₂ * (N : ℝ) ^ d * Real.exp (-α * u)) * (s ^ ((d : ℝ) / 2 + 1))⁻¹ := fun s hs ↦ by
      have hs1 : 1 ≤ s := hu1.trans (le_of_lt hs.1)
      have hs0 : 0 ≤ s := zero_le_one.trans hs1
      have hmax : max (min ((N : ℝ) ^ (d + 2)) (s ^ ((d : ℝ) / 2 + 1))) 1 =
          s ^ ((d : ℝ) / 2 + 1) := by
        rw [rpow_half_add_one_eq_sqrt_pow hs0 d,
          min_eq_right (pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (Real.sqrt_le_iff.mpr ⟨hN_pos.le, hs.2⟩) (d + 2)),
          max_eq_left (one_le_pow₀ (Real.one_le_sqrt.mpr hs1))]
      have hexp_le : Real.exp (-α * s) ≤ Real.exp (-α * u) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1])
      calc
        φ s ≤ C₂ * ((N : ℝ) ^ d / (s ^ ((d : ℝ) / 2 + 1)) * Real.exp (-α * s)) := by
              simpa [hmax] using hφ_le hs0
        _ ≤ C₂ * ((N : ℝ) ^ d / (s ^ ((d : ℝ) / 2 + 1)) * Real.exp (-α * u)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_le
                  (div_nonneg hNd_pos.le (Real.rpow_nonneg hs0 _))) hC₂.le
        _ = (C₂ * (N : ℝ) ^ d * Real.exp (-α * u)) * (s ^ ((d : ℝ) / 2 + 1))⁻¹ := by ring
    have hrpow_int : IntegrableOn (fun s : ℝ ↦ (s ^ ((d : ℝ) / 2 + 1))⁻¹)
        (Set.Ioc u ((N : ℝ) ^ 2)) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hu_pos hs.1
      exact ((continuousAt_id.rpow_const (Or.inl hs_pos.ne')).inv₀
        (Real.rpow_pos_of_pos hs_pos _).ne').continuousWithinAt
    have hmid_bd : (∫ s in Set.Ioc u ((N : ℝ) ^ 2), φ s) ≤
        C₂ * (2 / (d : ℝ)) * ((N : ℝ) ^ d / u ^ ((d : ℝ) / 2)) * Real.exp (-α * u) := by
      calc
        (∫ s in Set.Ioc u ((N : ℝ) ^ 2), φ s)
          ≤ ∫ s in Set.Ioc u ((N : ℝ) ^ 2),
              (C₂ * (N : ℝ) ^ d * Real.exp (-α * u)) * (s ^ ((d : ℝ) / 2 + 1))⁻¹ :=
            setIntegral_mono_on ((hφ_int hu0).mono_set Set.Ioc_subset_Ioi_self)
              (hrpow_int.const_mul _) measurableSet_Ioc hpt_mid
        _ = (C₂ * (N : ℝ) ^ d * Real.exp (-α * u)) *
              ∫ s in Set.Ioc u ((N : ℝ) ^ 2), (s ^ ((d : ℝ) / 2 + 1))⁻¹ :=
            integral_const_mul _ _
        _ ≤ (C₂ * (N : ℝ) ^ d * Real.exp (-α * u)) *
              ((2 / (d : ℝ)) / u ^ ((d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (setIntegral_Ioc_inv_rpow_le hd hu_pos huN) (by positivity)
        _ = C₂ * (2 / (d : ℝ)) * ((N : ℝ) ^ d / u ^ ((d : ℝ) / 2)) * Real.exp (-α * u) := by ring
    have hratio_ge1 : 1 ≤ (N : ℝ) ^ d / u ^ ((d : ℝ) / 2) := by
      rw [one_le_div (Real.rpow_pos_of_pos hu_pos _), rpow_half_eq_sqrt_pow hu0 d]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨hN_pos.le, huN⟩) d
    have hexp_N2_le : Real.exp (-α * (N : ℝ) ^ 2) ≤ Real.exp (-α * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have htail_bd : (∫ s in Set.Ioi ((N : ℝ) ^ 2), φ s) ≤
        C₂ * (1 / 8 : ℝ) * ((N : ℝ) ^ d / u ^ ((d : ℝ) / 2)) * Real.exp (-α * u) := by
      calc
        (∫ s in Set.Ioi ((N : ℝ) ^ 2), φ s)
          ≤ C₂ * (1 / 8 : ℝ) * Real.exp (-α * (N : ℝ) ^ 2) := htail_N2 le_rfl
        _ ≤ C₂ * (1 / 8 : ℝ) * Real.exp (-α * u) :=
            mul_le_mul_of_nonneg_left hexp_N2_le (by positivity)
        _ = C₂ * (1 / 8 : ℝ) * 1 * Real.exp (-α * u) := by ring
        _ ≤ C₂ * (1 / 8 : ℝ) * ((N : ℝ) ^ d / u ^ ((d : ℝ) / 2)) * Real.exp (-α * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio_ge1 (by positivity)) (Real.exp_nonneg _)
    rw [hsplit]
    linarith
  -- Assemble across the three regimes of `t ≥ 0`.
  rw [avgLpMoment_two_eq_integral_Ioi_dirichlet d N hN3 (isProbDist_pi_single 0) ht]
  have hexp_t_eq : Real.exp (-α * t) =
      Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) := by
    congr 1; dsimp only [α]; ring
  by_cases htN : (N : ℝ) ^ 2 ≤ t
  · have hmax : max (min ((N : ℝ) ^ d) (t ^ ((d : ℝ) / 2))) 1 = (N : ℝ) ^ d := by
      rw [rpow_half_eq_sqrt_pow ht d,
        min_eq_left (pow_le_pow_left₀ hN_pos.le (Real.le_sqrt_of_sq_le htN) d),
        max_eq_left (one_le_pow₀ hN_ge1)]
    have h1 : (1 / 8 : ℝ) ≤ K := by
      dsimp only [K]; linarith [div_nonneg zero_le_two hd_pos.le]
    calc
      (∫ s in Set.Ioi t, φ s)
        ≤ C₂ * (1 / 8 : ℝ) * Real.exp (-α * t) := htail_N2 htN
      _ ≤ C₂ * K * Real.exp (-α * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC₂.le) (Real.exp_nonneg _)
      _ = C * (N : ℝ) ^ d / max (min ((N : ℝ) ^ d) (t ^ ((d : ℝ) / 2))) 1 *
            Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) := by
          rw [hmax, hexp_t_eq]; dsimp only [C]; field_simp [hNd_pos.ne']
  · replace htN : t ≤ (N : ℝ) ^ 2 := (not_le.mp htN).le
    by_cases ht1 : 1 ≤ t
    · have hmax : max (min ((N : ℝ) ^ d) (t ^ ((d : ℝ) / 2))) 1 = t ^ ((d : ℝ) / 2) := by
        rw [rpow_half_eq_sqrt_pow ht d,
          min_eq_right (pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (Real.sqrt_le_iff.mpr ⟨hN_pos.le, htN⟩) d),
          max_eq_left (one_le_pow₀ (Real.one_le_sqrt.mpr ht1))]
      have h1 : 2 / (d : ℝ) + 1 / 8 ≤ K := by dsimp only [K]; linarith
      calc
        (∫ s in Set.Ioi t, φ s)
          ≤ C₂ * (2 / (d : ℝ) + 1 / 8) * ((N : ℝ) ^ d / t ^ ((d : ℝ) / 2)) *
              Real.exp (-α * t) := htail_1 ht1 htN
        _ ≤ C₂ * K * ((N : ℝ) ^ d / t ^ ((d : ℝ) / 2)) * Real.exp (-α * t) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC₂.le)
                (div_nonneg hNd_pos.le (Real.rpow_nonneg ht _))) (Real.exp_nonneg _)
        _ = C * (N : ℝ) ^ d / max (min ((N : ℝ) ^ d) (t ^ ((d : ℝ) / 2))) 1 *
              Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) := by
            rw [hmax, hexp_t_eq]; dsimp only [C]; ring
    · replace ht1 : t ≤ 1 := (not_le.mp ht1).le
      have hmax : max (min ((N : ℝ) ^ d) (t ^ ((d : ℝ) / 2))) 1 = 1 := by
        rw [rpow_half_eq_sqrt_pow ht d]
        exact max_eq_right ((min_le_right _ _).trans
          (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr ht1)))
      have h1N2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1
      have hsplit : (∫ s in Set.Ioi t, φ s) =
          (∫ s in Set.Ioc t 1, φ s) + ∫ s in Set.Ioi (1 : ℝ), φ s := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi ht1, setIntegral_union Set.Ioc_disjoint_Ioi_same
          measurableSet_Ioi ((hφ_int ht).mono_set Set.Ioc_subset_Ioi_self)
          ((hφ_int ht).mono_set (Set.Ioi_subset_Ioi ht1))]
      have hpt_short : ∀ s ∈ Set.Ioc t 1, φ s ≤ C₂ * (N : ℝ) ^ d * Real.exp (-α * t) :=
        fun s hs ↦ by
          have hs0 : 0 ≤ s := ht.trans (le_of_lt hs.1)
          have hmax_s : max (min ((N : ℝ) ^ (d + 2)) (s ^ ((d : ℝ) / 2 + 1))) 1 = 1 := by
            rw [rpow_half_add_one_eq_sqrt_pow hs0 d]
            exact max_eq_right ((min_le_right _ _).trans
              (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs.2)))
          have hexp_le : Real.exp (-α * s) ≤ Real.exp (-α * t) :=
            Real.exp_le_exp.mpr (by nlinarith [hs.1])
          calc
            φ s ≤ C₂ * ((N : ℝ) ^ d / 1 * Real.exp (-α * s)) := by
                  simpa [hmax_s] using hφ_le hs0
            _ ≤ C₂ * ((N : ℝ) ^ d / 1 * Real.exp (-α * t)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hC₂.le
            _ = C₂ * (N : ℝ) ^ d * Real.exp (-α * t) := by ring
      have hshort_bd : (∫ s in Set.Ioc t 1, φ s) ≤ C₂ * (N : ℝ) ^ d * Real.exp (-α * t) := by
        calc
          (∫ s in Set.Ioc t 1, φ s)
            ≤ ∫ _s in Set.Ioc t 1, C₂ * (N : ℝ) ^ d * Real.exp (-α * t) :=
              setIntegral_mono_on ((hφ_int ht).mono_set Set.Ioc_subset_Ioi_self)
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt_short
          _ = (1 - t) * (C₂ * (N : ℝ) ^ d * Real.exp (-α * t)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]
          _ ≤ 1 * (C₂ * (N : ℝ) ^ d * Real.exp (-α * t)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = C₂ * (N : ℝ) ^ d * Real.exp (-α * t) := one_mul _
      have hexp_1_le : Real.exp (-α * 1) ≤ Real.exp (-α * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have htail1_bd : (∫ s in Set.Ioi (1 : ℝ), φ s) ≤
          C₂ * (2 / (d : ℝ) + 1 / 8) * (N : ℝ) ^ d * Real.exp (-α * t) := by
        have h := htail_1 le_rfl h1N2
        rw [Real.one_rpow, div_one] at h
        exact h.trans (mul_le_mul_of_nonneg_left hexp_1_le (by positivity))
      rw [hsplit, hmax, div_one, ← hexp_t_eq]
      dsimp only [C, K]
      linarith

/-- Arbitrary-initial-law global $L^2(\pi)$ mixing upper bound: by worst-case reduction to
`Pi.single 0 1`, `avgLpMoment d N 2 ξ t` satisfies the same multi-scale upper bound uniformly over
all `ξ` with `IsProbDist ξ`. -/
theorem exists_avgLpMoment_two_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ B > 0, ∃ C > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ {ξ : (Fin d → ZMod N) → ℝ}, IsProbDist ξ →
        ∀ {t : ℝ}, 0 ≤ t →
          avgLpMoment d N 2 ξ t ≤
            C * (N : ℝ) ^ d / max (min ((N : ℝ) ^ d) (t ^ ((d : ℝ) / 2))) 1 *
              Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) := by
  obtain ⟨B, hB, C, hC, N₀, hN₀, hbd⟩ := exists_avgLpMoment_two_pi_single_zero_le hd
  refine ⟨B, hB, C, hC, N₀, hN₀, fun {N} _ hN {ξ} hξ {t} ht ↦ ?_⟩
  have hdist := avgLpDist_le_pi_single_zero d N (by norm_num : (1 : ℝ) ≤ 2) hξ t
  have hsq : ∀ ζ : (Fin d → ZMod N) → ℝ, avgLpDist d N 2 ζ t ^ 2 = avgLpMoment d N 2 ζ t :=
    fun ζ ↦ by
      rw [avgLpDist_def, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (avgLpMoment_nonneg d N 2 ζ t),
        show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hmom : avgLpMoment d N 2 ξ t ≤ avgLpMoment d N 2 (Pi.single 0 1) t := by
    rw [← hsq ξ, ← hsq (Pi.single 0 1)]
    exact pow_le_pow_left₀ (avgLpDist_nonneg d N 2 ξ t) hdist 2
  exact hmom.trans (hbd hN ht)

end Papers.arxiv_2311_14176
end
