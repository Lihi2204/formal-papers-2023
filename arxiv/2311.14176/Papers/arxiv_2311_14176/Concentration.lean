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

public import Papers.arxiv_2311_14176.LocalSmoothness

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Early Concentration of the Averaging Process around the Random-Walk Profile

Formalizes Section 5 (`sec:proof-concentration`, Lemma 5.1 `lemma:concentration1`, and the proof of
Theorem 2.4), Section 2.2 (`th:concentration`, `eq:concentration`), and the supercritical
early-concentration limit (`eq:concentration-summary`) of Federico Sau, *Concentration and local
smoothness of the averaging process* (`arXiv:2311.14176`).

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.14176».avgFluctuationL2Sq_pi_single_zero_eq_sub`,
  `Papers.«arxiv-2311.14176».avgFluctuationL2Sq_pi_single_zero_eq_integral_diffKernel_sub`,
  `Papers.«arxiv-2311.14176».avgFluctuationL2Sq_pi_single_zero_eq_integral_diffKernel_sub_of_dist`,
  `Papers.«arxiv-2311.14176».avgFluctuationL2Sq_pi_single_zero_eq_integral_dirichletForm`,
  `Papers.«arxiv-2311.14176».avgFluctuationL2Sq_pi_single_zero_eq_halfLineConv`,
  `Papers.«arxiv-2311.14176».counterexample_concentration1_two`,
  `Papers.«arxiv-2311.14176».avgFluctuationL2Sq_le_pi_single_zero`: Lemma 5.1
  (`lemma:concentration1`, `eq:Nt`, `eq:Nt3`) for `3 ≤ N`, counterexample at `N = 2`, and
  worst-case initial-condition convexity reduction.
* `Papers.«arxiv-2311.14176».exists_concentration_bounds`,
  `Papers.«arxiv-2311.14176».tendsto_avgFluctuationL2Sq_zero_of_supercritical`: Theorem 2.4
  (`th:concentration`, `eq:concentration`) and early concentration (`eq:concentration-summary`).

## Source correspondence

* `main.tex` (`arXiv:2311.14176`):
  * Section 1.3 (`eq:concentration-summary`, line 251).
  * Section 2.2 (Theorem 2.4 `th:concentration`, lines 374–381).
  * Section 5 (Lemma 5.1 `lemma:concentration1` and proof of Theorem 2.4, lines 801–848).

## Formalization notes

* Lemma 5.1 (`lemma:concentration1`, `eq:Nt`, `eq:Nt3`, `main.tex` lines 801–808) omits `3 ≤ N`:
  at `d = 1`, `N = 2`, `t = 1`, `avgFluctuationL2Sq` equals `e⁻¹ - e⁻²`, whereas `eq:Nt` evaluates
  to `(e⁻¹ - e⁻²) / 2` and `eq:Nt3` evaluates to `2 * (e⁻¹ - e⁻²)`
  (`counterexample_concentration1_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14176

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph Topology
open scoped BigOperators ENNReal Matrix

/-! ### 1. Fluctuation Kernel Identity and Lemma 5.1 (`lemma:concentration1`) -/

private lemma vecMul_pi_single_zero {V : Type*} [Fintype V] [DecidableEq V] [Zero V]
    (M : Matrix V V ℝ) (y : V) :
    ((Pi.single 0 (1 : ℝ) : V → ℝ) ᵥ* M) y = M 0 y := by
  change ∑ u : V, (Pi.single 0 (1 : ℝ) : V → ℝ) u * M u y = M 0 y
  rw [Finset.sum_eq_single 0 (fun u _ hu ↦ by simp [hu])
    (fun h0 ↦ False.elim (h0 (Finset.mem_univ 0)))]; simp

/-- Exact difference-kernel identity for `avgFluctuationL2Sq` started from the origin, valid for
every `d N : ℕ` with `[NeZero N]` and `0 ≤ t`:
`𝔼[‖η_t(0, ·) / π - π_t(0, ·) / π‖₂²] = N ^ d * (S_t(0, 0) - S_t^0(0, 0))`. -/
theorem avgFluctuationL2Sq_pi_single_zero_eq_sub (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    avgFluctuationL2Sq d N (Pi.single 0 1) t =
      (N : ℝ) ^ d * (diffKernel d N t 0 0 - diffFreeKernel d N t 0 0) := by
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
  let p : (Fin d → ZMod N) → ℝ := heatKernelMatrix (torusSrwRate d N) t 0
  have hcoord : ∀ x : Fin d → ZMod N,
      torusUniform d N x * ∫ ω,
        (etaProcess d N (Pi.single 0 1) t ω x / torusUniform d N x -
          ((Pi.single 0 1 : (Fin d → ZMod N) → ℝ) ᵥ* heatKernelMatrix (torusSrwRate d N) t) x /
            torusUniform d N x) ^ 2 ∂avgEnvLaw d N =
      (N : ℝ) ^ d * (crwTransition d N t (0, 0) (x, x) - p x ^ 2) := fun x ↦ by
    have hsq_int : Integrable (fun ω ↦ etaKernel d N t 0 x ω * etaKernel d N t 0 x ω)
        (avgEnvLaw d N) := by
      simp_rw [etaKernel_def]
      exact integrable_comp_etaTransition d N (F := fun M ↦ M 0 x * M 0 x) (by fun_prop) 0 t
    have hlin_int : Integrable (fun ω ↦ etaKernel d N t 0 x ω) (avgEnvLaw d N) := by
      simp_rw [etaKernel_def]
      exact integrable_comp_etaTransition d N (F := fun M ↦ M 0 x) (by fun_prop) 0 t
    have hexp : (fun ω ↦
        (etaProcess d N (Pi.single 0 1) t ω x / torusUniform d N x -
          ((Pi.single 0 1 : (Fin d → ZMod N) → ℝ) ᵥ* heatKernelMatrix (torusSrwRate d N) t) x /
            torusUniform d N x) ^ 2) =
        fun ω ↦ ((N : ℝ) ^ d) ^ 2 *
          ((etaKernel d N t 0 x ω * etaKernel d N t 0 x ω - 2 * p x * etaKernel d N t 0 x ω) +
            p x ^ 2) := funext fun ω ↦ by
      rw [etaProcess_pi_single, vecMul_pi_single_zero, torusUniform_apply]
      dsimp only [p]; field_simp [hNd_pos.ne']; ring
    rw [hexp, integral_const_mul,
      integral_add (f := fun ω ↦ etaKernel d N t 0 x ω * etaKernel d N t 0 x ω -
          2 * p x * etaKernel d N t 0 x ω) (g := fun _ ↦ p x ^ 2)
        (hsq_int.sub (hlin_int.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω ↦ etaKernel d N t 0 x ω * etaKernel d N t 0 x ω)
        (g := fun ω ↦ 2 * p x * etaKernel d N t 0 x ω) hsq_int (hlin_int.const_mul _),
      integral_const_mul, integral_etaKernel_mul_eq_crwTransition d N ht 0 x x,
      integral_etaKernel_eq_heatKernelMatrix d N ht 0 x, integral_const, smul_eq_mul,
      probReal_univ, one_mul, torusUniform_apply]
    dsimp only [p]; field_simp [hNd_pos.ne']; ring
  have hsum_crw : ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x, x) =
      diffKernel d N t 0 0 := by
    simpa using sum_crwTransition_add_eq_diffKernel d N t (0, 0) 0
  have hsum_p : ∑ x : Fin d → ZMod N, p x ^ 2 = diffFreeKernel d N t 0 0 := by
    have h1 : ∑ x : Fin d → ZMod N, p x ^ 2 =
        (heatKernelMatrix (torusSrwRate d N) t * heatKernelMatrix (torusSrwRate d N) t) 0 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by
        dsimp only [p]; rw [sq, heatKernelMatrix_torusSrwRate_symm t 0 x]
    rw [h1, ← heatKernelMatrix_add, ← two_mul, diffFreeKernel_eq_heatKernelMatrix_two_mul]
  rw [avgFluctuationL2Sq_def, Finset.sum_congr rfl fun x _ ↦ hcoord x, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hsum_crw, hsum_p]

/-- Causal difference-kernel convolution identity for `avgFluctuationL2Sq`: for `1 ≤ d`, `3 ≤ N`,
`0 ≤ t`, and `Adj 0 e`, the $L^2(\pi)$ fluctuation variance equals `d * N ^ d` times the causal
convolution of `S_{t-s}(0, 0) - S_{t-s}(e, 0)` against `S_s^0(0, 0) - S_s^0(e, 0)`. -/
theorem avgFluctuationL2Sq_pi_single_zero_eq_integral_diffKernel_sub {d N : ℕ} [NeZero N]
    (hd : 1 ≤ d) (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) {e : Fin d → ZMod N}
    (he : (discreteTorusGraph d N).Adj 0 e) :
    avgFluctuationL2Sq d N (Pi.single 0 1) t =
      (d : ℝ) * (N : ℝ) ^ d *
        ∫ s in (0 : ℝ)..t,
          (diffKernel d N (t - s) 0 0 - diffKernel d N (t - s) e 0) *
            (diffFreeKernel d N s 0 0 - diffFreeKernel d N s e 0) := by
  rw [avgFluctuationL2Sq_pi_single_zero_eq_sub d N ht,
    diffKernel_sub_diffFreeKernel_eq_intervalIntegral hd hN ht 0]
  let e₀ := torusUnitVec d N
  have he₀ : (discreteTorusGraph d N).Adj 0 e₀ := torusUnitVec_adj_zero hd (by omega)
  let H : ℝ → ℝ := fun r ↦
    (diffKernel d N r 0 0 - diffKernel d N r e₀ 0) *
      ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0,
        (1 / 2 : ℝ) * (diffFreeKernel d N (t - r) 0 0 - diffFreeKernel d N (t - r) 0 y)
  have hflip : ∫ r in (0 : ℝ)..t, H r = ∫ s in (0 : ℝ)..t, H (t - s) := by
    rw [intervalIntegral.integral_comp_sub_left H t, sub_self, sub_zero]
  change (N : ℝ) ^ d * ∫ r in (0 : ℝ)..t, H r = _
  rw [hflip]
  have hcard : ((discreteTorusGraph d N).neighborFinset 0).card = 2 * d := by
    rw [(discreteTorusGraph d N).card_neighborFinset_eq_degree,
      discreteTorusGraph_degree_of_three_le hN 0]
  have hcongr : ∀ s : ℝ, H (t - s) = (d : ℝ) *
      ((diffKernel d N (t - s) 0 0 - diffKernel d N (t - s) e 0) *
        (diffFreeKernel d N s 0 0 - diffFreeKernel d N s e 0)) := fun s ↦ by
    dsimp only [H]
    rw [sub_sub_cancel, diffKernel_neighbor_eq d N (t - s) he₀ he]
    have hfree : ∀ y ∈ (discreteTorusGraph d N).neighborFinset 0,
        (1 / 2 : ℝ) * (diffFreeKernel d N s 0 0 - diffFreeKernel d N s 0 y) =
          (1 / 2 : ℝ) * (diffFreeKernel d N s 0 0 - diffFreeKernel d N s e 0) := fun y hy ↦ by
      have hadj_y : (discreteTorusGraph d N).Adj 0 y := (mem_neighborFinset _ 0 y).mp hy
      have h1 := dirichletForm_rw_div_eq_diffFreeKernel_sub d N hd hN s hadj_y
      have h2 := dirichletForm_rw_div_eq_diffFreeKernel_sub d N hd hN s he
      rw [diffFreeKernel_symm d N s 0 y]
      linarith
    rw [Finset.sum_congr rfl hfree, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_two]
    ring
  simp_rw [hcongr, intervalIntegral.integral_const_mul]
  ring

/-- Graph-distance variant (`dist 0 e = 1`) of
`avgFluctuationL2Sq_pi_single_zero_eq_integral_diffKernel_sub`. -/
theorem avgFluctuationL2Sq_pi_single_zero_eq_integral_diffKernel_sub_of_dist {d N : ℕ} [NeZero N]
    (hd : 1 ≤ d) (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) {e : Fin d → ZMod N}
    (he : (discreteTorusGraph d N).dist 0 e = 1) :
    avgFluctuationL2Sq d N (Pi.single 0 1) t =
      (d : ℝ) * (N : ℝ) ^ d *
        ∫ s in (0 : ℝ)..t,
          (diffKernel d N (t - s) 0 0 - diffKernel d N (t - s) e 0) *
            (diffFreeKernel d N s 0 0 - diffFreeKernel d N s e 0) :=
  avgFluctuationL2Sq_pi_single_zero_eq_integral_diffKernel_sub hd hN ht
    (dist_eq_one_iff_adj.mp he)

/-- Dirichlet-form convolution identity for `avgFluctuationL2Sq`: for `1 ≤ d`, `3 ≤ N`, and
`0 ≤ t`, the $L^2(\pi)$ fluctuation variance equals `(1 / (d * N ^ d))` times the convolution of
the expected averaging Dirichlet form and the random-walk Dirichlet form. -/
theorem avgFluctuationL2Sq_pi_single_zero_eq_integral_dirichletForm {d N : ℕ} [NeZero N]
    (hd : 1 ≤ d) (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    avgFluctuationL2Sq d N (Pi.single 0 1) t =
      (1 / ((d : ℝ) * (N : ℝ) ^ d)) *
        ∫ s in (0 : ℝ)..t,
          (∫ ω, torusDirichletForm d N
            (fun x ↦ etaKernel d N (t - s) 0 x ω / torusUniform d N x) ∂avgEnvLaw d N) *
          torusDirichletForm d N
            (fun x ↦ heatKernelMatrix (torusSrwRate d N) s 0 x / torusUniform d N x) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  let e₀ := torusUnitVec d N
  have he₀ : (discreteTorusGraph d N).Adj 0 e₀ := torusUnitVec_adj_zero hd (by omega)
  rw [avgFluctuationL2Sq_pi_single_zero_eq_integral_diffKernel_sub hd hN ht he₀]
  have hcongr : ∀ s ∈ Set.uIcc 0 t,
      (diffKernel d N (t - s) 0 0 - diffKernel d N (t - s) e₀ 0) *
          (diffFreeKernel d N s 0 0 - diffFreeKernel d N s e₀ 0) =
        (1 / ((d : ℝ) * (N : ℝ) ^ d)) ^ 2 *
          ((∫ ω, torusDirichletForm d N
            (fun x ↦ etaKernel d N (t - s) 0 x ω / torusUniform d N x) ∂avgEnvLaw d N) *
            torusDirichletForm d N
              (fun x ↦ heatKernelMatrix (torusSrwRate d N) s 0 x / torusUniform d N x)) :=
    fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs
      rw [← dirichletForm_avg_div_eq_diffKernel_sub d N hd hN (sub_nonneg.mpr hs.2) he₀,
        ← dirichletForm_rw_div_eq_diffFreeKernel_sub d N hd hN s he₀]
      ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  field_simp [hd_pos.ne', hNd_pos.ne']

/-- Renewal-convolution representation of `avgFluctuationL2Sq` (`main.tex` line 834): for `1 ≤ d`,
`3 ≤ N`, and `0 ≤ t`, `(1 / (d * N ^ d)) * avgFluctuationL2Sq = (u * g)(t)`. -/
theorem avgFluctuationL2Sq_pi_single_zero_eq_halfLineConv {d N : ℕ} [NeZero N]
    (hd : 1 ≤ d) (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (1 / ((d : ℝ) * (N : ℝ) ^ d)) * avgFluctuationL2Sq d N (Pi.single 0 1) t =
      halfLineConv (renewalUnknownU d N) (renewalSourceG d N) t := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  let e₀ := torusUnitVec d N
  have he₀ : (discreteTorusGraph d N).Adj 0 e₀ := torusUnitVec_adj_zero hd (by omega)
  rw [avgFluctuationL2Sq_pi_single_zero_eq_integral_diffKernel_sub hd hN ht he₀,
    halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ ht]
  have hcongr : ∀ s ∈ Set.uIcc 0 t,
      (diffKernel d N (t - s) 0 0 - diffKernel d N (t - s) e₀ 0) *
          (diffFreeKernel d N s 0 0 - diffFreeKernel d N s e₀ 0) =
        renewalSourceG d N s * renewalUnknownU d N (t - s) := fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs
    have hs0 : ¬ s < 0 := not_lt.mpr hs.1
    have hts0 : ¬ t - s < 0 := not_lt.mpr (sub_nonneg.mpr hs.2)
    rw [renewalSourceG_def, renewalUnknownU_def, ite_eq_right hs0, ite_eq_right hts0, mul_comm]
  rw [intervalIntegral.integral_congr hcongr]
  field_simp [hd_pos.ne', hNd_pos.ne']

private lemma zmod_two_eq_zero_or_one (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma diffRate_one_two_eq_torusSrwRate :
    diffRate 1 2 = torusSrwRate 1 2 := by
  ext z w
  by_cases hzw : z = w
  · subst hzw; simp
  · rw [diffRate_def, ite_eq_right hzw]
    by_cases hz0 : z = 0
    · subst hz0; simp
    · rw [ite_eq_right hz0]
      have hz1 : z 0 = 1 := by
        have hne : z 0 ≠ 0 := fun h ↦ hz0 (funext fun i ↦ by fin_cases i; exact h)
        exact (zmod_two_eq_zero_or_one (z 0)).resolve_left hne
      have hw0 : w = 0 := by
        ext i; fin_cases i
        by_contra hne
        apply hzw; ext j; fin_cases j
        have hw1 : w 0 = 1 := (zmod_two_eq_zero_or_one (w 0)).resolve_left hne
        exact hz1.trans hw1.symm
      subst hw0
      have hadj : (discreteTorusGraph 1 2).Adj 0 z := by
        refine ⟨0, 1, Or.inl rfl, Ne.symm hz0, funext fun i ↦ ?_⟩
        fin_cases i; simp [hz1]
      have h0neg : (0 : Fin 1 → ZMod 2) ≠ -z := fun h ↦ hz0 (neg_eq_zero.mp h.symm)
      rw [ite_eq_left hadj, ite_eq_left rfl, ite_eq_right h0neg,
        torusSrwRate_apply, ite_eq_left hadj.symm]
      ring

/-- Counterexample at `d = 1`, `N = 2`, `t = 1` showing why `3 ≤ N` is required in the
Dirichlet-form and difference-kernel convolution formulas: for `e = Pi.single 0 1`,
`(discreteTorusGraph 1 2).Adj 0 e` holds, `avgFluctuationL2Sq 1 2 (Pi.single 0 1) 1` equals
`exp (-1) - exp (-2)`, while the Dirichlet-form convolution evaluates to `(exp (-1) - exp (-2)) / 2`
and the difference-kernel convolution evaluates to `2 * (exp (-1) - exp (-2))`. -/
theorem counterexample_concentration1_two :
    let e : Fin 1 → ZMod 2 := Pi.single 0 1
    (discreteTorusGraph 1 2).Adj 0 e ∧
    (discreteTorusGraph 1 2).dist 0 e = 1 ∧
    avgFluctuationL2Sq 1 2 (Pi.single 0 1) 1 ≠
      (1 / ((1 : ℝ) * (2 : ℝ) ^ 1)) *
        ∫ s in (0 : ℝ)..1,
          (∫ ω, torusDirichletForm 1 2
            (fun x ↦ etaKernel 1 2 (1 - s) 0 x ω / torusUniform 1 2 x) ∂avgEnvLaw 1 2) *
          torusDirichletForm 1 2
            (fun x ↦ heatKernelMatrix (torusSrwRate 1 2) s 0 x / torusUniform 1 2 x) ∧
    avgFluctuationL2Sq 1 2 (Pi.single 0 1) 1 ≠
      (1 : ℝ) * (2 : ℝ) ^ 1 *
        ∫ s in (0 : ℝ)..1,
          (diffKernel 1 2 (1 - s) 0 0 - diffKernel 1 2 (1 - s) e 0) *
            (diffFreeKernel 1 2 s 0 0 - diffFreeKernel 1 2 s e 0) := by
  let e : Fin 1 → ZMod 2 := Pi.single 0 1
  have hadj : (discreteTorusGraph 1 2).Adj 0 e := by
    simpa [e, torusUnitVec_def] using torusUnitVec_adj_zero (d := 1) (N := 2) le_rfl (by norm_num)
  have hdist : (discreteTorusGraph 1 2).dist 0 e = 1 := dist_eq_one_iff_adj.mpr hadj
  have he0_ne : (e - 0) 0 ≠ 0 := by simp [e]
  have h0e_ne : ((0 : Fin 1 → ZMod 2) - e) 0 ≠ 0 := by simp [e]
  have hS : ∀ r : ℝ, diffKernel 1 2 r 0 0 = (1 + Real.exp (-r)) / 2 ∧
      diffKernel 1 2 r e 0 = (1 - Real.exp (-r)) / 2 := fun r ↦ by
    constructor
    · rw [diffKernel_def, diffRate_one_two_eq_torusSrwRate, heatKernelMatrix_torusSrwRate_one_two]
      simp
    · rw [diffKernel_def, diffRate_one_two_eq_torusSrwRate, heatKernelMatrix_torusSrwRate_one_two]
      simp [e]
  have hS0 : ∀ r : ℝ, diffFreeKernel 1 2 r 0 0 = (1 + Real.exp (-2 * r)) / 2 ∧
      diffFreeKernel 1 2 r e 0 = (1 - Real.exp (-2 * r)) / 2 := fun r ↦ by
    constructor
    · rw [diffFreeKernel_eq_heatKernelMatrix_two_mul, heatKernelMatrix_torusSrwRate_one_two]
      simp only [sub_self, Pi.zero_apply, ↓reduceIte]; ring_nf
    · rw [diffFreeKernel_eq_heatKernelMatrix_two_mul, heatKernelMatrix_torusSrwRate_one_two]
      simp only [e, sub_zero, Pi.single_eq_same, one_ne_zero, ↓reduceIte]; ring_nf
  have hlhs : avgFluctuationL2Sq 1 2 (Pi.single 0 1) 1 = Real.exp (-1) - Real.exp (-2) := by
    rw [avgFluctuationL2Sq_pi_single_zero_eq_sub 1 2 zero_le_one, (hS 1).1, (hS0 1).1]
    norm_num; ring
  have hint_exp : ∫ s in (0 : ℝ)..1, Real.exp (-(1 - s)) * Real.exp (-2 * s) =
      Real.exp (-1) - Real.exp (-2) := by
    let G : ℝ → ℝ := fun s ↦ -Real.exp (-1 - s)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (Real.exp (-(1 - s)) * Real.exp (-2 * s)) s := fun s _ ↦ by
      have hd := (((hasDerivAt_id' s).const_sub (-1)).exp).neg
      refine hd.congr_deriv ?_
      rw [← Real.exp_add, show -(1 - s) + -2 * s = -1 - s by ring]; ring
    have hci : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(1 - s)) * Real.exp (-2 * s))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci]
    dsimp only [G]
    rw [show (-1 : ℝ) - 1 = -2 by norm_num, show (-1 : ℝ) - 0 = -1 by norm_num]; ring
  have hrhs3 : (1 : ℝ) * (2 : ℝ) ^ 1 *
        ∫ s in (0 : ℝ)..1,
          (diffKernel 1 2 (1 - s) 0 0 - diffKernel 1 2 (1 - s) e 0) *
            (diffFreeKernel 1 2 s 0 0 - diffFreeKernel 1 2 s e 0) =
      2 * (Real.exp (-1) - Real.exp (-2)) := by
    have hcongr : ∀ s : ℝ,
        (diffKernel 1 2 (1 - s) 0 0 - diffKernel 1 2 (1 - s) e 0) *
            (diffFreeKernel 1 2 s 0 0 - diffFreeKernel 1 2 s e 0) =
          Real.exp (-(1 - s)) * Real.exp (-2 * s) := fun s ↦ by
      rw [(hS (1 - s)).1, (hS (1 - s)).2, (hS0 s).1, (hS0 s).2]; ring
    simp_rw [hcongr]; rw [hint_exp]; ring
  have hdir_avg : ∀ r : ℝ, 0 ≤ r →
      ∫ ω, torusDirichletForm 1 2
        (fun x ↦ etaKernel 1 2 r 0 x ω / torusUniform 1 2 x) ∂avgEnvLaw 1 2 = Real.exp (-r) :=
    fun r hr ↦ by
      rw [← mul_crw_diff_eq_integral_dirichletForm 1 2 hr hadj,
        discreteTorusGraph_degree_two 1 0,
        show (∑ x : Fin 1 → ZMod 2, crwTransition 1 2 r (0, 0) (x, x)) =
          ∑ x : Fin 1 → ZMod 2, crwTransition 1 2 r (0, 0) (x + 0, x) by simp,
        sum_crwTransition_add_eq_diffKernel, sum_crwTransition_add_eq_diffKernel, sub_zero,
        diffKernel_symm 1 2 r 0 e, (hS r).1, (hS r).2]
      norm_num; ring
  have hdir_rw : ∀ s : ℝ,
      torusDirichletForm 1 2
        (fun x ↦ heatKernelMatrix (torusSrwRate 1 2) s 0 x / torusUniform 1 2 x) =
        Real.exp (-2 * s) := fun s ↦ by
    rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_sum_neighborFinset]
    have hnb : (discreteTorusGraph 1 2).neighborFinset 0 = {e} := by
      ext z; rw [mem_neighborFinset]
      constructor
      · intro hz
        rw [Finset.mem_singleton]
        ext i; fin_cases i
        have hne0 : z 0 ≠ 0 := fun h ↦ hz.ne.symm (funext fun j ↦ by fin_cases j; exact h)
        have hz1 : z 0 = 1 := (zmod_two_eq_zero_or_one (z 0)).resolve_left hne0
        simp [e, hz1]
      · intro hz; rw [Finset.mem_singleton.mp hz]; exact hadj
    rw [hnb, Finset.sum_singleton, heatKernelMatrix_torusSrwRate_one_two,
      heatKernelMatrix_torusSrwRate_one_two]
    simp only [sub_self, Pi.zero_apply, ↓reduceIte, h0e_ne, show -(2 * s) = -2 * s by ring]
    ring
  have hrhs1 : (1 / ((1 : ℝ) * (2 : ℝ) ^ 1)) *
        ∫ s in (0 : ℝ)..1,
          (∫ ω, torusDirichletForm 1 2
            (fun x ↦ etaKernel 1 2 (1 - s) 0 x ω / torusUniform 1 2 x) ∂avgEnvLaw 1 2) *
          torusDirichletForm 1 2
            (fun x ↦ heatKernelMatrix (torusSrwRate 1 2) s 0 x / torusUniform 1 2 x) =
      (Real.exp (-1) - Real.exp (-2)) / 2 := by
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        (∫ ω, torusDirichletForm 1 2
          (fun x ↦ etaKernel 1 2 (1 - s) 0 x ω / torusUniform 1 2 x) ∂avgEnvLaw 1 2) *
          torusDirichletForm 1 2
            (fun x ↦ heatKernelMatrix (torusSrwRate 1 2) s 0 x / torusUniform 1 2 x) =
        Real.exp (-(1 - s)) * Real.exp (-2 * s) := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [hdir_avg (1 - s) (sub_nonneg.mpr hs.2), hdir_rw s]
    rw [intervalIntegral.integral_congr hcongr, hint_exp]; ring
  have hpos_diff : 0 < Real.exp (-1) - Real.exp (-2) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
  refine ⟨hadj, hdist, ?_, ?_⟩
  · rw [hlhs, hrhs1]; linarith
  · rw [hlhs, hrhs3]; linarith

/-- Worst-case convexity reduction for `avgFluctuationL2Sq`: for any initial probability
distribution `ξ`, `avgFluctuationL2Sq d N ξ t ≤ avgFluctuationL2Sq d N (Pi.single 0 1) t`. -/
theorem avgFluctuationL2Sq_le_pi_single_zero (d N : ℕ) [NeZero N]
    {ξ : (Fin d → ZMod N) → ℝ} (hξ : IsProbDist ξ) (t : ℝ) :
    avgFluctuationL2Sq d N ξ t ≤ avgFluctuationL2Sq d N (Pi.single 0 1) t := by
  have hpt : ∀ (y : Fin d → ZMod N) (ω : AvgEnv d N),
      (etaProcess d N ξ t ω y / torusUniform d N y -
        (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) y / torusUniform d N y) ^ 2 ≤
      ∑ z : Fin d → ZMod N, ξ z *
        (etaProcess d N (Pi.single z 1) t ω y / torusUniform d N y -
          ((Pi.single z 1 : (Fin d → ZMod N) → ℝ) ᵥ* heatKernelMatrix (torusSrwRate d N) t) y /
            torusUniform d N y) ^ 2 := fun y ω ↦ by
    have hlin : etaProcess d N ξ t ω y / torusUniform d N y -
        (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) y / torusUniform d N y =
        ∑ z : Fin d → ZMod N, ξ z *
          (etaProcess d N (Pi.single z 1) t ω y / torusUniform d N y -
            ((Pi.single z 1 : (Fin d → ZMod N) → ℝ) ᵥ* heatKernelMatrix (torusSrwRate d N) t) y /
              torusUniform d N y) := by
      have hp1 : ∀ z : Fin d → ZMod N,
          ((Pi.single z (1 : ℝ) : (Fin d → ZMod N) → ℝ) ᵥ*
            heatKernelMatrix (torusSrwRate d N) t) y =
            heatKernelMatrix (torusSrwRate d N) t z y := fun z ↦ by
        change ∑ w, (Pi.single z (1 : ℝ) : (Fin d → ZMod N) → ℝ) w *
          heatKernelMatrix (torusSrwRate d N) t w y = _
        rw [Finset.sum_eq_single z (fun w _ hw ↦ by simp [hw])
          (fun hz ↦ False.elim (hz (Finset.mem_univ z)))]; simp
      simp_rw [hp1, etaProcess_pi_single]
      rw [etaProcess_eq_sum_etaKernel, show (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) y =
          ∑ z, ξ z * heatKernelMatrix (torusSrwRate d N) t z y from rfl,
        Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hlin]
    have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) :=
      Even.convexOn_pow (by decide : Even 2)
    simpa [smul_eq_mul] using
      hconv.map_sum_le (t := Finset.univ) (fun z _ ↦ hξ.nonneg z) hξ.sum_eq_one
        (fun _ _ ↦ Set.mem_univ _)
  have hint_le : ∀ y : Fin d → ZMod N,
      (∫ ω, (etaProcess d N ξ t ω y / torusUniform d N y -
          (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) y / torusUniform d N y) ^ 2
          ∂avgEnvLaw d N) ≤
        ∑ z : Fin d → ZMod N, ξ z *
          ∫ ω, (etaProcess d N (Pi.single z 1) t ω y / torusUniform d N y -
            ((Pi.single z 1 : (Fin d → ZMod N) → ℝ) ᵥ* heatKernelMatrix (torusSrwRate d N) t) y /
              torusUniform d N y) ^ 2 ∂avgEnvLaw d N := fun y ↦ by
    have hint_lhs : Integrable (fun ω ↦ (etaProcess d N ξ t ω y / torusUniform d N y -
        (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) y / torusUniform d N y) ^ 2)
        (avgEnvLaw d N) := by
      simp_rw [etaProcess_def]
      exact integrable_comp_etaTransition d N
        (F := fun M ↦ ((ξ ᵥ* M) y / torusUniform d N y -
          (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) y / torusUniform d N y) ^ 2)
        (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 t
    have hint_z : ∀ z ∈ (Finset.univ : Finset (Fin d → ZMod N)),
        Integrable (fun ω ↦ ξ z *
          (etaProcess d N (Pi.single z 1) t ω y / torusUniform d N y -
            ((Pi.single z 1 : (Fin d → ZMod N) → ℝ) ᵥ* heatKernelMatrix (torusSrwRate d N) t) y /
              torusUniform d N y) ^ 2) (avgEnvLaw d N) := fun z _ ↦ by
      simp_rw [etaProcess_def]
      exact (integrable_comp_etaTransition d N
        (F := fun M ↦ ((Pi.single z 1 ᵥ* M) y / torusUniform d N y -
          ((Pi.single z 1 : (Fin d → ZMod N) → ℝ) ᵥ* heatKernelMatrix (torusSrwRate d N) t) y /
            torusUniform d N y) ^ 2)
        (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 t).const_mul _
    have hmono := integral_mono hint_lhs (integrable_finsetSum Finset.univ hint_z) (hpt y)
    rw [integral_finsetSum Finset.univ hint_z] at hmono
    simpa only [integral_const_mul] using hmono
  calc
    avgFluctuationL2Sq d N ξ t
      = ∑ y : Fin d → ZMod N, torusUniform d N y *
          ∫ ω, (etaProcess d N ξ t ω y / torusUniform d N y -
            (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) y / torusUniform d N y) ^ 2
            ∂avgEnvLaw d N := avgFluctuationL2Sq_def d N ξ t
    _ ≤ ∑ y : Fin d → ZMod N, torusUniform d N y * ∑ z : Fin d → ZMod N, ξ z *
          ∫ ω, (etaProcess d N (Pi.single z 1) t ω y / torusUniform d N y -
            ((Pi.single z 1 : (Fin d → ZMod N) → ℝ) ᵥ* heatKernelMatrix (torusSrwRate d N) t) y /
              torusUniform d N y) ^ 2 ∂avgEnvLaw d N :=
        Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hint_le y) (torusUniform_pos y).le
    _ = ∑ z : Fin d → ZMod N, ξ z * avgFluctuationL2Sq d N (Pi.single z 1) t := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [avgFluctuationL2Sq_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ z : Fin d → ZMod N, ξ z * avgFluctuationL2Sq d N (Pi.single 0 1) t :=
        Finset.sum_congr rfl fun z _ ↦ by rw [avgFluctuationL2Sq_pi_single_eq_zero d N z t]
    _ = avgFluctuationL2Sq d N (Pi.single 0 1) t := by
        rw [← Finset.sum_mul, hξ.sum_eq_one, one_mul]

/-! ### 2. Early Concentration (Theorem 2.4) and Supercritical Asymptotic Limit -/

private lemma continuous_diffFreeKernel_entry' (d N : ℕ) [NeZero N] (x y : Fin d → ZMod N) :
    Continuous (fun t : ℝ ↦ diffFreeKernel d N t x y) := by
  have heq : (fun t : ℝ ↦ diffFreeKernel d N t x y) =
      fun t ↦ jumpSemigroup (diffFreeRate d N) t (fun k ↦ if k = y then 1 else 0) x :=
    funext fun t ↦ by rw [diffFreeKernel_def, heatKernelMatrix_apply_eq_jumpSemigroup]
  rw [heq]; exact continuous_jumpSemigroup_eval _ _ x

private lemma continuous_diffKernel_entry' (d N : ℕ) [NeZero N] (x y : Fin d → ZMod N) :
    Continuous (fun t : ℝ ↦ diffKernel d N t x y) := by
  have heq : (fun t : ℝ ↦ diffKernel d N t x y) =
      fun t ↦ jumpSemigroup (diffRate d N) t (fun k ↦ if k = y then 1 else 0) x :=
    funext fun t ↦ by rw [diffKernel_def, heatKernelMatrix_apply_eq_jumpSemigroup]
  rw [heq]; exact continuous_jumpSemigroup_eval _ _ x

private lemma measurable_renewalSourceG' (d N : ℕ) [NeZero N] :
    Measurable (renewalSourceG d N) := by
  have heq : renewalSourceG d N = (Set.Ici (0 : ℝ)).indicator
      (fun t ↦ diffFreeKernel d N t 0 0 - diffFreeKernel d N t (torusUnitVec d N) 0) := by
    ext t; rw [renewalSourceG_def]
    by_cases ht : t < 0
    · rw [ite_eq_left ht, Set.indicator_of_notMem (not_le.mpr ht)]
    · rw [ite_eq_right ht, Set.indicator_of_mem (not_lt.mp ht)]
  rw [heq]
  exact ((continuous_diffFreeKernel_entry' d N 0 0).sub
    (continuous_diffFreeKernel_entry' d N (torusUnitVec d N) 0)).measurable.indicator
    measurableSet_Ici

private lemma measurable_renewalUnknownU' (d N : ℕ) [NeZero N] :
    Measurable (renewalUnknownU d N) := by
  have heq : renewalUnknownU d N = (Set.Ici (0 : ℝ)).indicator
      (fun t ↦ diffKernel d N t 0 0 - diffKernel d N t (torusUnitVec d N) 0) := by
    ext t; rw [renewalUnknownU_def]
    by_cases ht : t < 0
    · rw [ite_eq_left ht, Set.indicator_of_notMem (not_le.mpr ht)]
    · rw [ite_eq_right ht, Set.indicator_of_mem (not_lt.mp ht)]
  rw [heq]
  exact ((continuous_diffKernel_entry' d N 0 0).sub
    (continuous_diffKernel_entry' d N (torusUnitVec d N) 0)).measurable.indicator measurableSet_Ici

private lemma measurable_renewalMajorantG' (d N : ℕ) [NeZero N] :
    Measurable (renewalMajorantG d N) := by
  rw [funext (renewalMajorantG_def d N)]
  exact measurable_const.mul (measurable_renewalSourceG' d N)

private lemma measurable_renewalMajorantU' (d N : ℕ) [NeZero N] :
    Measurable (renewalMajorantU d N) := by
  rw [funext (renewalMajorantU_def d N)]
  exact measurable_halfLineResolvent (measurable_renewalMajorantG' d N)

private lemma rpow_half_add_one_eq_sqrt_pow' {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    t ^ ((d : ℝ) / 2 + 1) = √t ^ (d + 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1; push_cast; ring

/-- Two-sided multi-scale concentration bounds for the averaging process around the random-walk
profile: for every `1 ≤ d`, sufficiently large `N`, and every `0 ≤ t`,
`avgFluctuationL2Sq d N (Pi.single 0 1) t` matches `min 1 t * torusDirichletScale d N t` from below
and up to `exp(B * t / N ^ (d + 2))` from above. -/
theorem exists_concentration_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∃ B > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ {t : ℝ}, 0 ≤ t →
        C₁ * min 1 t * torusDirichletScale d N t ≤
          avgFluctuationL2Sq d N (Pi.single 0 1) t ∧
        avgFluctuationL2Sq d N (Pi.single 0 1) t ≤
          C₂ * min 1 t * torusDirichletScale d N t *
            Real.exp (B * t / (N : ℝ) ^ (d + 2)) := by
  obtain ⟨C₁', hC₁', _, _, hrw_bd⟩ := exists_rw_dirichletForm_bounds hd
  obtain ⟨B, hB, C_U, hCU, N₀, hN₀, hU_le⟩ := exists_renewalMajorantU_le hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let C₁ : ℝ := (1 / 2 : ℝ) * Real.exp (-4 * (d : ℝ)) * C₁'
  let C₂ : ℝ := max ((d : ℝ) * C_U) ((d : ℝ) * Real.exp (4 * Real.pi ^ 2))
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨B, hB, C₁, by positivity, C₂, hC₂_pos, N₀, hN₀, fun {N} _ hN {t} ht ↦ ?_⟩
  have hN3 : 3 ≤ N := hN₀.trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hN_pos d
  have hNd2_pos : (0 : ℝ) < (N : ℝ) ^ (d + 2) := pow_pos hN_pos (d + 2)
  have hdNd_pos : (0 : ℝ) < (d : ℝ) * (N : ℝ) ^ d := mul_pos hd_pos hNd_pos
  have hconv_id : avgFluctuationL2Sq d N (Pi.single 0 1) t =
      (d : ℝ) * (N : ℝ) ^ d * halfLineConv (renewalUnknownU d N) (renewalSourceG d N) t := by
    have h := avgFluctuationL2Sq_pi_single_zero_eq_halfLineConv hd hN3 ht
    field_simp [hd_pos.ne', hNd_pos.ne'] at h; linarith
  have hu_nn : ∀ x ≥ 0, 0 ≤ renewalUnknownU d N x :=
    fun x _ ↦
      (renewalSourceG_nonneg hd hN3 x).trans (renewalSourceG_le_renewalUnknownU d N hd hN3 x)
  have hg_nn : ∀ x ≥ 0, 0 ≤ renewalSourceG d N x := fun x _ ↦ renewalSourceG_nonneg hd hN3 x
  have hu_le1 : ∀ x ≥ 0, renewalUnknownU d N x ≤ 1 := fun x _ ↦ renewalUnknownU_le_one d N x
  have hg_le1 : ∀ x ≥ 0, renewalSourceG d N x ≤ 1 :=
    fun x hx ↦ (renewalSourceG_le_renewalUnknownU d N hd hN3 x).trans (hu_le1 x hx)
  have hprod_meas :
      Measurable (fun s ↦ renewalSourceG d N s * renewalUnknownU d N (t - s)) :=
    (measurable_renewalSourceG' d N).mul
      ((measurable_renewalUnknownU' d N).comp (measurable_const.sub measurable_id))
  have hprod_int : IntegrableOn
      (fun s ↦ renewalSourceG d N s * renewalUnknownU d N (t - s)) (Set.Icc 0 t) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      hprod_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
    have h1 := hg_nn s hs.1
    have h2 := hu_nn (t - s) (sub_nonneg.mpr hs.2)
    have h3 := hg_le1 s hs.1
    have h4 := hu_le1 (t - s) (sub_nonneg.mpr hs.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
    nlinarith
  rw [hconv_id]
  constructor
  · let m : ℝ := min 1 (t / 2)
    have hm0 : 0 ≤ m := le_min zero_le_one (by linarith)
    have hmt : m ≤ t := (min_le_right 1 (t / 2)).trans (by linarith)
    have hm1 : m ≤ 1 := min_le_left 1 (t / 2)
    have hm_ge : (1 / 2 : ℝ) * min 1 t ≤ m :=
      le_min (by linarith [min_le_left (1 : ℝ) t]) (by linarith [min_le_right (1 : ℝ) t])
    have hsub_m : Set.Icc 0 m ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hmt
    have hpt_lb : ∀ s ∈ Set.Icc 0 m,
        Real.exp (-4 * (d : ℝ)) * renewalSourceG d N t ≤
          renewalSourceG d N s * renewalUnknownU d N (t - s) := fun s hs ↦ by
      have hts_nn : 0 ≤ t - s := by linarith [hs.2]
      have hts_le : t - s ≤ t := by linarith [hs.1]
      have hs_le1 : s ≤ 1 := hs.2.trans hm1
      have hgs : Real.exp (-4 * (d : ℝ)) ≤ renewalSourceG d N s := calc
        Real.exp (-4 * (d : ℝ)) = Real.exp (-4 * (d : ℝ) * 1) := by ring_nf
        _ ≤ renewalSourceG d N 1 := exp_le_renewalSourceG hd hN3 zero_le_one
        _ ≤ renewalSourceG d N s := antitoneOn_renewalSourceG hd hN3 hs.1 zero_le_one hs_le1
      have huts : renewalSourceG d N t ≤ renewalUnknownU d N (t - s) :=
        (antitoneOn_renewalSourceG hd hN3 hts_nn ht hts_le).trans
          (renewalSourceG_le_renewalUnknownU d N hd hN3 (t - s))
      exact mul_le_mul hgs huts (hg_nn t ht) (hg_nn s hs.1)
    have hconv_lb : (1 / 2 : ℝ) * Real.exp (-4 * (d : ℝ)) * min 1 t * renewalSourceG d N t ≤
        halfLineConv (renewalUnknownU d N) (renewalSourceG d N) t := by
      rw [halfLineConv_comm, halfLineConv_apply]
      calc
        (1 / 2 : ℝ) * Real.exp (-4 * (d : ℝ)) * min 1 t * renewalSourceG d N t
          = ((1 / 2 : ℝ) * min 1 t) * (Real.exp (-4 * (d : ℝ)) * renewalSourceG d N t) := by ring
        _ ≤ m * (Real.exp (-4 * (d : ℝ)) * renewalSourceG d N t) :=
            mul_le_mul_of_nonneg_right hm_ge
              (mul_nonneg (Real.exp_nonneg _) (hg_nn t ht))
        _ = ∫ _s in Set.Icc 0 m, Real.exp (-4 * (d : ℝ)) * renewalSourceG d N t := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal hm0]
        _ ≤ ∫ s in Set.Icc 0 m, renewalSourceG d N s * renewalUnknownU d N (t - s) :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
              (hprod_int.mono_set hsub_m) measurableSet_Icc hpt_lb
        _ ≤ ∫ s in Set.Icc 0 t, renewalSourceG d N s * renewalUnknownU d N (t - s) :=
            setIntegral_mono_set hprod_int
              (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
                mul_nonneg (hg_nn s hs.1) (hu_nn (t - s) (sub_nonneg.mpr hs.2)))
              (Filter.Eventually.of_forall hsub_m)
    have hdN_g : C₁' * torusDirichletScale d N t ≤
        (d : ℝ) * (N : ℝ) ^ d * renewalSourceG d N t := by
      have h := (hrw_bd hN3 ht).1
      have hg_eq := dirichletForm_rw_div_eq_renewalSourceG d N hd hN3 ht
      have hg_eq' : torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) =
          (d : ℝ) * (N : ℝ) ^ d * renewalSourceG d N t := by
        field_simp [hd_pos.ne', hNd_pos.ne'] at hg_eq; linarith
      rwa [hg_eq'] at h
    calc
      C₁ * min 1 t * torusDirichletScale d N t
        = (1 / 2 : ℝ) * Real.exp (-4 * (d : ℝ)) * min 1 t *
            (C₁' * torusDirichletScale d N t) := by dsimp only [C₁]; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-4 * (d : ℝ)) * min 1 t *
            ((d : ℝ) * (N : ℝ) ^ d * renewalSourceG d N t) :=
          mul_le_mul_of_nonneg_left hdN_g
            (mul_nonneg (by positivity) (le_min zero_le_one ht))
      _ = (d : ℝ) * (N : ℝ) ^ d *
            ((1 / 2 : ℝ) * Real.exp (-4 * (d : ℝ)) * min 1 t * renewalSourceG d N t) := by ring
      _ ≤ (d : ℝ) * (N : ℝ) ^ d *
            halfLineConv (renewalUnknownU d N) (renewalSourceG d N) t :=
          mul_le_mul_of_nonneg_left hconv_lb hdNd_pos.le
  · by_cases ht1 : 1 < t
    · have ht_pos : 0 < t := lt_trans zero_lt_one ht1
      have hmin1 : min 1 t = 1 := min_eq_left ht1.le
      have hmin_ge1 : 1 ≤ min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1)) := by
        rw [rpow_half_add_one_eq_sqrt_pow' ht d]
        exact le_min (one_le_pow₀ hN_ge1) (one_le_pow₀ (Real.one_le_sqrt.mpr ht1.le))
      have hd_cast : (1 : ℝ) ≤ (d : ℝ) + 1 / 2 := by
        have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
        linarith
      have hres_series : halfLineRenewalSeries (renewalSourceG d N) (renewalMajorantG d N) t ≤
          renewalMajorantU d N t := by
        rw [renewalMajorantU_def]
        exact halfLineRenewalSeries_le_halfLineResolvent
          (measurable_renewalSourceG' d N) (measurable_renewalMajorantG' d N)
          (measurable_renewalMajorantG' d N)
          hg_nn
          (fun x hx ↦ by rw [renewalMajorantG_def]; exact mul_nonneg (by positivity) (hg_nn x hx))
          (fun x hx ↦ by rw [renewalMajorantG_def]; nlinarith [hg_nn x hx])
          (fun _ _ ↦ le_rfl)
          (fun _ _ ↦ ⟨renewalMajorantG d N 0, fun x hx ↦ by
            rw [renewalMajorantG_def, renewalMajorantG_def]
            exact mul_le_mul_of_nonneg_left
              (antitoneOn_renewalSourceG hd hN3 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.1 hx.1)
              (by positivity)⟩) ht
      have hconv_maj_int : IntegrableOn
          (fun s ↦ renewalSourceG d N s * renewalMajorantU d N (t - s)) (Set.Icc 0 t) := by
        let M_g : ℝ := renewalMajorantG d N 0
        have hM_g_nn : 0 ≤ M_g := by
          dsimp only [M_g]; rw [renewalMajorantG_def]
          exact mul_nonneg (by positivity) (hg_nn 0 le_rfl)
        have hpow_le : ∀ z ∈ Set.Icc 0 t,
            renewalMajorantU d N z ≤ M_g * Real.exp (M_g * t) := fun z hz ↦ by
          have hG_le : ∀ w ∈ Set.Icc 0 t, renewalMajorantG d N w ≤ M_g := fun w hw ↦ by
            dsimp only [M_g]; rw [renewalMajorantG_def, renewalMajorantG_def]
            exact mul_le_mul_of_nonneg_left
              (antitoneOn_renewalSourceG hd hN3 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hw.1 hw.1)
              (by positivity)
          have hfb : ∀ R ≥ 0, ∃ B', ∀ w ∈ Set.Icc 0 R, renewalMajorantG d N w ≤ B' :=
            fun _ _ ↦ ⟨M_g, fun w hw ↦ by
              dsimp only [M_g]; rw [renewalMajorantG_def, renewalMajorantG_def]
              exact mul_le_mul_of_nonneg_left
                (antitoneOn_renewalSourceG hd hN3 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hw.1 hw.1)
                (by positivity)⟩
          have h1 := hasSum_halfLineConvPow_halfLineResolvent (measurable_renewalMajorantG' d N)
            (fun w hw ↦ by rw [renewalMajorantG_def]; exact mul_nonneg (by positivity) (hg_nn w hw))
            hfb z
          have h2 : HasSum (fun n : ℕ ↦ M_g * ((M_g * t) ^ n / (n.factorial : ℝ)))
              (M_g * Real.exp (M_g * t)) := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
            exact (Real.summable_pow_div_factorial (M_g * t)).hasSum.mul_left M_g
          rw [renewalMajorantU_def]
          refine hasSum_le (fun n ↦ ?_) h1 h2
          have hzt : (M_g * z) ^ n ≤ (M_g * t) ^ n :=
            pow_le_pow_left₀ (mul_nonneg hM_g_nn hz.1)
              (mul_le_mul_of_nonneg_left hz.2 hM_g_nn) n
          exact (halfLineConvPow_le_pow_mul_pow_div_factorial (measurable_renewalMajorantG' d N)
            (fun w hw ↦ by rw [renewalMajorantG_def]; exact mul_nonneg (by positivity) (hg_nn w hw))
            hG_le n hz).trans (calc
              M_g ^ (n + 1) * z ^ n / (n.factorial : ℝ)
                = M_g * ((M_g * z) ^ n / (n.factorial : ℝ)) := by rw [pow_succ', mul_pow]; ring
              _ ≤ M_g * ((M_g * t) ^ n / (n.factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right hzt (Nat.cast_nonneg _)) hM_g_nn)
        have hmaj_meas :
            Measurable (fun s ↦ renewalSourceG d N s * renewalMajorantU d N (t - s)) :=
          (measurable_renewalSourceG' d N).mul
            ((measurable_renewalMajorantU' d N).comp (measurable_const.sub measurable_id))
        refine (integrableOn_const (C := M_g * Real.exp (M_g * t))
          (hs := measure_Icc_lt_top.ne)).mono' hmaj_meas.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
        have h1 := hg_nn s hs.1
        have h2 : 0 ≤ renewalMajorantU d N (t - s) := by
          rw [renewalMajorantU_def]; exact halfLineResolvent_nonneg _ _
        have h3 := hg_le1 s hs.1
        have h4 := hpow_le (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
        nlinarith [mul_nonneg hM_g_nn (Real.exp_nonneg (M_g * t))]
      have hconv_le_U : halfLineConv (renewalUnknownU d N) (renewalSourceG d N) t ≤
          renewalMajorantU d N t := by
        rw [halfLineConv_comm]
        have h1 : halfLineConv (renewalSourceG d N) (renewalUnknownU d N) t ≤
            halfLineConv (renewalSourceG d N) (renewalMajorantU d N) t := by
          rw [halfLineConv_apply, halfLineConv_apply]
          exact setIntegral_mono_on hprod_int hconv_maj_int measurableSet_Icc fun s hs ↦
            mul_le_mul_of_nonneg_left
              (renewalUnknownU_le_renewalMajorantU hd hN3 (sub_nonneg.mpr hs.2)) (hg_nn s hs.1)
        rw [halfLineRenewalSeries_eq_of_nonneg _ _ ht,
          ← funext (renewalMajorantU_def d N)] at hres_series
        linarith [hg_nn t ht]
      have hU_bd := hconv_le_U.trans (hU_le hN ht_pos)
      calc
        (d : ℝ) * (N : ℝ) ^ d * halfLineConv (renewalUnknownU d N) (renewalSourceG d N) t
          ≤ (d : ℝ) * (N : ℝ) ^ d *
              (C_U / min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1)) *
                Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2))) :=
            mul_le_mul_of_nonneg_left hU_bd hdNd_pos.le
        _ = ((d : ℝ) * C_U) * min 1 t * torusDirichletScale d N t *
              Real.exp (B * t / (N : ℝ) ^ (d + 2)) := by
            rw [hmin1, torusDirichletScale_def, max_eq_left hmin_ge1, Real.exp_add]; ring
        _ ≤ C₂ * min 1 t * torusDirichletScale d N t *
              Real.exp (B * t / (N : ℝ) ^ (d + 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_min zero_le_one ht))
                (torusDirichletScale_nonneg d N t)) (Real.exp_nonneg _)
    · replace ht1 : t ≤ 1 := not_lt.mp ht1
      have hmin_t : min 1 t = t := min_eq_right ht1
      have hconv_le_t : halfLineConv (renewalUnknownU d N) (renewalSourceG d N) t ≤ t := by
        rw [halfLineConv_comm, halfLineConv_apply]
        calc
          ∫ s in Set.Icc 0 t, renewalSourceG d N s * renewalUnknownU d N (t - s)
            ≤ ∫ _s in Set.Icc 0 t, (1 : ℝ) :=
              setIntegral_mono_on hprod_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
                measurableSet_Icc fun s hs ↦ by
                  nlinarith [hg_nn s hs.1, hu_nn (t - s) (sub_nonneg.mpr hs.2),
                    hg_le1 s hs.1, hu_le1 (t - s) (sub_nonneg.mpr hs.2)]
          _ = t := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
                ENNReal.toReal_ofReal ht, mul_one]
      have hmax1 : max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 = 1 := by
        rw [rpow_half_add_one_eq_sqrt_pow' ht d]
        exact max_eq_right ((min_le_right _ _).trans
          (pow_le_one₀ (Real.sqrt_nonneg t) (Real.sqrt_le_one.mpr ht1)))
      have hτ_pos := torusRelaxationTime_pos (N := N) (by omega)
      have hτ_ge := sq_div_two_mul_pi_sq_le_torusRelaxationTime (N := N) (by omega)
      have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1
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
        (d : ℝ) * (N : ℝ) ^ d * halfLineConv (renewalUnknownU d N) (renewalSourceG d N) t
          ≤ (d : ℝ) * (N : ℝ) ^ d * t := mul_le_mul_of_nonneg_left hconv_le_t hdNd_pos.le
        _ ≤ (d : ℝ) * (Real.exp (4 * Real.pi ^ 2) * torusDirichletScale d N t) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale_ge hd_pos.le) ht
        _ = ((d : ℝ) * Real.exp (4 * Real.pi ^ 2)) * min 1 t *
              torusDirichletScale d N t * 1 := by rw [hmin_t]; ring
        _ ≤ C₂ * min 1 t * torusDirichletScale d N t *
              Real.exp (B * t / (N : ℝ) ^ (d + 2)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_min zero_le_one ht))
                (torusDirichletScale_nonneg d N t))
              hexpB_ge1 zero_le_one
              (mul_nonneg (mul_nonneg hC₂_pos.le (le_min zero_le_one ht))
                (torusDirichletScale_nonneg d N t))

/-- **Supercritical early concentration** (`eq:concentration-summary`, `main.tex` line 251): along
any sequence of nonnegative times `t N` satisfying `t N / N ^ (2 * d / (d + 2)) → ∞` as `N → ∞`,
the worst-case $L^2(\pi)$ fluctuation `avgFluctuationL2Sq` around the annealed random-walk profile
tends to `0` (`N ^ (2 * d / (d + 2)) ≪ N ^ 2` for every `d ≥ 1`). -/
theorem tendsto_avgFluctuationL2Sq_zero_of_supercritical {d : ℕ} (hd : 1 ≤ d)
    {t : ℕ → ℝ} (ht_nn : ∀ N, 0 ≤ t N)
    (ht_super : Tendsto (fun N : ℕ ↦ t N / (N : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) + 2))) atTop atTop)
    (ξ : (N : ℕ) → (Fin d → ZMod N) → ℝ)
    (hξ : ∀ (N : ℕ) [NeZero N], IsProbDist (ξ N)) :
    Tendsto (fun N : ℕ ↦
      if h : 0 < N then
        @avgFluctuationL2Sq d N ⟨Nat.ne_of_gt h⟩ (ξ N) (t N)
      else 0) atTop (𝓝 0) := by
  obtain ⟨B, hB, _, _, C₂, hC₂, N₁, hN₁, hconc⟩ := exists_concentration_bounds hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  let α_exp : ℝ := (d : ℝ) / 2 + 1
  have hα_pos : 0 < α_exp := by dsimp only [α_exp]; positivity
  let r : ℕ → ℝ := fun N ↦ t N / (N : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) + 2))
  have hr_inv : Tendsto (fun N ↦ (r N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht_super
  have hr_pow0 : Tendsto (fun N ↦ ((r N)⁻¹) ^ α_exp) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hα_pos.ne'] using hr_inv.rpow_const (Or.inr hα_pos.le)
  have hinv_N2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have hN_top : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by norm_num)).comp hN_top)
  have hmaj_0 : Tendsto (fun N : ℕ ↦ C₂ * (((r N)⁻¹) ^ α_exp + ((N : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
    simpa using (hr_pow0.add hinv_N2).const_mul C₂
  obtain ⟨N₂, hN₂_r⟩ := eventually_atTop.mp (tendsto_atTop.mp ht_super 1)
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun N hN1 ↦ ?_⟩)
    (eventually_atTop.mpr ⟨max (max N₁ (⌈B / 8⌉₊ + 1)) N₂, fun N hN_max ↦ ?_⟩) hmaj_0
  · have hpos : 0 < N := by omega
    rw [dite_eq_left hpos]
    have : NeZero N := ⟨Nat.ne_of_gt hpos⟩
    exact avgFluctuationL2Sq_nonneg d N (ξ N) (t N)
  · have hN_ge_N₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_max
    have hN_ge_B : ⌈B / 8⌉₊ + 1 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_max
    have hN_ge_N₂ : N₂ ≤ N := (le_max_right _ _).trans hN_max
    have hN3 : 3 ≤ N := hN₁.trans hN_ge_N₁
    have hpos : 0 < N := by omega
    rw [dite_eq_left hpos]
    have : NeZero N := ⟨Nat.ne_of_gt hpos⟩
    have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hpos
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hr_ge1 : 1 ≤ r N := hN₂_r N hN_ge_N₂
    have ht_ge1 : 1 ≤ t N := by
      have hp_ge1 : 1 ≤ (N : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) + 2)) :=
        Real.one_le_rpow hN_ge1 (by positivity)
      have hmul := mul_le_mul hr_ge1 hp_ge1 zero_le_one (le_trans zero_le_one hr_ge1)
      rwa [one_mul, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hN_rpos _).ne'] at hmul
    have ht_pos : 0 < t N := lt_of_lt_of_le zero_lt_one ht_ge1
    have hτ_pos := torusRelaxationTime_pos (N := N) (by omega)
    have hτ_le := torusRelaxationTime_le_sq_div_eight (N := N) (by omega)
    have hB_le_N : B / 8 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈B / 8⌉₊ ≤ N))
    have hB_le_Nd : B / 8 ≤ (N : ℝ) ^ d :=
      hB_le_N.trans (by simpa using pow_le_pow_right₀ hN_ge1 hd)
    have hexp_le1 : Real.exp (-2 * t N / torusRelaxationTime N + B * t N / (N : ℝ) ^ (d + 2)) ≤
        1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have h1 : 16 / (N : ℝ) ^ 2 ≤ 2 / torusRelaxationTime N := by
        rw [div_le_div_iff₀ (pow_pos hN_rpos 2) hτ_pos]; linarith
      have h2 : B / (N : ℝ) ^ (d + 2) ≤ 8 / (N : ℝ) ^ 2 := by
        rw [pow_add, div_le_div_iff₀ (mul_pos (pow_pos hN_rpos d) (pow_pos hN_rpos 2))
          (pow_pos hN_rpos 2)]
        nlinarith [pow_pos hN_rpos 2]
      have h8_16 : 8 / (N : ℝ) ^ 2 ≤ 16 / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      have hrate : B / (N : ℝ) ^ (d + 2) ≤ 2 / torusRelaxationTime N :=
        h2.trans (h8_16.trans h1)
      have hsub : (-2 / torusRelaxationTime N + B / (N : ℝ) ^ (d + 2)) * t N ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by rw [neg_div]; linarith) ht_pos.le
      linarith [show -2 * t N / torusRelaxationTime N + B * t N / (N : ℝ) ^ (d + 2) =
        (-2 / torusRelaxationTime N + B / (N : ℝ) ^ (d + 2)) * t N by ring]
    have hconc_ub : avgFluctuationL2Sq d N (ξ N) (t N) ≤
        C₂ * ((N : ℝ) ^ d / min ((N : ℝ) ^ (d + 2)) (t N ^ α_exp)) := by
      have hmin1 : min 1 (t N) = 1 := min_eq_left ht_ge1
      have hmin_ge1 : 1 ≤ min ((N : ℝ) ^ (d + 2)) (t N ^ α_exp) := by
        dsimp only [α_exp]
        rw [rpow_half_add_one_eq_sqrt_pow' ht_pos.le d]
        exact le_min (one_le_pow₀ hN_ge1) (one_le_pow₀ (Real.one_le_sqrt.mpr ht_ge1))
      calc
        avgFluctuationL2Sq d N (ξ N) (t N)
          ≤ avgFluctuationL2Sq d N (Pi.single 0 1) (t N) :=
            avgFluctuationL2Sq_le_pi_single_zero d N (hξ N) (t N)
        _ ≤ C₂ * min 1 (t N) * torusDirichletScale d N (t N) *
              Real.exp (B * t N / (N : ℝ) ^ (d + 2)) := (hconc hN_ge_N₁ (ht_nn N)).2
        _ = C₂ * ((N : ℝ) ^ d / min ((N : ℝ) ^ (d + 2)) (t N ^ α_exp)) *
              Real.exp (-2 * t N / torusRelaxationTime N + B * t N / (N : ℝ) ^ (d + 2)) := by
            dsimp only [α_exp]
            rw [hmin1, torusDirichletScale_def, max_eq_left hmin_ge1, Real.exp_add]; ring
        _ ≤ C₂ * ((N : ℝ) ^ d / min ((N : ℝ) ^ (d + 2)) (t N ^ α_exp)) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1
              (mul_nonneg hC₂.le (div_nonneg (pow_nonneg hN_rpos.le d) (by linarith)))
        _ = C₂ * ((N : ℝ) ^ d / min ((N : ℝ) ^ (d + 2)) (t N ^ α_exp)) := mul_one _
    have hdiv_le : (N : ℝ) ^ d / min ((N : ℝ) ^ (d + 2)) (t N ^ α_exp) ≤
        ((r N)⁻¹) ^ α_exp + ((N : ℝ) ^ 2)⁻¹ := by
      by_cases hcmp : (N : ℝ) ^ (d + 2) ≤ t N ^ α_exp
      · rw [min_eq_left hcmp, pow_add]
        have h1 : (N : ℝ) ^ d / ((N : ℝ) ^ d * (N : ℝ) ^ 2) = ((N : ℝ) ^ 2)⁻¹ := by
          field_simp [hN_rpos.ne']
        rw [h1]
        linarith [Real.rpow_nonneg (inv_nonneg.mpr (le_trans zero_le_one hr_ge1)) α_exp]
      · rw [min_eq_right (not_le.mp hcmp).le]
        have hpow_eq : (N : ℝ) ^ d / t N ^ α_exp = ((r N)⁻¹) ^ α_exp := by
          dsimp only [r]
          rw [inv_div, Real.div_rpow (Real.rpow_nonneg hN_rpos.le _) ht_pos.le,
            ← Real.rpow_mul hN_rpos.le,
            show (2 * (d : ℝ) / ((d : ℝ) + 2)) * α_exp = (d : ℝ) by
              dsimp only [α_exp]; field_simp [hd2_pos.ne'],
            Real.rpow_natCast]
        rw [hpow_eq]
        linarith [inv_nonneg.mpr (sq_nonneg (N : ℝ))]
    exact hconc_ub.trans (mul_le_mul_of_nonneg_left hdiv_le hC₂.le)

end Papers.arxiv_2311_14176
end
