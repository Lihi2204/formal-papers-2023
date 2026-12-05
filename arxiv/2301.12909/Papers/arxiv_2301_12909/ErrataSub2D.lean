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

public import PaperLib.Analysis.LaplaceTransform.StretchedExpLaplace
public import PaperLib.Analysis.SpecialFunctions.HyperbolicRatioKernels
public import Papers.arxiv_2301_12909.Convergence1DWave
public import Papers.arxiv_2301_12909.Errata
public import Papers.arxiv_2301_12909.ErrataWave1D
public import Papers.arxiv_2301_12909.HeatSubordination2D

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erratum 5 Counterexample: 2D Sub-Diffusion Convergence (`Proof_DNWR2D.tex:63`)

Formalizes a concrete counterexample on canonical `SymParams 1`, `realLaplace`, and
`linftyStripNorm` carriers refuting the printed 2D sub-diffusion convergence estimate in
`arXiv:2301.12909v1` (`Proof_DNWR2D.tex:63`), where `A_lit` omits the fractional power `T^ν` in
the denominator `(2 * h / T) ^ (1 / (1 - ν))`.

## Main declarations

* `erratum5_2d_A_Tnu_counterexample`: refutes the printed 2D convergence estimate using
  `A_lit` (missing `^ν` on `T`) on a 3-subdomain `SymParams 1` configuration at `ν = 1 / 2` and
  `T = 10 ^ (-4 : ℝ)` for both `h = 1 / 4` and `h_lit = 1 / 2`, together with the 1D shifted
  kernel non-existence at `h_lit = min_j h_j / 2` on `SymParams 2`.

## Source correspondence

* `Proof_DNWR2D.tex`:
  - `Proof_DNWR2D.tex:63`: `erratum5_2d_A_Tnu_counterexample`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2301_12909

private lemma gamma_le_one_of_mem_Icc_2d {x : ℝ} (hx₁ : 1 ≤ x) (hx₂ : x ≤ 2) :
    Real.Gamma x ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (by linarith : 0 ≤ 2 - x) (by linarith : 0 ≤ x - 1)
    (by ring)
  have h2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      one_mul]
  rw [Real.Gamma_one, h2] at hconv
  simpa only [smul_eq_mul, show (2 - x) * 1 + (x - 1) * 2 = x by ring,
    show (2 - x) * 1 + (x - 1) * 1 = 1 by ring] using hconv

private lemma pow_two_le_exp_nat_2d (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ zero_le_two h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

private lemma integrableOn_exp_neg_mul_Ioc_2d {T : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 T) volume) :
    IntegrableOn (fun τ ↦ Real.exp (-τ) * f τ) (Ioc 0 T) volume :=
  hf.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by linarith [hτ.1])) (c := 1)

/-! ### 3. 2D Sub-Diffusion `A_lit` (Missing `T^ν`) Counterexample (`Proof_DNWR2D.tex:63`) -/

private lemma integral_sin_mul_sin_Ioc_ext (m n : ℕ) :
    ∫ η in Ioc 0 π, Real.sin (((m + 1 : ℕ) : ℝ) * η) * Real.sin (((n + 1 : ℕ) : ℝ) * η) =
      if m = n then π / 2 else 0 := by
  have hcos_int : ∀ k : ℤ,
      ∫ η in (0 : ℝ)..π, Real.cos ((k : ℝ) * η) = if k = 0 then π else 0 := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ite_eq_right hk]
      have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      let F : ℝ → ℝ := fun η ↦ Real.sin ((k : ℝ) * η) / (k : ℝ)
      have hderiv : ∀ η ∈ uIcc (0 : ℝ) π, HasDerivAt F (Real.cos ((k : ℝ) * η)) η := fun η _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) (k : ℝ) η :=
          ((hasDerivAt_id η).const_mul (k : ℝ)).congr_deriv (mul_one _)
        exact (((Real.hasDerivAt_sin ((k : ℝ) * η)).comp η h1).div_const (k : ℝ)).congr_deriv
          (by field_simp [hk_ne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [F, Real.sin_int_mul_pi]
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hid : (fun η : ℝ ↦
        Real.sin (((m + 1 : ℕ) : ℝ) * η) * Real.sin (((n + 1 : ℕ) : ℝ) * η)) =
      fun η : ℝ ↦ (1 / 2 : ℝ) *
        (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * η) -
          Real.cos (((m + n + 2 : ℤ) : ℤ) * η)) := by
    ext η
    have hm1 : (((m + 1 : ℕ) : ℝ) * η) - (((n + 1 : ℕ) : ℝ) * η) =
        (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * η := by push_cast; ring
    have hm2 : (((m + 1 : ℕ) : ℝ) * η) + (((n + 1 : ℕ) : ℝ) * η) =
        (((m + n + 2 : ℤ) : ℤ) : ℝ) * η := by push_cast; ring
    rw [← hm1, ← hm2, Real.cos_sub, Real.cos_add]; ring
  rw [hid, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    hcos_int ((m : ℤ) - (n : ℤ)), hcos_int ((m + n + 2 : ℤ))]
  have hne : ((m : ℤ) + (n : ℤ) + 2 : ℤ) ≠ 0 := by omega
  have hiff : ((m : ℤ) - (n : ℤ) = 0) ↔ m = n := by omega
  rw [ite_eq_right hne, sub_zero]
  by_cases hmn : m = n
  · rw [ite_eq_left (hiff.mpr hmn), ite_eq_left hmn]; ring
  · rw [ite_eq_right (mt hiff.mp hmn), ite_eq_right hmn]; ring

private lemma stableSubDensity_one_one_eq_gaussian {τ : ℝ} (hτ : 0 < τ) :
    stableSubDensity 1 1 τ =
      (1 / 2 : ℝ) * τ ^ (-(3 / 2 : ℝ)) * (√π)⁻¹ * Real.exp (-1 / (4 * τ)) := by
  have hmw := Real.rpow_mul_mWright_eq_stableSubDensity (α := 1 / 2) (l := 1) (t := τ)
    (by norm_num) (by norm_num) one_pos hτ
  rw [show (2 : ℝ) * (1 / 2) = 1 by ring, show -((1 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) by ring,
    Real.mWright_half] at hmw
  rw [← hmw]
  have hsq : -((1 * τ ^ (-(1 / 2 : ℝ))) ^ 2) / 4 = -1 / (4 * τ) := by
    rw [one_mul, ← Real.rpow_natCast (τ ^ _) 2, Nat.cast_ofNat, ← Real.rpow_mul hτ.le,
      show -(1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one]
    field_simp [hτ.ne']
  rw [hsq]; ring

private lemma symParams1_uniform_waveEntryUpperLeft_le {q : SymParams 1} {h : ℝ} (hh : 0 < h)
    (hqκ : ∀ j : Fin 3, q.κ j = 1) (hqθ : q.θStar 0 = 1 / 2)
    (h1_le : 1 + fracLT (1 / 2) (10 ^ (-4 : ℝ)) / (4 * h) ≤ 2) :
    ∑ j : Fin 2, q.waveEntryUpperLeft (1 / 2) (10 ^ (-4 : ℝ)) h 0 j ≤ 16 := by
  let T : ℝ := 10 ^ (-4 : ℝ)
  have hT : 0 < T := by positivity
  have hLT_nn : 0 ≤ fracLT (1 / 2) T := fracLT_nonneg (by norm_num) (by norm_num) hT.le
  have hsq4 : (1 + fracLT (1 / 2) T / (4 * h)) ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hLT_nn (by positivity)))
      h1_le 2).trans_eq (by norm_num)
  rw [Fin.sum_univ_two]
  have h00 : q.waveEntryUpperLeft (1 / 2) T h 0 0 ≤ 8 := by
    rw [SplitParams.waveEntryUpperLeft_diag_last q (1 / 2) T h 0 (j := 0)
        (rfl : (0 : Fin 2).1 = (0 : Fin 1).1) (by decide : ¬((0 : Fin 1).1 + 1 < 1)),
      show SplitParams.ifaceL 1 1 0 = (0 : Fin 2) from rfl, hqθ,
      show SplitParams.subMid 1 1 = (1 : Fin 3) from rfl, hqκ 1, hqκ ⟨(0 : Fin 1).1, _⟩, div_one,
      Real.sqrt_one, mul_one]
    have hexp : Real.exp (-2 * fracLambda (1 / 2) * (h / T ^ (1 / 2 : ℝ)) ^
        (1 / (1 - (1 / 2 : ℝ)))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (fracLambda_pos (by norm_num) (by norm_num)).le)
        (Real.rpow_nonneg (div_nonneg hh.le (Real.rpow_nonneg hT.le _)) _)
    calc 4 * (1 / 2 : ℝ) * (1 + fracLT (1 / 2) T / (4 * h)) ^ 2 *
          Real.exp (-2 * fracLambda (1 / 2) * (h / T ^ (1 / 2 : ℝ)) ^
            (1 / (1 - (1 / 2 : ℝ))))
        ≤ 2 * 4 * 1 := mul_le_mul (by linarith [hsq4]) hexp (Real.exp_pos _).le (by norm_num)
      _ = 8 := by norm_num
  have h01 : q.waveEntryUpperLeft (1 / 2) T h 0 1 ≤ 8 := by
    rw [SplitParams.waveEntryUpperLeft_of_eq_mid q (1 / 2) T h 0 (j := 1)
        (rfl : (1 : Fin 2).1 = 1),
      show SplitParams.ifaceL 1 1 0 = (0 : Fin 2) from rfl, hqθ,
      show SplitParams.subMid 1 1 = (1 : Fin 3) from rfl, hqκ 1, hqκ ⟨(0 : Fin 1).1, _⟩, div_one,
      Real.sqrt_one, mul_one]
    dsimp only [Fin.val_zero]
    have hexp : Real.exp (-((1 + 1 - 0 : ℕ) : ℝ) * fracLambda (1 / 2) *
        (2 * ((1 - 0 - 1 : ℕ) : ℝ) * h / (((1 + 1 - 0 : ℕ) : ℝ) * T ^ (1 / 2 : ℝ))) ^
          (1 / (1 - (1 / 2 : ℝ)))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
          (fracLambda_pos (by norm_num) (by norm_num)).le)
        (Real.rpow_nonneg (div_nonneg
          (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hh.le)
          (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hT.le _))) _)
    calc (2 : ℝ) ^ (1 + 1 - 0) * (1 / 2) * (1 + fracLT (1 / 2) T / (4 * h)) ^ (1 + 1 - 0) *
          Real.exp (-((1 + 1 - 0 : ℕ) : ℝ) * fracLambda (1 / 2) *
            (2 * ((1 - 0 - 1 : ℕ) : ℝ) * h / (((1 + 1 - 0 : ℕ) : ℝ) * T ^ (1 / 2 : ℝ))) ^
              (1 / (1 - (1 / 2 : ℝ))))
        ≤ 2 * 4 * 1 := mul_le_mul
          (by rw [show (1 + 1 - 0 : ℕ) = 2 by decide]; linarith [hsq4])
          hexp (Real.exp_pos _).le (by norm_num)
      _ = 8 := by norm_num
  linarith

private lemma symParams1_uniform_waveInfNorm_le {p : SymParams 1}
    (hp_κ : ∀ j : Fin 3, p.κ j = 1) {h : ℝ} (hh : 1 / 4 ≤ h) :
    p.waveInfNorm (1 / 2) (10 ^ (-4 : ℝ)) h ≤ 16 := by
  let T : ℝ := 10 ^ (-4 : ℝ)
  have hh_pos : 0 < h := by linarith
  have hT : 0 < T := by positivity
  have hθ0 : p.θStar 0 = 1 / 2 := by
    simp only [split_θStar_eq, hp_κ, div_one, Real.sqrt_one, ite_self]; norm_num
  have hθr : p.reflect.θStar 0 = 1 / 2 := by
    rw [p.reflect_θStar]
    simp only [split_θStar_eq, hp_κ, div_one, Real.sqrt_one, ite_self]; norm_num
  have hLT_le : fracLT (1 / 2) T ≤ 1 := by
    rw [fracLT_def, fracLambda_def]
    have hgam := gamma_le_one_of_mem_Icc_2d (x := 2 - 1 / 2) (by norm_num) (by norm_num)
    have hT_half : T ^ (1 / 2 : ℝ) = 1 / 100 := by
      dsimp only [T]
      rw [show (10 : ℝ) ^ (-4 : ℝ) = (1 / 100 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast (1 / 100 : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hΛ_half : ((1 - 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) / (1 - 1 / 2))) ^
        (1 - 1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self (by norm_num), Real.rpow_one,
        show (1 / 2 : ℝ) * (1 / 2) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast (1 / 2 : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hT_half, hΛ_half]; linarith
  have hLT_nn : 0 ≤ fracLT (1 / 2) T := fracLT_nonneg (by norm_num) (by norm_num) hT.le
  have h1_le : 1 + fracLT (1 / 2) T / (4 * h) ≤ 2 := by
    have hdiv : fracLT (1 / 2) T / (4 * h) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  rw [SplitParams.waveInfNorm_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
    simp_rw [SplitParams.waveEntryUpper_def, dite_eq_left (by decide : (0 : Fin 2).1 < 1)]
    exact symParams1_uniform_waveEntryUpperLeft_le hh_pos hp_κ hθ0 h1_le
  · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
    simp_rw [SplitParams.waveEntryUpper_def, dite_eq_right (by decide : ¬((1 : Fin 2).1 < 1))]
    rw [Fin.sum_univ_two,
      show (⟨1 + 1 - 1 - (1 : Fin 2).1, _⟩ : Fin 1) = 0 by decide,
      show (⟨1 + 1 - 1 - (1 : Fin 2).1, _⟩ : Fin 2) = 0 by decide,
      show (⟨1 + 1 - 1 - (0 : Fin 2).1, _⟩ : Fin 2) = 1 by decide]
    have hle_r := symParams1_uniform_waveEntryUpperLeft_le (q := p.reflect) hh_pos
      (fun j ↦ hp_κ _) hθr h1_le
    rw [Fin.sum_univ_two] at hle_r
    linarith

/-- Counterexample for the printed 2D sub-diffusion convergence bound (`Proof_DNWR2D.tex:63`)
with `A_lit = (1 - ν) * ν ^ (ν / (1 - ν)) * (2 * h / T) ^ (1 / (1 - ν))` (missing `^ν` on
`T`) on a 3-subdomain `SymParams 1` configuration at `ν = 1 / 2`, `T = 10 ^ (-4 : ℝ)`, and
`k = 1`, holding for both the repaired `h = (min_j h_j) / 4 = 1 / 4` and the printed
`h_lit = (min_j h_j) / 2 = 1 / 2`, alongside non-existence of an `L^1(0, ∞)` 1D shifted kernel
at `h_lit = (min_j h_j) / 2` on `SymParams 2`. -/
theorem erratum5_2d_A_Tnu_counterexample :
    let ν : ℝ := 1 / 2
    let T : ℝ := 10 ^ (-4 : ℝ)
    ∃ (p : SymParams 1) (w₀ w₁ : Fin 2 → ℝ → ℝ → ℝ),
      p.a = ![1, 1, 1] ∧
      p.κ = ![1, 1, 1] ∧
      (∀ j : Fin 3, p.h j = 1) ∧
      (∀ j : Fin 2, MemLp (Function.uncurry (w₀ j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))) ∧
      (∀ i : Fin 2, MemLp (Function.uncurry (w₁ i)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyStripNorm T (w₀ j)) = 1 ∧
      (∀ (s : ℝ), 0 < s → ∀ (n : ℕ) (i : Fin 2),
        let sineCoeff := fun (f : ℝ → ℝ → ℝ) (t : ℝ) ↦
          (2 / π) * ∫ y in Ioc 0 π, f t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)
        let z : ℂ := ((Real.sqrt (s ^ (2 * ν) + 1 * ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ)
        (realLaplace (sineCoeff (w₁ i)) s : ℂ) =
          ((p.ρHatOpt z).mulVec (fun j ↦ (realLaplace (sineCoeff (w₀ j)) s : ℂ))) i) ∧
      (let h_rep : ℝ := (Finset.univ.inf' Finset.univ_nonempty p.h) / 4
       let h_lit : ℝ := (Finset.univ.inf' Finset.univ_nonempty p.h) / 2
       let A_lit : ℝ → ℝ := fun h ↦
         (1 - ν) * ν ^ (ν / (1 - ν)) * (2 * h / T) ^ (1 / (1 - ν))
       (∀ r : Fin 3, 2 * h_rep < p.h r) ∧
       (p.waveInfNorm ν T h_rep) ^ 1 * Real.exp (-A_lit h_rep * (1 : ℝ) ^ (1 / (1 - ν))) *
           Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyStripNorm T (w₀ j)) <
         Finset.univ.sup' Finset.univ_nonempty (fun i ↦ linftyStripNorm T (w₁ i)) ∧
       (p.waveInfNorm ν T h_lit) ^ 1 * Real.exp (-A_lit h_lit * (1 : ℝ) ^ (1 / (1 - ν))) *
           Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyStripNorm T (w₀ j)) <
         Finset.univ.sup' Finset.univ_nonempty (fun i ↦ linftyStripNorm T (w₁ i))) ∧
      (∃ p₂ : SymParams 2,
        p₂.a = ![1, 1, 1, 1, 1] ∧
        p₂.κ = ![1, 1, 1, 1, 1] ∧
        let h_lit : ℝ := (Finset.univ.inf' Finset.univ_nonempty p₂.h) / 2
        Tendsto (fun s : ℝ ↦ Real.exp (2 * h_lit * s ^ ν) *
          (p₂.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 1 0).re) atTop (𝓝 (2 * p₂.θStar 1)) ∧
        2 * p₂.θStar 1 ≠ 0 ∧
        ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
          ∀ s > 0, realLaplace K s =
            Real.exp (2 * h_lit * s ^ ν) * (p₂.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 1 0).re) := by
  dsimp only
  let T : ℝ := 10 ^ (-4 : ℝ)
  have hT_val : T = 1 / 10000 := by norm_num [T]
  have hT_pos : 0 < T := by positivity
  let p : SymParams 1 :=
    { hmL := Nat.one_pos, hmR := Nat.one_pos, a := ![1, 1, 1], κ := ![1, 1, 1],
      ha_pos := fun j ↦ by fin_cases j <;> norm_num,
      hκ_pos := fun j ↦ by fin_cases j <;> norm_num,
      x := ![0, 1, 2, 3], hx_step := fun j ↦ by fin_cases j <;> norm_num }
  have hp_h : ∀ j : Fin 3, p.h j = 1 := fun j ↦ by fin_cases j <;> simp [p, split_h_eq]
  have hp_κ : ∀ j : Fin 3, p.κ j = 1 := fun j ↦ by fin_cases j <;> rfl
  have hCosh_int : IntegrableOn (Real.coshRatioKernel (1 / 2) 0 1) (Ioi 0) volume :=
    Real.integrableOn_coshRatioKernel_Ioi (by norm_num) (by norm_num) le_rfl one_pos
  have hF₁_int : IntegrableOn (fun τ ↦ Real.exp (-τ) * Real.coshRatioKernel (1 / 2) 0 1 τ)
      (Ioi 0) volume :=
    (integrableOn_exp_neg_mul_of_integrableOn hCosh_int zero_le_one).congr_fun
      (fun τ _ ↦ by simp) measurableSet_Ioi
  let F₁ : ℝ → ℝ := fun t ↦ ∫ τ in Ioc 0 t, Real.exp (-τ) * Real.coshRatioKernel (1 / 2) 0 1 τ
  have hF₁_cont : Continuous F₁ := continuous_setIntegral_Ioc hF₁_int
  let w₀ : Fin 2 → ℝ → ℝ → ℝ := ![0, fun t y ↦ (if 0 < t then 1 else 0) * Real.sin y]
  let w₁ : Fin 2 → ℝ → ℝ → ℝ := ![fun t y ↦ (1 / 2) * Real.sin y * F₁ t, 0]
  have hw00 : w₀ 0 = 0 := rfl
  have hw01 : w₀ 1 = fun t y ↦ (if 0 < t then 1 else 0) * Real.sin y := rfl
  have hw10 : w₁ 0 = fun t y ↦ (1 / 2) * Real.sin y * F₁ t := rfl
  have hw11 : w₁ 1 = 0 := rfl
  have hw₀_mem : ∀ j : Fin 2,
      MemLp (Function.uncurry (w₀ j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) := fun j ↦ by
    fin_cases j
    · simp [hw00, Function.uncurry_def]
    · have hmeas : Measurable (Function.uncurry (w₀ 1)) := by
        rw [hw01]
        exact (measurable_const.ite (measurableSet_lt measurable_const measurable_fst)
          measurable_const).mul (Real.continuous_sin.comp continuous_snd).measurable
      refine memLp_top_of_bound hmeas.aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
      rw [Function.uncurry_apply_pair, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hw01]
      dsimp only; rw [ite_eq_left hq.1.1, one_mul, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
  have hw₁_mem : ∀ i : Fin 2,
      MemLp (Function.uncurry (w₁ i)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) := fun i ↦ by
    fin_cases i
    · have hcont : Continuous (Function.uncurry (w₁ 0)) := by
        rw [hw10]
        exact (continuous_const.mul (Real.continuous_sin.comp continuous_snd)).mul
          (hF₁_cont.comp continuous_fst)
      let M : ℝ := (1 / 2) *
        ∫ τ in Ioi (0 : ℝ), |Real.exp (-τ) * Real.coshRatioKernel (1 / 2) 0 1 τ|
      refine memLp_top_of_bound hcont.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q _
      rw [Function.uncurry_apply_pair, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hw10]
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hF_bd : |F₁ q.1| ≤ ∫ τ in Ioi (0 : ℝ),
          |Real.exp (-τ) * Real.coshRatioKernel (1 / 2) 0 1 τ| :=
        (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_set hF₁_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            Ioc_subset_Ioi_self.eventuallySubset)
      exact mul_le_mul (mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _))
        hF_bd (abs_nonneg _) (by norm_num)
    · simp [hw11, Function.uncurry_def]
  have hw₀_sup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyStripNorm T (w₀ j)) = 1 := by
    have h0 : linftyStripNorm T (w₀ 0) = 0 := by
      refine (linftyStripNorm_le_of_ae_le le_rfl (ae_of_all _ fun _ ↦ ?_)).antisymm
        (linftyStripNorm_nonneg _ _)
      simp [hw00]
    have h1_le : linftyStripNorm T (w₀ 1) ≤ 1 := by
      refine linftyStripNorm_le_of_ae_le zero_le_one ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
      rw [hw01]; dsimp only; rw [ite_eq_left hq.1.1, one_mul]
      exact Real.abs_sin_le_one _
    have h1_ge : 1 ≤ linftyStripNorm T (w₀ 1) := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let ε' : ℝ := min ε (1 / 2)
      have hε' : 0 < ε' := lt_min hε (by norm_num)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp Real.continuous_sin.continuousAt ε' hε'
      let a₁ := max 0 (π / 2 - δ / 2)
      let b₁ := min π (π / 2 + δ / 2)
      have ha₁_lt : a₁ < π / 2 := max_lt (by positivity) (by linarith)
      have hb₁_gt : π / 2 < b₁ := lt_min (by linarith [Real.pi_pos]) (by linarith)
      have hsub : Ioc 0 T ×ˢ Ioc a₁ b₁ ⊆ Ioc 0 T ×ˢ Ioc 0 π :=
        Set.prod_mono Subset.rfl fun y hy ↦
          ⟨(le_max_left 0 (π / 2 - δ / 2)).trans_lt hy.1, hy.2.trans (min_le_left _ _)⟩
      have hbox_pos : 0 < (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) (Ioc 0 T ×ˢ Ioc a₁ b₁) := by
        rw [Measure.restrict_apply (measurableSet_Ioc.prod measurableSet_Ioc),
          inter_eq_left.mpr hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
          Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_pos.mpr (mul_pos hT_pos (by linarith))
      have hne : ∃ q ∈ Ioc 0 T ×ˢ Ioc a₁ b₁, |w₀ 1 q.1 q.2| ≤ linftyStripNorm T (w₀ 1) := by
        by_contra hnone
        push Not at hnone
        exact hbox_pos.ne' (measure_mono_null (fun q hq ↦ by
          simp only [mem_compl_iff, mem_ofPred_eq, not_le]; exact hnone q hq)
          (ae_abs_le_linftyStripNorm (hw₀_mem 1)))
      obtain ⟨q, hq, hq_bd⟩ := hne
      have hdist : dist q.2 (π / 2) < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right 0 (π / 2 - δ / 2)).trans_lt hq.2.1],
          by linarith [hq.2.2.trans (min_le_right π (π / 2 + δ / 2))]⟩
      have hsin_d := hδ hdist
      rw [Real.dist_eq, Real.sin_pi_div_two, abs_sub_lt_iff] at hsin_d
      rw [hw01] at hq_bd; dsimp only at hq_bd
      rw [ite_eq_left hq.1.1, one_mul, ← hw01] at hq_bd
      have hε'_le : ε' ≤ ε := min_le_left _ _
      linarith [le_abs_self (Real.sin q.2)]
    have h1_eq : linftyStripNorm T (w₀ 1) = 1 := le_antisymm h1_le h1_ge
    exact fin_sup'_eq_of_forall _ 1 1
      (fun j ↦ by fin_cases j <;> simp [h0, h1_eq]) (by simp [h1_eq])
  have hrec : ∀ (s : ℝ), 0 < s → ∀ (n : ℕ) (i : Fin 2),
      let sineCoeff := fun (f : ℝ → ℝ → ℝ) (t : ℝ) ↦
        (2 / π) * ∫ y in Ioc 0 π, f t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)
      let z : ℂ := ((Real.sqrt (s ^ (2 * (1 / 2 : ℝ)) + 1 * ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ)
      (realLaplace (sineCoeff (w₁ i)) s : ℂ) =
        ((p.ρHatOpt z).mulVec (fun j ↦ (realLaplace (sineCoeff (w₀ j)) s : ℂ))) i := by
    intro s hs n i sineCoeff z
    have hsc_w00 : ∀ t, sineCoeff (w₀ 0) t = 0 := fun t ↦ by simp [sineCoeff, hw00]
    have hsc_w01 : ∀ t, sineCoeff (w₀ 1) t =
        (if 0 < t then 1 else 0) * (if n = 0 then 1 else 0) := fun t ↦ by
      dsimp only [sineCoeff]
      rw [hw01]
      have hpull : (∫ y in Ioc 0 π,
            ((if 0 < t then (1 : ℝ) else 0) * Real.sin y) * Real.sin (((n + 1 : ℕ) : ℝ) * y)) =
          (if 0 < t then (1 : ℝ) else 0) *
            ∫ y in Ioc 0 π, Real.sin (((0 + 1 : ℕ) : ℝ) * y) *
              Real.sin (((n + 1 : ℕ) : ℝ) * y) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
          rw [Nat.zero_add, Nat.cast_one, one_mul]; ring
      rw [hpull, integral_sin_mul_sin_Ioc_ext 0 n]
      by_cases hn : n = 0
      · subst hn; rw [ite_eq_left rfl, ite_eq_left rfl]; field_simp [Real.pi_ne_zero]
      · rw [ite_eq_right (Ne.symm hn), ite_eq_right hn]; simp only [mul_zero]
    have hsc_w11 : ∀ t, sineCoeff (w₁ 1) t = 0 := fun t ↦ by simp [sineCoeff, hw11]
    have hsc_w10 : ∀ t, sineCoeff (w₁ 0) t =
        (1 / 2) * F₁ t * (if n = 0 then 1 else 0) := fun t ↦ by
      dsimp only [sineCoeff]
      rw [hw10]
      have hpull : (∫ y in Ioc 0 π,
            ((1 / 2 : ℝ) * Real.sin y * F₁ t) * Real.sin (((n + 1 : ℕ) : ℝ) * y)) =
          ((1 / 2 : ℝ) * F₁ t) *
            ∫ y in Ioc 0 π, Real.sin (((0 + 1 : ℕ) : ℝ) * y) *
              Real.sin (((n + 1 : ℕ) : ℝ) * y) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
          rw [Nat.zero_add, Nat.cast_one, one_mul]; ring
      rw [hpull, integral_sin_mul_sin_Ioc_ext 0 n]
      by_cases hn : n = 0
      · subst hn; rw [ite_eq_left rfl, ite_eq_left rfl]; field_simp [Real.pi_ne_zero]
      · rw [ite_eq_right (Ne.symm hn), ite_eq_right hn]; simp only [mul_zero]
    have hz_pos : 0 < z.re := by rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr (by positivity)
    obtain ⟨_, h00, h01, h10, h11⟩ := symParams1_uniform_ρHatOpt hp_h hp_κ hz_pos
    have hw00_lap : realLaplace (sineCoeff (w₀ 0)) s = 0 := by simp [hsc_w00, realLaplace_def]
    by_cases hn : n = 0
    · subst hn
      have hz_val : z = ((Real.sqrt (s + 1) : ℝ) : ℂ) := by
        dsimp only [z]; rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]; norm_num
      have hw01_lap : realLaplace (sineCoeff (w₀ 1)) s = 1 / s := by
        rw [show sineCoeff (w₀ 1) = fun t ↦ if 0 < t then 1 else 0 from
          funext fun t ↦ by rw [hsc_w01 t, ite_eq_left rfl, mul_one]]
        exact (step_one_linftyNorm one_pos).2.2 s hs
      have hK_lap : realLaplace (fun t ↦ (1 / 2) * F₁ t) s =
          1 / (2 * s * Real.cosh (Real.sqrt (s + 1))) := by
        have hF_lap : realLaplace F₁ s = (1 / s) * realLaplace
            (fun τ ↦ Real.exp (-τ) * Real.coshRatioKernel (1 / 2) 0 1 τ) s :=
          realLaplace_setIntegral_Ioc hF₁_int hs
        have hcosh_lap : realLaplace
            (fun τ ↦ Real.exp (-τ) * Real.coshRatioKernel (1 / 2) 0 1 τ) s =
            1 / Real.cosh (Real.sqrt (s + 1)) := by
          rw [realLaplace_def]
          have hcongr : (∫ τ in Ioi (0 : ℝ), Real.exp (-s * τ) *
                (Real.exp (-τ) * Real.coshRatioKernel (1 / 2) 0 1 τ)) =
              ∫ τ in Ioi (0 : ℝ),
                Real.exp (-((s + 1) * τ)) * Real.coshRatioKernel (1 / 2) 0 1 τ :=
            setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [hcongr, Real.laplace_coshRatioKernel (by norm_num) (by norm_num) le_rfl one_pos
            (by linarith), zero_mul, Real.cosh_zero, one_mul, ← Real.sqrt_eq_rpow]
        have hpull : realLaplace (fun t ↦ (1 / 2 : ℝ) * F₁ t) s = (1 / 2) * realLaplace F₁ s := by
          rw [realLaplace_def, realLaplace_def, ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
        rw [hpull, hF_lap, hcosh_lap]; ring
      fin_cases i
      · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          h00, h01, hw00_lap, hw01_lap, hz_val,
          show sineCoeff (w₁ 0) = fun t ↦ (1 / 2 : ℝ) * F₁ t from funext fun t ↦ by
            simp [hsc_w10],
          hK_lap, Complex.ofReal_one, one_mul, ← Complex.ofReal_cosh]
        push_cast; ring
      · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          h10, h11, hw00_lap]
        simp [hsc_w11, realLaplace_def]
    · have hw01_lap : realLaplace (sineCoeff (w₀ 1)) s = 0 := by
        simp [hsc_w01, hn, realLaplace_def]
      fin_cases i
      · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          hw00_lap, hw01_lap]
        simp [hsc_w10, hn, realLaplace_def]
      · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          hw00_lap, hw01_lap]
        simp [hsc_w11, realLaplace_def]
  have hw₁_lb : (1 / 1280000 : ℝ) * Real.exp (-5000) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ linftyStripNorm T (w₁ i)) := by
    have hsplit_cosh : ∀ τ : ℝ, Real.coshRatioKernel (1 / 2) 0 1 τ =
        2 * stableSubDensity 1 1 τ - 2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ := fun τ ↦ by
      rw [Real.coshRatioKernel_def, sub_zero, add_zero, show (2 : ℝ) * 1 = 2 by norm_num,
        stretchedExpGeomKernel_def, stretchedExpGeomKernel_def]
      obtain ⟨u_bd, hu_sum, hu_bd⟩ := stretchedExpGeomKernel_unif_bound' (α := 1 / 2)
        (l₁ := 1) (l₂ := 2) (σ := -1) (by norm_num) (by norm_num) one_pos two_pos (by norm_num)
      have hsum : Summable fun n : ℕ ↦
          (-1 : ℝ) ^ n * stableSubDensity (2 * (1 / 2)) (1 + n * 2) τ :=
        hu_sum.of_norm_bounded fun n ↦ hu_bd n τ
      rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num] at hsum ⊢
      rw [hsum.tsum_eq_zero_add]
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero, pow_succ, mul_assoc]
      have hts : (∑' k : ℕ, (-1 : ℝ) ^ k * (-1 * stableSubDensity 1
            (1 + ((k + 1 : ℕ) : ℝ) * 2) τ)) =
          -∑' k : ℕ, (-1 : ℝ) ^ k * stableSubDensity 1 (3 + (k : ℝ) * 2) τ := by
        rw [← tsum_neg]
        refine tsum_congr fun k ↦ ?_
        rw [show 1 + ((k + 1 : ℕ) : ℝ) * 2 = 3 + (k : ℝ) * 2 by push_cast; ring]; ring
      rw [hts]; ring
    have hi_st_T : IntegrableOn (fun τ ↦ 2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ)
        (Ioc 0 T) volume :=
      (integrableOn_stretchedExpGeomKernel_Ioc (by norm_num) (by norm_num)
        (by norm_num) two_pos (by norm_num)).const_mul 2
    have hi_exp_T : IntegrableOn (fun τ ↦
        Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ)) (Ioc 0 T) volume :=
      integrableOn_exp_neg_mul_Ioc_2d hi_st_T
    have htail_bd : ∫ τ in Ioc 0 T,
        |Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ)| ≤
        4 * Real.exp (-22500) := by
      have h1 : ∫ τ in Ioc 0 T,
          |Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ)| ≤
          2 * ∫ τ in Ioc 0 T, |stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ| := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hi_exp_T.abs
          ((integrableOn_stretchedExpGeomKernel_Ioc (by norm_num) (by norm_num)
            (by norm_num) two_pos (by norm_num)).abs.const_mul 2) measurableSet_Ioc fun τ hτ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos two_pos]
        exact mul_le_of_le_one_left (by positivity)
          (Real.exp_le_one_iff.mpr (by linarith [hτ.1]))
      have h2 := integral_abs_stretchedExpGeomKernel_le (α := 1 / 2) (l₁ := 3) (l₂ := 2)
        (σ := -1) (t := T) (by norm_num) (by norm_num) (by norm_num) two_pos (by norm_num) hT_pos
      have hT_half : T ^ (1 / 2 : ℝ) = 1 / 100 := by
        dsimp only [T]
        rw [show (10 : ℝ) ^ (-4 : ℝ) = (1 / 100 : ℝ) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast (1 / 100 : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hΛ_val : (1 - 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) / (1 - 1 / 2)) = 1 / 4 := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self (by norm_num), Real.rpow_one]
        norm_num
      have hgam := gamma_le_one_of_mem_Icc_2d (x := 2 - 1 / 2) (by norm_num) (by norm_num)
      rw [hT_half, hΛ_val, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
        show (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
            ← Real.rpow_natCast (1 / 2 : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]
          norm_num,
        show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.rpow_two] at h2
      have hexp : Real.exp (-(1 / 4 : ℝ) * (3 / (1 / 100 : ℝ)) ^ 2) = Real.exp (-22500) := by
        congr 1; norm_num
      rw [hexp] at h2
      have h2' : ∫ τ in Ioc 0 T, |stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ| ≤
          2 * Real.exp (-22500) :=
        h2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      linarith
    have hF₁_ge : ∀ t ∈ Ioc (3 * T / 4) T, (1 / 320000 : ℝ) * Real.exp (-5000) ≤ F₁ t := by
      intro t ht
      have hsub1 : Ioc (T / 2) (3 * T / 4) ⊆ Ioc 0 t := fun τ hτ ↦
        ⟨lt_trans (by positivity) hτ.1, hτ.2.trans ht.1.le⟩
      have hsub2 : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
      have hi_ssd : IntegrableOn (fun τ ↦ Real.exp (-τ) * (2 * stableSubDensity 1 1 τ))
          (Ioc 0 t) volume :=
        (integrableOn_exp_neg_mul_Ioc_2d (T := T)
          (((integrableOn_stableSubDensity 1 1).mono_set Ioc_subset_Ioi_self).const_mul 2)).mono_set
          hsub2
      have hi_tail : IntegrableOn (fun τ ↦
          Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ)) (Ioc 0 t) volume :=
        hi_exp_T.mono_set hsub2
      have hF₁_split : F₁ t =
          (∫ τ in Ioc 0 t, Real.exp (-τ) * (2 * stableSubDensity 1 1 τ)) -
          ∫ τ in Ioc 0 t, Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ) := by
        dsimp only [F₁]
        rw [← integral_sub hi_ssd hi_tail]
        exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by rw [hsplit_cosh τ]; ring
      have h_ssd_lb : (1 / 160000 : ℝ) * Real.exp (-5000) ≤
          ∫ τ in Ioc 0 t, Real.exp (-τ) * (2 * stableSubDensity 1 1 τ) := by
        have hpt : ∀ τ ∈ Ioc (T / 2) (3 * T / 4),
            (1 / 4 : ℝ) * Real.exp (-5000) ≤
              Real.exp (-τ) * (2 * stableSubDensity 1 1 τ) := fun τ hτ ↦ by
          have hτ_pos : 0 < τ := lt_trans (by positivity) hτ.1
          rw [stableSubDensity_one_one_eq_gaussian hτ_pos]
          have hexp_τ : (1 / 2 : ℝ) ≤ Real.exp (-τ) := by
            have : -τ ≥ -(1 / 2 : ℝ) := by linarith [hT_val, hτ.2]
            linarith [Real.add_one_le_exp (-τ)]
          have hrpow_ge : 1 ≤ τ ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_neg hτ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hτ_pos _)]
            exact Real.rpow_le_one hτ_pos.le (hτ.2.trans (by linarith [hT_val])) (by norm_num)
          have hpi_ge : (1 / 2 : ℝ) ≤ (√π)⁻¹ := by
            rw [le_inv_comm₀ (by positivity) (Real.sqrt_pos.mpr Real.pi_pos),
              show ((1 / 2 : ℝ))⁻¹ = (2 : ℝ) by norm_num,
              show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
            exact Real.sqrt_le_sqrt Real.pi_lt_four.le
          have hexp_ker : Real.exp (-5000) ≤ Real.exp (-1 / (4 * τ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hdiv : 1 / (4 * τ) ≤ 5000 := by
              rw [div_le_iff₀ (by positivity)]; linarith [hT_val, hτ.1]
            linarith [show -1 / (4 * τ) = -(1 / (4 * τ)) by ring]
          calc (1 / 4 : ℝ) * Real.exp (-5000)
              = (1 / 2) * (2 * ((1 / 2) * 1 * (1 / 2) * Real.exp (-5000))) := by ring
            _ ≤ Real.exp (-τ) * (2 * ((1 / 2) * τ ^ (-(3 / 2 : ℝ)) * (√π)⁻¹ *
                  Real.exp (-1 / (4 * τ)))) := by gcongr
        have hconst_le := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hi_ssd.mono_set hsub1) measurableSet_Ioc hpt
        have hmono_set := setIntegral_mono_set hi_ssd (ae_of_all _ fun _ ↦
          mul_nonneg (Real.exp_pos _).le (mul_nonneg zero_le_two (stableSubDensity_nonneg _ _ _)))
          hsub1.eventuallySubset
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          show 3 * T / 4 - T / 2 = T / 4 by ring, hT_val,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hconst_le
        linarith
      have htail_t : |∫ τ in Ioc 0 t,
          Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ)| ≤
          4 * Real.exp (-22500) := by
        have h1 : |∫ τ in Ioc 0 t,
              Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ)| ≤
            ∫ τ in Ioc 0 t,
              |Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ)| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := volume.restrict (Ioc 0 t))
            (fun τ ↦ Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ))
        have h2 : ∫ τ in Ioc 0 t,
              |Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ)| ≤
            ∫ τ in Ioc 0 T,
              |Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ)| :=
          setIntegral_mono_set hi_exp_T.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
            hsub2.eventuallySubset
        exact (h1.trans h2).trans htail_bd
      have hgap : 4 * Real.exp (-22500) ≤ (1 / 320000 : ℝ) * Real.exp (-5000) := by
        have hexp_gap : (1280000 : ℝ) ≤ Real.exp 17500 :=
          ((by norm_num : (1280000 : ℝ) ≤ 2 ^ 21).trans (pow_two_le_exp_nat_2d 21)).trans
            (Real.exp_le_exp.mpr (by norm_num))
        have hmul := mul_le_mul_of_nonneg_right hexp_gap (Real.exp_pos (-22500)).le
        rw [← Real.exp_add, show (17500 : ℝ) + -22500 = -5000 by norm_num] at hmul
        linarith
      linarith [le_abs_self (∫ τ in Ioc 0 t,
        Real.exp (-τ) * (2 * stretchedExpGeomKernel (1 / 2) 3 2 (-1) τ))]
    have hsub : Ioc (3 * T / 4) T ×ˢ Ioc (π / 4) (3 * π / 4) ⊆ Ioc 0 T ×ˢ Ioc 0 π :=
      Set.prod_mono (fun t ht ↦ ⟨lt_trans (by positivity) ht.1, ht.2⟩)
        (fun y hy ↦ ⟨lt_trans (by positivity) hy.1, hy.2.trans (by linarith [Real.pi_pos])⟩)
    have hbox_pos : 0 < (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))
        (Ioc (3 * T / 4) T ×ˢ Ioc (π / 4) (3 * π / 4)) := by
      rw [Measure.restrict_apply (measurableSet_Ioc.prod measurableSet_Ioc),
        inter_eq_left.mpr hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
        Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (by linarith [Real.pi_pos]))
    have hne : ∃ q ∈ Ioc (3 * T / 4) T ×ˢ Ioc (π / 4) (3 * π / 4),
        |w₁ 0 q.1 q.2| ≤ linftyStripNorm T (w₁ 0) := by
      by_contra hnone
      push Not at hnone
      exact hbox_pos.ne' (measure_mono_null (fun q hq ↦ by
        simp only [mem_compl_iff, mem_ofPred_eq, not_le]; exact hnone q hq)
        (ae_abs_le_linftyStripNorm (hw₁_mem 0)))
    obtain ⟨q, hq, hq_bd⟩ := hne
    have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin q.2 := by
      have hsq : (1 / 2 : ℝ) ≤ Real.sin (π / 4) := by
        rw [Real.sin_pi_div_four]
        have h1 : (1 : ℝ) ≤ √2 := by
          rw [show (1 : ℝ) = √1 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      rcases le_or_gt q.2 (π / 2) with hq2 | hq2
      · exact hsq.trans (Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos, hq.2.1], hq2⟩ hq.2.1.le)
      · rw [← Real.sin_pi_sub q.2]
        exact hsq.trans (Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos, hq.2.2], by linarith⟩ (by linarith [hq.2.2]))
    have hpt_ge : (1 / 1280000 : ℝ) * Real.exp (-5000) ≤ |w₁ 0 q.1 q.2| := by
      have hF := hF₁_ge q.1 hq.1
      rw [hw10]
      calc (1 / 1280000 : ℝ) * Real.exp (-5000)
          = (1 / 2) * (1 / 2) * ((1 / 320000 : ℝ) * Real.exp (-5000)) := by ring
        _ ≤ (1 / 2) * Real.sin q.2 * F₁ q.1 := by gcongr
        _ ≤ |(1 / 2) * Real.sin q.2 * F₁ q.1| := le_abs_self _
    have hw_sup : linftyStripNorm T (w₁ 0) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ linftyStripNorm T (w₁ i)) :=
      Finset.le_sup' (fun i ↦ linftyStripNorm T (w₁ i)) (Finset.mem_univ (0 : Fin 2))
    exact (hpt_ge.trans hq_bd).trans hw_sup
  have hh_rep_eq : (Finset.univ.inf' Finset.univ_nonempty p.h) / 4 = 1 / 4 := by
    rw [fin_inf'_eq_of_forall p.h 0 1 (by simp [hp_h 0]) (fun j ↦ by simp [hp_h j])]
  have hh_lit_eq : (Finset.univ.inf' Finset.univ_nonempty p.h) / 2 = 1 / 2 := by
    rw [fin_inf'_eq_of_forall p.h 0 1 (by simp [hp_h 0]) (fun j ↦ by simp [hp_h j])]
  have h2_gap : ∀ {h A : ℝ}, 1 / 4 ≤ h → 6250000 ≤ A →
      (p.waveInfNorm (1 / 2) T h) ^ 1 * Real.exp (-A * (1 : ℝ) ^ (1 / (1 - (1 / 2 : ℝ)))) * 1 <
        (1 / 1280000 : ℝ) * Real.exp (-5000) := fun {h A} hh hA ↦ by
    have hinf := symParams1_uniform_waveInfNorm_le hp_κ hh
    rw [pow_one, Real.one_rpow, mul_one, mul_one]
    have hexp_gap : (20480000 : ℝ) < Real.exp (A - 5000) :=
      ((by norm_num : (20480000 : ℝ) < 2 ^ 25).trans_le
        (by simpa using pow_two_le_exp_nat_2d 25)).trans_le
        (Real.exp_le_exp.mpr (by linarith))
    have hmul := mul_lt_mul_of_pos_right hexp_gap (Real.exp_pos (-A))
    rw [← Real.exp_add, show A - 5000 + -A = -5000 by ring] at hmul
    have hle := mul_le_mul_of_nonneg_right hinf (Real.exp_pos (-A)).le
    linarith
  have hA_rep : (1 - 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) / (1 - 1 / 2)) *
      (2 * (1 / 4 : ℝ) / T) ^ (1 / (1 - (1 / 2 : ℝ))) = 6250000 := by
    rw [hT_val, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self (by norm_num), Real.rpow_one,
      show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.rpow_two]; norm_num
  have hA_lit : (1 - 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) / (1 - 1 / 2)) *
      (2 * (1 / 2 : ℝ) / T) ^ (1 / (1 - (1 / 2 : ℝ))) = 25000000 := by
    rw [hT_val, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self (by norm_num), Real.rpow_one,
      show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.rpow_two]; norm_num
  obtain ⟨p₂, hp₂_a, hp₂_κ, _, _, _, htend₂, hne₂, hno₂⟩ :=
    symParams2_uniform_rhoHatOpt_1_0_failure (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨p, w₀, w₁, rfl, rfl, hp_h, hw₀_mem, hw₁_mem, hw₀_sup, hrec,
    ⟨fun r ↦ by rw [hh_rep_eq, hp_h r]; norm_num, ?_, ?_⟩,
    ⟨p₂, hp₂_a, hp₂_κ, htend₂, hne₂, hno₂⟩⟩
  · rw [hh_rep_eq, hw₀_sup, hA_rep]
    exact (h2_gap (h := 1 / 4) (A := 6250000) le_rfl le_rfl).trans_le hw₁_lb
  · rw [hh_lit_eq, hw₀_sup, hA_lit]
    exact (h2_gap (h := 1 / 2) (A := 25000000) (by norm_num) (by norm_num)).trans_le hw₁_lb

end Papers.arxiv_2301_12909
