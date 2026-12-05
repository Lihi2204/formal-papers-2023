module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Pan, "An Elementary Proof of the
   Prime Number Theorem based on M\"obius Function", arXiv:2302.12218 (v1),
   https://arxiv.org/abs/2302.12218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.SelbergAsymptotic
public import Papers.arxiv_2302_12218.Defs
public import Papers.arxiv_2302_12218.Preliminaries

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Lemmas for `arXiv:2302.12218v1`

This module formalizes Lemma 1 (the smoothing inequality for $\mathcal{H}(x) =
e^{-\sqrt{x}}\mathcal{F}(e^{\sqrt{x}})$) and Lemma 2 (the zero-interval contraction inequality)
from Junda Pan's paper *"An Elementary Proof of the Prime Number Theorem based on Möbius
Function"* (`arXiv:2302.12218v1`), together with the intermediate Selberg–Tatuzawa–Iseki
estimates in Equations (8), (11), (12), and (18).

All declarations are proved under standard Lean axioms.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology

namespace Papers.arxiv_2302_12218

/-! ### Equations (8), (11), and (12): Selberg–Tatuzawa–Iseki Bounds -/

private lemma abs_moebius_le_one_real (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
  linarith

private lemma log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx0.le]; ring
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x := by linarith [Real.log_le_sub_one_of_pos hs0]
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  nlinarith

/-- Equation (8) of `arXiv:2302.12218v1`:
$\mathcal{F}(x)\log x + \sum_{n \le x} \Lambda(n)\mathcal{F}(x/n) = \mathcal{O}(x)$. -/
theorem mertensLogAvg_mul_log_add_sum_isBigO :
    (fun x : ℝ ↦ mertensLogAvg x * Real.log x +
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * mertensLogAvg (x / n))
      =O[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨C₁, _, hbound⟩ := ArithmeticFunction.sum_Ioc_log_div_sq_sub_isBigO.exists_pos
  have hbound_ev := hbound.bound; rw [eventually_atTop] at hbound_ev; obtain ⟨X₀, hX₀⟩ := hbound_ev
  refine IsBigO.of_bound (2 + 4 * C₁) ?_
  filter_upwards [eventually_ge_atTop (max 1 X₀)] with x hx
  have hx1 : 1 ≤ x := (le_max_left 1 X₀).trans hx
  have hx0 : 0 < x := by linarith
  have hti := tatuzawa_iseki_identity mertensLogAvg hx1
  simp only [smul_eq_mul] at hti
  have hrhs : (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊,
      (ArithmeticFunction.moebius d : ℝ) *
        (Real.log (x / d) * ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, mertensLogAvg (x / (d * k)))) =
      ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) * Real.log (x / d) ^ 2 := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hd).1
    have hd_le_x : (d : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le hx0.le)
    have hcongr : (∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, mertensLogAvg (x / (d * k))) =
        ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, mertensLogAvg ((x / d) / k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [div_div]
    rw [hcongr, sum_Ioc_mertensLogAvg_div_eq_log ((one_le_div hd_pos).mpr hd_le_x)]; ring
  have hlogsq_bd : (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / d) ^ 2) ≤ (2 + 4 * C₁) * x := by
    have h1 := hX₀ x ((le_max_right 1 X₀).trans hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x)), abs_le] at h1
    have h2 := log_sq_le_four_mul hx1; nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0, mul_comm (mertensLogAvg x), hti, hrhs]
  calc |∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) * Real.log (x / d) ^ 2|
      ≤ ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / d) ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log (x / d)))]
        exact (mul_le_mul_of_nonneg_right (abs_moebius_le_one_real d) (sq_nonneg _)).trans_eq
          (one_mul _)
    _ ≤ (2 + 4 * C₁) * x := hlogsq_bd

private lemma exists_bound_eq8_err :
    ∃ C : ℝ, 0 < C ∧ ∀ {y : ℝ}, 1 ≤ y →
      |mertensLogAvg y * Real.log y +
        ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n * mertensLogAvg (y / n)| ≤
        C * y := by
  obtain ⟨C₀, _, hbound⟩ := mertensLogAvg_mul_log_add_sum_isBigO.exists_pos
  have hbound_ev := hbound.bound; rw [eventually_atTop] at hbound_ev; obtain ⟨X₀, hX₀⟩ := hbound_ev
  let X₁ : ℝ := max 1 X₀
  have hX₁ : 1 ≤ X₁ := le_max_left 1 X₀
  let C : ℝ := C₀ + Real.log X₁ + ∑ n ∈ Finset.Ioc 0 ⌊X₁⌋₊, Λ n / n
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊X₁⌋₊, Λ n / n :=
    Finset.sum_nonneg fun n _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  refine ⟨C, by linarith [Real.log_nonneg hX₁], fun {y} hy ↦ ?_⟩
  by_cases hyX₁ : X₁ ≤ y
  · have h1 := hX₀ y ((le_max_right 1 X₀).trans hyX₁)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < y)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_nonneg hX₁]) (by linarith))
  · push Not at hyX₁
    have hterm1 : |mertensLogAvg y * Real.log y| ≤ Real.log X₁ * y := by
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg hy)]
      have h1 := abs_mertensLogAvg_le (by linarith : 0 ≤ y)
      have h2 := Real.log_le_log (by linarith : 0 < y) hyX₁.le
      nlinarith [Real.log_nonneg hy]
    have hterm2 : |∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, Λ n * mertensLogAvg (y / n)| ≤
        (∑ n ∈ Finset.Ioc 0 ⌊X₁⌋₊, Λ n / n) * y := by
      calc |∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, Λ n * mertensLogAvg (y / n)|
          ≤ ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, (Λ n / n) * y := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
            rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have h1 := abs_mertensLogAvg_le (x := y / n) (div_nonneg (by linarith) hn_pos.le)
            calc Λ n * |mertensLogAvg (y / n)| ≤ Λ n * (y / n) :=
                  mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
              _ = (Λ n / n) * y := by ring
        _ = (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, Λ n / n) * y := by rw [← Finset.sum_mul]
        _ ≤ (∑ n ∈ Finset.Ioc 0 ⌊X₁⌋₊, Λ n / n) * y :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hyX₁.le)) fun n _ _ ↦
                div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)) (by linarith)
    calc |mertensLogAvg y * Real.log y + ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, Λ n * mertensLogAvg (y / n)|
        ≤ |mertensLogAvg y * Real.log y| +
            |∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, Λ n * mertensLogAvg (y / n)| := abs_add_le _ _
      _ ≤ C * y := by dsimp [C]; nlinarith

private lemma sum_Ioc_vonMangoldt_double_eq {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * ∑ m ∈ Finset.Ioc 0 ⌊x / n⌋₊,
        Λ m * mertensLogAvg (x / ((n * m : ℕ) : ℝ))) =
      ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ * Λ) k * mertensLogAvg (x / k) := by
  set N := ⌊x⌋₊
  have h1 : (∑ n ∈ Finset.Ioc 0 N, Λ n * ∑ m ∈ Finset.Ioc 0 ⌊x / n⌋₊,
        Λ m * mertensLogAvg (x / ((n * m : ℕ) : ℝ))) =
      ∑ q ∈ (Finset.Ioc 0 N).sigma (fun n ↦ Finset.Ioc 0 ⌊x / n⌋₊),
        Λ q.1 * Λ q.2 * mertensLogAvg (x / ((q.1 * q.2 : ℕ) : ℝ)) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have h2 : (∑ k ∈ Finset.Ioc 0 N, (Λ * Λ) k * mertensLogAvg (x / k)) =
      ∑ p ∈ (Finset.Ioc 0 N).sigma (fun k ↦ k.divisorsAntidiagonal),
        Λ p.2.1 * Λ p.2.2 * mertensLogAvg (x / p.1) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
  rw [h1, h2]
  refine Finset.sum_nbij' (fun q ↦ ⟨q.1 * q.2, (q.1, q.2)⟩) (fun p ↦ ⟨p.2.1, p.2.2⟩)
    ?_ ?_ (fun _ _ ↦ rfl) ?_ (fun _ _ ↦ rfl)
  · rintro ⟨n, m⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at hq ⊢
    rcases hq with ⟨⟨hn0, _⟩, ⟨hm0, hm_fl⟩⟩
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hm_le : (m : ℝ) ≤ x / n := (Nat.cast_le.mpr hm_fl).trans (Nat.floor_le (by positivity))
    have hnm_le : ((n * m : ℕ) : ℝ) ≤ x := by push_cast; rw [le_div_iff₀ hnpos] at hm_le; linarith
    exact ⟨⟨Nat.mul_pos hn0 hm0, Nat.le_floor hnm_le⟩, ⟨trivial, (Nat.mul_pos hn0 hm0).ne'⟩⟩
  · rintro ⟨k, ⟨n, m⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at hp ⊢
    rcases hp with ⟨⟨_, hkN⟩, ⟨hnm, _⟩⟩
    have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hnm; omega
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hnm; omega
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hnm_le : ((n * m : ℕ) : ℝ) ≤ x := by
      rw [hnm]; exact (Nat.cast_le.mpr hkN).trans (Nat.floor_le hx)
    push_cast at hnm_le
    exact ⟨⟨hn0, by nlinarith⟩, ⟨hm0, Nat.le_floor ((le_div_iff₀ hnpos).mpr (by linarith))⟩⟩
  · rintro ⟨k, ⟨n, m⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at hp
    rcases hp with ⟨_, ⟨rfl, _⟩⟩; rfl

/-- Equation (11) of `arXiv:2302.12218v1`:
$\mathcal{F}(x)(\log x)^2 - \sum_{n \le x} \Lambda_2^-(n)\mathcal{F}(x/n) =
\mathcal{O}(x \log x)$. -/
theorem mertensLogAvg_mul_log_sq_sub_signedLambdaTwo_isBigO :
    (fun x : ℝ ↦ mertensLogAvg x * Real.log x ^ 2 -
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, signedLambdaTwo n * mertensLogAvg (x / n))
      =O[atTop] (fun x : ℝ ↦ x * Real.log x) := by
  obtain ⟨C₈, hC₈_pos, hE₈⟩ := exists_bound_eq8_err
  obtain ⟨C_M, hCM_pos, hMert⟩ :=
    ArithmeticFunction.sum_Ioc_vonMangoldt_div_sub_log_isBigO.exists_pos
  have hMert_ev := hMert.bound; rw [eventually_atTop] at hMert_ev; obtain ⟨X_M, hX_M⟩ := hMert_ev
  let E : ℝ → ℝ := fun y ↦
    mertensLogAvg y * Real.log y + ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, Λ n * mertensLogAvg (y / n)
  refine IsBigO.of_bound (2 * C₈ + 2 * C₈ * C_M) ?_
  filter_upwards [eventually_ge_atTop (max 2 X_M)] with x hx
  have hx2 : 2 ≤ x := (le_max_left 2 X_M).trans hx
  have hx0 : 0 < x := by linarith
  have hlogx_ge : (1 : ℝ) / 2 ≤ Real.log x :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hx2)
  have hlogx_nn : 0 ≤ Real.log x := by linarith
  have hid : mertensLogAvg x * Real.log x ^ 2 -
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, signedLambdaTwo n * mertensLogAvg (x / n) =
      E x * Real.log x - ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * E (x / n) := by
    have h1 : E x * Real.log x =
        mertensLogAvg x * Real.log x ^ 2 +
          (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * Real.log n * mertensLogAvg (x / n)) +
          ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * Real.log (x / n) * mertensLogAvg (x / n) := by
      dsimp [E]; rw [add_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
        have hlogx : Real.log x = Real.log (x / n) + Real.log n := by
          rw [Real.log_div hx0.ne' hnpos.ne']; ring
        rw [hlogx]; ring
    have h2 : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * E (x / n)) =
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * Real.log (x / n) * mertensLogAvg (x / n)) +
          ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ * Λ) k * mertensLogAvg (x / k) := by
      have hterm : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          Λ n * E (x / n) =
            Λ n * Real.log (x / n) * mertensLogAvg (x / n) +
              Λ n * ∑ m ∈ Finset.Ioc 0 ⌊x / n⌋₊,
                Λ m * mertensLogAvg (x / ((n * m : ℕ) : ℝ)) := fun n _ ↦ by
        dsimp [E]; rw [mul_add]; congr 1
        · ring
        · congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [div_div, Nat.cast_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, sum_Ioc_vonMangoldt_double_eq hx0.le]
    have h3 : (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, signedLambdaTwo k * mertensLogAvg (x / k)) =
        (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ * Λ) k * mertensLogAvg (x / k)) -
          ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, Λ k * Real.log k * mertensLogAvg (x / k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [signedLambdaTwo_apply]; ring
    linarith
  have hsum_lam : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / n) ≤ Real.log x + C_M := by
    have h := hX_M x ((le_max_right 2 X_M).trans hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le] at h; linarith
  have hb1 : |E x * Real.log x| ≤ C₈ * (x * Real.log x) := by
    rw [abs_mul, abs_of_nonneg hlogx_nn]; have h1 := hE₈ (by linarith : 1 ≤ x); nlinarith
  have hb2 : |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * E (x / n)| ≤
      (C₈ + 2 * C₈ * C_M) * (x * Real.log x) := by
    calc |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * E (x / n)|
        ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, C₈ * x * (Λ n / n) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
          have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
          have hn_le_x : (n : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le hx0.le)
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have h1 := hE₈ ((one_le_div hnpos).mpr hn_le_x)
          calc Λ n * |E (x / n)| ≤ Λ n * (C₈ * (x / n)) :=
                mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
            _ = C₈ * x * (Λ n / n) := by ring
      _ = C₈ * x * ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / n := by rw [← Finset.mul_sum]
      _ ≤ C₈ * x * (Real.log x + C_M) := by gcongr
      _ = C₈ * (x * Real.log x) + C₈ * C_M * x := by ring
      _ ≤ C₈ * (x * Real.log x) + 2 * C₈ * C_M * (x * Real.log x) := by
          have hmul : C₈ * C_M * x * 1 ≤ C₈ * C_M * x * (2 * Real.log x) :=
            mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 2 * Real.log x) (by positivity)
          linarith
      _ = (C₈ + 2 * C₈ * C_M) * (x * Real.log x) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx0.le hlogx_nn), hid]
  linarith [abs_sub (E x * Real.log x) (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * E (x / n))]

/-- Equation (12) of `arXiv:2302.12218v1`:
$|\mathcal{F}(x)|(\log x)^2 \le \sum_{n \le x} \Lambda_2(n)|\mathcal{F}(x/n)| + C x \log x$. -/
theorem abs_mertensLogAvg_mul_log_sq_le_selbergLambdaTwo :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x →
      |mertensLogAvg x| * Real.log x ^ 2 ≤
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          ArithmeticFunction.selbergLambdaTwo n * |mertensLogAvg (x / n)|) +
          C * x * Real.log x := by
  obtain ⟨C₁, _, hbound⟩ := mertensLogAvg_mul_log_sq_sub_signedLambdaTwo_isBigO.exists_pos
  have hbound_ev := hbound.bound; rw [eventually_atTop] at hbound_ev; obtain ⟨X₀, hX₀⟩ := hbound_ev
  let B : ℝ := max 2 X₀
  have hB2 : 2 ≤ B := le_max_left 2 X₀
  let C : ℝ := C₁ + Real.log B + 1
  refine ⟨C, by linarith [Real.log_nonneg (by linarith : 1 ≤ B)], fun {x} hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      ArithmeticFunction.selbergLambdaTwo n * |mertensLogAvg (x / n)| := by
    refine Finset.sum_nonneg fun n _ ↦ mul_nonneg ?_ (abs_nonneg _)
    rw [selbergLambdaTwo_eq]
    refine add_nonneg ?_
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n))
    rw [ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  by_cases hxB : B ≤ x
  · have h1 := hX₀ x ((le_max_right 2 X₀).trans hxB)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hx0.le hlogx_nn), abs_le] at h1
    have htri : |mertensLogAvg x| * Real.log x ^ 2 ≤
        |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, signedLambdaTwo n * mertensLogAvg (x / n)| +
          C₁ * (x * Real.log x) := by
      have habs_eq : |mertensLogAvg x| * Real.log x ^ 2 =
          |mertensLogAvg x * Real.log x ^ 2| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log x))]
      rw [habs_eq]
      linarith [abs_sub_abs_le_abs_sub (mertensLogAvg x * Real.log x ^ 2)
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, signedLambdaTwo n * mertensLogAvg (x / n)),
        (abs_le.mpr h1)]
    have hsum_le : |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, signedLambdaTwo n * mertensLogAvg (x / n)| ≤
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          ArithmeticFunction.selbergLambdaTwo n * |mertensLogAvg (x / n)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((abs_signedLambdaTwo_le n).trans_eq (selbergLambdaTwo_eq n).symm) (abs_nonneg _)
    have herr_le : C₁ * (x * Real.log x) ≤ C * x * Real.log x := by
      have : C₁ ≤ C := by dsimp [C]; linarith [Real.log_nonneg (by linarith : 1 ≤ B)]
      nlinarith
    linarith
  · push Not at hxB
    have hlog_le : Real.log x ≤ Real.log B := Real.log_le_log hx0 hxB.le
    have h1 : |mertensLogAvg x| * Real.log x ^ 2 ≤ x * Real.log x * Real.log B := by
      calc |mertensLogAvg x| * Real.log x ^ 2
          = |mertensLogAvg x| * (Real.log x * Real.log x) := by ring
        _ ≤ x * (Real.log x * Real.log B) :=
            mul_le_mul (abs_mertensLogAvg_le hx0.le)
              (mul_le_mul_of_nonneg_left hlog_le hlogx_nn) (by positivity) hx0.le
        _ = x * Real.log x * Real.log B := by ring
    have herr_le : x * Real.log x * Real.log B ≤ C * x * Real.log x := by
      calc x * Real.log x * Real.log B
          ≤ (x * Real.log x) * C :=
            mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (mul_nonneg hx0.le hlogx_nn)
        _ = C * x * Real.log x := by ring
    linarith

/-! ### Equations (15) and (18): Discrete Summation by Parts via Selberg's Formula -/

private lemma sum_Ioc_mul_by_parts (f g : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ i ∈ Finset.Ioc 0 N, f i * g i) =
      f N * (∑ j ∈ Finset.Ioc 0 N, g j) -
        ∑ i ∈ Finset.Ioc 0 (N - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.Ioc 0 i, g j) := by
  have hbp := Finset.sum_Ioc_by_parts f g (Nat.pos_of_ne_zero (by omega : N ≠ 0))
  simp only [smul_eq_mul, zero_add] at hbp
  have hG : ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), g i) =
      g 0 + ∑ j ∈ Finset.Ioc 0 k, g j := fun k ↦ by
    have hset : Finset.range (k + 1) = insert 0 (Finset.Ioc 0 k) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hset, Finset.sum_insert (by simp)]
  have htele : (∑ i ∈ Finset.Ioc 0 (N - 1), (f (i + 1) - f i)) = f N - f 1 := by
    have hIoc : Finset.Ioc 0 (N - 1) = Finset.Ico 1 N := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_Ico_sub f hN]
  rw [hbp, hG N, hG 0, Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, add_zero]
  have hsum_congr :
      (∑ i ∈ Finset.Ioc 0 (N - 1), (f (i + 1) - f i) * ∑ x ∈ Finset.range (i + 1), g x) =
      (∑ i ∈ Finset.Ioc 0 (N - 1), (f (i + 1) - f i) * ∑ j ∈ Finset.Ioc 0 i, g j) +
        g 0 * ∑ i ∈ Finset.Ioc 0 (N - 1), (f (i + 1) - f i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hG i]; ring
  rw [hsum_congr, htele]; ring

private lemma sum_Ioc_inv_le_log_add_one {x : ℝ} (hx : 1 ≤ x) :
    (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (1 : ℝ) / k) ≤ Real.log x + 1 := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hset : Finset.Ioc 0 N = insert 1 (Finset.Ico 2 (N + 1)) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_insert (by simp), Nat.cast_one, div_one]
  have hrest : (∑ k ∈ Finset.Ico 2 (N + 1), (1 : ℝ) / k) ≤
      ∑ k ∈ Finset.Ico 2 (N + 1), (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun t : ℝ ↦ t⁻¹) hlt
      (fun t ht ↦
        (Real.differentiableAt_log (hkm1_pos.trans_le ht.1).ne').continuousAt.continuousWithinAt)
      (fun t ht ↦ Real.hasDerivAt_log (hkm1_pos.trans ht.1).ne')
    have hsub1 : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    rw [hsub1, div_one] at hslope; rw [← hslope, one_div]
    exact inv_anti₀ (hkm1_pos.trans hc.1) hc.2.le
  have htele := Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log ((k - 1 : ℕ) : ℝ)) (by omega : 2 ≤ N + 1)
  have hneg : (∑ k ∈ Finset.Ico 2 (N + 1), (Real.log k - Real.log ((k - 1 : ℕ) : ℝ))) =
      Real.log (N : ℝ) - Real.log ((2 - 1 : ℕ) : ℝ) := by
    have : (∑ k ∈ Finset.Ico 2 (N + 1), (Real.log k - Real.log ((k - 1 : ℕ) : ℝ))) =
        ∑ k ∈ Finset.Ico 2 (N + 1),
          (Real.log ((k + 1 - 1 : ℕ) : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 2
    rw [this, htele]; congr 2
  simp only [show 2 - 1 = 1 by norm_num, Nat.cast_one, Real.log_one, sub_zero] at hneg
  linarith [Real.log_le_log (Nat.cast_pos.mpr hN1) (Nat.floor_le (by linarith : 0 ≤ x))]

private lemma sum_Ico_two_inv_mul_log_le {x : ℝ} (hx : 2 ≤ x) :
    (∑ n ∈ Finset.Ico 2 ⌊x⌋₊, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log n)) ≤
      Real.log (Real.log x + 2) + 2 := by
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hN3 : N ≤ 3
  · have hsub : Finset.Ico 2 N ⊆ {2} := fun n hn ↦ by
      simp only [Finset.mem_Ico, Finset.mem_singleton] at hn ⊢; omega
    calc (∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log n))
        ≤ ∑ n ∈ ({2} : Finset ℕ), (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
            div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))
      _ = 1 / (3 * Real.log 2) := by norm_num
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith [half_le_log_two]
      _ ≤ Real.log (Real.log x + 2) + 2 := by
          linarith [Real.log_nonneg (by linarith [Real.log_nonneg (by linarith : 1 ≤ x)] :
            1 ≤ Real.log x + 2)]
  · push Not at hN3
    have hset : Finset.Ico 2 N = insert 2 (Finset.Ico 3 N) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp)]
    have hrest : (∑ n ∈ Finset.Ico 3 N, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log n)) ≤
        ∑ n ∈ Finset.Ico 3 N,
          (Real.log (Real.log n) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn3 : 3 ≤ n := (Finset.mem_Ico.mp hn).1
      have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
      have hsub_ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
      have hderiv : ∀ t ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
          HasDerivAt (fun s : ℝ ↦ Real.log (Real.log s)) (t * Real.log t)⁻¹ t := fun t ht ↦ by
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
        have hcomp := (Real.hasDerivAt_log hlogt).comp t (Real.hasDerivAt_log ht0)
        have heq : (Real.log t)⁻¹ * t⁻¹ = (t * Real.log t)⁻¹ := by field_simp [ht0, hlogt]
        exact heq ▸ hcomp
      have hcont : ContinuousOn (fun s : ℝ ↦ Real.log (Real.log s))
          (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := fun t ht ↦ by
        have ht1 : 1 < t := by linarith [ht.1]
        have ht0 : t ≠ 0 := by linarith
        have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
        exact ((Real.differentiableAt_log hlogt).continuousAt.comp
          (Real.differentiableAt_log ht0).continuousAt).continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.log (Real.log s))
        (fun t : ℝ ↦ (t * Real.log t)⁻¹) hlt hcont hderiv
      have hc1 : 1 < c := by linarith [hc.1]
      have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      rw [hsub1, div_one] at hslope; rw [← hslope, one_div]
      exact inv_anti₀ (mul_pos (by linarith) (Real.log_pos hc1))
        (mul_le_mul (hc.2.le.trans (by exact_mod_cast Nat.le_succ n))
          (Real.log_le_log (by linarith) hc.2.le)
          (Real.log_pos hc1).le (by positivity))
    have htele := Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (Real.log ((k - 1 : ℕ) : ℝ)))
      (by omega : 3 ≤ N)
    have hneg : (∑ n ∈ Finset.Ico 3 N,
        (Real.log (Real.log n) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)))) =
        Real.log (Real.log ((N - 1 : ℕ) : ℝ)) - Real.log (Real.log 2) := by
      have : (∑ n ∈ Finset.Ico 3 N,
          (Real.log (Real.log n) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)))) =
          ∑ n ∈ Finset.Ico 3 N,
            (Real.log (Real.log ((n + 1 - 1 : ℕ) : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))) :=
        Finset.sum_congr rfl fun n _ ↦ by congr 3
      rw [this, htele]; norm_num
    have h1 : (1 : ℝ) / (((2 + 1 : ℕ) : ℝ) * Real.log 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith [half_le_log_two]
    have h2 : -Real.log (Real.log 2) ≤ 1 := by
      have hlog_inv : Real.log ((Real.log 2)⁻¹) = -Real.log (Real.log 2) := Real.log_inv _
      have hinv_le : (Real.log 2)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hlog2_pos zero_lt_two]; linarith [half_le_log_two]
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hlog2_pos)]
    have h3 : Real.log (Real.log ((N - 1 : ℕ) : ℝ)) ≤ Real.log (Real.log x + 2) := by
      have hNm1_ge3 : (3 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ N - 1)
      refine Real.log_le_log (Real.log_pos (by linarith)) ?_
      have hNm1_le_x : ((N - 1 : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr (Nat.sub_le N 1)).trans hN_le
      linarith [Real.log_le_log (by linarith : (0 : ℝ) < ((N - 1 : ℕ) : ℝ)) hNm1_le_x]
    linarith

private lemma exists_bound_selberg_diff_sum :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 1 ≤ k →
      |(∑ j ∈ Finset.Ioc 0 k, (ArithmeticFunction.selbergLambdaTwo j - 2 * Real.log j))| ≤
        A * (k : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hbound⟩ := selberg_asymptotic_formula.exists_pos
  have hbound_ev := hbound.bound; rw [eventually_atTop] at hbound_ev; obtain ⟨X₀, hX₀⟩ := hbound_ev
  obtain ⟨C₂, hC₂_pos, hlog_bd⟩ := ArithmeticFunction.sum_Ioc_log_sub_isBigO.exists_pos
  have hlog_ev := hlog_bd.bound; rw [eventually_atTop] at hlog_ev; obtain ⟨X₁, hX₁⟩ := hlog_ev
  let K : ℕ := ⌊max 2 (max X₀ X₁)⌋₊ + 1
  let A₀ : ℝ := ∑ j ∈ Finset.Ioc 0 K, |ArithmeticFunction.selbergLambdaTwo j - 2 * Real.log j|
  have hA₀_nn : 0 ≤ A₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C₁ + 2 * C₂ + 2 + A₀ + 1, by positivity, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_cases hkK : k ≤ K
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hA₀_le : A₀ ≤ A₀ * (k : ℝ) := le_mul_of_one_le_right hA₀_nn hk1
    calc |∑ j ∈ Finset.Ioc 0 k, (ArithmeticFunction.selbergLambdaTwo j - 2 * Real.log j)|
        ≤ A₀ := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hkK)
            fun _ _ _ ↦ abs_nonneg _)
      _ ≤ A₀ * (k : ℝ) := hA₀_le
      _ ≤ (C₁ + 2 * C₂ + 2 + A₀ + 1) * (k : ℝ) := by
          gcongr; linarith
  · push Not at hkK
    have hk_ge_max : max 2 (max X₀ X₁) ≤ (k : ℝ) := by
      have h1 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkK.le
      have h2 := Nat.lt_floor_add_one (max 2 (max X₀ X₁))
      dsimp [K] at h1; push_cast at h1; linarith
    have hflk : ⌊(k : ℝ)⌋₊ = k := Nat.floor_natCast k
    have hs1 := hX₀ (k : ℝ) (((le_max_left _ _).trans (le_max_right _ _)).trans hk_ge_max)
    rw [hflk, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk_pos] at hs1
    have hs2 := hX₁ (k : ℝ) (((le_max_right _ _).trans (le_max_right _ _)).trans hk_ge_max)
    rw [hflk, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hk))] at hs2
    have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) := by linarith [Real.log_le_sub_one_of_pos hk_pos]
    have hsplit : (∑ j ∈ Finset.Ioc 0 k, (ArithmeticFunction.selbergLambdaTwo j - 2 * Real.log j)) =
        ((∑ j ∈ Finset.Ioc 0 k, ArithmeticFunction.selbergLambdaTwo j) - 2 * (k : ℝ) * Real.log k) -
          2 * ((∑ j ∈ Finset.Ioc 0 k, Real.log j) - ((k : ℝ) * Real.log k - (k : ℝ))) +
          2 * (k : ℝ) := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hsplit]
    have htri1 := abs_add_le
      (((∑ j ∈ Finset.Ioc 0 k, ArithmeticFunction.selbergLambdaTwo j) - 2 * (k : ℝ) * Real.log k) -
        2 * ((∑ j ∈ Finset.Ioc 0 k, Real.log j) - ((k : ℝ) * Real.log k - (k : ℝ))))
      (2 * (k : ℝ))
    have htri2 := abs_sub
      ((∑ j ∈ Finset.Ioc 0 k, ArithmeticFunction.selbergLambdaTwo j) - 2 * (k : ℝ) * Real.log k)
      (2 * ((∑ j ∈ Finset.Ioc 0 k, Real.log j) - ((k : ℝ) * Real.log k - (k : ℝ))))
    rw [abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hk_pos)] at htri1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
    rw [show (C₁ + 2 * C₂ + 2 + A₀ + 1) * (k : ℝ) =
      C₁ * k + 2 * C₂ * k + 2 * k + A₀ * k + k by ring]
    nlinarith [mul_nonneg hA₀_nn hk_pos.le]

private lemma exists_bound_vonMangoldt_theta_diff_sum :
    ∃ A : ℝ, 0 < A ∧
      |(ArithmeticFunction.vonMangoldt 1 + ArithmeticFunction.selbergTheta 1 - 2)| ≤ A ∧
      ∀ k : ℕ, 2 ≤ k →
        |(∑ j ∈ Finset.Ioc 0 k,
          (ArithmeticFunction.vonMangoldt j + ArithmeticFunction.selbergTheta j - 2))| ≤
          A * (k : ℝ) / Real.log k := by
  obtain ⟨C₁, _, hbound⟩ := selberg_vonMangoldt_add_theta_asymptotic.exists_pos
  have hbound_ev := hbound.bound; rw [eventually_atTop] at hbound_ev; obtain ⟨X₀, hX₀⟩ := hbound_ev
  let K : ℕ := ⌊max 2 X₀⌋₊ + 1
  let A₀ : ℝ := ∑ j ∈ Finset.Ioc 0 K,
    2 * |ArithmeticFunction.vonMangoldt j + ArithmeticFunction.selbergTheta j - 2| * Real.log j
  let B₁ : ℝ := |ArithmeticFunction.vonMangoldt 1 + ArithmeticFunction.selbergTheta 1 - 2|
  have hA₀_nn : 0 ≤ A₀ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (Real.log_natCast_nonneg j)
  have hB₁_nn : 0 ≤ B₁ := abs_nonneg _
  refine ⟨C₁ + A₀ + B₁ + 1, by positivity, by linarith [show 0 ≤ C₁ + A₀ + 1 by positivity],
    fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  by_cases hkK : k ≤ K
  · have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) := by linarith [Real.log_le_sub_one_of_pos hk_pos]
    have hset : Finset.Ioc 0 k = insert 1 (Finset.Ioc 1 k) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have h1 : |(∑ j ∈ Finset.Ioc 0 k,
        (ArithmeticFunction.vonMangoldt j + ArithmeticFunction.selbergTheta j - 2))| ≤
        B₁ + A₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hset, Finset.sum_insert (by simp)]
      refine add_le_add le_rfl ((Finset.sum_le_sum fun j hj ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.Ioc_subset_Ioc_left (Nat.zero_le 1)).trans (Finset.Ioc_subset_Ioc_right hkK))
          fun j _ _ ↦ mul_nonneg (by positivity) (Real.log_natCast_nonneg j)))
      have hj2 : (2 : ℝ) ≤ j := by
        exact_mod_cast (by have := (Finset.mem_Ioc.mp hj).1; omega : 2 ≤ j)
      have hlogj := half_le_log_two.trans (Real.log_le_log (by norm_num) hj2)
      nlinarith [abs_nonneg
        (ArithmeticFunction.vonMangoldt j + ArithmeticFunction.selbergTheta j - 2)]
    rw [le_div_iff₀ hlogk_pos]; nlinarith
  · push Not at hkK
    have hk_ge_max : max 2 X₀ ≤ (k : ℝ) := by
      have h1 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkK.le
      have h2 := Nat.lt_floor_add_one (max 2 X₀)
      dsimp [K] at h1; push_cast at h1; linarith
    have hflk : ⌊(k : ℝ)⌋₊ = k := Nat.floor_natCast k
    have hs := hX₀ (k : ℝ) ((le_max_right 2 X₀).trans hk_ge_max)
    rw [hflk, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos hk_pos hlogk_pos), ← mul_div_assoc] at hs
    have hsplit : (∑ j ∈ Finset.Ioc 0 k,
        (ArithmeticFunction.vonMangoldt j + ArithmeticFunction.selbergTheta j - 2)) =
        (∑ j ∈ Finset.Ioc 0 k,
          (ArithmeticFunction.vonMangoldt j + ArithmeticFunction.selbergTheta j)) -
          2 * (k : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      ring
    rw [hsplit]
    have hnum : C₁ * (k : ℝ) ≤ (C₁ + A₀ + B₁ + 1) * (k : ℝ) := by nlinarith
    exact hs.trans (div_le_div_of_nonneg_right hnum hlogk_pos.le)

/-- Equation (15) of `arXiv:2302.12218v1`:
$|\mathcal{F}(x)|(\log x)^2 \le 2\sum_{n \le x} |\mathcal{F}(x/n)|\log n + C x \log x$. -/
theorem abs_mertensLogAvg_mul_log_sq_le_sum_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x →
      |mertensLogAvg x| * Real.log x ^ 2 ≤
        2 * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, |mertensLogAvg (x / n)| * Real.log n) +
          C * x * Real.log x := by
  obtain ⟨C₁, hC₁, h12⟩ := abs_mertensLogAvg_mul_log_sq_le_selbergLambdaTwo
  obtain ⟨A₁, hA₁_pos, hA₁⟩ := exists_bound_selberg_diff_sum
  refine ⟨C₁ + 8 * A₁, by positivity, fun {x} hx ↦ ?_⟩
  set N := ⌊x⌋₊
  let φ : ℕ → ℝ := fun n ↦ |mertensLogAvg (x / n)|
  have hx0 : 0 < x := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hN1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hvar : (∑ n ∈ Finset.Ioc 0 (N - 1), |φ (n + 1) - φ n| * (n : ℝ)) ≤
      2 * x * (Real.log x + 1) := by
    calc (∑ n ∈ Finset.Ioc 0 (N - 1), |φ (n + 1) - φ n| * (n : ℝ))
        ≤ ∑ n ∈ Finset.Ioc 0 N, x * ((1 : ℝ) / n) := by
          refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ioc_subset_Ioc_right (Nat.sub_le _ _)) fun _ _ _ ↦ by positivity)
          have hn_le_sub : n ≤ N - 1 := (Finset.mem_Ioc.mp hn).2
          have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
          have hnp1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          have hnp1_le_x : ((n + 1 : ℕ) : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Nat.add_le_of_le_sub hN1 hn_le_sub)).trans hN_le
          have hlip : |φ (n + 1) - φ n| ≤ x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ) := by
            dsimp only [φ]
            rw [abs_sub_comm]
            exact (abs_abs_sub_abs_le _ _).trans (abs_mertensLogAvg_sub_le
              ((one_le_div hnp1_pos).mpr hnp1_le_x)
              (div_le_div_of_nonneg_left hx0.le hnpos (by exact_mod_cast Nat.le_succ n)))
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          have hmul_le : (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ)) * (n : ℝ) ≤ x * ((1 : ℝ) / n) := by
            rw [hcast]
            have hident : (x / (n : ℝ) - x / ((n : ℝ) + 1)) * (n : ℝ) = x / ((n : ℝ) + 1) := by
              field_simp [hnpos.ne']; ring
            rw [hident, mul_one_div]
            exact div_le_div_of_nonneg_left hx0.le hnpos (by linarith)
          exact (mul_le_mul_of_nonneg_right hlip hnpos.le).trans hmul_le
      _ = x * ∑ n ∈ Finset.Ioc 0 N, (1 : ℝ) / n := by rw [← Finset.mul_sum]
      _ ≤ x * (Real.log x + 1) := by gcongr; exact sum_Ioc_inv_le_log_add_one (by linarith)
      _ ≤ 2 * x * (Real.log x + 1) := by
          have : 0 ≤ x * (Real.log x + 1) :=
            mul_nonneg hx0.le (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)])
          linarith
  let g₁ : ℕ → ℝ := fun n ↦ ArithmeticFunction.selbergLambdaTwo n - 2 * Real.log n
  have hbp1 := sum_Ioc_mul_by_parts φ g₁ hN1
  have hstep1 : (∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.selbergLambdaTwo n * φ n) ≤
      2 * (∑ n ∈ Finset.Ioc 0 N, φ n * Real.log n) + 8 * A₁ * x * Real.log x := by
    have hdiff_eq : (∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.selbergLambdaTwo n * φ n) -
        2 * (∑ n ∈ Finset.Ioc 0 N, φ n * Real.log n) = ∑ n ∈ Finset.Ioc 0 N, φ n * g₁ n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp [g₁]; ring
    have hbd_end : |φ N * ∑ j ∈ Finset.Ioc 0 N, g₁ j| ≤ A₁ * x := by
      rw [abs_mul, abs_of_nonneg (abs_nonneg _)]
      calc φ N * |∑ j ∈ Finset.Ioc 0 N, g₁ j|
          ≤ (x / N) * (A₁ * N) := mul_le_mul (abs_mertensLogAvg_le (by positivity))
            (hA₁ N hN1) (abs_nonneg _) (by positivity)
        _ = A₁ * x := by field_simp [hN_pos.ne']
    have hbd_tail : |∑ n ∈ Finset.Ioc 0 (N - 1), (φ (n + 1) - φ n) * ∑ j ∈ Finset.Ioc 0 n, g₁ j| ≤
        2 * A₁ * x * (Real.log x + 1) := by
      calc |∑ n ∈ Finset.Ioc 0 (N - 1), (φ (n + 1) - φ n) * ∑ j ∈ Finset.Ioc 0 n, g₁ j|
          ≤ A₁ * ∑ n ∈ Finset.Ioc 0 (N - 1), |φ (n + 1) - φ n| * (n : ℝ) := by
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
            rw [abs_mul]
            calc |φ (n + 1) - φ n| * |∑ j ∈ Finset.Ioc 0 n, g₁ j|
                ≤ |φ (n + 1) - φ n| * (A₁ * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hA₁ n (Finset.mem_Ioc.mp hn).1) (abs_nonneg _)
              _ = A₁ * (|φ (n + 1) - φ n| * (n : ℝ)) := by ring
        _ ≤ A₁ * (2 * x * (Real.log x + 1)) := by gcongr
        _ = 2 * A₁ * x * (Real.log x + 1) := by ring
    have hbd_all : |∑ n ∈ Finset.Ioc 0 N, φ n * g₁ n| ≤ 8 * A₁ * x * Real.log x := by
      rw [hbp1]
      have htri := abs_sub (φ N * ∑ j ∈ Finset.Ioc 0 N, g₁ j)
        (∑ n ∈ Finset.Ioc 0 (N - 1), (φ (n + 1) - φ n) * ∑ j ∈ Finset.Ioc 0 n, g₁ j)
      have hlogx_ge : (1 : ℝ) / 2 ≤ Real.log x :=
        half_le_log_two.trans (Real.log_le_log (by norm_num) hx)
      rw [show 8 * A₁ * x * Real.log x =
        6 * A₁ * x * Real.log x + 2 * A₁ * x * Real.log x by ring]
      nlinarith [mul_pos hA₁_pos hx0]
    rw [abs_le] at hbd_all; linarith
  have h12x : |mertensLogAvg x| * Real.log x ^ 2 ≤
      (∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.selbergLambdaTwo n * φ n) +
        C₁ * x * Real.log x := h12 hx
  have hdist : (C₁ + 8 * A₁) * x * Real.log x = C₁ * x * Real.log x + 8 * A₁ * x * Real.log x := by
    ring
  rw [hdist]
  linarith

/-! ### Lemma 1: Smoothing Inequality for $g(u)$ and $\mathcal{H}(x)$ -/

private lemma sum_Ioc_abs_mertensLogAvg_mul_log_le_integral {x : ℝ} (hx : 2 ≤ x) :
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, |mertensLogAvg (x / n)| * Real.log n) ≤
      (∫ t in (1 : ℝ)..x, |mertensLogAvg (x / t)| * Real.log t) + 2 * x * Real.log x := by
  set N := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hN1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hint_fn : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ |mertensLogAvg (x / t)| * Real.log t) volume a b := by
    intro a b ha1 hab
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (((continuous_mertensLogAvg.abs).continuousAt.comp
      (continuousAt_const.div continuousAt_id ht0)).mul
      ((Real.differentiableAt_log ht0).continuousAt)).continuousWithinAt
  have hsplit_sum : (∑ n ∈ Finset.Ioc 0 N, |mertensLogAvg (x / n)| * Real.log n) =
      (∑ n ∈ Finset.Ico 1 N, |mertensLogAvg (x / n)| * Real.log n) +
        |mertensLogAvg (x / N)| * Real.log N := by
    have hset : Finset.Ioc 0 N = insert N (Finset.Ico 1 N) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hlast : |mertensLogAvg (x / N)| * Real.log N ≤ x * Real.log x := by
    have hle_x : x / (N : ℝ) ≤ x := div_le_self hx0.le (by exact_mod_cast hN1)
    exact mul_le_mul ((abs_mertensLogAvg_le (by positivity)).trans hle_x)
      (Real.log_le_log hN_pos hN_le) (Real.log_natCast_nonneg N) hx0.le
  have hblock : ∀ n ∈ Finset.Ico 1 N,
      |mertensLogAvg (x / n)| * Real.log n ≤
        (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), |mertensLogAvg (x / t)| * Real.log t) +
          (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ)) * Real.log x := by
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨hn1, hnN⟩
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hnp1_le_x : ((n + 1 : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr hnN).trans hN_le
    have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    have hconst : (∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        |mertensLogAvg (x / n)| * Real.log n) =
        |mertensLogAvg (x / n)| * Real.log n := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
    have hint_n := hint_fn n ((n + 1 : ℕ) : ℝ) (by exact_mod_cast hn1) hle
    have hpt : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        |mertensLogAvg (x / n)| * Real.log n -
          |mertensLogAvg (x / t)| * Real.log t ≤
          (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ)) * Real.log x := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1t : 1 ≤ x / t := (one_le_div ht_pos).mpr (ht.2.trans hnp1_le_x)
      have htn : x / t ≤ x / (n : ℝ) := div_le_div_of_nonneg_left hx0.le hnpos ht.1
      have ha1 : |mertensLogAvg (x / n)| - |mertensLogAvg (x / t)| ≤
          x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ) := by
        have h3 : x / ((n + 1 : ℕ) : ℝ) ≤ x / t :=
          div_le_div_of_nonneg_left hx0.le ht_pos ht.2
        exact ((le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans
          (abs_mertensLogAvg_sub_le h1t htn))).trans (by linarith)
      have hdiff1 : (|mertensLogAvg (x / n)| - |mertensLogAvg (x / t)|) * Real.log n ≤
          (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ)) * Real.log x :=
        mul_le_mul ha1 (Real.log_le_log hnpos ((Nat.cast_le.mpr (by omega : n ≤ N)).trans hN_le))
          (Real.log_natCast_nonneg n)
          (sub_nonneg.mpr (div_le_div_of_nonneg_left hx0.le hnpos hle))
      have hdiff2 : |mertensLogAvg (x / t)| * (Real.log n - Real.log t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _)
          (sub_nonpos.mpr (Real.log_le_log hnpos ht.1))
      have hid : |mertensLogAvg (x / n)| * Real.log n -
          |mertensLogAvg (x / t)| * Real.log t =
          (|mertensLogAvg (x / n)| - |mertensLogAvg (x / t)|) * Real.log n +
            |mertensLogAvg (x / t)| * (Real.log n - Real.log t) := by ring
      linarith
    have hint_diff := intervalIntegral.integral_mono_on hle
      (intervalIntegrable_const.sub hint_n) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_n, hconst,
      intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul] at hint_diff
    linarith
  have h1N_eq : (∑ n ∈ Finset.Ico 1 N,
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), |mertensLogAvg (x / t)| * Real.log t) =
      ∫ t in (1 : ℝ)..(N : ℝ), |mertensLogAvg (x / t)| * Real.log t := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t ↦ |mertensLogAvg (x / t)| * Real.log t)
      (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (n := N - 1) fun k _ ↦
        hint_fn _ _ (by exact_mod_cast (by omega : 1 ≤ k + 1)) (by exact_mod_cast Nat.le_succ _)
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun n : ℕ ↦
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), |mertensLogAvg (x / t)| * Real.log t) 0 (N - 1) 1,
      zero_add, Nat.sub_add_cancel hN1, show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num] at hadj
    exact hadj
  have htele : (∑ n ∈ Finset.Ico 1 N, (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ))) ≤ x := by
    have h1 := Finset.sum_Ico_sub (fun k : ℕ ↦ x / (k : ℝ)) hN1
    have hneg : (∑ n ∈ Finset.Ico 1 N, (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ))) =
        x / (1 : ℕ) - x / (N : ℕ) := by
      have : (∑ n ∈ Finset.Ico 1 N, (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ))) =
          -(∑ n ∈ Finset.Ico 1 N, (x / ((n + 1 : ℕ) : ℝ) - x / (n : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (neg_sub _ _).symm
      linarith
    have : 0 ≤ x / (N : ℝ) := by positivity
    simp only [Nat.cast_one, div_one] at hneg; linarith
  have htail_int : 0 ≤ ∫ t in (N : ℝ)..x, |mertensLogAvg (x / t)| * Real.log t := by
    refine intervalIntegral.integral_nonneg hN_le fun t ht ↦ ?_
    exact mul_nonneg (abs_nonneg _)
      (Real.log_nonneg ((by exact_mod_cast hN1 : (1 : ℝ) ≤ N).trans ht.1))
  have hadj_all := intervalIntegral.integral_add_adjacent_intervals
    (hint_fn 1 N le_rfl (by exact_mod_cast hN1)) (hint_fn N x (by exact_mod_cast hN1) hN_le)
  have hsum_Ico := Finset.sum_le_sum hblock
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1N_eq] at hsum_Ico
  have hmul_tele : (∑ n ∈ Finset.Ico 1 N, (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ))) *
      Real.log x ≤ x * Real.log x :=
    mul_le_mul_of_nonneg_right htele (Real.log_nonneg (by linarith))
  linarith

private lemma two_mul_integral_abs_mertensLogAvg_mul_log_eq (S : ℝ) :
    2 * (∫ t in (1 : ℝ)..(Real.exp S),
      |mertensLogAvg (Real.exp S / t)| * Real.log t) =
      2 * Real.exp S * ∫ u in (0 : ℝ)..S, |logCoordMertensAvg u| * (S - u) := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp (S - u)
  let φ' : ℝ → ℝ := fun u ↦ -Real.exp (S - u)
  let f : ℝ → ℝ := fun t ↦ |mertensLogAvg (Real.exp S / t)| * Real.log t
  have hφ_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) S, HasDerivAt φ (φ' u) u := fun u _ ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ S - s) (0 - 1) u :=
      (hasDerivAt_const u S).sub (hasDerivAt_id u)
    rw [zero_sub] at hsub
    have hcomp := (Real.hasDerivAt_exp (S - u)).comp u hsub
    rw [mul_neg_one] at hcomp; exact hcomp
  have hf_cont : ContinuousOn f (φ '' Set.uIcc (0 : ℝ) S) := by
    refine ContinuousOn.mono ?_ (fun t ht ↦ ?_) (s := Set.Ioi (0 : ℝ))
    · refine ((continuous_mertensLogAvg.abs).continuousOn.comp
        (continuousOn_const.div continuousOn_id fun t ht ↦ (Set.mem_Ioi.mp ht).ne')
        (fun _ _ ↦ Set.mem_univ _)).mul ?_
      exact fun y hy ↦
        (Real.differentiableAt_log (Set.mem_Ioi.mp hy).ne').continuousAt.continuousWithinAt
    · rcases ht with ⟨u, _, rfl⟩; exact Real.exp_pos _
  have hsub1 := intervalIntegral.integral_comp_mul_deriv' hφ_deriv
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)).neg.continuousOn hf_cont
  have hφ0 : φ 0 = Real.exp S := by simp [φ]
  have hφS : φ S = 1 := by simp [φ]
  rw [hφ0, hφS, intervalIntegral.integral_symm 1 (Real.exp S)] at hsub1
  have hlhs1 : (∫ u in (0 : ℝ)..S, (f ∘ φ) u * φ' u) =
      (-Real.exp S) * ∫ u in (0 : ℝ)..S, |logCoordMertensAvg u| * (S - u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [Function.comp, f, φ, φ']
    have hexp_div : Real.exp S / Real.exp (S - u) = Real.exp u := by
      rw [← Real.exp_sub]; ring_nf
    rw [hexp_div, Real.log_exp, logCoordMertensAvg_apply, abs_mul,
      abs_of_pos (Real.exp_pos (-u)), sub_eq_add_neg, Real.exp_add]; ring
  rw [hlhs1] at hsub1
  dsimp [f] at hsub1
  linarith

/-- Smoothing inequality in logarithmic coordinates $g(u) = e^{-u}\mathcal{F}(e^u)$:
$|g(u)| \le \frac{2}{u^2}\int_0^u |g(w)|(u - w)\,dw + \frac{C}{u}$ for all $u > 0$. -/
theorem lemma1_logCoordMertensAvg_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℝ}, 0 < u →
      |logCoordMertensAvg u| ≤
        (2 / u ^ 2) * (∫ w in (0 : ℝ)..u, |logCoordMertensAvg w| * (u - w)) + C / u := by
  obtain ⟨C₁, hC₁, h15⟩ := abs_mertensLogAvg_mul_log_sq_le_sum_log
  let C : ℝ := C₁ + 4
  refine ⟨C, by positivity, fun {S} hS ↦ ?_⟩
  by_cases hS1 : S < 1
  · have hint_nn : 0 ≤ (2 / S ^ 2) * ∫ w in (0 : ℝ)..S, |logCoordMertensAvg w| * (S - w) := by
      refine mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg hS.le fun w hw ↦ ?_)
      exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hw.2)
    have h1 : |logCoordMertensAvg S| ≤ 1 := abs_logCoordMertensAvg_le_one S
    have h2 : 1 ≤ C / S := by rw [le_div_iff₀ hS]; dsimp [C]; nlinarith
    linarith
  · push Not at hS1
    set z := Real.exp S
    have hz2 : 2 ≤ z := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      exact (by linarith : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hS1)
    have hz_pos : 0 < z := Real.exp_pos S
    have hlogz : Real.log z = S := Real.log_exp S
    have h15z := h15 hz2
    have hsum_int := sum_Ioc_abs_mertensLogAvg_mul_log_le_integral hz2
    have hcov := two_mul_integral_abs_mertensLogAvg_mul_log_eq S
    have hcomb : |mertensLogAvg z| * S ^ 2 ≤
        2 * z * (∫ w in (0 : ℝ)..S, |logCoordMertensAvg w| * (S - w)) + C * z * S := by
      rw [hlogz] at h15z hsum_int
      dsimp [C]; linarith
    have hg_eq : |mertensLogAvg z| = z * |logCoordMertensAvg S| := by
      rw [logCoordMertensAvg_apply, abs_mul, abs_of_pos (Real.exp_pos (-S))]
      calc |mertensLogAvg z| = (z * Real.exp (-S)) * |mertensLogAvg z| := by
            dsimp [z]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = z * (Real.exp (-S) * |mertensLogAvg z|) := by ring
    rw [hg_eq] at hcomb
    have hzS_pos : 0 < z * S ^ 2 := mul_pos hz_pos (sq_pos_of_pos hS)
    have hlhs_div : (z * |logCoordMertensAvg S| * S ^ 2) / (z * S ^ 2) =
        |logCoordMertensAvg S| := by field_simp [hz_pos.ne', hS.ne']
    have hrhs_div : (2 * z * (∫ w in (0 : ℝ)..S, |logCoordMertensAvg w| * (S - w)) +
        C * z * S) / (z * S ^ 2) =
        (2 / S ^ 2) * (∫ w in (0 : ℝ)..S, |logCoordMertensAvg w| * (S - w)) + C / S := by
      rw [add_div]; congr 1
      · field_simp [hz_pos.ne', hS.ne']
      · field_simp [hz_pos.ne', hS.ne']
    rw [← hlhs_div, ← hrhs_div]
    exact div_le_div_of_nonneg_right hcomb hzS_pos.le

/-- Lemma 1 of `arXiv:2302.12218v1`: smoothing inequality for
$\mathcal{H}(x) = e^{-\sqrt{x}}\mathcal{F}(e^{\sqrt{x}})$. -/
theorem lemma1_scaledMertensLogAvg_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 0 < x →
      |scaledMertensLogAvg x| ≤
        (2 / x) * (∫ w in (0 : ℝ)..(Real.sqrt x),
          |logCoordMertensAvg w| * (Real.sqrt x - w)) + C / Real.sqrt x := by
  obtain ⟨C, hC, hbound⟩ := lemma1_logCoordMertensAvg_bound
  refine ⟨C, hC, fun {x} hx ↦ ?_⟩
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h1 := hbound (Real.sqrt_pos.mpr hx)
  rw [scaledMertensLogAvg_apply, ← logCoordMertensAvg_apply]
  rw [hsq] at h1
  exact h1

/-- The remainder term $C / \sqrt{x}$ in Lemma 1 tends to $0$ as $x \to +\infty$. -/
theorem lemma1_scaledMertensLogAvg_err_tendsto_zero (C : ℝ) :
    Tendsto (fun x : ℝ ↦ C / Real.sqrt x) atTop (nhds 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ C * x ^ (-(1 / 2 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hx.le, div_eq_mul_inv]; ring

/-- Change-of-variables Jacobian identity connecting Eq. (18) to Eq. (7) (`main.tex` lines
199–205): for $x \ge 0$,
$2 \int_1^{e^{\sqrt{x}}} |\mathcal{F}(e^{\sqrt{x}} / t)| \log(e^{\sqrt{x}} / t)\,dt =
e^{\sqrt{x}} \int_0^x |\mathcal{H}(y)|\,dy$. -/
theorem two_mul_integral_abs_mertensLogAvg_mul_log_div_eq {x : ℝ} (hx : 0 ≤ x) :
    2 * (∫ t in (1 : ℝ)..(Real.exp (Real.sqrt x)),
      |mertensLogAvg (Real.exp (Real.sqrt x) / t)| * Real.log (Real.exp (Real.sqrt x) / t)) =
      Real.exp (Real.sqrt x) * ∫ y in (0 : ℝ)..x, |scaledMertensLogAvg y| := by
  set S : ℝ := Real.sqrt x
  have hS : 0 ≤ S := Real.sqrt_nonneg x
  let φ : ℝ → ℝ := fun u ↦ Real.exp (S - u)
  let φ' : ℝ → ℝ := fun u ↦ -Real.exp (S - u)
  let f : ℝ → ℝ := fun t ↦ |mertensLogAvg (Real.exp S / t)| * Real.log (Real.exp S / t)
  have hφ_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) S, HasDerivAt φ (φ' u) u := fun u _ ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ S - s) (0 - 1) u :=
      (hasDerivAt_const u S).sub (hasDerivAt_id u)
    rw [zero_sub] at hsub
    have hcomp := (Real.hasDerivAt_exp (S - u)).comp u hsub
    rw [mul_neg_one] at hcomp
    exact hcomp
  have hf_cont : ContinuousOn f (φ '' Set.uIcc (0 : ℝ) S) := by
    refine ContinuousOn.mono ?_ (fun t ht ↦ ?_) (s := Set.Ioi (0 : ℝ))
    · refine (continuous_mertensLogAvg.abs.continuousOn.comp
        (continuousOn_const.div continuousOn_id fun t ht ↦ (Set.mem_Ioi.mp ht).ne')
        (fun _ _ ↦ Set.mem_univ _)).mul ?_
      intro t ht
      have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
      have hdiv0 : Real.exp S / t ≠ 0 := (div_pos (Real.exp_pos S) (Set.mem_Ioi.mp ht)).ne'
      exact ((Real.differentiableAt_log hdiv0).continuousAt.comp
        (continuousAt_const.div continuousAt_id ht0)).continuousWithinAt
    · rcases ht with ⟨u, _, rfl⟩
      exact Real.exp_pos _
  have hsub1 := intervalIntegral.integral_comp_mul_deriv' hφ_deriv
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)).neg.continuousOn hf_cont
  have hφ0 : φ 0 = Real.exp S := by simp [φ]
  have hφS : φ S = 1 := by simp [φ]
  rw [hφ0, hφS, intervalIntegral.integral_symm 1 (Real.exp S)] at hsub1
  have hlhs1 : (∫ u in (0 : ℝ)..S, (f ∘ φ) u * φ' u) =
      (-Real.exp S) * ∫ u in (0 : ℝ)..S, |logCoordMertensAvg u| * u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [Function.comp, f, φ, φ']
    have hexp_div : Real.exp S / Real.exp (S - u) = Real.exp u := by
      rw [← Real.exp_sub]
      ring_nf
    rw [hexp_div, Real.log_exp, logCoordMertensAvg_apply, abs_mul,
      abs_of_pos (Real.exp_pos (-u)), sub_eq_add_neg, Real.exp_add]
    ring
  rw [hlhs1] at hsub1
  have hstep1 : (∫ t in (1 : ℝ)..(Real.exp S), f t) =
      Real.exp S * ∫ u in (0 : ℝ)..S, |logCoordMertensAvg u| * u := by
    linarith
  let ψ : ℝ → ℝ := fun u ↦ u ^ 2
  let ψ' : ℝ → ℝ := fun u ↦ 2 * u
  have hψ_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) S, HasDerivAt ψ (ψ' u) u := fun u _ ↦ by
    simpa [ψ, ψ'] using (hasDerivAt_pow 2 u)
  have hψ'_cont : ContinuousOn ψ' (Set.uIcc (0 : ℝ) S) :=
    (continuous_const.mul continuous_id).continuousOn
  have hh_cont : ContinuousOn (fun y ↦ |scaledMertensLogAvg y|) (ψ '' Set.uIcc (0 : ℝ) S) :=
    continuous_scaledMertensLogAvg.abs.continuousOn
  have hsub2 := intervalIntegral.integral_comp_mul_deriv' hψ_deriv hψ'_cont hh_cont
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψS : ψ S = x := by simp [ψ, S, Real.sq_sqrt hx]
  rw [hψ0, hψS] at hsub2
  have hlhs2 : (∫ u in (0 : ℝ)..S, ((fun y ↦ |scaledMertensLogAvg y|) ∘ ψ) u * ψ' u) =
      2 * ∫ u in (0 : ℝ)..S, |logCoordMertensAvg u| * u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hS] at hu
    dsimp [Function.comp, ψ, ψ']
    rw [← logCoordMertensAvg_eq_scaledMertensLogAvg_sq hu.1]
    ring
  rw [hlhs2] at hsub2
  dsimp [f] at hstep1
  rw [hstep1, ← hsub2]
  ring

/-! ### Lemma 2: Zero-Interval Contraction Inequality -/

private lemma continuousOn_constant_sign_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hfa : f a = 0) (hfb : f b = 0)
    (hnz : ∀ t ∈ Set.Ioo a b, f t ≠ 0) :
    (∀ t ∈ Set.Icc a b, 0 ≤ f t) ∨ (∀ t ∈ Set.Icc a b, f t ≤ 0) := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨⟨t₁, ht₁, hlt₁⟩, ⟨t₂, ht₂, hgt₂⟩⟩
  have ht₁_oo : t₁ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne ht₁.1 (by rintro rfl; linarith),
     lt_of_le_of_ne ht₁.2 (by rintro rfl; linarith)⟩
  have ht₂_oo : t₂ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne ht₂.1 (by rintro rfl; linarith),
     lt_of_le_of_ne ht₂.2 (by rintro rfl; linarith)⟩
  rcases le_total t₁ t₂ with h12 | h21
  · obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc h12
      (hf_cont.mono (Set.Icc_subset_Icc ht₁.1 ht₂.2)) ⟨hlt₁.le, hgt₂.le⟩
    exact hnz t₀ ⟨ht₁_oo.1.trans_le ht₀.1, ht₀.2.trans_lt ht₂_oo.2⟩ hft₀
  · obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc' h21
      (hf_cont.mono (Set.Icc_subset_Icc ht₂.1 ht₁.2)) ⟨hlt₁.le, hgt₂.le⟩
    exact hnz t₀ ⟨ht₂_oo.1.trans_le ht₀.1, ht₀.2.trans_lt ht₁_oo.2⟩ hft₀

private lemma abs_integral_zeroInterval_contraction {f : ℝ → ℝ} {a b α η B L h : ℝ}
    (hab : a < b) (hα : 0 < α) (_hη : 0 ≤ η) (hB : 0 < B) (hL : 0 < L)
    (hh_lo : L < 2 * h)
    (hf_cont : Continuous f)
    (hfa : f a = 0) (hfb : f b = 0)
    (hnz : ∀ t ∈ Set.Ioo a b, f t ≠ 0)
    (hbnd : ∀ t ∈ Set.Icc a b, |f t| ≤ α + η)
    (hlip : ∀ t ∈ Set.Icc a b, |f t| ≤ L * (t - a))
    (hint_bd : |∫ t in a..b, f t| ≤ B) :
    let ε : ℝ := α / h
    let κ : ℝ := (2 * h - L) * α / (2 * B * h ^ 2)
    ∃ ξ ∈ Set.Ioo a b,
      (∫ t in a..b, |f t|) = |f ξ| * (b - a) ∧
      |f ξ| * (b - a) ≤ B ∧
      (ε ≤ b - a →
        (∫ t in a..b, |f t|) ≤
          α * (b - a) * (1 - κ * |f ξ|) + η * (b - a - ε)) := by
  intro ε κ
  have hh_pos : 0 < h := by linarith
  have hε_pos : 0 < ε := div_pos hα hh_pos
  have hκ_pos : 0 < κ := div_pos (mul_pos (sub_pos.mpr hh_lo) hα) (by positivity)
  have hint_abs_le : (∫ t in a..b, |f t|) ≤ B := by
    rcases continuousOn_constant_sign_Icc hab hf_cont.continuousOn hfa hfb hnz with hpos | hneg
    · have heq : (∫ t in a..b, |f t|) = ∫ t in a..b, f t :=
        intervalIntegral.integral_congr fun t ht ↦
          abs_of_nonneg (hpos t (Set.uIcc_of_le hab.le ▸ ht))
      exact heq ▸ (le_abs_self _).trans hint_bd
    · have heq : (∫ t in a..b, |f t|) = -(∫ t in a..b, f t) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t ht ↦
          abs_of_nonpos (hneg t (Set.uIcc_of_le hab.le ▸ ht))
      exact heq ▸ (neg_le_abs _).trans hint_bd
  let G : ℝ → ℝ := fun u ↦ ∫ t in a..u, |f t|
  have hG_deriv_all : ∀ u : ℝ, HasDerivAt G |f u| u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.abs.intervalIntegrable a u)
      (hf_cont.abs.stronglyMeasurableAtFilter MeasureTheory.volume (nhds u))
      hf_cont.abs.continuousAt
  have hG_cont : ContinuousOn G (Set.Icc a b) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hG_deriv_all u).continuousAt).continuousOn
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G (fun t ↦ |f t|) hab hG_cont
    (fun u _ ↦ hG_deriv_all u)
  have hGb_eq : (∫ t in a..b, |f t|) = |f ξ| * (b - a) := by
    have h1 := (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hslope.symm
    dsimp [G] at h1; rw [intervalIntegral.integral_same, sub_zero] at h1; exact h1
  refine ⟨ξ, hξ, hGb_eq, hGb_eq ▸ hint_abs_le, fun hε ↦ ?_⟩
  have haε_le_b : a + ε ≤ b := by linarith
  have hi1 : IntervalIntegrable (fun t ↦ |f t|) MeasureTheory.volume a (a + ε) :=
    hf_cont.abs.intervalIntegrable a (a + ε)
  have hi2 : IntervalIntegrable (fun t ↦ |f t|) MeasureTheory.volume (a + ε) b :=
    hf_cont.abs.intervalIntegrable (a + ε) b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hint1 : (∫ t in a..(a + ε), |f t|) ≤ 1 / 2 * L * ε ^ 2 := by
    have hlin_int : (∫ t in a..(a + ε), L * (t - a)) = 1 / 2 * L * ε ^ 2 := by
      have hd : ∀ t ∈ Set.uIcc a (a + ε),
          HasDerivAt (fun s : ℝ ↦ 1 / 2 * L * (s - a) ^ 2) (L * (t - a)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s - a) (1 - 0) t :=
          (hasDerivAt_id t).sub (hasDerivAt_const t a)
        rw [sub_zero] at h1
        have h2 := (h1.pow 2).const_mul (1 / 2 * L)
        have heq : 1 / 2 * L * (2 * (t - a) ^ 1 * 1) = L * (t - a) := by ring
        exact heq ▸ h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_id.sub continuous_const).const_mul L).intervalIntegrable a (a + ε))]
      simp
    calc (∫ t in a..(a + ε), |f t|)
        ≤ ∫ t in a..(a + ε), L * (t - a) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hf_cont.abs.intervalIntegrable a (a + ε))
            (((continuous_id.sub continuous_const).const_mul L).intervalIntegrable a (a + ε))
            fun t ht ↦ hlip t ⟨ht.1, ht.2.trans haε_le_b⟩
      _ = 1 / 2 * L * ε ^ 2 := hlin_int
  have hint2 : (∫ t in (a + ε)..b, |f t|) ≤ (α + η) * (b - a - ε) := by
    calc (∫ t in (a + ε)..b, |f t|)
        ≤ ∫ _ in (a + ε)..b, (α + η) :=
          intervalIntegral.integral_mono_on haε_le_b
            (hf_cont.abs.intervalIntegrable (a + ε) b)
            intervalIntegrable_const fun t ht ↦ hbnd t ⟨by linarith [ht.1], ht.2⟩
      _ = (α + η) * (b - a - ε) := by rw [intervalIntegral.integral_const]; ring
  have hfξ_pos : 0 < |f ξ| * (b - a) := mul_pos (abs_pos.mpr (hnz ξ hξ)) (sub_pos.mpr hab)
  have hratio_le : (|f ξ| * (b - a)) / B ≤ 1 := (div_le_one hB).mpr (hGb_eq ▸ hint_abs_le)
  have hrem_nn : 0 ≤ (2 * h - L) * α ^ 2 / (2 * h ^ 2) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hh_lo.le) (sq_nonneg α)) (by positivity)
  have hrem_bound : α * (b - a) * (κ * |f ξ|) ≤ (2 * h - L) * α ^ 2 / (2 * h ^ 2) := by
    have heq : α * (b - a) * (κ * |f ξ|) =
        ((2 * h - L) * α ^ 2 / (2 * h ^ 2)) * ((|f ξ| * (b - a)) / B) := by
      dsimp [κ]; field_simp [hB.ne', hh_pos.ne']
    rw [heq]; nlinarith
  have halg : 1 / 2 * L * ε ^ 2 + (α + η) * (b - a - ε) =
      α * (b - a) - (2 * h - L) * α ^ 2 / (2 * h ^ 2) + η * (b - a - ε) := by
    dsimp [ε]; field_simp [hh_pos.ne']; ring
  linarith

/-- Lemma 2 of `arXiv:2302.12218v1` in logarithmic coordinates $g(u) = e^{-u}\mathcal{F}(e^u)$:
on any zero-free interval $(a, b) \subseteq [0, \infty)$ between consecutive zeros of $g$,
the average $|g(\xi)|$ provides a quantitative contraction factor $1 - \kappa |g(\xi)|$. -/
theorem lemma2_logCoordMertensAvg_zeroInterval {α : ℝ} (hα : 0 < α) :
    ∃ κ ε M₀ : ℝ, 0 < κ ∧ 0 < ε ∧ 0 < M₀ ∧
      ∀ {a b η : ℝ}, 0 ≤ a → a < b → 0 ≤ η →
        logCoordMertensAvg a = 0 → logCoordMertensAvg b = 0 →
        (∀ u ∈ Set.Ioo a b, logCoordMertensAvg u ≠ 0) →
        (∀ u ∈ Set.Icc a b, |logCoordMertensAvg u| ≤ α + η) →
        ∃ ξ ∈ Set.Ioo a b,
          (∫ u in a..b, |logCoordMertensAvg u|) = |logCoordMertensAvg ξ| * (b - a) ∧
          |logCoordMertensAvg ξ| * (b - a) ≤ M₀ ∧
          (ε ≤ b - a →
            (∫ u in a..b, |logCoordMertensAvg u|) ≤
              α * (b - a) * (1 - κ * |logCoordMertensAvg ξ|) + η * (b - a - ε)) := by
  obtain ⟨M₀, hM₀, hInt⟩ := exists_bound_abs_integral_logCoordMertensAvg
  let h : ℝ := max 2 (2 * α + 1)
  have hh_lo : 2 < 2 * h := by linarith [le_max_left (2 : ℝ) (2 * α + 1)]
  have hh_pos : 0 < h := by linarith
  refine ⟨(2 * h - 2) * α / (2 * M₀ * h ^ 2), α / h, M₀,
    div_pos (mul_pos (sub_pos.mpr hh_lo) hα) (by positivity), div_pos hα hh_pos, hM₀, ?_⟩
  intro a b η ha hab hη hga hgb hnz hbnd
  refine abs_integral_zeroInterval_contraction hab hα hη hM₀ zero_lt_two hh_lo
    continuous_logCoordMertensAvg hga hgb hnz hbnd (fun u hu ↦ ?_)
    (hInt a b ha (ha.trans hab.le))
  have h1 := abs_logCoordMertensAvg_sub_le ha (ha.trans hu.1)
  rw [hga, sub_zero, abs_of_nonneg (sub_nonneg.mpr hu.1)] at h1; exact h1

/-- Lemma 2 of `arXiv:2302.12218v1` in the rescaled variable
$\mathcal{H}(x) = e^{-\sqrt{x}}\mathcal{F}(e^{\sqrt{x}})$ on $[a, b] \subseteq [1, \infty)$. -/
theorem lemma2_scaledMertensLogAvg_zeroInterval {α : ℝ} (hα : 0 < α) :
    ∃ κ ε : ℝ, 0 < κ ∧ 0 < ε ∧
      ∀ {a b η : ℝ}, 1 ≤ a → a < b → 0 ≤ η →
        scaledMertensLogAvg a = 0 → scaledMertensLogAvg b = 0 →
        (∀ y ∈ Set.Ioo a b, scaledMertensLogAvg y ≠ 0) →
        (∀ y ∈ Set.Icc a b, |scaledMertensLogAvg y| ≤ α + η) →
        ∃ ξ ∈ Set.Ioo a b,
          (∫ y in a..b, |scaledMertensLogAvg y|) = |scaledMertensLogAvg ξ| * (b - a) ∧
          (ε ≤ b - a →
            (∫ y in a..b, |scaledMertensLogAvg y|) ≤
              α * (b - a) * (1 - (κ / Real.sqrt b) * |scaledMertensLogAvg ξ|) +
                η * (b - a - ε)) := by
  obtain ⟨M, hM, hInt⟩ := exists_bound_abs_integral_scaledMertensLogAvg_div_sqrt
  let h : ℝ := max 2 (2 * α + 1)
  have hh_lo : 2 < 2 * h := by linarith [le_max_left (2 : ℝ) (2 * α + 1)]
  have hh_pos : 0 < h := by linarith
  refine ⟨(2 * h - 2) * α / (2 * M * h ^ 2), α / h,
    div_pos (mul_pos (sub_pos.mpr hh_lo) hα) (by positivity), div_pos hα hh_pos, ?_⟩
  intro a b η ha hab hη hHa hHb hnz hbnd
  have hb_pos : 0 < b := by linarith
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hlip : ∀ y ∈ Set.Icc a b, |scaledMertensLogAvg y| ≤ 2 * (y - a) := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hdiff : scaledMertensLogAvg y =
        logCoordMertensAvg (Real.sqrt y) - logCoordMertensAvg (Real.sqrt a) := by
      rw [← scaledMertensLogAvg_eq_logCoordMertensAvg hy0,
        ← scaledMertensLogAvg_eq_logCoordMertensAvg (by linarith), hHa, sub_zero]
    rw [hdiff]
    have h1 := abs_logCoordMertensAvg_sub_le (Real.sqrt_nonneg a) (Real.sqrt_nonneg y)
    have hsq_le : Real.sqrt a ≤ Real.sqrt y := Real.sqrt_le_sqrt hy.1
    rw [abs_of_nonneg (sub_nonneg.mpr hsq_le)] at h1
    have hsqrt_diff : Real.sqrt y - Real.sqrt a ≤ y - a := by
      have hsa1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha
      have hsy1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr (ha.trans hy.1)
      have hsq_diff : Real.sqrt y ^ 2 - Real.sqrt a ^ 2 = y - a := by
        rw [Real.sq_sqrt hy0, Real.sq_sqrt (by linarith)]
      nlinarith
    linarith
  have hint_bd : |∫ y in a..b, scaledMertensLogAvg y| ≤ M * Real.sqrt b := by
    have hint_w : IntervalIntegrable (fun y ↦ scaledMertensLogAvg y / Real.sqrt y) volume a b := by
      refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hy
      exact (continuous_scaledMertensLogAvg.continuousWithinAt.div
        Real.continuous_sqrt.continuousWithinAt
        (Real.sqrt_pos.mpr (by linarith [hy.1])).ne')
    have habs_int : |∫ y in a..b, scaledMertensLogAvg y| ≤
        Real.sqrt b * |∫ y in a..b, scaledMertensLogAvg y / Real.sqrt y| := by
      rcases continuousOn_constant_sign_Icc hab continuous_scaledMertensLogAvg.continuousOn
          hHa hHb hnz with hpos | hneg
      · have h1 : (∫ y in a..b, scaledMertensLogAvg y) ≤
            Real.sqrt b * ∫ y in a..b, scaledMertensLogAvg y / Real.sqrt y := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hab.le
            (continuous_scaledMertensLogAvg.intervalIntegrable a b) (hint_w.const_mul _)
            fun y hy ↦ ?_
          have hsy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith [hy.1])
          rw [mul_div_assoc', le_div_iff₀ hsy_pos]
          nlinarith [hpos y hy, Real.sqrt_le_sqrt hy.2]
        rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab.le hpos)]
        exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hsb_pos.le)
      · have h1 : -(∫ y in a..b, scaledMertensLogAvg y) ≤
            Real.sqrt b * (-(∫ y in a..b, scaledMertensLogAvg y / Real.sqrt y)) := by
          rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg,
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hab.le
            (continuous_scaledMertensLogAvg.neg.intervalIntegrable a b) (hint_w.neg.const_mul _)
            fun y hy ↦ ?_
          have hsy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith [hy.1])
          have hneg_y : 0 ≤ -scaledMertensLogAvg y := neg_nonneg.mpr (hneg y hy)
          have heq : Real.sqrt b * -(scaledMertensLogAvg y / Real.sqrt y) =
              (-scaledMertensLogAvg y) * Real.sqrt b / Real.sqrt y := by ring
          rw [heq, le_div_iff₀ hsy_pos]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy.2) hneg_y
        have h2 : 0 ≤ -(∫ y in a..b, scaledMertensLogAvg y) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_nonneg hab.le fun y hy ↦ neg_nonneg.mpr (hneg y hy)
        rw [abs_of_nonpos (by linarith)]
        exact h1.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) hsb_pos.le)
    calc |∫ y in a..b, scaledMertensLogAvg y|
        ≤ Real.sqrt b * |∫ y in a..b, scaledMertensLogAvg y / Real.sqrt y| := habs_int
      _ ≤ Real.sqrt b * M :=
          mul_le_mul_of_nonneg_left (hInt a b (by linarith) hb_pos.le) hsb_pos.le
      _ = M * Real.sqrt b := by ring
  obtain ⟨ξ, hξ, heq, _, hcontr⟩ := abs_integral_zeroInterval_contraction hab hα hη
    (mul_pos hM hsb_pos) zero_lt_two hh_lo continuous_scaledMertensLogAvg
    hHa hHb hnz hbnd hlip hint_bd
  refine ⟨ξ, hξ, heq, fun hε ↦ ?_⟩
  have hκ_eq : (2 * h - 2) * α / (2 * (M * Real.sqrt b) * h ^ 2) =
      ((2 * h - 2) * α / (2 * M * h ^ 2)) / Real.sqrt b := by
    field_simp [hM.ne', hsb_pos.ne', hh_pos.ne']
  have h1 := hcontr hε
  rw [hκ_eq] at h1; exact h1

end Papers.arxiv_2302_12218
