module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Bethan Turner, "Integrable
   scattering theory with higher derivative Hamiltonians", arXiv:2307.15210 (v1),
   https://arxiv.org/abs/2307.15210v1, DOI: https://doi.org/10.1140/epjp/s13360-023-04726-3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_15210.HigherChargeScattering

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Higher-Charge $A_2$ and $A_6$ Calogero–Moser Scattering Benchmarks

Formalization of Section 5 scattering phase shifts (`Calogero.tex:383–506`) of
`arXiv:2307.15210v1` under standard Lean axioms: universal even/odd higher-charge phase-shift
invariance and certified `Real.log` enclosures for the $A_2$-CM and $A_6$-CM tables (incorporating
repaired swapped $A_2$-CM $Q_3$ shifts at `Calogero.tex:405–406` and repaired $A_6$-CM table
entries $\Delta_{23}, \Delta_{56}$ at `Calogero.tex:478–482`).
-/

public section

namespace Papers.arxiv_2307_15210

open Filter


/-- Universal even higher-charge phase-shift invariance (`Calogero.tex:465–486`). -/
theorem overallPhaseShift_even_eq_two {N : ℕ} (k : ℕ) (Δ : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (i : Fin N) :
    overallPhaseShift (2 * k + 2) Δ p i = overallPhaseShift 2 Δ p i := by
  have hm : StrictMono (fun x : ℝ ↦ x ^ (2 * k + 1)) :=
    (Nat.odd_iff.mpr (by omega) : Odd (2 * k + 1)).strictMono_pow
  simp only [overallPhaseShift_def, show 2 * k + 2 - 1 = 2 * k + 1 by omega,
    show (2 : ℕ) - 1 = 1 by rfl, pow_one]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [gt_iff_lt, hm.lt_iff_lt]
/-- Universal odd higher-charge phase-shift invariance (`Calogero.tex:468–505`). -/
theorem overallPhaseShift_odd_eq_three {N : ℕ} (k : ℕ) (Δ : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (i : Fin N) :
    overallPhaseShift (2 * k + 3) Δ p i = overallPhaseShift 3 Δ p i := by
  have hi : ∀ a b : ℝ, a ^ (2 * k + 2) < b ^ (2 * k + 2) ↔ a ^ 2 < b ^ 2 := fun a b ↦ by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, pow_mul]
    exact pow_lt_pow_iff_left₀ (sq_nonneg a) (sq_nonneg b) (Nat.succ_ne_zero k)
  simp only [overallPhaseShift_def, show 2 * k + 3 - 1 = 2 * k + 2 by omega, Nat.reduceSub]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [gt_iff_lt, hi]
private noncomputable def expPoly6 (y : ℝ) : ℝ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120
private lemma expPoly6_eq_sum (y : ℝ) :
    expPoly6 y = ∑ m ∈ Finset.range 6, y ^ m / (m.factorial : ℝ) := by
  simp only [expPoly6, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]
private lemma twoParticleShiftCM_mem_Ioo {g pᵢ pⱼ a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hb0 : 0 ≤ b)
    (hlo : (expPoly6 (a / 2) + 7 * (a / 2) ^ 6 / 4320) ^ 4 < 1 + 4 * g / (pᵢ - pⱼ) ^ 2)
    (hhi : 1 + 4 * g / (pᵢ - pⱼ) ^ 2 < expPoly6 (b / 2) ^ 4) :
    twoParticleShiftCM g pᵢ pⱼ ∈ Set.Ioo a b := by
  have hx4 : ∀ x : ℝ, Real.exp (2 * x) = Real.exp (x / 2) ^ 4 := fun x ↦ by
    rw [show 2 * x = (x / 2 + x / 2) + (x / 2 + x / 2) by ring]; simp only [Real.exp_add]; ring
  have hlo_ub : Real.exp (2 * a) ≤ (expPoly6 (a / 2) + 7 * (a / 2) ^ 6 / 4320) ^ 4 := by
    rw [hx4]; refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ 4
    have hb := Real.exp_bound' (by positivity : 0 ≤ a / 2) (by linarith) (n := 6) (by decide)
    rw [← expPoly6_eq_sum] at hb; convert hb using 1; norm_num [Nat.factorial]; ring
  have hhi_lb : expPoly6 (b / 2) ^ 4 ≤ Real.exp (2 * b) := by
    rw [hx4, expPoly6_eq_sum]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Real.sum_le_exp_of_nonneg (by positivity) 6) 4
  have hrpos : 0 < 1 + 4 * g / (pᵢ - pⱼ) ^ 2 :=
    lt_trans (pow_pos (by dsimp [expPoly6]; positivity) 4) hlo
  rw [twoParticleShiftCM_def]
  exact ⟨by linarith [(Real.lt_log_iff_exp_lt hrpos).mpr (hlo_ub.trans_lt hlo)],
    by linarith [(Real.log_lt_iff_lt_exp hrpos).mpr (hhi.trans_le hhi_lb)]⟩
private lemma overallPhaseShift_eq_signed_of_mono {N : ℕ} (m : ℕ) (Δ : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (hm : ∀ i j : Fin N, i < j → p i ^ (m - 1) < p j ^ (m - 1)) (i : Fin N) :
    overallPhaseShift m Δ p i = ∑ j ∈ Finset.univ.erase i, (if j < i then Δ i j else -Δ i j) := by
  rw [overallPhaseShift_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [gt_iff_lt, lt_irrefl, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
  · simp only [h, hm j i h, ↓reduceIte, one_mul]
  · simp only [not_lt_of_gt h, not_lt_of_gt (hm i j h), hm i j h, ↓reduceIte]; ring
private lemma sum_erase_mem_Ioo {N : ℕ} {i j₀ : Fin N} (hj₀ : j₀ ≠ i) (f lo hi : Fin N → ℝ)
    (hf : ∀ j ∈ Finset.univ.erase i, f j ∈ Set.Ioo (lo j) (hi j)) : ∑ j ∈ Finset.univ.erase i, f j ∈
      Set.Ioo (∑ j ∈ Finset.univ.erase i, lo j) (∑ j ∈ Finset.univ.erase i, hi j) :=
  let hne : (Finset.univ.erase i).Nonempty := ⟨j₀, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩⟩
  ⟨Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ (hf j hj).1,
    Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ (hf j hj).2⟩
/-- Benchmark momenta `p⁻` for $A_2$-CM $Q_2$ scattering (`Calogero.tex:326, 389`). -/
noncomputable def a2SampleP : Fin 3 → ℝ
  | 0 => -124871 / 100000 | 1 => 15298 / 100000 | 2 => 109573 / 100000
theorem a2SampleP_def (i : Fin 3) : a2SampleP i = match i with
    | 0 => -124871 / 100000 | 1 => 15298 / 100000 | 2 => 109573 / 100000 := by fin_cases i <;> rfl
/-- Benchmark momenta `p⁻` for $A_2$-CM $Q_3$ scattering (`Calogero.tex:326, 404–408`). -/
noncomputable def a2SamplePQ3 : Fin 3 → ℝ
  | 0 => 15298 / 100000 | 1 => 109573 / 100000 | 2 => -124871 / 100000
theorem a2SamplePQ3_def (i : Fin 3) : a2SamplePQ3 i = match i with
    | 0 => 15298 / 100000 | 1 => 109573 / 100000 | 2 => -124871 / 100000 := by fin_cases i <;> rfl
/-- Coupling constant `g = 1 / 4` for the $A_2$-CM scattering example (`Calogero.tex:389`). -/
noncomputable def a2SampleG : ℝ := 1 / 4
theorem a2SampleG_def : a2SampleG = 1 / 4 := by rfl
/-- Exact overall phase-shift formulas for the $A_2$-CM $Q_2$ benchmark (`Calogero.tex:385–387`). -/
theorem a2CM_q2_sample_shifts_formula (Δ : Fin 3 → Fin 3 → ℝ) :
    overallPhaseShift 2 Δ a2SampleP 0 = -Δ 0 1 - Δ 0 2 ∧
      overallPhaseShift 2 Δ a2SampleP 1 = Δ 1 0 - Δ 1 2 ∧
      overallPhaseShift 2 Δ a2SampleP 2 = Δ 2 0 + Δ 2 1 := by
  simp only [overallPhaseShift_def, Nat.reduceSub, pow_one, Fin.sum_univ_three, a2SampleP_def]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> ring
/-- Exact overall phase-shift formulas for the $A_2$-CM $Q_3$ benchmark (`Calogero.tex:404–406`). -/
theorem a2CM_q3_sample_shifts_formula (Δ : Fin 3 → Fin 3 → ℝ) :
    overallPhaseShift 3 Δ a2SamplePQ3 0 = -Δ 0 1 - Δ 0 2 ∧
      overallPhaseShift 3 Δ a2SamplePQ3 1 = Δ 1 0 - Δ 1 2 ∧
      overallPhaseShift 3 Δ a2SamplePQ3 2 = Δ 2 0 + Δ 2 1 := by
  simp only [overallPhaseShift_def, Nat.reduceSub, Fin.sum_univ_three, a2SamplePQ3_def]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> ring
/-- Certified rational enclosures for $A_2$-CM two-particle shifts (`Calogero.tex:389`). -/
theorem a2CM_sample_twoParticleShifts_bounds :
    twoParticleShiftCM a2SampleG (a2SampleP 0) (a2SampleP 1) ∈
        Set.Ioo (20571 / 100000 : ℝ) (5143 / 25000) ∧
      twoParticleShiftCM a2SampleG (a2SampleP 0) (a2SampleP 2) ∈
        Set.Ioo (8357 / 100000 : ℝ) (4179 / 50000) ∧
      twoParticleShiftCM a2SampleG (a2SampleP 1) (a2SampleP 2) ∈
        Set.Ioo (37691 / 100000 : ℝ) (9423 / 25000) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ( refine twoParticleShiftCM_mem_Ioo (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
        (simp only [expPoly6, a2SampleG_def, a2SampleP_def]; norm_num))
/-- Certified overall shifts and zero total shift for $A_2$-CM $Q_2$ (`Calogero.tex:385–387`). -/
theorem a2CM_q2_sample_overall_bounds :
    let Δ : Fin 3 → Fin 3 → ℝ := fun i j ↦ twoParticleShiftCM a2SampleG (a2SampleP i) (a2SampleP j)
    overallPhaseShift 2 Δ a2SampleP 0 ∈ Set.Ioo (-2893 / 10000 : ℝ) (-28928 / 100000) ∧
      overallPhaseShift 2 Δ a2SampleP 1 ∈ Set.Ioo (-17121 / 100000 : ℝ) (-17119 / 100000) ∧
      overallPhaseShift 2 Δ a2SampleP 2 ∈ Set.Ioo (46048 / 100000 : ℝ) (46050 / 100000) ∧
      ∑ i : Fin 3, overallPhaseShift 2 Δ a2SampleP i = 0 := by
  dsimp only; obtain ⟨h01, h02, h12⟩ := a2CM_sample_twoParticleShifts_bounds
  obtain ⟨f0, f1, f2⟩ := a2CM_q2_sample_shifts_formula
    (fun i j ↦ twoParticleShiftCM a2SampleG (a2SampleP i) (a2SampleP j))
  rw [f0, f1, f2, twoParticleShiftCM_symm _ (a2SampleP 1), twoParticleShiftCM_symm _ (a2SampleP 2),
    twoParticleShiftCM_symm _ (a2SampleP 2)]
  exact ⟨⟨by linarith [h01.2, h02.2], by linarith [h01.1, h02.1]⟩,
    ⟨by linarith [h01.1, h12.2], by linarith [h01.2, h12.1]⟩,
    ⟨by linarith [h02.1, h12.1], by linarith [h02.2, h12.2]⟩,
    sum_overallPhaseShift_cm_eq_zero 2 a2SampleG a2SampleP⟩
/-- Certified overall phase shifts and zero total shift for $A_2$-CM $Q_3$ (`Calogero.tex:404–408`),
verifying repaired values `δ₂ ≈ 0.29334`, `δ₃ ≈ 0.28930`. -/
theorem a2CM_q3_sample_overall_bounds :
    let Δ : Fin 3 → Fin 3 → ℝ :=
      fun i j ↦ twoParticleShiftCM a2SampleG (a2SamplePQ3 i) (a2SamplePQ3 j)
    overallPhaseShift 3 Δ a2SamplePQ3 0 ∈ Set.Ioo (-58264 / 100000 : ℝ) (-58262 / 100000) ∧
      overallPhaseShift 3 Δ a2SamplePQ3 1 ∈ Set.Ioo (29333 / 100000 : ℝ) (29335 / 100000) ∧
      overallPhaseShift 3 Δ a2SamplePQ3 2 ∈ Set.Ioo (28928 / 100000 : ℝ) (28930 / 100000) ∧
      ∑ i : Fin 3, overallPhaseShift 3 Δ a2SamplePQ3 i = 0 := by
  dsimp only; obtain ⟨h01, h02, h12⟩ := a2CM_sample_twoParticleShifts_bounds
  obtain ⟨f0, f1, f2⟩ := a2CM_q3_sample_shifts_formula
    (fun i j ↦ twoParticleShiftCM a2SampleG (a2SamplePQ3 i) (a2SamplePQ3 j))
  have hp : a2SamplePQ3 0 = a2SampleP 1 ∧ a2SamplePQ3 1 = a2SampleP 2 ∧
      a2SamplePQ3 2 = a2SampleP 0 := by simp [a2SamplePQ3_def, a2SampleP_def]
  rw [f0, f1, f2, twoParticleShiftCM_symm _ (a2SamplePQ3 1),
    twoParticleShiftCM_symm _ (a2SamplePQ3 2), twoParticleShiftCM_symm _ (a2SamplePQ3 2),
    hp.1, hp.2.1, hp.2.2, twoParticleShiftCM_symm _ (a2SampleP 1) (a2SampleP 0),
    twoParticleShiftCM_symm _ (a2SampleP 2) (a2SampleP 0)]
  exact ⟨⟨by linarith [h12.2, h01.2], by linarith [h12.1, h01.1]⟩,
    ⟨by linarith [h12.1, h02.2], by linarith [h12.2, h02.1]⟩,
    ⟨by linarith [h01.1, h02.1], by linarith [h01.2, h02.2]⟩,
    sum_overallPhaseShift_cm_eq_zero 3 a2SampleG a2SamplePQ3⟩
/-- Benchmark asymptotic momenta `p⁻` for $A_6$-CM even-charge scattering (`Calogero.tex:473`). -/
noncomputable def a6SampleP : Fin 7 → ℝ
  | 0 => -1621/1000 | 1 => -722/1000 | 2 => -505/1000 | 3 => 305/1000 | 4 => 643/1000
  | 5 => 9/10 | 6 => 1
theorem a6SampleP_def (i : Fin 7) : a6SampleP i = match i with
    | 0 => -1621/1000 | 1 => -722/1000 | 2 => -505/1000 | 3 => 305/1000 | 4 => 643/1000
    | 5 => 9/10 | 6 => 1 := by fin_cases i <;> rfl
/-- Benchmark asymptotic momenta `p⁻` for $A_6$-CM odd-charge scattering (`Calogero.tex:470`). -/
noncomputable def a6SamplePOdd : Fin 7 → ℝ
  | 0 => 305/1000 | 1 => -505/1000 | 2 => 643/1000 | 3 => -722/1000 | 4 => 9/10
  | 5 => 1 | 6 => -1621/1000
theorem a6SamplePOdd_def (i : Fin 7) : a6SamplePOdd i = match i with
    | 0 => 305/1000 | 1 => -505/1000 | 2 => 643/1000 | 3 => -722/1000 | 4 => 9/10
    | 5 => 1 | 6 => -1621/1000 := by fin_cases i <;> rfl
/-- Coupling constant `g = 1 / 20` for $A_6$-CM scattering (`Calogero.tex:435`). -/
noncomputable def a6SampleG : ℝ := 1 / 20
theorem a6SampleG_def : a6SampleG = 1 / 20 := by rfl
private lemma a6SampleP_mono : ∀ i j : Fin 7, i < j → a6SampleP i ^ 1 < a6SampleP j ^ 1 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
    (simp only [a6SampleP_def, pow_one]; norm_num)
private lemma a6SamplePOdd_mono :
    ∀ i j : Fin 7, i < j → a6SamplePOdd i ^ 2 < a6SamplePOdd j ^ 2 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
    (simp only [a6SamplePOdd_def]; norm_num)
private lemma a6_shifts_explicit (m : ℕ) (Δ : Fin 7 → Fin 7 → ℝ) (p : Fin 7 → ℝ)
    (hm : ∀ i j : Fin 7, i < j → p i ^ (m - 1) < p j ^ (m - 1)) (i : Fin 7) :
    overallPhaseShift m Δ p i = match i with
      | 0 => -Δ 0 1 - Δ 0 2 - Δ 0 3 - Δ 0 4 - Δ 0 5 - Δ 0 6
      | 1 => Δ 1 0 - Δ 1 2 - Δ 1 3 - Δ 1 4 - Δ 1 5 - Δ 1 6
      | 2 => Δ 2 0 + Δ 2 1 - Δ 2 3 - Δ 2 4 - Δ 2 5 - Δ 2 6
      | 3 => Δ 3 0 + Δ 3 1 + Δ 3 2 - Δ 3 4 - Δ 3 5 - Δ 3 6
      | 4 => Δ 4 0 + Δ 4 1 + Δ 4 2 + Δ 4 3 - Δ 4 5 - Δ 4 6
      | 5 => Δ 5 0 + Δ 5 1 + Δ 5 2 + Δ 5 3 + Δ 5 4 - Δ 5 6
      | 6 => Δ 6 0 + Δ 6 1 + Δ 6 2 + Δ 6 3 + Δ 6 4 + Δ 6 5 := by
  rw [overallPhaseShift_eq_signed_of_mono m Δ p hm, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Fin.sum_univ_seven]; fin_cases i <;> simp <;> ring
/-- Even higher-charge invariance, explicit shift formulas (`Calogero.tex:488–494`), and zero
total shift for $A_6$-CM $Q_2, Q_4, Q_6$. -/
theorem a6CM_even_charges_invariant (Δ : Fin 7 → Fin 7 → ℝ) :
    (∀ k : ℕ, ∀ i : Fin 7,
        overallPhaseShift (2 * k + 2) Δ a6SampleP i = overallPhaseShift 2 Δ a6SampleP i) ∧
      (overallPhaseShift 2 Δ a6SampleP 0 = -Δ 0 1 - Δ 0 2 - Δ 0 3 - Δ 0 4 - Δ 0 5 - Δ 0 6) ∧
      (overallPhaseShift 2 Δ a6SampleP 1 = Δ 1 0 - Δ 1 2 - Δ 1 3 - Δ 1 4 - Δ 1 5 - Δ 1 6) ∧
      (overallPhaseShift 2 Δ a6SampleP 2 = Δ 2 0 + Δ 2 1 - Δ 2 3 - Δ 2 4 - Δ 2 5 - Δ 2 6) ∧
      (overallPhaseShift 2 Δ a6SampleP 3 = Δ 3 0 + Δ 3 1 + Δ 3 2 - Δ 3 4 - Δ 3 5 - Δ 3 6) ∧
      (overallPhaseShift 2 Δ a6SampleP 4 = Δ 4 0 + Δ 4 1 + Δ 4 2 + Δ 4 3 - Δ 4 5 - Δ 4 6) ∧
      (overallPhaseShift 2 Δ a6SampleP 5 = Δ 5 0 + Δ 5 1 + Δ 5 2 + Δ 5 3 + Δ 5 4 - Δ 5 6) ∧
      (overallPhaseShift 2 Δ a6SampleP 6 = Δ 6 0 + Δ 6 1 + Δ 6 2 + Δ 6 3 + Δ 6 4 + Δ 6 5) ∧
      (∀ m : ℕ, ∀ g : ℝ, ∑ i : Fin 7, overallPhaseShift m
        (fun i j ↦ twoParticleShiftCM g (a6SampleP i) (a6SampleP j)) a6SampleP i = 0) :=
  let h := a6_shifts_explicit 2 Δ a6SampleP a6SampleP_mono
  ⟨fun k i ↦ overallPhaseShift_even_eq_two k Δ a6SampleP i, h 0, h 1, h 2, h 3, h 4, h 5, h 6,
    fun m g ↦ sum_overallPhaseShift_cm_eq_zero m g a6SampleP⟩
/-- Odd higher-charge invariance, explicit shift formulas (`Calogero.tex:498–504`), and zero
total shift for $A_6$-CM $Q_3, Q_5, Q_7$. -/
theorem a6CM_odd_charges_invariant (Δ : Fin 7 → Fin 7 → ℝ) :
    (∀ k : ℕ, ∀ i : Fin 7,
        overallPhaseShift (2 * k + 3) Δ a6SamplePOdd i = overallPhaseShift 3 Δ a6SamplePOdd i) ∧
      (overallPhaseShift 3 Δ a6SamplePOdd 0 = -Δ 0 1 - Δ 0 2 - Δ 0 3 - Δ 0 4 - Δ 0 5 - Δ 0 6) ∧
      (overallPhaseShift 3 Δ a6SamplePOdd 1 = Δ 1 0 - Δ 1 2 - Δ 1 3 - Δ 1 4 - Δ 1 5 - Δ 1 6) ∧
      (overallPhaseShift 3 Δ a6SamplePOdd 2 = Δ 2 0 + Δ 2 1 - Δ 2 3 - Δ 2 4 - Δ 2 5 - Δ 2 6) ∧
      (overallPhaseShift 3 Δ a6SamplePOdd 3 = Δ 3 0 + Δ 3 1 + Δ 3 2 - Δ 3 4 - Δ 3 5 - Δ 3 6) ∧
      (overallPhaseShift 3 Δ a6SamplePOdd 4 = Δ 4 0 + Δ 4 1 + Δ 4 2 + Δ 4 3 - Δ 4 5 - Δ 4 6) ∧
      (overallPhaseShift 3 Δ a6SamplePOdd 5 = Δ 5 0 + Δ 5 1 + Δ 5 2 + Δ 5 3 + Δ 5 4 - Δ 5 6) ∧
      (overallPhaseShift 3 Δ a6SamplePOdd 6 = Δ 6 0 + Δ 6 1 + Δ 6 2 + Δ 6 3 + Δ 6 4 + Δ 6 5) ∧
      (∀ m : ℕ, ∀ g : ℝ, ∑ i : Fin 7, overallPhaseShift m
        (fun i j ↦ twoParticleShiftCM g (a6SamplePOdd i) (a6SamplePOdd j)) a6SamplePOdd i = 0) :=
  let h := a6_shifts_explicit 3 Δ a6SamplePOdd a6SamplePOdd_mono
  ⟨fun k i ↦ overallPhaseShift_odd_eq_three k Δ a6SamplePOdd i, h 0, h 1, h 2, h 3, h 4, h 5, h 6,
    fun m g ↦ sum_overallPhaseShift_cm_eq_zero m g a6SamplePOdd⟩
private def a6LoQ : Fin 7 → Fin 7 → ℚ
  | 0,1 => 11/50 | 0,2 => 37/250 | 0,3 => 13/250 | 0,4 => 19/500 | 0,5 => 3/100 | 0,6 => 7/250
  | 1,2 => 207/125 | 1,3 => 43/250 | 1,4 => 1/10 | 1,5 => 9/125 | 1,6 => 8/125 | 2,3 => 133/500
  | 2,4 => 7/50 | 2,5 => 12/125 | 2,6 => 21/250 | 3,4 => 101/100 | 3,5 => 223/500
  | 3,6 => 173/500 | 4,5 => 174/125 | 4,6 => 471/500 | 5,6 => 761/250 | _,_ => 0
private def a6HiQ : Fin 7 → Fin 7 → ℚ
  | 0,1 => 111/500 | 0,2 => 3/20 | 0,3 => 27/500 | 0,4 => 1/25 | 0,5 => 4/125 | 0,6 => 3/100
  | 1,2 => 829/500 | 1,3 => 87/500 | 1,4 => 51/500 | 1,5 => 37/500 | 1,6 => 33/500
  | 2,3 => 67/250 | 2,4 => 71/500 | 2,5 => 49/500 | 2,6 => 43/500 | 3,4 => 253/250
  | 3,5 => 56/125 | 3,6 => 87/250 | 4,5 => 697/500 | 4,6 => 118/125 | 5,6 => 1523/500 | _,_ => 0
/-- Lower rational enclosures (`2 * Δ_{ij}`) for the 21 upper-triangular $A_6$-CM shifts. -/
noncomputable def a6TableLo (i j : Fin 7) : ℝ := (a6LoQ i j : ℝ)
theorem a6TableLo_def (i j : Fin 7) : a6TableLo i j = match i, j with
    | 0, 1 => 11/50 | 0, 2 => 37/250 | 0, 3 => 13/250 | 0, 4 => 19/500 | 0, 5 => 3/100
    | 0, 6 => 7/250 | 1, 2 => 207/125 | 1, 3 => 43/250 | 1, 4 => 1/10 | 1, 5 => 9/125
    | 1, 6 => 8/125 | 2, 3 => 133/500 | 2, 4 => 7/50 | 2, 5 => 12/125 | 2, 6 => 21/250
    | 3, 4 => 101/100 | 3, 5 => 223/500 | 3, 6 => 173/500 | 4, 5 => 174/125 | 4, 6 => 471/500
    | 5, 6 => 761/250 | _, _ => 0 := by fin_cases i <;> fin_cases j <;> simp [a6TableLo, a6LoQ]
/-- Upper rational enclosures (`2 * Δ_{ij}`) for the 21 upper-triangular $A_6$-CM shifts. -/
noncomputable def a6TableHi (i j : Fin 7) : ℝ := (a6HiQ i j : ℝ)
theorem a6TableHi_def (i j : Fin 7) : a6TableHi i j = match i, j with
    | 0, 1 => 111/500 | 0, 2 => 3/20 | 0, 3 => 27/500 | 0, 4 => 1/25 | 0, 5 => 4/125
    | 0, 6 => 3/100 | 1, 2 => 829/500 | 1, 3 => 87/500 | 1, 4 => 51/500 | 1, 5 => 37/500
    | 1, 6 => 33/500 | 2, 3 => 67/250 | 2, 4 => 71/500 | 2, 5 => 49/500 | 2, 6 => 43/500
    | 3, 4 => 253/250 | 3, 5 => 56/125 | 3, 6 => 87/250 | 4, 5 => 697/500 | 4, 6 => 118/125
    | 5, 6 => 1523/500 | _, _ => 0 := by fin_cases i <;> fin_cases j <;> simp [a6TableHi, a6HiQ]
/-- Certified rational enclosures for all 21 upper-triangular entries `Δ_{ij}` (`Calogero.tex:475`),
including the repaired entries `(2,3)` (`≈ 0.8289` vs. printed `0.836`) and `(5,6)` (`≈ 0.6966`
vs. printed `0.698`) documented in `Papers/arxiv_2307_15210/README.md#formalization-notes`. -/
theorem a6CM_table_bounds : ∀ i j : Fin 7, i < j →
    twoParticleShiftCM a6SampleG (a6SampleP i) (a6SampleP j) ∈
      Set.Ioo (a6TableLo i j / 2) (a6TableHi i j / 2) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by dsimp; decide) |
    (simp only [a6TableLo_def, a6TableHi_def, a6SampleG_def, a6SampleP_def];
      refine twoParticleShiftCM_mem_Ioo (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
        (dsimp [expPoly6]; norm_num))
private noncomputable def a6EntryLo (i j : Fin 7) : ℝ :=
  if i < j then (a6LoQ i j : ℝ) else (a6LoQ j i : ℝ)
private noncomputable def a6EntryHi (i j : Fin 7) : ℝ :=
  if i < j then (a6HiQ i j : ℝ) else (a6HiQ j i : ℝ)
private def a6OddIdx : Fin 7 → Fin 7 | 0 => 3 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 5 | 5 => 6 | 6 => 0
private lemma a6_overall_mem_Ioo (σ : Fin 7 → Fin 7) (hσ : ∀ a b : Fin 7, a ≠ b → σ a ≠ σ b)
    (m : ℕ) (p : Fin 7 → ℝ) (hp : ∀ k, p k = a6SampleP (σ k))
    (hmono : ∀ i j : Fin 7, i < j → p i ^ (m - 1) < p j ^ (m - 1)) (i : Fin 7) (lo hi : ℝ)
    (hlo : lo ≤ ∑ j ∈ Finset.univ.erase i,
      if j < i then a6EntryLo (σ i) (σ j) / 2 else -(a6EntryHi (σ i) (σ j) / 2))
    (hhi : ∑ j ∈ Finset.univ.erase i,
      (if j < i then a6EntryHi (σ i) (σ j) / 2 else -(a6EntryLo (σ i) (σ j) / 2)) ≤ hi) :
    overallPhaseShift m (fun a b ↦ twoParticleShiftCM a6SampleG (p a) (p b)) p i ∈
      Set.Ioo lo hi := by
  rw [overallPhaseShift_eq_signed_of_mono m _ p hmono i]
  have hsum := sum_erase_mem_Ioo (by fin_cases i <;> decide : i + 1 ≠ i)
    (fun j ↦ if j < i then twoParticleShiftCM a6SampleG (p i) (p j)
      else -twoParticleShiftCM a6SampleG (p i) (p j))
    (fun j ↦ if j < i then a6EntryLo (σ i) (σ j) / 2 else -(a6EntryHi (σ i) (σ j) / 2))
    (fun j ↦ if j < i then a6EntryHi (σ i) (σ j) / 2 else -(a6EntryLo (σ i) (σ j) / 2))
    fun j hj ↦ by
      have hm : twoParticleShiftCM a6SampleG (a6SampleP (σ i)) (a6SampleP (σ j)) ∈
          Set.Ioo (a6EntryLo (σ i) (σ j) / 2) (a6EntryHi (σ i) (σ j) / 2) := by
        rcases lt_or_gt_of_ne (hσ i j (Finset.ne_of_mem_erase hj).symm) with h | h
        · simpa [a6EntryLo, a6EntryHi, h, a6TableLo, a6TableHi] using a6CM_table_bounds _ _ h
        · simpa [a6EntryLo, a6EntryHi, not_lt_of_gt h, a6TableLo, a6TableHi,
            twoParticleShiftCM_symm] using a6CM_table_bounds _ _ h
      rw [hp i, hp j]; by_cases hji : j < i <;> simp only [hji, ↓reduceIte]
      · exact hm
      · exact ⟨neg_lt_neg hm.2, neg_lt_neg hm.1⟩
  exact ⟨hlo.trans_lt hsum.1, hsum.2.trans_le hhi⟩
/-- Certified overall phase shifts and zero total shift for $A_6$-CM even charges $Q_2, Q_4, Q_6$
(`Calogero.tex:488–494`). -/
theorem a6CM_even_overall_bounds (k : ℕ) :
    let Δ : Fin 7 → Fin 7 → ℝ := fun i j ↦ twoParticleShiftCM a6SampleG (a6SampleP i) (a6SampleP j)
    let δ := overallPhaseShift (2 * k + 2) Δ a6SampleP
    δ 0 ∈ Set.Ioo (-264 / 1000 : ℝ) (-258 / 1000) ∧ δ 1 ∈ Set.Ioo (-927 / 1000 : ℝ) (-921 / 1000) ∧
      δ 2 ∈ Set.Ioo (605 / 1000 : ℝ) (611 / 1000) ∧ δ 3 ∈ Set.Ioo (-659 / 1000 : ℝ) (-653 / 1000) ∧
      δ 4 ∈ Set.Ioo (-525 / 1000 : ℝ) (-519 / 1000) ∧
      δ 5 ∈ Set.Ioo (-505 / 1000 : ℝ) (-499 / 1000) ∧
      δ 6 ∈ Set.Ioo (2254 / 1000 : ℝ) (2260 / 1000) ∧ ∑ i : Fin 7, δ i = 0 := by
  dsimp only; simp only [overallPhaseShift_even_eq_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, sum_overallPhaseShift_cm_eq_zero 2 a6SampleG a6SampleP⟩ <;>
    ( refine a6_overall_mem_Ioo (fun x ↦ x) (fun _ _ h ↦ h) 2 a6SampleP (fun _ ↦ rfl)
        a6SampleP_mono _ _ _ ?_ ?_ <;>
      ( rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_seven]
        simp only [a6EntryLo, a6EntryHi, Fin.lt_def]; norm_num [a6LoQ, a6HiQ]))
/-- Certified overall phase shifts and zero total shift for $A_6$-CM odd charges $Q_3, Q_5, Q_7$
(`Calogero.tex:498–505`). -/
theorem a6CM_odd_overall_bounds (k : ℕ) :
    let Δ : Fin 7 → Fin 7 → ℝ :=
      fun i j ↦ twoParticleShiftCM a6SampleG (a6SamplePOdd i) (a6SamplePOdd j)
    let δ := overallPhaseShift (2 * k + 3) Δ a6SamplePOdd
    δ 0 ∈ Set.Ioo (-1152 / 1000 : ℝ) (-1146 / 1000) ∧
      δ 1 ∈ Set.Ioo (-934 / 1000 : ℝ) (-928 / 1000) ∧
      δ 2 ∈ Set.Ioo (-665 / 1000 : ℝ) (-659 / 1000) ∧ δ 3 ∈ Set.Ioo (783 / 1000 : ℝ) (789 / 1000) ∧
      δ 4 ∈ Set.Ioo (-536 / 1000 : ℝ) (-530 / 1000) ∧
      δ 5 ∈ Set.Ioo (2225 / 1000 : ℝ) (2231 / 1000) ∧
      δ 6 ∈ Set.Ioo (258 / 1000 : ℝ) (264 / 1000) ∧ ∑ i : Fin 7, δ i = 0 := by
  dsimp only; simp only [overallPhaseShift_odd_eq_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
      sum_overallPhaseShift_cm_eq_zero 3 a6SampleG a6SamplePOdd⟩ <;>
    ( refine a6_overall_mem_Ioo a6OddIdx (by decide) 3 a6SamplePOdd
        (fun k ↦ by fin_cases k <;> rfl) a6SamplePOdd_mono _ _ _ ?_ ?_ <;>
      ( rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_seven]
        dsimp only [a6OddIdx]; simp only [a6EntryLo, a6EntryHi, Fin.lt_def]
        norm_num [a6LoQ, a6HiQ]))

end Papers.arxiv_2307_15210
