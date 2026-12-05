module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2304_13605.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Papers.arxiv_2304_13605.DirichletExplicit
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-!
# Quadratic Non-Residue Prime Density under GRH

Formalizes Section 4.2 (`lemma:density_ineq`, `lemma:density_prime`, `arxiv.tex:424-441`) from
Louis Gaillard and Gorav Jindal, *On the Order of Power Series and the Sum of Square Roots
Problem* (`arXiv:2304.13605`): effective density bounds for primes modulo which a positive
non-square integer $a$ is a quadratic non-residue, derived unconditionally from the explicit
hypothesis `DirichletGRH` (using standard Lean axioms only) via the
truncated explicit formula for primitive Dirichlet $L$-functions
(`exists_psiTwist_truncated_explicit_formula`), the Kronecker character of
discriminant $4a$ (`TauCeti.kroneckerChar`), and Abel summation.

## Main results

- `nonSquarePrimeDensity_sub_half_le_of_grh` (`lemma:density_ineq`, `arxiv.tex:424-427`)
- `exists_poly_nonSquarePrimeDensity_ge_quarter_of_grh` (`lemma:density_prime`,
  `arxiv.tex:430-441`)
- `card_witness_primes_ge_of_grh`: witness-prime count lower bound on `[0, 2^{q(t)})` used in the
  randomized perfect-square SLP tester (`SLPReduction.lean`).
-/

public section

namespace Papers.arxiv_2304_13605

open Real Complex Finset Filter MeasureTheory
open scoped ArithmeticFunction

/-- The Generalized Riemann Hypothesis for Dirichlet $L$-functions: every zero of
`χ.LFunction` in the open critical strip $0 < \mathrm{Re}(s) < 1$ lies on the critical
line $\mathrm{Re}(s) = 1 / 2$. -/
def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-! ### Elementary inequalities for logarithms, harmonic sums, and prime factors -/

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_two_lt_one : Real.log 2 < 1 := by
  linarith [Real.log_two_lt_d9]

private lemma log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hy.le] at h1
  linarith

private lemma harmonic_sum_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hdiv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      have hlog : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hk_pos.ne' (by positivity), hdiv] at hlog
      linarith
    linarith

private lemma card_primeFactors_le_logb_two {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have h2pow : (2 : ℕ) ^ n.primeFactors.card ≤ n := by
    have hprod_le : ∏ _p ∈ n.primeFactors, (2 : ℕ) ≤ ∏ p ∈ n.primeFactors, p := by
      gcongr with p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    rw [Finset.prod_const] at hprod_le
    exact hprod_le.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  have h2pow_r : (2 : ℝ) ^ (n.primeFactors.card : ℝ) ≤ (n : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast h2pow
  rw [Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.mpr hn)]
  exact h2pow_r

/-! ### GRH bound on the zero sum and twisted Chebyshev function `psiTwist` -/

private lemma three_le_level_and_one_le_log {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) : (3 : ℝ) ≤ (q : ℝ) ∧ (1 : ℝ) ≤ Real.log (q : ℝ) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hlogq : (1 : ℝ) ≤ Real.log (q : ℝ) :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  exact ⟨hq3, hlogq⟩

private lemma half_le_log_of_two_le {y : ℝ} (hy : 2 ≤ y) : (1 / 2 : ℝ) ≤ Real.log y :=
  (le_of_lt log_two_gt_half).trans (Real.log_le_log zero_lt_two hy)

private lemma sum_zero_inv_norm_le_of_grh (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ y : ℝ, 2 ≤ y →
        ∑ ρ ∈ dirichletZeroFinset χ (-y) y,
          (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
          C * Real.log y * (Real.log (q : ℝ) + Real.log y) := by
  classical
  obtain ⟨C₂, hC₂, hcnt⟩ := exists_dirichletZeroCount_unit_band_le
  refine ⟨32 * C₂, by positivity, fun q _ χ hχ hne y hy ↦ ?_⟩
  obtain ⟨hq3, hlogq_ge1⟩ := three_le_level_and_one_le_log hne
  have hlogy_ge : (1 / 2 : ℝ) ≤ Real.log y := half_le_log_of_two_le hy
  have hre_half : ∀ ρ ∈ dirichletZeroFinset χ (-y) y, ρ.re = 1 / 2 := by
    intro ρ hρ
    obtain ⟨hL, h0, h1, _, _⟩ := (mem_dirichletZeroFinset hne).mp hρ
    exact hGRH _ χ ρ h0 h1 hL
  -- Cover `dirichletZeroFinset χ (-y) y` by `[-1, 1]` and unit bands `[m, m + 1]`, `[-(m+1), -m]`
  let N : ℕ := ⌈y⌉₊
  have hN_ge2 : 2 ≤ N := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := hy.trans (Nat.le_ceil y)
    exact_mod_cast h2N
  have hN_le : (N : ℝ) ≤ y + 1 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)
    linarith
  let Z0 := dirichletZeroFinset χ (-1) 1
  let Zpos : ℕ → Finset ℂ := fun m ↦ dirichletZeroFinset χ (m : ℝ) ((m : ℝ) + 1)
  let Zneg : ℕ → Finset ℂ := fun m ↦
    dirichletZeroFinset χ (-((m : ℝ) + 1)) (-(m : ℝ))
  have hcover : dirichletZeroFinset χ (-y) y ⊆
      Z0 ∪ (Finset.Icc 1 N).biUnion (fun m ↦ Zpos m ∪ Zneg m) := by
    intro ρ hρ
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
    by_cases him : |ρ.im| ≤ 1
    · exact Finset.mem_union_left _ ((mem_dirichletZeroFinset hne).mpr
        ⟨hL, h0, h1, (abs_le.mp him).1, (abs_le.mp him).2⟩)
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      push Not at him
      rcases le_or_gt 0 ρ.im with hnn | hneg
      · have hgt1 : 1 < ρ.im := by rwa [abs_of_nonneg hnn] at him
        let m : ℕ := ⌊ρ.im⌋₊
        have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hgt1.le)
        have hmN : m ≤ N := by
          have : (m : ℝ) ≤ (N : ℝ) := (Nat.floor_le hnn).trans (hhi.trans (Nat.le_ceil y))
          exact_mod_cast this
        refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmN⟩, Finset.mem_union_left _ ?_⟩
        exact (mem_dirichletZeroFinset hne).mpr
          ⟨hL, h0, h1, Nat.floor_le hnn, (Nat.lt_floor_add_one ρ.im).le⟩
      · have hgt1 : 1 < -ρ.im := by rwa [abs_of_neg hneg] at him
        let m : ℕ := ⌊-ρ.im⌋₊
        have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hgt1.le)
        have hmN : m ≤ N := by
          have : (m : ℝ) ≤ (N : ℝ) :=
            (Nat.floor_le (by linarith)).trans ((by linarith : -ρ.im ≤ y).trans (Nat.le_ceil y))
          exact_mod_cast this
        refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmN⟩, Finset.mem_union_right _ ?_⟩
        exact (mem_dirichletZeroFinset hne).mpr
          ⟨hL, h0, h1, by linarith [(Nat.lt_floor_add_one (-ρ.im)).le],
            by linarith [Nat.floor_le (by linarith : 0 ≤ -ρ.im)]⟩
  have hterm_nn : ∀ ρ : ℂ, 0 ≤ (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ := fun _ ↦
    by positivity
  have hsum_union : ∀ s t : Finset ℂ,
      ∑ ρ ∈ s ∪ t, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
        (∑ ρ ∈ s, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) +
        (∑ ρ ∈ t, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) := fun s t ↦ by
    have hsu := Finset.sum_union_inter (s₁ := s) (s₂ := t)
      (f := fun ρ ↦ (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖)
    have hnn : 0 ≤ ∑ ρ ∈ s ∩ t, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ :=
      Finset.sum_nonneg fun _ _ ↦ hterm_nn _
    linarith
  have hsum_biUnion : ∀ (I : Finset ℕ) (g : ℕ → Finset ℂ),
      ∑ ρ ∈ I.biUnion g, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
        ∑ m ∈ I, ∑ ρ ∈ g m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ := fun I g ↦ by
    induction I using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hsum_union (g a) (s.biUnion g)).trans (add_le_add_right ih _)
  have hsum_le :
      ∑ ρ ∈ dirichletZeroFinset χ (-y) y,
        (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
      (∑ ρ ∈ Z0, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) +
      ∑ m ∈ Finset.Icc 1 N,
        ((∑ ρ ∈ Zpos m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) +
         (∑ ρ ∈ Zneg m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ hterm_nn _).trans ?_
    refine (hsum_union Z0 _).trans (add_le_add_right ?_ _)
    refine (hsum_biUnion (Finset.Icc 1 N) (fun m ↦ Zpos m ∪ Zneg m)).trans ?_
    exact Finset.sum_le_sum fun m _ ↦ hsum_union (Zpos m) (Zneg m)
  -- Bound the central band `Z0`
  have hZ0 : ∑ ρ ∈ Z0, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
      2 * C₂ * Real.log ((q : ℝ) * 4) := by
    have hnorm : ∀ ρ ∈ Z0, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
        2 * (dirichletZeroOrder χ ρ : ℝ) := by
      intro ρ hρ
      obtain ⟨hL, h0, h1, _, _⟩ := (mem_dirichletZeroFinset hne).mp hρ
      have hre : ρ.re = 1 / 2 := hGRH _ χ ρ h0 h1 hL
      have hnorm_ge : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
        calc (1 / 2 : ℝ) = |ρ.re| := by rw [hre]; norm_num
          _ ≤ ‖ρ‖ := Complex.abs_re_le_norm ρ
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (dirichletZeroOrder χ ρ)]
    calc ∑ ρ ∈ Z0, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ Z0, 2 * (dirichletZeroOrder χ ρ : ℝ) :=
          Finset.sum_le_sum hnorm
      _ = 2 * (dirichletZeroCount χ (-1) 1 : ℝ) := by
          rw [← Finset.mul_sum, dirichletZeroCount_cast_eq_sum]
      _ ≤ 2 * (C₂ * Real.log ((q : ℝ) * (|(0 : ℝ)| + 4))) := by
          have := hcnt χ hχ hne 0
          simp only [zero_sub, zero_add] at this
          gcongr
      _ = 2 * C₂ * Real.log ((q : ℝ) * 4) := by simp; ring
  -- Bound each band `Zpos m` and `Zneg m` for `1 ≤ m ≤ N`
  have hband : ∀ m ∈ Finset.Icc 1 N,
      (∑ ρ ∈ Zpos m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) +
      (∑ ρ ∈ Zneg m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) ≤
      2 * C₂ * Real.log ((q : ℝ) * (y + 5)) * ((1 : ℝ) / (m : ℝ)) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    have hpos_bd : ∑ ρ ∈ Zpos m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
        C₂ * Real.log ((q : ℝ) * (y + 5)) * ((1 : ℝ) / (m : ℝ)) := by
      have hterm : ∀ ρ ∈ Zpos m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
          (dirichletZeroOrder χ ρ : ℝ) / (m : ℝ) := by
        intro ρ hρ
        obtain ⟨_, _, _, hlo, _⟩ := (mem_dirichletZeroFinset hne).mp hρ
        have hnorm_ge : (m : ℝ) ≤ ‖ρ‖ :=
          (le_abs_self ρ.im).trans (Complex.abs_im_le_norm ρ) |>.trans' hlo
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) hnorm_ge
      calc ∑ ρ ∈ Zpos m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖
          ≤ ∑ ρ ∈ Zpos m, (dirichletZeroOrder χ ρ : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (dirichletZeroCount χ (m : ℝ) ((m : ℝ) + 1) : ℝ) *
              ((1 : ℝ) / (m : ℝ)) := by
            rw [dirichletZeroCount_cast_eq_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (dirichletZeroCount χ ((m : ℝ) - 1) ((m : ℝ) + 1) : ℝ) *
              ((1 : ℝ) / (m : ℝ)) := by
            have hmono := dirichletZeroCount_mono hne (by linarith) le_rfl
              (T₁ := (m : ℝ)) (T₂ := (m : ℝ) + 1) (S₁ := (m : ℝ) - 1) (S₂ := (m : ℝ) + 1)
            gcongr
        _ ≤ (C₂ * Real.log ((q : ℝ) * (|(m : ℝ)| + 4))) * ((1 : ℝ) / (m : ℝ)) := by
            gcongr; exact hcnt χ hχ hne (m : ℝ)
        _ ≤ C₂ * Real.log ((q : ℝ) * (y + 5)) * ((1 : ℝ) / (m : ℝ)) := by
            rw [abs_of_nonneg (by linarith)]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) (by nlinarith [hmN, hN_le, hq3])) hC₂.le)
              (by positivity)
    have hneg_bd : ∑ ρ ∈ Zneg m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
        C₂ * Real.log ((q : ℝ) * (y + 5)) * ((1 : ℝ) / (m : ℝ)) := by
      have hterm : ∀ ρ ∈ Zneg m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
          (dirichletZeroOrder χ ρ : ℝ) / (m : ℝ) := by
        intro ρ hρ
        obtain ⟨_, _, _, _, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
        have hnorm_ge : (m : ℝ) ≤ ‖ρ‖ :=
          (neg_le_abs ρ.im).trans (Complex.abs_im_le_norm ρ) |>.trans' (by linarith)
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) hnorm_ge
      calc ∑ ρ ∈ Zneg m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖
          ≤ ∑ ρ ∈ Zneg m, (dirichletZeroOrder χ ρ : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (dirichletZeroCount χ (-((m : ℝ) + 1)) (-(m : ℝ)) : ℝ) *
              ((1 : ℝ) / (m : ℝ)) := by
            rw [dirichletZeroCount_cast_eq_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (dirichletZeroCount χ (-(m : ℝ) - 1) (-(m : ℝ) + 1) : ℝ) *
              ((1 : ℝ) / (m : ℝ)) := by
            have hmono := dirichletZeroCount_mono hne (by linarith) (by linarith)
              (T₁ := -((m : ℝ) + 1)) (T₂ := -(m : ℝ))
              (S₁ := -(m : ℝ) - 1) (S₂ := -(m : ℝ) + 1)
            gcongr
        _ ≤ (C₂ * Real.log ((q : ℝ) * (|(-(m : ℝ))| + 4))) * ((1 : ℝ) / (m : ℝ)) := by
            gcongr; exact hcnt χ hχ hne (-(m : ℝ))
        _ ≤ C₂ * Real.log ((q : ℝ) * (y + 5)) * ((1 : ℝ) / (m : ℝ)) := by
            rw [abs_neg, abs_of_nonneg (by linarith)]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) (by nlinarith [hmN, hN_le, hq3])) hC₂.le)
              (by positivity)
    linarith
  have hlog_y5 : Real.log ((q : ℝ) * (y + 5)) ≤ Real.log (q : ℝ) + 3 * Real.log y := by
    rw [Real.log_mul (by linarith) (by linarith)]
    have hy2 : (4 : ℝ) ≤ y ^ (2 : ℕ) := by nlinarith
    have hy5 : y + 5 ≤ y ^ (3 : ℕ) := by
      have hy3 : y ^ (3 : ℕ) = y * y ^ (2 : ℕ) := by ring
      nlinarith
    have hlog5 : Real.log (y + 5) ≤ 3 * Real.log y := by
      calc Real.log (y + 5) ≤ Real.log (y ^ (3 : ℕ)) := Real.log_le_log (by linarith) hy5
        _ = 3 * Real.log y := by rw [Real.log_pow]; ring
    linarith
  have hlog_4 : Real.log ((q : ℝ) * 4) ≤ Real.log (q : ℝ) + 2 * Real.log y := by
    rw [Real.log_mul (by linarith) (by norm_num)]
    have h4 : (4 : ℝ) ≤ y ^ (2 : ℕ) := by nlinarith
    have hlog4 : Real.log 4 ≤ 2 * Real.log y := by
      calc Real.log 4 ≤ Real.log (y ^ (2 : ℕ)) := Real.log_le_log (by norm_num) h4
        _ = 2 * Real.log y := by rw [Real.log_pow]; ring
    linarith
  have hharm : ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ 4 * Real.log y := by
    have h1 := harmonic_sum_le_one_add_log N (by omega)
    have hN2 : (N : ℝ) ≤ y ^ (2 : ℕ) := by nlinarith
    have hlogN : Real.log (N : ℝ) ≤ 2 * Real.log y := by
      calc Real.log (N : ℝ) ≤ Real.log (y ^ (2 : ℕ)) :=
            Real.log_le_log (by positivity) hN2
        _ = 2 * Real.log y := by rw [Real.log_pow]; ring
    linarith [hlogy_ge]
  have hbands_sum :
      ∑ m ∈ Finset.Icc 1 N,
        ((∑ ρ ∈ Zpos m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) +
         (∑ ρ ∈ Zneg m, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖)) ≤
      8 * C₂ * Real.log y * (Real.log (q : ℝ) + 3 * Real.log y) := by
    calc _ ≤ ∑ m ∈ Finset.Icc 1 N,
            (2 * C₂ * Real.log ((q : ℝ) * (y + 5)) * ((1 : ℝ) / (m : ℝ))) :=
          Finset.sum_le_sum hband
      _ = 2 * C₂ * Real.log ((q : ℝ) * (y + 5)) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * C₂ * (Real.log (q : ℝ) + 3 * Real.log y) * (4 * Real.log y) := by
          have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (y + 5)) := Real.log_nonneg (by nlinarith)
          have hharm_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          gcongr
      _ = 8 * C₂ * Real.log y * (Real.log (q : ℝ) + 3 * Real.log y) := by ring
  have hfinal : 2 * C₂ * Real.log ((q : ℝ) * 4) +
      8 * C₂ * Real.log y * (Real.log (q : ℝ) + 3 * Real.log y) ≤
      32 * C₂ * Real.log y * (Real.log (q : ℝ) + Real.log y) := by
    have h1 : 2 * Real.log ((q : ℝ) * 4) ≤
        8 * Real.log y * (Real.log (q : ℝ) + Real.log y) := by
      nlinarith [hlog_4, hlogy_ge, hlogq_ge1]
    have h2 : 8 * Real.log y * (Real.log (q : ℝ) + 3 * Real.log y) ≤
        24 * Real.log y * (Real.log (q : ℝ) + Real.log y) := by
      nlinarith [hlogy_ge, hlogq_ge1]
    have h3 : 2 * Real.log ((q : ℝ) * 4) +
        8 * Real.log y * (Real.log (q : ℝ) + 3 * Real.log y) ≤
        32 * Real.log y * (Real.log (q : ℝ) + Real.log y) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hC₂.le
    linarith
  linarith [hsum_le, hZ0, hbands_sum, hfinal]

private lemma norm_psiTwist_le_of_grh (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ y : ℝ, 2 ≤ y →
        ‖psiTwist χ y‖ ≤
          C * (Real.sqrt y * Real.log y * (Real.log (q : ℝ) + Real.log y) +
            (Real.log (q : ℝ) + Real.log y) ^ 2) := by
  obtain ⟨C₁, hC₁, hexp⟩ := exists_psiTwist_truncated_explicit_formula
  obtain ⟨C₀, hC₀, hzeros⟩ := sum_zero_inv_norm_le_of_grh hGRH
  refine ⟨C₀ + C₁ * (4 + C₀), by positivity, fun q _ χ hχ hne y hy ↦ ?_⟩
  obtain ⟨hq3, hlogq_ge1⟩ := three_le_level_and_one_le_log hne
  have hlogy_ge : (1 / 2 : ℝ) ≤ Real.log y := half_le_log_of_two_le hy
  have hsqrty_ge1 : (1 : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have h1 := hexp q χ hχ hne y y hy hy le_rfl
  have hz := hzeros q χ hχ hne y hy
  have hzero_sum :
      ‖∑ ρ ∈ dirichletZeroFinset χ (-y) y,
        (dirichletZeroOrder χ ρ : ℂ) * ((y : ℂ) ^ ρ / ρ)‖ ≤
        Real.sqrt y * (C₀ * Real.log y * (Real.log (q : ℝ) + Real.log y)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ρ ∈ dirichletZeroFinset χ (-y) y,
        ‖(dirichletZeroOrder χ ρ : ℂ) * ((y : ℂ) ^ ρ / ρ)‖ =
          Real.sqrt y * ((dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) := by
      intro ρ hρ
      obtain ⟨hL, h0, h1', _, _⟩ := (mem_dirichletZeroFinset hne).mp hρ
      have hre : ρ.re = 1 / 2 := hGRH _ χ ρ h0 h1' hL
      rw [norm_mul, norm_div, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < y), hre,
        ← Real.sqrt_eq_rpow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    gcongr
  have hsub1 : dirichletZeroFinset χ (-1) 1 ⊆
      dirichletZeroFinset χ (-y) y := by
    intro ρ hρ
    obtain ⟨hL, h0, h1', hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
    exact (mem_dirichletZeroFinset hne).mpr
      ⟨hL, h0, h1', by linarith, by linarith⟩
  have hband1 : ∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
      (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
      C₀ * Real.log y * (Real.log (q : ℝ) + Real.log y) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by positivity).trans hz
  have hdiv : y / y * (Real.log ((q : ℝ) * y)) ^ 2 = (Real.log (q : ℝ) + Real.log y) ^ 2 := by
    rw [div_self (by linarith), one_mul, Real.log_mul (by linarith) (by linarith)]
  rw [hdiv] at h1
  have htri : ‖psiTwist χ y‖ ≤
      ‖psiTwist χ y + ∑ ρ ∈ dirichletZeroFinset χ (-y) y,
        (dirichletZeroOrder χ ρ : ℂ) * ((y : ℂ) ^ ρ / ρ)‖ +
      ‖∑ ρ ∈ dirichletZeroFinset χ (-y) y,
        (dirichletZeroOrder χ ρ : ℂ) * ((y : ℂ) ^ ρ / ρ)‖ := by
    have := norm_sub_le
      (psiTwist χ y + ∑ ρ ∈ dirichletZeroFinset χ (-y) y,
        (dirichletZeroOrder χ ρ : ℂ) * ((y : ℂ) ^ ρ / ρ))
      (∑ ρ ∈ dirichletZeroFinset χ (-y) y,
        (dirichletZeroOrder χ ρ : ℂ) * ((y : ℂ) ^ ρ / ρ))
    simpa [add_sub_cancel_right] using this
  have hlin : Real.log y + Real.log (q : ℝ) ≤
      2 * (Real.sqrt y * Real.log y * (Real.log (q : ℝ) + Real.log y)) := by
    have hfac : (1 : ℝ) ≤ 2 * (Real.sqrt y * Real.log y) := by
      nlinarith [hsqrty_ge1, hlogy_ge]
    have hnn : 0 ≤ Real.log (q : ℝ) + Real.log y := by linarith
    have hmul := mul_le_mul_of_nonneg_right hfac hnn
    linarith
  have hband1' : C₀ * Real.log y * (Real.log (q : ℝ) + Real.log y) ≤
      C₀ * (Real.sqrt y * Real.log y * (Real.log (q : ℝ) + Real.log y)) := by
    have hinner : Real.log y * (Real.log (q : ℝ) + Real.log y) ≤
        Real.sqrt y * Real.log y * (Real.log (q : ℝ) + Real.log y) := by
      have hnn : 0 ≤ Real.log y * (Real.log (q : ℝ) + Real.log y) := by
        nlinarith [hlogy_ge, hlogq_ge1]
      have hmul := mul_le_mul_of_nonneg_right hsqrty_ge1 hnn
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner hC₀.le
    linarith
  have hterm_c1 :
      Real.log y + Real.log (q : ℝ) +
        (∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) +
        (Real.log (q : ℝ) + Real.log y) ^ 2 ≤
      (4 + C₀) * (Real.sqrt y * Real.log y * (Real.log (q : ℝ) + Real.log y) +
        (Real.log (q : ℝ) + Real.log y) ^ 2) := by
    have hnn1 : 0 ≤ Real.sqrt y * Real.log y * (Real.log (q : ℝ) + Real.log y) := by
      have : 0 ≤ Real.sqrt y * Real.log y := by nlinarith [hsqrty_ge1, hlogy_ge]
      nlinarith [hlogq_ge1, hlogy_ge]
    have hnn2 : 0 ≤ (Real.log (q : ℝ) + Real.log y) ^ 2 := sq_nonneg _
    nlinarith [hlin, hband1, hband1', hC₀]
  have hc1_mul := mul_le_mul_of_nonneg_left hterm_c1 hC₁.le
  have hzero_mul : Real.sqrt y * (C₀ * Real.log y * (Real.log (q : ℝ) + Real.log y)) ≤
      C₀ * (Real.sqrt y * Real.log y * (Real.log (q : ℝ) + Real.log y) +
        (Real.log (q : ℝ) + Real.log y) ^ 2) := by
    have hnn2 : 0 ≤ (Real.log (q : ℝ) + Real.log y) ^ 2 := sq_nonneg _
    nlinarith [hC₀]
  linarith [htri, h1, hzero_sum, hc1_mul, hzero_mul]

/-! ### Character-twisted Chebyshev $\theta_\chi$ and Abel summation -/

private noncomputable def thetaTwistReal {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc 0 ⌊y⌋₊ with p.Prime, (χ p).re * Real.log (p : ℝ)

private noncomputable def primeSumTwistReal {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (χ p).re

private lemma abs_re_char_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    |(χ n).re| ≤ 1 :=
  (Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one n)

private lemma abs_thetaTwistReal_le_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) {y : ℝ}
    (hy : 0 ≤ y) :
    |thetaTwistReal χ y| ≤ (Real.log 4 + 4) * y := by
  have h1 : |thetaTwistReal χ y| ≤ Chebyshev.theta y := by
    rw [thetaTwistReal, Chebyshev.theta_eq_sum_Icc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    rw [abs_mul, abs_of_nonneg hlog_nn]
    nlinarith [abs_re_char_le_one χ p]
  exact h1.trans ((Chebyshev.theta_le_psi y).trans (Chebyshev.psi_le_const_mul_self hy))

private lemma abs_re_psiTwist_sub_thetaTwistReal_le {q : ℕ} (χ : DirichletCharacter ℂ q) {y : ℝ}
    (hy : 1 ≤ y) :
    |(psiTwist χ y).re - thetaTwistReal χ y| ≤ 2 * Real.sqrt y * Real.log y := by
  have hpsi : (psiTwist χ y).re =
      ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, Λ n * (χ n).re := re_psiTwist χ y
  have htheta : thetaTwistReal χ y =
      ∑ p ∈ Finset.Ioc 0 ⌊y⌋₊ with p.Prime, Λ p * (χ p).re := by
    rw [thetaTwistReal]
    have hset : (Finset.Icc 0 ⌊y⌋₊).filter Nat.Prime = (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.pos, hle⟩, hp⟩
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨Nat.zero_le _, hle⟩, hp⟩
    rw [hset]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2, mul_comm]
  have hdiff : (psiTwist χ y).re - thetaTwistReal χ y =
      ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊ with ¬n.Prime, Λ n * (χ n).re := by
    rw [hpsi, htheta,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊y⌋₊) Nat.Prime,
      add_sub_cancel_left]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊ with ¬n.Prime, |Λ n * (χ n).re|
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊ with ¬n.Prime, Λ n := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        nlinarith [abs_re_char_le_one χ n, ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    _ = Chebyshev.psi y - Chebyshev.theta y := (Chebyshev.psi_sub_theta_eq_sum_not_prime y).symm
    _ ≤ 2 * Real.sqrt y * Real.log y := Chebyshev.psi_sub_theta_le hy

private lemma abs_thetaTwistReal_le_of_grh (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ y : ℝ, 2 ≤ y → Real.log (q : ℝ) ≤ Real.sqrt y →
        |thetaTwistReal χ y| ≤
          C * Real.sqrt y * Real.log y * (Real.log (q : ℝ) + Real.log y) := by
  obtain ⟨C₁, hC₁, hpsi⟩ := norm_psiTwist_le_of_grh hGRH
  refine ⟨7 * C₁ + 2, by positivity, fun q _ χ hχ hne y hy hqy ↦ ?_⟩
  have hlogq_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := (three_le_level_and_one_le_log hne).2
  have hlogy_ge : (1 / 2 : ℝ) ≤ Real.log y := half_le_log_of_two_le hy
  have hpsi_y := hpsi q χ hχ hne y hy
  have hre_le : |(psiTwist χ y).re| ≤ ‖psiTwist χ y‖ :=
    Complex.abs_re_le_norm _
  have hdiff := abs_re_psiTwist_sub_thetaTwistReal_le χ (by linarith : 1 ≤ y)
  have hlogy_sqrt : Real.log y ≤ 2 * Real.sqrt y := log_le_two_mul_sqrt (by linarith)
  have hsq : (Real.log (q : ℝ) + Real.log y) ^ 2 ≤
      6 * (Real.sqrt y * Real.log y * (Real.log (q : ℝ) + Real.log y)) := by
    have hsum_le : Real.log (q : ℝ) + Real.log y ≤ 3 * Real.sqrt y := by linarith
    have hnn : 0 ≤ Real.log (q : ℝ) + Real.log y := by linarith
    have h1 : (Real.log (q : ℝ) + Real.log y) ^ 2 ≤
        3 * Real.sqrt y * (Real.log (q : ℝ) + Real.log y) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hsum_le hnn
    nlinarith [hlogy_ge, Real.sqrt_nonneg y]
  have htri : |thetaTwistReal χ y| ≤
      |(psiTwist χ y).re| + |(psiTwist χ y).re - thetaTwistReal χ y| := by
    have := abs_sub (psiTwist χ y).re ((psiTwist χ y).re - thetaTwistReal χ y)
    simpa [sub_sub_cancel] using this
  have h2_le : 2 * Real.sqrt y * Real.log y ≤
      2 * Real.sqrt y * Real.log y * (Real.log (q : ℝ) + Real.log y) := by
    nlinarith [hlogq_ge1, hlogy_ge, Real.sqrt_nonneg y]
  nlinarith [htri, hre_le, hpsi_y, hdiff, hsq, h2_le, hC₁]

private lemma integrableOn_thetaTwistReal_div {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ)
    (ha : 2 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ thetaTwistReal χ t / (t * Real.log t ^ 2)) (Set.Icc a b) volume := by
  have hfn : (fun t : ℝ ↦ thetaTwistReal χ t / (t * Real.log t ^ 2)) =
      fun t : ℝ ↦ (1 / (t * Real.log t ^ 2)) *
        ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then (χ k).re * Real.log (k : ℝ) else 0) := by
    ext t
    rw [thetaTwistReal, Finset.sum_filter, div_eq_mul_one_div, mul_comm]
  rw [hfn]
  refine integrableOn_mul_sum_Icc (c := fun k : ℕ ↦
      if k.Prime then (χ k).re * Real.log (k : ℝ) else 0) (by linarith : 0 ≤ a) ?_
  refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hlogt : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
  have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlogt)
  fun_prop (disch := assumption)

private lemma primeSumTwistReal_eq_theta_div_log_add_integral {q : ℕ}
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 2 ≤ x) :
    primeSumTwistReal χ x =
      thetaTwistReal χ x / Real.log x +
        ∫ t in (2 : ℝ)..x, thetaTwistReal χ t / (t * Real.log t ^ 2) := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then (χ n).re * Real.log (n : ℝ) else 0
  have hsum_eq : primeSumTwistReal χ x =
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (n : ℝ))⁻¹ * c n := by
    rw [primeSumTwistReal]
    have hprimes : Nat.primesLE ⌊x⌋₊ = (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hle, hp⟩ ↦ ⟨⟨Nat.zero_le _, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩⟩
    rw [hprimes, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [c]
    split_ifs with hp
    · have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast hp.pos) (by exact_mod_cast hp.ne_one)
      field_simp [hlog_ne]
    · simp
  rw [hsum_eq, sum_mul_eq_sub_integral_mul₁ c (f := fun t : ℝ ↦ (Real.log t)⁻¹)
      (by simp [c]) (by simp [c]), ← intervalIntegral.integral_of_le hx]
  · have htheta_eq : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = thetaTwistReal χ t := fun t ↦ by
      simp only [c, thetaTwistReal, Finset.sum_filter]
    simp_rw [htheta_eq]
    have hint_eq : ∫ t in (2 : ℝ)..x, deriv (fun u : ℝ ↦ (Real.log u)⁻¹) t * thetaTwistReal χ t =
        -(∫ t in (2 : ℝ)..x, thetaTwistReal χ t / (t * Real.log t ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Real.deriv_inv_log_apply]
      ring
    rw [hint_eq, sub_neg_eq_add, div_eq_inv_mul]
  · intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
    fun_prop (disch := assumption)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousWithinAt.congr ?_
      (fun _ _ ↦ Real.deriv_inv_log_apply) Real.deriv_inv_log_apply
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
    have hsq : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 hlogt
    exact ContinuousAt.continuousWithinAt <| by fun_prop (disch := assumption)

private lemma abs_primeSumTwistReal_le_of_grh (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ x : ℝ, 4 ≤ x → Real.log (q : ℝ) ≤ Real.sqrt x →
        |primeSumTwistReal χ x| ≤
          C * Real.sqrt x * (Real.log (q : ℝ) + Real.log x) := by
  obtain ⟨C₁, hC₁, htheta⟩ := abs_thetaTwistReal_le_of_grh hGRH
  let K0 : ℝ := 4 * (Real.log 4 + 4)
  refine ⟨C₁ + K0 + 4 * C₁, by positivity, fun q _ χ hχ hne x hx4 hqx ↦ ?_⟩
  have hlogq_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := (three_le_level_and_one_le_log hne).2
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hx2 : (2 : ℝ) ≤ x := by linarith
  rw [primeSumTwistReal_eq_theta_div_log_add_integral χ hx2]
  -- Boundary term at `x`
  have hbdry : |thetaTwistReal χ x / Real.log x| ≤
      C₁ * Real.sqrt x * (Real.log (q : ℝ) + Real.log x) := by
    rw [abs_div, abs_of_pos hlogx_pos, div_le_iff₀ hlogx_pos]
    have htx := htheta q χ hχ hne x hx2 hqx
    linarith [show C₁ * Real.sqrt x * (Real.log (q : ℝ) + Real.log x) * Real.log x =
      C₁ * Real.sqrt x * Real.log x * (Real.log (q : ℝ) + Real.log x) by ring]
  -- Split integral at `u = max 2 (log q ^ 2)`
  let u : ℝ := max 2 (Real.log (q : ℝ) ^ 2)
  have hu2 : (2 : ℝ) ≤ u := le_max_left _ _
  have hux : u ≤ x := max_le hx2 (by
    have hsq : Real.log (q : ℝ) ^ 2 ≤ Real.sqrt x ^ 2 := by
      exact pow_le_pow_left₀ (by linarith) hqx 2
    rwa [Real.sq_sqrt (by linarith)] at hsq)
  have hint_2u : IntervalIntegrable (fun t : ℝ ↦ thetaTwistReal χ t / (t * Real.log t ^ 2))
      volume 2 u :=
    ⟨(integrableOn_thetaTwistReal_div χ 2 u le_rfl).mono_set Set.Ioc_subset_Icc_self, by
      rw [Set.Ioc_eq_empty_of_le hu2]; exact integrableOn_empty⟩
  have hint_ux : IntervalIntegrable (fun t : ℝ ↦ thetaTwistReal χ t / (t * Real.log t ^ 2))
      volume u x :=
    ⟨(integrableOn_thetaTwistReal_div χ u x hu2).mono_set Set.Ioc_subset_Icc_self, by
      rw [Set.Ioc_eq_empty_of_le hux]; exact integrableOn_empty⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_2u hint_ux]
  -- Part 1: integral on `[2, u]`
  have hI1 : |∫ t in (2 : ℝ)..u, thetaTwistReal χ t / (t * Real.log t ^ 2)| ≤
      K0 * Real.sqrt x * (Real.log (q : ℝ) + Real.log x) := by
    have hbound : ∀ t ∈ Set.uIoc 2 u,
        ‖thetaTwistReal χ t / (t * Real.log t ^ 2)‖ ≤ K0 := by
      intro t ht
      rw [Set.uIoc_of_le hu2] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log t :=
        (le_of_lt log_two_gt_half).trans (Real.log_le_log zero_lt_two ht.1.le)
      have hlogt_sq : (1 / 4 : ℝ) ≤ Real.log t ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht_pos (by linarith : 0 < Real.log t ^ 2)),
        div_le_iff₀ (mul_pos ht_pos (by linarith : 0 < Real.log t ^ 2))]
      have htriv := abs_thetaTwistReal_le_trivial χ ht_pos.le
      dsimp only [K0]
      have hlog4_pos : 0 < Real.log 4 + 4 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 4); linarith
      have hmul : t ≤ 4 * (t * Real.log t ^ 2) := by nlinarith [ht_pos, hlogt_sq]
      have hmul2 := mul_le_mul_of_nonneg_left hmul hlog4_pos.le
      linarith [htriv, hmul2]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu2)] at hnorm
    have hu_sub : u - 2 ≤ Real.log (q : ℝ) ^ 2 := by
      dsimp only [u]
      rcases max_choice 2 (Real.log (q : ℝ) ^ 2) with h | h <;> rw [h]
      · linarith [sq_nonneg (Real.log (q : ℝ))]
      · linarith
    have hK0_nn : 0 ≤ K0 := by
      dsimp only [K0]; have := Real.log_pos (by norm_num : (1 : ℝ) < 4); linarith
    have hlogq_sq : Real.log (q : ℝ) ^ 2 ≤ Real.sqrt x * (Real.log (q : ℝ) + Real.log x) := by
      nlinarith [hqx, hlogq_ge1, hlogx_pos]
    calc |∫ t in (2 : ℝ)..u, thetaTwistReal χ t / (t * Real.log t ^ 2)|
        ≤ K0 * (u - 2) := hnorm
      _ ≤ K0 * Real.log (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hu_sub hK0_nn
      _ ≤ K0 * (Real.sqrt x * (Real.log (q : ℝ) + Real.log x)) :=
            mul_le_mul_of_nonneg_left hlogq_sq hK0_nn
      _ = K0 * Real.sqrt x * (Real.log (q : ℝ) + Real.log x) := by ring
  -- Part 2: integral on `[u, x]`
  have hI2 : |∫ t in u..x, thetaTwistReal χ t / (t * Real.log t ^ 2)| ≤
      4 * C₁ * Real.sqrt x * (Real.log (q : ℝ) + Real.log x) := by
    let M : ℝ := 2 * C₁ * (Real.log (q : ℝ) + Real.log x)
    have hM_nn : 0 ≤ M := by
      dsimp only [M]; positivity
    have hdom : ∀ t ∈ Set.Ioc u x,
        ‖thetaTwistReal χ t / (t * Real.log t ^ 2)‖ ≤ M * t ^ (-1 / 2 : ℝ) := by
      intro t ht
      have ht2 : 2 ≤ t := hu2.trans ht.1.le
      have ht_pos : 0 < t := by linarith
      have hqt : Real.log (q : ℝ) ≤ Real.sqrt t := by
        rw [Real.le_sqrt (by linarith) ht_pos.le]
        exact (le_max_right 2 (Real.log (q : ℝ) ^ 2)).trans ht.1.le
      have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log t :=
        (le_of_lt log_two_gt_half).trans (Real.log_le_log zero_lt_two ht2)
      have hlogt_le : Real.log t ≤ Real.log x := Real.log_le_log ht_pos ht.2
      have htx := htheta q χ hχ hne t ht2 hqt
      have htrpow : Real.sqrt t / t = t ^ (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
          ← Real.sqrt_eq_rpow]
        have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        field_simp [hs, ht_pos.ne']
        linarith [hsq]
      rw [Real.norm_eq_abs, abs_div,
        abs_of_pos (mul_pos ht_pos (by positivity : 0 < Real.log t ^ 2))]
      calc |thetaTwistReal χ t| / (t * Real.log t ^ 2)
          ≤ (C₁ * Real.sqrt t * Real.log t * (Real.log (q : ℝ) + Real.log t)) /
              (t * Real.log t ^ 2) :=
            div_le_div_of_nonneg_right htx (by positivity)
        _ = C₁ * (Real.log (q : ℝ) + Real.log t) / Real.log t * (Real.sqrt t / t) := by
            have hlt0 : Real.log t ≠ 0 := by linarith
            field_simp [ht_pos.ne', hlt0]
        _ ≤ C₁ * (Real.log (q : ℝ) + Real.log x) / (1 / 2) * t ^ (-1 / 2 : ℝ) := by
            rw [htrpow]
            have h1 : C₁ * (Real.log (q : ℝ) + Real.log t) / Real.log t ≤
                C₁ * (Real.log (q : ℝ) + Real.log x) / (1 / 2) := by
              calc C₁ * (Real.log (q : ℝ) + Real.log t) / Real.log t
                  ≤ C₁ * (Real.log (q : ℝ) + Real.log x) / Real.log t := by
                    gcongr
                _ ≤ C₁ * (Real.log (q : ℝ) + Real.log x) / (1 / 2) := by
                    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hlogt_ge
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht_pos.le _)
        _ = M * t ^ (-1 / 2 : ℝ) := by dsimp only [M]; ring
    have hrpow_int : IntervalIntegrable (fun t : ℝ ↦ M * t ^ (-1 / 2 : ℝ)) volume u x := by
      refine IntervalIntegrable.const_mul ?_ M
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
    have hle_int : ‖∫ t in u..x, thetaTwistReal χ t / (t * Real.log t ^ 2)‖ ≤
        ∫ t in u..x, M * t ^ (-1 / 2 : ℝ) :=
      intervalIntegral.norm_integral_le_of_norm_le hux
        (ae_of_all _ fun t ht ↦ hdom t ht) hrpow_int
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))] at hle_int
    have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [hhalf] at hle_int
    have hsqrt_diff : (x ^ (1 / 2 : ℝ) - u ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ) ≤ 2 * Real.sqrt x := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hu_nn : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
      linarith
    calc |∫ t in u..x, thetaTwistReal χ t / (t * Real.log t ^ 2)|
        ≤ M * ((x ^ (1 / 2 : ℝ) - u ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) := hle_int
      _ ≤ M * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hsqrt_diff hM_nn
      _ = 4 * C₁ * Real.sqrt x * (Real.log (q : ℝ) + Real.log x) := by dsimp only [M]; ring
  have htri1 := abs_add_le (thetaTwistReal χ x / Real.log x)
    ((∫ t in (2 : ℝ)..u, thetaTwistReal χ t / (t * Real.log t ^ 2)) +
      ∫ t in u..x, thetaTwistReal χ t / (t * Real.log t ^ 2))
  have htri2 := abs_add_le
    (∫ t in (2 : ℝ)..u, thetaTwistReal χ t / (t * Real.log t ^ 2))
    (∫ t in u..x, thetaTwistReal χ t / (t * Real.log t ^ 2))
  linarith

/-! ### Kronecker Character of Discriminant `4a` for Non-Square Positive Integers -/

private lemma not_isSquare_four_mul_int {a : ℕ} (hnsq : ¬IsSquare a) :
    ¬IsSquare (4 * (a : ℤ)) := by
  rintro ⟨k, hk⟩
  have hnat : 4 * a = k.natAbs * k.natAbs := by
    have := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul] using this
  have h2dvd : 2 ∣ k.natAbs := by
    have h2 : 2 ∣ k.natAbs * k.natAbs := ⟨2 * a, by omega⟩
    exact Nat.Prime.dvd_mul Nat.prime_two |>.mp h2 |>.elim id id
  obtain ⟨m, hm⟩ := h2dvd
  apply hnsq
  refine ⟨m, ?_⟩
  rw [hm] at hnat
  nlinarith

private lemma kronecker_primitive_prime_re {a : ℕ} (ha : 0 < a) (p : ℕ) (hp : p.Prime)
    (hndvd : ¬(p ∣ 4 * a)) [Decidable (IsSquare (a : ZMod p))] :
    let D : ℤ := 4 * (a : ℤ)
    let hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4] := Or.inl (Int.modEq_zero_iff_dvd.mpr ⟨(a : ℤ), rfl⟩)
    let hD₀ : D ≠ 0 := by positivity
    ((TauCeti.kroneckerChar ℂ D hD hD₀).primitiveCharacter p).re =
      if IsSquare (a : ZMod p) then 1 else -1 := by
  intro D hD hD₀
  have : Fact p.Prime := ⟨hp⟩
  have hDabs : D.natAbs = 4 * a := by simp [D, Int.natAbs_mul]
  have : NeZero D.natAbs := ⟨by rw [hDabs]; positivity⟩
  have hp_ne2 : p ≠ 2 := fun h2 ↦ hndvd (by rw [h2]; exact ⟨2 * a, by ring⟩)
  have hpa : ¬(p ∣ a) := fun h ↦ hndvd (dvd_mul_of_dvd_right h 4)
  have hcop_nat : Nat.Coprime p D.natAbs := by
    rw [hDabs]
    exact hp.coprime_iff_not_dvd.mpr hndvd
  have hcop_int : IsCoprime (p : ℤ) (D.natAbs : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop_nat
  have hprim_eq : (TauCeti.kroneckerChar ℂ D hD hD₀).primitiveCharacter (p : ℤ) =
      TauCeti.kroneckerChar ℂ D hD hD₀ (p : ℤ) :=
    (TauCeti.kroneckerChar ℂ D hD hD₀).primitiveCharacter_apply_of_isCoprime hcop_int
  have hval : (TauCeti.kroneckerChar ℂ D hD hD₀).primitiveCharacter p =
      (legendreSym p (a : ℤ) : ℂ) := by
    have hcast : ((p : ℕ) : ZMod (TauCeti.kroneckerChar ℂ D hD hD₀).conductor) = ((p : ℤ) : _) := by
      simp
    rw [hcast, hprim_eq, TauCeti.kroneckerChar_intCast,
      show (p : ℤ) = ((p : ℕ) : ℤ) from rfl,
      TauCeti.kroneckerSym_eq_legendreSym D p hp_ne2]
    have hleg : legendreSym p D = legendreSym p (a : ℤ) := by
      change legendreSym p ((2 : ℤ) * (2 : ℤ) * (a : ℤ)) = legendreSym p (a : ℤ)
      rw [legendreSym.mul, legendreSym.mul, ← sq, legendreSym.sq_one]
      · simp
      · intro h2z
        have h2d : (p : ℤ) ∣ (2 : ℤ) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h2z)
        exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.ofNat_dvd.mp h2d))
    rw [hleg]
  rw [hval, Complex.intCast_re]
  have ha_ne0 : ((a : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ (a : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) p).mp h0
    exact hpa (Int.ofNat_dvd.mp hd)
  by_cases hsq : IsSquare (a : ZMod p)
  · simp only [hsq, ↓reduceIte]
    have h1 : legendreSym p (a : ℤ) = 1 :=
      (legendreSym.eq_one_iff p ha_ne0).mpr (by simpa using hsq)
    simp [h1]
  · simp only [hsq, ↓reduceIte]
    have hm1 : legendreSym p (a : ℤ) = -1 :=
      (legendreSym.eq_neg_one_iff p).mpr (by simpa using hsq)
    simp [hm1]

/-! ### Lemma 10 (`lemma:density_ineq`) and Lemma 11 (`lemma:density_prime`) -/

private lemma abs_nonSquare_count_sub_half_le {a : ℕ} (ha : 0 < a) (x : ℝ)
    (hD : (4 * (a : ℤ)) ≡ 0 [ZMOD 4] ∨ (4 * (a : ℤ)) ≡ 1 [ZMOD 4]) (hD₀ : (4 * (a : ℤ)) ≠ 0) :
    |(((@Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
        (Classical.decPred _) (Nat.primesLE ⌊x⌋₊)).card : ℕ) : ℝ) -
        ((Nat.primesLE ⌊x⌋₊).card : ℝ) / 2| ≤
      (1 / 2) * |primeSumTwistReal
        (TauCeti.kroneckerChar ℂ (4 * (a : ℤ)) hD hD₀).primitiveCharacter x| +
        Real.logb 2 (4 * (a : ℝ)) := by
  classical
  set χ₀ := TauCeti.kroneckerChar ℂ (4 * (a : ℤ)) hD hD₀
  set q : ℕ := χ₀.conductor
  set χ : DirichletCharacter ℂ q := χ₀.primitiveCharacter
  set P := Nat.primesLE ⌊x⌋₊
  set Pgood := P.filter (fun p ↦ ¬(p ∣ 4 * a))
  set Pbad := P.filter (fun p ↦ p ∣ 4 * a)
  set Pns := @Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
    (Classical.decPred _) P
  have hN_sum : (Pns.card : ℝ) =
      (Pgood.card : ℝ) / 2 - (1 / 2) * ∑ p ∈ Pgood, (χ p).re := by
    have h1 : (Pns.card : ℝ) = ∑ p ∈ Pgood, (if ¬IsSquare (a : ZMod p) then (1 : ℝ) else 0) := by
      have hfilt : Pns = Pgood.filter (fun p ↦ ¬IsSquare (a : ZMod p)) := by
        ext p
        simp only [Pns, Pgood, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter]
        tauto
      rw [hfilt, Finset.sum_boole]
    rw [h1]
    have hterm : ∀ p ∈ Pgood,
        (if ¬IsSquare (a : ZMod p) then (1 : ℝ) else 0) = (1 / 2 : ℝ) - (1 / 2) * (χ p).re := by
      intro p hp
      obtain ⟨hpP, hndvd⟩ := Finset.mem_filter.mp hp
      have hprime : p.Prime := (Nat.mem_primesLE.mp hpP).2
      have hre := kronecker_primitive_prime_re ha p hprime hndvd
      change (χ p).re = _ at hre
      rw [hre]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hP_card : (P.card : ℝ) = (Pgood.card : ℝ) + (Pbad.card : ℝ) := by
    have hsum1 := Finset.sum_filter_add_sum_filter_not P (fun p ↦ ¬(p ∣ 4 * a)) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum1
    have hbad_eq : P.filter (fun p ↦ ¬¬(p ∣ 4 * a)) = Pbad := by
      ext p; simp [Pbad]
    rw [hbad_eq] at hsum1
    exact_mod_cast hsum1.symm
  have hS_split : primeSumTwistReal χ x =
      (∑ p ∈ Pgood, (χ p).re) + ∑ p ∈ Pbad, (χ p).re := by
    rw [primeSumTwistReal]
    have := Finset.sum_filter_add_sum_filter_not P (fun p ↦ ¬(p ∣ 4 * a)) (fun p ↦ (χ p).re)
    rw [← this]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp [Pbad]
  have hdiff_num : (Pns.card : ℝ) - (P.card : ℝ) / 2 =
      -(1 / 2) * primeSumTwistReal χ x - (1 / 2) * (Pbad.card : ℝ) +
        (1 / 2) * ∑ p ∈ Pbad, (χ p).re := by
    linarith [hN_sum, hP_card, hS_split]
  have hPbad_le : (Pbad.card : ℝ) ≤ Real.logb 2 (4 * (a : ℝ)) := by
    have hsub : Pbad ⊆ (4 * a).primeFactors := by
      intro p hp
      obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hpP).2, hdvd, by positivity⟩
    have hle : (Pbad.card : ℝ) ≤ ((4 * a).primeFactors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hlog := card_primeFactors_le_logb_two (n := 4 * a) (by positivity)
    simpa [Nat.cast_mul] using hle.trans hlog
  have hsum_bad_le : |∑ p ∈ Pbad, (χ p).re| ≤ (Pbad.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ Pbad, |(χ p).re| ≤ ∑ _p ∈ Pbad, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ abs_re_char_le_one χ p
      _ = (Pbad.card : ℝ) := by simp
  rw [hdiff_num]
  have h1 := abs_add_le (-(1 / 2) * primeSumTwistReal χ x - (1 / 2) * (Pbad.card : ℝ))
    ((1 / 2) * ∑ p ∈ Pbad, (χ p).re)
  have h2 := abs_sub (-(1 / 2) * primeSumTwistReal χ x) ((1 / 2) * (Pbad.card : ℝ))
  have habs_bad : |(Pbad.card : ℝ)| = (Pbad.card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), habs_bad] at h2
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  linarith [h1, h2, hsum_bad_le, hPbad_le]

private lemma nonSquarePrimeDensity_sub_half_le_main {a q : ℕ} {x S : ℝ}
    (hx4 : 4 ≤ x) {C₁ C : ℝ} (hC₁ : 0 < C₁) (hC_ge : 4 * C₁ + 4 ≤ C)
    (hlogb_x_ge1 : 1 ≤ Real.logb 2 x) (hlogb_4a_ge2 : 2 ≤ Real.logb 2 (4 * (a : ℝ)))
    (hq_le : q ≤ 4 * a) (hq_pos : 0 < q)
    (hS : |S| ≤ C₁ * Real.sqrt x * (Real.log (q : ℝ) + Real.log x))
    (hnum_abs : |(((@Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
        (Classical.decPred _) (Nat.primesLE ⌊x⌋₊)).card : ℕ) : ℝ) -
        ((Nat.primesLE ⌊x⌋₊).card : ℝ) / 2| ≤
      (1 / 2) * |S| + Real.logb 2 (4 * (a : ℝ))) :
    |nonSquarePrimeDensity a x - 1 / 2| ≤
      C * (Real.logb 2 x / Real.sqrt x) *
        (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfl4 : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx4)
  have hfl_ge_half : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one x
    linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogfl_pos : 0 < Real.log (⌊x⌋₊ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊x⌋₊))
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpi_ge : (x / 2) * Real.log 2 / Real.log x ≤ ((Nat.primesLE ⌊x⌋₊).card : ℝ) := by
    have hcheb := Chebyshev.pi_ge_of_four_le hfl4
    rw [← Nat.primesLE_card_eq_primeCounting] at hcheb
    calc (x / 2) * Real.log 2 / Real.log x
        ≤ (⌊x⌋₊ : ℝ) * Real.log 2 / Real.log x := by gcongr
      _ ≤ (⌊x⌋₊ : ℝ) * Real.log 2 / Real.log (⌊x⌋₊ : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogfl_pos
            (Real.log_le_log (by positivity) hfl_le)
      _ ≤ ((Nat.primesLE ⌊x⌋₊).card : ℝ) := hcheb
  have hP_pos : (0 : ℝ) < ((Nat.primesLE ⌊x⌋₊).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hpi_ge
  have hdens_sub : nonSquarePrimeDensity a x - 1 / 2 =
      ((((@Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
        (Classical.decPred _) (Nat.primesLE ⌊x⌋₊)).card : ℕ) : ℝ) -
        ((Nat.primesLE ⌊x⌋₊).card : ℝ) / 2) / ((Nat.primesLE ⌊x⌋₊).card : ℝ) := by
    rw [nonSquarePrimeDensity_eq_div_primesLE_card]
    field_simp [hP_pos.ne']
  rw [hdens_sub, abs_div, abs_of_pos hP_pos]
  have hlog_conv : Real.log (q : ℝ) + Real.log x ≤
      Real.log 2 * (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by
    have hqlog : Real.log (q : ℝ) ≤ Real.log (4 * (a : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hq_le)
    have h1 : Real.log (4 * (a : ℝ)) = Real.log 2 * Real.logb 2 (4 * (a : ℝ)) := by
      rw [Real.logb]; field_simp [hlog2_pos.ne']
    have h2 : Real.log x = Real.log 2 * Real.logb 2 x := by
      rw [Real.logb]; field_simp [hlog2_pos.ne']
    nlinarith [hlogb_x_ge1, hlog2_pos]
  have hsqrtx_ge2 : (2 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hnum_final : |(((@Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
        (Classical.decPred _) (Nat.primesLE ⌊x⌋₊)).card : ℕ) : ℝ) -
        ((Nat.primesLE ⌊x⌋₊).card : ℝ) / 2| ≤
      ((C₁ / 2) * Real.log 2 + 1 / 2) * Real.sqrt x *
        (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by
    have hlogb_4a_le : Real.logb 2 (4 * (a : ℝ)) ≤
        (1 / 2) * Real.sqrt x * (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by
      nlinarith [hsqrtx_ge2, hlogb_4a_ge2, hlogb_x_ge1]
    have hS' : (1 / 2) * |S| ≤
        (C₁ / 2) * Real.log 2 * Real.sqrt x *
          (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by
      calc (1 / 2) * |S|
          ≤ (1 / 2) * (C₁ * Real.sqrt x * (Real.log (q : ℝ) + Real.log x)) := by gcongr
        _ ≤ (1 / 2) * (C₁ * Real.sqrt x *
              (Real.log 2 * (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x))) := by
            gcongr
        _ = (C₁ / 2) * Real.log 2 * Real.sqrt x *
              (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by ring
    linarith [hnum_abs, hS', hlogb_4a_le]
  calc |(((@Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
          (Classical.decPred _) (Nat.primesLE ⌊x⌋₊)).card : ℕ) : ℝ) -
          ((Nat.primesLE ⌊x⌋₊).card : ℝ) / 2| / ((Nat.primesLE ⌊x⌋₊).card : ℝ)
      ≤ (((C₁ / 2) * Real.log 2 + 1 / 2) * Real.sqrt x *
          (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x)) /
          ((x / 2) * Real.log 2 / Real.log x) :=
        div_le_div₀ (by positivity) hnum_final (by positivity) hpi_ge
    _ = ((C₁ * Real.log 2 + 1) / Real.log 2) *
          (Real.log x / Real.sqrt x) *
          (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by
        have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
        have hsx0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        field_simp [hlog2_pos.ne', hlogx_pos.ne', hsx0]
        nlinarith [hsqx]
    _ = (C₁ * Real.log 2 + 1) * (Real.logb 2 x / Real.sqrt x) *
          (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by
        rw [show Real.logb 2 x = Real.log x / Real.log 2 from rfl]
        ring
    _ ≤ C * (Real.logb 2 x / Real.sqrt x) *
          (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by
        have hC_ge' : C₁ * Real.log 2 + 1 ≤ C := by
          have hmul : C₁ * Real.log 2 ≤ C₁ * 1 :=
            mul_le_mul_of_nonneg_left log_two_lt_one.le hC₁.le
          linarith only [hmul, hC_ge, hC₁]
        have hpos_fac : 0 ≤ (Real.logb 2 x / Real.sqrt x) *
            (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) :=
          mul_nonneg (div_nonneg (by linarith only [hlogb_x_ge1]) (Real.sqrt_nonneg x))
            (by linarith only [hlogb_4a_ge2, hlogb_x_ge1])
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hC_ge' hpos_fac

/-- **Lemma 10 (`lemma:density_ineq`, `arxiv.tex:424-427`)**: Under the Generalized Riemann
Hypothesis (`DirichletGRH`), there exists a universal constant $C > 0$
such that for every positive non-square integer $a$ and every $x \ge 2$,
$$\left|d_a(x) - \frac{1}{2}\right| \le
  C \cdot \frac{\log_2 x}{\sqrt{x}} (\log_2(4a) + 2 \log_2 x).$$ -/
theorem nonSquarePrimeDensity_sub_half_le_of_grh
    (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ), 0 < a → ¬IsSquare a → ∀ (x : ℝ), 2 ≤ x →
      |nonSquarePrimeDensity a x - 1 / 2| ≤
        C * (Real.logb 2 x / Real.sqrt x) *
          (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by
  classical
  obtain ⟨C₁, hC₁, hprimeSum⟩ := abs_primeSumTwistReal_le_of_grh hGRH
  let C : ℝ := max 2 (4 * C₁ + 4)
  refine ⟨C, by positivity, fun a ha hnsq x hx2 ↦ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_x_ge1 : (1 : ℝ) ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith : 0 < x), Real.rpow_one]
    exact hx2
  have hlogb_4a_ge2 : (2 : ℝ) ≤ Real.logb 2 (4 * (a : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity : (0 : ℝ) < 4 * (a : ℝ))]
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    norm_num; linarith
  have hdens_bounds : 0 ≤ nonSquarePrimeDensity a x ∧ nonSquarePrimeDensity a x ≤ 1 :=
    nonSquarePrimeDensity_mem_Icc a hx2
  have htriv_half : |nonSquarePrimeDensity a x - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hdens_bounds.1], by linarith [hdens_bounds.2]⟩
  -- Handle `x < 4` trivially: `logb 2 x / √x ≥ 1 / 2` and `logb 2 (4a) + 2 logb 2 x ≥ 4`.
  by_cases hx4 : x < 4
  · have hsqrtx_le2 : Real.sqrt x ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hfrac : (1 / 2 : ℝ) ≤ Real.logb 2 x / Real.sqrt x := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      linarith
    have hC_ge2 : (2 : ℝ) ≤ C := le_max_left _ _
    have h1 : (1 : ℝ) ≤ C * (Real.logb 2 x / Real.sqrt x) := by nlinarith [hC_ge2, hfrac]
    have hrhs : (1 / 2 : ℝ) ≤
        C * (Real.logb 2 x / Real.sqrt x) * (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by
      nlinarith [h1, hlogb_4a_ge2, hlogb_x_ge1]
    exact htriv_half.trans hrhs
  push Not at hx4
  -- Construct the primitive Kronecker character `χ` of discriminant `D = 4a`
  let D : ℤ := 4 * (a : ℤ)
  have hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4] :=
    Or.inl (Int.modEq_zero_iff_dvd.mpr ⟨(a : ℤ), rfl⟩)
  have hD₀ : D ≠ 0 := by positivity
  have hDabs : D.natAbs = 4 * a := by simp [D, Int.natAbs_mul]
  have : NeZero D.natAbs := ⟨by rw [hDabs]; positivity⟩
  let χ₀ : DirichletCharacter ℂ D.natAbs := TauCeti.kroneckerChar ℂ D hD hD₀
  have hχ₀_ne : χ₀ ≠ 1 := by
    intro h1
    exact not_isSquare_four_mul_int hnsq
      ((TauCeti.kroneckerChar_eq_one_iff_isSquare (R := ℂ) hD hD₀).mp h1)
  let q : ℕ := χ₀.conductor
  have hqdvd : q ∣ 4 * a := by
    rw [← hDabs]; exact DirichletCharacter.conductor_dvd_level χ₀
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqdvd (by positivity)
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hq_le : q ≤ 4 * a := Nat.le_of_dvd (by positivity) hqdvd
  let χ : DirichletCharacter ℂ q := χ₀.primitiveCharacter
  have hχ_prim : χ.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χ₀
  have hχ_ne : χ ≠ 1 := by
    intro h1
    apply hχ₀_ne
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ₀]
    change DirichletCharacter.changeLevel χ₀.conductor_dvd_level χ = 1
    rw [h1, map_one]
  -- Handle `log q > √x` trivially: `logb 2 (4a) ≥ log q / log 2 > √x`, so RHS ≥ C * 1 ≥ 2 ≥ 1/2.
  by_cases hqx : Real.sqrt x < Real.log (q : ℝ)
  · have hlogb_gt : Real.sqrt x < Real.logb 2 (4 * (a : ℝ)) := by
      calc Real.sqrt x < Real.log (q : ℝ) := hqx
        _ ≤ Real.log (4 * (a : ℝ)) := Real.log_le_log (by positivity) (by exact_mod_cast hq_le)
        _ ≤ Real.log (4 * (a : ℝ)) / Real.log 2 := by
            rw [le_div_iff₀ hlog2_pos]
            have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
            have hlog_nn : 0 ≤ Real.log (4 * (a : ℝ)) := Real.log_nonneg (by linarith)
            nlinarith [log_two_lt_one]
        _ = Real.logb 2 (4 * (a : ℝ)) := by rw [Real.logb]
    have hC_ge2 : (2 : ℝ) ≤ C := le_max_left _ _
    have hsqrtx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hprod_ge1 : (1 : ℝ) ≤ (Real.logb 2 x / Real.sqrt x) *
        (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsqrtx_pos]
      nlinarith [hlogb_gt, hlogb_x_ge1]
    rw [mul_assoc]
    exact htriv_half.trans (by nlinarith [hC_ge2, hprod_ge1])
  push Not at hqx
  exact nonSquarePrimeDensity_sub_half_le_main hx4 hC₁ (le_max_right _ _)
    hlogb_x_ge1 hlogb_4a_ge2 hq_le hq_pos (hprimeSum q χ hχ_prim hχ_ne x hx4 hqx)
    (abs_nonSquare_count_sub_half_le ha x hD hD₀)

private lemma add_one_le_two_pow (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ]
    omega

private lemma cube_le_two_pow {M : ℕ} (hM : 10 ≤ M) : M ^ 3 ≤ 2 ^ M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ' 2 k]
    have hk2 : 100 ≤ k ^ 2 := by nlinarith
    have hk3 : 10 * k ^ 2 ≤ k ^ 3 := by
      have : k ^ 3 = k * k ^ 2 := by ring
      nlinarith
    have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have hexp : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
      nlinarith
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

/-- **Lemma 11 (`lemma:density_prime`, `arxiv.tex:430-441`)**: Under the Generalized Riemann
Hypothesis (`DirichletGRH`), there exists an integer polynomial
$q \in \mathbb{N}[t]$ (in fact linear, hence $O(t^2)$) with $q(t) \ge 2$ for all $t$ such that
for every $t \in \mathbb{N}$ and every positive non-square integer $a \le 2^{2^t}$,
$d_a(2^{q(t)}) \ge \frac{1}{4}$. -/
theorem exists_poly_nonSquarePrimeDensity_ge_quarter_of_grh
    (hGRH : DirichletGRH) :
    ∃ q : Polynomial ℕ, (∀ t : ℕ, 2 ≤ q.eval t) ∧
      ∀ (t a : ℕ), 0 < a → ¬IsSquare a → a ≤ 2 ^ (2 ^ t) →
        (1 / 4 : ℝ) ≤ nonSquarePrimeDensity a ((2 : ℝ) ^ (q.eval t)) := by
  obtain ⟨C, hC, hdens⟩ := nonSquarePrimeDensity_sub_half_le_of_grh hGRH
  let M : ℕ := max 10 (Nat.ceil (120 * C) + 1)
  have hM10 : 10 ≤ M := le_max_left _ _
  have hMC : 120 * C ≤ (M : ℝ) := by
    have h1 : (Nat.ceil (120 * C) : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast le_max_right 10 (Nat.ceil (120 * C) + 1)
    linarith [Nat.le_ceil (120 * C)]
  let q : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C (2 * M)
  refine ⟨q, fun t ↦ ?_, fun t a ha hnsq ha_le ↦ ?_⟩
  · simp [q]; omega
  · set m : ℕ := q.eval t
    have hm_eq : m = 4 * t + 2 * M := by simp [m, q]
    set x : ℝ := (2 : ℝ) ^ m
    have hx2 : (2 : ℝ) ≤ x := by
      dsimp only [x]
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiff := hdens a ha hnsq x hx2
    have hlogx : Real.logb 2 x = (m : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    have hsqrtx : Real.sqrt x = ((2 : ℝ) ^ t) ^ 2 * (2 : ℝ) ^ M := by
      dsimp only [x]
      rw [hm_eq, show 4 * t + 2 * M = 2 * (2 * t + M) by omega, pow_mul',
        Real.sqrt_sq (by positivity), pow_add, pow_mul, ← pow_mul, mul_comm 2 t, pow_mul]
    have hlog4a : Real.logb 2 (4 * (a : ℝ)) ≤ (2 : ℝ) ^ t + 2 := by
      have h4a_le : 4 * (a : ℝ) ≤ (2 : ℝ) ^ ((2 ^ t + 2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, pow_add, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, mul_comm]
        have ha_r : (a : ℝ) ≤ (2 : ℝ) ^ (2 ^ t) := by exact_mod_cast ha_le
        linarith
      exact (Real.logb_le_logb_of_le one_lt_two (by positivity) h4a_le).trans_eq (by
        rw [Real.logb_rpow (by norm_num) (by norm_num)]; push_cast; ring)
    have ht_le : (t : ℝ) + 1 ≤ (2 : ℝ) ^ t := by exact_mod_cast add_one_le_two_pow t
    have hM_r : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM10
    have hq_le1 : (m : ℝ) ≤ 3 * (M : ℝ) * (2 : ℝ) ^ t := by
      rw [hm_eq]; push_cast
      nlinarith [ht_le, hM_r]
    have hq_le2 : Real.logb 2 (4 * (a : ℝ)) + 2 * (m : ℝ) ≤
        10 * (M : ℝ) * (2 : ℝ) ^ t := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      nlinarith [hlog4a, hq_le1, hM_r]
    have hM3_le : ((M : ℝ)) ^ 3 ≤ (2 : ℝ) ^ M := by exact_mod_cast cube_le_two_pow hM10
    have herr : C * (Real.logb 2 x / Real.sqrt x) *
        (Real.logb 2 (4 * (a : ℝ)) + 2 * Real.logb 2 x) ≤ 1 / 4 := by
      rw [hlogx, hsqrtx,
        show C * ((m : ℝ) / (((2 : ℝ) ^ t) ^ 2 * (2 : ℝ) ^ M)) *
            (Real.logb 2 (4 * (a : ℝ)) + 2 * (m : ℝ)) =
          (C * (m : ℝ) * (Real.logb 2 (4 * (a : ℝ)) + 2 * (m : ℝ))) /
            (((2 : ℝ) ^ t) ^ 2 * (2 : ℝ) ^ M) by ring,
        div_le_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ t) ^ 2 * (2 : ℝ) ^ M)]
      have hnum_le : C * ((m : ℝ) * (Real.logb 2 (4 * (a : ℝ)) + 2 * (m : ℝ))) ≤
          30 * C * (M : ℝ) ^ 2 * ((2 : ℝ) ^ t) ^ 2 := by
        have h1 : (m : ℝ) * (Real.logb 2 (4 * (a : ℝ)) + 2 * (m : ℝ)) ≤
            (3 * (M : ℝ) * (2 : ℝ) ^ t) * (10 * (M : ℝ) * (2 : ℝ) ^ t) :=
          mul_le_mul hq_le1 hq_le2 (by
            have : (0 : ℝ) ≤ Real.logb 2 (4 * (a : ℝ)) :=
              Real.logb_nonneg one_lt_two (by
                have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
                linarith)
            positivity) (by positivity)
        calc C * ((m : ℝ) * (Real.logb 2 (4 * (a : ℝ)) + 2 * (m : ℝ)))
            ≤ C * ((3 * (M : ℝ) * (2 : ℝ) ^ t) * (10 * (M : ℝ) * (2 : ℝ) ^ t)) :=
              mul_le_mul_of_nonneg_left h1 hC.le
          _ = 30 * C * (M : ℝ) ^ 2 * ((2 : ℝ) ^ t) ^ 2 := by ring
      have h30 : 30 * C * (M : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (M : ℝ) ^ 3 := by
        nlinarith [hMC, sq_nonneg (M : ℝ)]
      have h2t_sq : (0 : ℝ) ≤ ((2 : ℝ) ^ t) ^ 2 := by positivity
      calc C * (m : ℝ) * (Real.logb 2 (4 * (a : ℝ)) + 2 * (m : ℝ))
          = C * ((m : ℝ) * (Real.logb 2 (4 * (a : ℝ)) + 2 * (m : ℝ))) := by ring
        _ ≤ 30 * C * (M : ℝ) ^ 2 * ((2 : ℝ) ^ t) ^ 2 := hnum_le
        _ ≤ (1 / 4 : ℝ) * (M : ℝ) ^ 3 * ((2 : ℝ) ^ t) ^ 2 :=
            mul_le_mul_of_nonneg_right h30 h2t_sq
        _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ M * ((2 : ℝ) ^ t) ^ 2 := by
            nlinarith [hM3_le, h2t_sq]
        _ = 1 / 4 * (((2 : ℝ) ^ t) ^ 2 * (2 : ℝ) ^ M) := by ring
    linarith [(abs_le.mp hdiff).1]

/-- **Witness-prime count lower bound under GRH** (used by `SLPReduction.lean`): for the
polynomial $q$ of `exists_poly_nonSquarePrimeDensity_ge_quarter_of_grh`, every positive
non-square integer $a \le 2^{2^t}$ has at least $2^{q(t)} / (4 q(t))$ odd primes
$p < 2^{q(t)}$ with Jacobi symbol $J(a \mid p) = -1$. -/
theorem card_witness_primes_ge_of_grh (hGRH : DirichletGRH) :
    ∃ q : Polynomial ℕ, (∀ t : ℕ, 2 ≤ q.eval t) ∧
      ∀ (t a : ℕ), 0 < a → ¬IsSquare a → a ≤ 2 ^ (2 ^ t) →
        2 ^ (q.eval t) ≤
          4 * q.eval t *
            ((Finset.range (2 ^ (q.eval t))).filter
              (fun p ↦ p.Prime ∧ p ≠ 2 ∧ jacobiSym (a : ℤ) p = -1)).card := by
  classical
  obtain ⟨q, hq2, hdens⟩ := exists_poly_nonSquarePrimeDensity_ge_quarter_of_grh hGRH
  refine ⟨q, hq2, fun t a ha hnsq ha_le ↦ ?_⟩
  set m : ℕ := q.eval t
  have hm2 : 2 ≤ m := hq2 t
  have h4le : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
  have hpi : (2 ^ m : ℝ) / (m : ℝ) ≤ (Nat.primeCounting (2 ^ m) : ℝ) := by
    have hcheb := Chebyshev.pi_ge_of_four_le h4le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2m : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [hlog2m, Nat.cast_pow, Nat.cast_ofNat] at hcheb
    have hsimp : (2 : ℝ) ^ m * Real.log 2 / ((m : ℝ) * Real.log 2) = (2 : ℝ) ^ m / (m : ℝ) := by
      field_simp [hlog2_pos.ne']
    rwa [hsimp] at hcheb
  have hd := hdens t a ha hnsq ha_le
  rw [show ((2 : ℝ) ^ m) = ((2 ^ m : ℕ) : ℝ) by norm_num, nonSquarePrimeDensity_natCast] at hd
  have hpi_pos : (0 : ℝ) < (Nat.primeCounting (2 ^ m) : ℝ) :=
    lt_of_lt_of_le (by positivity) hpi
  have hcard_ns : (2 : ℝ) ^ m / (4 * (m : ℝ)) ≤
      ((@Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
        (Classical.decPred _) (Nat.primesLE (2 ^ m))).card : ℝ) := by
    have h1 := (le_div_iff₀ hpi_pos).mp hd
    calc (2 : ℝ) ^ m / (4 * (m : ℝ)) = (1 / 4) * ((2 : ℝ) ^ m / (m : ℝ)) := by ring
      _ ≤ (1 / 4) * (Nat.primeCounting (2 ^ m) : ℝ) := by gcongr
      _ ≤ _ := h1
  have hsub : @Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
      (Classical.decPred _) (Nat.primesLE (2 ^ m)) ⊆
      (Finset.range (2 ^ m)).filter
        (fun p ↦ p.Prime ∧ p ≠ 2 ∧ jacobiSym (a : ℤ) p = -1) := by
    intro p hp
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hp
    rw [Finset.mem_filter]
    obtain ⟨hp_le, hndvd, hnsq_p⟩ := hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp_le
    have hp_ne2 : p ≠ 2 := fun h2 ↦ hndvd (by rw [h2]; exact ⟨2 * a, by ring⟩)
    have hlt : p < 2 ^ m := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have h2dvd : 2 ∣ p := by
        rw [heq]; exact dvd_pow_self 2 (by omega)
      exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h2dvd).symm
    have : Fact p.Prime := ⟨hprime⟩
    have hJ : jacobiSym (a : ℤ) p = -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
      simpa using hnsq_p
    exact ⟨Finset.mem_range.mpr hlt, hprime, hp_ne2, hJ⟩
  have hle_r : (2 : ℝ) ^ m ≤
      (4 * (m : ℝ)) * (((Finset.range (2 ^ m)).filter
        (fun p ↦ p.Prime ∧ p ≠ 2 ∧ jacobiSym (a : ℤ) p = -1)).card : ℝ) := by
    have hcard_le : ((@Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
        (Classical.decPred _) (Nat.primesLE (2 ^ m))).card : ℝ) ≤
        (((Finset.range (2 ^ m)).filter
          (fun p ↦ p.Prime ∧ p ≠ 2 ∧ jacobiSym (a : ℤ) p = -1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hm_pos : (0 : ℝ) < 4 * (m : ℝ) := by positivity
    exact (div_le_iff₀ hm_pos).mp (hcard_ns.trans hcard_le) |>.trans_eq (by ring)
  exact_mod_cast hle_r

end Papers.arxiv_2304_13605

