module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Elijah Lippmann, Kevin J. McGown,
   "The counting function for Elkies primes", arXiv:2311.17231,
   https://arxiv.org/abs/2311.17231, DOI: https://doi.org/10.1016/j.jnt.2024.12.009. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2311_17231.Defs

import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.DirichletExplicitFormula
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Theorem 2: Conditional Asymptotic for the Elkies Prime Counting Function

Assuming the Generalized Riemann Hypothesis (GRH), this module proves Theorem 2 of Lippmann and
McGown (`arXiv:2311.17231`, Section 4): for every curve `E` over a finite field `F` of cardinality
`q = Nat.card F` with `elkiesDiscr E ≠ 0`,
`N_E(X) = π(X) / 2 + O(√X (log (q X))^2 / log X)` uniformly in `E`, `F`, and `X ≥ 2`, and
consequently `N_E(X) ~ π(X) / 2` as `X → ∞`.

## Main declarations

* `thetaTwist`, `primeCharSum`: prime-only character-twisted Chebyshev theta sum and unweighted
  prime character sum.
* `exists_norm_thetaTwist_le_of_grh`: GRH bound `‖∑_{p ≤ X} χ(p) log p‖ ≤ C √X (log (m X))^2`
  (Murty Exercise 7.4.9 / Equation `\label{E:bound}`), derived from the truncated explicit formula
  and unit-band zero count.
* `primeCharSum_eq_thetaTwist_div_log_add_integral`: partial summation identity expressing
  `∑_{p ≤ X} χ(p)` in terms of `thetaTwist χ`.
* `integral_one_div_sqrt_mul_log_sq_le`: elementary upper bound on
  `∫_2^X dt / (√t (log t)^2)` of order `√X / log X`.
* `exists_norm_primeCharSum_le_of_grh`: GRH bound
  `‖∑_{p ≤ X} χ(p)‖ ≤ C √X (log (m X))^2 / log X`.
* `elkiesCounting_sub_half_primeCounting_bound`: uniform conditional error bound for
  `|N_E(X) - π(⌊X⌋₊) / 2|` over all finite fields `F` and curves `E` with `elkiesDiscr E ≠ 0`.
* `elkiesCounting_isBigO`, `elkiesCountingLt_isBigO`,
  `elkiesCounting_isEquivalent_half_primeCounting`,
  `elkiesCountingLt_isEquivalent_half_primeCounting`: Theorem 2 in big-O form and its
  asymptotic equivalence corollary `N_E(X) ~ π(X) / 2`.

## Source correspondence

* `arXiv:2311.17231`, `elkies_primes_paper_to_submit_AMS.tex`: Section 1 (`\label{T:2}`, lines
  125--136) and Section 4 (lines 529--606).

## Formalization notes

* Section 4 (lines 544--566) omits the `O(ω(m))` contributions from primes dividing
  `m = |t_E^2 - 4 q|` (both in `a_E(X)` where `(D / ℓ) = 0` and in passing from `χ_E` to its
  inducing primitive character `χ`), and line 581 invokes `X < m` when bounding `log (t m)`. Here
  every prime-divisor discrepancy is accounted for explicitly via `ω(m) ≤ log m / log 2` and
  `log (t m) ≤ log (m X)` holds for all `t ∈ [2, X]` without assuming `X < m`.
-/

public section

open Complex Real Filter Finset Asymptotics
open scoped ArithmeticFunction

namespace Papers.arxiv_2311_17231

/-! ### 1. Prime Character Sums and Elementary Helpers -/

/-- The prime-only character-twisted Chebyshev sum `∑_{p ≤ X} χ(p) log p`. -/
noncomputable def thetaTwist {m : ℕ} (χ : DirichletCharacter ℂ m) (X : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ)

/-- Definitional expansion of `thetaTwist`. -/
theorem thetaTwist_def {m : ℕ} (χ : DirichletCharacter ℂ m) (X : ℝ) :
    thetaTwist χ X = ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ) := by
  rfl

/-- The unweighted prime character sum `∑_{p ≤ X} χ(p)`. -/
noncomputable def primeCharSum {m : ℕ} (χ : DirichletCharacter ℂ m) (X : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, χ p

/-- Definitional expansion of `primeCharSum`. -/
theorem primeCharSum_def {m : ℕ} (χ : DirichletCharacter ℂ m) (X : ℝ) :
    primeCharSum χ X = ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, χ p := by
  rfl

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  linarith [Finset.sum_nonneg fun x (_ : x ∈ s₁ ∩ s₂) ↦ hf x]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (by gcongr)

private lemma sum_inv_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hns_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hns_pos hn_pos)
    rw [Real.log_div hns_pos.ne' hn_pos.ne', inv_div] at hlog
    have hdiff : (1 : ℝ) - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith

private lemma one_le_log_mul_of_three_le {m : ℕ} {X : ℝ} (hm : 3 ≤ m) (hX : 2 ≤ X) :
    (1 : ℝ) ≤ Real.log ((m : ℝ) * X) := by
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9]))

private lemma log_mul_le_two_mul_log_mul {m : ℕ} {X u : ℝ} (hm : 3 ≤ m) (hX : 2 ≤ X)
    (hu0 : 0 < u) (hu : u ≤ 3 * X) :
    Real.log ((m : ℝ) * u) ≤ 2 * Real.log ((m : ℝ) * X) := by
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmX3 : (3 : ℝ) ≤ (m : ℝ) * X := by nlinarith
  have hle : (m : ℝ) * u ≤ ((m : ℝ) * X) ^ (2 : ℕ) := by
    calc (m : ℝ) * u ≤ (m : ℝ) * (3 * X) := by gcongr
      _ = 3 * ((m : ℝ) * X) := by ring
      _ ≤ ((m : ℝ) * X) * ((m : ℝ) * X) := by nlinarith
      _ = ((m : ℝ) * X) ^ (2 : ℕ) := by ring
  exact (Real.log_le_log (by positivity) hle).trans_eq (by rw [Real.log_pow]; ring)

private lemma norm_psiTwist_sub_thetaTwist_le {m : ℕ}
    (χ : DirichletCharacter ℂ m) (X : ℝ) :
    ‖Chebyshev.psiTwist χ X - thetaTwist χ X‖ ≤ Chebyshev.psi X - Chebyshev.theta X := by
  have htheta_eq : thetaTwist χ X =
      ∑ p ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime,
        (ArithmeticFunction.vonMangoldt p : ℂ) * χ p := by
    rw [thetaTwist_def]
    refine Finset.sum_congr ?_ fun p hp ↦ ?_
    · ext p
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
      exact ⟨fun ⟨hle, hp⟩ ↦ ⟨⟨hp.pos, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩⟩
    · rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2, mul_comm]
  rw [Chebyshev.psiTwist_def, htheta_eq,
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.Ioc 0 ⌊X⌋₊) (p := Nat.Prime),
    add_sub_cancel_left, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_mul_of_nonneg_left (χ.norm_le_one _)
    ArithmeticFunction.vonMangoldt_nonneg).trans_eq (mul_one _)

/-! ### 2. GRH Bound for `thetaTwist` (Murty Exercise 7.4.9 / Eq. `\label{E:bound}`) -/

/-- Under `χ.RiemannHypothesis`, the sum `∑_{|Im ρ| ≤ X} m_ρ / ‖ρ‖` over nontrivial zeros of
`L(s, χ)` is `O((log (m X))^2)`. -/
private lemma sum_zeroOrder_div_norm_le_of_rh {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hne : χ ≠ 1) (hRH : χ.RiemannHypothesis) {C_z : ℝ} (hC_z : 0 < C_z)
    (hcnt : ∀ T : ℝ, (DirichletCharacter.dirichletZeroCount χ (T - 1) (T + 1) : ℝ) ≤
      C_z * Real.log ((m : ℝ) * (|T| + 4)))
    {X : ℝ} (hX : 2 ≤ X) :
    (∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
      4 * C_z * Real.log ((m : ℝ) * X)) ∧
    (∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-X) X,
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
      12 * C_z * (Real.log ((m : ℝ) * X)) ^ 2) := by
  classical
  have hm3 : 3 ≤ m := DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hlog1 : (1 : ℝ) ≤ Real.log ((m : ℝ) * X) := one_le_log_mul_of_three_le hm3 hX
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) * X) := by linarith
  have hterm_nn : ∀ ρ : ℂ, 0 ≤ (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ :=
    fun _ ↦ by positivity
  have hband0 : ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
      (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
      4 * C_z * Real.log ((m : ℝ) * X) := by
    have h0 := hcnt 0; simp only [zero_sub, zero_add, abs_zero] at h0
    have hlog4 := log_mul_le_two_mul_log_mul hm3 hX (by norm_num : (0 : ℝ) < 4) (by linarith)
    calc ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
            2 * (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          obtain ⟨hL, h0', h1', _, _⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
          have hnorm : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
            have h := Complex.abs_re_le_norm ρ
            rwa [hRH ρ h0' h1' hL, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hnorm).trans_eq
            (by ring)
      _ = 2 * (DirichletCharacter.dirichletZeroCount χ (-1) 1 : ℝ) := by
          rw [← Finset.mul_sum, DirichletCharacter.dirichletZeroCount_def, Nat.cast_sum]
      _ ≤ 2 * (C_z * (2 * Real.log ((m : ℝ) * X))) := by nlinarith
      _ = 4 * C_z * Real.log ((m : ℝ) * X) := by ring
  refine ⟨hband0, ?_⟩
  have hband_sub : ∀ (a b T d : ℝ), 0 < d → T - 1 ≤ a → b ≤ T + 1 → |T| ≤ X →
      (∀ y : ℝ, a ≤ y → y ≤ b → d ≤ |y|) →
      ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ a b,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
        2 * C_z * Real.log ((m : ℝ) * X) * (1 / d) := by
    intro a b T d hd ha hb hTX hdist
    have hsub : DirichletCharacter.dirichletZeroFinset χ a b ⊆
        DirichletCharacter.dirichletZeroFinset χ (T - 1) (T + 1) := fun ρ hρ ↦ by
      obtain ⟨hL, h0, h1, hlo, hhi⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
      exact (DirichletCharacter.mem_dirichletZeroFinset hne).mpr
        ⟨hL, h0, h1, ha.trans hlo, hhi.trans hb⟩
    have hlogT := log_mul_le_two_mul_log_mul hm3 hX (by linarith [abs_nonneg T] : 0 < |T| + 4)
      (by linarith)
    calc ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ a b,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ a b,
            (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / d :=
          Finset.sum_le_sum fun ρ hρ ↦ by
            obtain ⟨_, _, _, hlo, hhi⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd
              ((hdist ρ.im hlo hhi).trans (Complex.abs_im_le_norm ρ))
      _ = (∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ a b,
            (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ)) * (1 / d) := by
          rw [← Finset.sum_div, div_eq_mul_one_div]
      _ ≤ (DirichletCharacter.dirichletZeroCount χ (T - 1) (T + 1) : ℝ) * (1 / d) := by
          gcongr
          rw [DirichletCharacter.dirichletZeroCount_def, Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ (C_z * (2 * Real.log ((m : ℝ) * X))) * (1 / d) := by
          gcongr; exact (hcnt T).trans (by gcongr)
      _ = 2 * C_z * Real.log ((m : ℝ) * X) * (1 / d) := by ring
  set B : ℕ → Finset ℂ := fun k ↦
    DirichletCharacter.dirichletZeroFinset χ (k : ℝ) ((k : ℝ) + 1) ∪
      DirichletCharacter.dirichletZeroFinset χ (-((k : ℝ) + 1)) (-(k : ℝ))
  have hcov : DirichletCharacter.dirichletZeroFinset χ (-X) X ⊆
      DirichletCharacter.dirichletZeroFinset χ (-1) 1 ∪ (Finset.Icc 1 ⌊X⌋₊).biUnion B := by
    intro ρ hρ
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
    rw [Finset.mem_union]
    by_cases him : |ρ.im| ≤ 1
    · exact Or.inl ((DirichletCharacter.mem_dirichletZeroFinset hne).mpr
        ⟨hL, h0, h1, (abs_le.mp him).1, (abs_le.mp him).2⟩)
    · right; rw [Finset.mem_biUnion]; push Not at him
      rcases lt_or_gt_of_ne (show ρ.im ≠ 0 from
        fun h0' ↦ by rw [h0', abs_zero] at him; linarith) with hneg | hpos
      · have hgt : 1 < -ρ.im := by rwa [abs_of_neg hneg] at him
        refine ⟨⌊-ρ.im⌋₊, Finset.mem_Icc.mpr ⟨(Nat.one_le_floor_iff _).mpr hgt.le,
          Nat.floor_mono (by linarith)⟩, Finset.mem_union.mpr (Or.inr ?_)⟩
        exact (DirichletCharacter.mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1,
          by linarith [Nat.lt_floor_add_one (-ρ.im)],
          by linarith [Nat.floor_le (by linarith : 0 ≤ -ρ.im)]⟩
      · have hgt : 1 < ρ.im := by rwa [abs_of_pos hpos] at him
        refine ⟨⌊ρ.im⌋₊, Finset.mem_Icc.mpr ⟨(Nat.one_le_floor_iff _).mpr hgt.le,
          Nat.floor_mono hhi⟩, Finset.mem_union.mpr (Or.inl ?_)⟩
        exact (DirichletCharacter.mem_dirichletZeroFinset hne).mpr
          ⟨hL, h0, h1, Nat.floor_le hpos.le, (Nat.lt_floor_add_one ρ.im).le⟩
  have hband_k : ∀ k ∈ Finset.Icc 1 ⌊X⌋₊,
      ∑ ρ ∈ B k, (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
        4 * C_z * Real.log ((m : ℝ) * X) * (1 / (k : ℝ)) := by
    intro k hk
    obtain ⟨hk1, hkX⟩ := Finset.mem_Icc.mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_le : (k : ℝ) ≤ X := (Nat.cast_le.mpr hkX).trans (Nat.floor_le (by linarith))
    have hp := hband_sub (k : ℝ) ((k : ℝ) + 1) (k : ℝ) (k : ℝ) hk_pos (by linarith) le_rfl
      (by rwa [abs_of_pos hk_pos]) fun y ha _ ↦ ha.trans (le_abs_self y)
    have hn := hband_sub (-((k : ℝ) + 1)) (-(k : ℝ)) (-(k : ℝ)) (k : ℝ) hk_pos (by linarith)
      (by linarith) (by rwa [abs_neg, abs_of_pos hk_pos])
      fun y _ hb ↦ (by linarith : (k : ℝ) ≤ -y).trans (neg_le_abs y)
    exact (sum_union_le_of_nonneg hterm_nn).trans (by linarith)
  have hfl_ge1 : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff X).mpr (by linarith)
  have hharm : ∑ k ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.log ((m : ℝ) * X) := by
    have hfl_pos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊X⌋₊)
    have hlog_fl : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log ((m : ℝ) * X) :=
      Real.log_le_log hfl_pos ((Nat.floor_le (by linarith)).trans (by nlinarith))
    linarith [sum_inv_Icc_le_one_add_log hfl_ge1]
  have hlog_sq : Real.log ((m : ℝ) * X) ≤ (Real.log ((m : ℝ) * X)) ^ 2 := by nlinarith
  calc ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-X) X,
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖
      ≤ ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1 ∪
          (Finset.Icc 1 ⌊X⌋₊).biUnion B,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun ρ _ _ ↦ hterm_nn ρ
    _ ≤ 4 * C_z * Real.log ((m : ℝ) * X) +
        ∑ k ∈ Finset.Icc 1 ⌊X⌋₊, 4 * C_z * Real.log ((m : ℝ) * X) * (1 / (k : ℝ)) := by
        refine (sum_union_le_of_nonneg hterm_nn).trans ?_
        gcongr
        exact (sum_biUnion_le_of_nonneg _ _ hterm_nn).trans (Finset.sum_le_sum hband_k)
    _ = 4 * C_z * Real.log ((m : ℝ) * X) +
        4 * C_z * Real.log ((m : ℝ) * X) * ∑ k ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * C_z * (Real.log ((m : ℝ) * X)) ^ 2 +
        4 * C_z * Real.log ((m : ℝ) * X) * (2 * Real.log ((m : ℝ) * X)) := by gcongr
    _ = 12 * C_z * (Real.log ((m : ℝ) * X)) ^ 2 := by ring

/-- Uniform GRH bound for prime-weighted Dirichlet character sums: there exists an absolute
constant `C > 0` such that for every primitive non-principal character `χ : DirichletCharacter ℂ m`
satisfying `χ.RiemannHypothesis` and every `X ≥ 2`,
`‖∑_{p ≤ X} χ(p) log p‖ ≤ C √X (log (m X))^2`. -/
theorem exists_norm_thetaTwist_le_of_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ ≠ 1 → χ.RiemannHypothesis → ∀ X : ℝ, 2 ≤ X →
        ‖∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ)‖ ≤
          C * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 := by
  obtain ⟨C_ef, hC_ef, hef⟩ := DirichletCharacter.exists_psiTwist_truncated_explicit_formula
  obtain ⟨C_z, hC_z, hcnt⟩ := DirichletCharacter.exists_dirichletZeroCount_unit_band_le
  obtain ⟨C_pt, hpt⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set C_pt' : ℝ := max C_pt 0
  set C : ℝ := C_ef * (3 + 4 * C_z) + 12 * C_z + C_pt'
  refine ⟨C, by positivity, fun m _ χ hχ hne hRH X hX ↦ ?_⟩
  have hm3 : 3 ≤ m := DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hX_pos : 0 < X := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log ((m : ℝ) * X) := one_le_log_mul_of_three_le hm3 hX
  have hlog_sq1 : (1 : ℝ) ≤ (Real.log ((m : ℝ) * X)) ^ 2 := by nlinarith
  have hlog_le_sq : Real.log ((m : ℝ) * X) ≤ (Real.log ((m : ℝ) * X)) ^ 2 := by nlinarith
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt X := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ X)
  obtain ⟨hband0, hbandX⟩ := sum_zeroOrder_div_norm_le_of_rh hne hRH hC_z (hcnt χ hχ hne) hX
  have hEF := hef m χ hχ hne X X hX hX le_rfl
  rw [div_self hX_pos.ne', one_mul] at hEF
  have hlogX_le : Real.log X ≤ Real.log ((m : ℝ) * X) := Real.log_le_log hX_pos (by nlinarith)
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) * X) :=
    Real.log_le_log (by linarith) (by nlinarith)
  set Z : ℂ := ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-X) X,
    (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * ((X : ℂ) ^ ρ / ρ)
  have hEF_bd : ‖Chebyshev.psiTwist χ X + Z‖ ≤
      C_ef * (3 + 4 * C_z) * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 := by
    have hinner : Real.log X + Real.log (m : ℝ) +
        ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ +
        (Real.log ((m : ℝ) * X)) ^ 2 ≤ (3 + 4 * C_z) * (Real.log ((m : ℝ) * X)) ^ 2 := by
      nlinarith
    calc ‖Chebyshev.psiTwist χ X + Z‖
        ≤ C_ef * ((3 + 4 * C_z) * (Real.log ((m : ℝ) * X)) ^ 2) :=
          hEF.trans (mul_le_mul_of_nonneg_left hinner hC_ef.le)
      _ = C_ef * (3 + 4 * C_z) * 1 * (Real.log ((m : ℝ) * X)) ^ 2 := by ring
      _ ≤ C_ef * (3 + 4 * C_z) * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 := by gcongr
  have hzero_bd : ‖Z‖ ≤ 12 * C_z * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 := by
    calc ‖Z‖
        ≤ ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-X) X,
            (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) * (Real.sqrt X / ‖ρ‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
          obtain ⟨hL, h0, h1, _, _⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
          rw [norm_mul, norm_div, Complex.norm_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hRH ρ h0 h1 hL, ← Real.sqrt_eq_rpow]
      _ = Real.sqrt X * ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-X) X,
            (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Real.sqrt X * (12 * C_z * (Real.log ((m : ℝ) * X)) ^ 2) := by gcongr
      _ = 12 * C_z * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 := by ring
  have hpt_bd : ‖Chebyshev.psiTwist χ X - thetaTwist χ X‖ ≤
      C_pt' * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 := by
    calc ‖Chebyshev.psiTwist χ X - thetaTwist χ X‖
        ≤ C_pt * Real.sqrt X := (norm_psiTwist_sub_thetaTwist_le χ X).trans (hpt X)
      _ ≤ C_pt' * Real.sqrt X * 1 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg X)
      _ ≤ C_pt' * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 := by gcongr
  change ‖thetaTwist χ X‖ ≤ C * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2
  rw [show thetaTwist χ X =
    (Chebyshev.psiTwist χ X + Z) - Z - (Chebyshev.psiTwist χ X - thetaTwist χ X) by ring]
  have htri : ‖(Chebyshev.psiTwist χ X + Z) - Z - (Chebyshev.psiTwist χ X - thetaTwist χ X)‖ ≤
      ‖Chebyshev.psiTwist χ X + Z‖ + ‖Z‖ + ‖Chebyshev.psiTwist χ X - thetaTwist χ X‖ :=
    (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  dsimp only [C]; linarith

/-! ### 3. Partial Summation and Elementary Integral Bound -/

/-- Partial summation identity expressing `primeCharSum χ X` in terms of `thetaTwist χ` for
`X ≥ 2`. -/
theorem primeCharSum_eq_thetaTwist_div_log_add_integral {m : ℕ}
    (χ : DirichletCharacter ℂ m) {X : ℝ} (hX : 2 ≤ X) :
    primeCharSum χ X =
      thetaTwist χ X / (Real.log X : ℂ) +
        ∫ t in (2 : ℝ)..X, thetaTwist χ t / ((t * (Real.log t) ^ 2 : ℝ) : ℂ) := by
  let c : ℕ → ℂ := fun n ↦ if n.Prime then χ n * (Real.log n : ℂ) else 0
  let f : ℝ → ℂ := fun t ↦ (((Real.log t)⁻¹ : ℝ) : ℂ)
  have hIcc_eq : ∀ y : ℝ, ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, c k = thetaTwist χ y := fun y ↦ by
    rw [thetaTwist_def, Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) X,
      HasDerivAt f (((-(t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)) t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hreal : HasDerivAt (fun u : ℝ ↦ (Real.log u)⁻¹) (-(t * (Real.log t) ^ 2)⁻¹) t := by
      convert (Real.hasDerivAt_log ht_pos.ne').inv hlog_ne using 1
      field_simp [ht_pos.ne', hlog_ne]
    exact hreal.ofReal_comp
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (2 : ℝ) X) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (((-(t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)))
        (Set.Icc (2 : ℝ) X) :=
      Complex.continuous_ofReal.comp_continuousOn <| ContinuousOn.neg <| ContinuousOn.inv₀
        (continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht ↦
          (by linarith [ht.1] : t ≠ 0)).pow 2))
        fun t ht ↦ mul_ne_zero (by linarith [ht.1])
          (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
    exact hcont.integrableOn_Icc.congr_fun
      (fun t ht ↦ (hderiv t ht).deriv.symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c (f := f)
    (by simp [c]) (by simp [c]) X (fun t ht ↦ (hderiv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, f (k : ℝ) * c k = primeCharSum χ X := by
    rw [primeCharSum_def, Finset.sum_filter]
    refine Finset.sum_congr (by ext k; simp) fun k _ ↦ ?_
    dsimp only [c, f]
    split_ifs with hk
    · have hlog_ne : (Real.log (k : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      rw [Complex.ofReal_inv]; field_simp [hlog_ne]
    · simp
  rw [hlhs, hIcc_eq X, ← intervalIntegral.integral_of_le hX] at habel
  have hint_eq : ∫ t in (2 : ℝ)..X, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -(∫ t in (2 : ℝ)..X, thetaTwist χ t / ((t * (Real.log t) ^ 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hX] at ht
    rw [(hderiv t ht).deriv, hIcc_eq t]
    push_cast; ring
  rw [hint_eq, sub_neg_eq_add] at habel
  rw [habel]
  dsimp only [f]
  rw [Complex.ofReal_inv, div_eq_inv_mul]

private lemma intervalIntegrable_inv_sqrt_mul_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / (Real.sqrt t * (Real.log t) ^ 2))
      MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  refine continuousOn_const.div ?_ fun t ht ↦ ?_
  · exact Real.continuous_sqrt.continuousOn.mul
      ((Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : t ≠ 0)).pow 2)
  · exact mul_ne_zero (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'
      (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')

private lemma integral_one_div_sqrt_mul_log_sq_subinterval {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / (Real.sqrt t * (Real.log t) ^ 2) ≤
      2 * Real.sqrt b / (Real.log a) ^ 2 := by
  have ha_pos : 0 < a := by linarith
  have hcont_inv_sqrt : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / Real.sqrt t) (Set.Icc a b) :=
    continuousOn_const.div Real.continuous_sqrt.continuousOn
      fun t ht ↦ (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'
  have hmono : ∫ t in a..b, (1 : ℝ) / (Real.sqrt t * (Real.log t) ^ 2) ≤
      ∫ t in a..b, (1 : ℝ) / (Real.log a) ^ 2 * (1 / Real.sqrt t) := by
    refine intervalIntegral.integral_mono_on hab (intervalIntegrable_inv_sqrt_mul_log_sq ha hab)
      ((continuousOn_const.mul hcont_inv_sqrt).intervalIntegrable_of_Icc hab) fun t ht ↦ ?_
    have hlog_a : 0 < Real.log a := Real.log_pos ha
    have hlog_le : Real.log a ≤ Real.log t := Real.log_le_log ha_pos ht.1
    have hsq_le : (Real.log a) ^ 2 ≤ (Real.log t) ^ 2 := by gcongr
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith [ht.1])
    calc (1 : ℝ) / (Real.sqrt t * (Real.log t) ^ 2)
        ≤ (1 : ℝ) / (Real.sqrt t * (Real.log a) ^ 2) := by gcongr
      _ = (1 : ℝ) / (Real.log a) ^ 2 * (1 / Real.sqrt t) := by ring
  have hftc : ∫ t in a..b, (1 : ℝ) / Real.sqrt t = 2 * Real.sqrt b - 2 * Real.sqrt a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ 2 * Real.sqrt t)
      (fun t ht ↦ ?_) (hcont_inv_sqrt.intervalIntegrable_of_Icc hab)
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    convert (Real.hasDerivAt_sqrt ht_pos.ne').const_mul 2 using 1
    have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    field_simp [hsq_ne]
  calc ∫ t in a..b, (1 : ℝ) / (Real.sqrt t * (Real.log t) ^ 2)
      ≤ (1 : ℝ) / (Real.log a) ^ 2 * (2 * Real.sqrt b - 2 * Real.sqrt a) := by
        rwa [intervalIntegral.integral_const_mul, hftc] at hmono
    _ ≤ (1 : ℝ) / (Real.log a) ^ 2 * (2 * Real.sqrt b) := by gcongr; linarith [Real.sqrt_nonneg a]
    _ = 2 * Real.sqrt b / (Real.log a) ^ 2 := by ring

/-- Elementary integral bound: for every `X ≥ 2`,
`∫_2^X dt / (√t (log t)^2) ≤ (8 / (log 2)^2 + 8 / log 2) * (√X / log X)`. -/
theorem integral_one_div_sqrt_mul_log_sq_le {X : ℝ} (hX : 2 ≤ X) :
    ∫ t in (2 : ℝ)..X, (1 : ℝ) / (Real.sqrt t * (Real.log t) ^ 2) ≤
      (8 / (Real.log 2) ^ 2 + 8 / Real.log 2) * (Real.sqrt X / Real.log X) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log X := Real.log_le_log zero_lt_two hX
  rcases le_or_gt X 4 with hle4 | hgt4
  · have hlogX_le : Real.log X ≤ 2 * Real.log 2 := by
      calc Real.log X ≤ Real.log (2 ^ (2 : ℕ)) :=
            Real.log_le_log (by linarith) (by norm_num; exact hle4)
        _ = 2 * Real.log 2 := by rw [Real.log_pow]; ring
    have hinv : 1 / Real.log 2 ≤ 2 / Real.log X := by rw [div_le_div_iff₀ hlog2 hlogX]; linarith
    calc ∫ t in (2 : ℝ)..X, (1 : ℝ) / (Real.sqrt t * (Real.log t) ^ 2)
        ≤ 2 * Real.sqrt X / (Real.log 2) ^ 2 :=
          integral_one_div_sqrt_mul_log_sq_subinterval one_lt_two hX
      _ = (2 / Real.log 2) * (1 / Real.log 2) * Real.sqrt X := by ring
      _ ≤ (2 / Real.log 2) * (2 / Real.log X) * Real.sqrt X := by gcongr
      _ = (4 / Real.log 2) * (Real.sqrt X / Real.log X) := by ring
      _ ≤ (8 / (Real.log 2) ^ 2 + 8 / Real.log 2) * (Real.sqrt X / Real.log X) := by
          gcongr
          have h48 : 4 / Real.log 2 ≤ 8 / Real.log 2 := by gcongr; norm_num
          linarith [show (0 : ℝ) ≤ 8 / (Real.log 2) ^ 2 by positivity]
  · have hsqrt_ge2 : 2 ≤ Real.sqrt X := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hsqrt_leX : Real.sqrt X ≤ X := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_sqrt_mul_log_sq one_lt_two hsqrt_ge2)
      (intervalIntegrable_inv_sqrt_mul_log_sq (by linarith) hsqrt_leX)]
    have hI1 := integral_one_div_sqrt_mul_log_sq_subinterval one_lt_two hsqrt_ge2
    have hI2 := integral_one_div_sqrt_mul_log_sq_subinterval (by linarith : 1 < Real.sqrt X)
      hsqrt_leX
    set u : ℝ := Real.sqrt (Real.sqrt X)
    have hu_sq : u ^ 2 = Real.sqrt X := Real.sq_sqrt (Real.sqrt_nonneg X)
    have hu_fourth : u ^ (4 : ℕ) = X := by
      calc u ^ (4 : ℕ) = (u ^ 2) ^ 2 := by ring
        _ = X := by rw [hu_sq, Real.sq_sqrt (by linarith)]
    have hlog_u : Real.log X ≤ 4 * u := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < Real.sqrt X))
      have h4 : Real.log X = 4 * Real.log u := by rw [← hu_fourth, Real.log_pow]; ring
      linarith
    have hu_div : u ≤ 4 * (Real.sqrt X / Real.log X) := by
      rw [← mul_div_assoc, le_div_iff₀ hlogX]
      calc u * Real.log X ≤ u * (4 * u) := by gcongr
        _ = 4 * u ^ 2 := by ring
        _ = 4 * Real.sqrt X := by rw [hu_sq]
    have hterm1 : 2 * u / (Real.log 2) ^ 2 ≤
        (8 / (Real.log 2) ^ 2) * (Real.sqrt X / Real.log X) := by
      calc 2 * u / (Real.log 2) ^ 2
          ≤ 2 * (4 * (Real.sqrt X / Real.log X)) / (Real.log 2) ^ 2 := by gcongr
        _ = (8 / (Real.log 2) ^ 2) * (Real.sqrt X / Real.log X) := by ring
    have hterm2 : 2 * Real.sqrt X / (Real.log (Real.sqrt X)) ^ 2 ≤
        (8 / Real.log 2) * (Real.sqrt X / Real.log X) := by
      rw [Real.log_sqrt (by linarith)]
      have hinv : 1 / Real.log X ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hlog2 hlog2_le
      calc 2 * Real.sqrt X / (Real.log X / 2) ^ 2
          = 8 * (1 / Real.log X) * (Real.sqrt X / Real.log X) := by
            field_simp [hlogX.ne']; ring
        _ ≤ 8 * (1 / Real.log 2) * (Real.sqrt X / Real.log X) := by gcongr
        _ = (8 / Real.log 2) * (Real.sqrt X / Real.log X) := by ring
    linarith

/-! ### 4. GRH Bound for `primeCharSum` -/

/-- **GRH bound for unweighted prime character sums**: there exists an absolute constant `C > 0`
such that for every primitive non-principal character `χ : DirichletCharacter ℂ m` satisfying
`χ.RiemannHypothesis` and every `X ≥ 2`,
`‖∑_{p ≤ X} χ(p)‖ ≤ C √X (log (m X))^2 / log X`. -/
theorem exists_norm_primeCharSum_le_of_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ ≠ 1 → χ.RiemannHypothesis → ∀ X : ℝ, 2 ≤ X →
        ‖∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, χ p‖ ≤
          C * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 / Real.log X := by
  obtain ⟨C_θ, hC_θ, hθ⟩ := exists_norm_thetaTwist_le_of_grh
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_int : ℝ := 8 / (Real.log 2) ^ 2 + 8 / Real.log 2
  refine ⟨C_θ * (1 + C_int), by positivity, fun m _ χ hχ hne hRH X hX ↦ ?_⟩
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  change ‖primeCharSum χ X‖ ≤ _
  rw [primeCharSum_eq_thetaTwist_div_log_add_integral χ hX]
  have hterm1 : ‖thetaTwist χ X / (Real.log X : ℂ)‖ ≤
      C_θ * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 / Real.log X := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogX]
    exact div_le_div_of_nonneg_right (hθ m χ hχ hne hRH X hX) hlogX.le
  have hnorm_le : ‖∫ t in (2 : ℝ)..X, thetaTwist χ t / ((t * (Real.log t) ^ 2 : ℝ) : ℂ)‖ ≤
      ∫ t in (2 : ℝ)..X, (C_θ * (Real.log ((m : ℝ) * X)) ^ 2) *
        ((1 : ℝ) / (Real.sqrt t * (Real.log t) ^ 2)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hX ?_
      ((intervalIntegrable_inv_sqrt_mul_log_sq one_lt_two hX).const_mul _)
    filter_upwards with t ht
    have ht2 : 2 ≤ t := ht.1.le
    have ht_pos : 0 < t := by linarith
    have hden_pos : 0 < t * (Real.log t) ^ 2 :=
      mul_pos ht_pos (sq_pos_of_pos (Real.log_pos (by linarith)))
    have hlog_mt_nn : 0 ≤ Real.log ((m : ℝ) * t) := Real.log_nonneg (by nlinarith)
    have hlog_mt_le : Real.log ((m : ℝ) * t) ≤ Real.log ((m : ℝ) * X) :=
      Real.log_le_log (by positivity) (by gcongr; exact ht.2)
    have hsq_le : (Real.log ((m : ℝ) * t)) ^ 2 ≤ (Real.log ((m : ℝ) * X)) ^ 2 := by gcongr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    calc ‖thetaTwist χ t‖ / (t * (Real.log t) ^ 2)
        ≤ (C_θ * Real.sqrt t * (Real.log ((m : ℝ) * t)) ^ 2) / (t * (Real.log t) ^ 2) :=
          div_le_div_of_nonneg_right (hθ m χ hχ hne hRH t ht2) hden_pos.le
      _ ≤ (C_θ * Real.sqrt t * (Real.log ((m : ℝ) * X)) ^ 2) / (t * (Real.log t) ^ 2) := by gcongr
      _ = (C_θ * (Real.log ((m : ℝ) * X)) ^ 2) *
            ((1 : ℝ) / (Real.sqrt t * (Real.log t) ^ 2)) := by
          have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
          have hl_ne : (Real.log t) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
          field_simp [ht_pos.ne', hst_ne, hl_ne]
          rw [Real.sq_sqrt ht_pos.le]; ring
  have hterm2 : ‖∫ t in (2 : ℝ)..X, thetaTwist χ t / ((t * (Real.log t) ^ 2 : ℝ) : ℂ)‖ ≤
      C_θ * C_int * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 / Real.log X := by
    calc _ ≤ (C_θ * (Real.log ((m : ℝ) * X)) ^ 2) *
            ∫ t in (2 : ℝ)..X, (1 : ℝ) / (Real.sqrt t * (Real.log t) ^ 2) := by
          rwa [intervalIntegral.integral_const_mul] at hnorm_le
      _ ≤ (C_θ * (Real.log ((m : ℝ) * X)) ^ 2) * (C_int * (Real.sqrt X / Real.log X)) := by
          gcongr; exact integral_one_div_sqrt_mul_log_sq_le hX
      _ = C_θ * C_int * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 / Real.log X := by ring
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ C_θ * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 / Real.log X +
          C_θ * C_int * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 / Real.log X := by linarith
    _ = C_θ * (1 + C_int) * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 / Real.log X := by ring

/-! ### 5. Relating `N_E(X)` to `π(X) / 2` and Proof of Theorem 2 -/

private lemma card_primeFactors_le_log_div_log_two {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [le_div_iff₀ hlog2]
  have hpow_nat : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p := by
          gcongr with p hp
          exact (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  have hpow_r : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by exact_mod_cast hpow_nat
  calc (n.primeFactors.card : ℝ) * Real.log 2
      = Real.log ((2 : ℝ) ^ n.primeFactors.card) := by rw [Real.log_pow]
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpow_r

private lemma card_filter_not_coprime_card_le_one {F : Type*} [Field F] [Finite F]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (P.filter (fun p ↦ ¬ p.Coprime (Nat.card F))).card ≤ 1 := by
  have : Fintype F := Fintype.ofFinite F
  have hpp : IsPrimePow (Nat.card F) := by
    rw [Nat.card_eq_fintype_card]; exact FiniteField.isPrimePow_card F
  obtain ⟨p₀, k, hp₀, _, hcard⟩ := (isPrimePow_nat_iff _).mp hpp
  have hsub : P.filter (fun p ↦ ¬ p.Coprime (Nat.card F)) ⊆ {p₀} := fun p hp ↦ by
    obtain ⟨hpP, hncop⟩ := Finset.mem_filter.mp hp
    have hpr : p.Prime := hP p hpP
    have hdvd : p ∣ p₀ ^ k := by
      rw [hcard]; by_contra hndvd; exact hncop (hpr.coprime_iff_not_dvd.mpr hndvd)
    simp [(Nat.prime_dvd_prime_iff_eq hpr hp₀).mp (hpr.dvd_of_dvd_pow hdvd)]
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma abs_elkiesCounting_sub_half_primeCounting_le {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) {X : ℝ} (hX : 0 ≤ X) :
    |(elkiesCounting E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2| ≤
      1 + ((elkiesDiscr E).natAbs.primeFactors.card : ℝ) +
        (1 / 2 : ℝ) * ‖primeCharSum (elkiesChar E hdisc).primitiveCharacter X‖ := by
  classical
  set m : ℕ := (elkiesDiscr E).natAbs
  have hm_ne : m ≠ 0 := elkiesDiscr_natAbs_ne_zero E hdisc
  have : NeZero m := ⟨hm_ne⟩
  set χE : DirichletCharacter ℂ m := elkiesChar E hdisc
  set χ : DirichletCharacter ℂ χE.conductor := χE.primitiveCharacter
  set P : Finset ℕ := (Finset.Iic ⌊X⌋₊).filter Nat.Prime
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsub_m : P.filter (· ∣ m) ⊆ m.primeFactors := fun p hp ↦ by
    obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP_prime p hpP, hdvd, hm_ne⟩
  have hpi : Nat.primeCounting ⌊X⌋₊ = P.card := by
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, P]
    congr 1; ext k; simp
  have hNE : elkiesCounting E X =
      (P.filter (fun p : ℕ ↦ p.Coprime (Nat.card F) ∧ χE (p : ℕ) = 1)).card := by
    obtain ⟨_, hcard⟩ := elkiesCounting_eq_card_filter E hX
    rw [hcard]
    congr 1; ext p
    simp only [Finset.mem_filter, P, isElkiesPrime_iff_elkiesChar E hdisc, χE]
    tauto
  have hNE_sum : (elkiesCounting E X : ℂ) =
      ∑ p ∈ P, (if p.Coprime (Nat.card F) ∧ χE (p : ℕ) = 1 then (1 : ℂ) else 0) := by
    rw [hNE, Finset.sum_boole]
  have hhalf_sum : (Nat.primeCounting ⌊X⌋₊ : ℂ) / 2 + primeCharSum χE X / 2 =
      ∑ p ∈ P, (χE (p : ℕ) + 1) / 2 := by
    rw [hpi, primeCharSum_def, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, add_div, add_comm]
  have hχE_zero_of_dvd : ∀ p ∈ P, p ∣ m → χE (p : ℕ) = 0 := fun p hp hdvd ↦ by
    refine MulChar.map_nonunit χE ?_
    rw [ZMod.isUnit_iff_coprime]
    exact fun hc ↦ (hP_prime p hp).not_dvd_one (hc.eq_one_of_dvd hdvd ▸ dvd_rfl)
  have hdiff1 : ‖(elkiesCounting E X : ℂ) -
      ((Nat.primeCounting ⌊X⌋₊ : ℂ) / 2 + primeCharSum χE X / 2)‖ ≤
      1 + (1 / 2 : ℝ) * (m.primeFactors.card : ℝ) := by
    rw [hNE_sum, hhalf_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ p ∈ P,
        ‖(if p.Coprime (Nat.card F) ∧ χE (p : ℕ) = 1 then (1 : ℂ) else 0) -
            (χE (p : ℕ) + 1) / 2‖ ≤
          (if ¬ p.Coprime (Nat.card F) then (1 : ℝ) else 0) +
            (if p ∣ m then (1 / 2 : ℝ) else 0) := by
      intro p hp
      have hpr : p.Prime := hP_prime p hp
      by_cases hcop : p.Coprime (Nat.card F)
      · by_cases hdvd : p ∣ m
        · have hχ0 : χE (p : ℕ) = 0 := hχE_zero_of_dvd p hp hdvd
          simp [hcop, hdvd, hχ0]
        · have hu : IsUnit (p : ZMod m) :=
            (ZMod.isUnit_iff_coprime p m).mpr (hpr.coprime_iff_not_dvd.mpr hdvd)
          obtain ⟨y, hy⟩ := hu.exists_right_inv
          have hχ_ne : χE (p : ℕ) ≠ 0 := fun h0 ↦ by
            have h1 : χE ((p : ZMod m) * y) = 1 := by rw [hy, map_one]
            rw [map_mul, h0, zero_mul] at h1; exact zero_ne_one h1
          have hval : χE (p : ℕ) = 1 ∨ χE (p : ℕ) = -1 := by
            rw [show χE (p : ℕ) = (TauCeti.kroneckerSym (elkiesDiscr E) (p : ℤ) : ℂ) from
              elkiesChar_natCast E hdisc p] at hχ_ne ⊢
            rcases TauCeti.kroneckerSym_trichotomy (elkiesDiscr E) (p : ℤ) with h0 | h1 | hm1
            · exact False.elim (hχ_ne (by simp [h0]))
            · exact Or.inl (by simp [h1])
            · exact Or.inr (by simp [hm1])
          rcases hval with h1 | hm1
          · rw [ite_eq_left ⟨hcop, h1⟩, ite_eq_right (not_not.mpr hcop), ite_eq_right hdvd, h1]
            norm_num
          · rw [ite_eq_right (fun h ↦ by rw [hm1] at h; norm_num at h),
              ite_eq_right (not_not.mpr hcop), ite_eq_right hdvd, hm1]
            norm_num
      · simp only [hcop, false_and, ↓reduceIte, zero_sub, norm_neg, not_false_eq_true]
        have hbd : ‖(χE (p : ℕ) + 1) / 2‖ ≤ 1 := by
          rw [norm_div, Complex.norm_ofNat]
          linarith [norm_add_le (χE (p : ℕ)) 1, norm_one (α := ℂ), χE.norm_le_one (p : ZMod m)]
        linarith [show (0 : ℝ) ≤ (if p ∣ m then 1 / 2 else 0) by split_ifs <;> norm_num]
    calc _ ≤ ∑ p ∈ P, ((if ¬ p.Coprime (Nat.card F) then (1 : ℝ) else 0) +
            (if p ∣ m then (1 / 2 : ℝ) else 0)) := (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ = ((P.filter (fun p ↦ ¬ p.Coprime (Nat.card F))).card : ℝ) +
            (1 / 2 : ℝ) * ((P.filter (· ∣ m)).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 1 + (1 / 2 : ℝ) * (m.primeFactors.card : ℝ) := by
          have h1 : ((P.filter (fun p ↦ ¬ p.Coprime (Nat.card F))).card : ℝ) ≤ 1 := by
            exact_mod_cast card_filter_not_coprime_card_le_one P hP_prime
          have h2 : ((P.filter (· ∣ m)).card : ℝ) ≤ (m.primeFactors.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_m
          linarith
  have hdiff2 : ‖primeCharSum χE X - primeCharSum χ X‖ ≤ (m.primeFactors.card : ℝ) := by
    rw [primeCharSum_def, primeCharSum_def, ← Finset.sum_sub_distrib]
    have hpt : ∀ p ∈ P, ‖χE (p : ℕ) - χ (p : ℕ)‖ ≤ (if p ∣ m then (1 : ℝ) else 0) := by
      intro p hp
      by_cases hdvd : p ∣ m
      · simp only [hdvd, ↓reduceIte, hχE_zero_of_dvd p hp hdvd, zero_sub, norm_neg]
        exact χ.norm_le_one _
      · have hcop : IsCoprime (p : ℤ) (m : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr ((hP_prime p hp).coprime_iff_not_dvd.mpr hdvd)
        have heq := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (χ := χE) hcop
        simp only [Int.cast_natCast] at heq
        simp only [hdvd, ↓reduceIte, χ, heq, sub_self, norm_zero, le_refl]
    calc _ ≤ ∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ = ((P.filter (· ∣ m)).card : ℝ) := by rw [Finset.sum_boole]
      _ ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_m
  have habs : |(elkiesCounting E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2| =
      ‖(elkiesCounting E X : ℂ) - (Nat.primeCounting ⌊X⌋₊ : ℂ) / 2‖ := by
    have h := (Complex.norm_real ((elkiesCounting E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2))
    rw [Real.norm_eq_abs] at h
    push_cast at h
    exact h.symm
  rw [habs, show (elkiesCounting E X : ℂ) - (Nat.primeCounting ⌊X⌋₊ : ℂ) / 2 =
      ((elkiesCounting E X : ℂ) - ((Nat.primeCounting ⌊X⌋₊ : ℂ) / 2 + primeCharSum χE X / 2)) +
        (primeCharSum χE X - primeCharSum χ X) / 2 + primeCharSum χ X / 2 by ring]
  have htri : ‖((elkiesCounting E X : ℂ) -
        ((Nat.primeCounting ⌊X⌋₊ : ℂ) / 2 + primeCharSum χE X / 2)) +
        (primeCharSum χE X - primeCharSum χ X) / 2 + primeCharSum χ X / 2‖ ≤
      ‖(elkiesCounting E X : ℂ) - ((Nat.primeCounting ⌊X⌋₊ : ℂ) / 2 + primeCharSum χE X / 2)‖ +
        ‖primeCharSum χE X - primeCharSum χ X‖ / 2 + ‖primeCharSum χ X‖ / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    gcongr
    exact (norm_add_le _ _).trans_eq (by rw [norm_div, Complex.norm_ofNat])
  linarith

private lemma one_le_log_le_errorTerm {q : ℕ} {X : ℝ} (hq : 2 ≤ q) (hX : 2 ≤ X) :
    1 ≤ Real.log ((q : ℝ) * X) ∧
      Real.log ((q : ℝ) * X) ≤ Real.sqrt X * (Real.log ((q : ℝ) * X)) ^ 2 / Real.log X := by
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog1 : (1 : ℝ) ≤ Real.log ((q : ℝ) * X) :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9]))
  have hlog_ge : Real.log X ≤ Real.log ((q : ℝ) * X) := Real.log_le_log (by linarith) (by nlinarith)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt X := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ X)
  refine ⟨hlog1, (le_div_iff₀ hlogX).mpr ?_⟩
  calc Real.log ((q : ℝ) * X) * Real.log X
      ≤ Real.log ((q : ℝ) * X) * Real.log ((q : ℝ) * X) := by gcongr
    _ = 1 * (Real.log ((q : ℝ) * X)) ^ 2 := by ring
    _ ≤ Real.sqrt X * (Real.log ((q : ℝ) * X)) ^ 2 := by gcongr

universe u in
/-- Uniform GRH error bound for the Elkies prime counting function `N_E(X)`: assuming GRH, there
exists an absolute constant `C > 0` such that for every finite field `F`, every Weierstrass curve
`E` over `F` with `elkiesDiscr E ≠ 0`, and every `X ≥ 2`,
`|N_E(X) - π(⌊X⌋₊) / 2| ≤ C * (√X (log (q X))^2 / log X)`. -/
theorem elkiesCounting_sub_half_primeCounting_bound (hGRH : GeneralizedRiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Finite F] (E : WeierstrassCurve F),
      elkiesDiscr E ≠ 0 → ∀ X : ℝ, 2 ≤ X →
        |(elkiesCounting E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2| ≤
          C * (Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) := by
  obtain ⟨C_p, hC_p, hpcs⟩ := exists_norm_primeCharSum_le_of_grh
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := 1 + 2 / Real.log 2 + 2 * C_p
  refine ⟨C, by positivity, fun {F} _ _ E hdisc X hX ↦ ?_⟩
  have hq2 : 2 ≤ Nat.card F := by have : 1 < Nat.card F := Finite.one_lt_card; omega
  have hq_r : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hq2
  have hqX4 : (4 : ℝ) ≤ (Nat.card F : ℝ) * X := by nlinarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  set m : ℕ := (elkiesDiscr E).natAbs
  have hm_ne : m ≠ 0 := elkiesDiscr_natAbs_ne_zero E hdisc
  have : NeZero m := ⟨hm_ne⟩
  set χE : DirichletCharacter ℂ m := elkiesChar E hdisc
  have : NeZero χE.conductor := ⟨DirichletCharacter.conductor_ne_zero χE⟩
  obtain ⟨hcond3, hcond_le, hm_le⟩ := elkiesChar_conductor_bounds E hdisc
  have hcond_r : (3 : ℝ) ≤ (χE.conductor : ℝ) := by exact_mod_cast hcond3
  have hcond_le_4q : (χE.conductor : ℝ) ≤ 4 * (Nat.card F : ℝ) := by
    exact_mod_cast hcond_le.trans hm_le
  have hm_le_4q : (m : ℝ) ≤ 4 * (Nat.card F : ℝ) := by exact_mod_cast hm_le
  obtain ⟨hlog1, hlog_err⟩ := one_le_log_le_errorTerm hq2 hX
  have hmain := abs_elkiesCounting_sub_half_primeCounting_le E hdisc (X := X) (by linarith)
  have hchar := hpcs χE.conductor χE.primitiveCharacter
    (DirichletCharacter.primitiveCharacter_isPrimitive χE)
    (elkiesChar_primitive_ne_one E hdisc)
    (hGRH.dirichlet χE.primitiveCharacter) X hX
  have hlog_cond : Real.log ((χE.conductor : ℝ) * X) ≤ 2 * Real.log ((Nat.card F : ℝ) * X) := by
    have hle : (χE.conductor : ℝ) * X ≤ ((Nat.card F : ℝ) * X) ^ (2 : ℕ) := by
      calc (χE.conductor : ℝ) * X ≤ 4 * ((Nat.card F : ℝ) * X) := by nlinarith
        _ ≤ ((Nat.card F : ℝ) * X) * ((Nat.card F : ℝ) * X) := by nlinarith
        _ = ((Nat.card F : ℝ) * X) ^ (2 : ℕ) := by ring
    exact (Real.log_le_log (by positivity) hle).trans_eq (by rw [Real.log_pow]; ring)
  have hsq_cond : (Real.log ((χE.conductor : ℝ) * X)) ^ 2 ≤
      4 * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 := by
    have hnn : 0 ≤ Real.log ((χE.conductor : ℝ) * X) := Real.log_nonneg (by nlinarith)
    have hsq : (Real.log ((χE.conductor : ℝ) * X)) ^ 2 ≤
        (2 * Real.log ((Nat.card F : ℝ) * X)) ^ 2 := by gcongr
    linarith
  have hchar_bd : (1 / 2 : ℝ) * ‖primeCharSum χE.primitiveCharacter X‖ ≤
      2 * C_p * (Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) := by
    change (1 / 2 : ℝ) * ‖∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, χE.primitiveCharacter p‖ ≤ _
    calc _ ≤ (1 / 2 : ℝ) * (C_p * Real.sqrt X * (Real.log ((χE.conductor : ℝ) * X)) ^ 2 /
            Real.log X) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (C_p * Real.sqrt X * (4 * (Real.log ((Nat.card F : ℝ) * X)) ^ 2) /
            Real.log X) := by gcongr
      _ = 2 * C_p * (Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) := by ring
  have hlog_m : Real.log (m : ℝ) ≤ 2 * Real.log ((Nat.card F : ℝ) * X) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne
    have hle : (m : ℝ) ≤ ((Nat.card F : ℝ) * X) ^ (2 : ℕ) := by
      have h4q : 4 * (Nat.card F : ℝ) ≤ ((Nat.card F : ℝ) * X) * ((Nat.card F : ℝ) * X) := by
        nlinarith [show (4 : ℝ) ≤ (Nat.card F : ℝ) * X ^ 2 by nlinarith]
      calc (m : ℝ) ≤ 4 * (Nat.card F : ℝ) := hm_le_4q
        _ ≤ ((Nat.card F : ℝ) * X) * ((Nat.card F : ℝ) * X) := h4q
        _ = ((Nat.card F : ℝ) * X) ^ (2 : ℕ) := by ring
    exact (Real.log_le_log hm_pos hle).trans_eq (by rw [Real.log_pow]; ring)
  have homega_bd : (m.primeFactors.card : ℝ) ≤
      (2 / Real.log 2) * (Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) := by
    calc (m.primeFactors.card : ℝ)
        ≤ Real.log (m : ℝ) / Real.log 2 := card_primeFactors_le_log_div_log_two hm_ne
      _ ≤ (2 * Real.log ((Nat.card F : ℝ) * X)) / Real.log 2 := by gcongr
      _ = (2 / Real.log 2) * Real.log ((Nat.card F : ℝ) * X) := by ring
      _ ≤ (2 / Real.log 2) * (Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) :=
          by gcongr
  have hone_bd : (1 : ℝ) ≤
      Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X := hlog1.trans hlog_err
  dsimp only [C]; linarith

/-- Assuming GRH, for every curve `E` over a finite field `F` with `elkiesDiscr E ≠ 0`,
`N_E(X) - π(⌊X⌋₊) / 2 = O(√X (log (q X))^2 / log X)` as `X → ∞`. -/
theorem elkiesCounting_isBigO {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCounting E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) =O[atTop]
      (fun X : ℝ ↦ Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) := by
  obtain ⟨C, _, hbd⟩ := elkiesCounting_sub_half_primeCounting_bound hGRH
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have herr_nn : 0 ≤ Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X := by
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg herr_nn]
  exact hbd E hdisc X hX

/-- Strict-inequality GRH error estimate for `elkiesCountingLt E X` (counting Elkies primes
`ℓ < X`): `elkiesCountingLt E X - π(⌊X⌋₊) / 2 = O(√X (log (q X))^2 / log X)` as `X → ∞`. -/
theorem elkiesCountingLt_isBigO {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCountingLt E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) =O[atTop]
      (fun X : ℝ ↦ Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) := by
  have hq2 : 2 ≤ Nat.card F := by have : 1 < Nat.card F := Finite.one_lt_card; omega
  have hdiff : (fun X : ℝ ↦ (elkiesCountingLt E X : ℝ) - (elkiesCounting E X : ℝ)) =O[atTop]
      (fun X : ℝ ↦ Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    have herr_nn : 0 ≤ Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X := by
      positivity
    obtain ⟨h1, h2⟩ := elkiesCounting_sub_elkiesCountingLt_le_one E X
    have h1' : (elkiesCountingLt E X : ℝ) ≤ (elkiesCounting E X : ℝ) := by exact_mod_cast h1
    have h2' : (elkiesCounting E X : ℝ) ≤ (elkiesCountingLt E X : ℝ) + 1 := by exact_mod_cast h2
    obtain ⟨hlog1, hlog_err⟩ := one_le_log_le_errorTerm hq2 hX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg herr_nn, one_mul]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hlog1.trans hlog_err)
  exact (hdiff.add (elkiesCounting_isBigO E hdisc hGRH)).congr'
    (Eventually.of_forall fun X ↦ by ring) EventuallyEq.rfl

private lemma errorTerm_isLittleO_half_primeCounting (q : ℕ) (hq : 2 ≤ q) :
    (fun X : ℝ ↦ Real.sqrt X * (Real.log ((q : ℝ) * X)) ^ 2 / Real.log X) =o[atTop]
      (fun X : ℝ ↦ (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) := by
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : (fun X : ℝ ↦ Real.sqrt X * (Real.log ((q : ℝ) * X)) ^ 2 / Real.log X) =o[atTop]
      (fun X : ℝ ↦ X / Real.log X) := by
    have hlog_sq : (fun X : ℝ ↦ (Real.log X) ^ (2 : ℕ)) =o[atTop] Real.sqrt :=
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).congr'
        (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with X _
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with X _; rw [Real.sqrt_eq_rpow])
    have hmul : (fun X : ℝ ↦ Real.sqrt X * (Real.log X) ^ 2 / Real.log X) =o[atTop]
        (fun X : ℝ ↦ X / Real.log X) :=
      ((Asymptotics.isBigO_refl (fun X : ℝ ↦ Real.sqrt X / Real.log X) atTop).mul_isLittleO
        hlog_sq).congr' (by filter_upwards with X; ring)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
            rw [div_mul_eq_mul_div, Real.mul_self_sqrt hX])
    have hdom : (fun X : ℝ ↦ Real.sqrt X * (Real.log ((q : ℝ) * X)) ^ 2 / Real.log X) =O[atTop]
        (fun X : ℝ ↦ Real.sqrt X * (Real.log X) ^ 2 / Real.log X) := by
      refine Asymptotics.IsBigO.of_bound 4 ?_
      filter_upwards [eventually_ge_atTop (max (q : ℝ) 2)] with X hX
      have hXq : (q : ℝ) ≤ X := (le_max_left _ _).trans hX
      have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
      have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
      have hlog_le : Real.log ((q : ℝ) * X) ≤ 2 * Real.log X :=
        (Real.log_le_log (by positivity) (by nlinarith : (q : ℝ) * X ≤ X ^ (2 : ℕ))).trans_eq
          (by rw [Real.log_pow]; ring)
      have hsq : (Real.log ((q : ℝ) * X)) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
        have hnn : 0 ≤ Real.log ((q : ℝ) * X) := Real.log_nonneg (by nlinarith)
        have h' : (Real.log ((q : ℝ) * X)) ^ 2 ≤ (2 * Real.log X) ^ 2 := by gcongr
        linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      calc _ ≤ Real.sqrt X * (4 * (Real.log X) ^ 2) / Real.log X := by gcongr
        _ = 4 * (Real.sqrt X * (Real.log X) ^ 2 / Real.log X) := by ring
    exact hdom.trans_isLittleO hmul
  have h2 : (fun X : ℝ ↦ X / Real.log X) =O[atTop]
      (fun X : ℝ ↦ (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) := by
    refine Asymptotics.IsBigO.of_bound 8 ?_
    filter_upwards [eventually_ge_atTop (120 : ℝ)] with X hX
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt zero_lt_two]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hsqrt_le : Real.sqrt (X + 2) ≤ X / 10 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hlog_x2 : Real.log (X + 2) ≤ X / 5 := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < X + 2))
      have h2' : Real.log (X + 2) = 2 * Real.log (Real.sqrt (X + 2)) := by
        rw [Real.log_sqrt (by linarith)]; ring
      linarith
    have hpi_ge := Chebyshev.pi_ge' (x := X) (by linarith)
    have hnum : X / 4 ≤ (X - 1) * Real.log 2 - Real.log (X + 2) := by nlinarith
    have hlow : X / (8 * Real.log X) ≤ (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2 := by
      calc X / (8 * Real.log X) = (X / 4) / Real.log X / 2 := by ring
        _ ≤ (((X - 1) * Real.log 2 - Real.log (X + 2)) / Real.log X) / 2 := by gcongr
        _ ≤ (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2 := by gcongr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    calc X / Real.log X = 8 * (X / (8 * Real.log X)) := by ring
      _ ≤ 8 * ((Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) := by gcongr
  exact h1.trans_isBigO h2

/-- Assuming GRH, for every curve `E` over a finite field `F` with `elkiesDiscr E ≠ 0`,
`N_E(X) ~ π(⌊X⌋₊) / 2` as `X → ∞`. -/
theorem elkiesCounting_isEquivalent_half_primeCounting {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCounting E X : ℝ)) ~[atTop]
      (fun X : ℝ ↦ (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) := by
  have hq2 : 2 ≤ Nat.card F := by have : 1 < Nat.card F := Finite.one_lt_card; omega
  exact (elkiesCounting_isBigO E hdisc hGRH).trans_isLittleO
    (errorTerm_isLittleO_half_primeCounting (Nat.card F) hq2)

/-- Strict-inequality GRH asymptotic equivalence: `elkiesCountingLt E X ~ π(⌊X⌋₊) / 2` as
`X → ∞`. -/
theorem elkiesCountingLt_isEquivalent_half_primeCounting {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCountingLt E X : ℝ)) ~[atTop]
      (fun X : ℝ ↦ (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) := by
  have hq2 : 2 ≤ Nat.card F := by have : 1 < Nat.card F := Finite.one_lt_card; omega
  exact (elkiesCountingLt_isBigO E hdisc hGRH).trans_isLittleO
    (errorTerm_isLittleO_half_primeCounting (Nat.card F) hq2)

/-! ### Explicit `_of_grh` Companion Aliases -/

universe u in
/-- Companion `_of_grh` alias for `elkiesCounting_sub_half_primeCounting_bound`: uniform GRH error
bound `|N_E(X) - π(⌊X⌋₊) / 2| ≤ C * (√X (log (q X))^2 / log X)` for all `X ≥ 2`. -/
theorem elkiesCounting_sub_half_primeCounting_bound_of_grh (hGRH : GeneralizedRiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Finite F] (E : WeierstrassCurve F),
      elkiesDiscr E ≠ 0 → ∀ X : ℝ, 2 ≤ X →
        |(elkiesCounting E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2| ≤
          C * (Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) :=
  elkiesCounting_sub_half_primeCounting_bound hGRH

/-- Companion `_of_grh` alias for `elkiesCounting_isBigO`: assuming GRH,
`N_E(X) - π(⌊X⌋₊) / 2 = O(√X (log (q X))^2 / log X)` as `X → ∞`. -/
theorem elkiesCounting_isBigO_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCounting E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) =O[atTop]
      (fun X : ℝ ↦ Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) :=
  elkiesCounting_isBigO E hdisc hGRH

/-- Companion `_of_grh` alias for `elkiesCountingLt_isBigO`: assuming GRH,
`elkiesCountingLt E X - π(⌊X⌋₊) / 2 = O(√X (log (q X))^2 / log X)` as `X → ∞`. -/
theorem elkiesCountingLt_isBigO_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCountingLt E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) =O[atTop]
      (fun X : ℝ ↦ Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) :=
  elkiesCountingLt_isBigO E hdisc hGRH

/-- Companion `_of_grh` alias for `elkiesCounting_isEquivalent_half_primeCounting`: assuming GRH,
`N_E(X) ~ π(⌊X⌋₊) / 2` as `X → ∞`. -/
theorem elkiesCounting_isEquivalent_half_primeCounting_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCounting E X : ℝ)) ~[atTop]
      (fun X : ℝ ↦ (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) :=
  elkiesCounting_isEquivalent_half_primeCounting E hdisc hGRH

/-- Companion `_of_grh` alias for `elkiesCountingLt_isEquivalent_half_primeCounting`: assuming GRH,
`elkiesCountingLt E X ~ π(⌊X⌋₊) / 2` as `X → ∞`. -/
theorem elkiesCountingLt_isEquivalent_half_primeCounting_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCountingLt E X : ℝ)) ~[atTop]
      (fun X : ℝ ↦ (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) :=
  elkiesCountingLt_isEquivalent_half_primeCounting E hdisc hGRH

end Papers.arxiv_2311_17231
