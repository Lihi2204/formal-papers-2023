module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barak Budnick, Ofer Biham, Eytan Katzav,
   "The distribution of shortest path lengths on trees of a given size in subcritical
   Erdos-Renyi networks", arXiv:2310.01591 (v1), https://arxiv.org/abs/2310.01591v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044310. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01591.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Moment Generating Function, Exact Moments, and Large-Size Asymptotics

This module formalizes Section III of Barak Budnick, Ofer Biham, and Eytan Katzav,
*The distribution of shortest path lengths on trees of a given size in subcritical
Erdős–Rényi networks* (`arXiv:2310.01591v1`, Phys. Rev. E 108, 044310, 2023), Eqs. (38)–(47).

## Main declarations

* `treeDSPLMGFClosedForm`: closed form of $M(x)$ in terms of $\Gamma(s + 1, s e^{-x})$ (Eq. 38).
* `treeDSPLMGF_eq_closedForm`: equivalence of the defining sum and closed form of $M(x)$ (Eq. 38).
* `hasDerivAt_treeDSPLMGF_zero`, `hasDerivAt_snd_treeDSPLMGF_zero`: first and second derivatives
  of $M(x)$ at $x = 0$ (Eq. 39).
* `treeDSPLMean_eq_sum`, `treeDSPLSecondMoment_eq_sum`, `treeDSPLVar_eq_sum`: exact formulas for
  $\mathbb{E}[L \mid S = s]$, $\mathbb{E}[L^2 \mid S = s]$, and $\mathrm{Var}(L \mid S = s)$
  (Eqs. 40–42).
* `upperIncompleteGamma_succ_self`, `upperIncompleteGamma_self_asymptotic`: recurrence and
  large-$s$ expansion of $\Gamma(s, s)$ (Eqs. 43–44).
* `treeDSPLMean_asymptotic`, `treeDSPLSecondMoment_asymptotic`, `treeDSPLVar_asymptotic`:
  large-$s$ expansions of the first two moments and variance, including the corrected constant
  term $+4$ in $\mathbb{E}[L^2 \mid S = s]$ (Eqs. 45–47).

## Source correspondence

* `SPT.tex`:
  - Eq. (38): `treeDSPLMGFClosedForm`, `treeDSPLMGF_eq_closedForm`.
  - Eq. (39): `hasDerivAt_treeDSPLMGF_zero`, `hasDerivAt_snd_treeDSPLMGF_zero`.
  - Eqs. (40)–(42):
    `treeDSPLMean_eq_sum`, `treeDSPLSecondMoment_eq_sum`, `treeDSPLVar_eq_sum`.
  - Eqs. (43)–(44):
    `upperIncompleteGamma_self_asymptotic`, `upperIncompleteGamma_succ_self`.
  - Eqs. (45)–(47):
    `treeDSPLMean_asymptotic`, `treeDSPLSecondMoment_asymptotic`, `treeDSPLVar_asymptotic`.
-/

public section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2310_01591

/-! ### Section III.1: Closed Form of the Moment Generating Function (Eq. 38) -/

/-- Closed-form expression for the conditional tree DSPL moment generating function $M(x)$
in terms of $\Gamma(s + 1, s e^{-x})$ (Eq. 38). -/
@[expose] noncomputable def treeDSPLMGFClosedForm (s : ℕ) (x : ℝ) : ℝ :=
  ((s : ℝ) / ((s : ℝ) - 1)) *
    ((Real.exp (-2 * x) - 1 / (s : ℝ)) +
      (Real.exp (-x) / (s : ℝ) ^ s) * (1 - Real.exp (-x)) *
        Real.exp ((s : ℝ) * (x + Real.exp (-x))) *
        Real.upperIncompleteGamma ((s : ℝ) + 1) ((s : ℝ) * Real.exp (-x)))

/-- Definitional unfolding of `treeDSPLMGFClosedForm`. -/
theorem treeDSPLMGFClosedForm_def (s : ℕ) (x : ℝ) :
    treeDSPLMGFClosedForm s x =
      ((s : ℝ) / ((s : ℝ) - 1)) *
        ((Real.exp (-2 * x) - 1 / (s : ℝ)) +
          (Real.exp (-x) / (s : ℝ) ^ s) * (1 - Real.exp (-x)) *
            Real.exp ((s : ℝ) * (x + Real.exp (-x))) *
            Real.upperIncompleteGamma ((s : ℝ) + 1) ((s : ℝ) * Real.exp (-x))) := rfl

private lemma treeDSPL_of_mem {s ℓ : ℕ} (hs : 2 ≤ s) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ s - 1) :
    treeDSPL s ℓ =
      (((ℓ + 1 : ℕ) : ℝ) / (s : ℝ) ^ ℓ) *
        (((s - 2).factorial : ℝ) / ((s - ℓ - 1).factorial : ℝ)) := by
  rw [treeDSPL_def, ite_eq_left]
  exact ⟨hs, hℓ1, hℓ2⟩

private noncomputable def treeDSPLTailWeight (s ℓ : ℕ) : ℝ :=
  ((s - 2).factorial : ℝ) / ((s : ℝ) ^ ℓ * ((s - ℓ - 1).factorial : ℝ))

private lemma treeDSPL_geom_telescope {s : ℕ} (hs : 2 ≤ s) (x : ℝ) :
    (1 - Real.exp (-x)) *
        ∑ k ∈ Finset.range (s - 1),
          treeDSPLTailWeight s (1 + k) * Real.exp (x * ((1 + k : ℕ) : ℝ)) =
      (1 / (s : ℝ)) *
          ∑ ℓ ∈ Finset.Icc 1 (s - 1), Real.exp (x * (ℓ : ℝ)) * treeDSPL s ℓ -
        1 / (s : ℝ) := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hIcc : ∑ ℓ ∈ Finset.Icc 1 (s - 1), Real.exp (x * (ℓ : ℝ)) * treeDSPL s ℓ =
      ∑ k ∈ Finset.range (s - 1),
        Real.exp (x * ((1 + k : ℕ) : ℝ)) * treeDSPL s (1 + k) := by
    rw [show Finset.Icc 1 (s - 1) = Finset.Ico 1 s by ext m; simp; omega,
      Finset.sum_Ico_eq_sum_range]
  rw [hIcc]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = m + 2 := ⟨s - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  have h1 := Finset.sum_range_succ
    (fun k ↦ treeDSPLTailWeight (m + 2) (1 + k) * Real.exp (x * ((1 + k : ℕ) : ℝ))) m
  have h2 :
      ∑ k ∈ Finset.range (m + 1),
        treeDSPLTailWeight (m + 2) (1 + k) * Real.exp (x * ((1 + k : ℕ) : ℝ)) =
      (∑ k ∈ Finset.range m,
          treeDSPLTailWeight (m + 2) (2 + k) * Real.exp (x * ((2 + k : ℕ) : ℝ))) +
        treeDSPLTailWeight (m + 2) 1 * Real.exp (x * ((1 : ℕ) : ℝ)) := by
    rw [Finset.sum_range_succ']
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (by norm_num)
    rw [show 1 + (k + 1) = 2 + k by omega]
  have hsum_target := Finset.sum_range_succ
    (fun k ↦ Real.exp (x * ((1 + k : ℕ) : ℝ)) * treeDSPL (m + 2) (1 + k)) m
  rw [sub_mul]
  conv_lhs => arg 1; rw [h1]
  conv_lhs => arg 2; arg 2; rw [h2]
  rw [hsum_target, one_mul, mul_add, mul_add, Finset.mul_sum]
  have hhead :
      Real.exp (-x) * (treeDSPLTailWeight (m + 2) 1 * Real.exp (x * ((1 : ℕ) : ℝ))) =
        1 / ((m + 2 : ℕ) : ℝ) := by
    dsimp [treeDSPLTailWeight]
    have hfac : ((m + 2 - 1 - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hexp : Real.exp (-x) * Real.exp (x * ((1 : ℕ) : ℝ)) = 1 := by
      rw [← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
    calc
      _ = (((m + 2 - 2).factorial : ℝ) /
            (((m + 2 : ℕ) : ℝ) ^ 1 * ((m + 2 - 1 - 1).factorial : ℝ))) *
          (Real.exp (-x) * Real.exp (x * ((1 : ℕ) : ℝ))) := by
        rw [show m + 2 - 1 - 1 = m by omega]; ring
      _ = 1 / ((m + 2 : ℕ) : ℝ) := by
        rw [hexp, mul_one, pow_one, show m + 2 - 2 = m + 2 - 1 - 1 by omega,
          mul_comm ((m + 2 : ℕ) : ℝ), ← div_div, div_self hfac]
  have htail :
      treeDSPLTailWeight (m + 2) (1 + m) * Real.exp (x * ((1 + m : ℕ) : ℝ)) =
        (1 / ((m + 2 : ℕ) : ℝ)) *
          (Real.exp (x * ((1 + m : ℕ) : ℝ)) * treeDSPL (m + 2) (1 + m)) := by
    rw [treeDSPL_of_mem (by omega) (by omega) (by omega)]
    dsimp [treeDSPLTailWeight]
    have h1m : ((1 + m + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    have hfac0 : ((m + 2 - (1 + m) - 1).factorial : ℝ) = 1 := by
      rw [show m + 2 - (1 + m) - 1 = 0 by omega]; norm_num
    rw [hfac0, h1m]; field_simp [hs0]
  have hmid :
      ∑ k ∈ Finset.range m,
          treeDSPLTailWeight (m + 2) (1 + k) * Real.exp (x * ((1 + k : ℕ) : ℝ)) -
        ∑ k ∈ Finset.range m,
          Real.exp (-x) *
            (treeDSPLTailWeight (m + 2) (2 + k) * Real.exp (x * ((2 + k : ℕ) : ℝ))) =
      (1 / ((m + 2 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range m,
          Real.exp (x * ((1 + k : ℕ) : ℝ)) * treeDSPL (m + 2) (1 + k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.1 hk
    rw [treeDSPL_of_mem (by omega) (by omega) (by omega)]
    have hexp : Real.exp (-x) * Real.exp (x * ((2 + k : ℕ) : ℝ)) =
        Real.exp (x * ((1 + k : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hfac_rel : ((m + 2 - (1 + k) - 1).factorial : ℝ) =
        ((m - k : ℕ) : ℝ) * ((m + 2 - (2 + k) - 1).factorial : ℝ) := by
      rw [show m + 2 - (1 + k) - 1 = (m - k - 1) + 1 by omega,
        show m + 2 - (2 + k) - 1 = m - k - 1 by omega,
        Nat.factorial_succ, Nat.cast_mul, show (m - k - 1 + 1 : ℕ) = m - k by omega]
    have hfac2 : ((m + 2 - (2 + k) - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hmk0 : ((m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hpow : ((m + 2 : ℕ) : ℝ) ^ (2 + k) =
        ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (1 + k) := by
      rw [show 2 + k = (1 + k) + 1 by omega, pow_succ']
    have hdiff : ((m + 2 : ℕ) : ℝ) - ((m - k : ℕ) : ℝ) = ((1 + k + 1 : ℕ) : ℝ) := by
      have : (m + 2 : ℤ) - (m - k : ℕ) = 1 + k + 1 := by omega
      exact_mod_cast this
    calc
      _ = (treeDSPLTailWeight (m + 2) (1 + k) - treeDSPLTailWeight (m + 2) (2 + k)) *
          Real.exp (x * ((1 + k : ℕ) : ℝ)) := by
        rw [mul_left_comm (Real.exp (-x)), hexp]; ring
      _ = _ := by
        dsimp [treeDSPLTailWeight]; rw [hfac_rel, hpow]
        field_simp [hs0, hfac2, hmk0]
        nlinarith [hdiff]
  linarith

private lemma sum_treeDSPL_eq_one {s : ℕ} (hs : 2 ≤ s) :
    ∑ ℓ ∈ Finset.Icc 1 (s - 1), treeDSPL s ℓ = 1 := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have ht := treeDSPL_geom_telescope hs 0
  simp only [neg_zero, Real.exp_zero, sub_self, zero_mul, one_mul] at ht
  have h1 : (1 / (s : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 (s - 1), treeDSPL s ℓ = 1 / (s : ℝ) := by linarith
  exact mul_left_cancel₀ (one_div_ne_zero hs0) (h1.trans (mul_one _).symm)

/-- Closed form of the conditional tree DSPL moment generating function $M(x)$ for $s \ge 2$
(Eq. 38). -/
theorem treeDSPLMGF_eq_closedForm {s : ℕ} (hs : 2 ≤ s) (x : ℝ) :
    treeDSPLMGF s x = treeDSPLMGFClosedForm s x := by
  have htele := treeDSPL_geom_telescope hs x
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = m + 2 := ⟨s - 2, by omega⟩
  have hs0 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs1 : ((m + 2 : ℕ) : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast (show m + 2 ≠ 1 by omega))
  rw [treeDSPLMGFClosedForm_def]
  have hgamma :
      Real.upperIncompleteGamma (((m + 2 : ℕ) : ℝ) + 1) (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) =
        ((m + 2).factorial : ℝ) * Real.exp (-(((m + 2 : ℕ) : ℝ) * Real.exp (-x))) *
          ∑ k ∈ Finset.range (m + 2 + 1),
            (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ k / (k.factorial : ℝ) := by
    rw [show (((m + 2 : ℕ) : ℝ) + 1) = ((m + 2 + 1 : ℕ) : ℝ) by push_cast; ring]
    exact Real.upperIncompleteGamma_nat_add_one (m + 2) (by positivity)
  rw [hgamma]
  have hexp_cancel :
      Real.exp (-x) * Real.exp (((m + 2 : ℕ) : ℝ) * (x + Real.exp (-x))) *
          Real.exp (-(((m + 2 : ℕ) : ℝ) * Real.exp (-x))) =
        Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsum_split :
      ∑ k ∈ Finset.range (m + 2 + 1),
          (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ k / (k.factorial : ℝ) =
        ((∑ k ∈ Finset.range (m + 1),
            (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ k / (k.factorial : ℝ)) +
          (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ (m + 1) / ((m + 1).factorial : ℝ)) +
          (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ (m + 2) / ((m + 2).factorial : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hfac_s : ((m + 2).factorial : ℝ) =
      ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hterm_s :
      (((m + 2).factorial : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (m + 2)) *
          Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) *
          ((((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ (m + 2) / ((m + 2).factorial : ℝ)) =
        Real.exp (-x) := by
    have hfac0 : ((m + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hpow : ((m + 2 : ℕ) : ℝ) ^ (m + 2) ≠ 0 := pow_ne_zero _ hs0
    rw [mul_pow, ← Real.exp_nat_mul]
    calc
      _ = Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) * Real.exp (((m + 2 : ℕ) : ℝ) * -x) := by
        field_simp [hfac0, hpow]
      _ = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
  have hterm_s1 :
      (((m + 2).factorial : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (m + 2)) *
          Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) *
          ((((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        1 := by
    have hfac1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hpow1 : ((m + 2 : ℕ) : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hs0
    rw [mul_pow, ← Real.exp_nat_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    calc
      _ = Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) * Real.exp (((m + 1 : ℕ) : ℝ) * -x) := by
        field_simp [hs0, hfac1, hpow1]
      _ = 1 := by
        rw [← Real.exp_add,
          show (((m + 2 : ℕ) : ℝ) - 1) * x + ((m + 1 : ℕ) : ℝ) * -x = 0 by push_cast; ring,
          Real.exp_zero]
  have hterm_body :
      (((m + 2).factorial : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (m + 2)) *
          Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) *
          (∑ k ∈ Finset.range (m + 1),
            (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ k / (k.factorial : ℝ)) =
        (((m + 2 : ℕ) : ℝ) - 1) *
          ∑ k ∈ Finset.range (m + 1),
            treeDSPLTailWeight (m + 2) (1 + k) * Real.exp (x * ((1 + k : ℕ) : ℝ)) := by
    rw [← Finset.sum_range_reflect
      (fun k ↦ (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ k / (k.factorial : ℝ)) (m + 1),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k < m + 1 := Finset.mem_range.1 hk
    have hkm : k ≤ m := Nat.le_of_lt_succ hkr
    have hk_add : k + (m - k) = m := Nat.add_sub_of_le hkm
    have hidx1 : m + 1 - 1 - k = m - k := by omega
    have hidx2 : m + 2 - (1 + k) - 1 = m - k := by omega
    have hexp_eq : m + 2 = (1 + k + (m - k)) + 1 := by
      linarith [hk_add, show 1 + k + (m - k) = 1 + (k + (m - k)) by ring]
    have hpow_rel : ((m + 2 : ℕ) : ℝ) ^ (m + 2) =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) ^ (1 + k) * ((m + 2 : ℕ) : ℝ) ^ (m - k)) := by
      calc
        ((m + 2 : ℕ) : ℝ) ^ (m + 2) = ((m + 2 : ℕ) : ℝ) ^ ((1 + k + (m - k)) + 1) :=
          congrArg (((m + 2 : ℕ) : ℝ) ^ ·) hexp_eq
        _ = ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) ^ (1 + k) * ((m + 2 : ℕ) : ℝ) ^ (m - k)) := by
          rw [pow_succ', pow_add]
    have hpow0 : ((m + 2 : ℕ) : ℝ) ^ (m - k) ≠ 0 := pow_ne_zero _ hs0
    have hpow1 : ((m + 2 : ℕ) : ℝ) ^ (1 + k) ≠ 0 := pow_ne_zero _ hs0
    have hfac0 : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hidx1, mul_pow, ← Real.exp_nat_mul]
    dsimp [treeDSPLTailWeight]
    rw [hidx2, show m + 2 - 2 = m by omega, hfac_s, hpow_rel]
    have hcancel :
        (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (m.factorial : ℝ)) /
            (((m + 2 : ℕ) : ℝ) *
              (((m + 2 : ℕ) : ℝ) ^ (1 + k) * ((m + 2 : ℕ) : ℝ) ^ (m - k))) *
          Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) *
          (((m + 2 : ℕ) : ℝ) ^ (m - k) * Real.exp (((m - k : ℕ) : ℝ) * -x) /
            ((m - k).factorial : ℝ)) =
        (((m + 2 : ℕ) : ℝ) - 1) *
          ((m.factorial : ℝ) / (((m + 2 : ℕ) : ℝ) ^ (1 + k) * ((m - k).factorial : ℝ))) *
          (Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) * Real.exp (((m - k : ℕ) : ℝ) * -x)) := by
      rw [mul_assoc ((m + 2 : ℕ) : ℝ), mul_div_mul_left _ _ hs0,
        div_mul_eq_mul_div, div_mul_div_comm]
      have hnum :
          (((m + 2 : ℕ) : ℝ) - 1) * (m.factorial : ℝ) *
              Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) *
              (((m + 2 : ℕ) : ℝ) ^ (m - k) * Real.exp (((m - k : ℕ) : ℝ) * -x)) =
            ((m + 2 : ℕ) : ℝ) ^ (m - k) *
              ((((m + 2 : ℕ) : ℝ) - 1) * (m.factorial : ℝ) *
                Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) *
                Real.exp (((m - k : ℕ) : ℝ) * -x)) := by ring
      have hden :
          ((m + 2 : ℕ) : ℝ) ^ (1 + k) * ((m + 2 : ℕ) : ℝ) ^ (m - k) *
              ((m - k).factorial : ℝ) =
            ((m + 2 : ℕ) : ℝ) ^ (m - k) *
              (((m + 2 : ℕ) : ℝ) ^ (1 + k) * ((m - k).factorial : ℝ)) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ hpow0]
      ring
    rw [hcancel, ← Real.exp_add, ← mul_assoc]; congr 2
    rw [Nat.cast_sub hkm]; push_cast; ring
  have hpre :
      (Real.exp (-x) / ((m + 2 : ℕ) : ℝ) ^ (m + 2)) * (1 - Real.exp (-x)) *
          Real.exp (((m + 2 : ℕ) : ℝ) * (x + Real.exp (-x))) *
          (((m + 2).factorial : ℝ) * Real.exp (-(((m + 2 : ℕ) : ℝ) * Real.exp (-x))) *
            ∑ k ∈ Finset.range (m + 2 + 1),
              (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ k / (k.factorial : ℝ)) =
        (1 - Real.exp (-x)) *
          ((((m + 2).factorial : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (m + 2)) *
            Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) *
            ∑ k ∈ Finset.range (m + 2 + 1),
              (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ k / (k.factorial : ℝ)) := by
    calc
      _ = (1 - Real.exp (-x)) *
            ((((m + 2).factorial : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (m + 2)) *
              (Real.exp (-x) * Real.exp (((m + 2 : ℕ) : ℝ) * (x + Real.exp (-x))) *
                Real.exp (-(((m + 2 : ℕ) : ℝ) * Real.exp (-x)))) *
              ∑ k ∈ Finset.range (m + 2 + 1),
                (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ k / (k.factorial : ℝ)) := by ring
      _ = _ := by rw [hexp_cancel]
  have hexp2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show m + 2 - 1 = m + 1 by omega] at htele
  have hmain :
      (1 - Real.exp (-x)) *
          ((((m + 2).factorial : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (m + 2)) *
            Real.exp ((((m + 2 : ℕ) : ℝ) - 1) * x) *
            ∑ k ∈ Finset.range (m + 2 + 1),
              (((m + 2 : ℕ) : ℝ) * Real.exp (-x)) ^ k / (k.factorial : ℝ)) =
        (((m + 2 : ℕ) : ℝ) - 1) / ((m + 2 : ℕ) : ℝ) * treeDSPLMGF (m + 2) x +
          (1 / ((m + 2 : ℕ) : ℝ) - Real.exp (-2 * x)) := by
    simp only [hsum_split, mul_add, hterm_body, hterm_s1, hterm_s, treeDSPLMGF_def,
      show m + 2 - 1 = m + 1 by omega]
    calc
      _ = (((m + 2 : ℕ) : ℝ) - 1) *
            ((1 - Real.exp (-x)) *
              ∑ k ∈ Finset.range (m + 1),
                treeDSPLTailWeight (m + 2) (1 + k) * Real.exp (x * ((1 + k : ℕ) : ℝ))) +
          (1 - Real.exp (-x) * Real.exp (-x)) := by ring
      _ = (((m + 2 : ℕ) : ℝ) - 1) *
            ((1 / ((m + 2 : ℕ) : ℝ)) *
                ∑ ℓ ∈ Finset.Icc 1 (m + 1), Real.exp (x * (ℓ : ℝ)) * treeDSPL (m + 2) ℓ -
              1 / ((m + 2 : ℕ) : ℝ)) +
          (1 - Real.exp (-2 * x)) := by rw [htele, hexp2]
      _ = _ := by field_simp [hs0]; ring
  rw [hpre, hmain]
  field_simp [hs0, hs1]; ring

/-! ### Section III.2: Derivatives of $M(x)$ and Exact Moments (Eqs. 40–43) -/

private lemma hasDerivAt_treeDSPLMGF_x {s : ℕ} (x : ℝ) :
    HasDerivAt (treeDSPLMGF s)
      (∑ ℓ ∈ Finset.Icc 1 (s - 1), (ℓ : ℝ) * Real.exp (x * (ℓ : ℝ)) * treeDSPL s ℓ) x := by
  have hsum := HasDerivAt.sum fun ℓ (_ : ℓ ∈ Finset.Icc 1 (s - 1)) ↦
    (((hasDerivAt_id x).mul_const (ℓ : ℝ)).exp).mul_const (treeDSPL s ℓ)
  have heq : (∑ ℓ ∈ Finset.Icc 1 (s - 1),
      fun t : ℝ ↦ Real.exp (id t * (ℓ : ℝ)) * treeDSPL s ℓ) = treeDSPLMGF s :=
    funext fun t ↦ by simp [Finset.sum_apply, treeDSPLMGF_def]
  rw [heq] at hsum
  exact hsum.congr_deriv (Finset.sum_congr rfl fun ℓ _ ↦ by simp [mul_comm])

/-- First derivative of the moment generating function $M(x)$ at $x = 0$, giving the first
moment $\mathbb{E}[L \mid S = s]$ (Eq. 40 for $n = 1$). -/
theorem hasDerivAt_treeDSPLMGF_zero {s : ℕ} :
    HasDerivAt (treeDSPLMGF s)
      (∑ ℓ ∈ Finset.Icc 1 (s - 1), (ℓ : ℝ) * treeDSPL s ℓ) 0 := by
  simpa using hasDerivAt_treeDSPLMGF_x (s := s) 0

/-- Second derivative of the moment generating function $M(x)$ at $x = 0$, giving the second
moment $\mathbb{E}[L^2 \mid S = s]$ (Eq. 40 for $n = 2$). -/
theorem hasDerivAt_snd_treeDSPLMGF_zero {s : ℕ} :
    HasDerivAt
      (fun x : ℝ ↦ ∑ ℓ ∈ Finset.Icc 1 (s - 1), (ℓ : ℝ) * Real.exp (x * (ℓ : ℝ)) * treeDSPL s ℓ)
      (∑ ℓ ∈ Finset.Icc 1 (s - 1), (ℓ : ℝ) ^ 2 * treeDSPL s ℓ) 0 := by
  have hsum := HasDerivAt.sum fun ℓ (_ : ℓ ∈ Finset.Icc 1 (s - 1)) ↦
    ((((hasDerivAt_id (0 : ℝ)).mul_const (ℓ : ℝ)).exp).const_mul (ℓ : ℝ)).mul_const
      (treeDSPL s ℓ)
  have heq : (∑ ℓ ∈ Finset.Icc 1 (s - 1),
      fun t : ℝ ↦ (ℓ : ℝ) * Real.exp (id t * (ℓ : ℝ)) * treeDSPL s ℓ) =
      fun x : ℝ ↦ ∑ ℓ ∈ Finset.Icc 1 (s - 1), (ℓ : ℝ) * Real.exp (x * (ℓ : ℝ)) * treeDSPL s ℓ :=
    funext fun t ↦ by simp [Finset.sum_apply]
  rw [heq] at hsum
  refine hsum.congr_deriv (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  dsimp only [id_eq]; simp only [zero_mul, Real.exp_zero]; ring

private noncomputable def mgfGammaCore (s : ℕ) (x : ℝ) : ℝ :=
  (1 / (s : ℝ) ^ s) * Real.exp (((s : ℝ) - 1) * x + (s : ℝ) * Real.exp (-x)) *
    Real.upperIncompleteGamma ((s : ℝ) + 1) ((s : ℝ) * Real.exp (-x))

private noncomputable def mgfGammaCoreDeriv (s : ℕ) (x : ℝ) : ℝ :=
  (1 / (s : ℝ) ^ s) *
    (Real.exp (((s : ℝ) - 1) * x + (s : ℝ) * Real.exp (-x)) *
        (((s : ℝ) - 1) - (s : ℝ) * Real.exp (-x)) *
        Real.upperIncompleteGamma ((s : ℝ) + 1) ((s : ℝ) * Real.exp (-x)) +
      Real.exp (((s : ℝ) - 1) * x + (s : ℝ) * Real.exp (-x)) *
        (((s : ℝ) * Real.exp (-x)) ^ (s : ℝ) * Real.exp (-((s : ℝ) * Real.exp (-x))) *
          ((s : ℝ) * Real.exp (-x))))

private lemma hasDerivAt_mgfGammaCore {s : ℕ} (hs : 2 ≤ s) (x : ℝ) :
    HasDerivAt (mgfGammaCore s) (mgfGammaCoreDeriv s x) x := by
  have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
  have hexp_neg : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have harg : HasDerivAt (fun t : ℝ ↦ (s : ℝ) * Real.exp (-t))
      (-((s : ℝ) * Real.exp (-x))) x := by
    simpa [mul_neg] using hexp_neg.const_mul (s : ℝ)
  have hphi : HasDerivAt (fun t : ℝ ↦ ((s : ℝ) - 1) * t + (s : ℝ) * Real.exp (-t))
      (((s : ℝ) - 1) - (s : ℝ) * Real.exp (-x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ((s : ℝ) - 1) * t) ((s : ℝ) - 1) x := by
      simpa using (hasDerivAt_id x).const_mul ((s : ℝ) - 1)
    exact (hlin.add harg).congr_deriv (by ring)
  have hgam :
      HasDerivAt (fun t : ℝ ↦ Real.upperIncompleteGamma ((s : ℝ) + 1) ((s : ℝ) * Real.exp (-t)))
        (-(((s : ℝ) * Real.exp (-x)) ^ (((s : ℝ) + 1) - 1) *
            Real.exp (-((s : ℝ) * Real.exp (-x)))) *
          (-((s : ℝ) * Real.exp (-x)))) x :=
    (Real.hasDerivAt_upperIncompleteGamma ((s : ℝ) + 1) (mul_pos hs0 (Real.exp_pos (-x)))).comp
      x harg
  have hprod := (hphi.exp.mul hgam).const_mul (1 / (s : ℝ) ^ s)
  dsimp only [Pi.mul_apply] at hprod
  have heq :
      (fun y : ℝ ↦ 1 / (s : ℝ) ^ s *
        (Real.exp (((s : ℝ) - 1) * y + (s : ℝ) * Real.exp (-y)) *
          Real.upperIncompleteGamma ((s : ℝ) + 1) ((s : ℝ) * Real.exp (-y)))) =
      mgfGammaCore s := by ext y; dsimp [mgfGammaCore]; ring
  rw [heq] at hprod
  refine hprod.congr_deriv ?_
  dsimp [mgfGammaCoreDeriv]; rw [add_sub_cancel_right]; ring

private lemma hasDerivAt_treeDSPLMGFClosedForm {s : ℕ} (hs : 2 ≤ s) (x : ℝ) :
    HasDerivAt (treeDSPLMGFClosedForm s)
      (((s : ℝ) / ((s : ℝ) - 1)) *
        (-2 * Real.exp (-2 * x) + Real.exp (-x) * mgfGammaCore s x +
          (1 - Real.exp (-x)) * mgfGammaCoreDeriv s x)) x := by
  have hexp2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t) - 1 / (s : ℝ))
      (-2 * Real.exp (-2 * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    simpa [mul_comm] using (h1.exp).sub_const (1 / (s : ℝ))
  have hexp1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
    simpa using ((hasDerivAt_neg x).exp).const_sub (1 : ℝ)
  have hbody := (hexp2.add (hexp1.mul (hasDerivAt_mgfGammaCore hs x))).const_mul
    ((s : ℝ) / ((s : ℝ) - 1))
  dsimp only [Pi.add_apply, Pi.mul_apply] at hbody
  have heq :
      (fun t : ℝ ↦
        ((s : ℝ) / ((s : ℝ) - 1)) *
          ((Real.exp (-2 * t) - 1 / (s : ℝ)) + (1 - Real.exp (-t)) * mgfGammaCore s t)) =
      treeDSPLMGFClosedForm s := by
    ext t; rw [treeDSPLMGFClosedForm_def]; dsimp [mgfGammaCore]
    have hexp_join :
        Real.exp (-t) * Real.exp ((s : ℝ) * (t + Real.exp (-t))) =
          Real.exp (((s : ℝ) - 1) * t + (s : ℝ) * Real.exp (-t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      _ = ((s : ℝ) / ((s : ℝ) - 1)) *
          ((Real.exp (-2 * t) - 1 / (s : ℝ)) +
            (1 / (s : ℝ) ^ s) * (1 - Real.exp (-t)) *
              (Real.exp (-t) * Real.exp ((s : ℝ) * (t + Real.exp (-t)))) *
              Real.upperIncompleteGamma ((s : ℝ) + 1) ((s : ℝ) * Real.exp (-t))) := by
        rw [hexp_join]; ring
      _ = _ := by ring
  rw [heq] at hbody
  exact hbody.congr_deriv (by ring)

/-- Exact first moment $\mathbb{E}[L \mid S = s]$ on trees of size $s \ge 2$
(Eq. 41). -/
theorem treeDSPLMean_eq_sum {s : ℕ} (hs : 2 ≤ s) :
    ∑ ℓ ∈ Finset.Icc 1 (s - 1), (ℓ : ℝ) * treeDSPL s ℓ = treeDSPLMean s := by
  have h2 := hasDerivAt_treeDSPLMGFClosedForm hs 0
  rw [← funext (treeDSPLMGF_eq_closedForm hs)] at h2
  rw [(hasDerivAt_treeDSPLMGF_zero (s := s)).unique h2, treeDSPLMean_def, ite_eq_left hs]
  dsimp [mgfGammaCore]
  simp only [neg_zero, mul_zero, Real.exp_zero, sub_self, zero_mul, add_zero, zero_add, mul_one]
  rw [Real.rpow_neg (Nat.cast_nonneg s), Real.rpow_natCast, one_div]
  ring

/-- Exact second moment $\mathbb{E}[L^2 \mid S = s]$ on trees of size $s \ge 2$
(Eq. 42). -/
theorem treeDSPLSecondMoment_eq_sum {s : ℕ} (hs : 2 ≤ s) :
    ∑ ℓ ∈ Finset.Icc 1 (s - 1), (ℓ : ℝ) ^ 2 * treeDSPL s ℓ = treeDSPLSecondMoment s := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs1 : (s : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (show s ≠ 1 by omega))
  have hpos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
  have hderiv_all : ∀ x : ℝ,
      (∑ ℓ ∈ Finset.Icc 1 (s - 1), (ℓ : ℝ) * Real.exp (x * (ℓ : ℝ)) * treeDSPL s ℓ) =
        ((s : ℝ) / ((s : ℝ) - 1)) *
          (-2 * Real.exp (-2 * x) + Real.exp (-x) * mgfGammaCore s x +
            (1 - Real.exp (-x)) * mgfGammaCoreDeriv s x) := by
    intro x
    have hb := hasDerivAt_treeDSPLMGFClosedForm hs x
    rw [← funext (treeDSPLMGF_eq_closedForm hs)] at hb
    exact (hasDerivAt_treeDSPLMGF_x x).unique hb
  have hdiff_core_deriv : DifferentiableAt ℝ (mgfGammaCoreDeriv s) 0 := by
    have hexp_neg : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp (-t)) 0 :=
      (differentiableAt_id.neg).exp
    have hphi : DifferentiableAt ℝ (fun t : ℝ ↦ ((s : ℝ) - 1) * t + (s : ℝ) * Real.exp (-t)) 0 :=
      (differentiableAt_id.const_mul ((s : ℝ) - 1)).add (hexp_neg.const_mul (s : ℝ))
    have hgam :
        DifferentiableAt ℝ
          (fun t : ℝ ↦ Real.upperIncompleteGamma ((s : ℝ) + 1) ((s : ℝ) * Real.exp (-t))) 0 :=
      ((Real.hasDerivAt_upperIncompleteGamma ((s : ℝ) + 1) (by positivity)).differentiableAt).comp
        0 (hexp_neg.const_mul (s : ℝ))
    have hrpow :
        DifferentiableAt ℝ (fun t : ℝ ↦ ((s : ℝ) * Real.exp (-t)) ^ (s : ℝ)) 0 :=
      (hexp_neg.const_mul (s : ℝ)).rpow_const (Or.inl (by positivity))
    have hexp_gam :
        DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp (-((s : ℝ) * Real.exp (-t)))) 0 :=
      ((hexp_neg.const_mul (s : ℝ)).neg).exp
    unfold mgfGammaCoreDeriv
    exact (((hphi.exp.mul (differentiableAt_const _ |>.sub (hexp_neg.const_mul _))).mul hgam).add
      (hphi.exp.mul ((hrpow.mul hexp_gam).mul (hexp_neg.const_mul _)))).const_mul _
  have hexp2 : HasDerivAt (fun t : ℝ ↦ -2 * Real.exp (-2 * t)) 4 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
    exact ((h1.exp).const_mul (-2 : ℝ)).congr_deriv (by simp; ring)
  have hexp1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_neg (0 : ℝ)).exp
  have h1m : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).exp).const_sub (1 : ℝ)
  have hclosed2 :=
    ((hexp2.add (hexp1.mul (hasDerivAt_mgfGammaCore hs 0))).add
      (h1m.mul hdiff_core_deriv.hasDerivAt)).const_mul ((s : ℝ) / ((s : ℝ) - 1))
  dsimp only [Pi.add_apply, Pi.mul_apply] at hclosed2
  rw [← funext hderiv_all] at hclosed2
  rw [hasDerivAt_snd_treeDSPLMGF_zero.unique hclosed2, treeDSPLSecondMoment_def, ite_eq_left hs]
  dsimp [mgfGammaCore, mgfGammaCoreDeriv]
  simp only [neg_zero, mul_zero, Real.exp_zero, sub_self, zero_mul, add_zero, zero_add, mul_one,
    one_div]
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  have hexp_c : Real.exp (-(s : ℝ)) * Real.exp (s : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpow : (s : ℝ) ^ s ≠ 0 := pow_ne_zero s hs0
  field_simp [hs0, hs1, hpow]
  linear_combination 2 * (s : ℝ) * (s : ℝ) ^ s * hexp_c

/-- Exact variance $\mathrm{Var}(L \mid S = s)$ on trees of size $s \ge 2$
(Eq. 43). -/
theorem treeDSPLVar_eq_sum {s : ℕ} (hs : 2 ≤ s) :
    ∑ ℓ ∈ Finset.Icc 1 (s - 1), ((ℓ : ℝ) - treeDSPLMean s) ^ 2 * treeDSPL s ℓ =
      treeDSPLVar s := by
  have hexpand :
      ∑ ℓ ∈ Finset.Icc 1 (s - 1), ((ℓ : ℝ) - treeDSPLMean s) ^ 2 * treeDSPL s ℓ =
        (∑ ℓ ∈ Finset.Icc 1 (s - 1), (ℓ : ℝ) ^ 2 * treeDSPL s ℓ) -
          2 * treeDSPLMean s * (∑ ℓ ∈ Finset.Icc 1 (s - 1), (ℓ : ℝ) * treeDSPL s ℓ) +
          (treeDSPLMean s) ^ 2 * (∑ ℓ ∈ Finset.Icc 1 (s - 1), treeDSPL s ℓ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hexpand, treeDSPLSecondMoment_eq_sum hs, treeDSPLMean_eq_sum hs, sum_treeDSPL_eq_one hs,
    treeDSPLVar_def]
  ring

/-! ### Section III.3: Asymptotic Expansions of $\Gamma(s, s)$ and Moments (Eqs. 44–48) -/

/-- Recurrence $\Gamma(s + 1, s) = s \Gamma(s, s) + s^s e^{-s}$ for $s \ge 1$ (Eq. 45). -/
theorem upperIncompleteGamma_succ_self (s : ℕ) (hs : 1 ≤ s) :
    Real.upperIncompleteGamma ((s : ℝ) + 1) (s : ℝ) =
      (s : ℝ) * Real.upperIncompleteGamma (s : ℝ) (s : ℝ) +
        (s : ℝ) ^ (s : ℝ) * Real.exp (-(s : ℝ)) :=
  Real.upperIncompleteGamma_add_one (Nat.cast_pos.2 hs) (Nat.cast_nonneg s)

private noncomputable def logExcess (u : ℝ) : ℝ :=
  u - Real.log (1 + u)

private lemma hasDerivAt_logExcess {u : ℝ} (hu : -1 < u) :
    HasDerivAt logExcess (u / (1 + u)) u := by
  have hu1 : 1 + u ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
    simpa using (hasDerivAt_id u).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + u)⁻¹) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hu1).comp u h1
  refine ((hasDerivAt_id u).sub hlog).congr_deriv ?_
  field_simp [hu1]; ring

private lemma strictMonoOn_logExcess : StrictMonoOn logExcess (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun u hu ↦ ?_
  · intro u hu
    have hu0 : (0 : ℝ) ≤ u := hu
    exact (hasDerivAt_logExcess (by linarith)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hu
    have hu0 : (0 : ℝ) < u := hu
    rw [(hasDerivAt_logExcess (by linarith)).deriv]
    exact div_pos hu0 (by linarith)

private lemma logExcess_pos {u : ℝ} (hu : 0 < u) : 0 < logExcess u := by
  rw [← show logExcess 0 = 0 by simp [logExcess]]
  exact strictMonoOn_logExcess le_rfl hu.le hu

private lemma logExcess_tendsto_atTop : Tendsto logExcess atTop atTop := by
  have hbound : ∀ u : ℝ, 8 ≤ u → u / 2 - 2 ≤ logExcess u := by
    intro u hu
    have hpos : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.2 (by linarith)
    have hlog : Real.log (1 + u) = 2 * Real.log (Real.sqrt (1 + u)) := by
      have hsq : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
      conv_lhs => rw [← hsq, Real.log_pow]
      norm_num
    have hle : Real.log (Real.sqrt (1 + u)) ≤ Real.sqrt (1 + u) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have hsqrt : Real.sqrt (1 + u) ≤ (u + 4) / 4 := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (u + 4) / 4)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    dsimp [logExcess]
    linarith
  have hlim : Tendsto (fun u : ℝ ↦ u / 2 - 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-2) (tendsto_id.atTop_mul_const (by norm_num))
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop 8 |>.mono hbound) hlim

private lemma bijOn_logExcess : Set.BijOn logExcess (Ioi 0) (Ioi 0) := by
  refine ⟨fun u hu ↦ logExcess_pos hu, strictMonoOn_logExcess.injOn.mono Ioi_subset_Ici_self, ?_⟩
  intro w hw
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (logExcess_tendsto_atTop.eventually_gt_atTop w)
  let b : ℝ := max M 1
  have hb0 : 0 ≤ b := le_trans zero_le_one (le_max_right M 1)
  have hcont : ContinuousOn logExcess (Icc 0 b) := fun u hu ↦
    (hasDerivAt_logExcess (by linarith [hu.1])).continuousAt.continuousWithinAt
  have hmem : w ∈ Icc (logExcess 0) (logExcess b) := by
    rw [show logExcess 0 = 0 by simp [logExcess]]
    exact ⟨le_of_lt hw, (hM b (le_max_left M 1)).le⟩
  obtain ⟨u, hu, huw⟩ := intermediate_value_Icc hb0 hcont hmem
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simp [logExcess] at huw; linarith [show (0 : ℝ) < w from hw]
    · exact hpos
  exact ⟨u, hu_pos, huw⟩

private noncomputable def logExcessInv (w : ℝ) : ℝ :=
  Function.invFunOn logExcess (Ioi 0) w

private lemma logExcessInv_pos {w : ℝ} (hw : 0 < w) : 0 < logExcessInv w :=
  Set.SurjOn.mapsTo_invFunOn bijOn_logExcess.2.2 hw

private lemma logExcess_logExcessInv {w : ℝ} (hw : 0 < w) :
    logExcess (logExcessInv w) = w :=
  Set.SurjOn.rightInvOn_invFunOn bijOn_logExcess.2.2 hw

private lemma logExcessInv_logExcess {u : ℝ} (hu : 0 < u) :
    logExcessInv (logExcess u) = u :=
  Set.InjOn.leftInvOn_invFunOn bijOn_logExcess.2.1 hu

private lemma strictMonoOn_logExcessInv : StrictMonoOn logExcessInv (Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  by_contra hle
  push Not at hle
  have h1 := strictMonoOn_logExcess.monotoneOn (le_of_lt (logExcessInv_pos hw₂))
    (le_of_lt (logExcessInv_pos hw₁)) hle
  rw [logExcess_logExcessInv hw₂, logExcess_logExcessInv hw₁] at h1
  linarith

private lemma log_one_add_poly_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ Real.log (1 + u) ∧
      Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    simpa [Function.comp_def] using (Real.hasDerivAt_log (by linarith [hx.1])).comp x h1
  have hcont_log : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Icc 0 1) :=
    Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
      fun x hx ↦ ne_of_gt (by linarith [hx.1])
  constructor
  · let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
    have hf_deriv : ∀ x ∈ interior (Icc (0 : ℝ) 1),
        HasDerivAt f ((1 + x)⁻¹ - (1 - x + x ^ 2 - x ^ 3)) x := by
      intro x hx
      rw [interior_Icc] at hx
      have hp : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
          (1 - x + x ^ 2 - x ^ 3) x := by
        refine (((hasDerivAt_id x).sub (((hasDerivAt_pow 2 x).div_const 2))).add
          ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_pow 4 x).div_const 4)
          |>.congr_deriv ?_
        norm_num
      exact (hderiv x hx).sub hp
    have hf_mono : MonotoneOn f (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (hcont_log.sub (by fun_prop))
        (fun x hx ↦ (hf_deriv x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [(hf_deriv x hx).deriv]
      rw [interior_Icc] at hx
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have hrew : (1 + x)⁻¹ - (1 - x + x ^ 2 - x ^ 3) = x ^ 4 / (1 + x) := by
        field_simp [h1x.ne']; ring
      rw [hrew]
      exact div_nonneg (pow_nonneg hx.1.le 4) h1x.le
    have h0 := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
    dsimp [f] at h0; norm_num at h0; linarith
  · let g : ℝ → ℝ := fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
    have hg_deriv : ∀ x ∈ interior (Icc (0 : ℝ) 1),
        HasDerivAt g ((1 - x + x ^ 2) - (1 + x)⁻¹) x := by
      intro x hx
      rw [interior_Icc] at hx
      have hp : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2 + t ^ 3 / 3) (1 - x + x ^ 2) x := by
        refine ((hasDerivAt_id x).sub (((hasDerivAt_pow 2 x).div_const 2))).add
          ((hasDerivAt_pow 3 x).div_const 3) |>.congr_deriv ?_
        norm_num
      exact hp.sub (hderiv x hx)
    have hg_mono : MonotoneOn g (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((by fun_prop : Continuous (fun t : ℝ ↦ t - t ^ 2 / 2 + t ^ 3 / 3)).continuousOn.sub
          hcont_log)
        (fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [(hg_deriv x hx).deriv]
      rw [interior_Icc] at hx
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have hrew : (1 - x + x ^ 2) - (1 + x)⁻¹ = x ^ 3 / (1 + x) := by
        field_simp [h1x.ne']; ring
      rw [hrew]
      exact div_nonneg (pow_nonneg hx.1.le 3) h1x.le
    have h0 := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
    dsimp [g] at h0; norm_num at h0; linarith

private lemma logExcessInv_remainder_bound {w : ℝ} (hw : 0 < w) :
    |1 / logExcessInv w - (1 / Real.sqrt (2 * w) - 1 / 3)| ≤ 13 * Real.sqrt w := by
  set u : ℝ := logExcessInv w
  have hu : 0 < u := logExcessInv_pos hw
  have hw_eq : w = u - Real.log (1 + u) := (logExcess_logExcessInv hw).symm
  rcases le_or_gt u 1 with hu1 | hu1
  · obtain ⟨hlow, hhigh⟩ := log_one_add_poly_bounds hu.le hu1
    have hw_lower : u ^ 2 - 2 * u ^ 3 / 3 ≤ 2 * w := by linarith
    have hw_upper : 2 * w ≤ u ^ 2 - 2 * u ^ 3 / 3 + u ^ 4 / 2 := by linarith
    have hu3_le : u ^ 3 ≤ u ^ 2 := by nlinarith
    have hw_third : u ^ 2 / 3 ≤ 2 * w := by linarith
    have hu_le_sqrt : u ≤ Real.sqrt (6 * w) := by
      rw [← Real.sqrt_sq hu.le]; exact Real.sqrt_le_sqrt (by linarith)
    set A : ℝ := 1 / u + 1 / 3
    set B : ℝ := 1 / Real.sqrt (2 * w)
    have hA : 0 < A := by positivity
    have hB : 0 < B := by positivity
    have hsqA : A ^ 2 = (9 + 6 * u + u ^ 2) / (9 * u ^ 2) := by
      dsimp [A]; field_simp [hu.ne']; ring
    have hsqB : B ^ 2 = 1 / (2 * w) := by
      dsimp [B]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hdiff_sq : |A ^ 2 - B ^ 2| ≤ 8 / 3 := by
      have hrew : A ^ 2 - B ^ 2 = ((9 + 6 * u + u ^ 2) * (2 * w) - 9 * u ^ 2) /
          (9 * u ^ 2 * (2 * w)) := by
        rw [hsqA, hsqB]; field_simp [hu.ne', hw.ne']
      rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 9 * u ^ 2 * (2 * w))]
      have hnum_hi : (9 + 6 * u + u ^ 2) * (2 * w) - 9 * u ^ 2 ≤ 8 * u ^ 4 := by
        have hmul := mul_le_mul_of_nonneg_left hw_upper
          (by positivity : (0 : ℝ) ≤ 9 + 6 * u + u ^ 2)
        have hu5 : u ^ 5 ≤ u ^ 4 := by nlinarith [pow_nonneg hu.le 4]
        have hu6 : u ^ 6 ≤ u ^ 4 := by nlinarith [pow_nonneg hu.le 4]
        linarith [show (9 + 6 * u + u ^ 2) * (u ^ 2 - 2 * u ^ 3 / 3 + u ^ 4 / 2) - 9 * u ^ 2 =
            3 / 2 * u ^ 4 + 7 / 3 * u ^ 5 + 1 / 2 * u ^ 6 by ring]
      have hnum_lo : -(8 * u ^ 4) ≤ (9 + 6 * u + u ^ 2) * (2 * w) - 9 * u ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hw_lower
          (by positivity : (0 : ℝ) ≤ 9 + 6 * u + u ^ 2)
        have hu5 : u ^ 5 ≤ u ^ 4 := by nlinarith [pow_nonneg hu.le 4]
        linarith [show (9 + 6 * u + u ^ 2) * (u ^ 2 - 2 * u ^ 3 / 3) - 9 * u ^ 2 =
            -3 * u ^ 4 - 2 / 3 * u ^ 5 by ring]
      have habs_num : |(9 + 6 * u + u ^ 2) * (2 * w) - 9 * u ^ 2| ≤ 8 * u ^ 4 :=
        abs_le.2 ⟨hnum_lo, hnum_hi⟩
      have hden : 3 * u ^ 4 ≤ 9 * u ^ 2 * (2 * w) := by
        have : 0 ≤ 9 * u ^ 2 := by positivity
        nlinarith
      calc
        _ ≤ (8 * u ^ 4) / (9 * u ^ 2 * (2 * w)) :=
          div_le_div_of_nonneg_right habs_num (by positivity)
        _ ≤ (8 * u ^ 4) / (3 * u ^ 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 8 / 3 := by field_simp [pow_ne_zero 4 hu.ne']
    have hAB : |A - B| ≤ u * |A ^ 2 - B ^ 2| := by
      have h1 : |A - B| * (A + B) = |A ^ 2 - B ^ 2| := by
        rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, abs_mul, abs_of_pos (add_pos hA hB)]
      have h2 : 1 / u ≤ A + B := by dsimp [A]; linarith
      calc
        |A - B| = u * (|A - B| * (1 / u)) := by field_simp [hu.ne']
        _ ≤ u * (|A - B| * (A + B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) hu.le
        _ = u * |A ^ 2 - B ^ 2| := by rw [h1]
    have hsqrt6 : Real.sqrt (6 * w) ≤ 3 * Real.sqrt w := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 6 ≤ 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg w]
    rw [show |1 / u - (1 / Real.sqrt (2 * w) - 1 / 3)| = |A - B| by dsimp [A, B]; ring_nf]
    calc
      |A - B| ≤ u * |A ^ 2 - B ^ 2| := hAB
      _ ≤ Real.sqrt (6 * w) * (8 / 3) :=
        mul_le_mul hu_le_sqrt hdiff_sq (abs_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ (3 * Real.sqrt w) * (8 / 3) := by linarith
      _ ≤ 13 * Real.sqrt w := by nlinarith [Real.sqrt_nonneg w]
  · have hw_ge1 : logExcess 1 ≤ logExcess u :=
      strictMonoOn_logExcess.monotoneOn zero_le_one hu.le hu1.le
    rw [logExcess_logExcessInv hw] at hw_ge1
    have hlog2 : Real.log 2 ≤ 4 / 5 := by
      have h1 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
      have h2 : (2 : ℝ) ≤ Real.exp (4 / 5) := by
        calc
          (2 : ℝ) ≤ (6 / 5 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp (1 / 5)) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
          _ = Real.exp (4 / 5) := by rw [← Real.exp_nat_mul]; norm_num
      calc
        Real.log 2 ≤ Real.log (Real.exp (4 / 5)) := Real.log_le_log (by norm_num) h2
        _ = 4 / 5 := Real.log_exp _
    have hw_ninth : 1 / 9 ≤ w := by
      dsimp [logExcess] at hw_ge1; norm_num at hw_ge1; linarith
    have hsqrt_w : 1 / 3 ≤ Real.sqrt w := by
      have h9 : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
          show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h9]; exact Real.sqrt_le_sqrt hw_ninth
    have hsqrt_2w : 1 / 3 ≤ Real.sqrt (2 * w) :=
      hsqrt_w.trans (Real.sqrt_le_sqrt (by linarith))
    have hinv_u : |1 / u| ≤ 1 := by
      rw [abs_of_pos (one_div_pos.2 hu)]; exact (div_le_one hu).2 hu1.le
    have hinv_2w : |1 / Real.sqrt (2 * w)| ≤ 3 := by
      rw [abs_of_pos (one_div_pos.2 (by linarith)), div_le_iff₀ (by linarith)]; linarith
    have htri : |1 / u - (1 / Real.sqrt (2 * w) - 1 / 3)| ≤
        |1 / u| + |1 / Real.sqrt (2 * w)| + 1 / 3 := by
      have h1 := abs_sub (1 / u) (1 / Real.sqrt (2 * w) - 1 / 3)
      have h2 := abs_sub (1 / Real.sqrt (2 * w)) (1 / 3 : ℝ)
      have h3 : |(1 / 3 : ℝ)| = 1 / 3 := by norm_num
      linarith
    linarith

private lemma upperIncompleteGamma_self_eq_laplace {s : ℕ} (hs : 1 ≤ s) :
    Real.exp (s : ℝ) * (s : ℝ) ^ (1 - (s : ℝ)) *
        Real.upperIncompleteGamma (s : ℝ) (s : ℝ) =
      (s : ℝ) * ∫ w in Ioi (0 : ℝ), Real.exp (-((s : ℝ) * w)) / logExcessInv w := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  rw [Real.upperIncompleteGamma_eq_integral hs_pos.le]
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ t ^ ((s : ℝ) - 1) * Real.exp (-t)) (1 : ℝ) hs_pos
  rw [mul_one, smul_eq_mul] at hscale
  have hgam_eq : ∫ t in Ioi (s : ℝ), t ^ ((s : ℝ) - 1) * Real.exp (-t) =
      (s : ℝ) * ∫ y in Ioi (1 : ℝ), ((s : ℝ) * y) ^ ((s : ℝ) - 1) * Real.exp (-((s : ℝ) * y)) := by
    rw [hscale]; field_simp [hs_ne]
  have hshift :
      ∫ y in Ioi (1 : ℝ), ((s : ℝ) * y) ^ ((s : ℝ) - 1) * Real.exp (-((s : ℝ) * y)) =
        ∫ u in Ioi (0 : ℝ),
          ((s : ℝ) * (u + 1)) ^ ((s : ℝ) - 1) * Real.exp (-((s : ℝ) * (u + 1))) := by
    let g : ℝ → ℝ := fun y ↦ ((s : ℝ) * y) ^ ((s : ℝ) - 1) * Real.exp (-((s : ℝ) * y))
    have h_ind : (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ g (u + 1)) =
        fun u : ℝ ↦ (Ioi (1 : ℝ)).indicator g (u + 1) := by
      ext u
      by_cases hu : (0 : ℝ) < u
      · rw [indicator_of_mem (mem_Ioi.2 hu), indicator_of_mem (mem_Ioi.2 (by linarith))]
      · rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu),
          indicator_of_notMem (fun h ↦ hu (by linarith [mem_Ioi.1 h]))]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, h_ind]
    exact (integral_add_right_eq_self ((Ioi (1 : ℝ)).indicator g) 1).symm
  have hu_congr :
      ∫ u in Ioi (0 : ℝ),
          ((s : ℝ) * (u + 1)) ^ ((s : ℝ) - 1) * Real.exp (-((s : ℝ) * (u + 1))) =
        (s : ℝ) ^ ((s : ℝ) - 1) * Real.exp (-(s : ℝ)) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-((s : ℝ) * logExcess u)) / (1 + u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : (0 : ℝ) < u) ↦ ?_
    have h1u : 0 < 1 + u := by linarith
    have hrpow : ((s : ℝ) * (u + 1)) ^ ((s : ℝ) - 1) =
        (s : ℝ) ^ ((s : ℝ) - 1) * (1 + u) ^ ((s : ℝ) - 1) := by
      rw [Real.mul_rpow hs_pos.le (by linarith), add_comm u 1]
    have h1u_pow : (1 + u) ^ ((s : ℝ) - 1) =
        Real.exp ((s : ℝ) * Real.log (1 + u)) / (1 + u) := by
      rw [Real.rpow_sub h1u, Real.rpow_one, Real.rpow_def_of_pos h1u, mul_comm (Real.log (1 + u))]
    have hexp_split : Real.exp (-((s : ℝ) * (u + 1))) =
        Real.exp (-(s : ℝ)) * Real.exp (-((s : ℝ) * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_join : Real.exp ((s : ℝ) * Real.log (1 + u)) * Real.exp (-((s : ℝ) * u)) =
        Real.exp (-((s : ℝ) * logExcess u)) := by
      rw [← Real.exp_add]; dsimp [logExcess]; congr 1; ring
    rw [hrpow, h1u_pow, hexp_split]
    calc
      _ = (s : ℝ) ^ ((s : ℝ) - 1) * Real.exp (-(s : ℝ)) *
          ((Real.exp ((s : ℝ) * Real.log (1 + u)) * Real.exp (-((s : ℝ) * u))) / (1 + u)) := by
        ring
      _ = _ := by rw [hexp_join]
  have hcov :
      ∫ w in Ioi (0 : ℝ), Real.exp (-((s : ℝ) * w)) / logExcessInv w =
        ∫ u in Ioi (0 : ℝ), Real.exp (-((s : ℝ) * logExcess u)) / (1 + u) := by
    conv_lhs => rw [← bijOn_logExcess.image_eq]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u hu ↦ (hasDerivAt_logExcess (by linarith [show (0 : ℝ) < u from hu])).hasDerivWithinAt)
      bijOn_logExcess.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : (0 : ℝ) < u) ↦ ?_
    rw [smul_eq_mul, abs_of_pos (div_pos hu (by linarith)), logExcessInv_logExcess hu]
    field_simp [hu.ne', (show 1 + u ≠ 0 by linarith)]
  rw [hgam_eq, hshift, hu_congr, ← hcov]
  have hpref :
      Real.exp (s : ℝ) * (s : ℝ) ^ (1 - (s : ℝ)) *
          ((s : ℝ) * ((s : ℝ) ^ ((s : ℝ) - 1) * Real.exp (-(s : ℝ)))) =
        (s : ℝ) := by
    have hexp_c : Real.exp (s : ℝ) * Real.exp (-(s : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrpow_c : (s : ℝ) ^ (1 - (s : ℝ)) * (s : ℝ) ^ ((s : ℝ) - 1) = 1 := by
      rw [← Real.rpow_add hs_pos, show (1 - (s : ℝ)) + ((s : ℝ) - 1) = 0 by ring, Real.rpow_zero]
    calc
      _ = (s : ℝ) * (Real.exp (s : ℝ) * Real.exp (-(s : ℝ))) *
          ((s : ℝ) ^ (1 - (s : ℝ)) * (s : ℝ) ^ ((s : ℝ) - 1)) := by ring
      _ = (s : ℝ) := by rw [hexp_c, hrpow_c]; ring
  calc
    _ = (Real.exp (s : ℝ) * (s : ℝ) ^ (1 - (s : ℝ)) *
          ((s : ℝ) * ((s : ℝ) ^ ((s : ℝ) - 1) * Real.exp (-(s : ℝ))))) *
        ∫ w in Ioi (0 : ℝ), Real.exp (-((s : ℝ) * w)) / logExcessInv w := by ring
    _ = _ := by rw [hpref]

private noncomputable def logExcessInvExt (w : ℝ) : ℝ :=
  if 0 < w then logExcessInv w else 0

private lemma monotone_logExcessInvExt : Monotone logExcessInvExt := by
  intro a b hab
  dsimp [logExcessInvExt]
  split_ifs with ha hb hb
  · exact strictMonoOn_logExcessInv.monotoneOn ha hb hab
  · linarith
  · exact le_of_lt (logExcessInv_pos hb)
  · exact le_rfl

private lemma logExcessInv_integrand_bound (s : ℝ) {w : ℝ} (hw : 0 < w) :
    |Real.exp (-(s * w)) / logExcessInv w -
      ((1 / Real.sqrt 2) * (w ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(s * w))) -
        (1 / 3 : ℝ) * (w ^ ((1 : ℝ) - 1) * Real.exp (-(s * w))))| ≤
      13 * (w ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(s * w))) := by
  have hrem := logExcessInv_remainder_bound hw
  have hw_half : w ^ ((1 / 2 : ℝ) - 1) = 1 / Real.sqrt w := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hw.le,
      ← Real.sqrt_eq_rpow, one_div]
  have hw_one : w ^ ((1 : ℝ) - 1) = 1 := by simp
  have hw_three_half : w ^ ((3 / 2 : ℝ) - 1) = Real.sqrt w := by
    rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  have hsqrt2w : Real.sqrt (2 * w) = Real.sqrt 2 * Real.sqrt w := Real.sqrt_mul (by norm_num) w
  have hrew :
      Real.exp (-(s * w)) / logExcessInv w -
        ((1 / Real.sqrt 2) * (w ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(s * w))) -
          (1 / 3 : ℝ) * (w ^ ((1 : ℝ) - 1) * Real.exp (-(s * w)))) =
      (1 / logExcessInv w - (1 / Real.sqrt (2 * w) - 1 / 3)) * Real.exp (-(s * w)) := by
    rw [hw_half, hw_one, hsqrt2w]; ring
  rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _), hw_three_half]
  calc
    _ ≤ (13 * Real.sqrt w) * Real.exp (-(s * w)) :=
      mul_le_mul_of_nonneg_right hrem (Real.exp_nonneg _)
    _ = _ := by ring

/-- Double-asymptotic expansion of $\Gamma(s, s)$ as $s \to \infty$ (Eq. 44,
Olver 8.11.12). -/
theorem upperIncompleteGamma_self_asymptotic :
    ∃ C : ℝ, ∀ᶠ s : ℕ in Filter.atTop,
      |Real.exp (s : ℝ) * (s : ℝ) ^ (1 - (s : ℝ)) *
          Real.upperIncompleteGamma (s : ℝ) (s : ℝ) -
        (Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) - 1 / 3)| ≤
        C / Real.sqrt (s : ℝ) := by
  refine ⟨13 * Real.sqrt Real.pi / 2, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  rw [upperIncompleteGamma_self_eq_laplace hs]
  have hint_half : IntegrableOn (fun w : ℝ ↦ (1 / Real.sqrt 2) *
      (w ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((s : ℝ) * w)))) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by norm_num) hs_pos le_rfl).const_mul _
  have hint_one : IntegrableOn (fun w : ℝ ↦ (1 / 3 : ℝ) *
      (w ^ ((1 : ℝ) - 1) * Real.exp (-((s : ℝ) * w)))) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one hs_pos le_rfl).const_mul _
  have hint_three_half : IntegrableOn (fun w : ℝ ↦ (13 : ℝ) *
      (w ^ ((3 / 2 : ℝ) - 1) * Real.exp (-((s : ℝ) * w)))) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by norm_num) hs_pos le_rfl).const_mul _
  have hint_model := hint_half.sub hint_one
  have haes_inv : AEStronglyMeasurable
      (fun w : ℝ ↦ Real.exp (-((s : ℝ) * w)) / logExcessInv w) (volume.restrict (Ioi 0)) := by
    have hmeas : AEStronglyMeasurable
        (fun w : ℝ ↦ Real.exp (-((s : ℝ) * w)) / logExcessInvExt w) (volume.restrict (Ioi 0)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.div
        monotone_logExcessInvExt.measurable).aestronglyMeasurable
    refine hmeas.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : (0 : ℝ) < w)
    dsimp [logExcessInvExt]; rw [ite_eq_left hw]
  have hint_lhs : IntegrableOn
      (fun w : ℝ ↦ Real.exp (-((s : ℝ) * w)) / logExcessInv w) (Ioi 0) := by
    refine (hint_half.add hint_three_half).mono' haes_inv ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : (0 : ℝ) < w)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    have hrem := logExcessInv_remainder_bound hw
    have hw_half : w ^ ((1 / 2 : ℝ) - 1) = 1 / Real.sqrt w := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hw.le,
        ← Real.sqrt_eq_rpow, one_div]
    have hw_three_half : w ^ ((3 / 2 : ℝ) - 1) = Real.sqrt w := by
      rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    have hsqrt2w : Real.sqrt (2 * w) = Real.sqrt 2 * Real.sqrt w := Real.sqrt_mul (by norm_num) w
    have h1 : |Real.exp (-((s : ℝ) * w)) / logExcessInv w| ≤
        (1 / Real.sqrt (2 * w) + 13 * Real.sqrt w) * Real.exp (-((s : ℝ) * w)) := by
      rw [div_eq_mul_inv, ← one_div, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (one_div_pos.2 (logExcessInv_pos hw)), mul_comm]
      have hle : 1 / logExcessInv w ≤ 1 / Real.sqrt (2 * w) + 13 * Real.sqrt w := by
        linarith [(abs_le.1 hrem).2]
      exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    calc
      _ ≤ (1 / Real.sqrt (2 * w) + 13 * Real.sqrt w) * Real.exp (-((s : ℝ) * w)) := h1
      _ = _ := by rw [hw_half, hw_three_half, hsqrt2w]; ring
  have hval_three_half :
      ∫ w in Ioi (0 : ℝ), (13 : ℝ) *
          (w ^ ((3 / 2 : ℝ) - 1) * Real.exp (-((s : ℝ) * w))) =
        13 * ((s : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2)) := by
    have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
      have h1 := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
      rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h1
      linarith
    rw [integral_const_mul, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by norm_num) hs_pos, hG32]
  have hmodel_eq :
      (s : ℝ) * (∫ w in Ioi (0 : ℝ),
        ((1 / Real.sqrt 2) * (w ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((s : ℝ) * w))) -
          (1 / 3 : ℝ) * (w ^ ((1 : ℝ) - 1) * Real.exp (-((s : ℝ) * w))))) =
        Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) - 1 / 3 := by
    rw [integral_sub hint_half hint_one, integral_const_mul, integral_const_mul,
      Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by norm_num) hs_pos, Real.Gamma_one_half_eq,
      Real.integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_one hs_pos, Real.Gamma_one, mul_one,
      Real.rpow_neg_one]
    have hsqrt_rel : (s : ℝ) * ((s : ℝ) ^ (-(1 / 2 : ℝ))) = Real.sqrt (s : ℝ) := by
      rw [Real.rpow_neg hs_pos.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.2 hs_pos).ne']
      exact (Real.sq_sqrt hs_pos.le).symm
    rw [Real.sqrt_div Real.pi_nonneg 2, mul_sub]
    have hterm1 : (s : ℝ) * ((1 / Real.sqrt 2) * ((s : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi)) =
        Real.sqrt Real.pi / Real.sqrt 2 * Real.sqrt (s : ℝ) := by
      calc
        _ = (Real.sqrt Real.pi / Real.sqrt 2) * ((s : ℝ) * (s : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = _ := by rw [hsqrt_rel]
    have hterm2 : (s : ℝ) * ((1 / 3 : ℝ) * (s : ℝ)⁻¹) = 1 / 3 := by field_simp [hs_pos.ne']
    rw [hterm1, hterm2]
  have hdiff_int :
      (∫ w in Ioi (0 : ℝ), Real.exp (-((s : ℝ) * w)) / logExcessInv w) -
        (∫ w in Ioi (0 : ℝ),
          ((1 / Real.sqrt 2) * (w ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((s : ℝ) * w))) -
            (1 / 3 : ℝ) * (w ^ ((1 : ℝ) - 1) * Real.exp (-((s : ℝ) * w))))) =
      ∫ w in Ioi (0 : ℝ),
        (Real.exp (-((s : ℝ) * w)) / logExcessInv w -
          ((1 / Real.sqrt 2) * (w ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((s : ℝ) * w))) -
            (1 / 3 : ℝ) * (w ^ ((1 : ℝ) - 1) * Real.exp (-((s : ℝ) * w))))) :=
    (integral_sub hint_lhs hint_model).symm
  rw [← hmodel_eq, ← mul_sub, abs_mul, abs_of_pos hs_pos, hdiff_int]
  have habs_int :
      |∫ w in Ioi (0 : ℝ),
        (Real.exp (-((s : ℝ) * w)) / logExcessInv w -
          ((1 / Real.sqrt 2) * (w ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((s : ℝ) * w))) -
            (1 / 3 : ℝ) * (w ^ ((1 : ℝ) - 1) * Real.exp (-((s : ℝ) * w)))))| ≤
      ∫ w in Ioi (0 : ℝ), (13 : ℝ) * (w ^ ((3 / 2 : ℝ) - 1) * Real.exp (-((s : ℝ) * w))) := by
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (hint_lhs.sub hint_model).norm hint_three_half measurableSet_Ioi ?_)
    intro w (hw : (0 : ℝ) < w)
    dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs]
    exact logExcessInv_integrand_bound (s : ℝ) hw
  calc
    (s : ℝ) * |∫ w in Ioi (0 : ℝ), _| ≤
      (s : ℝ) * ∫ w in Ioi (0 : ℝ),
        (13 : ℝ) * (w ^ ((3 / 2 : ℝ) - 1) * Real.exp (-((s : ℝ) * w))) :=
      mul_le_mul_of_nonneg_left habs_int hs_pos.le
    _ = (s : ℝ) * (13 * ((s : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2))) := by
      rw [hval_three_half]
    _ = (13 * Real.sqrt Real.pi / 2) / Real.sqrt (s : ℝ) := by
      have hpow32 : (s : ℝ) * (s : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / Real.sqrt (s : ℝ) := by
        rw [Real.rpow_neg hs_pos.le,
          show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
          Real.rpow_add hs_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
        field_simp [hs_pos.ne', (Real.sqrt_pos.2 hs_pos).ne']
      calc
        _ = (13 * Real.sqrt Real.pi / 2) * ((s : ℝ) * (s : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
        _ = _ := by rw [hpow32]; ring

private lemma scaled_upperIncompleteGamma_succ_eq {s : ℕ} (hs : 1 ≤ s) :
    Real.exp (s : ℝ) * (s : ℝ) ^ (-(s : ℝ)) *
        Real.upperIncompleteGamma ((s : ℝ) + 1) (s : ℝ) =
      Real.exp (s : ℝ) * (s : ℝ) ^ (1 - (s : ℝ)) *
        Real.upperIncompleteGamma (s : ℝ) (s : ℝ) + 1 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  rw [upperIncompleteGamma_succ_self s hs, mul_add]
  have h1 : Real.exp (s : ℝ) * (s : ℝ) ^ (-(s : ℝ)) * ((s : ℝ) *
      Real.upperIncompleteGamma (s : ℝ) (s : ℝ)) =
      Real.exp (s : ℝ) * (s : ℝ) ^ (1 - (s : ℝ)) *
        Real.upperIncompleteGamma (s : ℝ) (s : ℝ) := by
    have hrpow : (s : ℝ) ^ (-(s : ℝ)) * (s : ℝ) = (s : ℝ) ^ (1 - (s : ℝ)) := by
      rw [show (1 - (s : ℝ)) = -(s : ℝ) + 1 by ring, Real.rpow_add hs_pos, Real.rpow_one]
    calc
      _ = Real.exp (s : ℝ) * ((s : ℝ) ^ (-(s : ℝ)) * (s : ℝ)) *
          Real.upperIncompleteGamma (s : ℝ) (s : ℝ) := by ring
      _ = _ := by rw [hrpow]
  have h2 : Real.exp (s : ℝ) * (s : ℝ) ^ (-(s : ℝ)) * ((s : ℝ) ^ (s : ℝ) * Real.exp (-(s : ℝ))) =
      1 := by
    have hexp : Real.exp (s : ℝ) * Real.exp (-(s : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrpow : (s : ℝ) ^ (-(s : ℝ)) * (s : ℝ) ^ (s : ℝ) = 1 := by
      rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
    calc
      _ = (Real.exp (s : ℝ) * Real.exp (-(s : ℝ))) *
          ((s : ℝ) ^ (-(s : ℝ)) * (s : ℝ) ^ (s : ℝ)) := by ring
      _ = 1 := by rw [hexp, hrpow, mul_one]
  rw [h1, h2]

private lemma linear_sqrt_quotient_bound {s : ℕ} (hs2 : 2 ≤ s) (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    (a * Real.sqrt (s : ℝ) + b) / ((s : ℝ) - 1) ≤ (2 * a + 2 * b) / Real.sqrt (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
  have h2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have h1 : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_le : Real.sqrt (s : ℝ) ≤ (s : ℝ) := by
    nlinarith [Real.sq_sqrt hs_pos.le, Real.sqrt_nonneg (s : ℝ)]
  rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.2 hs_pos)]
  have hsq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt hs_pos.le
  nlinarith [mul_nonneg ha (by positivity : (0 : ℝ) ≤ Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)),
    mul_nonneg hb (Real.sqrt_nonneg (s : ℝ))]

/-- Large-$s$ asymptotic expansion of the mean shortest path length
$\mathbb{E}[L \mid S = s] = \sqrt{\pi / 2}\sqrt{s} - 4/3 + \mathcal{O}(1/\sqrt{s})$
(Eq. 46). -/
theorem treeDSPLMean_asymptotic :
    ∃ C : ℝ, ∀ᶠ s : ℕ in Filter.atTop,
      |treeDSPLMean s - (Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) - 4 / 3)| ≤
        C / Real.sqrt (s : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := upperIncompleteGamma_self_asymptotic
  refine ⟨2 * Real.sqrt (Real.pi / 2) + 8 / 3 + 2 * max C₀ 0, ?_⟩
  filter_upwards [hC₀, eventually_ge_atTop 2] with s hgam hs2
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
  have h2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hsc := scaled_upperIncompleteGamma_succ_eq (s := s) (by omega)
  rw [treeDSPLMean_def, ite_eq_left hs2, hsc]
  set E : ℝ := Real.exp (s : ℝ) * (s : ℝ) ^ (1 - (s : ℝ)) *
      Real.upperIncompleteGamma (s : ℝ) (s : ℝ) -
    (Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) - 1 / 3)
  have hE : |E| ≤ max C₀ 0 / Real.sqrt (s : ℝ) :=
    hgam.trans (div_le_div_of_nonneg_right (le_max_left C₀ 0) (Real.sqrt_nonneg _))
  have hrew :
      (s : ℝ) * (Real.exp (s : ℝ) * (s : ℝ) ^ (1 - (s : ℝ)) *
          Real.upperIncompleteGamma (s : ℝ) (s : ℝ) + 1 - 2) / ((s : ℝ) - 1) -
        (Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) - 4 / 3) =
      (Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) - 4 / 3) / ((s : ℝ) - 1) +
        ((s : ℝ) / ((s : ℝ) - 1)) * E := by
    dsimp [E]; field_simp [(show (s : ℝ) - 1 ≠ 0 by linarith)]; ring
  rw [hrew]
  have hratio : (s : ℝ) / ((s : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have htri :
      |(Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) - 4 / 3) / ((s : ℝ) - 1) +
          ((s : ℝ) / ((s : ℝ) - 1)) * E| ≤
        (Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 4 / 3) / ((s : ℝ) - 1) +
          2 * (max C₀ 0 / Real.sqrt (s : ℝ)) := by
    have h1 := abs_add_le
      ((Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) - 4 / 3) / ((s : ℝ) - 1))
      (((s : ℝ) / ((s : ℝ) - 1)) * E)
    rw [abs_div, abs_of_pos (by linarith : 0 < (s : ℝ) - 1),
      abs_mul, abs_of_pos (div_pos hs_pos (by linarith))] at h1
    have habs : |Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) - 4 / 3| ≤
        Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 4 / 3 :=
      le_trans (abs_sub _ _) (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)])
    exact h1.trans (add_le_add (div_le_div_of_nonneg_right habs (by linarith))
      (mul_le_mul hratio hE (abs_nonneg _) (by positivity)))
  have hq := linear_sqrt_quotient_bound hs2 (Real.sqrt (Real.pi / 2)) (4 / 3)
    (by positivity) (by norm_num)
  linarith [show (2 * Real.sqrt (Real.pi / 2) + 2 * (4 / 3 : ℝ)) / Real.sqrt (s : ℝ) +
      2 * (max C₀ 0 / Real.sqrt (s : ℝ)) =
    (2 * Real.sqrt (Real.pi / 2) + 8 / 3 + 2 * max C₀ 0) / Real.sqrt (s : ℝ) by ring]

/-- Large-$s$ asymptotic expansion of the second moment
$\mathbb{E}[L^2 \mid S = s] = 2s - 3\sqrt{\pi / 2}\sqrt{s} + 4 + \mathcal{O}(1/\sqrt{s})$
(corrected Eq. 47, with constant term $+4$ rather than $+2$). -/
theorem treeDSPLSecondMoment_asymptotic :
    ∃ C : ℝ, ∀ᶠ s : ℕ in Filter.atTop,
      |treeDSPLSecondMoment s -
        (2 * (s : ℝ) - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 4)| ≤
        C / Real.sqrt (s : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := upperIncompleteGamma_self_asymptotic
  refine ⟨6 * Real.sqrt (Real.pi / 2) + 8 + 6 * max C₀ 0, ?_⟩
  filter_upwards [hC₀, eventually_ge_atTop 2] with s hgam hs2
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
  have h2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hsc := scaled_upperIncompleteGamma_succ_eq (s := s) (by omega)
  have hmul3 :
      3 * Real.exp (s : ℝ) * (s : ℝ) ^ (-(s : ℝ)) *
          Real.upperIncompleteGamma ((s : ℝ) + 1) (s : ℝ) =
        3 * (Real.exp (s : ℝ) * (s : ℝ) ^ (-(s : ℝ)) *
          Real.upperIncompleteGamma ((s : ℝ) + 1) (s : ℝ)) := by ring
  rw [treeDSPLSecondMoment_def, ite_eq_left hs2, hmul3, hsc]
  set E : ℝ := Real.exp (s : ℝ) * (s : ℝ) ^ (1 - (s : ℝ)) *
      Real.upperIncompleteGamma (s : ℝ) (s : ℝ) -
    (Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) - 1 / 3)
  have hE : |E| ≤ max C₀ 0 / Real.sqrt (s : ℝ) :=
    hgam.trans (div_le_div_of_nonneg_right (le_max_left C₀ 0) (Real.sqrt_nonneg _))
  have hrew :
      (s : ℝ) * (4 + 2 * (s : ℝ) - 3 * (Real.exp (s : ℝ) * (s : ℝ) ^ (1 - (s : ℝ)) *
          Real.upperIncompleteGamma (s : ℝ) (s : ℝ) + 1)) / ((s : ℝ) - 1) -
        (2 * (s : ℝ) - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 4) =
      (4 - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ)) / ((s : ℝ) - 1) -
        3 * ((s : ℝ) / ((s : ℝ) - 1)) * E := by
    dsimp [E]; field_simp [(show (s : ℝ) - 1 ≠ 0 by linarith)]; ring
  rw [hrew]
  have hratio : (s : ℝ) / ((s : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have htri :
      |(4 - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ)) / ((s : ℝ) - 1) -
          3 * ((s : ℝ) / ((s : ℝ) - 1)) * E| ≤
        (3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 4) / ((s : ℝ) - 1) +
          3 * 2 * (max C₀ 0 / Real.sqrt (s : ℝ)) := by
    have h1 := abs_sub
      ((4 - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ)) / ((s : ℝ) - 1))
      (3 * ((s : ℝ) / ((s : ℝ) - 1)) * E)
    rw [abs_div, abs_of_pos (by linarith : 0 < (s : ℝ) - 1),
      abs_mul, abs_of_pos (mul_pos (by norm_num) (div_pos hs_pos (by linarith)))] at h1
    have habs : |4 - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ)| ≤
        3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 4 :=
      le_trans (abs_sub _ _) (by
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (by positivity)]; ring_nf; rfl)
    exact h1.trans (add_le_add (div_le_div_of_nonneg_right habs (by linarith))
      (mul_le_mul (by linarith) hE (abs_nonneg _) (by positivity)))
  have hq := linear_sqrt_quotient_bound hs2 (3 * Real.sqrt (Real.pi / 2)) 4
    (by positivity) (by norm_num)
  linarith [show (2 * (3 * Real.sqrt (Real.pi / 2)) + 2 * 4) / Real.sqrt (s : ℝ) +
      3 * 2 * (max C₀ 0 / Real.sqrt (s : ℝ)) =
    (6 * Real.sqrt (Real.pi / 2) + 8 + 6 * max C₀ 0) / Real.sqrt (s : ℝ) by ring]

/-- Large-$s$ asymptotic expansion of the variance
$\mathrm{Var}(L \mid S = s) = \frac{4 - \pi}{2} s - \sqrt{\frac{\pi}{18}}\sqrt{s} + \mathcal{O}(1)$
(Eq. 48). -/
theorem treeDSPLVar_asymptotic :
    ∃ C : ℝ, ∀ᶠ s : ℕ in Filter.atTop,
      |treeDSPLVar s -
        ((4 - Real.pi) / 2 * (s : ℝ) - Real.sqrt (Real.pi / 18) * Real.sqrt (s : ℝ))| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := treeDSPLMean_asymptotic
  obtain ⟨C₂, hC₂⟩ := treeDSPLSecondMoment_asymptotic
  let K₁ : ℝ := max C₁ 0
  let K₂ : ℝ := max C₂ 0
  refine ⟨K₂ + 20 / 9 + 2 * Real.sqrt (Real.pi / 2) * K₁ + 8 / 3 * K₁ + K₁ ^ 2, ?_⟩
  filter_upwards [hC₁, hC₂, eventually_ge_atTop 2] with s hm1 hm2 hs2
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt this
  set μ₀ : ℝ := Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) - 4 / 3
  set R₁ : ℝ := treeDSPLMean s - μ₀
  set R₂ : ℝ := treeDSPLSecondMoment s -
    (2 * (s : ℝ) - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 4)
  have hR₁ : |R₁| ≤ K₁ / Real.sqrt (s : ℝ) :=
    hm1.trans (div_le_div_of_nonneg_right (le_max_left C₁ 0) (Real.sqrt_nonneg _))
  have hR₂ : |R₂| ≤ K₂ / Real.sqrt (s : ℝ) :=
    hm2.trans (div_le_div_of_nonneg_right (le_max_left C₂ 0) (Real.sqrt_nonneg _))
  have hR₁_le : |R₁| ≤ K₁ :=
    hR₁.trans ((div_le_div_of_nonneg_left (le_max_right C₁ 0) zero_lt_one hsqrt_ge1).trans_eq
      (div_one _))
  have hR₂_le : |R₂| ≤ K₂ :=
    hR₂.trans ((div_le_div_of_nonneg_left (le_max_right C₂ 0) zero_lt_one hsqrt_ge1).trans_eq
      (div_one _))
  have hsqrt_R₁ : Real.sqrt (s : ℝ) * |R₁| ≤ K₁ :=
    (mul_le_mul_of_nonneg_left hR₁ (Real.sqrt_nonneg _)).trans_eq
      (mul_div_cancel₀ K₁ (Real.sqrt_pos.2 hs_pos).ne')
  have hpi18 : Real.sqrt (Real.pi / 18) = Real.sqrt (Real.pi / 2) / 3 := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show Real.pi / 18 = (Real.pi / 2) / 9 by ring, Real.sqrt_div (by positivity), h9]
  have hvar_eq :
      treeDSPLVar s -
          ((4 - Real.pi) / 2 * (s : ℝ) - Real.sqrt (Real.pi / 18) * Real.sqrt (s : ℝ)) =
        R₂ + 20 / 9 - 2 * μ₀ * R₁ - R₁ ^ 2 := by
    have hmean : treeDSPLMean s = μ₀ + R₁ := by dsimp [R₁]; ring
    have hsec : treeDSPLSecondMoment s =
        2 * (s : ℝ) - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 4 + R₂ := by
      dsimp [R₂]; ring
    rw [treeDSPLVar_def, hmean, hsec, hpi18]
    dsimp [μ₀]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ Real.pi / 2 by positivity), Real.sq_sqrt hs_pos.le]
  rw [hvar_eq]
  have hmu_R₁ : |2 * μ₀ * R₁| ≤ 2 * Real.sqrt (Real.pi / 2) * K₁ + 8 / 3 * K₁ := by
    have h2 : |μ₀| ≤ Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 4 / 3 := by
      dsimp [μ₀]
      exact le_trans (abs_sub _ _) (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)])
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * |μ₀| * |R₁| ≤
        2 * (Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 4 / 3) * |R₁| := by gcongr
      _ = 2 * Real.sqrt (Real.pi / 2) * (Real.sqrt (s : ℝ) * |R₁|) + 8 / 3 * |R₁| := by ring
      _ ≤ 2 * Real.sqrt (Real.pi / 2) * K₁ + 8 / 3 * K₁ := by gcongr
  have h1 := abs_sub (R₂ + 20 / 9 - 2 * μ₀ * R₁) (R₁ ^ 2)
  have h2 := abs_sub (R₂ + 20 / 9) (2 * μ₀ * R₁)
  have h3 := abs_add_le R₂ (20 / 9 : ℝ)
  have h209 : |(20 / 9 : ℝ)| = 20 / 9 := by norm_num
  have hR1sq : |R₁ ^ 2| ≤ K₁ ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hR₁_le 2
  linarith

end Papers.arxiv_2310_01591
