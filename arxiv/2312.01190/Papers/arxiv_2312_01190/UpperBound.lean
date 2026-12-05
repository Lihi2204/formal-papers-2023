module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, Ovidiu Costin, Boris Pittel,
   "The likely maximum size of twin subtrees in a large random tree", arXiv:2312.01190,
   https://arxiv.org/abs/2312.01190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01190.Defs
public import Papers.arxiv_2312_01190.GenFun
public import Papers.arxiv_2312_01190.BesselBound
public import Papers.arxiv_2312_01190.PartAEstimates
public import Papers.arxiv_2312_01190.CauchyFormula
public import Papers.arxiv_2312_01190.LowerBoundOuter

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Theorem `\ref{thmStar}` Part (a): Upper Tail and With-High-Probability Bound

This module completes the proof of Part (a) of Theorem `\ref{thmStar}` in Bóna–Costin–Pittel
(`arXiv:2312.01190`, lines 108–118 and Section 2.1, lines 291–426) under standard Lean axioms.

## Main declarations

* `kUpperCut`, `kUpperCut_def`, `tendsto_kUpperCut_atTop`:
  the upper-tail subtree size cut-off
  $K_n(\delta) = \lfloor \exp((2 + \delta)\sqrt{\log n \cdot \log \log n}) \rfloor$.
* `twinCount_upper_bound`:
  upper bound on the twin-pair count $N(k)$ combining Lemma `\ref{lem1}`, the truncated Bessel
  product estimate `\eqref{3.032}`, and the half-angle Gaussian box bound
  `\eqref{star}`–`\eqref{4star}`.
* `expectedTwins_upper_bound`:
  repaired upper bound `\eqref{3.05}` on $m_n(k) = S_n(k) / n^{n - 1}$.
* `expectedTwins_tail_le_of_eventually`, `summable_expectedTwins`,
  `tendsto_sum_tail_expectedTwins`, `theorem_star_part_a`:
  tail sum estimate `\eqref{3.06}` and convergence $\sum_{k \ge K_n(\delta)} m_n(k) \to 0$.
* `hasTwinGE`, `card_hasTwinGE_div_le`, `theorem_star_part_a_whp`:
  with-high-probability corollary via Markov's inequality showing that the fraction of rooted
  Cayley trees on `[n]` having a twin pair of size at least $K_n(\delta)$ tends to `0`.

## Source correspondence

* `arXiv:2312.01190`, `main.tex`:
  * Theorem `\ref{thmStar}` (a) (lines 108–118): `kUpperCut`, `theorem_star_part_a`,
    `tendsto_sum_tail_expectedTwins`, `hasTwinGE`, `theorem_star_part_a_whp`.
  * Section 2.1 (lines 291–426): `twinCount_upper_bound`, `expectedTwins_upper_bound`,
    `expectedTwins_tail_le_of_eventually`.

## Formalization Notes

* Equations `\eqref{star}`–`\eqref{4star}` and the subsequent $N(k)$ and `\eqref{3.05}` bounds
  in `main.tex` omit the half-angle factor from Lemma `\ref{lem1}`, leading to $k^2$ in
  `\eqref{3star}`–`\eqref{4star}` and $k^{-3}$ in `\eqref{3.05}` instead of the true $k$ and
  $k^{-2}$ powers. Here `twinCount_upper_bound`, `expectedTwins_upper_bound`, and `\eqref{3.06}`
  use the sharp true powers $k^{-(2k + 3)}$ and $k^{-2}$ together with `summable_inv_sq_nat`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2312_01190

/-! ### Upper-tail cut-off `kUpperCut` -/

/-- Upper-tail subtree size cut-off
$K_n(\delta) = \lfloor \exp((2 + \delta)\sqrt{\log n \cdot \log \log n}) \rfloor$. -/
noncomputable def kUpperCut (n : ℕ) (δ : ℝ) : ℕ :=
  ⌊Real.exp ((2 + δ) * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))⌋₊

/-- Definitional formula for `kUpperCut`. -/
theorem kUpperCut_def (n : ℕ) (δ : ℝ) :
    kUpperCut n δ =
      ⌊Real.exp ((2 + δ) * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))⌋₊ := by
  rfl

/-- Evaluation of `kUpperCut` at `n = 0`. -/
@[simp]
theorem kUpperCut_zero (δ : ℝ) : kUpperCut 0 δ = 1 := by
  simp [kUpperCut_def]

/-- Evaluation of `kUpperCut` at `n = 1`. -/
@[simp]
theorem kUpperCut_one (δ : ℝ) : kUpperCut 1 δ = 1 := by
  simp [kUpperCut_def]

/-- Lower bound `1 ≤ kUpperCut n δ` whenever `-2 ≤ δ`. -/
theorem one_le_kUpperCut (n : ℕ) {δ : ℝ} (hδ : -2 ≤ δ) : 1 ≤ kUpperCut n δ := by
  rw [kUpperCut_def]
  exact Nat.le_floor
    (by simpa using Real.one_le_exp (mul_nonneg (by linarith) (Real.sqrt_nonneg _)))

/-- Divergence `kUpperCut n δ → ∞` as `n → ∞` for `δ > 0`. -/
theorem tendsto_kUpperCut_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ kUpperCut n δ) atTop atTop := by
  have hexp :
      Tendsto
        (fun n : ℕ ↦
          Real.exp ((2 + δ) * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))))
        atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_log_mul_log_log_atTop).const_mul_atTop
        (by linarith : 0 < 2 + δ))
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [hexp.eventually_ge_atTop (M : ℝ)] with n hn
  rw [kUpperCut_def]
  exact Nat.le_floor hn

/-! ### Bessel product bound and `twinCount_upper_bound` -/

private theorem continuous_prod_norm_H (k : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦
      ∏ j ∈ Finset.range k,
        ‖H ((x1Opt k : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ)) *
          ((x2Opt k : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) ^ j / ((j ! : ℂ) ^ 2))‖) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (x1Opt k : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))
  have h2 : Continuous (fun p : ℝ × ℝ ↦ (x2Opt k : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  suffices ∀ d : ℕ, Continuous (fun p : ℝ × ℝ ↦
      ∏ j ∈ Finset.range d,
        ‖H ((x1Opt k : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ)) *
          ((x2Opt k : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) ^ j / ((j ! : ℂ) ^ 2))‖) from
    this k
  intro d
  induction d with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact continuous_const
  | succ m ih =>
    simp_rw [Finset.prod_range_succ]
    exact ih.mul (Continuous.norm (continuous_H.comp ((h1.mul (h2.pow m)).div_const _)))

/-- Upper bound on the twin-tree pair count $N(k)$ combining Lemma `\ref{lem1}`, the Bessel
product estimate `\eqref{3.032}`, and the half-angle Gaussian integral bound
`\eqref{star}`–`\eqref{4star}`: for any $\varepsilon'' \in (0, 1/2)$, there exists `C > 0`
such that eventually as `k → ∞`,
$$
  N(k) \le C \frac{(k!)^4 e^{4k}}{k^{2k + 3}}
    \exp\!\left(-\frac{\varepsilon''(1 - \varepsilon'') (\log k)^2}{\log \log k}\right).
$$ -/
theorem twinCount_upper_bound {ε'' : ℝ} (hε'' : ε'' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C > 0, ∀ᶠ k : ℕ in atTop,
      (twinCount k : ℝ) ≤
        C * ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) *
          Real.exp
            (-(ε'' * (1 - ε'') * (Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ)))) := by
  obtain ⟨α, hα, hlem1⟩ := lemma_one
  obtain ⟨d', hd'_pos, hquad⟩ := exists_quad_bound_phaseHalfCos
  refine ⟨1 / (4 * Real.pi * d'), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, prod_besselBound_le_of_eventually hα hε'']
    with k hk2 hbessel
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let Qk : ℝ := ε'' * (1 - ε'') * (Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ))
  let M : ℝ := Real.exp (2 * (k : ℝ)) * Real.exp (-Qk)
  have hM_nn : 0 ≤ M := by positivity
  let F : ℝ → ℝ → ℝ := fun ξ₁ ξ₂ ↦
    ∏ j ∈ Finset.range k,
      ‖H ((x1Opt k : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)) *
        ((x2Opt k : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) ^ j / ((j ! : ℂ) ^ 2))‖
  have hpoint : ∀ ξ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ ξ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      F ξ₁ ξ₂ ≤ M * Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
    intro ξ₁ hξ₁ ξ₂ hξ₂
    have hfac : ∀ j : ℕ,
        ‖H ((x1Opt k : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)) *
          ((x2Opt k : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) ^ j / ((j ! : ℂ) ^ 2))‖ ≤
          (Real.exp (2 * Real.sqrt (XTerm k j)) /
            max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) *
            Real.exp (2 * Real.sqrt (XTerm k j) * (phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) - 1)) := by
      intro j
      let z : ℂ := z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2)
      have hz_eq :
          (x1Opt k : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)) *
            ((x2Opt k : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) ^ j / ((j ! : ℂ) ^ 2) = z := by
        dsimp only [z]
        rw [z1Ang_def, z2Ang_def]
      have hz_norm : ‖z‖ = XTerm k j := by
        dsimp only [z]
        rw [z1Ang_mul_z2Ang_pow_div_eq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (XTerm_nonneg k j), mul_comm Complex.I _,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz_exp :
          ‖Complex.exp (2 * z ^ ((1 / 2 : ℝ) : ℂ))‖ =
            Real.exp (2 * Real.sqrt (XTerm k j)) *
              Real.exp (2 * Real.sqrt (XTerm k j) *
                (phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) - 1)) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        congr 1
        have hre : (2 * z ^ ((1 / 2 : ℝ) : ℂ)).re = 2 * (z ^ ((1 / 2 : ℝ) : ℂ)).re := by simp
        dsimp only [z] at hre ⊢
        rw [hre, cpow_half_z1Ang_mul_z2Ang_pow_re, XSqrt_def]
        ring
      rw [hz_eq]
      refine (hlem1 z).trans ?_
      rw [hz_norm, hz_exp, div_mul_eq_mul_div]
    have hprod_split :
        F ξ₁ ξ₂ ≤
          (∏ j ∈ Finset.range k,
            Real.exp (2 * Real.sqrt (XTerm k j)) /
              max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) *
            ∏ j ∈ Finset.range k,
              Real.exp (2 * Real.sqrt (XTerm k j) * (phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) - 1)) := by
      dsimp only [F]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hfac j)
    have hphase_sum :
        ∑ j ∈ Finset.range k,
            2 * Real.sqrt (XTerm k j) * (phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) - 1) ≤
          -(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2) := by
      rw [← Finset.sum_range_add_sum_Ico _ hk2, Finset.sum_range_succ, Finset.sum_range_one]
      have htail :
          ∑ j ∈ Finset.Ico 2 k,
              2 * Real.sqrt (XTerm k j) * (phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) - 1) ≤ 0 := by
        refine Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
          (sub_nonpos.mpr (phaseHalfCos_le_one _))
      have h01 := hquad k hk2 ξ₁ hξ₁ ξ₂ hξ₂
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h01 ⊢
      linarith
    have hphase_exp :
        ∏ j ∈ Finset.range k,
            Real.exp (2 * Real.sqrt (XTerm k j) * (phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) - 1)) ≤
          Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr hphase_sum
    refine hprod_split.trans ?_
    exact mul_le_mul hbessel hphase_exp (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) hM_nn
  have hF_cont : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) := continuous_prod_norm_H k
  have hint_F :
      IntervalIntegrable (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂)
        volume (-Real.pi) Real.pi :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hF_cont (-Real.pi) Real.pi).intervalIntegrable _ _
  have hint_G :
      IntervalIntegrable
        (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, M * Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2)))
        volume (-Real.pi) Real.pi := by
    have heq :
        (fun ξ₁ ↦
            ∫ ξ₂ in (-Real.pi)..Real.pi, M * Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2))) =
          fun ξ₁ ↦ M * Real.exp (-(d' * (k : ℝ)) * ξ₁ ^ 2) *
            ∫ ξ₂ in (-Real.pi)..Real.pi, Real.exp (-(d' * (k : ℝ)) * ξ₂ ^ 2) := by
      ext ξ₁
      simp_rw [mul_add, Real.exp_add, ← mul_assoc, intervalIntegral.integral_const_mul]
    rw [heq]
    exact (by fun_prop : Continuous fun ξ₁ ↦
      M * Real.exp (-(d' * (k : ℝ)) * ξ₁ ^ 2) *
        ∫ ξ₂ in (-Real.pi)..Real.pi, Real.exp (-(d' * (k : ℝ)) * ξ₂ ^ 2)
      ).intervalIntegrable _ _
  have hmono_int :
      ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂ ≤
        M * (Real.pi / (d' * (k : ℝ))) := by
    have h1 :
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂ ≤
          ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            M * Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
      refine intervalIntegral.integral_mono_on hpi_le hint_F hint_G fun ξ₁ hξ₁ ↦ ?_
      have hiF : IntervalIntegrable (fun ξ₂ ↦ F ξ₁ ξ₂) volume (-Real.pi) Real.pi :=
        (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hiG :
          IntervalIntegrable
            (fun ξ₂ ↦ M * Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2)))
            volume (-Real.pi) Real.pi :=
        (by fun_prop : Continuous fun ξ₂ ↦
          M * Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2))).intervalIntegrable _ _
      exact intervalIntegral.integral_mono_on hpi_le hiF hiG fun ξ₂ hξ₂ ↦ hpoint ξ₁ hξ₁ ξ₂ hξ₂
    have h2 :
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            M * Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2)) =
          M * ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            Real.exp (-(d' * (k : ℝ)) * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
      simp_rw [intervalIntegral.integral_const_mul]
    exact (h1.trans_eq h2).trans
      (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sq_box (by positivity)) hM_nn)
  have hcauchy := twinCount_le_integral_norm hk1 (x1Opt_pos hk1) (x2Opt_pos hk2)
  have hkm1_fac : ((k - 1)! : ℝ) = (k ! : ℝ) / (k : ℝ) := by
    have hk_fac : (k : ℝ) * ((k - 1)! : ℝ) = (k ! : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
    exact eq_div_of_mul_eq hk_pos.ne' (by linarith)
  have hx_lo := le_x1Opt_pow_mul_x2Opt_pow hk2
  have hx_pos : 0 < x1Opt k ^ k * x2Opt k ^ (k - 1) :=
    mul_pos (pow_pos (x1Opt_pos hk1) k) (pow_pos (x2Opt_pos hk2) (k - 1))
  have hk_pow_pos : 0 < (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ)) := by positivity
  have hpre_le :
      ((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2 * x1Opt k ^ k * x2Opt k ^ (k - 1)) ≤
        ((k ! : ℝ) ^ 4 * Real.exp (2 * (k : ℝ))) /
          (4 * Real.pi ^ 2 * (k : ℝ) ^ (2 * k + 2)) := by
    have hmul_le :
        (2 * Real.pi) ^ 2 * ((k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ))) ≤
          (2 * Real.pi) ^ 2 * x1Opt k ^ k * x2Opt k ^ (k - 1) := by
      nlinarith [sq_nonneg (2 * Real.pi)]
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg (k ! * (k - 1)! : ℝ))
      (mul_pos (by positivity : 0 < (2 * Real.pi) ^ 2) hk_pow_pos) hmul_le
    refine hdiv.trans_eq ?_
    rw [hkm1_fac]
    have hpow2 : (k : ℝ) ^ (2 * k + 2) = (k : ℝ) ^ (2 * k) * (k : ℝ) ^ 2 := by
      rw [pow_add]
    rw [hpow2]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp_ne : Real.exp (-2 * (k : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have hneg_exp : Real.exp (-(2 * (k : ℝ))) = Real.exp (-2 * (k : ℝ)) := by ring_nf
    calc
      ((k ! : ℝ) * ((k ! : ℝ) / (k : ℝ))) ^ 2 /
          ((2 * Real.pi) ^ 2 * ((k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ))))
          = ((k ! : ℝ) ^ 4 / (4 * Real.pi ^ 2 * (k : ℝ) ^ (2 * k) * (k : ℝ) ^ 2)) *
              (Real.exp (-2 * (k : ℝ)))⁻¹ := by
            field_simp [hk_ne, hpi_ne, hexp_ne]
            ring
      _ = ((k ! : ℝ) ^ 4 * Real.exp (2 * (k : ℝ))) /
            (4 * Real.pi ^ 2 * ((k : ℝ) ^ (2 * k) * (k : ℝ) ^ 2)) := by
            rw [← hneg_exp, Real.exp_neg, inv_inv]
            ring
  have hcomb :
      (((k ! : ℝ) ^ 4 * Real.exp (2 * (k : ℝ))) /
          (4 * Real.pi ^ 2 * (k : ℝ) ^ (2 * k + 2))) *
          (M * (Real.pi / (d' * (k : ℝ)))) =
        (1 / (4 * Real.pi * d')) *
          ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) *
          Real.exp (-Qk) := by
    have hexp4 : Real.exp (2 * (k : ℝ)) * Real.exp (2 * (k : ℝ)) = Real.exp (4 * (k : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hk3 : (k : ℝ) ^ (2 * k + 3) = (k : ℝ) ^ (2 * k + 2) * (k : ℝ) := by
      rw [pow_succ]
    dsimp only [M]
    rw [hk3]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hd_ne : d' ≠ 0 := hd'_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    calc
      ((k ! : ℝ) ^ 4 * Real.exp (2 * (k : ℝ))) /
          (4 * Real.pi ^ 2 * (k : ℝ) ^ (2 * k + 2)) *
          (Real.exp (2 * (k : ℝ)) * Real.exp (-Qk) * (Real.pi / (d' * (k : ℝ))))
          = (1 / (4 * Real.pi * d')) *
              ((k ! : ℝ) ^ 4 * (Real.exp (2 * (k : ℝ)) * Real.exp (2 * (k : ℝ))) /
                ((k : ℝ) ^ (2 * k + 2) * (k : ℝ))) * Real.exp (-Qk) := by
            field_simp [hpi_ne, hd_ne, hk_ne]
      _ = (1 / (4 * Real.pi * d')) *
            ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / ((k : ℝ) ^ (2 * k + 2) * (k : ℝ))) *
            Real.exp (-Qk) := by
          rw [hexp4]
  change (twinCount k : ℝ) ≤
    (1 / (4 * Real.pi * d')) *
      ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) * Real.exp (-Qk)
  have hint_nn : 0 ≤ ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂ := by
    refine intervalIntegral.integral_nonneg hpi_le fun ξ₁ _ ↦ ?_
    exact intervalIntegral.integral_nonneg hpi_le fun ξ₂ _ ↦
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  calc
    (twinCount k : ℝ)
        ≤ ((k ! * (k - 1)! : ℝ) ^ 2) /
            ((2 * Real.pi) ^ 2 * x1Opt k ^ k * x2Opt k ^ (k - 1)) *
            ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂ := hcauchy
    _ ≤ (((k ! : ℝ) ^ 4 * Real.exp (2 * (k : ℝ))) /
            (4 * Real.pi ^ 2 * (k : ℝ) ^ (2 * k + 2))) *
            (M * (Real.pi / (d' * (k : ℝ)))) :=
          mul_le_mul hpre_le hmono_int hint_nn (by positivity)
    _ = (1 / (4 * Real.pi * d')) *
          ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) *
          Real.exp (-Qk) := hcomb

/-! ### Repaired upper bound `\eqref{3.05}` on `expectedTwins` -/

/-- Repaired upper bound `\eqref{3.05}` on the expected number of size-`k` twin subtree pairs:
for any $\varepsilon'' \in (0, 1/2)$, there exist `C > 0` and `k₀ ≥ 2` such that for all `n : ℕ`
and all `k ≥ k₀`,
$$
  m_n(k) \le C \frac{n^2}{k^2}
    \exp\!\left(-\frac{\varepsilon''(1 - \varepsilon'') (\log k)^2}{\log \log k}\right).
$$ -/
theorem expectedTwins_upper_bound {ε'' : ℝ} (hε'' : ε'' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C > 0, ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ n k : ℕ, k₀ ≤ k →
      expectedTwins n k ≤
        C * ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) *
          Real.exp
            (-(ε'' * (1 - ε'') * (Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ)))) := by
  obtain ⟨C₁, hC₁, htc⟩ := twinCount_upper_bound hε''
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp htc
  obtain ⟨C₂, hC₂, hst⟩ := stirling_combinatorial_ratio_le
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, max 2 k₁, le_max_left 2 k₁, fun n k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left 2 k₁).trans hk
  have hkk₁ : k₁ ≤ k := (le_max_right 2 k₁).trans hk
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  by_cases hkn : 2 * k < n
  · have htc_k := hk₁ k hkk₁
    have hst_nk := hst n k hk1 hkn
    rw [expectedTwins_eq_formula hk1 hkn]
    let Qk : ℝ := ε'' * (1 - ε'') * (Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ))
    have hnum_nn :
        0 ≤ (Nat.choose n k : ℝ) * (Nat.choose (n - k) k : ℝ) *
          ((n - 2 * k : ℕ) : ℝ) ^ (n - 2 * k + 1) / (n : ℝ) ^ (n - 1) := by positivity
    calc
      ((Nat.choose n k : ℝ) * (Nat.choose (n - k) k : ℝ) * (twinCount k : ℝ) *
          ((n - 2 * k : ℕ) : ℝ) ^ (n - 2 * k + 1)) / (n : ℝ) ^ (n - 1)
          = ((Nat.choose n k : ℝ) * (Nat.choose (n - k) k : ℝ) *
              ((n - 2 * k : ℕ) : ℝ) ^ (n - 2 * k + 1) / (n : ℝ) ^ (n - 1)) *
              (twinCount k : ℝ) := by ring
      _ ≤ ((Nat.choose n k : ℝ) * (Nat.choose (n - k) k : ℝ) *
              ((n - 2 * k : ℕ) : ℝ) ^ (n - 2 * k + 1) / (n : ℝ) ^ (n - 1)) *
              (C₁ * ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) *
                Real.exp (-Qk)) := by gcongr
      _ = C₁ * (((Nat.choose n k * Nat.choose (n - k) k : ℕ) : ℝ) *
              ((n - 2 * k : ℕ) : ℝ) ^ (n - 2 * k + 1) *
              ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) /
              (n : ℝ) ^ (n - 1)) * Real.exp (-Qk) := by
            push_cast
            ring
      _ ≤ C₁ * (C₂ * (n : ℝ) ^ 2 / (k : ℝ) ^ 2) * Real.exp (-Qk) := by gcongr
      _ = (C₁ * C₂) * ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) * Real.exp (-Qk) := by ring
  · rw [expectedTwins_eq_zero_of_le hk1 (not_lt.mp hkn)]
    positivity

/-! ### Monotonicity of $(\log k)^2 / \log \log k$, vanishing, and tail sum `\eqref{3.06}` -/

private theorem monotoneOn_sq_div_log :
    MonotoneOn (fun u : ℝ ↦ u ^ 2 / Real.log u) (Set.Ici (Real.exp 1)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1)) ?_ ?_ ?_
  · have hlog_ne : ∀ u ∈ Set.Ici (Real.exp 1), Real.log u ≠ 0 := fun u hu ↦ by
      have hu1 : 1 < u := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hu
      exact (Real.log_pos hu1).ne'
    have hu_ne : ∀ u ∈ Set.Ici (Real.exp 1), u ≠ 0 := fun u hu ↦ by
      have hu1 : 1 < u := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hu
      linarith
    exact (continuousOn_pow 2).div (Real.continuousOn_log.mono hu_ne) hlog_ne
  · rw [interior_Ici]
    intro u hu
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hu1 : 1 < u := he1.trans hu
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have h2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log (by linarith)
    exact (h1.div h2 (Real.log_pos hu1).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro u hu
    have hlog_gt1 : 1 < Real.log u := by
      have h := Real.log_lt_log (Real.exp_pos 1) hu
      rwa [Real.log_exp] at h
    have hu_pos : 0 < u := (Real.exp_pos 1).trans hu
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have h2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_pos.ne'
    have hd := h1.div h2 (by linarith : Real.log u ≠ 0)
    change 0 ≤ deriv ((fun x : ℝ ↦ x ^ 2) / Real.log) u
    rw [hd.deriv]
    have hnum : 2 * u * Real.log u - u ^ 2 * u⁻¹ = u * (2 * Real.log u - 1) := by
      field_simp [hu_pos.ne']
    rw [hnum]
    exact div_nonneg (mul_nonneg hu_pos.le (by linarith)) (sq_nonneg _)

private theorem exp_exp_one_lt_sixteen : Real.exp (Real.exp 1) < (16 : ℝ) := by
  have h4log2 : Real.exp 1 < 4 * Real.log 2 := by
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  have h16 : Real.exp (4 * Real.log 2) = (16 : ℝ) := by
    have hcast : (4 : ℝ) * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 := by norm_num
    rw [hcast, Real.exp_nat_mul, Real.exp_log two_pos]
    norm_num
  exact (Real.exp_lt_exp.mpr h4log2).trans_eq h16

private theorem log_sq_div_log_log_mono {a b : ℕ} (ha : 16 ≤ a) (hab : a ≤ b) :
    (Real.log (a : ℝ)) ^ 2 / Real.log (Real.log (a : ℝ)) ≤
      (Real.log (b : ℝ)) ^ 2 / Real.log (Real.log (b : ℝ)) := by
  have ha16 : (16 : ℝ) ≤ a := by exact_mod_cast ha
  have ha_gt_ee : Real.exp (Real.exp 1) < (a : ℝ) := exp_exp_one_lt_sixteen.trans_le ha16
  have ha_pos : (0 : ℝ) < a := by linarith
  have hlog_a_ge : Real.exp 1 ≤ Real.log (a : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) ha_gt_ee
    rw [Real.log_exp] at h
    exact h.le
  have hlog_ab : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log ha_pos (by exact_mod_cast hab)
  have hlog_b_ge : Real.exp 1 ≤ Real.log (b : ℝ) := hlog_a_ge.trans hlog_ab
  exact monotoneOn_sq_div_log hlog_a_ge hlog_b_ge hlog_ab

/-- Nonnegativity of `expectedTwins n k`. -/
theorem expectedTwins_nonneg (n k : ℕ) : 0 ≤ expectedTwins n k := by
  rw [expectedTwins_def]
  positivity

/-- Vanishing of `expectedTwins n 0` for every `n : ℕ`. -/
@[simp]
theorem expectedTwins_zero_right (n : ℕ) : expectedTwins n 0 = 0 := by
  classical
  rw [expectedTwins_def, totalTwinPairs_eq_sum]
  have hsum0 :
      ∑ p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree},
        Nat.card {uv : Fin n × Fin n //
          IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
          (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = 0} = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have : IsEmpty {uv : Fin n × Fin n //
        IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
        (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = 0} :=
      ⟨fun ⟨uv, _, hcard⟩ ↦ by
        have hpos : 0 < (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr
            ⟨uv.1, SimpleGraph.self_mem_subtreeVerts p.2 p.1.1 uv.1⟩
        omega⟩
    exact Nat.card_of_isEmpty
  rw [hsum0, Nat.cast_zero, zero_div]

/-- Vanishing of `expectedTwins n k` whenever `n ≤ k`. -/
theorem expectedTwins_eq_zero_of_le_self {n k : ℕ} (hnk : n ≤ k) : expectedTwins n k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact expectedTwins_zero_right n
  · exact expectedTwins_eq_zero_of_le hk (by omega)

/-- Summability of `k ↦ expectedTwins n k` for each `n : ℕ`. -/
theorem summable_expectedTwins (n : ℕ) : Summable (expectedTwins n) :=
  summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦
    expectedTwins_eq_zero_of_le_self (not_lt.mp (by simpa [Finset.mem_range] using hk))

/-- Summability of the truncated sequence `k ↦ if K ≤ k then expectedTwins n k else 0`. -/
theorem summable_ite_expectedTwins (n K : ℕ) :
    Summable (fun k : ℕ ↦ if K ≤ k then expectedTwins n k else 0) :=
  summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ by
    have hzero : expectedTwins n k = 0 :=
      expectedTwins_eq_zero_of_le_self (not_lt.mp (by simpa [Finset.mem_range] using hk))
    simp [hzero]

/-- Equivalence between the infinite tail series and the finite sum over `Finset.Ico K n`. -/
theorem tsum_ite_expectedTwins_eq_sum_Ico (n K : ℕ) :
    (∑' k : ℕ, if K ≤ k then expectedTwins n k else 0) =
      ∑ k ∈ Finset.Ico K n, expectedTwins n k := by
  have hts :
      (∑' k : ℕ, if K ≤ k then expectedTwins n k else 0) =
        ∑ k ∈ Finset.range n, if K ≤ k then expectedTwins n k else 0 := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hzero : expectedTwins n k = 0 :=
      expectedTwins_eq_zero_of_le_self (not_lt.mp (by simpa [Finset.mem_range] using hk))
    simp [hzero]
  rw [hts, ← Finset.sum_filter]
  congr 1
  ext k
  simp [Finset.mem_Ico, and_comm]

/-- Tail sum bound `\eqref{3.06}`: for `δ > 0` and `ε'' ∈ (0, 1/2)`, there exists `C' > 0`
such that eventually as `n → ∞`,
$$
  \sum_{k \ge K_n(\delta)} m_n(k) \le C' n^2
    \exp\!\left(-\frac{\varepsilon''(1 - \varepsilon'')(\log K_n(\delta))^2}
      {\log \log K_n(\delta)}\right).
$$ -/
theorem expectedTwins_tail_le_of_eventually {δ ε'' : ℝ} (hδ : 0 < δ)
    (hε'' : ε'' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C' > 0, ∀ᶠ n : ℕ in atTop,
      (∑' k : ℕ, if kUpperCut n δ ≤ k then expectedTwins n k else 0) ≤
        C' * (n : ℝ) ^ 2 *
          Real.exp
            (-(ε'' * (1 - ε'') * (Real.log (kUpperCut n δ : ℝ)) ^ 2 /
              Real.log (Real.log (kUpperCut n δ : ℝ)))) := by
  obtain ⟨C, hC, k₀, _hk₀2, hexp_bd⟩ := expectedTwins_upper_bound hε''
  let S : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ)
  have hS_ge : 1 ≤ S := by
    have h1 := summable_inv_sq_nat.le_tsum 1 fun k _ ↦ by positivity
    simpa only [Nat.cast_one, Real.one_rpow] using h1
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge
  refine ⟨C * S, mul_pos hC hS_pos, ?_⟩
  filter_upwards [(tendsto_kUpperCut_atTop hδ).eventually_ge_atTop (max 16 k₀)] with n hK_ge
  let K : ℕ := kUpperCut n δ
  have hK16 : 16 ≤ K := (le_max_left 16 k₀).trans hK_ge
  have hKk₀ : k₀ ≤ K := (le_max_right 16 k₀).trans hK_ge
  let Q : ℕ → ℝ := fun m ↦ (Real.log (m : ℝ)) ^ 2 / Real.log (Real.log (m : ℝ))
  let c : ℝ := ε'' * (1 - ε'')
  have hc_pos : 0 < c := mul_pos hε''.1 (by linarith [hε''.2])
  have hterm : ∀ k : ℕ,
      (if K ≤ k then expectedTwins n k else 0) ≤
        (C * (n : ℝ) ^ 2 * Real.exp (-(c * Q K))) * (k : ℝ) ^ (-2 : ℝ) := by
    intro k
    split_ifs with hKk
    · have hk16 : 16 ≤ k := hK16.trans hKk
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hbd := hexp_bd n k (hKk₀.trans hKk)
      have hQ_mono : Q K ≤ Q k := log_sq_div_log_log_mono hK16 hKk
      have hexp_mono : Real.exp (-(c * Q k)) ≤ Real.exp (-(c * Q K)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpow_eq : (k : ℝ) ^ (-2 : ℝ) = ((k : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hk_pos.le, Real.rpow_two]
      have hrew :
          C * ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) *
              Real.exp (-(ε'' * (1 - ε'') * (Real.log (k : ℝ)) ^ 2 /
                Real.log (Real.log (k : ℝ)))) =
            (C * (n : ℝ) ^ 2 * Real.exp (-(c * Q k))) * (k : ℝ) ^ (-2 : ℝ) := by
        dsimp only [c, Q]
        rw [hpow_eq, div_eq_mul_inv]
        ring
      rw [hrew] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_mono (by positivity)) (by positivity))
    · positivity
  have hsum := (summable_ite_expectedTwins n K).tsum_le_tsum hterm
    (summable_inv_sq_nat.mul_left (C * (n : ℝ) ^ 2 * Real.exp (-(c * Q K))))
  rw [tsum_mul_left] at hsum
  refine hsum.trans_eq ?_
  dsimp only [c, Q, S, K]
  ring

/-! ### Theorem `\ref{thmStar}` Part (a) and With-High-Probability Corollary -/

/-- **Theorem `\ref{thmStar}` Part (a)** of `arXiv:2312.01190`: for every `δ > 0`, the expected
number of ordered twin pairs of subtrees of size `k ≥ kUpperCut n δ` tends to `0` as `n → ∞`. -/
theorem theorem_star_part_a {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ∑' k : ℕ, if kUpperCut n δ ≤ k then expectedTwins n k else 0)
      atTop (nhds 0) := by
  obtain ⟨ε'', hε'', hneg⟩ := one_sub_quarter_mul_sq_neg hδ
  obtain ⟨C', hC', htail⟩ := expectedTwins_tail_le_of_eventually hδ hε''
  let c : ℝ := 2 + δ
  have hc : 0 < c := by dsimp [c]; linarith
  have hasymp := log_log_asymptotic hc
  let L : ℕ → ℝ := fun n ↦
    (Real.log (kUpperCut n δ : ℝ)) ^ 2 /
      (Real.log (Real.log (kUpperCut n δ : ℝ)) * Real.log (n : ℝ))
  have hL : Tendsto L atTop (nhds (2 * c ^ 2)) := by
    simpa only [L, kUpperCut_def, c] using hasymp
  have hexp_coeff :
      Tendsto (fun n : ℕ ↦ 2 - ε'' * (1 - ε'') * L n) atTop
        (nhds (2 - ε'' * (1 - ε'') * (2 * c ^ 2))) :=
    tendsto_const_nhds.sub (hL.const_mul (ε'' * (1 - ε'')))
  let η : ℝ := -(1 - ε'' * (1 - ε'') * (2 + δ) ^ 2)
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hlim_eq : 2 - ε'' * (1 - ε'') * (2 * c ^ 2) = -2 * η := by
    dsimp [c, η]
    ring
  rw [hlim_eq] at hexp_coeff
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hneg_log : Tendsto (fun n : ℕ ↦ -η * Real.log (n : ℝ)) atTop atBot := by
    have hpos_mul : Tendsto (fun n : ℕ ↦ η * Real.log (n : ℝ)) atTop atTop :=
      hlog_nat.const_mul_atTop hη_pos
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hpos_mul
  have hexp_zero :
      Tendsto (fun n : ℕ ↦ C' * Real.exp (-η * Real.log (n : ℝ))) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg_log).const_mul C'
  refine squeeze_zero' ?_ ?_ hexp_zero
  · exact Eventually.of_forall fun n ↦
      tsum_nonneg fun k ↦ by split_ifs <;> [exact expectedTwins_nonneg n k; exact le_rfl]
  · filter_upwards [htail, eventually_ge_atTop 2,
      (tendsto_kUpperCut_atTop hδ).eventually_ge_atTop 16,
      (tendsto_order.mp hexp_coeff).2 (-η) (by linarith),
      hlog_nat.eventually_gt_atTop 0]
      with n htail_n hn2 hK16 hcoeff_le hlog_pos
    have hK_gt_ee : Real.exp (Real.exp 1) < (kUpperCut n δ : ℝ) :=
      exp_exp_one_lt_sixteen.trans_le (by exact_mod_cast hK16)
    have hlog_K_gt1 : 1 < Real.log (kUpperCut n δ : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos _) hK_gt_ee
      rw [Real.log_exp] at h
      exact (Real.one_lt_exp_iff.mpr one_pos).trans h
    have hll_K_pos : 0 < Real.log (Real.log (kUpperCut n δ : ℝ)) := Real.log_pos hlog_K_gt1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_sq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
      rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    have hrewrite :
        (n : ℝ) ^ 2 *
            Real.exp
              (-(ε'' * (1 - ε'') * (Real.log (kUpperCut n δ : ℝ)) ^ 2 /
                Real.log (Real.log (kUpperCut n δ : ℝ)))) =
          Real.exp ((2 - ε'' * (1 - ε'') * L n) * Real.log (n : ℝ)) := by
      rw [hn_sq, ← Real.exp_add]
      congr 1
      dsimp only [L]
      field_simp [hll_K_pos.ne', hlog_pos.ne']
      ring
    have hexp_le :
        Real.exp ((2 - ε'' * (1 - ε'') * L n) * Real.log (n : ℝ)) ≤
          Real.exp (-η * Real.log (n : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoeff_le.le hlog_pos.le)
    calc
      (∑' k : ℕ, if kUpperCut n δ ≤ k then expectedTwins n k else 0)
          ≤ C' * ((n : ℝ) ^ 2 *
              Real.exp
                (-(ε'' * (1 - ε'') * (Real.log (kUpperCut n δ : ℝ)) ^ 2 /
                  Real.log (Real.log (kUpperCut n δ : ℝ))))) := by
            simpa only [mul_assoc] using htail_n
      _ = C' * Real.exp ((2 - ε'' * (1 - ε'') * L n) * Real.log (n : ℝ)) := by rw [hrewrite]
      _ ≤ C' * Real.exp (-η * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hC'.le

/-- Finite-range version of Theorem `\ref{thmStar}` Part (a): for every `δ > 0`,
$\sum_{k = K_n(\delta)}^{n - 1} m_n(k) \to 0$ as `n → ∞`. -/
theorem tendsto_sum_tail_expectedTwins {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Ico (kUpperCut n δ) n, expectedTwins n k)
      atTop (nhds 0) := by
  simpa only [tsum_ite_expectedTwins_eq_sum_Ico] using theorem_star_part_a hδ

/-- Predicate asserting that a rooted tree `p` on `Fin n` contains an ordered twin pair of
subtrees each having at least `K` vertices. -/
def hasTwinGE (n K : ℕ) (p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}) : Prop :=
  ∃ u v : Fin n, IsTwinPair p.2 p.1.1 u v ∧
    K ≤ (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 u).ncard

/-- Definitional expansion of `hasTwinGE`. -/
theorem hasTwinGE_def (n K : ℕ) (p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}) :
    hasTwinGE n K p =
      (∃ u v : Fin n, IsTwinPair p.2 p.1.1 u v ∧
        K ≤ (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 u).ncard) := by rfl

/-- Characterization of `hasTwinGE`. -/
@[simp, grind =]
theorem hasTwinGE_iff (n K : ℕ) (p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}) :
    hasTwinGE n K p ↔
      ∃ u v : Fin n, IsTwinPair p.2 p.1.1 u v ∧
        K ≤ (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 u).ncard := by
  rw [hasTwinGE_def]

/-- Markov inequality for twin subtrees of size at least `K`: for `1 ≤ n`, the fraction of rooted
Cayley trees on `Fin n` satisfying `hasTwinGE n K` is at most
$\sum_{k \ge K} m_n(k)$. -/
theorem card_hasTwinGE_div_le {n K : ℕ} (hn : 1 ≤ n) :
    (Nat.card {p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree} // hasTwinGE n K p} : ℝ) /
        (Nat.card {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree} : ℝ) ≤
      ∑' k : ℕ, if K ≤ k then expectedTwins n k else 0 := by
  classical
  let Rooted := {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}
  let _ : Fintype Rooted := Fintype.ofFinite _
  let _ : Fintype {p : Rooted // hasTwinGE n K p} := Fintype.ofFinite _
  let twinAt (p : Rooted) (k : ℕ) : ℕ :=
    Nat.card {uv : Fin n × Fin n //
      IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
      (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = k}
  have hpoint : ∀ p : Rooted,
      (if hasTwinGE n K p then (1 : ℝ) else 0) ≤
        ∑ k ∈ Finset.Ico K n, (twinAt p k : ℝ) := by
    intro p
    split_ifs with hp
    · obtain ⟨u, v, htwin, hK⟩ := (hasTwinGE_iff n K p).mp hp
      let k₀ : ℕ := (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 u).ncard
      have hk₀_pos : 1 ≤ k₀ :=
        (Set.ncard_pos (Set.toFinite _)).mpr
          ⟨u, SimpleGraph.self_mem_subtreeVerts p.2 p.1.1 u⟩
      have hk₀_v : (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 v).ncard = k₀ :=
        (ncard_subtreeVerts_eq_of_isTwinPair htwin).symm
      have hdisj : Disjoint (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 u)
          (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 v) :=
        disjoint_subtreeVerts_of_isTwinPair htwin
      let A := (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 u).toFinset
      let B := (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 v).toFinset
      have hA_eq : (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 u).ncard = k₀ := rfl
      have hA_card : A.card = k₀ := by
        simpa [A, ← Nat.card_coe_set_eq, Set.ncard_def] using hA_eq
      have hB_card : B.card = k₀ := by
        simpa [B, ← Nat.card_coe_set_eq, Set.ncard_def] using hk₀_v
      have hAB : Disjoint A B := Finset.disjoint_left.mpr fun _ hxA hxB ↦
        Set.disjoint_left.mp hdisj ((Set.mem_toFinset).mp hxA) ((Set.mem_toFinset).mp hxB)
      have hunion_le : (A ∪ B).card ≤ n := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          Finset.card_le_card (Finset.subset_univ (A ∪ B))
      rw [Finset.card_union_of_disjoint hAB, hA_card, hB_card] at hunion_le
      have hk₀_lt : k₀ < n := by omega
      have hk₀_mem : k₀ ∈ Finset.Ico K n := Finset.mem_Ico.mpr ⟨hK, hk₀_lt⟩
      have hpos_card : 1 ≤ twinAt p k₀ := by
        let _ : Nonempty {uv : Fin n × Fin n //
            IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
            (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = k₀} :=
          ⟨⟨(u, v), htwin, rfl⟩⟩
        exact Nat.card_pos
      have h1_le : (1 : ℝ) ≤ (twinAt p k₀ : ℝ) := by exact_mod_cast hpos_card
      exact h1_le.trans (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hk₀_mem)
    · exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hcard_eq :
      (Nat.card {p : Rooted // hasTwinGE n K p} : ℝ) =
        ∑ p : Rooted, if hasTwinGE n K p then (1 : ℝ) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsum_le :
      (Nat.card {p : Rooted // hasTwinGE n K p} : ℝ) ≤
        ∑ k ∈ Finset.Ico K n, ∑ p : Rooted, (twinAt p k : ℝ) := by
    rw [hcard_eq, Finset.sum_comm]
    exact Finset.sum_le_sum fun p _ ↦ hpoint p
  have hdiv :
      (Nat.card {p : Rooted // hasTwinGE n K p} : ℝ) / (Nat.card Rooted : ℝ) ≤
        ∑ k ∈ Finset.Ico K n,
          (∑ p : Rooted, (twinAt p k : ℝ)) / (Nat.card Rooted : ℝ) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)
  have havg : ∀ k : ℕ,
      (∑ p : Rooted, (twinAt p k : ℝ)) / (Nat.card Rooted : ℝ) = expectedTwins n k := fun k ↦
    (expectedTwins_eq_avg hn).symm
  rw [tsum_ite_expectedTwins_eq_sum_Ico]
  simpa only [havg] using hdiv

/-- **With-high-probability corollary of Theorem `\ref{thmStar}` Part (a)**: for every `δ > 0`,
the fraction of rooted Cayley trees on `Fin n` possessing a twin pair of subtrees of size at
least `kUpperCut n δ` tends to `0` as `n → ∞`. -/
theorem theorem_star_part_a_whp {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun n : ℕ ↦
        (Nat.card {p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree} //
          hasTwinGE n (kUpperCut n δ) p} : ℝ) /
        (Nat.card {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree} : ℝ))
      atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ (theorem_star_part_a hδ)
  · exact Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact card_hasTwinGE_div_le hn

end Papers.arxiv_2312_01190
