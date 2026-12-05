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

public import Papers.arxiv_2301_12909.CausalLaplaceKernels
public import Papers.arxiv_2301_12909.KernelEstimates1D

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired 1D Diffusion-Wave DNWR Convergence (`1/2 < ν < 1`) and General `D` Matrix

Formalizes the exponentially shifted transfer matrix $L^1(0, T)$ entry bounds $\bar{d}_{i,j}$
and uniform matrix $D = (d_{i,j})$ for all fractional orders $0 < \nu < 1$ and shifts
$0 < 2h < \min_j h_j$, the time-domain shifted iteration $\chi^{(k)}$, and the repaired
superlinear convergence theorem for the 1D diffusion-wave DNWR algorithm (`1/2 < ν < 1`),
including the odd ($2m+1$), even ($2m$), and concrete heterogeneous witness cases from Sana and
Mandal (`arXiv:2301.12909v1`), proved under standard Lean axioms.

## Main declarations

* `SplitParams.waveEntryBound`, `SplitParams.waveEntryUpper`, `SplitParams.waveInfNorm`:
  exact $\bar{d}_{i,j}$ and repaired $d_{i,j}$ $L^1(0, T)$ kernel bounds and row-sum norm
  $d = \|D\|_\infty$ for `0 < ν < 1` and `∀ r, 2 * h < p.h r`.
* `SplitParams.dnwrShiftStep1D`, `SplitParams.dnwrShiftIter1D`: time-domain exponentially
  shifted DNWR interface error iterates $\chi^{(k)}$.
* `SplitParams.dnwr_wave_convergence_of_shift`, `SplitParams.dnwr_wave_convergence`,
  `sym_dnwr_wave_convergence`, `even_dnwr_wave_convergence`: repaired 1D convergence theorems
  (including the canonical `h = (min_j h_j) / 4` specialization and the even-$2m$ remark).
* `wave_convergence_three_subdomain_witness`: concrete heterogeneous 3-subdomain witness.

## Source correspondence

* `Proof_DNWR.tex`:
  - `Proof_DNWR.tex:398-476`: repaired `Theorem[Convergence of DNWR for 1/2 < ν < 1]` and
    matrix $D$ (`\eqref{eq2}`).
  - `Proof_DNWR.tex:478-480`: even-subdomain ($2m$) remark (`even_dnwr_wave_convergence`).

## Formalization Notes

Repairs the following defects in `Proof_DNWR.tex:399-461` (refuted in `ErrataWave1D`):
* `Proof_DNWR.tex:399` misprints $0 < \nu \le 1/2$ for $1/2 < \nu < 1$.
* `Proof_DNWR.tex:403,448` chooses $h = \min_j h_j / 2$, causing $h_i - 2h = 0$ (no $L^1$
  inverse Laplace kernel at $j = i - 1$); repaired to any $0 < h$ with `∀ r, 2 * h < p.h r`
  (with canonical choice `h = (min_j p.h j) / 4`).
* `Proof_DNWR.tex:448` inherits `2 B` from `lemma_1 (ii)` instead of `B = fracLambda ν`.
* `Proof_DNWR.tex:461` writes `2(m - i + 1)h` instead of `2(mL - i - 1)h` (`2(m - i)h` in
  1-based indexing).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2301_12909

namespace SplitParams

section WaveMatrixBounds

variable {mL mR : ℕ}

private lemma exp_neg_rpow_mono_arg {c t a₁ a₂ β : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (hβ : 0 ≤ β) (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) :
    Real.exp (-c * (a₂ / t) ^ β) ≤ Real.exp (-c * (a₁ / t) ^ β) := by
  have hdiv : a₁ / t ≤ a₂ / t := div_le_div_of_nonneg_right ha ht.le
  have hrpow : (a₁ / t) ^ β ≤ (a₂ / t) ^ β :=
    Real.rpow_le_rpow (div_nonneg ha₁ ht.le) hdiv hβ
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma one_add_div_mono {L x₁ x₂ : ℝ} (hL : 0 ≤ L) (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) :
    1 + L / x₂ ≤ 1 + L / x₁ :=
  add_le_add le_rfl (div_le_div_of_nonneg_left hL hx₁ hx)

private lemma prod_one_add_div_le {k : ℕ} {L h : ℝ} (f : Fin k → ℝ) (hL : 0 ≤ L)
    (hh : 0 < h) (hf : ∀ r, 2 * h < f r) :
    (∏ r : Fin k, (1 + L / (2 * f r))) ≤ (1 + L / (4 * h)) ^ k := by
  have hterm : ∀ r : Fin k, 1 + L / (2 * f r) ≤ 1 + L / (4 * h) := fun r ↦
    one_add_div_mono hL (by positivity) (by linarith [hf r])
  calc ∏ r : Fin k, (1 + L / (2 * f r))
      ≤ ∏ _r : Fin k, (1 + L / (4 * h)) :=
        Finset.prod_le_prod₀
          (fun r _ ↦
            add_nonneg zero_le_one (div_nonneg hL (mul_pos two_pos (by linarith [hf r])).le))
          (fun r _ ↦ hterm r)
    _ = (1 + L / (4 * h)) ^ k := by simp

/-- Nonemptiness witness for the artificial interface index set `Fin (mL + mR)`. -/
lemma ifaceNonempty (p : SplitParams mL mR) :
    (Finset.univ : Finset (Fin (mL + mR))).Nonempty :=
  ⟨⟨0, by have := p.hmL; omega⟩, Finset.mem_univ _⟩

/-- Sharp entrywise bound `\bar{d}_{i,j}` on a left row `i : Fin mL` (`Proof_DNWR.tex:442-465`,
repaired with `-B` in `j = i - 1`). -/
def waveEntryBoundLeft (p : SplitParams mL mR) (ν T h : ℝ) (i : Fin mL) (j : Fin (mL + mR)) : ℝ :=
  if j.1 = i.1 then
    if _ : i.1 + 1 < mL then
      p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
        (2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
          (1 + fracLT ν T / (2 * p.h ⟨i.1 + 1, by omega⟩)) *
          (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
            Real.exp (-2 * fracLambda ν *
              ((p.h ⟨i.1 + 1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν)))))
    else
      p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
        (2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
          (1 + fracLT ν T / (2 * p.h (subMid mL mR))) *
          (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
            Real.exp (-2 * fracLambda ν *
              ((p.h (subMid mL mR) - h) / T ^ ν) ^ (1 / (1 - ν)))))
  else if i.1 = j.1 + 1 then
    p.θStar (ifaceL mL mR i) * (2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
      Real.exp (-fracLambda ν * ((p.h ⟨i.1, by omega⟩ - 2 * h) / T ^ ν) ^ (1 / (1 - ν))))
  else if _ : i.1 < j.1 ∧ j.1 + 1 < mL then
    p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
      ((2 : ℝ) ^ (j.1 - i.1) *
        (∏ k : Fin (j.1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1 + 1, by omega⟩))) *
        Real.exp (-((j.1 - i.1 : ℕ) : ℝ) * fracLambda ν *
          (((∑ k : Fin (j.1 - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h) /
            (((j.1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) *
        (1 + 2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
          (1 + fracLT ν T / (2 * p.h ⟨j.1 + 1, by omega⟩)) *
          (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
            Real.exp (-2 * fracLambda ν *
              ((p.h ⟨j.1 + 1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))))))
  else if _ : i.1 < j.1 ∧ j.1 = mL - 1 then
    p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
      ((2 : ℝ) ^ (mL - 1 - i.1) *
        (∏ k : Fin (mL - 1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1 + 1, by omega⟩))) *
        Real.exp (-((mL - 1 - i.1 : ℕ) : ℝ) * fracLambda ν *
          (((∑ k : Fin (mL - 1 - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h) /
            (((mL - 1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) *
        (1 + 2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
          (1 + fracLT ν T / (2 * p.h (subMid mL mR))) *
          (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
            Real.exp (-2 * fracLambda ν *
              ((p.h (subMid mL mR) - h) / T ^ ν) ^ (1 / (1 - ν))))))
  else if j.1 = mL then
    p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
      ((2 : ℝ) ^ (mL + 1 - i.1) *
        (∏ k : Fin (mL + 1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1, by omega⟩))) *
        Real.exp (-((mL + 1 - i.1 : ℕ) : ℝ) * fracLambda ν *
          (((∑ k : Fin (mL - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h) /
            (((mL + 1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ (1 / (1 - ν))))
  else 0

theorem waveEntryBoundLeft_def (p : SplitParams mL mR) (ν T h : ℝ) (i : Fin mL)
    (j : Fin (mL + mR)) : p.waveEntryBoundLeft ν T h i j =
      if j.1 = i.1 then
        if _ : i.1 + 1 < mL then
          p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
            (2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
              (1 + fracLT ν T / (2 * p.h ⟨i.1 + 1, by omega⟩)) *
              (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
                Real.exp (-2 * fracLambda ν *
                  ((p.h ⟨i.1 + 1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν)))))
        else
          p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
            (2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
              (1 + fracLT ν T / (2 * p.h (subMid mL mR))) *
              (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
                Real.exp (-2 * fracLambda ν *
                  ((p.h (subMid mL mR) - h) / T ^ ν) ^ (1 / (1 - ν)))))
      else if i.1 = j.1 + 1 then
        p.θStar (ifaceL mL mR i) * (2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
          Real.exp (-fracLambda ν * ((p.h ⟨i.1, by omega⟩ - 2 * h) / T ^ ν) ^ (1 / (1 - ν))))
      else if _ : i.1 < j.1 ∧ j.1 + 1 < mL then
        p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
          ((2 : ℝ) ^ (j.1 - i.1) *
            (∏ k : Fin (j.1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1 + 1, by omega⟩))) *
            Real.exp (-((j.1 - i.1 : ℕ) : ℝ) * fracLambda ν *
              (((∑ k : Fin (j.1 - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h) /
                (((j.1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) *
            (1 + 2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
              (1 + fracLT ν T / (2 * p.h ⟨j.1 + 1, by omega⟩)) *
              (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
                Real.exp (-2 * fracLambda ν *
                  ((p.h ⟨j.1 + 1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))))))
      else if _ : i.1 < j.1 ∧ j.1 = mL - 1 then
        p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
          ((2 : ℝ) ^ (mL - 1 - i.1) *
            (∏ k : Fin (mL - 1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1 + 1, by omega⟩))) *
            Real.exp (-((mL - 1 - i.1 : ℕ) : ℝ) * fracLambda ν *
              (((∑ k : Fin (mL - 1 - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h) /
                (((mL - 1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) *
            (1 + 2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
              (1 + fracLT ν T / (2 * p.h (subMid mL mR))) *
              (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
                Real.exp (-2 * fracLambda ν *
                  ((p.h (subMid mL mR) - h) / T ^ ν) ^ (1 / (1 - ν))))))
      else if j.1 = mL then
        p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
          ((2 : ℝ) ^ (mL + 1 - i.1) *
            (∏ k : Fin (mL + 1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1, by omega⟩))) *
            Real.exp (-((mL + 1 - i.1 : ℕ) : ℝ) * fracLambda ν *
              (((∑ k : Fin (mL - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h) /
                (((mL + 1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ (1 / (1 - ν))))
      else 0 := by rfl

/-- Full symmetric sharp entrywise bound `\bar{d}_{i,j}` on `SplitParams mL mR`. -/
def waveEntryBound (p : SplitParams mL mR) (ν T h : ℝ) (i j : Fin (mL + mR)) : ℝ :=
  if hi : i.1 < mL then p.waveEntryBoundLeft ν T h ⟨i.1, hi⟩ j
  else p.reflect.waveEntryBoundLeft ν T h
    ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩

theorem waveEntryBound_def (p : SplitParams mL mR) (ν T h : ℝ) (i j : Fin (mL + mR)) :
    p.waveEntryBound ν T h i j =
      if hi : i.1 < mL then p.waveEntryBoundLeft ν T h ⟨i.1, hi⟩ j
      else p.reflect.waveEntryBoundLeft ν T h
        ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ := by rfl

theorem waveEntryBoundLeft_of_eq_mid (p : SplitParams mL mR) (ν T h : ℝ)
    (i : Fin mL) {j : Fin (mL + mR)} (hj : j.1 = mL) :
    p.waveEntryBoundLeft ν T h i j =
      p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
        ((2 : ℝ) ^ (mL + 1 - i.1) *
          (∏ k : Fin (mL + 1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1, by omega⟩))) *
          Real.exp (-((mL + 1 - i.1 : ℕ) : ℝ) * fracLambda ν *
            (((∑ k : Fin (mL - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h) /
              (((mL + 1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ (1 / (1 - ν)))) := by
  have hi := i.isLt
  rw [waveEntryBoundLeft, ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left hj]

/-- Repaired uniform matrix entry `d_{i,j}` on a left row `i : Fin mL`
(`Proof_DNWR.tex:445-464`, fixing the exponent numerator `2(mL - i - 1)h` at `j = mL`). -/
def waveEntryUpperLeft (p : SplitParams mL mR) (ν T h : ℝ)
    (i : Fin mL) (j : Fin (mL + mR)) : ℝ :=
  let iI := ifaceL mL mR i
  let B := fracLambda ν
  let LT := fracLT ν T
  let β := 1 / (1 - ν)
  if j.1 = i.1 then
    if i.1 + 1 < mL then
      4 * p.θStar iI * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
        (1 + LT / (4 * h)) ^ 2 * Real.exp (-2 * B * (h / T ^ ν) ^ β)
    else
      4 * p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
        (1 + LT / (4 * h)) ^ 2 * Real.exp (-2 * B * (h / T ^ ν) ^ β)
  else if i.1 = j.1 + 1 then
    2 * p.θStar iI * (1 + LT / (4 * h))
  else if _ : i.1 < j.1 ∧ j.1 + 1 < mL then
    (2 : ℝ) ^ (j.1 - i.1) * p.θStar iI *
      Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
      (1 + LT / (4 * h)) ^ (j.1 - i.1) *
      Real.exp (-((j.1 - i.1 : ℕ) : ℝ) * B *
        ((2 * ((j.1 - i.1 - 1 : ℕ) : ℝ) * h) /
          (((j.1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ β) *
      (1 + 4 * (1 + LT / (4 * h)) ^ 2 * Real.exp (-2 * B * (h / T ^ ν) ^ β))
  else if _ : i.1 < j.1 ∧ j.1 = mL - 1 then
    (2 : ℝ) ^ (mL - 1 - i.1) * p.θStar iI *
      Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
      (1 + LT / (4 * h)) ^ (mL - 1 - i.1) *
      Real.exp (-((mL - 1 - i.1 : ℕ) : ℝ) * B *
        ((2 * ((mL - 1 - i.1 - 1 : ℕ) : ℝ) * h) /
          (((mL - 1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ β) *
      (1 + 4 * (1 + LT / (4 * h)) ^ 2 * Real.exp (-2 * B * (h / T ^ ν) ^ β))
  else if j.1 = mL then
    (2 : ℝ) ^ (mL + 1 - i.1) * p.θStar iI *
      Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
      (1 + LT / (4 * h)) ^ (mL + 1 - i.1) *
      Real.exp (-((mL + 1 - i.1 : ℕ) : ℝ) * B *
        ((2 * ((mL - i.1 - 1 : ℕ) : ℝ) * h) /
          (((mL + 1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ β)
  else 0

theorem waveEntryUpperLeft_diag_last (p : SplitParams mL mR) (ν T h : ℝ)
    (i : Fin mL) {j : Fin (mL + mR)} (hji : j.1 = i.1) (hi1 : ¬(i.1 + 1 < mL)) :
    p.waveEntryUpperLeft ν T h i j =
      4 * p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
        (1 + fracLT ν T / (4 * h)) ^ 2 *
        Real.exp (-2 * fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))) := by
  rw [waveEntryUpperLeft, ite_eq_left hji, ite_eq_right hi1]

theorem waveEntryUpperLeft_of_eq_mid (p : SplitParams mL mR) (ν T h : ℝ)
    (i : Fin mL) {j : Fin (mL + mR)} (hj : j.1 = mL) :
    p.waveEntryUpperLeft ν T h i j =
      (2 : ℝ) ^ (mL + 1 - i.1) * p.θStar (ifaceL mL mR i) *
        Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
        (1 + fracLT ν T / (4 * h)) ^ (mL + 1 - i.1) *
        Real.exp (-((mL + 1 - i.1 : ℕ) : ℝ) * fracLambda ν *
          ((2 * ((mL - i.1 - 1 : ℕ) : ℝ) * h) /
            (((mL + 1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) := by
  have hi := i.isLt
  rw [waveEntryUpperLeft, ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left hj]

private lemma waveEntryUpperLeft_diag_pos (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (i : Fin mL) :
    0 < p.waveEntryUpperLeft ν T h i ⟨i.1, by omega⟩ := by
  rw [waveEntryUpperLeft, ite_eq_left rfl]
  have hθ := p.θStar_pos (ifaceL mL mR i)
  have hLT := fracLT_nonneg hν₀ hν₁ hT.le
  split_ifs
  · have hκ := Real.sqrt_pos.mpr
      (div_pos (p.hκ_pos ⟨i.1 + 1, by omega⟩) (p.hκ_pos ⟨i.1, by omega⟩))
    positivity
  · have hκ := Real.sqrt_pos.mpr
      (div_pos (p.hκ_pos (subMid mL mR)) (p.hκ_pos ⟨i.1, by omega⟩))
    positivity

/-- Full symmetric repaired upper-bound matrix `D = (d_{i,j})` on `SplitParams mL mR`. -/
def waveEntryUpper (p : SplitParams mL mR) (ν T h : ℝ) (i j : Fin (mL + mR)) : ℝ :=
  if hi : i.1 < mL then p.waveEntryUpperLeft ν T h ⟨i.1, hi⟩ j
  else p.reflect.waveEntryUpperLeft ν T h
    ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩

theorem waveEntryUpper_def (p : SplitParams mL mR) (ν T h : ℝ) (i j : Fin (mL + mR)) :
    p.waveEntryUpper ν T h i j =
      if hi : i.1 < mL then p.waveEntryUpperLeft ν T h ⟨i.1, hi⟩ j
      else p.reflect.waveEntryUpperLeft ν T h
        ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ := by rfl

/-- Row-sum infinity norm `d := ‖D‖_∞` of the repaired matrix `waveEntryUpper`
(`Proof_DNWR.tex:403,466`). -/
def waveInfNorm (p : SplitParams mL mR) (ν T h : ℝ) : ℝ :=
  Finset.univ.sup' p.ifaceNonempty fun i : Fin (mL + mR) ↦
    ∑ j : Fin (mL + mR), p.waveEntryUpper ν T h i j

theorem waveInfNorm_def (p : SplitParams mL mR) (ν T h : ℝ) :
    p.waveInfNorm ν T h =
      Finset.univ.sup' p.ifaceNonempty fun i : Fin (mL + mR) ↦
        ∑ j : Fin (mL + mR), p.waveEntryUpper ν T h i j := by rfl

theorem waveEntryUpperLeft_nonneg (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h)
    (i : Fin mL) (j : Fin (mL + mR)) :
    0 ≤ p.waveEntryUpperLeft ν T h i j := by
  dsimp only [waveEntryUpperLeft]
  have hLT := fracLT_nonneg hν₀ hν₁ hT.le
  have hθ := (p.θStar_pos (ifaceL mL mR i)).le
  split_ifs <;> positivity

theorem waveEntryUpper_nonneg (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h)
    (i j : Fin (mL + mR)) :
    0 ≤ p.waveEntryUpper ν T h i j := by
  by_cases hi : i.1 < mL
  · rw [waveEntryUpper, dite_eq_left hi]
    exact p.waveEntryUpperLeft_nonneg hν₀ hν₁ hT hh₀ ⟨i.1, hi⟩ j
  · rw [waveEntryUpper, dite_eq_right hi]
    exact p.reflect.waveEntryUpperLeft_nonneg hν₀ hν₁ hT hh₀ _ _

theorem waveInfNorm_nonneg (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) :
    0 ≤ p.waveInfNorm ν T h := by
  let i₀ : Fin (mL + mR) := ⟨0, by have := p.hmL; omega⟩
  exact (Finset.sum_nonneg fun j _ ↦ p.waveEntryUpper_nonneg hν₀ hν₁ hT hh₀ i₀ j).trans
    (Finset.le_sup' (fun i ↦ ∑ j : Fin (mL + mR), p.waveEntryUpper ν T h i j)
      (Finset.mem_univ i₀))

private lemma integral_abs_rhoOptShiftKernel_left_le (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    (i : Fin mL) (j : Fin (mL + mR)) :
    ∫ τ in Ioc 0 T, |p.ρOptShiftKernel ν h (ifaceL mL mR i) j τ| ≤
      p.waveEntryBoundLeft ν T h i j := by
  have hl_lt : ∀ r, h < p.h r := fun r ↦ by linarith [hh r]
  have hh_lt : ∀ r, 2 * h < p.h r := hh
  have hθ_nn : 0 ≤ p.θStar (ifaceL mL mR i) := (p.θStar_pos _).le
  rw [waveEntryBoundLeft]
  simp_rw [p.ρOptShiftKernel_left_apply ν h i j]
  by_cases hji : j.1 = i.1
  · simp_rw [ite_eq_left hji]
    by_cases hi1 : i.1 + 1 < mL
    · simp_rw [dite_eq_left hi1, ite_eq_left hi1]
      have hbd := (lemma_1_i hν₀ hν₁ hT hh₀ (hl_lt ⟨i.1, by omega⟩)
        (hl_lt ⟨i.1 + 1, by omega⟩)).2.2.2.2.2
      have hscale :
          (fun τ ↦ |p.θStar (ifaceL mL mR i) *
            Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
            lemma_1_iKernel ν h (p.h ⟨i.1, by omega⟩) (p.h ⟨i.1 + 1, by omega⟩) τ|) =
          fun τ ↦ p.θStar (ifaceL mL mR i) *
            Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
            |lemma_1_iKernel ν h (p.h ⟨i.1, by omega⟩) (p.h ⟨i.1 + 1, by omega⟩) τ| := by
        ext τ; rw [abs_mul, abs_of_nonneg (mul_nonneg hθ_nn (Real.sqrt_nonneg _))]
      rw [hscale, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hbd (mul_nonneg hθ_nn (Real.sqrt_nonneg _))).trans_eq
        (by ring)
    · simp_rw [dite_eq_right hi1, ite_eq_right hi1]
      have hbd := (lemma_1_i_sinh hν₀ hν₁ hT hh₀ (hl_lt ⟨i.1, by omega⟩)
        (hl_lt (subMid mL mR))).2.2.2.2.2
      have hscale :
          (fun τ ↦ |p.θStar (ifaceL mL mR i) *
            Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
            lemma_1_i_sinhKernel ν h (p.h ⟨i.1, by omega⟩) (p.h (subMid mL mR)) τ|) =
          fun τ ↦ p.θStar (ifaceL mL mR i) *
            Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
            |lemma_1_i_sinhKernel ν h (p.h ⟨i.1, by omega⟩) (p.h (subMid mL mR)) τ| := by
        ext τ; rw [abs_mul, abs_of_nonneg (mul_nonneg hθ_nn (Real.sqrt_nonneg _))]
      rw [hscale, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hbd (mul_nonneg hθ_nn (Real.sqrt_nonneg _))).trans_eq
        (by ring)
  · simp_rw [ite_eq_right hji]
    by_cases hstep : i.1 = j.1 + 1
    · simp_rw [ite_eq_left hstep]
      have hbd := (lemma_1_ii hν₀ hν₁ hT hh₀ (hh_lt ⟨i.1, by omega⟩)).2.2.2.2.2
      have hscale :
          (fun τ ↦ |p.θStar (ifaceL mL mR i) * lemma_1_iiKernel ν h (p.h ⟨i.1, by omega⟩) τ|) =
          fun τ ↦ p.θStar (ifaceL mL mR i) * |lemma_1_iiKernel ν h (p.h ⟨i.1, by omega⟩) τ| := by
        ext τ; rw [abs_mul, abs_of_nonneg hθ_nn]
      rw [hscale, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hbd) hθ_nn
    · simp_rw [ite_eq_right hstep]
      by_cases h3 : i.1 < j.1 ∧ j.1 + 1 < mL
      · simp_rw [dite_eq_left h3]
        have hn : 3 ≤ j.1 + 2 - i.1 := by omega
        have hbd := (lemma_1_iii hν₀ hν₁ hT hn (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) hh₀
          (fun _ ↦ hh_lt _)).2.2.2.2.2
        have hscale :
            (fun τ ↦ |-(p.θStar (ifaceL mL mR i) *
              Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)) *
              lemma_1_iiiKernel ν (j.1 + 2 - i.1)
                (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) h τ|) =
            fun τ ↦ p.θStar (ifaceL mL mR i) *
              Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
              |lemma_1_iiiKernel ν (j.1 + 2 - i.1)
                (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) h τ| := by
          ext τ; rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hθ_nn (Real.sqrt_nonneg _))]
        rw [hscale, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hθ_nn (Real.sqrt_nonneg _))
        have hd : j.1 + 2 - i.1 - 2 = j.1 - i.1 := by omega
        have hcast : ((j.1 + 2 - i.1 : ℕ) : ℝ) - 2 = ((j.1 - i.1 : ℕ) : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            ← Nat.cast_sub (by omega : 2 ≤ j.1 + 2 - i.1), hd]
        have h0 : (⟨i.1 + (⟨0, by omega⟩ : Fin (j.1 + 2 - i.1)).1, by omega⟩ :
            Fin (mL + 1 + mR)) = ⟨i.1, by omega⟩ := Fin.ext rfl
        have hlast : (⟨i.1 + (⟨j.1 + 2 - i.1 - 1, by omega⟩ : Fin (j.1 + 2 - i.1)).1,
            by omega⟩ : Fin (mL + 1 + mR)) = ⟨j.1 + 1, by omega⟩ := by ext; dsimp; omega
        have hprod_eq : (∏ k : Fin (j.1 + 2 - i.1 - 2),
            (1 + fracLT ν T / (2 * p.h ⟨i.1 + (⟨k.1 + 1, by omega⟩ : Fin (j.1 + 2 - i.1)).1,
              by omega⟩))) =
            ∏ k : Fin (j.1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1 + 1, by omega⟩)) :=
          Fintype.prod_equiv (finCongr hd) _ _ fun k ↦
            congrArg (fun r ↦ 1 + fracLT ν T / (2 * p.h r)) (Fin.ext (by dsimp; omega))
        have hsum_eq : (∑ k : Fin (j.1 + 2 - i.1 - 2),
            p.h ⟨i.1 + (⟨k.1 + 1, by omega⟩ : Fin (j.1 + 2 - i.1)).1, by omega⟩) =
            ∑ k : Fin (j.1 - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩ :=
          Fintype.sum_equiv (finCongr hd) _ _ fun k ↦ congrArg p.h (Fin.ext (by dsimp; omega))
        have hpow : (2 : ℝ) ^ (j.1 + 2 - i.1 - 2) = 2 ^ (j.1 - i.1) := by rw [hd]
        rwa [hpow, hcast, h0, hlast, hprod_eq, hsum_eq] at hbd
      · simp_rw [dite_eq_right h3]
        by_cases h4 : i.1 < j.1 ∧ j.1 = mL - 1
        · simp_rw [dite_eq_left h4]
          have hn : 3 ≤ mL + 1 - i.1 := by omega
          have hbd := (lemma_1_iv hν₀ hν₁ hT hn (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) hh₀
            (fun _ ↦ hh_lt _)).2.2.2.2.2
          have hscale :
              (fun τ ↦ |-(p.θStar (ifaceL mL mR i) *
                Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)) *
                lemma_1_ivKernel ν (mL + 1 - i.1)
                  (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) h τ|) =
              fun τ ↦ p.θStar (ifaceL mL mR i) *
                Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
                |lemma_1_ivKernel ν (mL + 1 - i.1)
                  (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) h τ| := by
            ext τ; rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hθ_nn (Real.sqrt_nonneg _))]
          rw [hscale, integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hθ_nn (Real.sqrt_nonneg _))
          have hd : mL + 1 - i.1 - 2 = mL - 1 - i.1 := by omega
          have hcast : ((mL + 1 - i.1 : ℕ) : ℝ) - 2 = ((mL - 1 - i.1 : ℕ) : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              ← Nat.cast_sub (by omega : 2 ≤ mL + 1 - i.1), hd]
          have h0 : (⟨i.1 + (⟨0, by omega⟩ : Fin (mL + 1 - i.1)).1, by omega⟩ :
              Fin (mL + 1 + mR)) = ⟨i.1, by omega⟩ := Fin.ext rfl
          have hlast : (⟨i.1 + (⟨mL + 1 - i.1 - 1, by omega⟩ : Fin (mL + 1 - i.1)).1,
              by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
            ext; change i.1 + (mL + 1 - i.1 - 1) = mL; omega
          have hprod_eq : (∏ k : Fin (mL + 1 - i.1 - 2),
              (1 + fracLT ν T / (2 * p.h ⟨i.1 + (⟨k.1 + 1, by omega⟩ : Fin (mL + 1 - i.1)).1,
                by omega⟩))) =
              ∏ k : Fin (mL - 1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1 + 1, by omega⟩)) :=
            Fintype.prod_equiv (finCongr hd) _ _ fun k ↦
              congrArg (fun r ↦ 1 + fracLT ν T / (2 * p.h r)) (Fin.ext (by dsimp; omega))
          have hsum_eq : (∑ k : Fin (mL + 1 - i.1 - 2),
              p.h ⟨i.1 + (⟨k.1 + 1, by omega⟩ : Fin (mL + 1 - i.1)).1, by omega⟩) =
              ∑ k : Fin (mL - 1 - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩ :=
            Fintype.sum_equiv (finCongr hd) _ _ fun k ↦ congrArg p.h (Fin.ext (by dsimp; omega))
          have hpow : (2 : ℝ) ^ (mL + 1 - i.1 - 2) = 2 ^ (mL - 1 - i.1) := by rw [hd]
          rwa [hpow, hcast, h0, hlast, hprod_eq, hsum_eq] at hbd
        · simp_rw [dite_eq_right h4]
          by_cases h5 : j.1 = mL
          · simp_rw [ite_eq_left h5]
            have hm : 2 ≤ mL + 1 - i.1 := by omega
            have hbd := (lemma_1_v hν₀ hν₁ hT hm (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) hh₀
              (fun _ ↦ hh_lt _)).2.2.2.2.2
            have hscale :
                (fun τ ↦ |p.θStar (ifaceL mL mR i) *
                  Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
                  lemma_1_vKernel ν (mL + 1 - i.1)
                    (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) h τ|) =
                fun τ ↦ p.θStar (ifaceL mL mR i) *
                  Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
                  |lemma_1_vKernel ν (mL + 1 - i.1)
                    (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) h τ| := by
              ext τ; rw [abs_mul, abs_of_nonneg (mul_nonneg hθ_nn (Real.sqrt_nonneg _))]
            rw [hscale, integral_const_mul]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hθ_nn (Real.sqrt_nonneg _))
            have hd : mL + 1 - i.1 - 1 = mL - i.1 := by omega
            have hsum_eq : (∑ k : Fin (mL + 1 - i.1 - 1),
                p.h ⟨i.1 + (⟨k.1 + 1, by omega⟩ : Fin (mL + 1 - i.1)).1, by omega⟩) =
                ∑ k : Fin (mL - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩ :=
              Fintype.sum_equiv (finCongr hd) _ _ fun k ↦ congrArg p.h (Fin.ext (by dsimp; omega))
            rwa [hsum_eq] at hbd
          · simp_rw [ite_eq_right h5]; simp

theorem integral_abs_rhoOptShiftKernel_le (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    (i j : Fin (mL + mR)) :
    ∫ τ in Ioc 0 T, |p.ρOptShiftKernel ν h i j τ| ≤ p.waveEntryBound ν T h i j := by
  by_cases hi : i.1 < mL
  · rw [waveEntryBound, dite_eq_left hi]
    have hieq : i = ifaceL mL mR ⟨i.1, hi⟩ := rfl
    nth_rw 1 [hieq]
    exact p.integral_abs_rhoOptShiftKernel_left_le hν₀ hν₁ hT hh₀ hh ⟨i.1, hi⟩ j
  · rw [waveEntryBound, dite_eq_right hi, p.ρOptShiftKernel_reflect_symm]
    have hieq : (⟨mL + mR - 1 - i.1, by omega⟩ : Fin (mR + mL)) =
        ifaceL mR mL ⟨mL + mR - 1 - i.1, by omega⟩ := rfl
    nth_rw 1 [hieq]
    exact p.reflect.integral_abs_rhoOptShiftKernel_left_le hν₀ hν₁ hT hh₀
      (fun r ↦ by rw [p.reflect_h]; exact hh _)
      ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩

private lemma waveEntryBoundLeft_le_upper (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    (i : Fin mL) (j : Fin (mL + mR)) :
    p.waveEntryBoundLeft ν T h i j ≤ p.waveEntryUpperLeft ν T h i j := by
  have hB : 0 ≤ fracLambda ν := (fracLambda_pos hν₀ hν₁).le
  have hLT : 0 ≤ fracLT ν T := fracLT_nonneg hν₀ hν₁ hT.le
  have hβ : 0 ≤ 1 / (1 - ν) := div_nonneg zero_le_one (sub_pos.mpr hν₁).le
  have htν : 0 < T ^ ν := Real.rpow_pos_of_pos hT ν
  have hθ_nn : 0 ≤ p.θStar (ifaceL mL mR i) := (p.θStar_pos _).le
  have h1add : ∀ r, 1 + fracLT ν T / (2 * p.h r) ≤ 1 + fracLT ν T / (4 * h) := fun r ↦
    one_add_div_mono hLT (by positivity) (by linarith [hh r])
  have hexp_h : ∀ r,
      Real.exp (-2 * fracLambda ν * ((p.h r - h) / T ^ ν) ^ (1 / (1 - ν))) ≤
        Real.exp (-2 * fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))) := fun r ↦ by
    simpa only [neg_mul] using
      exp_neg_rpow_mono_arg (mul_nonneg zero_le_two hB) htν hβ hh₀.le (by linarith [hh r])
  have hdiag_aux : ∀ a b : Fin (mL + 1 + mR),
      2 * (1 + fracLT ν T / (2 * p.h a)) * (1 + fracLT ν T / (2 * p.h b)) *
        (Real.exp (-2 * fracLambda ν * ((p.h a - h) / T ^ ν) ^ (1 / (1 - ν))) +
          Real.exp (-2 * fracLambda ν * ((p.h b - h) / T ^ ν) ^ (1 / (1 - ν)))) ≤
      4 * (1 + fracLT ν T / (4 * h)) ^ 2 *
        Real.exp (-2 * fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))) := fun a b ↦ by
    have hpa : 0 ≤ 1 + fracLT ν T / (2 * p.h a) :=
      add_nonneg zero_le_one (div_nonneg hLT (mul_pos two_pos (p.h_pos a)).le)
    have hpb : 0 ≤ 1 + fracLT ν T / (2 * p.h b) :=
      add_nonneg zero_le_one (div_nonneg hLT (mul_pos two_pos (p.h_pos b)).le)
    have hprod : (1 + fracLT ν T / (2 * p.h a)) * (1 + fracLT ν T / (2 * p.h b)) ≤
        (1 + fracLT ν T / (4 * h)) ^ 2 := by
      rw [sq]; exact mul_le_mul (h1add a) (h1add b) hpb (by positivity)
    have hsum : Real.exp (-2 * fracLambda ν * ((p.h a - h) / T ^ ν) ^ (1 / (1 - ν))) +
        Real.exp (-2 * fracLambda ν * ((p.h b - h) / T ^ ν) ^ (1 / (1 - ν))) ≤
        2 * Real.exp (-2 * fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))) := by
      linarith [hexp_h a, hexp_h b]
    calc 2 * (1 + fracLT ν T / (2 * p.h a)) * (1 + fracLT ν T / (2 * p.h b)) *
          (Real.exp (-2 * fracLambda ν * ((p.h a - h) / T ^ ν) ^ (1 / (1 - ν))) +
            Real.exp (-2 * fracLambda ν * ((p.h b - h) / T ^ ν) ^ (1 / (1 - ν))))
        = 2 * ((1 + fracLT ν T / (2 * p.h a)) * (1 + fracLT ν T / (2 * p.h b))) *
            (Real.exp (-2 * fracLambda ν * ((p.h a - h) / T ^ ν) ^ (1 / (1 - ν))) +
              Real.exp (-2 * fracLambda ν * ((p.h b - h) / T ^ ν) ^ (1 / (1 - ν)))) := by ring
      _ ≤ 2 * (1 + fracLT ν T / (4 * h)) ^ 2 *
            (2 * Real.exp (-2 * fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod zero_le_two) hsum
            (by positivity) (by positivity)
      _ = 4 * (1 + fracLT ν T / (4 * h)) ^ 2 *
            Real.exp (-2 * fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))) := by ring
  rw [waveEntryBoundLeft, waveEntryUpperLeft]
  by_cases hji : j.1 = i.1
  · rw [ite_eq_left hji, ite_eq_left hji]
    by_cases hi1 : i.1 + 1 < mL
    · rw [dite_eq_left hi1, ite_eq_left hi1]
      have hsc : 0 ≤ p.θStar (ifaceL mL mR i) *
          Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) :=
        mul_nonneg hθ_nn (Real.sqrt_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left (hdiag_aux ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) hsc
      linarith
    · rw [dite_eq_right hi1, ite_eq_right hi1]
      have hsc : 0 ≤ p.θStar (ifaceL mL mR i) *
          Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) :=
        mul_nonneg hθ_nn (Real.sqrt_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left (hdiag_aux ⟨i.1, by omega⟩ (subMid mL mR)) hsc
      linarith
  · rw [ite_eq_right hji, ite_eq_right hji]
    by_cases hstep : i.1 = j.1 + 1
    · rw [ite_eq_left hstep, ite_eq_left hstep]
      have hexp1 : Real.exp (-fracLambda ν *
          ((p.h ⟨i.1, by omega⟩ - 2 * h) / T ^ ν) ^ (1 / (1 - ν))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hpos : 0 ≤ ((p.h ⟨i.1, by omega⟩ - 2 * h) / T ^ ν) ^ (1 / (1 - ν)) :=
          Real.rpow_nonneg (div_nonneg (by linarith [hh ⟨i.1, by omega⟩]) htν.le) _
        nlinarith
      calc p.θStar (ifaceL mL mR i) * (2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
            Real.exp (-fracLambda ν * ((p.h ⟨i.1, by omega⟩ - 2 * h) / T ^ ν) ^ (1 / (1 - ν))))
          ≤ p.θStar (ifaceL mL mR i) * (2 * (1 + fracLT ν T / (4 * h)) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul
              (mul_le_mul_of_nonneg_left (h1add _) zero_le_two) hexp1
              (Real.exp_pos _).le (by positivity)) hθ_nn
        _ = 2 * p.θStar (ifaceL mL mR i) * (1 + fracLT ν T / (4 * h)) := by ring
    · rw [ite_eq_right hstep, ite_eq_right hstep]
      by_cases h3 : i.1 < j.1 ∧ j.1 + 1 < mL
      · rw [dite_eq_left h3, dite_eq_left h3]
        set d := j.1 - i.1
        have hd_pos : 1 ≤ d := by omega
        have hprod := prod_one_add_div_le (fun k : Fin d ↦ p.h ⟨i.1 + k.1 + 1, by omega⟩)
          hLT hh₀ (fun _ ↦ hh _)
        have hsum_ge : 2 * ((d - 1 : ℕ) : ℝ) * h ≤
            (∑ k : Fin d, p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h := by
          have h1 : (∑ _k ∈ (Finset.univ : Finset (Fin d)), 2 * h) ≤
              ∑ k : Fin d, p.h ⟨i.1 + k.1 + 1, by omega⟩ :=
            Finset.sum_le_sum fun k _ ↦ (hh _).le
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
          rw [Nat.cast_sub hd_pos, Nat.cast_one]
          linarith
        have hden : 0 < (d : ℝ) * T ^ ν := mul_pos (by exact_mod_cast hd_pos) htν
        have hexp := exp_neg_rpow_mono_arg (mul_nonneg (Nat.cast_nonneg d) hB) hden hβ
          (by positivity) hsum_ge
        have hbr : 1 + 2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
            (1 + fracLT ν T / (2 * p.h ⟨j.1 + 1, by omega⟩)) *
            (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
              Real.exp (-2 * fracLambda ν *
                ((p.h ⟨j.1 + 1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν)))) ≤
            1 + 4 * (1 + fracLT ν T / (4 * h)) ^ 2 *
              Real.exp (-2 * fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))) := by
          linarith [hdiag_aux ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩]
        have hP : (2 : ℝ) ^ d *
            (∏ k : Fin d, (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1 + 1, by omega⟩))) ≤
            (2 : ℝ) ^ d * (1 + fracLT ν T / (4 * h)) ^ d :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        have hP2_nn : 0 ≤ (2 : ℝ) ^ d * (1 + fracLT ν T / (4 * h)) ^ d := by positivity
        have hbr_nn : 0 ≤ 1 + 2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
            (1 + fracLT ν T / (2 * p.h ⟨j.1 + 1, by omega⟩)) *
            (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
              Real.exp (-2 * fracLambda ν *
                ((p.h ⟨j.1 + 1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν)))) := by
          refine add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ?_) ?_) ?_)
          · exact add_nonneg zero_le_one (div_nonneg hLT (mul_pos two_pos (p.h_pos _)).le)
          · exact add_nonneg zero_le_one (div_nonneg hLT (mul_pos two_pos (p.h_pos _)).le)
          · positivity
        have hexp' :
            Real.exp (-(d : ℝ) * fracLambda ν *
              (((∑ k : Fin d, p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h) /
                ((d : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) ≤
            Real.exp (-(d : ℝ) * fracLambda ν *
              (2 * ((d - 1 : ℕ) : ℝ) * h / ((d : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) := by
          simpa only [neg_mul] using hexp
        have hmain := mul_le_mul (mul_le_mul hP hexp' (Real.exp_pos _).le hP2_nn)
          hbr hbr_nn (mul_nonneg hP2_nn (Real.exp_pos _).le)
        have hsc : 0 ≤ p.θStar (ifaceL mL mR i) *
            Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) :=
          mul_nonneg hθ_nn (Real.sqrt_nonneg _)
        exact (mul_le_mul_of_nonneg_left hmain hsc).trans_eq (by ring)
      · rw [dite_eq_right h3, dite_eq_right h3]
        by_cases h4 : i.1 < j.1 ∧ j.1 = mL - 1
        · rw [dite_eq_left h4, dite_eq_left h4]
          set d := mL - 1 - i.1
          have hd_pos : 1 ≤ d := by omega
          have hprod := prod_one_add_div_le (fun k : Fin d ↦ p.h ⟨i.1 + k.1 + 1, by omega⟩)
            hLT hh₀ (fun _ ↦ hh _)
          have hsum_ge : 2 * ((d - 1 : ℕ) : ℝ) * h ≤
              (∑ k : Fin d, p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h := by
            have h1 : (∑ _k ∈ (Finset.univ : Finset (Fin d)), 2 * h) ≤
                ∑ k : Fin d, p.h ⟨i.1 + k.1 + 1, by omega⟩ :=
              Finset.sum_le_sum fun _ _ ↦ (hh _).le
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
            rw [Nat.cast_sub hd_pos, Nat.cast_one]; linarith
          have hden : 0 < (d : ℝ) * T ^ ν := mul_pos (by exact_mod_cast hd_pos) htν
          have hexp := exp_neg_rpow_mono_arg (mul_nonneg (Nat.cast_nonneg d) hB) hden hβ
            (by positivity) hsum_ge
          have hbr : 1 + 2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
              (1 + fracLT ν T / (2 * p.h (subMid mL mR))) *
              (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
                Real.exp (-2 * fracLambda ν *
                  ((p.h (subMid mL mR) - h) / T ^ ν) ^ (1 / (1 - ν)))) ≤
              1 + 4 * (1 + fracLT ν T / (4 * h)) ^ 2 *
                Real.exp (-2 * fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))) := by
            linarith [hdiag_aux ⟨i.1, by omega⟩ (subMid mL mR)]
          have hP : (2 : ℝ) ^ d *
              (∏ k : Fin d, (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1 + 1, by omega⟩))) ≤
              (2 : ℝ) ^ d * (1 + fracLT ν T / (4 * h)) ^ d :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
          have hP2_nn : 0 ≤ (2 : ℝ) ^ d * (1 + fracLT ν T / (4 * h)) ^ d := by positivity
          have hbr_nn : 0 ≤ 1 + 2 * (1 + fracLT ν T / (2 * p.h ⟨i.1, by omega⟩)) *
              (1 + fracLT ν T / (2 * p.h (subMid mL mR))) *
              (Real.exp (-2 * fracLambda ν * ((p.h ⟨i.1, by omega⟩ - h) / T ^ ν) ^ (1 / (1 - ν))) +
                Real.exp (-2 * fracLambda ν *
                  ((p.h (subMid mL mR) - h) / T ^ ν) ^ (1 / (1 - ν)))) := by
            refine add_nonneg zero_le_one
              (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ?_) ?_) (by positivity))
            · exact add_nonneg zero_le_one (div_nonneg hLT (mul_pos two_pos (p.h_pos _)).le)
            · exact add_nonneg zero_le_one (div_nonneg hLT (mul_pos two_pos (p.h_pos _)).le)
          have hexp' :
              Real.exp (-(d : ℝ) * fracLambda ν *
                (((∑ k : Fin d, p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h) /
                  ((d : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) ≤
              Real.exp (-(d : ℝ) * fracLambda ν *
                (2 * ((d - 1 : ℕ) : ℝ) * h / ((d : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) := by
            simpa only [neg_mul] using hexp
          have hmain := mul_le_mul (mul_le_mul hP hexp' (Real.exp_pos _).le hP2_nn)
            hbr hbr_nn (mul_nonneg hP2_nn (Real.exp_pos _).le)
          have hsc : 0 ≤ p.θStar (ifaceL mL mR i) *
              Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) :=
            mul_nonneg hθ_nn (Real.sqrt_nonneg _)
          exact (mul_le_mul_of_nonneg_left hmain hsc).trans_eq (by ring)
        · rw [dite_eq_right h4, dite_eq_right h4]
          by_cases h5 : j.1 = mL
          · rw [ite_eq_left h5, ite_eq_left h5]
            have hm_pos : 1 ≤ mL - i.1 := by omega
            have hprod := prod_one_add_div_le (fun k : Fin (mL + 1 - i.1) ↦
                p.h ⟨i.1 + k.1, by omega⟩) hLT hh₀ (fun _ ↦ hh _)
            have hsum_ge : 2 * ((mL - i.1 - 1 : ℕ) : ℝ) * h ≤
                (∑ k : Fin (mL - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h := by
              have h1 : (∑ _k ∈ (Finset.univ : Finset (Fin (mL - i.1))), 2 * h) ≤
                  ∑ k : Fin (mL - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩ :=
                Finset.sum_le_sum fun _ _ ↦ (hh _).le
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
              rw [Nat.cast_sub hm_pos, Nat.cast_one]; linarith
            have hden : 0 < ((mL + 1 - i.1 : ℕ) : ℝ) * T ^ ν :=
              mul_pos (Nat.cast_pos.mpr (by omega)) htν
            have hexp := exp_neg_rpow_mono_arg (mul_nonneg (Nat.cast_nonneg (mL + 1 - i.1)) hB)
              hden hβ (by positivity) hsum_ge
            have hP : (2 : ℝ) ^ (mL + 1 - i.1) *
                (∏ k : Fin (mL + 1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1, by omega⟩))) ≤
                (2 : ℝ) ^ (mL + 1 - i.1) * (1 + fracLT ν T / (4 * h)) ^ (mL + 1 - i.1) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
            have hexp' :
                Real.exp (-((mL + 1 - i.1 : ℕ) : ℝ) * fracLambda ν *
                  (((∑ k : Fin (mL - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩) - 2 * h) /
                    (((mL + 1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) ≤
                Real.exp (-((mL + 1 - i.1 : ℕ) : ℝ) * fracLambda ν *
                  (2 * ((mL - i.1 - 1 : ℕ) : ℝ) * h /
                    (((mL + 1 - i.1 : ℕ) : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) := by
              simpa only [neg_mul] using hexp
            have hmain := mul_le_mul hP hexp' (Real.exp_pos _).le (by positivity)
            have hsc : 0 ≤ p.θStar (ifaceL mL mR i) *
                Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) :=
              mul_nonneg hθ_nn (Real.sqrt_nonneg _)
            exact (mul_le_mul_of_nonneg_left hmain hsc).trans_eq (by ring)
          · rw [ite_eq_right h5, ite_eq_right h5]

theorem waveEntryBound_le_upper (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    (i j : Fin (mL + mR)) :
    p.waveEntryBound ν T h i j ≤ p.waveEntryUpper ν T h i j := by
  by_cases hi : i.1 < mL
  · rw [waveEntryBound, waveEntryUpper, dite_eq_left hi, dite_eq_left hi]
    exact p.waveEntryBoundLeft_le_upper hν₀ hν₁ hT hh₀ hh ⟨i.1, hi⟩ j
  · rw [waveEntryBound, waveEntryUpper, dite_eq_right hi, dite_eq_right hi]
    exact p.reflect.waveEntryBoundLeft_le_upper hν₀ hν₁ hT hh₀
      (fun r ↦ by rw [p.reflect_h]; exact hh _) _ _

theorem sum_abs_rhoOptShiftKernel_le_waveInfNorm (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    (i : Fin (mL + mR)) :
    (∑ j : Fin (mL + mR), ∫ τ in Ioc 0 T, |p.ρOptShiftKernel ν h i j τ|) ≤
      p.waveInfNorm ν T h :=
  (Finset.sum_le_sum fun j _ ↦
    (p.integral_abs_rhoOptShiftKernel_le hν₀ hν₁ hT hh₀ hh i j).trans
      (p.waveEntryBound_le_upper hν₀ hν₁ hT hh₀ hh i j)).trans
    (Finset.le_sup' (fun r ↦ ∑ j : Fin (mL + mR), p.waveEntryUpper ν T h r j)
      (Finset.mem_univ i))

end WaveMatrixBounds

/-! ### Shifted Time-Domain Iterates `dnwrShiftIter1D` and Repaired Convergence -/

section WaveConvergence

variable {mL mR : ℕ}

/-- One time-domain step of the exponentially shifted 1D DNWR operator
(`Proof_DNWR.tex:428`). -/
def dnwrShiftStep1D (p : SplitParams mL mR) (ν h : ℝ)
    (vPrev : Fin (mL + mR) → ℝ → ℝ) (i : Fin (mL + mR)) (t : ℝ) : ℝ :=
  ∑ j : Fin (mL + mR), TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t

theorem dnwrShiftStep1D_def (p : SplitParams mL mR) (ν h : ℝ)
    (vPrev : Fin (mL + mR) → ℝ → ℝ) (i : Fin (mL + mR)) (t : ℝ) :
    p.dnwrShiftStep1D ν h vPrev i t =
      ∑ j : Fin (mL + mR), TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t := by rfl

/-- Time-domain shifted interface error sequence `χ^{(k)}` (`Proof_DNWR.tex:426-439`). -/
def dnwrShiftIter1D (p : SplitParams mL mR) (ν h : ℝ)
    (v₀ : Fin (mL + mR) → ℝ → ℝ) : ℕ → Fin (mL + mR) → ℝ → ℝ
  | 0 => v₀
  | k + 1 => p.dnwrShiftStep1D ν h (p.dnwrShiftIter1D ν h v₀ k)

@[simp]
theorem dnwrShiftIter1D_zero (p : SplitParams mL mR) (ν h : ℝ)
    (v₀ : Fin (mL + mR) → ℝ → ℝ) : p.dnwrShiftIter1D ν h v₀ 0 = v₀ := by rfl

@[simp]
theorem dnwrShiftIter1D_succ (p : SplitParams mL mR) (ν h : ℝ)
    (v₀ : Fin (mL + mR) → ℝ → ℝ) (k : ℕ) :
    p.dnwrShiftIter1D ν h v₀ (k + 1) = p.dnwrShiftStep1D ν h (p.dnwrShiftIter1D ν h v₀ k) := by
  rfl

private lemma memLp_causalConv_top_of_shift {K w : ℝ → ℝ} {T : ℝ}
    (hK : IntegrableOn K (Icc 0 T) volume)
    (hw : MemLp w ⊤ (volume.restrict (Ioc 0 T))) :
    MemLp (TauCeti.causalConv K w) ⊤ (volume.restrict (Ioc 0 T)) := by
  have hw_ae := ae_abs_le_linftyNorm hw
  have hw_Ioc : IntegrableOn w (Ioc 0 T) volume :=
    (integrableOn_const (C := linftyNorm T w) (hs := measure_Ioc_lt_top.ne)).mono'
      hw.aestronglyMeasurable (hw_ae.mono fun _ ht ↦ by simpa [Real.norm_eq_abs] using ht)
  have hmeas : AEStronglyMeasurable (TauCeti.causalConv K w) (volume.restrict (Ioc 0 T)) :=
    ((MeasureTheory.integrableOn_causalConv hK
      (hw_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm)).mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  refine memLp_top_of_bound hmeas ((∫ s in Ioc 0 T, |K s|) * linftyNorm T w) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hsub_cc : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
  have hsub_oc : Ioc 0 τ ⊆ Ioc 0 T := Ioc_subset_Ioc_right hτ.2
  have hw_meas_τ : AEStronglyMeasurable w (volume.restrict (Icc 0 τ)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact hw.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub_oc le_rfl)
  have hw_bd_τ : ∀ᵐ s ∂volume.restrict (Icc 0 τ), ‖w s‖ ≤ linftyNorm T w := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono hsub_oc le_rfl) hw_ae] with s hs
    simpa [Real.norm_eq_abs] using hs
  have hconv := TauCeti.norm_causalConv_le_integral_abs_mul (E := ℝ) hτ.1.le
    (hK.mono_set hsub_cc) hw_meas_τ hw_bd_τ
  have hmono : (∫ s in (0 : ℝ)..τ, |K s|) ≤ ∫ s in Ioc 0 T, |K s| := by
    rw [intervalIntegral.integral_of_le hτ.1.le]
    exact setIntegral_mono_set (hK.mono_set Ioc_subset_Icc_self).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _) hsub_oc.eventuallySubset
  exact hconv.trans (mul_le_mul_of_nonneg_right hmono (linftyNorm_nonneg T w))

private lemma causalConv_comm_fn (f g : ℝ → ℝ) :
    TauCeti.causalConv f g = TauCeti.causalConv g f :=
  funext (TauCeti.causalConv_comm_real f g)

theorem memLp_dnwrShiftStep1D (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (_hT : 0 ≤ T) (hh₀ : 0 ≤ h) (hh : ∀ r, 2 * h < p.h r)
    {vPrev : Fin (mL + mR) → ℝ → ℝ}
    (hvPrev : ∀ j, MemLp (vPrev j) ⊤ (volume.restrict (Ioc 0 T))) (i : Fin (mL + mR)) :
    MemLp (p.dnwrShiftStep1D ν h vPrev i) ⊤ (volume.restrict (Ioc 0 T)) := by
  have hsum : ∀ s : Finset (Fin (mL + mR)),
      MemLp (fun t ↦ ∑ j ∈ s, TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t)
        ⊤ (volume.restrict (Ioc 0 T)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact MemLp.zero
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (memLp_causalConv_top_of_shift
        (p.continuous_ρOptShiftKernel hν₀ hν₁ hh₀ hh i a).continuousOn.integrableOn_Icc
        (hvPrev a)).add ih
  rw [show p.dnwrShiftStep1D ν h vPrev i =
      fun t ↦ ∑ j : Fin (mL + mR), TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t
      from funext fun t ↦ p.dnwrShiftStep1D_def ν h vPrev i t]
  exact hsum Finset.univ

theorem memLp_dnwrShiftIter1D (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 ≤ T) (hh₀ : 0 ≤ h) (hh : ∀ r, 2 * h < p.h r)
    {v₀ : Fin (mL + mR) → ℝ → ℝ}
    (hv₀ : ∀ j, MemLp (v₀ j) ⊤ (volume.restrict (Ioc 0 T))) :
    ∀ k i, MemLp (p.dnwrShiftIter1D ν h v₀ k i) ⊤ (volume.restrict (Ioc 0 T)) := by
  intro k; induction k with
  | zero => exact hv₀
  | succ k ih =>
    intro i; rw [dnwrShiftIter1D_succ]; exact p.memLp_dnwrShiftStep1D hν₀ hν₁ hT hh₀ hh ih i

private lemma linftyNorm_dnwrShiftStep1D_le (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    {vPrev : Fin (mL + mR) → ℝ → ℝ}
    (hvPrev : ∀ j, MemLp (vPrev j) ⊤ (volume.restrict (Ioc 0 T))) (i : Fin (mL + mR)) :
    linftyNorm T (p.dnwrShiftStep1D ν h vPrev i) ≤
      p.waveInfNorm ν T h *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyNorm T (vPrev j)) := by
  have hM : 0 ≤ Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyNorm T (vPrev j)) :=
    (linftyNorm_nonneg T (vPrev ⟨0, by have := p.hmL; omega⟩)).trans
      (Finset.le_sup' (fun j ↦ linftyNorm T (vPrev j)) (Finset.mem_univ _))
  have hterm : ∀ j : Fin (mL + mR),
      MemLp (fun t ↦ TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t)
        ⊤ (volume.restrict (Ioc 0 T)) ∧
      linftyNorm T (TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j)) ≤
        (∫ τ in Ioc 0 T, |p.ρOptShiftKernel ν h i j τ|) *
          Finset.univ.sup' p.ifaceNonempty (fun r ↦ linftyNorm T (vPrev r)) := fun j ↦ by
    have hK_int := p.integrableOn_ρOptShiftKernel_Ioc hν₀ hν₁ hh₀.le hh i j T
    have hK_cc : IntegrableOn (p.ρOptShiftKernel ν h i j) (Icc 0 T) volume :=
      (p.continuous_ρOptShiftKernel hν₀ hν₁ hh₀.le hh i j).continuousOn.integrableOn_Icc
    have hsimp := simpleLaplaceLemma_ii (hvPrev j) hK_int
    rw [causalConv_comm_fn] at hsimp
    exact ⟨memLp_causalConv_top_of_shift hK_cc (hvPrev j), (hsimp.trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun r ↦ linftyNorm T (vPrev r)) (Finset.mem_univ j))
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _))).trans_eq (mul_comm _ _)⟩
  have hsum_le : ∀ S : Finset (Fin (mL + mR)),
      linftyNorm T (fun t ↦ ∑ j ∈ S, TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t) ≤
        (∑ j ∈ S, ∫ τ in Ioc 0 T, |p.ρOptShiftKernel ν h i j τ|) *
          Finset.univ.sup' p.ifaceNonempty (fun r ↦ linftyNorm T (vPrev r)) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_mul]
      exact linftyNorm_le_of_ae_le le_rfl (ae_of_all _ fun _ ↦ by simp)
    | insert a S ha ih =>
      have hmem_S : MemLp
          (fun t ↦ ∑ j ∈ S, TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t)
          ⊤ (volume.restrict (Ioc 0 T)) := by
        clear ih; induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact MemLp.zero
        | insert b S' hb ih' =>
          simp_rw [Finset.sum_insert hb]
          exact (hterm b).1.add (ih' (fun hx ↦ ha (Finset.mem_insert_of_mem hx)))
      have hadd := linftyNorm_add_le (hterm a).1 hmem_S
      simp only [Finset.sum_insert ha]
      have hfn : (fun t ↦ TauCeti.causalConv (p.ρOptShiftKernel ν h i a) (vPrev a) t +
            ∑ j ∈ S, TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t) =
          (TauCeti.causalConv (p.ρOptShiftKernel ν h i a) (vPrev a) +
            fun t ↦ ∑ j ∈ S, TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t) := rfl
      rw [hfn]
      calc linftyNorm T (TauCeti.causalConv (p.ρOptShiftKernel ν h i a) (vPrev a) +
              fun t ↦ ∑ j ∈ S, TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t)
          ≤ linftyNorm T (TauCeti.causalConv (p.ρOptShiftKernel ν h i a) (vPrev a)) +
              linftyNorm T (fun t ↦ ∑ j ∈ S,
                TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t) := hadd
        _ ≤ (∫ τ in Ioc 0 T, |p.ρOptShiftKernel ν h i a τ|) *
                Finset.univ.sup' p.ifaceNonempty (fun r ↦ linftyNorm T (vPrev r)) +
              (∑ j ∈ S, ∫ τ in Ioc 0 T, |p.ρOptShiftKernel ν h i j τ|) *
                Finset.univ.sup' p.ifaceNonempty (fun r ↦ linftyNorm T (vPrev r)) :=
            add_le_add (hterm a).2 ih
        _ = ((∫ τ in Ioc 0 T, |p.ρOptShiftKernel ν h i a τ|) +
              ∑ j ∈ S, ∫ τ in Ioc 0 T, |p.ρOptShiftKernel ν h i j τ|) *
                Finset.univ.sup' p.ifaceNonempty (fun r ↦ linftyNorm T (vPrev r)) := by ring
  rw [show p.dnwrShiftStep1D ν h vPrev i =
      fun t ↦ ∑ j : Fin (mL + mR), TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (vPrev j) t
      from funext fun t ↦ p.dnwrShiftStep1D_def ν h vPrev i t]
  exact (hsum_le Finset.univ).trans (mul_le_mul_of_nonneg_right
    (p.sum_abs_rhoOptShiftKernel_le_waveInfNorm hν₀ hν₁ hT hh₀ hh i) hM)

private lemma linftyNorm_dnwrShiftIter1D_le (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    {v₀ : Fin (mL + mR) → ℝ → ℝ}
    (hv₀ : ∀ j, MemLp (v₀ j) ⊤ (volume.restrict (Ioc 0 T))) (k : ℕ) :
    Finset.univ.sup' p.ifaceNonempty (fun i ↦ linftyNorm T (p.dnwrShiftIter1D ν h v₀ k i)) ≤
      (p.waveInfNorm ν T h) ^ k *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyNorm T (v₀ j)) := by
  induction k with
  | zero => simp [dnwrShiftIter1D_zero]
  | succ k ih =>
    refine Finset.sup'_le p.ifaceNonempty _ fun i _ ↦ ?_
    rw [dnwrShiftIter1D_succ]
    calc linftyNorm T (p.dnwrShiftStep1D ν h (p.dnwrShiftIter1D ν h v₀ k) i)
        ≤ p.waveInfNorm ν T h * Finset.univ.sup' p.ifaceNonempty
            (fun j ↦ linftyNorm T (p.dnwrShiftIter1D ν h v₀ k j)) :=
          p.linftyNorm_dnwrShiftStep1D_le hν₀ hν₁ hT hh₀ hh
            (p.memLp_dnwrShiftIter1D hν₀ hν₁ hT.le hh₀.le hh hv₀ k) i
      _ ≤ p.waveInfNorm ν T h * ((p.waveInfNorm ν T h) ^ k *
            Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyNorm T (v₀ j))) :=
          mul_le_mul_of_nonneg_left ih (p.waveInfNorm_nonneg hν₀ hν₁ hT hh₀)
      _ = (p.waveInfNorm ν T h) ^ (k + 1) *
            Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyNorm T (v₀ j)) := by
          rw [pow_succ']; ring

private lemma causalConv_stableSubDensity_stableSubDensity {ν a b : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (ha : 0 < a) (hb : 0 < b) :
    TauCeti.causalConv (stableSubDensity (2 * ν) a) (stableSubDensity (2 * ν) b) =
      stableSubDensity (2 * ν) (a + b) := by
  ext t; rcases le_or_gt t 0 with ht | ht
  · rw [causalConv_of_nonpos (fun u hu ↦ stableSubDensity_of_nonpos_right (by linarith)
        (by linarith) b hu) ht,
      stableSubDensity_of_nonpos_right (by linarith) (by linarith) (a + b) ht]
  · have hconv := (stableSubDensity_convolution (α := 2 * ν) (by linarith) (by linarith)
      hb ha t).symm
    rw [add_comm b a] at hconv
    rw [hconv, TauCeti.causalConv_def, intervalIntegral.integral_of_le ht.le]
    have hsub : (fun s : ℝ ↦ stableSubDensity (2 * ν) b s * stableSubDensity (2 * ν) a (t - s)) =
        (Icc 0 t).indicator
          (fun s : ℝ ↦ stableSubDensity (2 * ν) a (t - s) * stableSubDensity (2 * ν) b s) := by
      ext s; by_cases hs : s ∈ Icc 0 t
      · rw [indicator_of_mem hs, mul_comm]
      · rw [indicator_of_notMem hs]; rcases lt_or_ge s 0 with hlt | hge
        · rw [stableSubDensity_of_nonpos_right (by linarith) (by linarith) b hlt.le, zero_mul]
        · have hts : t - s ≤ 0 := by by_contra hgt; push Not at hgt; exact hs ⟨hge, by linarith⟩
          rw [stableSubDensity_of_nonpos_right (by linarith) (by linarith) a hts, mul_zero]
    rw [hsub, integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
    simp [smul_eq_mul]

private lemma causalConv_stableSubDensity_rhoOptShiftKernel (p : SplitParams mL mR) {ν h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    (i j : Fin (mL + mR)) :
    TauCeti.causalConv (stableSubDensity (2 * ν) (2 * h)) (p.ρOptShiftKernel ν h i j) =
      p.ρOptKernel ν i j := by
  ext t; rcases le_or_gt t 0 with ht | ht
  · rw [causalConv_of_nonpos (fun u hu ↦ p.ρOptShiftKernel_of_nonpos hν₀ hν₁ hh₀.le hh i j hu) ht,
      p.ρOptKernel_of_nonpos hν₀ hν₁ i j ht]
  · have hμ_cont := continuous_stableSubDensity (2 * ν) (2 * h)
    have hK_cont := p.continuous_ρOptShiftKernel hν₀ hν₁ hh₀.le hh i j
    have hconv_cont : Continuous
        (TauCeti.causalConv (stableSubDensity (2 * ν) (2 * h)) (p.ρOptShiftKernel ν h i j)) := by
      rw [show TauCeti.causalConv (stableSubDensity (2 * ν) (2 * h)) (p.ρOptShiftKernel ν h i j) =
          fun x ↦ ∫ u in (0 : ℝ)..x,
            stableSubDensity (2 * ν) (2 * h) (x - u) * p.ρOptShiftKernel ν h i j u from
          funext fun x ↦ by simp only [TauCeti.causalConv_def, smul_eq_mul]]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (a₀ := 0) (by fun_prop) continuous_id
    have hμ_int : ∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) *
        stableSubDensity (2 * ν) (2 * h) τ) (Ioi 0) volume := fun s hs ↦
      (integrableOn_stableSubDensity (2 * ν) (2 * h)).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hμ_cont.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ by
          have hnn := stableSubDensity_nonneg (2 * ν) (2 * h) τ
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
          exact mul_le_of_le_one_left hnn
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le (mem_Ioi.mp hτ).le))))
    have hconv_int : ∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) *
        TauCeti.causalConv (stableSubDensity (2 * ν) (2 * h)) (p.ρOptShiftKernel ν h i j) τ)
        (Ioi 0) volume ∧ realLaplace
          (TauCeti.causalConv (stableSubDensity (2 * ν) (2 * h)) (p.ρOptShiftKernel ν h i j)) s =
        realLaplace (stableSubDensity (2 * ν) (2 * h)) s *
          realLaplace (p.ρOptShiftKernel ν h i j) s := fun s hs ↦
      realLaplace_causalConv_of_causal
        (fun τ hτ ↦ stableSubDensity_of_nonpos_right (by linarith) (by linarith) (2 * h) hτ)
        (hμ_int s hs) (fun τ hτ ↦ p.ρOptShiftKernel_of_nonpos hν₀ hν₁ hh₀.le hh i j hτ)
        (p.integrableOn_exp_neg_mul_ρOptShiftKernel hν₀ hν₁ hh₀.le hh i j hs)
    have hker_int : IntegrableOn (fun τ ↦ Real.exp (-(1 * τ)) * p.ρOptKernel ν i j τ)
        (Ioi 0) volume := by
      simpa only [one_mul] using
        (p.integrableOn_exp_neg_mul_ρOptKernel hν₀ hν₁ i j one_pos).congr_fun
          (fun _ _ ↦ by ring_nf) measurableSet_Ioi
    refine eq_of_laplace_eq_of_continuousOn hconv_cont.continuousOn
      (p.continuous_ρOptKernel hν₀ hν₁ i j).continuousOn (hconv_int 1 one_pos).1 hker_int
      (fun s hs ↦ ?_) ht
    have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs
    have hμ_lap : realLaplace (stableSubDensity (2 * ν) (2 * h)) s =
        Real.exp (-2 * h * s ^ ν) := by
      rw [realLaplace_def, setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by rw [neg_mul],
        laplace_stableSubDensity (by linarith) (by linarith) (by positivity) hs_pos.le,
        show 2 * ν / 2 = ν by ring]
      ring_nf
    have hlap_eq : ((realLaplace (TauCeti.causalConv (stableSubDensity (2 * ν) (2 * h))
          (p.ρOptShiftKernel ν h i j)) s : ℝ) : ℂ) =
        ((realLaplace (p.ρOptKernel ν i j) s : ℝ) : ℂ) := by
      rw [(hconv_int s hs_pos).2, Complex.ofReal_mul, hμ_lap,
        p.ofReal_realLaplace_ρOptShiftKernel hν₀ hν₁ hh₀.le hh i j hs_pos,
        p.ofReal_realLaplace_ρOptKernel hν₀ hν₁ i j hs_pos,
        ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add,
        show ((-2 * h * s ^ ν : ℝ) : ℂ) + ((2 * h * s ^ ν : ℝ) : ℂ) = 0 by push_cast; ring,
        Complex.exp_zero, one_mul]
    simpa only [realLaplace_def, neg_mul] using Complex.ofReal_injective hlap_eq

private lemma causalConv_congr_ae_Ioc {K w₁ w₂ : ℝ → ℝ} {T t : ℝ} (ht₀ : 0 ≤ t) (htT : t ≤ T)
    (hw : w₁ =ᵐ[volume.restrict (Ioc 0 T)] w₂) :
    TauCeti.causalConv K w₁ t = TauCeti.causalConv K w₂ t := by
  rw [TauCeti.causalConv_def, TauCeti.causalConv_def]
  refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_iff.mpr ?_)
  have hsub : {u | ¬(u ∈ uIoc 0 t → K (t - u) • w₁ u = K (t - u) • w₂ u)} ⊆
      {u | ¬(w₁ u = w₂ u)} ∩ Ioc 0 T := fun u hu ↦ by
    simp only [mem_ofPred_eq, not_forall, uIoc_of_le ht₀] at hu
    exact ⟨fun heq ↦ hu.2 (by simp [heq]), ⟨hu.1.1, hu.1.2.trans htT⟩⟩
  exact measure_mono_null hsub (by rwa [← Measure.restrict_apply' measurableSet_Ioc, ← ae_iff])

private lemma causalConv_sum_right {k : ℕ} {f : ℝ → ℝ} {g : Fin k → ℝ → ℝ} {T t : ℝ}
    (ht : 0 ≤ t) (hf : Continuous f)
    (hg : ∀ j, AEStronglyMeasurable (g j) (volume.restrict (Icc 0 T)))
    (hg_bd : ∀ j, ∃ M, ∀ τ ∈ Icc 0 T, |g j τ| ≤ M) (htT : t ≤ T) :
    TauCeti.causalConv f (fun τ ↦ ∑ j : Fin k, g j τ) t =
      ∑ j : Fin k, TauCeti.causalConv f (g j) t := by
  have hint : ∀ j : Fin k, IntervalIntegrable (fun u ↦ f (t - u) * g j u) volume 0 t := fun j ↦ by
    obtain ⟨M, hM⟩ := hg_bd j
    have hg_Icc : IntegrableOn (g j) (Icc 0 t) volume :=
      (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
        ((hg j).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right htT) le_rfl))
        (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ by
          simpa [Real.norm_eq_abs] using hM τ ⟨hτ.1, hτ.2.trans htT⟩)
    have hf_bd : ∀ τ ∈ Icc 0 t, |f (t - τ)| ≤
        sSup ((fun r ↦ |f r|) '' Icc 0 t) := fun τ hτ ↦
      le_csSup (isCompact_Icc.bddAbove_image hf.abs.continuousOn)
        ⟨t - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, rfl⟩
    have hf_cont : AEStronglyMeasurable (fun u ↦ f (t - u)) (volume.restrict (Icc 0 t)) :=
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    refine (hg_Icc.norm.const_mul (sSup ((fun r ↦ |f r|) '' Icc 0 t))).mono'
      (hf_cont.mul hg_Icc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf_bd u hu) (abs_nonneg _)
  have hsum : ∀ S : Finset (Fin k),
      (∫ u in (0 : ℝ)..t, ∑ j ∈ S, f (t - u) * g j u) =
        ∑ j ∈ S, ∫ u in (0 : ℝ)..t, f (t - u) * g j u := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hint_S : IntervalIntegrable (fun u ↦ ∑ j ∈ S, f (t - u) * g j u) volume 0 t := by
        clear ih; induction S using Finset.induction_on with
        | empty => simp
        | insert b S' hb ih' =>
          simp_rw [Finset.sum_insert hb]
          exact (hint b).add (ih' fun hx ↦ ha (Finset.mem_insert_of_mem hx))
      exact (intervalIntegral.integral_add (hint a) hint_S).trans (congrArg _ ih)
  simp_rw [TauCeti.causalConv_def, smul_eq_mul, Finset.mul_sum]; exact hsum Finset.univ

private lemma causalConv_rhoOptShift_meas_bd (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    (i j : Fin (mL + mR)) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hg_bd : ∃ M, ∀ τ ∈ Icc 0 T, |g τ| ≤ M) :
    AEStronglyMeasurable (fun τ ↦ TauCeti.causalConv (p.ρOptShiftKernel ν h i j) g τ)
      (volume.restrict (Icc 0 T)) ∧
    ∃ M, ∀ τ ∈ Icc 0 T, |TauCeti.causalConv (p.ρOptShiftKernel ν h i j) g τ| ≤ M := by
  obtain ⟨Mg, hMg⟩ := hg_bd
  have hMg_nn : 0 ≤ Mg := (abs_nonneg _).trans (hMg 0 ⟨le_rfl, hT.le⟩)
  have hg_Icc : IntegrableOn g (Icc 0 T) volume :=
    (integrableOn_const (C := Mg) (hs := measure_Icc_lt_top.ne)).mono' hg_meas
      (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ by
        simpa [Real.norm_eq_abs] using hMg τ hτ)
  have hK_Icc : IntegrableOn (p.ρOptShiftKernel ν h i j) (Icc 0 T) volume :=
    (p.continuous_ρOptShiftKernel hν₀ hν₁ hh₀.le hh i j).continuousOn.integrableOn_Icc
  refine ⟨(MeasureTheory.integrableOn_causalConv hK_Icc hg_Icc).aestronglyMeasurable,
    Mg * ∫ s in (0 : ℝ)..T, |p.ρOptShiftKernel ν h i j s|, fun t ht ↦ ?_⟩
  have hconv := MeasureTheory.abs_causalConv_le_mul_integral_abs ht.1
    (fun τ hτ ↦ hMg τ ⟨hτ.1, hτ.2.trans ht.2⟩) (hK_Icc.mono_set (Icc_subset_Icc_right ht.2))
  rw [TauCeti.causalConv_comm_real] at hconv
  have hmono : (∫ s in (0 : ℝ)..t, |p.ρOptShiftKernel ν h i j s|) ≤
      ∫ s in (0 : ℝ)..T, |p.ρOptShiftKernel ν h i j s| := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_set (hK_Icc.mono_set Ioc_subset_Icc_self).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _) (Ioc_subset_Ioc_right ht.2).eventuallySubset
  exact hconv.trans (mul_le_mul_of_nonneg_left hmono hMg_nn)

private lemma dnwrIter1D_eq_causalConv_dnwrShiftIter1D (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    {w₀ : Fin (mL + mR) → ℝ → ℝ}
    (hw₀_meas : ∀ j, AEStronglyMeasurable (w₀ j) (volume.restrict (Icc 0 T)))
    (hw₀_bd : ∀ j, ∃ M, ∀ τ ∈ Icc 0 T, |w₀ j τ| ≤ M) :
    ∀ k : ℕ, 1 ≤ k → ∀ i : Fin (mL + mR), ∀ t ∈ Icc 0 T,
      p.dnwrIter1D ν w₀ k i t =
        TauCeti.causalConv (stableSubDensity (2 * ν) (2 * (k : ℝ) * h))
          (p.dnwrShiftIter1D ν h w₀ k i) t := by
  have hshift_bd : ∀ k : ℕ, ∀ j : Fin (mL + mR),
      AEStronglyMeasurable (p.dnwrShiftIter1D ν h w₀ k j) (volume.restrict (Icc 0 T)) ∧
      ∃ M, ∀ τ ∈ Icc 0 T, |p.dnwrShiftIter1D ν h w₀ k j τ| ≤ M := fun k ↦ by
    induction k with
    | zero => exact fun j ↦ ⟨hw₀_meas j, hw₀_bd j⟩
    | succ k ih =>
      intro j
      have hterm := fun r ↦ p.causalConv_rhoOptShift_meas_bd hν₀ hν₁ hT hh₀ hh j r
        (ih r).1 (ih r).2
      have hmeas_sum : AEStronglyMeasurable (p.dnwrShiftIter1D ν h w₀ (k + 1) j)
          (volume.restrict (Icc 0 T)) := by
        have : p.dnwrShiftIter1D ν h w₀ (k + 1) j =
            ∑ r : Fin (mL + mR), fun t ↦ TauCeti.causalConv (p.ρOptShiftKernel ν h j r)
              (p.dnwrShiftIter1D ν h w₀ k r) t := by ext t; simp [dnwrShiftStep1D_def]
        rw [this]; exact Finset.aestronglyMeasurable_sum _ fun r _ ↦ (hterm r).1
      choose M hM using fun r ↦ (hterm r).2
      refine ⟨hmeas_sum, ∑ r, M r, fun t ht ↦ ?_⟩
      rw [dnwrShiftIter1D_succ, dnwrShiftStep1D_def]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ hM r t ht)
  intro k hk; induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    intro i t ht; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.zero_add, Nat.cast_one, mul_one, dnwrIter1D_succ, dnwrIter1D_zero,
        dnwrStep1D_def]
      have hfn : p.dnwrShiftIter1D ν h w₀ 1 i = fun τ ↦ ∑ j : Fin (mL + mR),
          TauCeti.causalConv (p.ρOptShiftKernel ν h i j) (w₀ j) τ :=
        funext fun _ ↦ by rw [dnwrShiftIter1D_succ, dnwrShiftIter1D_zero, dnwrShiftStep1D_def]
      have h0 := fun j ↦ p.causalConv_rhoOptShift_meas_bd hν₀ hν₁ hT hh₀ hh i j
        (hw₀_meas j) (hw₀_bd j)
      rw [hfn, causalConv_sum_right ht.1 (continuous_stableSubDensity (2 * ν) (2 * h))
        (fun j ↦ (h0 j).1) (fun j ↦ (h0 j).2) ht.2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← p.causalConv_stableSubDensity_rhoOptShiftKernel hν₀ hν₁ hh₀ hh i j]
      obtain ⟨Mj, hMj⟩ := hw₀_bd j
      exact MeasureTheory.causalConv_assoc ht.1
        (continuous_stableSubDensity (2 * ν) (2 * h)).continuousOn.integrableOn_Icc
        (p.continuous_ρOptShiftKernel hν₀ hν₁ hh₀.le hh i j).continuousOn.integrableOn_Icc
        ((hw₀_meas j).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))
        fun τ hτ ↦ hMj τ ⟨hτ.1, hτ.2.trans ht.2⟩
    · have ih_k := ih hk_pos
      rw [dnwrIter1D_succ, dnwrStep1D_def, dnwrShiftIter1D_succ]
      have hinner : ∀ j, ∀ u ∈ Icc 0 T,
          TauCeti.causalConv (p.ρOptKernel ν i j) (p.dnwrIter1D ν w₀ k j) u =
            TauCeti.causalConv (stableSubDensity (2 * ν) (2 * ((k + 1 : ℕ) : ℝ) * h))
              (TauCeti.causalConv (p.ρOptShiftKernel ν h i j)
                (p.dnwrShiftIter1D ν h w₀ k j)) u := fun j u hu ↦ by
        have heq_sub : TauCeti.causalConv (p.ρOptKernel ν i j) (p.dnwrIter1D ν w₀ k j) u =
            TauCeti.causalConv (p.ρOptKernel ν i j)
              (fun τ ↦ TauCeti.causalConv (stableSubDensity (2 * ν) (2 * (k : ℝ) * h))
                (p.dnwrShiftIter1D ν h w₀ k j) τ) u := by
          rw [TauCeti.causalConv_def, TauCeti.causalConv_def]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hu.1] at hs; rw [ih_k j s ⟨hs.1, hs.2.trans hu.2⟩]
        rw [heq_sub]
        obtain ⟨Mj, hMj⟩ := (hshift_bd k j).2
        have hμk_cont := continuous_stableSubDensity (2 * ν) (2 * (k : ℝ) * h)
        have hμ1_cont := continuous_stableSubDensity (2 * ν) (2 * h)
        have hK_cont := p.continuous_ρOptShiftKernel hν₀ hν₁ hh₀.le hh i j
        have hassoc1 := MeasureTheory.causalConv_assoc hu.1
          (p.continuous_ρOptKernel hν₀ hν₁ i j).continuousOn.integrableOn_Icc
          hμk_cont.continuousOn.integrableOn_Icc
          ((hshift_bd k j).1.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hu.2)
            le_rfl))
          (fun τ hτ ↦ hMj τ ⟨hτ.1, hτ.2.trans hu.2⟩)
        rw [← hassoc1]
        have hswap : (fun r ↦ TauCeti.causalConv (p.ρOptKernel ν i j)
              (stableSubDensity (2 * ν) (2 * (k : ℝ) * h)) r) =
            (fun r ↦ TauCeti.causalConv (stableSubDensity (2 * ν) (2 * ((k + 1 : ℕ) : ℝ) * h))
              (p.ρOptShiftKernel ν h i j) r) := by
          ext r
          rcases le_or_gt r 0 with hr | hr
          · rw [causalConv_of_nonpos (fun _ hτ ↦
                stableSubDensity_of_nonpos_right (by linarith) (by linarith) _ hτ) hr,
              causalConv_of_nonpos (fun _ hτ ↦
                p.ρOptShiftKernel_of_nonpos hν₀ hν₁ hh₀.le hh i j hτ) hr]
          · rw [← p.causalConv_stableSubDensity_rhoOptShiftKernel hν₀ hν₁ hh₀ hh i j]
            have hassoc2 := MeasureTheory.causalConv_assoc hr.le
              hμ1_cont.continuousOn.integrableOn_Icc hK_cont.continuousOn.integrableOn_Icc
              hμk_cont.aestronglyMeasurable
              (fun τ hτ ↦ le_csSup (isCompact_Icc.bddAbove_image hμk_cont.abs.continuousOn)
                ⟨τ, hτ, rfl⟩)
            rw [hassoc2]
            simp_rw [TauCeti.causalConv_comm_real (p.ρOptShiftKernel ν h i j)
              (stableSubDensity (2 * ν) (2 * (k : ℝ) * h))]
            have hassoc3 := MeasureTheory.causalConv_assoc hr.le
              hμ1_cont.continuousOn.integrableOn_Icc hμk_cont.continuousOn.integrableOn_Icc
              hK_cont.aestronglyMeasurable
              (fun τ hτ ↦ le_csSup (isCompact_Icc.bddAbove_image hK_cont.abs.continuousOn)
                ⟨τ, hτ, rfl⟩)
            rw [← hassoc3]
            have hk_pos' : (0 : ℝ) < 2 * (k : ℝ) * h := by
              have : (0 : ℝ) < k := by exact_mod_cast hk_pos
              positivity
            rw [causalConv_stableSubDensity_stableSubDensity hν₀ hν₁ (by positivity) hk_pos',
              show 2 * h + 2 * (k : ℝ) * h = 2 * ((k + 1 : ℕ) : ℝ) * h by push_cast; ring]
        rw [hswap]
        exact MeasureTheory.causalConv_assoc hu.1
          (continuous_stableSubDensity (2 * ν)
            (2 * ((k + 1 : ℕ) : ℝ) * h)).continuousOn.integrableOn_Icc
          hK_cont.continuousOn.integrableOn_Icc
          ((hshift_bd k j).1.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hu.2)
            le_rfl))
          (fun τ hτ ↦ hMj τ ⟨hτ.1, hτ.2.trans hu.2⟩)
      rw [Finset.sum_congr rfl fun j _ ↦ hinner j t ht]
      have hterm := fun j ↦ p.causalConv_rhoOptShift_meas_bd hν₀ hν₁ hT hh₀ hh i j
        (hshift_bd k j).1 (hshift_bd k j).2
      rw [← causalConv_sum_right ht.1
        (continuous_stableSubDensity (2 * ν) (2 * ((k + 1 : ℕ) : ℝ) * h))
        (fun j ↦ (hterm j).1) (fun j ↦ (hterm j).2) ht.2]
      rfl

private lemma dnwrIter1D_congr_ae (p : SplitParams mL mR) {ν T : ℝ}
    (_hν₀ : 0 < ν) (_hν₁ : ν < 1) (_hT : 0 < T) {w₀ w₀' : Fin (mL + mR) → ℝ → ℝ}
    (_hw₀ : ∀ j, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T)))
    (_hw₀' : ∀ j, MemLp (w₀' j) ⊤ (volume.restrict (Ioc 0 T)))
    (hae : ∀ j, w₀ j =ᵐ[volume.restrict (Ioc 0 T)] w₀' j) :
    ∀ k : ℕ, 1 ≤ k → ∀ i : Fin (mL + mR), ∀ t ∈ Ioc 0 T,
      p.dnwrIter1D ν w₀ k i t = p.dnwrIter1D ν w₀' k i t := by
  intro k hk; induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    intro i t ht; rw [dnwrIter1D_succ, dnwrStep1D_def, dnwrIter1D_succ, dnwrStep1D_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa only [dnwrIter1D_zero] using causalConv_congr_ae_Ioc ht.1.le ht.2 (hae j)
    · exact causalConv_congr_ae_Ioc ht.1.le ht.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ih hk_pos j τ hτ)

/-- Repaired 1D DNWR convergence estimate for any fractional order `0 < ν < 1`, horizon `T > 0`,
and shift `0 < h` with `∀ r, 2 * h < p.h r` (`Proof_DNWR.tex:398-475`). -/
theorem dnwr_wave_convergence_of_shift (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    {w₀ : Fin (mL + mR) → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T))) (k : ℕ) :
    let A := fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))
    let d := p.waveInfNorm ν T h
    Finset.univ.sup' p.ifaceNonempty (fun i ↦ linftyNorm T (p.dnwrIter1D ν w₀ k i)) ≤
      d ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyNorm T (w₀ j)) := by
  dsimp only; rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hpos : (0 : ℝ) < (1 - ν)⁻¹ := inv_pos.mpr (sub_pos.mpr hν₁)
    simp [one_div, Real.zero_rpow hpos.ne']
  · let w₀' : Fin (mL + mR) → ℝ → ℝ := fun j τ ↦
      if τ ∈ Ioc 0 T ∧ |w₀ j τ| ≤ linftyNorm T (w₀ j) then w₀ j τ else 0
    have hw₀'_ae : ∀ j, w₀ j =ᵐ[volume.restrict (Ioc 0 T)] w₀' j := fun j ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_abs_le_linftyNorm (hw₀ j)] with τ hτ hle
      dsimp only [w₀']; rw [ite_eq_left ⟨hτ, hle⟩]
    have hw₀'_mem : ∀ j, MemLp (w₀' j) ⊤ (volume.restrict (Ioc 0 T)) := fun j ↦
      (hw₀ j).ae_eq (hw₀'_ae j)
    have hw₀'_meas : ∀ j, AEStronglyMeasurable (w₀' j) (volume.restrict (Icc 0 T)) := fun j ↦ by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact (hw₀'_mem j).aestronglyMeasurable
    have hw₀'_bd : ∀ j, ∃ M, ∀ τ ∈ Icc 0 T, |w₀' j τ| ≤ M := fun j ↦
      ⟨linftyNorm T (w₀ j), fun τ _ ↦ by
        dsimp only [w₀']; split_ifs with hcond
        · exact hcond.2
        · simpa [abs_zero] using linftyNorm_nonneg T (w₀ j)⟩
    have hnorm_eq : ∀ j, linftyNorm T (w₀' j) = linftyNorm T (w₀ j) := fun j ↦ by
      rw [linftyNorm_def, linftyNorm_def, eLpNorm_congr_ae (hw₀'_ae j).symm]
    refine Finset.sup'_le p.ifaceNonempty _ fun i _ ↦ ?_
    have heq_k : p.dnwrIter1D ν w₀ k i =ᵐ[volume.restrict (Ioc 0 T)]
        fun t ↦ TauCeti.causalConv (stableSubDensity (2 * ν) (2 * (k : ℝ) * h))
          (p.dnwrShiftIter1D ν h w₀' k i) t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [p.dnwrIter1D_congr_ae hν₀ hν₁ hT hw₀ hw₀'_mem hw₀'_ae k hk i t ht]
      exact p.dnwrIter1D_eq_causalConv_dnwrShiftIter1D hν₀ hν₁ hT hh₀ hh hw₀'_meas hw₀'_bd
        k hk i t ⟨ht.1.le, ht.2⟩
    rw [show linftyNorm T (p.dnwrIter1D ν w₀ k i) =
        linftyNorm T (TauCeti.causalConv (stableSubDensity (2 * ν) (2 * (k : ℝ) * h))
          (p.dnwrShiftIter1D ν h w₀' k i)) by
      rw [linftyNorm_def, linftyNorm_def, eLpNorm_congr_ae heq_k]]
    have hχ := p.memLp_dnwrShiftIter1D hν₀ hν₁ hT.le hh₀.le hh hw₀'_mem k i
    have hstep1 := simpleLaplaceLemma_ii hχ
      ((integrableOn_stableSubDensity (2 * ν) (2 * (k : ℝ) * h)).mono_set Ioc_subset_Ioi_self)
    rw [causalConv_comm_fn] at hstep1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have htail := ProbabilityTheory.integral_stableSubDensity_Ioc_le_exp hν₀ hν₁
      (by positivity : 0 < 2 * (k : ℝ) * h) hT
    rw [show -(1 - ν) * (ν / T) ^ (ν / (1 - ν)) * (2 * (k : ℝ) * h) ^ (1 / (1 - ν)) =
        -(fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν)) * (k : ℝ) ^ (1 / (1 - ν))) by
      rw [fracLambda_def, Real.div_rpow hν₀.le hT.le,
        Real.div_rpow (by positivity : 0 ≤ 2 * h) (Real.rpow_nonneg hT.le _),
        ← Real.rpow_mul hT.le, show ν * (1 / (1 - ν)) = ν / (1 - ν) by ring,
        show 2 * (k : ℝ) * h = (2 * h) * (k : ℝ) by ring, Real.mul_rpow (by positivity) hk_pos.le]
      ring] at htail
    have htail' : ∫ τ in Ioc 0 T, |stableSubDensity (2 * ν) (2 * (k : ℝ) * h) τ| ≤
        Real.exp (-(fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν)) * (k : ℝ) ^ (1 / (1 - ν)))) := by
      simpa only [abs_of_nonneg (stableSubDensity_nonneg _ _ _)] using htail
    have hχ_bd := (Finset.le_sup' (fun r ↦ linftyNorm T (p.dnwrShiftIter1D ν h w₀' k r))
      (Finset.mem_univ i)).trans (p.linftyNorm_dnwrShiftIter1D_le hν₀ hν₁ hT hh₀ hh hw₀'_mem k)
    simp_rw [hnorm_eq] at hχ_bd
    calc linftyNorm T (TauCeti.causalConv (stableSubDensity (2 * ν) (2 * (k : ℝ) * h))
            (p.dnwrShiftIter1D ν h w₀' k i))
        ≤ linftyNorm T (p.dnwrShiftIter1D ν h w₀' k i) *
            ∫ τ in Ioc 0 T, |stableSubDensity (2 * ν) (2 * (k : ℝ) * h) τ| := hstep1
      _ ≤ (p.waveInfNorm ν T h ^ k *
              Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyNorm T (w₀ j))) *
            Real.exp (-(fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν)) *
              (k : ℝ) ^ (1 / (1 - ν)))) := mul_le_mul hχ_bd htail'
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
            (mul_nonneg (pow_nonneg (p.waveInfNorm_nonneg hν₀ hν₁ hT hh₀) k)
              ((linftyNorm_nonneg T (w₀ ⟨0, by have := p.hmL; omega⟩)).trans
                (Finset.le_sup' (fun j ↦ linftyNorm T (w₀ j)) (Finset.mem_univ _))))
      _ = _ := by rw [neg_mul]; ring

/-- **Repaired Theorem: Convergence of DNWR for `1/2 < ν < 1`** (`Proof_DNWR.tex:398-404`),
with canonical shift `h = (min_j h_j) / 4` (so `0 < 2 * h < min_j h_j`). -/
theorem dnwr_wave_convergence (p : SplitParams mL mR) {ν T : ℝ}
    (hν₀ : 1 / 2 < ν) (hν₁ : ν < 1) (hT : 0 < T)
    {w₀ : Fin (mL + mR) → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T))) (k : ℕ) :
    let h := (Finset.univ.inf' Finset.univ_nonempty p.h) / 4
    let A := fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))
    let d := p.waveInfNorm ν T h
    Finset.univ.sup' p.ifaceNonempty (fun i ↦ linftyNorm T (p.dnwrIter1D ν w₀ k i)) ≤
      d ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyNorm T (w₀ j)) := by
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty p.h :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ p.h_pos r
  have hh : ∀ r, 2 * ((Finset.univ.inf' Finset.univ_nonempty p.h) / 4) < p.h r := fun r ↦ by
    have hr := Finset.inf'_le p.h (Finset.mem_univ r)
    linarith
  exact p.dnwr_wave_convergence_of_shift (by linarith) hν₁ hT (by positivity) hh hw₀ k

end WaveConvergence

end SplitParams

/-- Odd-subdomain (`2m + 1` subdomains) specialization of the repaired 1D diffusion-wave DNWR
convergence theorem (`Proof_DNWR.tex:398-404`). -/
theorem sym_dnwr_wave_convergence {m : ℕ} (p : SymParams m) {ν T h : ℝ}
    (hν₀ : 1 / 2 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    {w₀ : Fin (m + m) → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T))) (k : ℕ) :
    let A := fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))
    let d := p.waveInfNorm ν T h
    Finset.univ.sup' p.ifaceNonempty (fun i ↦ linftyNorm T (p.dnwrIter1D ν w₀ k i)) ≤
      d ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyNorm T (w₀ j)) :=
  p.dnwr_wave_convergence_of_shift (by linarith) hν₁ hT hh₀ hh hw₀ k

/-- Even-subdomain (`2m` subdomains, `2 ≤ m`) specialization of the repaired 1D diffusion-wave
DNWR convergence theorem (`Proof_DNWR.tex:478-480` remark). -/
theorem even_dnwr_wave_convergence {m : ℕ} (p : EvenParams m) {ν T h : ℝ}
    (hν₀ : 1 / 2 < ν) (hν₁ : ν < 1) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    {w₀ : Fin ((m - 1) + m) → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T))) (k : ℕ) :
    let A := fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))
    let d := p.waveInfNorm ν T h
    2 ≤ m ∧
    Finset.univ.sup' p.ifaceNonempty (fun i ↦ linftyNorm T (p.dnwrIter1D ν w₀ k i)) ≤
      d ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyNorm T (w₀ j)) :=
  ⟨p.two_le, p.dnwr_wave_convergence_of_shift (by linarith) hν₁ hT hh₀ hh hw₀ k⟩

/-- Concrete heterogeneous non-vacuity witness for 1D diffusion-wave convergence on a 3-subdomain
`SymParams 1` problem (`a = ![1, 2, 3]`, `κ = ![1, 4, 9]`, `ν = 3 / 4`, `T = 1`, `h = 1 / 4`),
verifying that all hypotheses hold jointly with nontrivial initial boundary error and positive
superlinear bound. -/
theorem wave_convergence_three_subdomain_witness :
    ∃ (p : SymParams 1) (w₀ : Fin 2 → ℝ → ℝ),
      p.a = ![1, 2, 3] ∧
      p.κ = ![1, 4, 9] ∧
      (∀ r : Fin 3, 2 * (1 / 4 : ℝ) < p.h r) ∧
      0 < p.waveInfNorm (3 / 4) 1 (1 / 4) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyNorm 1 (w₀ j)) = 1 ∧
      ∀ k : ℕ,
        Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ linftyNorm 1 (p.dnwrIter1D (3 / 4) w₀ k i)) ≤
          (p.waveInfNorm (3 / 4) 1 (1 / 4)) ^ k *
            Real.exp (-(fracLambda (3 / 4) * ((2 * (1 / 4) / (1 : ℝ) ^ (3 / 4 : ℝ)) ^
              (1 / (1 - 3 / 4 : ℝ)))) * (k : ℝ) ^ (1 / (1 - 3 / 4 : ℝ))) *
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyNorm 1 (w₀ j)) := by
  let p : SymParams 1 :=
    { hmL := Nat.one_pos, hmR := Nat.one_pos, a := ![1, 2, 3], κ := ![1, 4, 9],
      ha_pos := fun j ↦ by fin_cases j <;> norm_num,
      hκ_pos := fun j ↦ by fin_cases j <;> norm_num,
      x := ![0, 1, 3, 6], hx_step := fun j ↦ by fin_cases j <;> norm_num }
  have hp_h : ∀ r : Fin 3, p.h r = 1 := fun r ↦ by
    change p.a r / Real.sqrt (p.κ r) = 1
    fin_cases r <;> dsimp only [p]
    · change (1 : ℝ) / Real.sqrt 1 = 1; norm_num
    · change (2 : ℝ) / Real.sqrt 4 = 1
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
    · change (3 : ℝ) / Real.sqrt 9 = 1
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hh : ∀ r : Fin 3, 2 * (1 / 4 : ℝ) < p.h r := fun r ↦ by rw [hp_h r]; norm_num
  let uStep : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  have hu_mem : MemLp uStep ⊤ (volume.restrict (Ioc 0 1)) :=
    memLp_top_of_bound (Measurable.aestronglyMeasurable
      (measurable_const.ite measurableSet_Ioi measurable_const)) 1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [uStep, ht.1, ↓reduceIte, Real.norm_eq_abs, abs_one, le_refl])
  let w₀ : Fin 2 → ℝ → ℝ := ![0, uStep]
  have hw₀ : ∀ j : Fin 2, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 1)) := fun j ↦ by
    fin_cases j
    · exact (MemLp.zero : MemLp (0 : ℝ → ℝ) ⊤ _)
    · exact hu_mem
  have hw₀_sup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyNorm 1 (w₀ j)) = 1 := by
    have h0 : linftyNorm 1 (w₀ 0) = 0 :=
      (linftyNorm_le_of_ae_le le_rfl (ae_of_all _ fun _ ↦ by
        simp [w₀])).antisymm (linftyNorm_nonneg _ _)
    have h1 : linftyNorm 1 uStep = 1 := by
      refine le_antisymm (linftyNorm_le_of_ae_le zero_le_one (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simp [uStep, ht.1])) ?_
      have hpos : (volume.restrict (Ioc (0 : ℝ) 1)) (Ioc 0 1) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioc, inter_self, Real.volume_Ioc, sub_zero]; simp
      by_contra hlt; push Not at hlt
      exact hpos (measure_mono_null (fun t ht ↦ by
        simpa [uStep, ht.1] using hlt) (ae_abs_le_linftyNorm hu_mem))
    have h1' : linftyNorm 1 (w₀ 1) = 1 := h1
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
      fin_cases j <;> simp [h0, h1'])
      (h1'.symm.trans_le (Finset.le_sup' (fun j ↦ linftyNorm 1 (w₀ j)) (Finset.mem_univ 1)))
  have hd_pos : 0 < p.waveInfNorm (3 / 4) 1 (1 / 4) := by
    have h00 : 0 < p.waveEntryUpper (3 / 4) 1 (1 / 4) 0 0 := by
      rw [SplitParams.waveEntryUpper_def, dite_eq_left (by decide : (0 : Fin 2).1 < 1)]
      exact p.waveEntryUpperLeft_diag_pos (by norm_num) (by norm_num) one_pos (by norm_num) 0
    exact h00.trans_le ((Finset.single_le_sum (fun j _ ↦
        p.waveEntryUpper_nonneg (by norm_num) (by norm_num) one_pos (by norm_num) 0 j)
        (Finset.mem_univ (0 : Fin 2))).trans
      (Finset.le_sup' (fun r ↦ ∑ j : Fin 2, p.waveEntryUpper (3 / 4) 1 (1 / 4) r j)
        (Finset.mem_univ (0 : Fin 2))))
  refine ⟨p, w₀, rfl, rfl, hh, hd_pos, hw₀_sup, fun k ↦ ?_⟩
  exact p.dnwr_wave_convergence_of_shift (by norm_num) (by norm_num) one_pos (by norm_num) hh hw₀ k

end Papers.arxiv_2301_12909
