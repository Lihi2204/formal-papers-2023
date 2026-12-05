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

public import Papers.arxiv_2301_12909.KernelEstimates1D
public import Papers.arxiv_2301_12909.SubdiffusionKernels

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired 1D Sub-Diffusion DNWR Convergence (`0 < ν ≤ 1 / 2`)

Formalizes the repaired sub-diffusion row measures `SplitParams.subRowMeasure`, row-sum constants
`SplitParams.subRowBound` / `SplitParams.subRowNorm` (`Proof_DNWR.tex:180-220` repair), Markov
exponential tilting on `(1 / cosh(h s^ν))^k` (`Proof_DNWR.tex:221-243`), and repaired superlinear
convergence for 1D sub-diffusion DNWR (`0 < ν ≤ 1 / 2`) across general `SplitParams`, odd
(`2m + 1`) subdomains, even (`2m`) subdomains, and a concrete heterogeneous 3-subdomain witness
(`arXiv:2301.12909v1`), under standard Lean axioms.

## Main declarations & source correspondence

* `SplitParams.subRowMeasure`, `SplitParams.subRowBound`, `SplitParams.subRowNorm`,
  `SplitParams.subRowMeasure_spec`, `SplitParams.sum_tvNorm_subRowMeasure_le`
  (`Proof_DNWR.tex:180-220` repair).
* `SplitParams.dnwrSubStep1D`, `SplitParams.dnwrSubIter1D`,
  `tvNorm_pow_coshRatioMeasure_le` (`Proof_DNWR.tex:165-178,221-235`).
* `SplitParams.dnwr_sub_convergence_of_min`, `SplitParams.dnwr_sub_convergence`,
  `sym_dnwr_sub_convergence`, `even_dnwr_sub_convergence`,
  `sub_convergence_three_subdomain_witness` (`Proof_DNWR.tex:151-159,236-244,478-480`).

## Formalization Notes

Repairs `Proof_DNWR.tex:156,192,205-208,217-218`: uses `h = min_j h_j` (`h_j = a_j / √κ_j`) rather
than `min_j a_j`, and sharp row-sum constants `2 * max 1 (h_i / h_{m+1})` (`i ≠ m, m+1`) and
`if h_i ≤ h_{m+1} then 1 else 1 + 2 * (h_i / h_{m+1})` (`i = m, m+1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2301_12909

/-! ### 1. Repaired Sub-Diffusion Row Measures and Row-Sum Constants (`Proof_DNWR.tex:180-220`) -/

section SubdiffusionMatrixBounds

namespace SplitParams

variable {mL mR : ℕ}

/-- Nonemptiness witness for the artificial interface index set `Fin (mL + mR)`. -/
lemma subIfaceNonempty (p : SplitParams mL mR) :
    (Finset.univ : Finset (Fin (mL + mR))).Nonempty :=
  ⟨⟨0, Nat.lt_add_right mR p.hmL⟩, Finset.mem_univ _⟩

/-- Left-row causal measure realization of `cosh(h s^ν) * ρHatOpt (s^ν) (ifaceL i) j`
(`Proof_DNWR.tex:166,184-196`). -/
def subRowMeasureLeft (p : SplitParams mL mR) (ν h : ℝ)
    (i : Fin mL) (j : Fin (mL + mR)) : MeasureTheory.CausalKernelMeasure :=
  let iI := ifaceL mL mR i
  if j.1 = i.1 then
    if i.1 + 1 < mL then
      (lemma_2_iMeasure ν h (p.h ⟨i.1, by omega⟩) (p.h ⟨i.1 + 1, by omega⟩)).smul
        (p.θStar iI * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩))
    else
      (coshSinhDiffMeasure ν h (p.h ⟨i.1, by omega⟩) (p.h (subMid mL mR))).neg.smul
        (p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩))
  else if i.1 = j.1 + 1 then
    (coshRatioMeasure ν h (p.h ⟨i.1, by omega⟩)).smul (p.θStar iI)
  else if _ : i.1 < j.1 ∧ j.1 + 1 < mL then
    (lemma_2_iiMeasure ν (j.1 + 2 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) h).neg.smul
      (p.θStar iI * Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩))
  else if _ : i.1 < j.1 ∧ j.1 = mL - 1 then
    (lemma_2_iiiMeasure ν (mL + 1 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) h).neg.smul
      (p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩))
  else if j.1 = mL then
    (lemma_2_ivMeasure ν (mL + 1 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) h).smul
      (p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩))
  else MeasureTheory.CausalKernelMeasure.zero

/-- Full symmetric causal measure realization of `cosh(h s^ν) * ρHatOpt (s^ν) i j`. -/
def subRowMeasure (p : SplitParams mL mR) (ν h : ℝ)
    (i j : Fin (mL + mR)) : MeasureTheory.CausalKernelMeasure :=
  if hi : i.1 < mL then p.subRowMeasureLeft ν h ⟨i.1, hi⟩ j
  else p.reflect.subRowMeasureLeft ν h
    ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩

theorem subRowMeasure_def (p : SplitParams mL mR) (ν h : ℝ) (i j : Fin (mL + mR)) :
    p.subRowMeasure ν h i j =
      if hi : i.1 < mL then p.subRowMeasureLeft ν h ⟨i.1, hi⟩ j
      else p.reflect.subRowMeasureLeft ν h
        ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ := by rfl

/-- Repaired left-row total-variation sum bound `c_i` (`Proof_DNWR.tex:204-207` repair). -/
def subRowBoundLeft (p : SplitParams mL mR) (i : Fin mL) : ℝ :=
  let iI := ifaceL mL mR i
  let pre : ℝ := if 0 < i.1 then 1 else 0
  if i.1 + 1 < mL then
    p.θStar iI * (pre +
      Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) +
      (∑ j : Fin (mL - 2 - i.1),
        2 * Real.sqrt (p.κ ⟨i.1 + j.1 + 2, by omega⟩ / p.κ ⟨i.1, by omega⟩)) +
      2 * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
        max 1 (p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR)))
  else
    p.θStar iI * (pre +
      Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
        (if p.h ⟨i.1, by omega⟩ ≤ p.h (subMid mL mR) then 1
         else 1 + 2 * (p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR))))

/-- Full symmetric repaired row-sum bound `c_i` (`Proof_DNWR.tex:204-207,216-219` repair). -/
def subRowBound (p : SplitParams mL mR) (i : Fin (mL + mR)) : ℝ :=
  if hi : i.1 < mL then p.subRowBoundLeft ⟨i.1, hi⟩
  else p.reflect.subRowBoundLeft ⟨mL + mR - 1 - i.1, by omega⟩

theorem subRowBound_def (p : SplitParams mL mR) (i : Fin (mL + mR)) :
    p.subRowBound i =
      if hi : i.1 < mL then p.subRowBoundLeft ⟨i.1, hi⟩
      else p.reflect.subRowBoundLeft ⟨mL + mR - 1 - i.1, by omega⟩ := by rfl

/-- Repaired sub-diffusion row-sum infinity norm `c := max_i c_i` (`Proof_DNWR.tex:156`). -/
def subRowNorm (p : SplitParams mL mR) : ℝ :=
  Finset.univ.sup' p.subIfaceNonempty p.subRowBound

theorem subRowNorm_def (p : SplitParams mL mR) :
    p.subRowNorm = Finset.univ.sup' p.subIfaceNonempty p.subRowBound := by rfl

private lemma subRowBoundLeft_nonneg (p : SplitParams mL mR) (i : Fin mL) :
    0 ≤ p.subRowBoundLeft i := by
  have hθ := (p.θStar_pos (ifaceL mL mR i)).le
  have hdiv : 0 ≤ p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR) :=
    div_nonneg (p.h_pos _).le (p.h_pos _).le
  have hpre : 0 ≤ if 0 < i.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  rw [subRowBoundLeft]; by_cases hi1 : i.1 + 1 < mL
  · rw [ite_eq_left hi1]
    exact mul_nonneg hθ (add_nonneg (add_nonneg (add_nonneg hpre (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ by positivity))
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (le_max_of_le_left zero_le_one)))
  · rw [ite_eq_right hi1]
    exact mul_nonneg hθ (add_nonneg hpre (mul_nonneg (Real.sqrt_nonneg _)
      (by split_ifs <;> linarith)))

theorem subRowBound_nonneg (p : SplitParams mL mR) (i : Fin (mL + mR)) :
    0 ≤ p.subRowBound i := by
  by_cases hi : i.1 < mL
  · rw [subRowBound_def, dite_eq_left hi]; exact p.subRowBoundLeft_nonneg ⟨i.1, hi⟩
  · rw [subRowBound_def, dite_eq_right hi]; exact p.reflect.subRowBoundLeft_nonneg _

theorem subRowNorm_nonneg (p : SplitParams mL mR) : 0 ≤ p.subRowNorm :=
  (p.subRowBound_nonneg ⟨0, Nat.lt_add_right mR p.hmL⟩).trans
    (Finset.le_sup' p.subRowBound (Finset.mem_univ _))

private lemma σ_ofReal_val (p : SplitParams mL mR) (r : Fin (mL + 1 + mR)) (w : ℝ) :
    p.σ r (w : ℂ) = ((Real.sinh (p.h r * w) : ℝ) : ℂ) := by
  change Complex.sinh _ = _; rw [← Complex.ofReal_mul, Complex.ofReal_sinh]

private lemma γ_ofReal_val (p : SplitParams mL mR) (r : Fin (mL + 1 + mR)) (w : ℝ) :
    p.γ r (w : ℂ) = ((Real.cosh (p.h r * w) : ℝ) : ℂ) := by
  change Complex.cosh _ = _; rw [← Complex.ofReal_mul, Complex.ofReal_cosh]

private lemma prodGamma_ofReal_val (p : SplitParams mL mR) (w : ℝ) (a m : ℕ)
    (ham : a + m ≤ mL + 1 + mR) : p.prodGamma (w : ℂ) a (a + m) =
      ((∏ k : Fin m, Real.cosh (p.h ⟨a + k.1, by omega⟩ * w) : ℝ) : ℂ) := by
  have hdef : ∀ b : ℕ, p.prodGamma (w : ℂ) a b =
      ∏ k ∈ Finset.Ico a b, if hk : k < mL + 1 + mR then p.γ ⟨k, hk⟩ (w : ℂ) else 1 :=
    fun _ ↦ rfl
  induction m with
  | zero => rw [Nat.add_zero, hdef, Finset.Ico_self, Finset.prod_empty]; simp
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by omega, hdef,
      Finset.prod_Ico_succ_top (Nat.le_add_right a m), dite_eq_left (by omega), ← hdef,
      ih (by omega), Fin.prod_univ_castSucc, Complex.ofReal_mul, p.γ_ofReal_val]; rfl

private lemma prodGamma_ofReal_left (p : SplitParams mL mR) (w : ℝ) (i : Fin mL) :
    p.prodGamma (w : ℂ) i.1 mL =
      ((∏ k : Fin (mL + 1 - i.1 - 1),
        Real.cosh (p.h ⟨i.1 + k.1, by omega⟩ * w) : ℝ) : ℂ) :=
  (congrArg (p.prodGamma (w : ℂ) i.1) (by omega : mL = i.1 + (mL - i.1))).trans
    ((p.prodGamma_ofReal_val w i.1 (mL - i.1) (by omega)).trans
      (congrArg ((↑) : ℝ → ℂ) (Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl)))

private noncomputable def ρOptRealLeft (p : SplitParams mL mR) (w : ℝ)
    (i : Fin mL) (j : Fin (mL + mR)) : ℝ :=
  let iI := ifaceL mL mR i
  if j.1 = i.1 then
    if i.1 + 1 < mL then
      p.θStar iI * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
        (1 - Real.sinh (p.h ⟨i.1, by omega⟩ * w) * Real.sinh (p.h ⟨i.1 + 1, by omega⟩ * w) /
          (Real.cosh (p.h ⟨i.1, by omega⟩ * w) * Real.cosh (p.h ⟨i.1 + 1, by omega⟩ * w)))
    else
      p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
        (1 - Real.sinh (p.h ⟨i.1, by omega⟩ * w) * Real.cosh (p.h (subMid mL mR) * w) /
          (Real.cosh (p.h ⟨i.1, by omega⟩ * w) * Real.sinh (p.h (subMid mL mR) * w)))
  else if i.1 = j.1 + 1 then p.θStar iI * (1 / Real.cosh (p.h ⟨i.1, by omega⟩ * w))
  else if i.1 < j.1 ∧ j.1 + 1 < mL then
    -(p.θStar iI * Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)) *
      (Real.sinh (p.h ⟨i.1, by omega⟩ * w) * Real.sinh (p.h ⟨j.1 + 1, by omega⟩ * w) /
        ∏ k : Fin (j.1 + 2 - i.1), Real.cosh (p.h ⟨i.1 + k.1, by omega⟩ * w))
  else if i.1 < j.1 ∧ j.1 = mL - 1 then
    -(p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)) *
      (Real.sinh (p.h ⟨i.1, by omega⟩ * w) * Real.cosh (p.h (subMid mL mR) * w) /
        ((∏ k : Fin (mL + 1 - i.1 - 1), Real.cosh (p.h ⟨i.1 + k.1, by omega⟩ * w)) *
          Real.sinh (p.h (subMid mL mR) * w)))
  else if j.1 = mL then
    p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
      (Real.sinh (p.h ⟨i.1, by omega⟩ * w) /
        ((∏ k : Fin (mL + 1 - i.1 - 1), Real.cosh (p.h ⟨i.1 + k.1, by omega⟩ * w)) *
          Real.sinh (p.h (subMid mL mR) * w)))
  else 0

private lemma ρHatOpt_left_eq_ofReal (p : SplitParams mL mR) (w : ℝ)
    (i : Fin mL) (j : Fin (mL + mR)) :
    p.ρHatOpt (w : ℂ) (ifaceL mL mR i) j = ((p.ρOptRealLeft w i j : ℝ) : ℂ) := by
  rw [p.ρHatOpt_left_apply, ρOptRealLeft]
  by_cases hji : j.1 = i.1
  · simp only [ite_eq_left hji]; split_ifs <;> simp [p.σ_ofReal_val, p.γ_ofReal_val]
  · simp only [ite_eq_right hji]; by_cases hstep : i.1 = j.1 + 1
    · simp only [ite_eq_left hstep, p.γ_ofReal_val]; push_cast; ring
    · simp only [ite_eq_right hstep]; by_cases h3 : i.1 < j.1 ∧ j.1 + 1 < mL
      · have hpg : p.prodGamma (w : ℂ) i.1 (j.1 + 2) = ((∏ k : Fin (j.1 + 2 - i.1),
            Real.cosh (p.h ⟨i.1 + k.1, by omega⟩ * w) : ℝ) : ℂ) := by
          simpa only [show i.1 + (j.1 + 2 - i.1) = j.1 + 2 by omega] using
            p.prodGamma_ofReal_val w i.1 (j.1 + 2 - i.1) (by omega)
        simp only [ite_eq_left h3, hpg, p.σ_ofReal_val]; push_cast; ring
      · simp only [ite_eq_right h3]; by_cases h4 : i.1 < j.1 ∧ j.1 = mL - 1
        · simp only [ite_eq_left h4, p.prodGamma_ofReal_left, p.σ_ofReal_val, p.γ_ofReal_val]
          push_cast; ring
        · simp only [ite_eq_right h4]; split_ifs
          · simp only [p.prodGamma_ofReal_left, p.σ_ofReal_val]; push_cast; ring
          · simp

private noncomputable def subRowEntryBoundLeft (p : SplitParams mL mR)
    (i : Fin mL) (j : Fin (mL + mR)) : ℝ :=
  let iI := ifaceL mL mR i
  if j.1 = i.1 then
    if i.1 + 1 < mL then
      p.θStar iI * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)
    else
      p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
        (if p.h ⟨i.1, by omega⟩ ≤ p.h (subMid mL mR) then
          (p.h (subMid mL mR) - p.h ⟨i.1, by omega⟩) / p.h (subMid mL mR)
         else 1 + p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR))
  else if i.1 = j.1 + 1 then p.θStar iI
  else if i.1 < j.1 ∧ j.1 + 1 < mL then
    p.θStar iI * Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) * 2
  else if i.1 < j.1 ∧ j.1 = mL - 1 then
    p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
      (1 + |p.h ⟨i.1, by omega⟩ - p.h (subMid mL mR)| / p.h (subMid mL mR))
  else if j.1 = mL then
    p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
      (p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR))
  else 0

private lemma tvNorm_smul_le_mul {c M t : ℝ} {K : MeasureTheory.CausalKernelMeasure}
    (hc : 0 ≤ c) (hK : K.tvNorm t ≤ M) : (K.smul c).tvNorm t ≤ c * M := by
  rw [MeasureTheory.CausalKernelMeasure.tvNorm_smul, abs_of_nonneg hc]; gcongr

private lemma subRowMeasureLeft_prop (p : SplitParams mL mR) {ν h : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r)
    (i : Fin mL) (j : Fin (mL + mR)) :
    IsCausalLaplaceMeasure (p.subRowMeasureLeft ν h i j)
      (fun s ↦ Real.cosh (h * s ^ ν) *
        (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) (ifaceL mL mR i) j).re) ∧
    (∀ s : ℝ, 0 < s → (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) (ifaceL mL mR i) j).im = 0) ∧
    (∀ {t : ℝ}, 0 ≤ t → (p.subRowMeasureLeft ν h i j).tvNorm t ≤ p.subRowEntryBoundLeft i j) := by
  have hi_lt : i.1 < mL := i.isLt
  have him : ∀ s : ℝ, 0 < s → (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) (ifaceL mL mR i) j).im = 0 :=
    fun s hs ↦ by rw [← Complex.ofReal_cpow hs.le ν, p.ρHatOpt_left_eq_ofReal, Complex.ofReal_im]
  have hre : ∀ s : ℝ, 0 < s →
      (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) (ifaceL mL mR i) j).re = p.ρOptRealLeft (s ^ ν) i j :=
    fun s hs ↦ by rw [← Complex.ofReal_cpow hs.le ν, p.ρHatOpt_left_eq_ofReal, Complex.ofReal_re]
  have hp_pos : ∀ r, 0 < p.h r := p.h_pos
  have hθ_nn : 0 ≤ p.θStar (ifaceL mL mR i) := (p.θStar_pos _).le
  have hsc_nn : ∀ r, 0 ≤ p.θStar (ifaceL mL mR i) *
      Real.sqrt (p.κ r / p.κ ⟨i.1, by omega⟩) := fun r ↦ mul_nonneg hθ_nn (Real.sqrt_nonneg _)
  have hboth : IsCausalLaplaceMeasure (p.subRowMeasureLeft ν h i j)
        (fun s ↦ Real.cosh (h * s ^ ν) * p.ρOptRealLeft (s ^ ν) i j) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        (p.subRowMeasureLeft ν h i j).tvNorm t ≤ p.subRowEntryBoundLeft i j) := by
    rw [subRowMeasureLeft, subRowEntryBoundLeft]; simp_rw [ρOptRealLeft]
    by_cases hji : j.1 = i.1
    · simp only [ite_eq_left hji]; by_cases hi1 : i.1 + 1 < mL
      · simp only [ite_eq_left hi1]
        have h2i := lemma_2_i hν₀ hν (hp_pos ⟨i.1, by omega⟩) (hp_pos ⟨i.1 + 1, by omega⟩)
          hh₀.le (hh ⟨i.1, by omega⟩) (hh ⟨i.1 + 1, by omega⟩)
        refine ⟨(h2i.1.smul _).congr_val fun s _ ↦ ?_,
          fun ht ↦ (tvNorm_smul_le_mul (hsc_nn _) (h2i.2 ht)).trans_eq (mul_one _)⟩
        rw [sub_mul, Real.cosh_sub]
        have hc₀ : Real.cosh (p.h ⟨i.1, by omega⟩ * s ^ ν) ≠ 0 := (Real.cosh_pos _).ne'
        have hc₁ : Real.cosh (p.h ⟨i.1 + 1, by omega⟩ * s ^ ν) ≠ 0 := (Real.cosh_pos _).ne'
        field_simp [hc₀, hc₁]
      · simp only [ite_eq_right hi1]
        have hcd := coshSinhDiffMeasure_spec hν₀ hν (hp_pos ⟨i.1, by omega⟩)
          (hp_pos (subMid mL mR)) hh₀.le (hh ⟨i.1, by omega⟩) (hh (subMid mL mR))
        refine ⟨(hcd.1.neg.smul _).congr_val fun s hs ↦ ?_,
          fun {t} ht ↦ tvNorm_smul_le_mul (hsc_nn _) (by simpa using hcd.2 ht)⟩
        rw [sub_mul, Real.sinh_sub]
        set c₀ := Real.cosh (p.h ⟨i.1, by omega⟩ * s ^ ν)
        set cm := Real.cosh (p.h (subMid mL mR) * s ^ ν)
        set sm := Real.sinh (p.h (subMid mL mR) * s ^ ν)
        have hc₀ : c₀ ≠ 0 := (Real.cosh_pos _).ne'
        have hcm : cm ≠ 0 := (Real.cosh_pos _).ne'
        have hsm : sm ≠ 0 :=
          (Real.sinh_pos_iff.mpr (mul_pos (hp_pos _) (Real.rpow_pos_of_pos hs ν))).ne'
        field_simp [hc₀, hcm, hsm]; ring
    · simp only [ite_eq_right hji]; by_cases hstep : i.1 = j.1 + 1
      · simp only [ite_eq_left hstep]
        exact ⟨((isCausalLaplaceMeasure_coshRatioMeasure hν₀ (by linarith) hh₀.le
          (hh ⟨i.1, by omega⟩)).smul _).congr_val fun _ _ ↦ by ring,
          fun {t} ht ↦ (tvNorm_smul_le_mul hθ_nn
            (coshRatioMeasure_tvNorm_le_one hν₀ hν hh₀.le (hh _) ht)).trans_eq (mul_one _)⟩
      · simp only [ite_eq_right hstep]; by_cases h3 : i.1 < j.1 ∧ j.1 + 1 < mL
        · simp only [dite_eq_left h3, ite_eq_left h3]
          have h2ii := lemma_2_ii hν₀ hν (by omega : 3 ≤ j.1 + 2 - i.1)
            (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) (fun _ ↦ hp_pos _) hh₀.le (fun _ ↦ hh _)
          have h0 : (⟨i.1 + (⟨0, by omega⟩ : Fin (j.1 + 2 - i.1)).1, by omega⟩ :
              Fin (mL + 1 + mR)) = ⟨i.1, by omega⟩ := Fin.ext rfl
          have hlast : (⟨i.1 + (⟨j.1 + 2 - i.1 - 1, by omega⟩ : Fin (j.1 + 2 - i.1)).1,
              by omega⟩ : Fin (mL + 1 + mR)) = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          exact ⟨(h2ii.1.neg.smul _).congr_val fun _ _ ↦ by rw [h0, hlast]; ring,
            fun {t} ht ↦ tvNorm_smul_le_mul (hsc_nn _) (by simpa using h2ii.2 ht)⟩
        · simp only [dite_eq_right h3, ite_eq_right h3]
          have h0 : (⟨i.1 + (⟨0, by omega⟩ : Fin (mL + 1 - i.1)).1, by omega⟩ :
              Fin (mL + 1 + mR)) = ⟨i.1, by omega⟩ := Fin.ext rfl
          have hmid : (⟨i.1 + (⟨mL + 1 - i.1 - 1, by omega⟩ : Fin (mL + 1 - i.1)).1,
              by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR :=
            Fin.ext (by change i.1 + (mL + 1 - i.1 - 1) = mL; omega)
          by_cases h4 : i.1 < j.1 ∧ j.1 = mL - 1
          · simp only [dite_eq_left h4, ite_eq_left h4]
            have h2iii := lemma_2_iii hν₀ hν (by omega : 3 ≤ mL + 1 - i.1)
              (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) (fun _ ↦ hp_pos _) hh₀.le (fun _ ↦ hh _)
            refine ⟨(h2iii.1.neg.smul _).congr_val fun _ _ ↦ by rw [h0, hmid]; ring,
              fun {t} ht ↦ tvNorm_smul_le_mul (hsc_nn _) ?_⟩
            simpa [h0, hmid] using h2iii.2 ht
          · simp only [dite_eq_right h4, ite_eq_right h4]; by_cases h5 : j.1 = mL
            · simp only [ite_eq_left h5]
              have h2iv := lemma_2_iv hν₀ hν (by omega : 2 ≤ mL + 1 - i.1)
                (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) hh₀ (fun _ ↦ hh _)
              refine ⟨(h2iv.1.smul _).congr_val fun _ _ ↦ by rw [h0, hmid]; ring,
                fun {t} ht ↦ tvNorm_smul_le_mul (hsc_nn _) ?_⟩
              have hbd := h2iv.2 ht; rwa [h0, hmid] at hbd
            · simp only [ite_eq_right h5]
              exact ⟨isCausalLaplaceMeasure_zero.congr_val fun _ _ ↦ by ring, fun _ ↦ by simp⟩
  exact ⟨hboth.1.congr_val fun s hs ↦ by rw [hre s hs], him, hboth.2⟩

/-- Laplace-transform specification for `subRowMeasure` and reality of `ρHatOpt (s^ν)`. -/
theorem subRowMeasure_spec (p : SplitParams mL mR) {ν h : ℝ} (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2)
    (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r) (i j : Fin (mL + mR)) :
    IsCausalLaplaceMeasure (p.subRowMeasure ν h i j)
      (fun s ↦ Real.cosh (h * s ^ ν) * (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) i j).re) ∧
    (∀ s : ℝ, 0 < s → (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) i j).im = 0) := by
  by_cases hi : i.1 < mL
  · rw [subRowMeasure_def, dite_eq_left hi]; simp_rw [p.ρHatOpt_apply_of_lt _ hi]
    have hprop := p.subRowMeasureLeft_prop hν₀ hν hh₀ hh ⟨i.1, hi⟩ j; exact ⟨hprop.1, hprop.2.1⟩
  · rw [subRowMeasure_def, dite_eq_right hi]
    have hi' : mL + mR - 1 - i.1 < mR := by omega
    have hcongr : ∀ s : ℝ, p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) i j =
        p.reflect.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) (ifaceL mR mL ⟨mL + mR - 1 - i.1, hi'⟩)
          ⟨mL + mR - 1 - j.1, by omega⟩ := fun s ↦
      (p.ρHatOpt_reflect_symm _ i j).trans (p.reflect.ρHatOpt_apply_of_lt _ hi' _)
    simp_rw [hcongr]
    have hprop := p.reflect.subRowMeasureLeft_prop hν₀ hν hh₀
      (fun r ↦ by rw [p.reflect_h]; exact hh _) ⟨mL + mR - 1 - i.1, hi'⟩
      ⟨mL + mR - 1 - j.1, by omega⟩
    exact ⟨hprop.1, hprop.2.1⟩

private lemma sum_ite_val_eq {n : ℕ} (k : Fin n) (c : ℝ) :
    (∑ j : Fin n, if j.1 = k.1 then c else 0) = c := by
  simp_rw [← Fin.ext_iff]
  exact (Finset.sum_ite_eq' Finset.univ k (fun _ ↦ c)).trans (ite_eq_left (Finset.mem_univ _))

private lemma ite5_eq_add {P₁ P₂ P₃ P₄ P₅ : Prop} [Decidable P₁] [Decidable P₂]
    [Decidable P₃] [Decidable P₄] [Decidable P₅] {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (h₁₂ : P₁ → ¬P₂) (h₁₃ : P₁ → ¬P₃) (h₁₄ : P₁ → ¬P₄) (h₁₅ : P₁ → ¬P₅)
    (h₂₃ : P₂ → ¬P₃) (h₂₄ : P₂ → ¬P₄) (h₂₅ : P₂ → ¬P₅)
    (h₃₄ : P₃ → ¬P₄) (h₃₅ : P₃ → ¬P₅) (h₄₅ : P₄ → ¬P₅) :
    (if P₁ then a₁ else if P₂ then a₂ else if P₃ then a₃ else if P₄ then a₄
      else if P₅ then a₅ else 0) =
    (if P₁ then a₁ else 0) + (if P₂ then a₂ else 0) + (if P₃ then a₃ else 0) +
      (if P₄ then a₄ else 0) + (if P₅ then a₅ else 0) := by
  split_ifs <;> simp_all

private lemma sum_subRowEntryBoundLeft (p : SplitParams mL mR) (i : Fin mL) :
    (∑ j : Fin (mL + mR), p.subRowEntryBoundLeft i j) = p.subRowBoundLeft i := by
  have := i.isLt; let iI := ifaceL mL mR i
  let diag : ℝ := if i.1 + 1 < mL then
      p.θStar iI * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)
    else p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
      (if p.h ⟨i.1, by omega⟩ ≤ p.h (subMid mL mR) then
        (p.h (subMid mL mR) - p.h ⟨i.1, by omega⟩) / p.h (subMid mL mR)
       else 1 + p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR))
  let penult : ℝ := p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
    (1 + |p.h ⟨i.1, by omega⟩ - p.h (subMid mL mR)| / p.h (subMid mL mR))
  let right : ℝ := p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
    (p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR))
  have hsplit : ∀ j : Fin (mL + mR), p.subRowEntryBoundLeft i j =
      (if j.1 = i.1 then diag else 0) + (if i.1 = j.1 + 1 then p.θStar iI else 0) +
      (if i.1 < j.1 ∧ j.1 + 1 < mL then
        p.θStar iI * Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) * 2 else 0) +
      (if i.1 < j.1 ∧ j.1 = mL - 1 then penult else 0) +
      (if j.1 = mL then right else 0) := fun j ↦ by
    dsimp only [subRowEntryBoundLeft]
    exact ite5_eq_add (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs2 : (∑ j : Fin (mL + mR), if i.1 = j.1 + 1 then p.θStar iI else 0) =
      if 0 < i.1 then p.θStar iI else 0 := by
    by_cases hi0 : 0 < i.1
    · rw [ite_eq_left hi0]; simp_rw [show ∀ j : Fin (mL + mR), (i.1 = j.1 + 1) ↔
        j.1 = (⟨i.1 - 1, by omega⟩ : Fin (mL + mR)).1 from fun j ↦ by dsimp; omega]
      exact sum_ite_val_eq ⟨i.1 - 1, by omega⟩ (p.θStar iI)
    · rw [ite_eq_right hi0]; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  have hs3 : (∑ j : Fin (mL + mR), if i.1 < j.1 ∧ j.1 + 1 < mL then
      p.θStar iI * Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) * 2 else 0) =
      ∑ k : Fin (mL - 2 - i.1), p.θStar iI *
        (2 * Real.sqrt (p.κ ⟨i.1 + k.1 + 2, by omega⟩ / p.κ ⟨i.1, by omega⟩)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun j hj ↦ ⟨j.1 - (i.1 + 1), by simp at hj; omega⟩) (fun k _ ↦ ⟨i.1 + k.1 + 1, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp; omega)
      (fun j hj ↦ by simp at hj; ext; dsimp; omega) (fun _ _ ↦ Fin.ext (by dsimp; omega))
      (fun j hj ↦ by
        simp at hj
        rw [show (⟨i.1 + (j.1 - (i.1 + 1)) + 2, by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨j.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; ring)
  have hs4 : (∑ j : Fin (mL + mR), if i.1 < j.1 ∧ j.1 = mL - 1 then penult else 0) =
      if i.1 + 1 < mL then penult else 0 := by
    by_cases hi1 : i.1 + 1 < mL
    · rw [ite_eq_left hi1]; simp_rw [show ∀ j : Fin (mL + mR), (i.1 < j.1 ∧ j.1 = mL - 1) ↔
        j.1 = (⟨mL - 1, by have := p.hmR; omega⟩ : Fin (mL + mR)).1 from fun j ↦ by dsimp; omega]
      exact sum_ite_val_eq ⟨mL - 1, by have := p.hmR; omega⟩ penult
    · rw [ite_eq_right hi1]; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  rw [sum_ite_val_eq ⟨i.1, by omega⟩ diag, hs2, hs3, hs4,
    sum_ite_val_eq (⟨mL, by have := p.hmR; omega⟩ : Fin (mL + mR)) right, subRowBoundLeft]
  have hb_pos : 0 < p.h (subMid mL mR) := p.h_pos (subMid mL mR)
  have hpre : p.θStar iI * (if 0 < i.1 then (1 : ℝ) else 0) =
      if 0 < i.1 then p.θStar iI else 0 := by split_ifs <;> ring
  by_cases hi1 : i.1 + 1 < mL
  · dsimp only [diag]; simp_rw [ite_eq_left hi1]
    rw [← Finset.mul_sum, mul_add, mul_add, mul_add, hpre]
    have hmax : 1 + |p.h ⟨i.1, by omega⟩ - p.h (subMid mL mR)| / p.h (subMid mL mR) +
        p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR) =
        2 * max 1 (p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR)) := by
      rcases le_or_gt (p.h ⟨i.1, by omega⟩) (p.h (subMid mL mR)) with hle | hlt
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left ((div_le_one hb_pos).mpr hle)]
        field_simp [hb_pos.ne']; ring
      · rw [abs_of_pos (sub_pos.mpr hlt), max_eq_right ((one_le_div hb_pos).mpr hlt.le)]
        field_simp [hb_pos.ne']; ring
    linear_combination (p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)) * hmax
  · dsimp only [diag]; simp_rw [ite_eq_right hi1]; rw [mul_add, hpre]
    rw [Finset.sum_eq_zero fun k _ ↦ absurd k.isLt (by omega)]
    have hcomb : (if p.h ⟨i.1, by omega⟩ ≤ p.h (subMid mL mR) then
          (p.h (subMid mL mR) - p.h ⟨i.1, by omega⟩) / p.h (subMid mL mR)
         else 1 + p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR)) +
        p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR) =
        if p.h ⟨i.1, by omega⟩ ≤ p.h (subMid mL mR) then 1
        else 1 + 2 * (p.h ⟨i.1, by omega⟩ / p.h (subMid mL mR)) := by
      split_ifs <;> [field_simp [hb_pos.ne']; skip] <;> ring
    linear_combination
      (p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)) * hcomb

/-- Repaired row-sum total-variation estimate `∑ j, (subRowMeasure p ν h i j).tvNorm T ≤
p.subRowBound i ≤ p.subRowNorm` (`Proof_DNWR.tex:180-220` repair). -/
theorem sum_tvNorm_subRowMeasure_le (p : SplitParams mL mR) {ν h T : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r)
    (hT : 0 ≤ T) (i : Fin (mL + mR)) :
    (∑ j : Fin (mL + mR), (p.subRowMeasure ν h i j).tvNorm T) ≤ p.subRowBound i ∧
    p.subRowBound i ≤ p.subRowNorm := by
  refine ⟨?_, Finset.le_sup' p.subRowBound (Finset.mem_univ i)⟩
  by_cases hi : i.1 < mL
  · rw [subRowBound_def, dite_eq_left hi]
    exact (Finset.sum_le_sum fun j _ ↦ by
      rw [subRowMeasure_def, dite_eq_left hi]
      exact (p.subRowMeasureLeft_prop hν₀ hν hh₀ hh ⟨i.1, hi⟩ j).2.2 hT).trans_eq
      (p.sum_subRowEntryBoundLeft ⟨i.1, hi⟩)
  · rw [subRowBound_def, dite_eq_right hi]
    let e : Fin (mL + mR) ≃ Fin (mR + mL) :=
      ⟨fun j ↦ ⟨mL + mR - 1 - j.1, by omega⟩, fun k ↦ ⟨mL + mR - 1 - k.1, by omega⟩,
       fun j ↦ Fin.ext (by dsimp; omega), fun k ↦ Fin.ext (by dsimp; omega)⟩
    simp_rw [subRowMeasure_def, dite_eq_right hi]
    have hcomp : (∑ j : Fin (mL + mR),
        (p.reflect.subRowMeasureLeft ν h ⟨mL + mR - 1 - i.1, by omega⟩
          ⟨mL + mR - 1 - j.1, by omega⟩).tvNorm T) =
        ∑ k : Fin (mR + mL),
          (p.reflect.subRowMeasureLeft ν h ⟨mL + mR - 1 - i.1, by omega⟩ k).tvNorm T :=
      e.sum_comp (fun k ↦
        (p.reflect.subRowMeasureLeft ν h ⟨mL + mR - 1 - i.1, by omega⟩ k).tvNorm T)
    rw [hcomp]
    exact (Finset.sum_le_sum fun k _ ↦ (p.reflect.subRowMeasureLeft_prop hν₀ hν hh₀
      (fun r ↦ by rw [p.reflect_h]; exact hh _) ⟨mL + mR - 1 - i.1, by omega⟩ k).2.2 hT).trans_eq
      (p.reflect.sum_subRowEntryBoundLeft ⟨mL + mR - 1 - i.1, by omega⟩)


end SplitParams

end SubdiffusionMatrixBounds

/-! ### 2. Factored Sub-Diffusion Iterates, Chernoff Bound, and Repaired Convergence -/

section SubdiffusionConvergence

private lemma causalConv_sum_right_sub {k : ℕ} {f : ℝ → ℝ} {g : Fin k → ℝ → ℝ} {T t : ℝ}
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

private lemma conv_finset_sum {k : ℕ} (K : MeasureTheory.CausalKernelMeasure)
    (hK : Continuous K.density) {g : Fin k → ℝ → ℝ} {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hg : ∀ j, AEStronglyMeasurable (g j) (volume.restrict (Icc 0 T)))
    (hg_bd : ∀ j, ∃ M, ∀ τ ∈ Icc 0 T, |g j τ| ≤ M) :
    K.conv (fun τ ↦ ∑ j : Fin k, g j τ) t = ∑ j : Fin k, K.conv (g j) t := by
  rw [K.conv_def, Finset.mul_sum, causalConv_sum_right_sub ht hK hg hg_bd htT,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (K.conv_def (g j) t).symm

private lemma causalKernelMeasure_conv_meas_bd (K : MeasureTheory.CausalKernelMeasure)
    (hK : Continuous K.density) {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hg_bd : ∃ M, ∀ τ ∈ Icc 0 T, |g τ| ≤ M) :
    AEStronglyMeasurable (K.conv g) (volume.restrict (Icc 0 T)) ∧
    ∃ M, ∀ τ ∈ Icc 0 T, |K.conv g τ| ≤ M := by
  obtain ⟨Mg, hMg⟩ := hg_bd
  have hMg_nn : 0 ≤ Mg := (abs_nonneg _).trans (hMg 0 ⟨le_rfl, hT.le⟩)
  have hg_Icc : IntegrableOn g (Icc 0 T) volume :=
    (integrableOn_const (C := Mg) (hs := measure_Icc_lt_top.ne)).mono' hg_meas
      (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ by
        simpa [Real.norm_eq_abs] using hMg τ hτ)
  have hK_Icc : IntegrableOn K.density (Icc 0 T) volume := hK.continuousOn.integrableOn_Icc
  have hmeas_cc : AEStronglyMeasurable (TauCeti.causalConv K.density g)
      (volume.restrict (Icc 0 T)) :=
    (MeasureTheory.integrableOn_causalConv hK_Icc hg_Icc).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (K.conv g) (volume.restrict (Icc 0 T)) := by
    rw [show K.conv g = (fun τ ↦ K.atom * g τ) + TauCeti.causalConv K.density g from
      funext (K.conv_def g)]
    exact (hg_meas.const_smul K.atom).add hmeas_cc
  refine ⟨hmeas, K.tvNorm T * Mg, fun t ht ↦ ?_⟩
  have htv_le : K.tvNorm t ≤ K.tvNorm T := by
    rw [K.tvNorm_def, K.tvNorm_def, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le hT.le]
    exact add_le_add le_rfl (setIntegral_mono_set (hK_Icc.mono_set Ioc_subset_Icc_self).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _) (Ioc_subset_Ioc_right ht.2).eventuallySubset)
  exact (K.abs_conv_le ht.1 (hK_Icc.mono_set (Icc_subset_Icc_right ht.2))
    fun τ hτ ↦ hMg τ ⟨hτ.1, hτ.2.trans ht.2⟩).trans (mul_le_mul_of_nonneg_right htv_le hMg_nn)

private lemma causalConv_congr_ae_Ioc_sub {K w₁ w₂ : ℝ → ℝ} {T t : ℝ} (ht₀ : 0 ≤ t) (htT : t ≤ T)
    (hw : w₁ =ᵐ[volume.restrict (Ioc 0 T)] w₂) :
    TauCeti.causalConv K w₁ t = TauCeti.causalConv K w₂ t := by
  rw [TauCeti.causalConv_def, TauCeti.causalConv_def]
  refine intervalIntegral.integral_congr_ae ?_
  rw [MeasureTheory.ae_iff]
  have hsub : {u | ¬(u ∈ uIoc 0 t → K (t - u) • w₁ u = K (t - u) • w₂ u)} ⊆
      {u | ¬(w₁ u = w₂ u)} ∩ Ioc 0 T := by
    intro u hu
    simp only [mem_ofPred_eq, not_forall, uIoc_of_le ht₀] at hu
    exact ⟨fun heq ↦ hu.2 (by simp [heq]), ⟨hu.1.1, hu.1.2.trans htT⟩⟩
  have hzero : volume ({u | ¬(w₁ u = w₂ u)} ∩ Ioc 0 T) = 0 := by
    rwa [← Measure.restrict_apply' measurableSet_Ioc, ← ae_iff]
  exact measure_mono_null hsub hzero

private lemma inv_cosh_le_two_mul_exp_neg (x : ℝ) :
    1 / Real.cosh x ≤ 2 * Real.exp (-x) := by
  refine (div_le_iff₀ (Real.cosh_pos x)).mpr ?_
  rw [Real.cosh_eq]
  have hexp_mul : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsq : 0 ≤ Real.exp (-x) * Real.exp (-x) := mul_self_nonneg _
  linarith

private lemma sub_chernoff_exponent_eq {ν L T : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hL : 0 < L) (hT : 0 < T) :
    let β := 1 / (1 - ν)
    let u := (ν * L / T) ^ β
    u * T - L * u ^ ν = -(fracLambda ν * (L / T ^ ν) ^ β) := by
  intro β u
  have h1ν_pos : 0 < 1 - ν := sub_pos.mpr hν₁
  have h1ν_ne : 1 - ν ≠ 0 := h1ν_pos.ne'
  have hq_pos : 0 < ν * L / T := by positivity
  have hLT_pos : 0 < L / T := div_pos hL hT
  have hβ_split : β = 1 + ν / (1 - ν) := by dsimp [β]; field_simp [h1ν_ne]; ring
  have huν : u ^ ν = (ν * L / T) ^ (ν / (1 - ν)) := by
    dsimp [u, β]
    rw [← Real.rpow_mul hq_pos.le, show 1 / (1 - ν) * ν = ν / (1 - ν) by ring]
  have huT : u * T = ν * L * (ν * L / T) ^ (ν / (1 - ν)) := by
    calc u * T = (ν * L / T) ^ (1 + ν / (1 - ν)) * T := by dsimp [u]; rw [← hβ_split]
      _ = ((ν * L / T) ^ (1 : ℝ) * (ν * L / T) ^ (ν / (1 - ν))) * T := by
          rw [Real.rpow_add hq_pos]
      _ = (ν * L / T * T) * (ν * L / T) ^ (ν / (1 - ν)) := by rw [Real.rpow_one]; ring
      _ = ν * L * (ν * L / T) ^ (ν / (1 - ν)) := by rw [div_mul_cancel₀ _ hT.ne']
  have hq_rpow : (ν * L / T) ^ (ν / (1 - ν)) =
      ν ^ (ν / (1 - ν)) * (L ^ (ν / (1 - ν)) / T ^ (ν / (1 - ν))) := by
    rw [show ν * L / T = ν * (L / T) by ring, Real.mul_rpow hν₀.le hLT_pos.le,
      Real.div_rpow hL.le hT.le]
  have hL_comb : L * (L ^ (ν / (1 - ν)) / T ^ (ν / (1 - ν))) = (L / T ^ ν) ^ β := by
    have hnum : L * L ^ (ν / (1 - ν)) = L ^ β := by
      calc L * L ^ (ν / (1 - ν)) = L ^ (1 : ℝ) * L ^ (ν / (1 - ν)) := by rw [Real.rpow_one]
        _ = L ^ (1 + ν / (1 - ν)) := (Real.rpow_add hL _ _).symm
        _ = L ^ β := by rw [← hβ_split]
    have hden : T ^ (ν / (1 - ν)) = (T ^ ν) ^ β := by
      rw [← Real.rpow_mul hT.le, show ν * β = ν / (1 - ν) by dsimp [β]; ring]
    rw [← mul_div_assoc, hnum, hden, ← Real.div_rpow hL.le (Real.rpow_nonneg hT.le ν)]
  rw [huT, huν, show ν * L * (ν * L / T) ^ (ν / (1 - ν)) - L * (ν * L / T) ^ (ν / (1 - ν)) =
    -((1 - ν) * (L * (ν * L / T) ^ (ν / (1 - ν)))) by ring, hq_rpow,
    show L * (ν ^ (ν / (1 - ν)) * (L ^ (ν / (1 - ν)) / T ^ (ν / (1 - ν)))) =
      ν ^ (ν / (1 - ν)) * (L * (L ^ (ν / (1 - ν)) / T ^ (ν / (1 - ν)))) by ring,
    hL_comb, fracLambda_def]
  ring

/-- Markov exponential-tilting bound on the $k$-fold causal convolution power of
`coshRatioMeasure ν 0 h` (`Proof_DNWR.tex:221-235`): for `0 < ν ≤ 1 / 2`, `0 < h`, `0 < T`, and
`1 ≤ k`, `(coshRatioMeasure ν 0 h)^k` has total variation on `(0, T]` bounded by
`2^k * exp (-Λ(ν) * (h / T^ν)^(1 / (1 - ν)) * k^(1 / (1 - ν)))`. -/
theorem tvNorm_pow_coshRatioMeasure_le {ν h T : ℝ} (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2)
    (hh₀ : 0 < h) (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    (causalKernelMeasure_pow (coshRatioMeasure ν 0 h) k).tvNorm T ≤
      (2 : ℝ) ^ k * Real.exp (-(fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))) *
        (k : ℝ) ^ (1 / (1 - ν))) := by
  have hν₁ : ν < 1 := by linarith
  let Q := coshRatioMeasure ν 0 h
  have hQ_lap : IsCausalLaplaceMeasure Q (fun s ↦ 1 / Real.cosh (h * s ^ ν)) :=
    (isCausalLaplaceMeasure_coshRatioMeasure hν₀ hν₁ le_rfl hh₀.le).congr_val fun s _ ↦ by
      simp [Real.cosh_zero]
  have hQ_atom : Q.atom = 0 := by
    dsimp [Q]; rw [coshRatioMeasure_def, ite_eq_left hh₀]; rfl
  have hQ_nn : ∀ τ, 0 ≤ Q.density τ := (coshRatioMeasure_nonneg hν₀ hν le_rfl).2
  have hpow_nn : ∀ n : ℕ, 0 ≤ (causalKernelMeasure_pow Q n).atom ∧
      ∀ τ, 0 ≤ (causalKernelMeasure_pow Q n).density τ := by
    intro n; induction n with
    | zero => rw [causalKernelMeasure_pow_zero]; exact ⟨zero_le_one, fun _ ↦ le_rfl⟩
    | succ n ih =>
      rw [causalKernelMeasure_pow_succ]
      refine ⟨mul_nonneg ih.1 (le_of_eq hQ_atom.symm), fun τ ↦ ?_⟩
      rw [MeasureTheory.CausalKernelMeasure.density_mul]
      have hcc_nn : 0 ≤ TauCeti.causalConv (causalKernelMeasure_pow Q n).density Q.density τ := by
        rcases le_or_gt τ 0 with hτ | hτ
        · rw [causalConv_of_nonpos hQ_lap.zero_of_nonpos hτ]
        · rw [TauCeti.causalConv_def]
          exact intervalIntegral.integral_nonneg hτ.le fun u _ ↦
            mul_nonneg (ih.2 (τ - u)) (hQ_nn u)
      exact add_nonneg (add_nonneg (mul_nonneg ih.1 (hQ_nn τ))
        (mul_nonneg (le_of_eq hQ_atom.symm) (ih.2 τ))) hcc_nn
  let Qk := causalKernelMeasure_pow Q k
  have hQk_lap : IsCausalLaplaceMeasure Qk (fun s ↦ (1 / Real.cosh (h * s ^ ν)) ^ k) :=
    hQ_lap.pow k
  have hQk_atom : Qk.atom = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    dsimp [Qk]
    rw [causalKernelMeasure_pow_succ, MeasureTheory.CausalKernelMeasure.atom_mul, hQ_atom,
      mul_zero]
  have hQk_nn : ∀ τ, 0 ≤ Qk.density τ := (hpow_nn k).2
  have hmarkov : ∀ u > 0, Qk.tvNorm T ≤
      (2 : ℝ) ^ k * Real.exp (u * T - ((k : ℝ) * h) * u ^ ν) := fun u hu ↦ by
    have htv_eq : Qk.tvNorm T = ∫ τ in Ioc 0 T, Qk.density τ := by
      rw [Qk.tvNorm_def, hQk_atom, abs_zero, zero_add, intervalIntegral.integral_of_le hT.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ abs_of_nonneg (hQk_nn τ)
    have hpt : ∀ τ ∈ Ioc 0 T,
        Qk.density τ ≤ Real.exp (u * T) * (Real.exp (-(u * τ)) * Qk.density τ) := fun τ hτ ↦ by
      have hexp_ge : 1 ≤ Real.exp (u * T) * Real.exp (-(u * τ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [hτ.2, hu])
      calc Qk.density τ = 1 * Qk.density τ := (one_mul _).symm
        _ ≤ (Real.exp (u * T) * Real.exp (-(u * τ))) * Qk.density τ :=
            mul_le_mul_of_nonneg_right hexp_ge (hQk_nn τ)
        _ = Real.exp (u * T) * (Real.exp (-(u * τ)) * Qk.density τ) := by ring
    have hint_Ioi := hQk_lap.laplace_int u hu
    have hint_Ioc : IntegrableOn (fun τ ↦ Real.exp (-(u * τ)) * Qk.density τ) (Ioc 0 T) volume :=
      hint_Ioi.mono_set Ioc_subset_Ioi_self
    have hstep1 : Qk.tvNorm T ≤
        Real.exp (u * T) * ∫ τ in Ioc 0 T, Real.exp (-(u * τ)) * Qk.density τ := by
      rw [htv_eq, ← integral_const_mul]
      exact setIntegral_mono_on (hQk_lap.integrableOn_Ioc T)
        (hint_Ioc.const_mul (Real.exp (u * T))) measurableSet_Ioc hpt
    have hstep2 : (∫ τ in Ioc 0 T, Real.exp (-(u * τ)) * Qk.density τ) ≤ Qk.laplace u := by
      rw [Qk.laplace_def, hQk_atom, zero_add]
      exact setIntegral_mono_set hint_Ioi
        (ae_of_all _ fun τ ↦ mul_nonneg (Real.exp_pos _).le (hQk_nn τ))
        Ioc_subset_Ioi_self.eventuallySubset
    have hcosh_pow : (1 / Real.cosh (h * u ^ ν)) ^ k ≤
        (2 : ℝ) ^ k * Real.exp (-(((k : ℝ) * h) * u ^ ν)) := by
      calc (1 / Real.cosh (h * u ^ ν)) ^ k
          ≤ (2 * Real.exp (-(h * u ^ ν))) ^ k :=
            pow_le_pow_left₀ (by positivity) (inv_cosh_le_two_mul_exp_neg _) k
        _ = (2 : ℝ) ^ k * (Real.exp (-(h * u ^ ν))) ^ k := mul_pow _ _ _
        _ = (2 : ℝ) ^ k * Real.exp (-(((k : ℝ) * h) * u ^ ν)) := by
            rw [← Real.exp_nat_mul]; congr 2; ring
    calc Qk.tvNorm T
        ≤ Real.exp (u * T) * Qk.laplace u :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le)
      _ = Real.exp (u * T) * (1 / Real.cosh (h * u ^ ν)) ^ k := by
          rw [hQk_lap.laplace_eq u hu]
      _ ≤ Real.exp (u * T) * ((2 : ℝ) ^ k * Real.exp (-(((k : ℝ) * h) * u ^ ν))) :=
          mul_le_mul_of_nonneg_left hcosh_pow (Real.exp_pos _).le
      _ = (2 : ℝ) ^ k * Real.exp (u * T - ((k : ℝ) * h) * u ^ ν) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hL_pos : 0 < (k : ℝ) * h := mul_pos hk_pos hh₀
  let u₀ := (ν * ((k : ℝ) * h) / T) ^ (1 / (1 - ν))
  have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos (by positivity) _
  have hopt := hmarkov u₀ hu₀_pos
  have hexp_eq := sub_chernoff_exponent_eq hν₀ hν₁ hL_pos hT
  dsimp only at hexp_eq
  have hsplit_k : (((k : ℝ) * h) / T ^ ν) ^ (1 / (1 - ν)) =
      (h / T ^ ν) ^ (1 / (1 - ν)) * (k : ℝ) ^ (1 / (1 - ν)) := by
    rw [show (k : ℝ) * h / T ^ ν = (h / T ^ ν) * (k : ℝ) by ring,
      Real.mul_rpow (by positivity) hk_pos.le]
  rw [hexp_eq, hsplit_k, show -(fracLambda ν * ((h / T ^ ν) ^ (1 / (1 - ν)) *
      (k : ℝ) ^ (1 / (1 - ν)))) = -(fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))) *
      (k : ℝ) ^ (1 / (1 - ν)) by ring] at hopt
  exact hopt

namespace SplitParams

variable {mL mR : ℕ}

/-- One step of the `cosh(h s^ν)`-rescaled 1D sub-diffusion DNWR operator via `subRowMeasure`
(`Proof_DNWR.tex:166`). -/
def dnwrSubStep1D (p : SplitParams mL mR) (ν h : ℝ)
    (vPrev : Fin (mL + mR) → ℝ → ℝ) (i : Fin (mL + mR)) (t : ℝ) : ℝ :=
  ∑ j : Fin (mL + mR), (p.subRowMeasure ν h i j).conv (vPrev j) t

theorem dnwrSubStep1D_def (p : SplitParams mL mR) (ν h : ℝ)
    (vPrev : Fin (mL + mR) → ℝ → ℝ) (i : Fin (mL + mR)) (t : ℝ) :
    p.dnwrSubStep1D ν h vPrev i t =
      ∑ j : Fin (mL + mR), (p.subRowMeasure ν h i j).conv (vPrev j) t := by rfl

/-- Rescaled sub-diffusion interface error sequence `v^{(k)}` (`Proof_DNWR.tex:165-178`). -/
def dnwrSubIter1D (p : SplitParams mL mR) (ν h : ℝ)
    (v₀ : Fin (mL + mR) → ℝ → ℝ) : ℕ → Fin (mL + mR) → ℝ → ℝ
  | 0 => v₀
  | k + 1 => p.dnwrSubStep1D ν h (p.dnwrSubIter1D ν h v₀ k)

@[simp]
theorem dnwrSubIter1D_zero (p : SplitParams mL mR) (ν h : ℝ)
    (v₀ : Fin (mL + mR) → ℝ → ℝ) : p.dnwrSubIter1D ν h v₀ 0 = v₀ := by rfl

@[simp]
theorem dnwrSubIter1D_succ (p : SplitParams mL mR) (ν h : ℝ)
    (v₀ : Fin (mL + mR) → ℝ → ℝ) (k : ℕ) :
    p.dnwrSubIter1D ν h v₀ (k + 1) = p.dnwrSubStep1D ν h (p.dnwrSubIter1D ν h v₀ k) := by rfl

theorem memLp_dnwrSubStep1D (p : SplitParams mL mR) {ν h T : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r) (hT : 0 ≤ T)
    {vPrev : Fin (mL + mR) → ℝ → ℝ}
    (hvPrev : ∀ j, MemLp (vPrev j) ⊤ (volume.restrict (Ioc 0 T))) (i : Fin (mL + mR)) :
    MemLp (p.dnwrSubStep1D ν h vPrev i) ⊤ (volume.restrict (Ioc 0 T)) := by
  have hsum : ∀ S : Finset (Fin (mL + mR)),
      MemLp (fun t ↦ ∑ j ∈ S, (p.subRowMeasure ν h i j).conv (vPrev j) t)
        ⊤ (volume.restrict (Ioc 0 T)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact MemLp.zero
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((linftyNorm_causalKernelMeasure_conv_le (p.subRowMeasure ν h i a)
        (p.subRowMeasure_spec hν₀ hν hh₀ hh i a).1.cont hT (hvPrev a)).1).add ih
  rw [show p.dnwrSubStep1D ν h vPrev i =
      fun t ↦ ∑ j : Fin (mL + mR), (p.subRowMeasure ν h i j).conv (vPrev j) t from
      funext (p.dnwrSubStep1D_def ν h vPrev i)]
  exact hsum Finset.univ

theorem memLp_dnwrSubIter1D (p : SplitParams mL mR) {ν h T : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r) (hT : 0 ≤ T)
    {v₀ : Fin (mL + mR) → ℝ → ℝ}
    (hv₀ : ∀ j, MemLp (v₀ j) ⊤ (volume.restrict (Ioc 0 T))) :
    ∀ k i, MemLp (p.dnwrSubIter1D ν h v₀ k i) ⊤ (volume.restrict (Ioc 0 T)) := by
  intro k; induction k with
  | zero => exact hv₀
  | succ k ih =>
    intro i; rw [dnwrSubIter1D_succ]; exact p.memLp_dnwrSubStep1D hν₀ hν hh₀ hh hT ih i

private lemma linftyNorm_dnwrSubStep1D_le (p : SplitParams mL mR) {ν h T : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r) (hT : 0 ≤ T)
    {vPrev : Fin (mL + mR) → ℝ → ℝ}
    (hvPrev : ∀ j, MemLp (vPrev j) ⊤ (volume.restrict (Ioc 0 T))) (i : Fin (mL + mR)) :
    linftyNorm T (p.dnwrSubStep1D ν h vPrev i) ≤
      p.subRowNorm *
        Finset.univ.sup' p.subIfaceNonempty (fun j ↦ linftyNorm T (vPrev j)) := by
  have hM : 0 ≤ Finset.univ.sup' p.subIfaceNonempty (fun j ↦ linftyNorm T (vPrev j)) :=
    (linftyNorm_nonneg T (vPrev ⟨0, Nat.lt_add_right mR p.hmL⟩)).trans
      (Finset.le_sup' (fun j ↦ linftyNorm T (vPrev j)) (Finset.mem_univ _))
  have hterm : ∀ j : Fin (mL + mR),
      MemLp ((p.subRowMeasure ν h i j).conv (vPrev j)) ⊤ (volume.restrict (Ioc 0 T)) ∧
      linftyNorm T ((p.subRowMeasure ν h i j).conv (vPrev j)) ≤
        (p.subRowMeasure ν h i j).tvNorm T *
          Finset.univ.sup' p.subIfaceNonempty (fun r ↦ linftyNorm T (vPrev r)) := fun j ↦ by
    have hc := linftyNorm_causalKernelMeasure_conv_le (p.subRowMeasure ν h i j)
      (p.subRowMeasure_spec hν₀ hν hh₀ hh i j).1.cont hT (hvPrev j)
    exact ⟨hc.1, hc.2.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun r ↦ linftyNorm T (vPrev r)) (Finset.mem_univ j))
      ((p.subRowMeasure ν h i j).tvNorm_nonneg hT))⟩
  have hsum_le : ∀ S : Finset (Fin (mL + mR)),
      linftyNorm T (fun t ↦ ∑ j ∈ S, (p.subRowMeasure ν h i j).conv (vPrev j) t) ≤
        (∑ j ∈ S, (p.subRowMeasure ν h i j).tvNorm T) *
          Finset.univ.sup' p.subIfaceNonempty (fun r ↦ linftyNorm T (vPrev r)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_mul]
      exact linftyNorm_le_of_ae_le le_rfl (ae_of_all _ fun _ ↦ by simp)
    | insert a S ha ih =>
      have hmem_S : MemLp (fun t ↦ ∑ j ∈ S, (p.subRowMeasure ν h i j).conv (vPrev j) t)
          ⊤ (volume.restrict (Ioc 0 T)) := by
        clear ih; induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact MemLp.zero
        | insert b S' hb ih' =>
          simp_rw [Finset.sum_insert hb]
          exact (hterm b).1.add (ih' fun hx ↦ ha (Finset.mem_insert_of_mem hx))
      have hadd := linftyNorm_add_le (hterm a).1 hmem_S
      simp only [Finset.sum_insert ha]
      have hfn : (fun t ↦ (p.subRowMeasure ν h i a).conv (vPrev a) t +
            ∑ j ∈ S, (p.subRowMeasure ν h i j).conv (vPrev j) t) =
          ((p.subRowMeasure ν h i a).conv (vPrev a) +
            fun t ↦ ∑ j ∈ S, (p.subRowMeasure ν h i j).conv (vPrev j) t) := rfl
      rw [hfn]
      calc linftyNorm T ((p.subRowMeasure ν h i a).conv (vPrev a) +
              fun t ↦ ∑ j ∈ S, (p.subRowMeasure ν h i j).conv (vPrev j) t)
          ≤ linftyNorm T ((p.subRowMeasure ν h i a).conv (vPrev a)) +
              linftyNorm T (fun t ↦ ∑ j ∈ S,
                (p.subRowMeasure ν h i j).conv (vPrev j) t) := hadd
        _ ≤ (p.subRowMeasure ν h i a).tvNorm T *
                Finset.univ.sup' p.subIfaceNonempty (fun r ↦ linftyNorm T (vPrev r)) +
              (∑ j ∈ S, (p.subRowMeasure ν h i j).tvNorm T) *
                Finset.univ.sup' p.subIfaceNonempty (fun r ↦ linftyNorm T (vPrev r)) :=
            add_le_add (hterm a).2 ih
        _ = ((p.subRowMeasure ν h i a).tvNorm T +
              ∑ j ∈ S, (p.subRowMeasure ν h i j).tvNorm T) *
                Finset.univ.sup' p.subIfaceNonempty (fun r ↦ linftyNorm T (vPrev r)) := by ring
  rw [show p.dnwrSubStep1D ν h vPrev i =
      fun t ↦ ∑ j : Fin (mL + mR), (p.subRowMeasure ν h i j).conv (vPrev j) t from
      funext (p.dnwrSubStep1D_def ν h vPrev i)]
  have hrow := p.sum_tvNorm_subRowMeasure_le hν₀ hν hh₀ hh hT i
  exact (hsum_le Finset.univ).trans (mul_le_mul_of_nonneg_right (hrow.1.trans hrow.2) hM)

private lemma linftyNorm_dnwrSubIter1D_le (p : SplitParams mL mR) {ν h T : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r) (hT : 0 ≤ T)
    {v₀ : Fin (mL + mR) → ℝ → ℝ}
    (hv₀ : ∀ j, MemLp (v₀ j) ⊤ (volume.restrict (Ioc 0 T))) (k : ℕ) :
    Finset.univ.sup' p.subIfaceNonempty (fun i ↦ linftyNorm T (p.dnwrSubIter1D ν h v₀ k i)) ≤
      p.subRowNorm ^ k *
        Finset.univ.sup' p.subIfaceNonempty (fun j ↦ linftyNorm T (v₀ j)) := by
  induction k with
  | zero => simp [dnwrSubIter1D_zero]
  | succ k ih =>
    refine Finset.sup'_le p.subIfaceNonempty _ fun i _ ↦ ?_
    rw [dnwrSubIter1D_succ]
    calc linftyNorm T (p.dnwrSubStep1D ν h (p.dnwrSubIter1D ν h v₀ k) i)
        ≤ p.subRowNorm * Finset.univ.sup' p.subIfaceNonempty
            (fun j ↦ linftyNorm T (p.dnwrSubIter1D ν h v₀ k j)) :=
          p.linftyNorm_dnwrSubStep1D_le hν₀ hν hh₀ hh hT
            (p.memLp_dnwrSubIter1D hν₀ hν hh₀ hh hT hv₀ k) i
      _ ≤ p.subRowNorm * (p.subRowNorm ^ k *
            Finset.univ.sup' p.subIfaceNonempty (fun j ↦ linftyNorm T (v₀ j))) :=
          mul_le_mul_of_nonneg_left ih p.subRowNorm_nonneg
      _ = p.subRowNorm ^ (k + 1) *
            Finset.univ.sup' p.subIfaceNonempty (fun j ↦ linftyNorm T (v₀ j)) := by
          rw [pow_succ']; ring

private lemma coshRatioMeasure_mul_subRowMeasure_eq (p : SplitParams mL mR) {ν h : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r)
    (i j : Fin (mL + mR)) :
    (coshRatioMeasure ν 0 h).mul (p.subRowMeasure ν h i j) =
      MeasureTheory.CausalKernelMeasure.ofDensity (p.ρOptKernel ν i j) := by
  have hν₁ : ν < 1 := by linarith
  have hQ : IsCausalLaplaceMeasure (coshRatioMeasure ν 0 h)
      (fun s ↦ 1 / Real.cosh (h * s ^ ν)) :=
    (isCausalLaplaceMeasure_coshRatioMeasure hν₀ hν₁ le_rfl hh₀.le).congr_val fun s _ ↦ by
      simp [Real.cosh_zero]
  have hS := p.subRowMeasure_spec hν₀ hν hh₀ hh i j
  have hQS : IsCausalLaplaceMeasure ((coshRatioMeasure ν 0 h).mul (p.subRowMeasure ν h i j))
      (fun s ↦ (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) i j).re) :=
    (hQ.mul hS.1).congr_val fun s _ ↦ by
      have hc : Real.cosh (h * s ^ ν) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp [hc]
  have hR : IsCausalLaplaceMeasure
      (MeasureTheory.CausalKernelMeasure.ofDensity (p.ρOptKernel ν i j))
      (fun s ↦ (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) i j).re) :=
    ⟨p.continuous_ρOptKernel hν₀ hν₁ i j,
      fun τ hτ ↦ p.ρOptKernel_of_nonpos hν₀ hν₁ i j hτ,
      fun s hs ↦ p.integrableOn_exp_neg_mul_ρOptKernel hν₀ hν₁ i j hs,
      fun s hs ↦ by
        rw [MeasureTheory.CausalKernelMeasure.laplace_ofDensity]
        have hcongr : (∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * p.ρOptKernel ν i j τ) =
            realLaplace (p.ρOptKernel ν i j) s := by
          rw [realLaplace_def]
          exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by rw [neg_mul]
        rw [hcongr]
        simpa using congrArg Complex.re (p.ofReal_realLaplace_ρOptKernel hν₀ hν₁ i j hs)⟩
  have hatom : ((coshRatioMeasure ν 0 h).mul (p.subRowMeasure ν h i j)).atom =
      (MeasureTheory.CausalKernelMeasure.ofDensity (p.ρOptKernel ν i j)).atom := by
    rw [MeasureTheory.CausalKernelMeasure.atom_mul, coshRatioMeasure_def, ite_eq_left hh₀]
    simp
  ext t
  · exact hatom
  · rcases le_or_gt t 0 with ht | ht
    · rw [hQS.zero_of_nonpos t ht, hR.zero_of_nonpos t ht]
    · refine eq_of_laplace_eq_of_continuousOn hQS.cont.continuousOn hR.cont.continuousOn
        (hQS.laplace_int 1 one_pos) (hR.laplace_int 1 one_pos) (fun s hs ↦ ?_) ht
      have hlapL := hQS.laplace_eq s (lt_of_lt_of_le one_pos hs)
      have hlapR := hR.laplace_eq s (lt_of_lt_of_le one_pos hs)
      rw [MeasureTheory.CausalKernelMeasure.laplace_def] at hlapL hlapR
      linarith [hatom, hlapL, hlapR]

private lemma dnwrIter1D_eq_conv_dnwrSubIter1D (p : SplitParams mL mR) {ν h T : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r) (hT : 0 < T)
    {w₀ : Fin (mL + mR) → ℝ → ℝ}
    (hw₀_meas : ∀ j, AEStronglyMeasurable (w₀ j) (volume.restrict (Icc 0 T)))
    (hw₀_bd : ∀ j, ∃ M, ∀ τ ∈ Icc 0 T, |w₀ j τ| ≤ M) :
    ∀ k : ℕ, ∀ i : Fin (mL + mR), ∀ t ∈ Icc 0 T,
      p.dnwrIter1D ν w₀ k i t =
        (causalKernelMeasure_pow (coshRatioMeasure ν 0 h) k).conv
          (p.dnwrSubIter1D ν h w₀ k i) t := by
  have hν₁ : ν < 1 := by linarith
  let Q := coshRatioMeasure ν 0 h
  have hQ : IsCausalLaplaceMeasure Q (fun s ↦ 1 / Real.cosh (h * s ^ ν)) :=
    (isCausalLaplaceMeasure_coshRatioMeasure hν₀ hν₁ le_rfl hh₀.le).congr_val fun s _ ↦ by
      simp [Real.cosh_zero]
  have hsub_bd : ∀ k : ℕ, ∀ j : Fin (mL + mR),
      AEStronglyMeasurable (p.dnwrSubIter1D ν h w₀ k j) (volume.restrict (Icc 0 T)) ∧
      ∃ M, ∀ τ ∈ Icc 0 T, |p.dnwrSubIter1D ν h w₀ k j τ| ≤ M := fun k ↦ by
    induction k with
    | zero => exact fun j ↦ ⟨hw₀_meas j, hw₀_bd j⟩
    | succ k ih =>
      intro j
      have hterm := fun r ↦ causalKernelMeasure_conv_meas_bd (p.subRowMeasure ν h j r)
        (p.subRowMeasure_spec hν₀ hν hh₀ hh j r).1.cont hT (ih r).1 (ih r).2
      have hmeas_sum : AEStronglyMeasurable (p.dnwrSubIter1D ν h w₀ (k + 1) j)
          (volume.restrict (Icc 0 T)) := by
        have hfn : p.dnwrSubIter1D ν h w₀ (k + 1) j =
            ∑ r : Fin (mL + mR), (p.subRowMeasure ν h j r).conv (p.dnwrSubIter1D ν h w₀ k r) := by
          ext t; simp [dnwrSubStep1D_def]
        rw [hfn]; exact Finset.aestronglyMeasurable_sum _ fun r _ ↦ (hterm r).1
      choose M hM using fun r ↦ (hterm r).2
      refine ⟨hmeas_sum, ∑ r, M r, fun t ht ↦ ?_⟩
      rw [dnwrSubIter1D_succ, dnwrSubStep1D_def]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ hM r t ht)
  intro k
  induction k with
  | zero => intro i t _; simp [dnwrIter1D_zero, dnwrSubIter1D_zero]
  | succ k ih =>
    intro i t ht
    rw [dnwrIter1D_succ, dnwrStep1D_def, dnwrSubIter1D_succ]
    have hQk := hQ.pow k
    have hQk1 := hQ.pow (k + 1)
    have hterm_meas_bd := fun j ↦ causalKernelMeasure_conv_meas_bd (p.subRowMeasure ν h i j)
      (p.subRowMeasure_spec hν₀ hν hh₀ hh i j).1.cont hT (hsub_bd k j).1 (hsub_bd k j).2
    have hsum_conv := conv_finset_sum (causalKernelMeasure_pow Q (k + 1)) hQk1.cont ht.1 ht.2
      (fun j ↦ (hterm_meas_bd j).1) (fun j ↦ (hterm_meas_bd j).2)
    change (∑ j : Fin (mL + mR), TauCeti.causalConv (p.ρOptKernel ν i j)
        (p.dnwrIter1D ν w₀ k j) t) =
      (causalKernelMeasure_pow Q (k + 1)).conv
        (fun τ ↦ ∑ j : Fin (mL + mR),
          (p.subRowMeasure ν h i j).conv (p.dnwrSubIter1D ν h w₀ k j) τ) t
    rw [hsum_conv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hS := (p.subRowMeasure_spec hν₀ hν hh₀ hh i j).1
    have hcongr_ih : TauCeti.causalConv (p.ρOptKernel ν i j) (p.dnwrIter1D ν w₀ k j) t =
        TauCeti.causalConv (p.ρOptKernel ν i j)
          ((causalKernelMeasure_pow Q k).conv (p.dnwrSubIter1D ν h w₀ k j)) t := by
      rw [TauCeti.causalConv_def, TauCeti.causalConv_def]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [ih j s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hcongr_ih, ← MeasureTheory.CausalKernelMeasure.conv_ofDensity,
      ← p.coshRatioMeasure_mul_subRowMeasure_eq hν₀ hν hh₀ hh i j]
    obtain ⟨Mj, hMj⟩ := (hsub_bd k j).2
    have hv_meas_t : AEStronglyMeasurable (p.dnwrSubIter1D ν h w₀ k j)
        (volume.restrict (Icc 0 t)) :=
      (hsub_bd k j).1.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
    have hv_bd_t : ∀ τ ∈ Icc 0 t, |p.dnwrSubIter1D ν h w₀ k j τ| ≤ Mj :=
      fun τ hτ ↦ hMj τ ⟨hτ.1, hτ.2.trans ht.2⟩
    have hmul_eq : (Q.mul (p.subRowMeasure ν h i j)).mul (causalKernelMeasure_pow Q k) =
        (causalKernelMeasure_pow Q (k + 1)).mul (p.subRowMeasure ν h i j) := by
      calc (Q.mul (p.subRowMeasure ν h i j)).mul (causalKernelMeasure_pow Q k)
          = Q.mul ((p.subRowMeasure ν h i j).mul (causalKernelMeasure_pow Q k)) :=
            CausalKernelMeasure.mul_assoc_of_causal hQ hS hQk
        _ = Q.mul ((causalKernelMeasure_pow Q k).mul (p.subRowMeasure ν h i j)) := by
            rw [MeasureTheory.CausalKernelMeasure.mul_comm (p.subRowMeasure ν h i j)]
        _ = (Q.mul (causalKernelMeasure_pow Q k)).mul (p.subRowMeasure ν h i j) :=
            (CausalKernelMeasure.mul_assoc_of_causal hQ hQk hS).symm
        _ = (causalKernelMeasure_pow Q (k + 1)).mul (p.subRowMeasure ν h i j) := by
            rw [MeasureTheory.CausalKernelMeasure.mul_comm Q (causalKernelMeasure_pow Q k),
              ← causalKernelMeasure_pow_succ]
    rw [← MeasureTheory.CausalKernelMeasure.conv_mul (Q.mul (p.subRowMeasure ν h i j))
      (causalKernelMeasure_pow Q k) ht.1 ((hQ.mul hS).integrableOn_Icc t)
      (hQk.integrableOn_Icc t) hv_meas_t hv_bd_t,
      hmul_eq,
      MeasureTheory.CausalKernelMeasure.conv_mul (causalKernelMeasure_pow Q (k + 1))
        (p.subRowMeasure ν h i j) ht.1 (hQk1.integrableOn_Icc t)
        (hS.integrableOn_Icc t) hv_meas_t hv_bd_t]

private lemma dnwrIter1D_congr_ae_sub (p : SplitParams mL mR) (ν : ℝ) {T : ℝ}
    {w₀ w₀' : Fin (mL + mR) → ℝ → ℝ}
    (hae : ∀ j, w₀ j =ᵐ[volume.restrict (Ioc 0 T)] w₀' j) :
    ∀ k : ℕ, 1 ≤ k → ∀ i : Fin (mL + mR), ∀ t ∈ Ioc 0 T,
      p.dnwrIter1D ν w₀ k i t = p.dnwrIter1D ν w₀' k i t := by
  intro k hk; induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    intro i t ht
    rw [dnwrIter1D_succ, dnwrStep1D_def, dnwrIter1D_succ, dnwrStep1D_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa only [dnwrIter1D_zero] using causalConv_congr_ae_Ioc_sub ht.1.le ht.2 (hae j)
    · have ih_ae : p.dnwrIter1D ν w₀ k j =ᵐ[volume.restrict (Ioc 0 T)] p.dnwrIter1D ν w₀' k j :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ih hk_pos j τ hτ
      exact causalConv_congr_ae_Ioc_sub ht.1.le ht.2 ih_ae

/-- **Repaired 1D sub-diffusion DNWR convergence** (`Proof_DNWR.tex:151-159,236-244` repair) for
`0 < ν ≤ 1 / 2`, horizon `T > 0`, and any `0 < h` with `∀ r, h ≤ p.h r`. -/
theorem dnwr_sub_convergence_of_min (p : SplitParams mL mR) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r)
    {w₀ : Fin (mL + mR) → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T))) (k : ℕ) :
    let A := fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))
    let c := p.subRowNorm
    Finset.univ.sup' p.subIfaceNonempty (fun i ↦ linftyNorm T (p.dnwrIter1D ν w₀ k i)) ≤
      (2 * c) ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.subIfaceNonempty (fun j ↦ linftyNorm T (w₀ j)) := by
  have hν₁ : ν < 1 := by linarith
  dsimp only
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hpos : (0 : ℝ) < (1 - ν)⁻¹ := inv_pos.mpr (sub_pos.mpr hν₁)
    simp only [Nat.cast_zero, one_div, Real.zero_rpow hpos.ne', mul_zero, Real.exp_zero,
      pow_zero, one_mul, dnwrIter1D_zero]
    exact le_rfl
  · let w₀' : Fin (mL + mR) → ℝ → ℝ := fun j τ ↦
      if τ ∈ Ioc 0 T ∧ |w₀ j τ| ≤ linftyNorm T (w₀ j) then w₀ j τ else 0
    have hw₀'_ae : ∀ j, w₀ j =ᵐ[volume.restrict (Ioc 0 T)] w₀' j := fun j ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_abs_le_linftyNorm (hw₀ j)] with τ hτ hle
      dsimp only [w₀']
      rw [ite_eq_left ⟨hτ, hle⟩]
    have hw₀'_mem : ∀ j, MemLp (w₀' j) ⊤ (volume.restrict (Ioc 0 T)) := fun j ↦
      (hw₀ j).ae_eq (hw₀'_ae j)
    have hw₀'_meas : ∀ j, AEStronglyMeasurable (w₀' j) (volume.restrict (Icc 0 T)) := fun j ↦ by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (hw₀'_mem j).aestronglyMeasurable
    have hw₀'_bd : ∀ j, ∃ M, ∀ τ ∈ Icc 0 T, |w₀' j τ| ≤ M := fun j ↦
      ⟨linftyNorm T (w₀ j), fun τ _ ↦ by
        dsimp only [w₀']
        split_ifs with hcond
        · exact hcond.2
        · simpa [abs_zero] using linftyNorm_nonneg T (w₀ j)⟩
    have hnorm_eq : ∀ j, linftyNorm T (w₀' j) = linftyNorm T (w₀ j) := fun j ↦ by
      rw [linftyNorm_def, linftyNorm_def, eLpNorm_congr_ae (hw₀'_ae j).symm]
    let Qk := causalKernelMeasure_pow (coshRatioMeasure ν 0 h) k
    have hQk_cont : Continuous Qk.density :=
      ((isCausalLaplaceMeasure_coshRatioMeasure hν₀ hν₁ le_rfl hh₀.le).pow k).cont
    refine Finset.sup'_le p.subIfaceNonempty _ fun i _ ↦ ?_
    have heq_k : p.dnwrIter1D ν w₀ k i =ᵐ[volume.restrict (Ioc 0 T)]
        Qk.conv (p.dnwrSubIter1D ν h w₀' k i) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [p.dnwrIter1D_congr_ae_sub ν hw₀'_ae k hk i t ht]
      exact p.dnwrIter1D_eq_conv_dnwrSubIter1D hν₀ hν hh₀ hh hT hw₀'_meas hw₀'_bd k i t
        ⟨ht.1.le, ht.2⟩
    have hnorm_k : linftyNorm T (p.dnwrIter1D ν w₀ k i) =
        linftyNorm T (Qk.conv (p.dnwrSubIter1D ν h w₀' k i)) := by
      rw [linftyNorm_def, linftyNorm_def, eLpNorm_congr_ae heq_k]
    rw [hnorm_k]
    have hv_mem := p.memLp_dnwrSubIter1D hν₀ hν hh₀ hh hT.le hw₀'_mem k i
    have hconv_bd := (linftyNorm_causalKernelMeasure_conv_le Qk hQk_cont hT.le hv_mem).2
    have hQk_bd := tvNorm_pow_coshRatioMeasure_le hν₀ hν hh₀ hT hk
    have hv_bd := (Finset.le_sup' (fun r ↦ linftyNorm T (p.dnwrSubIter1D ν h w₀' k r))
      (Finset.mem_univ i)).trans (p.linftyNorm_dnwrSubIter1D_le hν₀ hν hh₀ hh hT.le hw₀'_mem k)
    simp_rw [hnorm_eq] at hv_bd
    calc linftyNorm T (Qk.conv (p.dnwrSubIter1D ν h w₀' k i))
        ≤ Qk.tvNorm T * linftyNorm T (p.dnwrSubIter1D ν h w₀' k i) := hconv_bd
      _ ≤ ((2 : ℝ) ^ k * Real.exp (-(fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))) *
              (k : ℝ) ^ (1 / (1 - ν)))) *
            (p.subRowNorm ^ k *
              Finset.univ.sup' p.subIfaceNonempty (fun j ↦ linftyNorm T (w₀ j))) :=
          mul_le_mul hQk_bd hv_bd (linftyNorm_nonneg T _) (by positivity)
      _ = (2 * p.subRowNorm) ^ k *
            Real.exp (-(fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))) *
              (k : ℝ) ^ (1 / (1 - ν))) *
            Finset.univ.sup' p.subIfaceNonempty (fun j ↦ linftyNorm T (w₀ j)) := by
          rw [mul_pow]; ring

/-- **Repaired Theorem: Convergence of DNWR for `0 < ν ≤ 1 / 2`** (`Proof_DNWR.tex:151-159`
repair), with canonical minimum scaled width `h = min_j h_j` (`h_j = a_j / √κ_j`). -/
theorem dnwr_sub_convergence (p : SplitParams mL mR) {ν T : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hT : 0 < T)
    {w₀ : Fin (mL + mR) → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T))) (k : ℕ) :
    let h := Finset.univ.inf' Finset.univ_nonempty p.h
    let A := fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))
    let c := p.subRowNorm
    Finset.univ.sup' p.subIfaceNonempty (fun i ↦ linftyNorm T (p.dnwrIter1D ν w₀ k i)) ≤
      (2 * c) ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.subIfaceNonempty (fun j ↦ linftyNorm T (w₀ j)) := by
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty p.h :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ p.h_pos r
  exact p.dnwr_sub_convergence_of_min hν₀ hν hT hmin_pos
    (fun r ↦ Finset.inf'_le p.h (Finset.mem_univ r)) hw₀ k

end SplitParams

/-- Odd-subdomain (`2m + 1` subdomains) specialization of the repaired 1D sub-diffusion DNWR
convergence theorem (`Proof_DNWR.tex:151-159` repair). -/
theorem sym_dnwr_sub_convergence {m : ℕ} (p : SymParams m) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r)
    {w₀ : Fin (m + m) → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T))) (k : ℕ) :
    let A := fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))
    let c := p.subRowNorm
    Finset.univ.sup' p.subIfaceNonempty (fun i ↦ linftyNorm T (p.dnwrIter1D ν w₀ k i)) ≤
      (2 * c) ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.subIfaceNonempty (fun j ↦ linftyNorm T (w₀ j)) :=
  p.dnwr_sub_convergence_of_min hν₀ hν hT hh₀ hh hw₀ k

/-- Even-subdomain (`2m` subdomains, `2 ≤ m`) specialization of the repaired 1D sub-diffusion DNWR
convergence theorem (`Proof_DNWR.tex:478-480` remark). -/
theorem even_dnwr_sub_convergence {m : ℕ} (p : EvenParams m) {ν T h : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / 2) (hT : 0 < T) (hh₀ : 0 < h) (hh : ∀ r, h ≤ p.h r)
    {w₀ : Fin ((m - 1) + m) → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T))) (k : ℕ) :
    let A := fracLambda ν * (h / T ^ ν) ^ (1 / (1 - ν))
    let c := p.subRowNorm
    2 ≤ m ∧
    Finset.univ.sup' p.subIfaceNonempty (fun i ↦ linftyNorm T (p.dnwrIter1D ν w₀ k i)) ≤
      (2 * c) ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.subIfaceNonempty (fun j ↦ linftyNorm T (w₀ j)) :=
  ⟨p.two_le, p.dnwr_sub_convergence_of_min hν₀ hν hT hh₀ hh hw₀ k⟩

/-- Concrete heterogeneous non-vacuity witness for 1D sub-diffusion convergence on a 3-subdomain
`SymParams 1` problem (`a = ![1, 2, 3]`, `κ = ![1, 4, 9]`, `ν = 1 / 4`, `T = 1`, `h = 1`),
exhibiting `p.subRowNorm = 2 / 3` (`2 * c = 4 / 3 > 1`) with nontrivial initial interface error and
superlinear decay `exp (-A * k^(4 / 3))`. -/
theorem sub_convergence_three_subdomain_witness :
    ∃ (p : SymParams 1) (w₀ : Fin 2 → ℝ → ℝ),
      p.a = ![1, 2, 3] ∧
      p.κ = ![1, 4, 9] ∧
      (∀ r : Fin 3, p.h r = 1) ∧
      0 < p.subRowNorm ∧
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyNorm 1 (w₀ j)) = 1 ∧
      ∀ k : ℕ,
        Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ linftyNorm 1 (p.dnwrIter1D (1 / 4) w₀ k i)) ≤
          (2 * p.subRowNorm) ^ k *
            Real.exp (-(fracLambda (1 / 4) * ((1 / (1 : ℝ) ^ (1 / 4 : ℝ)) ^
              (1 / (1 - 1 / 4 : ℝ)))) * (k : ℝ) ^ (1 / (1 - 1 / 4 : ℝ))) *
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
        simp only [w₀, Matrix.cons_val_zero, Pi.zero_apply, abs_zero, le_rfl])).antisymm
        (linftyNorm_nonneg _ _)
    have h1 : linftyNorm 1 (w₀ 1) = 1 := by
      have hle : linftyNorm 1 uStep ≤ 1 := linftyNorm_le_of_ae_le zero_le_one (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simp only [uStep, ht.1, ↓reduceIte, abs_one, le_refl])
      have hge : 1 ≤ linftyNorm 1 uStep := by
        have hpos : (volume.restrict (Ioc (0 : ℝ) 1)) (Ioc 0 1) ≠ 0 := by
          rw [Measure.restrict_apply measurableSet_Ioc, inter_self, Real.volume_Ioc, sub_zero]
          simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, zero_lt_one]
        by_contra hlt; push Not at hlt
        exact hpos (measure_mono_null (fun t ht ↦ by
          simpa only [mem_compl_iff, mem_ofPred_eq, not_le, uStep, ht.1, ↓reduceIte, abs_one]
            using hlt) (ae_abs_le_linftyNorm hu_mem))
      exact le_antisymm hle hge
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
      fin_cases j
      · exact h0.le.trans zero_le_one
      · exact h1.le)
      (h1.symm.trans_le
        (Finset.le_sup' (fun j ↦ linftyNorm 1 (w₀ j)) (Finset.mem_univ (1 : Fin 2))))
  have hc_pos : 0 < p.subRowNorm := by
    have h0_pos : 0 < p.subRowBound 0 := by
      have h0_eq : (⟨(0 : Fin 2).1, (by decide : (0 : Fin 2).1 < 1)⟩ : Fin 1) = 0 := rfl
      rw [SplitParams.subRowBound_def, dite_eq_left (by decide : (0 : Fin 2).1 < 1), h0_eq,
        SplitParams.subRowBoundLeft, ite_eq_right (by decide : ¬((0 : Fin 1).1 + 1 < 1))]
      have hθ : 0 < p.θStar (SplitParams.ifaceL 1 1 0) := p.θStar_pos _
      have hsq : 0 < Real.sqrt (p.κ (SplitParams.subMid 1 1) / p.κ 0) :=
        Real.sqrt_pos.mpr (div_pos (p.hκ_pos _) (p.hκ_pos _))
      have hbr : 0 < (if 0 < (0 : Fin 1).1 then (1 : ℝ) else 0) +
          Real.sqrt (p.κ (SplitParams.subMid 1 1) / p.κ 0) *
            (if p.h 0 ≤ p.h (SplitParams.subMid 1 1) then 1
              else 1 + 2 * (p.h 0 / p.h (SplitParams.subMid 1 1))) := by
        have hdiv : 0 ≤ p.h 0 / p.h (SplitParams.subMid 1 1) :=
          div_nonneg (p.h_pos _).le (p.h_pos _).le
        have hif : (1 : ℝ) ≤ if p.h 0 ≤ p.h (SplitParams.subMid 1 1) then 1
            else 1 + 2 * (p.h 0 / p.h (SplitParams.subMid 1 1)) := by split_ifs <;> linarith
        have hpre : 0 ≤ if 0 < (0 : Fin 1).1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        nlinarith
      exact mul_pos hθ hbr
    exact h0_pos.trans_le (Finset.le_sup' p.subRowBound (Finset.mem_univ (0 : Fin 2)))
  refine ⟨p, w₀, rfl, rfl, hp_h, hc_pos, hw₀_sup, fun k ↦ ?_⟩
  have hres := p.dnwr_sub_convergence_of_min (ν := 1 / 4) (T := 1) (h := 1)
    (by norm_num) (by norm_num) one_pos one_pos (fun r ↦ (hp_h r).ge) hw₀ k
  dsimp only at hres
  exact hres

end SubdiffusionConvergence

end Papers.arxiv_2301_12909

end
