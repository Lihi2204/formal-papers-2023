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
public import Papers.arxiv_2301_12909.TransferMatrix

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Domain 1D DNWR Operator `SplitParams.ρOptKernel` and `SplitParams.dnwrIter1D`

Constructs the exponentially shifted optimal 1D DNWR transfer kernel `ρOptShiftKernel`,
the unshifted transfer kernel `ρOptKernel`, and the time-domain 1D DNWR interface error iterates
`dnwrStep1D` and `dnwrIter1D` on `SplitParams` from Sana and Mandal (`arXiv:2301.12909v1`), proving
$L^\infty(0, T)$ invariance and Laplace-domain equivalence with `SplitParams.wHatNext`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2301_12909

/-! ### Time-Domain 1D DNWR Operator `SplitParams.ρOptKernel` and `SplitParams.dnwrIter1D` -/

namespace SplitParams

section TimeDomain1D

variable {mL mR : ℕ}

private lemma σ_ofReal (p : SplitParams mL mR) (r : Fin (mL + 1 + mR)) (w : ℝ) :
    p.σ r (w : ℂ) = ((Real.sinh (p.h r * w) : ℝ) : ℂ) := by
  change Complex.sinh _ = _; rw [← Complex.ofReal_mul, Complex.ofReal_sinh]

private lemma γ_ofReal (p : SplitParams mL mR) (r : Fin (mL + 1 + mR)) (w : ℝ) :
    p.γ r (w : ℂ) = ((Real.cosh (p.h r * w) : ℝ) : ℂ) := by
  change Complex.cosh _ = _; rw [← Complex.ofReal_mul, Complex.ofReal_cosh]

private lemma prodGamma_ofReal_eq (p : SplitParams mL mR) (w : ℝ) (a m : ℕ)
    (ham : a + m ≤ mL + 1 + mR) :
    p.prodGamma (w : ℂ) a (a + m) =
      ((∏ k : Fin m, Real.cosh (p.h ⟨a + k.1, by omega⟩ * w) : ℝ) : ℂ) := by
  have hdef : ∀ b : ℕ, p.prodGamma (w : ℂ) a b =
      ∏ k ∈ Finset.Ico a b, if hk : k < mL + 1 + mR then p.γ ⟨k, hk⟩ (w : ℂ) else 1 :=
    fun _ ↦ rfl
  induction m with
  | zero => rw [Nat.add_zero, hdef, Finset.Ico_self, Finset.prod_empty]; simp
  | succ m ih =>
    have hlt : a + m < mL + 1 + mR := by omega
    rw [show a + (m + 1) = (a + m) + 1 by omega, hdef,
      Finset.prod_Ico_succ_top (Nat.le_add_right a m), dite_eq_left hlt, ← hdef,
      ih (by omega), Fin.prod_univ_castSucc, Complex.ofReal_mul, p.γ_ofReal]
    rfl

private noncomputable def ρOptLeftRowShiftKernel (p : SplitParams mL mR) (ν l : ℝ)
    (i : Fin mL) (j : Fin (mL + mR)) (t : ℝ) : ℝ :=
  let iI := ifaceL mL mR i
  if j.1 = i.1 then
    if i.1 + 1 < mL then
      p.θStar iI * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
        lemma_1_iKernel ν l (p.h ⟨i.1, by omega⟩) (p.h ⟨i.1 + 1, by omega⟩) t
    else
      p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
        lemma_1_i_sinhKernel ν l (p.h ⟨i.1, by omega⟩) (p.h (subMid mL mR)) t
  else if i.1 = j.1 + 1 then
    p.θStar iI * lemma_1_iiKernel ν l (p.h ⟨i.1, by omega⟩) t
  else if _ : i.1 < j.1 ∧ j.1 + 1 < mL then
    -(p.θStar iI * Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)) *
      lemma_1_iiiKernel ν (j.1 + 2 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l t
  else if _ : i.1 < j.1 ∧ j.1 = mL - 1 then
    -(p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)) *
      lemma_1_ivKernel ν (mL + 1 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l t
  else if j.1 = mL then
    p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
      lemma_1_vKernel ν (mL + 1 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l t
  else 0

/-- Exponentially shifted optimal 1D DNWR transfer kernel inverting
`s ↦ exp (2 l s^ν) * p.ρHatOpt (s^ν) i j` for `0 ≤ l` and `∀ r, 2 * l < p.h r`. -/
noncomputable def ρOptShiftKernel (p : SplitParams mL mR) (ν l : ℝ)
    (i j : Fin (mL + mR)) (t : ℝ) : ℝ :=
  if hi : i.1 < mL then ρOptLeftRowShiftKernel p ν l ⟨i.1, hi⟩ j t
  else ρOptLeftRowShiftKernel p.reflect ν l
    ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ t

/-- Explicit left-row entries of `ρOptShiftKernel` in terms of `lemma_1` kernels. -/
theorem ρOptShiftKernel_left_apply (p : SplitParams mL mR) (ν l : ℝ)
    (i : Fin mL) (j : Fin (mL + mR)) (t : ℝ) :
    p.ρOptShiftKernel ν l (ifaceL mL mR i) j t =
      let iI := ifaceL mL mR i
      if j.1 = i.1 then
        if i.1 + 1 < mL then
          p.θStar iI * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
            lemma_1_iKernel ν l (p.h ⟨i.1, by omega⟩) (p.h ⟨i.1 + 1, by omega⟩) t
        else
          p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
            lemma_1_i_sinhKernel ν l (p.h ⟨i.1, by omega⟩) (p.h (subMid mL mR)) t
      else if i.1 = j.1 + 1 then
        p.θStar iI * lemma_1_iiKernel ν l (p.h ⟨i.1, by omega⟩) t
      else if _ : i.1 < j.1 ∧ j.1 + 1 < mL then
        -(p.θStar iI * Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)) *
          lemma_1_iiiKernel ν (j.1 + 2 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l t
      else if _ : i.1 < j.1 ∧ j.1 = mL - 1 then
        -(p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)) *
          lemma_1_ivKernel ν (mL + 1 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l t
      else if j.1 = mL then
        p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
          lemma_1_vKernel ν (mL + 1 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l t
      else 0 := by
  have hi : (ifaceL mL mR i).1 < mL := i.isLt
  rw [ρOptShiftKernel, dite_eq_left hi,
    show (⟨(ifaceL mL mR i).1, hi⟩ : Fin mL) = i from Fin.ext rfl, ρOptLeftRowShiftKernel]

/-- Spatial reflection symmetry of `ρOptShiftKernel`. -/
theorem ρOptShiftKernel_reflect_symm (p : SplitParams mL mR) (ν l : ℝ)
    (i j : Fin (mL + mR)) :
    p.ρOptShiftKernel ν l i j =
      p.reflect.ρOptShiftKernel ν l
        ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ := by
  ext t; by_cases hi : i.1 < mL
  · have hi' : ¬(mL + mR - 1 - i.1 < mR) := by omega
    rw [ρOptShiftKernel, dite_eq_left hi, ρOptShiftKernel, dite_eq_right hi', p.reflect_reflect]
    congr 1; · ext; dsimp; omega
    · ext; dsimp; omega
  · have hi' : mL + mR - 1 - i.1 < mR := by omega
    rw [ρOptShiftKernel, dite_eq_right hi, ρOptShiftKernel, dite_eq_left hi']

private lemma real_cosh_sub_div_eq (a b w : ℝ) :
    Real.cosh ((a - b) * w) / (Real.cosh (a * w) * Real.cosh (b * w)) =
      1 - Real.sinh (a * w) * Real.sinh (b * w) / (Real.cosh (a * w) * Real.cosh (b * w)) := by
  have hc₀ : Real.cosh (a * w) ≠ 0 := (Real.cosh_pos _).ne'
  have hc₁ : Real.cosh (b * w) ≠ 0 := (Real.cosh_pos _).ne'
  rw [sub_mul, Real.cosh_sub]
  field_simp [hc₀, hc₁]

private lemma real_sinh_sub_div_eq {a b w : ℝ} (hbw : 0 < b * w) :
    Real.sinh ((b - a) * w) / (Real.cosh (a * w) * Real.sinh (b * w)) =
      1 - Real.sinh (a * w) * Real.cosh (b * w) / (Real.cosh (a * w) * Real.sinh (b * w)) := by
  have hc₀ : Real.cosh (a * w) ≠ 0 := (Real.cosh_pos _).ne'
  have hs₁_pos : 0 < Real.sinh (b * w) := by
    have hlt : Real.exp (-(b * w)) < Real.exp (b * w) := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.sinh_eq]
    linarith
  have hs₁ : Real.sinh (b * w) ≠ 0 := hs₁_pos.ne'
  rw [sub_mul, Real.sinh_sub]
  field_simp [hc₀, hs₁]

private lemma ρOptLeftRowShiftKernel_causal (p : SplitParams mL mR) {ν l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    (i : Fin mL) (j : Fin (mL + mR)) :
    ∃ F : ℝ → ℝ, IsCausalLaplaceKernel (ρOptLeftRowShiftKernel p ν l i j) F ∧
      ∀ s > 0, ((F s : ℝ) : ℂ) =
        Complex.exp ((2 * l * s ^ ν : ℝ) : ℂ) *
          p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) (ifaceL mL mR i) j := by
  have hl_lt : ∀ r, l < p.h r := fun r ↦ by linarith [hlh r]
  have hidx0 : (⟨i.1 + 0, by omega⟩ : Fin (mL + 1 + mR)) = ⟨i.1, by omega⟩ := by ext; simp
  have hidx_mid : (⟨i.1 + (mL + 1 - i.1 - 1), by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
    apply Fin.ext; change i.1 + (mL + 1 - i.1 - 1) = mL; omega
  by_cases hji : j.1 = i.1
  · by_cases hi1 : i.1 + 1 < mL
    · have hc := (lemma_1_i_core hν₀ hν₁ (p.h_pos ⟨i.1, by omega⟩)
        (p.h_pos ⟨i.1 + 1, by omega⟩) (hl_lt ⟨i.1, by omega⟩)
        (hl_lt ⟨i.1 + 1, by omega⟩)).1.const_mul
        (p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩))
      have hcongr : ρOptLeftRowShiftKernel p ν l i j = fun t ↦
          p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
            lemma_1_iKernel ν l (p.h ⟨i.1, by omega⟩) (p.h ⟨i.1 + 1, by omega⟩) t :=
        funext fun t ↦ by
          change ite _ _ _ = _; rw [ite_eq_left hji, ite_eq_left hi1]
      refine ⟨_, hcongr ▸ hc, fun s hs ↦ ?_⟩
      rw [(Complex.ofReal_cpow hs.le ν).symm, p.ρHatOpt_left_apply, ite_eq_left hji,
        ite_eq_left hi1, p.σ_ofReal, p.σ_ofReal, p.γ_ofReal, p.γ_ofReal]
      have halg : Real.exp (2 * l * s ^ ν) *
          Real.cosh ((p.h ⟨i.1, by omega⟩ - p.h ⟨i.1 + 1, by omega⟩) * s ^ ν) /
          (Real.cosh (p.h ⟨i.1, by omega⟩ * s ^ ν) *
            Real.cosh (p.h ⟨i.1 + 1, by omega⟩ * s ^ ν)) =
          Real.exp (2 * l * s ^ ν) *
            (1 - Real.sinh (p.h ⟨i.1, by omega⟩ * s ^ ν) *
                Real.sinh (p.h ⟨i.1 + 1, by omega⟩ * s ^ ν) /
              (Real.cosh (p.h ⟨i.1, by omega⟩ * s ^ ν) *
                Real.cosh (p.h ⟨i.1 + 1, by omega⟩ * s ^ ν))) := by
        rw [mul_div_assoc, real_cosh_sub_div_eq]
      rw [mul_assoc, Complex.ofReal_mul, Complex.ofReal_mul, halg, Complex.ofReal_mul,
        Complex.ofReal_exp]
      push_cast
      ring
    · have hc := (lemma_1_i_sinh_core hν₀ hν₁ (p.h_pos ⟨i.1, by omega⟩)
        (p.h_pos (subMid mL mR)) (hl_lt ⟨i.1, by omega⟩) (hl_lt (subMid mL mR))).1.const_mul
        (p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩))
      have hcongr : ρOptLeftRowShiftKernel p ν l i j = fun t ↦
          p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
            lemma_1_i_sinhKernel ν l (p.h ⟨i.1, by omega⟩) (p.h (subMid mL mR)) t :=
        funext fun t ↦ by
          change ite _ _ _ = _; rw [ite_eq_left hji, ite_eq_right hi1]
      refine ⟨_, hcongr ▸ hc, fun s hs ↦ ?_⟩
      rw [(Complex.ofReal_cpow hs.le ν).symm, p.ρHatOpt_left_apply, ite_eq_left hji,
        ite_eq_right hi1, p.σ_ofReal, p.σ_ofReal, p.γ_ofReal, p.γ_ofReal]
      have halg : Real.exp (2 * l * s ^ ν) *
          Real.sinh ((p.h (subMid mL mR) - p.h ⟨i.1, by omega⟩) * s ^ ν) /
          (Real.cosh (p.h ⟨i.1, by omega⟩ * s ^ ν) *
            Real.sinh (p.h (subMid mL mR) * s ^ ν)) =
          Real.exp (2 * l * s ^ ν) *
            (1 - Real.sinh (p.h ⟨i.1, by omega⟩ * s ^ ν) *
                Real.cosh (p.h (subMid mL mR) * s ^ ν) /
              (Real.cosh (p.h ⟨i.1, by omega⟩ * s ^ ν) *
                Real.sinh (p.h (subMid mL mR) * s ^ ν))) := by
        rw [mul_div_assoc,
          real_sinh_sub_div_eq (mul_pos (p.h_pos _) (Real.rpow_pos_of_pos hs ν))]
      rw [mul_assoc, Complex.ofReal_mul, Complex.ofReal_mul, halg, Complex.ofReal_mul,
        Complex.ofReal_exp]
      push_cast
      ring
  · by_cases hstep : i.1 = j.1 + 1
    · have hc := (lemma_1_ii_core hν₀ hν₁ (p.h_pos ⟨i.1, by omega⟩)
        (hlh ⟨i.1, by omega⟩)).1.const_mul (p.θStar (ifaceL mL mR i))
      have hcongr : ρOptLeftRowShiftKernel p ν l i j = fun t ↦
          p.θStar (ifaceL mL mR i) * lemma_1_iiKernel ν l (p.h ⟨i.1, by omega⟩) t :=
        funext fun t ↦ by
          change ite _ _ _ = _; rw [ite_eq_right hji, ite_eq_left hstep]
      refine ⟨_, hcongr ▸ hc, fun s hs ↦ ?_⟩
      rw [(Complex.ofReal_cpow hs.le ν).symm, p.ρHatOpt_left_apply, ite_eq_right hji,
        ite_eq_left hstep, p.γ_ofReal]
      push_cast; ring
    · by_cases h3 : i.1 < j.1 ∧ j.1 + 1 < mL
      · have hc := (lemma_1_iii_core hν₀ hν₁ (by omega : 3 ≤ j.1 + 2 - i.1)
          (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) hl₀ (fun _ ↦ p.h_pos _) (fun _ ↦ hlh _)).1.const_mul
          (-(p.θStar (ifaceL mL mR i) *
            Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)))
        have hcongr : ρOptLeftRowShiftKernel p ν l i j = fun t ↦
            -(p.θStar (ifaceL mL mR i) *
              Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)) *
              lemma_1_iiiKernel ν (j.1 + 2 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l t :=
          funext fun t ↦ by
            change ite _ _ _ = _; rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_left h3]
        refine ⟨_, hcongr ▸ hc, fun s hs ↦ ?_⟩
        have hpg : p.prodGamma ((s ^ ν : ℝ) : ℂ) i.1 (j.1 + 2) =
            ((∏ k : Fin (j.1 + 2 - i.1),
              Real.cosh (p.h ⟨i.1 + k.1, by omega⟩ * s ^ ν) : ℝ) : ℂ) := by
          simpa only [show i.1 + (j.1 + 2 - i.1) = j.1 + 2 by omega] using
            p.prodGamma_ofReal_eq (s ^ ν) i.1 (j.1 + 2 - i.1) (by omega)
        rw [(Complex.ofReal_cpow hs.le ν).symm, p.ρHatOpt_left_apply, ite_eq_right hji,
          ite_eq_right hstep, ite_eq_left h3, hpg, hidx0,
          show (⟨i.1 + (j.1 + 2 - i.1 - 1), by omega⟩ : Fin (mL + 1 + mR)) = ⟨j.1 + 1, by omega⟩
            from Fin.ext (by dsimp; omega), p.σ_ofReal, p.σ_ofReal]
        push_cast; ring
      · by_cases h4 : i.1 < j.1 ∧ j.1 = mL - 1
        · have hc := (lemma_1_iv_core hν₀ hν₁ (by omega : 3 ≤ mL + 1 - i.1)
            (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) hl₀ (fun _ ↦ p.h_pos _)
            (fun _ ↦ hlh _)).1.const_mul (-(p.θStar (ifaceL mL mR i) *
              Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)))
          have hcongr : ρOptLeftRowShiftKernel p ν l i j = fun t ↦
              -(p.θStar (ifaceL mL mR i) *
                Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)) *
                lemma_1_ivKernel ν (mL + 1 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l t :=
            funext fun t ↦ by
              change ite _ _ _ = _
              rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3, dite_eq_left h4]
          refine ⟨_, hcongr ▸ hc, fun s hs ↦ ?_⟩
          have hpg : p.prodGamma ((s ^ ν : ℝ) : ℂ) i.1 mL =
              ((∏ k : Fin (mL + 1 - i.1 - 1),
                Real.cosh (p.h ⟨i.1 + k.1, by omega⟩ * s ^ ν) : ℝ) : ℂ) :=
            (congrArg (p.prodGamma ((s ^ ν : ℝ) : ℂ) i.1)
              (by omega : mL = i.1 + (mL - i.1))).trans
              ((p.prodGamma_ofReal_eq (s ^ ν) i.1 (mL - i.1) (by omega)).trans
                (congrArg ((↑) : ℝ → ℂ)
                  (Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl)))
          rw [(Complex.ofReal_cpow hs.le ν).symm, p.ρHatOpt_left_apply, ite_eq_right hji,
            ite_eq_right hstep, ite_eq_right h3, ite_eq_left h4, hpg, hidx0, hidx_mid,
            p.σ_ofReal, p.σ_ofReal, p.γ_ofReal]
          push_cast; ring
        · by_cases h5 : j.1 = mL
          · have hc := (lemma_1_v_core hν₀ hν₁ (by omega : 2 ≤ mL + 1 - i.1)
              (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) (fun _ ↦ p.h_pos _)
              (fun _ ↦ hlh _)).1.const_mul (p.θStar (ifaceL mL mR i) *
                Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩))
            have hcongr : ρOptLeftRowShiftKernel p ν l i j = fun t ↦
                p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
                  lemma_1_vKernel ν (mL + 1 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l t :=
              funext fun t ↦ by
                change ite _ _ _ = _
                rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3, dite_eq_right h4,
                  ite_eq_left h5]
            refine ⟨_, hcongr ▸ hc, fun s hs ↦ ?_⟩
            have hpg : p.prodGamma ((s ^ ν : ℝ) : ℂ) i.1 mL =
                ((∏ k : Fin (mL + 1 - i.1 - 1),
                  Real.cosh (p.h ⟨i.1 + k.1, by omega⟩ * s ^ ν) : ℝ) : ℂ) :=
              (congrArg (p.prodGamma ((s ^ ν : ℝ) : ℂ) i.1)
                (by omega : mL = i.1 + (mL - i.1))).trans
                ((p.prodGamma_ofReal_eq (s ^ ν) i.1 (mL - i.1) (by omega)).trans
                  (congrArg ((↑) : ℝ → ℂ)
                    (Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl)))
            rw [(Complex.ofReal_cpow hs.le ν).symm, p.ρHatOpt_left_apply, ite_eq_right hji,
              ite_eq_right hstep, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, hpg, hidx0,
              hidx_mid, p.σ_ofReal, p.σ_ofReal]
            push_cast; ring
          · have hcongr : ρOptLeftRowShiftKernel p ν l i j = fun _ ↦ 0 := funext fun t ↦ by
              change ite _ _ _ = _
              rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3, dite_eq_right h4,
                ite_eq_right h5]
            refine ⟨fun _ ↦ 0, hcongr ▸ isCausalLaplaceKernel_zero, fun s hs ↦ ?_⟩
            rw [(Complex.ofReal_cpow hs.le ν).symm, p.ρHatOpt_left_apply, ite_eq_right hji,
              ite_eq_right hstep, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
              Complex.ofReal_zero, mul_zero]

private lemma ρOptShiftKernel_causal (p : SplitParams mL mR) {ν l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    (i j : Fin (mL + mR)) :
    ∃ F : ℝ → ℝ, IsCausalLaplaceKernel (p.ρOptShiftKernel ν l i j) F ∧
      ∀ s > 0, ((F s : ℝ) : ℂ) =
        Complex.exp ((2 * l * s ^ ν : ℝ) : ℂ) * p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) i j := by
  by_cases hi : i.1 < mL
  · obtain ⟨F, hF, hlap⟩ := p.ρOptLeftRowShiftKernel_causal hν₀ hν₁ hl₀ hlh ⟨i.1, hi⟩ j
    have hcongr : p.ρOptShiftKernel ν l i j = ρOptLeftRowShiftKernel p ν l ⟨i.1, hi⟩ j :=
      funext fun t ↦ by change dite _ _ _ = _; rw [dite_eq_left hi]
    exact ⟨F, hcongr ▸ hF, fun s hs ↦ by rw [p.ρHatOpt_apply_of_lt _ hi]; exact hlap s hs⟩
  · obtain ⟨F, hF, hlap⟩ := p.reflect.ρOptLeftRowShiftKernel_causal hν₀ hν₁ hl₀
      (fun r ↦ by rw [p.reflect_h]; exact hlh _)
      ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩
    have hcongr : p.ρOptShiftKernel ν l i j = ρOptLeftRowShiftKernel p.reflect ν l
        ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ :=
      funext fun t ↦ by change dite _ _ _ = _; rw [dite_eq_right hi]
    refine ⟨F, hcongr ▸ hF, fun s hs ↦ ?_⟩
    rw [p.ρHatOpt_reflect_symm,
      p.reflect.ρHatOpt_apply_of_lt _ (by omega : mL + mR - 1 - i.1 < mR)]
    exact hlap s hs

theorem ρOptShiftKernel_of_nonpos (p : SplitParams mL mR) {ν l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    (i j : Fin (mL + mR)) {t : ℝ} (ht : t ≤ 0) :
    p.ρOptShiftKernel ν l i j t = 0 :=
  (p.ρOptShiftKernel_causal hν₀ hν₁ hl₀ hlh i j).choose_spec.1.zero_of_nonpos t ht

theorem continuous_ρOptShiftKernel (p : SplitParams mL mR) {ν l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    (i j : Fin (mL + mR)) : Continuous (p.ρOptShiftKernel ν l i j) :=
  (p.ρOptShiftKernel_causal hν₀ hν₁ hl₀ hlh i j).choose_spec.1.cont

theorem integrableOn_ρOptShiftKernel_Ioc (p : SplitParams mL mR) {ν l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    (i j : Fin (mL + mR)) (T : ℝ) :
    IntegrableOn (p.ρOptShiftKernel ν l i j) (Ioc 0 T) volume :=
  (p.ρOptShiftKernel_causal hν₀ hν₁ hl₀ hlh i j).choose_spec.1.integrableOn_Ioc T

theorem integrableOn_exp_neg_mul_ρOptShiftKernel (p : SplitParams mL mR) {ν l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    (i j : Fin (mL + mR)) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * p.ρOptShiftKernel ν l i j t) (Ioi 0) volume :=
  (p.ρOptShiftKernel_causal hν₀ hν₁ hl₀ hlh i j).choose_spec.1.laplace_int s hs

theorem ofReal_realLaplace_ρOptShiftKernel (p : SplitParams mL mR) {ν l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    (i j : Fin (mL + mR)) {s : ℝ} (hs : 0 < s) :
    ((realLaplace (p.ρOptShiftKernel ν l i j) s : ℝ) : ℂ) =
      Complex.exp ((2 * l * s ^ ν : ℝ) : ℂ) * p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) i j := by
  obtain ⟨F, hF, hlap⟩ := p.ρOptShiftKernel_causal hν₀ hν₁ hl₀ hlh i j
  rw [hF.laplace_eq s hs, hlap s hs]

/-- Time-domain 1D DNWR transfer kernel matrix `ρOptKernel` for optimal relaxation `θ = θStar`. -/
noncomputable def ρOptKernel (p : SplitParams mL mR) (ν : ℝ)
    (i j : Fin (mL + mR)) (t : ℝ) : ℝ :=
  p.ρOptShiftKernel ν 0 i j t

theorem ρOptKernel_def (p : SplitParams mL mR) (ν : ℝ) (i j : Fin (mL + mR)) (t : ℝ) :
    p.ρOptKernel ν i j t = p.ρOptShiftKernel ν 0 i j t := by rfl

theorem ρOptKernel_of_nonpos (p : SplitParams mL mR) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (i j : Fin (mL + mR)) {t : ℝ} (ht : t ≤ 0) :
    p.ρOptKernel ν i j t = 0 :=
  p.ρOptShiftKernel_of_nonpos hν₀ hν₁ le_rfl (fun r ↦ by linarith [p.h_pos r]) i j ht

theorem continuous_ρOptKernel (p : SplitParams mL mR) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (i j : Fin (mL + mR)) : Continuous (p.ρOptKernel ν i j) :=
  p.continuous_ρOptShiftKernel hν₀ hν₁ le_rfl (fun r ↦ by linarith [p.h_pos r]) i j

theorem integrableOn_ρOptKernel_Ioc (p : SplitParams mL mR) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (i j : Fin (mL + mR)) (T : ℝ) :
    IntegrableOn (p.ρOptKernel ν i j) (Ioc 0 T) volume :=
  p.integrableOn_ρOptShiftKernel_Ioc hν₀ hν₁ le_rfl (fun r ↦ by linarith [p.h_pos r]) i j T

theorem integrableOn_exp_neg_mul_ρOptKernel (p : SplitParams mL mR) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (i j : Fin (mL + mR)) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * p.ρOptKernel ν i j t) (Ioi 0) volume :=
  p.integrableOn_exp_neg_mul_ρOptShiftKernel hν₀ hν₁ le_rfl
    (fun r ↦ by linarith [p.h_pos r]) i j hs

theorem ofReal_realLaplace_ρOptKernel (p : SplitParams mL mR) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (i j : Fin (mL + mR)) {s : ℝ} (hs : 0 < s) :
    ((realLaplace (p.ρOptKernel ν i j) s : ℝ) : ℂ) =
      p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) i j := by
  have h := p.ofReal_realLaplace_ρOptShiftKernel hν₀ hν₁ le_rfl
    (fun r ↦ by linarith [p.h_pos r]) i j hs
  rw [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] at h
  exact h

theorem ρOptKernel_reflect_symm (p : SplitParams mL mR) (ν : ℝ) (i j : Fin (mL + mR)) :
    p.ρOptKernel ν i j =
      p.reflect.ρOptKernel ν ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ :=
  p.ρOptShiftKernel_reflect_symm ν 0 i j

/-- One time-domain step of the 1D DNWR interface error recurrence (`Proof_DNWR.tex:162,424`). -/
noncomputable def dnwrStep1D (p : SplitParams mL mR) (ν : ℝ)
    (wPrev : Fin (mL + mR) → ℝ → ℝ) (i : Fin (mL + mR)) (t : ℝ) : ℝ :=
  ∑ j : Fin (mL + mR), TauCeti.causalConv (p.ρOptKernel ν i j) (wPrev j) t

theorem dnwrStep1D_def (p : SplitParams mL mR) (ν : ℝ)
    (wPrev : Fin (mL + mR) → ℝ → ℝ) (i : Fin (mL + mR)) (t : ℝ) :
    p.dnwrStep1D ν wPrev i t =
      ∑ j : Fin (mL + mR), TauCeti.causalConv (p.ρOptKernel ν i j) (wPrev j) t := by rfl

/-- Time-domain 1D DNWR interface error iterate sequence `w^{(k)}` starting from `w₀`. -/
noncomputable def dnwrIter1D (p : SplitParams mL mR) (ν : ℝ)
    (w₀ : Fin (mL + mR) → ℝ → ℝ) : ℕ → Fin (mL + mR) → ℝ → ℝ
  | 0 => w₀
  | k + 1 => p.dnwrStep1D ν (p.dnwrIter1D ν w₀ k)

@[simp]
theorem dnwrIter1D_zero (p : SplitParams mL mR) (ν : ℝ)
    (w₀ : Fin (mL + mR) → ℝ → ℝ) : p.dnwrIter1D ν w₀ 0 = w₀ := by rfl

@[simp]
theorem dnwrIter1D_succ (p : SplitParams mL mR) (ν : ℝ)
    (w₀ : Fin (mL + mR) → ℝ → ℝ) (k : ℕ) :
    p.dnwrIter1D ν w₀ (k + 1) = p.dnwrStep1D ν (p.dnwrIter1D ν w₀ k) := by rfl

private lemma memLp_causalConv_top {K w : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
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
  refine memLp_top_of_bound hmeas ((∫ s in (0 : ℝ)..T, |K s|) * linftyNorm T w) ?_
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
  have hmono : (∫ s in (0 : ℝ)..τ, |K s|) ≤ ∫ s in (0 : ℝ)..T, |K s| := by
    rw [intervalIntegral.integral_of_le hτ.1.le, intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set (hK.mono_set Ioc_subset_Icc_self).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _) hsub_oc.eventuallySubset
  exact hconv.trans (mul_le_mul_of_nonneg_right hmono (linftyNorm_nonneg T w))

/-- Single-step $L^\infty(0, T)$ invariance of `dnwrStep1D`. -/
theorem memLp_dnwrStep1D (p : SplitParams mL mR) {ν T : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 ≤ T)
    {wPrev : Fin (mL + mR) → ℝ → ℝ}
    (hwPrev : ∀ j, MemLp (wPrev j) ⊤ (volume.restrict (Ioc 0 T))) (i : Fin (mL + mR)) :
    MemLp (p.dnwrStep1D ν wPrev i) ⊤ (volume.restrict (Ioc 0 T)) := by
  have hsum : ∀ s : Finset (Fin (mL + mR)),
      MemLp (fun t ↦ ∑ j ∈ s, TauCeti.causalConv (p.ρOptKernel ν i j) (wPrev j) t)
        ⊤ (volume.restrict (Ioc 0 T)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact MemLp.zero
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (memLp_causalConv_top hT
        (p.continuous_ρOptKernel hν₀ hν₁ i a).continuousOn.integrableOn_Icc (hwPrev a)).add ih
  have hfn : p.dnwrStep1D ν wPrev i =
      fun t ↦ ∑ j : Fin (mL + mR), TauCeti.causalConv (p.ρOptKernel ν i j) (wPrev j) t :=
    funext fun t ↦ p.dnwrStep1D_def ν wPrev i t
  rw [hfn]
  exact hsum Finset.univ

/-- $L^\infty(0, T)$ invariance of the time-domain 1D DNWR iterates `dnwrIter1D`
(justifying `Proof_DNWR.tex:172`). -/
theorem memLp_dnwrIter1D (p : SplitParams mL mR) {ν T : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hT : 0 ≤ T)
    {w₀ : Fin (mL + mR) → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T))) :
    ∀ k i, MemLp (p.dnwrIter1D ν w₀ k i) ⊤ (volume.restrict (Ioc 0 T)) := by
  intro k
  induction k with
  | zero => exact hw₀
  | succ k ih =>
    intro i
    rw [dnwrIter1D_succ]
    exact p.memLp_dnwrStep1D hν₀ hν₁ hT ih i

theorem dnwrStep1D_of_nonpos (p : SplitParams mL mR) (ν : ℝ)
    {wPrev : Fin (mL + mR) → ℝ → ℝ} (hw_zero : ∀ j, ∀ u ≤ 0, wPrev j u = 0)
    (i : Fin (mL + mR)) {t : ℝ} (ht : t ≤ 0) :
    p.dnwrStep1D ν wPrev i t = 0 := by
  rw [dnwrStep1D_def]
  exact Finset.sum_eq_zero fun j _ ↦ causalConv_of_nonpos (hw_zero j) ht

/-- Laplace-domain equivalence between the time-domain step `dnwrStep1D` and the explicit
subdomain BVP relaxation map `wHatNext` at `θ = θStar` (`Proof_DNWR.tex:161-163,423-425`). -/
theorem ofReal_realLaplace_dnwrStep1D (p : SplitParams mL mR) {ν s : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hs : 0 < s)
    {wPrev : Fin (mL + mR) → ℝ → ℝ}
    (hw_zero : ∀ j, ∀ t ≤ 0, wPrev j t = 0)
    (hw_int : ∀ j, IntegrableOn (fun t ↦ Real.exp (-(s * t)) * wPrev j t) (Ioi 0) volume)
    (i : Fin (mL + mR)) :
    ((realLaplace (p.dnwrStep1D ν wPrev i) s : ℝ) : ℂ) =
      p.wHatNext ((s : ℂ) ^ (ν : ℂ)) (fun k ↦ (p.θStar k : ℂ))
        (fun j ↦ (realLaplace (wPrev j) s : ℂ)) i := by
  let z : ℂ := (s : ℂ) ^ (ν : ℂ)
  have hz_re : 0 < z.re := by
    have hz_eq : z = ((s ^ ν : ℝ) : ℂ) := (Complex.ofReal_cpow hs.le ν).symm
    rw [hz_eq, Complex.ofReal_re]; exact Real.rpow_pos_of_pos hs ν
  have hz_ne : z ≠ 0 := fun hz0 ↦ by simp [hz0] at hz_re
  have hconv : ∀ j : Fin (mL + mR),
      IntegrableOn (fun t ↦ Real.exp (-s * t) *
        TauCeti.causalConv (p.ρOptKernel ν i j) (wPrev j) t) (Ioi 0) volume ∧
      realLaplace (TauCeti.causalConv (p.ρOptKernel ν i j) (wPrev j)) s =
        realLaplace (p.ρOptKernel ν i j) s * realLaplace (wPrev j) s := fun j ↦ by
    have hc := realLaplace_causalConv_of_causal
      (fun t ht ↦ p.ρOptKernel_of_nonpos hν₀ hν₁ i j ht)
      (p.integrableOn_exp_neg_mul_ρOptKernel hν₀ hν₁ i j hs) (hw_zero j) (hw_int j)
    exact ⟨hc.1.congr_fun (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi, hc.2⟩
  have hsum_int : ∀ S : Finset (Fin (mL + mR)),
      IntegrableOn (fun t ↦ ∑ j ∈ S, Real.exp (-s * t) *
        TauCeti.causalConv (p.ρOptKernel ν i j) (wPrev j) t) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), ∑ j ∈ S, Real.exp (-s * t) *
        TauCeti.causalConv (p.ρOptKernel ν i j) (wPrev j) t) =
        ∑ j ∈ S, realLaplace (p.ρOptKernel ν i j) s * realLaplace (wPrev j) s := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hconv a).1.add ih.1,
        (integral_add (hconv a).1 ih.1).trans (congrArg₂ (· + ·) (hconv a).2 ih.2)⟩
  have hsum_lap : realLaplace (p.dnwrStep1D ν wPrev i) s =
      ∑ j : Fin (mL + mR),
        realLaplace (p.ρOptKernel ν i j) s * realLaplace (wPrev j) s := by
    rw [realLaplace_def, show (fun t ↦ Real.exp (-s * t) * p.dnwrStep1D ν wPrev i t) =
      fun t ↦ ∑ j : Fin (mL + mR), Real.exp (-s * t) *
        TauCeti.causalConv (p.ρOptKernel ν i j) (wPrev j) t from
        funext fun t ↦ by rw [dnwrStep1D_def, Finset.mul_sum]]
    exact (hsum_int Finset.univ).2
  rw [hsum_lap, Complex.ofReal_sum, p.wHatNext_θStar_eq_mulVec_ρHatOpt hz_ne
    (fun j ↦ p.σ_ne_zero_of_re_pos hz_re) (fun j ↦ p.γ_ne_zero_of_re_pos hz_re),
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.ofReal_mul, p.ofReal_realLaplace_ρOptKernel hν₀ hν₁ i j hs]

end TimeDomain1D

end SplitParams

end Papers.arxiv_2301_12909
