/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Localization and the landscape function for regular Sturm-Liouville operators",
   arXiv:2306.16137, https://arxiv.org/abs/2306.16137. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16137.AsymptoticBV
public import Papers.arxiv_2306_16137.AsymptoticSmooth
public import Papers.arxiv_2306_16137.Landscape
public import Papers.arxiv_2306_16137.NonAsymptotic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Non-Vacuity Witnesses, Specializations, and Errata Counterexamples

Provides intended-domain non-vacuity witnesses for the main theorems of `arXiv:2306.16137`, the
Schrödinger specialization (`p ≡ 1`, `w ≡ 1`), benchmark operator instantiations from Sections 1
and 6, exact low-lying eigenvalues of the scaled Dirichlet Laplacian, and compiling
counterexamples for the three discrepancies in `main.tex`.

## Main declarations

* `betaCoeff_eq_one_of_eq_one`, `gammaCoeff_eq_one_of_eq_one`,
  `schrodinger_asymptotic_locCoeff_bounds`: specialization `p ≡ 1, w ≡ 1` (`Remark 2`).
* `dirichletEigenmode`, `dirichletEigenvalue`, `isClassicalEigenpair_dirichletEigenmode`,
  `locCoeff_dirichletEigenmode`, `dirichlet_nonAsymptotic_witness`: concrete joint non-vacuity
  witness on the Dirichlet Laplacian `SturmLiouville.constLaplacianOp 0 1 zero_lt_one`.
* `tanhMetricOp`, `tanhMetricOp_p`, `tanhMetricOp_w`, `tanhMetricOp_q`, `benchmarkTanhSinOp`:
  instantiations of the Equation `(eqn:p)` and Section 6 benchmark operators with non-constant
  metric `p(x) = tanh(40 x / L - c) + 1.1` and potentials `q ≡ 0` and `q(x) = 2 + sin(2π x)`.
* `dirichletScaledOp`, `dirichletScaledOp_p`, `dirichletScaledOp_w`, `dirichletScaledOp_q`,
  `dirichletScaledOp_pMin`, `dirichletScaledOp_one_eq`, `dirichletScaledOp_eigval_zero`,
  `dirichletScaledOp_eigval_one`: scaled Dirichlet operator `-(ε u'')` on `[0, 1]` and exact
  first two eigenvalues `ε π²` and `4 ε π²`.
* `landscape_prop1_witness`, `landscape_prop2_witness`: joint non-vacuity witnesses for
  Propositions 1 and 2 on `SturmLiouville.constLaplacianOp 0 1 zero_lt_one`.
* `quadWeightOp`, `erratum_liouvilleScale_ne`: interior-point counterexample to the misprint
  `w(y)` in `main.tex` line 77 (`w(x(y))` in `main.tex` line 230).
* `unitShiftOp`, `erratum_nestedIntegral_coeff_ne`: counterexample to the `+` sign on the nested
  integral `I₂(y)` in `main.tex` lines 341, 345, 349, 388, 392, and 400.
* `erratum_sobolevEmbedding_literal_false`, `erratum_prop1_literal_false`,
  `erratum_prop2_literal_false`: counterexamples to the unscaled Sobolev embedding and
  Propositions 1–2 (`main.tex` lines 183, 203, 211, 441) omitting `pMin⁻¹/²`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2306.16137`), Equation `(eqn:p)`
(lines 50–52), Remark 2 (lines 154–156), Section 1 (lines 163–212), Sections 4–5 (lines 403–460),
Section 6 (lines 462–475), and source discrepancies at lines 77, 183, 203, 211, 341, 345, 349,
388, 392, 400, 441.

## Formalization Notes

Documents and disproves three discrepancies in `main.tex`:
1. Line 77 prints `f(y) = (w(y) p(x(y)))^{1/4}` instead of `f(y) = (w(x(y)) p(x(y)))^{1/4}`
   (line 230).
2. Lines 341, 345, 349, 388, 392, and 400 print `+ ∫_0^y Q(s) (∫_0^s Q(τ) dτ) ds` instead of
   `- ∫_0^y Q(s) (∫_0^s Q(τ) dτ) ds`.
3. Lines 183, 203, 211, and 441 omit the factor `pMin⁻¹/²` (equivalently assuming `1 ≤ pMin`),
   and line 211 for non-constant `w` scales `L` to `√L * ‖op.constOneWeightedL2‖`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace Papers.arxiv_2306_16137

/-! ### 1. Remark 2: Schrödinger Specialization `p ≡ 1, w ≡ 1` -/

section SchrodingerSpecialization

/-- When `op.p ≡ 1` and `op.w ≡ 1` on `[0, L]`, the lower distortion factor `β(p, w)` equals `1`.
-/
theorem betaCoeff_eq_one_of_eq_one {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp : ∀ x ∈ Icc 0 L, op.p x = 1) (hw : ∀ x ∈ Icc 0 L, op.w x = 1) :
    betaCoeff op = 1 := by
  have h1 : supNormOn 0 L op.w = 1 := by
    refine le_antisymm (supNormOn_le op.hab.le fun x hx ↦ by rw [hw x hx, abs_one]) ?_
    have h0 := abs_le_supNormOn op.hw_cont (left_mem_Icc.mpr op.hab.le)
    rwa [hw 0 (left_mem_Icc.mpr op.hab.le), abs_one] at h0
  have h2 : supNormOn 0 L (fun x ↦ op.p x ^ (-(1 : ℝ) / 2) * op.w x ^ (-(3 : ℝ) / 2)) = 1 := by
    have hcont : ContinuousOn (fun x ↦ op.p x ^ (-(1 : ℝ) / 2) * op.w x ^ (-(3 : ℝ) / 2))
        (Icc 0 L) :=
      (op.hp_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hp_pos x hx).ne').mul
        (op.hw_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hw_pos x hx).ne')
    refine le_antisymm (supNormOn_le op.hab.le fun x hx ↦ ?_) ?_
    · rw [hp x hx, hw x hx, Real.one_rpow, Real.one_rpow, mul_one, abs_one]
    · have h0 := abs_le_supNormOn hcont (left_mem_Icc.mpr op.hab.le)
      rwa [hp 0 (left_mem_Icc.mpr op.hab.le), hw 0 (left_mem_Icc.mpr op.hab.le),
        Real.one_rpow, Real.one_rpow, mul_one, abs_one] at h0
  rw [betaCoeff_def, h1, h2]
  norm_num

/-- When `op.p ≡ 1` and `op.w ≡ 1` on `[0, L]`, the upper distortion factor `γ(p, w)` equals `1`.
-/
theorem gammaCoeff_eq_one_of_eq_one {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp : ∀ x ∈ Icc 0 L, op.p x = 1) (hw : ∀ x ∈ Icc 0 L, op.w x = 1) :
    gammaCoeff op = 1 := by
  have h1 : supNormOn 0 L (fun x ↦ (op.w x)⁻¹) = 1 := by
    have hcont : ContinuousOn (fun x ↦ (op.w x)⁻¹) (Icc 0 L) :=
      op.hw_cont.inv₀ fun x hx ↦ (op.hw_pos x hx).ne'
    refine le_antisymm (supNormOn_le op.hab.le fun x hx ↦ ?_) ?_
    · rw [hw x hx, inv_one, abs_one]
    · have h0 := abs_le_supNormOn hcont (left_mem_Icc.mpr op.hab.le)
      rwa [hw 0 (left_mem_Icc.mpr op.hab.le), inv_one, abs_one] at h0
  have h2 : supNormOn 0 L (fun x ↦ op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2)) = 1 := by
    have hcont : ContinuousOn (fun x ↦ op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2))
        (Icc 0 L) :=
      (op.hp_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hp_pos x hx).ne').mul
        (op.hw_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hw_pos x hx).ne')
    refine le_antisymm (supNormOn_le op.hab.le fun x hx ↦ ?_) ?_
    · rw [hp x hx, hw x hx, Real.one_rpow, Real.one_rpow, mul_one, abs_one]
    · have h0 := abs_le_supNormOn hcont (left_mem_Icc.mpr op.hab.le)
      rwa [hp 0 (left_mem_Icc.mpr op.hab.le), hw 0 (left_mem_Icc.mpr op.hab.le),
        Real.one_rpow, Real.one_rpow, mul_one, abs_one] at h0
  rw [gammaCoeff_def, h1, h2]
  norm_num

/-- **Remark 2**: for a Schrödinger operator `-d²/dx² + q(x)` (`p ≡ 1, w ≡ 1` on `[0, L]`),
`liouvilleLength op = L` and `|α(φ_λ) - 2L / 3| ≤ C λ^{-1/2}` as `λ → ∞`. -/
theorem schrodinger_asymptotic_locCoeff_bounds {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp : ∀ x ∈ Icc 0 L, op.p x = 1) (hw : ∀ x ∈ Icc 0 L, op.w x = 1) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ}, Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      |locCoeff 0 L φ - 2 * L / 3| ≤ C * lam ^ (-(1 : ℝ) / 2) := by
  have hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L) :=
    (contDiffOn_const (c := (1 : ℝ))).congr fun x hx ↦ hp x hx
  have hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L) :=
    (contDiffOn_const (c := (1 : ℝ))).congr fun x hx ↦ hw x hx
  have hB : liouvilleLength op = L := by
    rw [liouvilleLength_def]
    have hcongr : ∫ s in (0 : ℝ)..L, Real.sqrt (op.w s / op.p s) = ∫ _ in (0 : ℝ)..L, (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le op.hab.le] at hs
        rw [hw s hs, hp s hs, div_one, Real.sqrt_one]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  obtain ⟨C, hC, Λ₀, hΛ₀, hmain⟩ := asymptotic_locCoeff_bounds_continuous op hp2 hw2
  refine ⟨C, hC, Λ₀, hΛ₀, fun hlam hφ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hmain hlam hφ
  rw [hB] at hlo hhi
  rw [betaCoeff_eq_one_of_eq_one op hp hw, one_mul] at hlo
  rw [gammaCoeff_eq_one_of_eq_one op hp hw, one_mul] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SchrodingerSpecialization

/-! ### 2. Concrete Non-Vacuity Witness and Section 6 Benchmark Operators -/

section NonVacuityAndBenchmarks

/-- `n`-th Dirichlet eigenfunction `sin ((n + 1) π x)` on `[0, 1]`. -/
def dirichletEigenmode (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)

/-- `n`-th Dirichlet eigenvalue `((n + 1) π)²` on `[0, 1]`. -/
def dirichletEigenvalue (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2

/-- Strict positivity of `dirichletEigenvalue n`. -/
theorem dirichletEigenvalue_pos (n : ℕ) : 0 < dirichletEigenvalue n := by
  dsimp only [dirichletEigenvalue]
  positivity

/-- Each `(dirichletEigenvalue n, dirichletEigenmode n)` is a classical eigenpair of
`SturmLiouville.constLaplacianOp 0 1 zero_lt_one`. -/
theorem isClassicalEigenpair_dirichletEigenmode (n : ℕ) :
    IsClassicalEigenpair (SturmLiouville.constLaplacianOp 0 1 zero_lt_one)
      (dirichletEigenvalue n) (dirichletEigenmode n) := by
  set k : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
  have hk_pos : 0 < k := by positivity
  rw [isClassicalEigenpair_iff]
  have hsmooth : ContDiff ℝ 2 (dirichletEigenmode n) := by
    unfold dirichletEigenmode
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  refine ⟨hsmooth.contDiffOn, ?_, ?_, ?_, ?_⟩
  · simp [dirichletEigenmode]
  · simp only [dirichletEigenmode, mul_one]
    exact Real.sin_nat_mul_pi (n + 1)
  · refine ⟨1 / (2 * ((n + 1 : ℕ) : ℝ)), ⟨by positivity, ?_⟩, ?_⟩
    · have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    · dsimp only [dirichletEigenmode]
      have harg : k * (1 / (2 * ((n + 1 : ℕ) : ℝ))) = Real.pi / 2 := by
        dsimp only [k]
        have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hn0]
      rw [harg, Real.sin_pi_div_two]
      exact one_ne_zero
  · intro x _
    have hd1 : deriv (dirichletEigenmode n) = fun t ↦ k * Real.cos (k * t) := by
      ext t
      have h1 : HasDerivAt (fun s : ℝ ↦ k * s) k t := by
        simpa using (hasDerivAt_id t).const_mul k
      have h2 := (Real.hasDerivAt_sin (k * t)).comp t h1
      have hfn : dirichletEigenmode n = Real.sin ∘ fun s : ℝ ↦ k * s := rfl
      rw [hfn, h2.deriv, mul_comm]
    have hd2 : deriv (deriv (dirichletEigenmode n)) x = -(k ^ 2) * Real.sin (k * x) := by
      rw [hd1]
      have h1 : HasDerivAt (fun s : ℝ ↦ k * s) k x := by
        simpa using (hasDerivAt_id x).const_mul k
      have h2 := ((Real.hasDerivAt_cos (k * x)).comp x h1).const_mul k
      have hfn2 : (fun t ↦ k * Real.cos (k * t)) = fun y ↦ k * (Real.cos ∘ fun s ↦ k * s) y :=
        rfl
      rw [hfn2, h2.deriv]
      ring
    have hp_fn : (SturmLiouville.constLaplacianOp 0 1 zero_lt_one).p = fun _ ↦ (1 : ℝ) := rfl
    simp only [SturmLiouville.constLaplacianOp_p, SturmLiouville.constLaplacianOp_w,
      SturmLiouville.constLaplacianOp_q, dirichletEigenvalue, dirichletEigenmode]
    rw [hd2, hp_fn, deriv_const']
    ring

/-- Every Dirichlet eigenmode `dirichletEigenmode n` on `[0, 1]` has exact localization
coefficient `2 / 3` (`main.tex`, Remark 1, line 140). -/
theorem locCoeff_dirichletEigenmode (n : ℕ) :
    locCoeff 0 1 (dirichletEigenmode n) = 2 / 3 := by
  have hmode : dirichletEigenmode n = modelMode (dirichletEigenvalue n) := by
    ext x
    rw [dirichletEigenmode, modelMode_apply, dirichletEigenvalue,
      Real.sqrt_sq (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.pi)]
  rw [hmode]
  have h := locCoeff_modelMode_dirichlet zero_lt_one (Nat.succ_pos n)
    (lam := dirichletEigenvalue n) (by dsimp [dirichletEigenvalue]; rw [div_one])
  rwa [mul_one] at h

/-- Joint non-vacuity witness: on `SturmLiouville.constLaplacianOp 0 1 zero_lt_one`, all
hypotheses of Theorem 1 (`nonAsymptotic_locCoeff_bounds`) hold for every `n : ℕ` with
`a(B, λ_n) = 0 < 1`, `b(B, λ_n) = 0 < 1`, `β(p, w) = γ(p, w) = 1`, and
`α(φ_n) / α(Φ_{λ_n}) = 1`. -/
theorem dirichlet_nonAsymptotic_witness (n : ℕ) :
    let op := SturmLiouville.constLaplacianOp 0 1 zero_lt_one
    boundA op (dirichletEigenvalue n) < 1 ∧
      boundB op (dirichletEigenvalue n) < 1 ∧
      locCoeff 0 1 (dirichletEigenmode n) /
        locCoeff 0 (liouvilleLength op) (modelMode (dirichletEigenvalue n)) = 1 := by
  set op := SturmLiouville.constLaplacianOp 0 1 zero_lt_one
  have hB : liouvilleLength op = 1 := by
    rw [liouvilleLength_def]
    simp [op]
  have hQ0 : ∀ y : ℝ, liouvillePotential op y = 0 := by
    intro y
    rw [liouvillePotential_apply]
    have hf : liouvilleScale op = fun _ ↦ (1 : ℝ) := by
      ext z
      rw [liouvilleScale_apply]
      simp [op]
    rw [hf, iteratedDerivWithin_const]
    simp [op]
  have hQ0_fn : liouvillePotential op = fun _ ↦ 0 := funext hQ0
  have hQsup : supNormOn 0 (liouvilleLength op) (liouvillePotential op) = 0 := by
    rw [hQ0_fn]
    exact le_antisymm (supNormOn_le (by rw [hB]; norm_num) fun _ _ ↦ by simp)
      (supNormOn_nonneg (by rw [hB]; norm_num) continuousOn_const)
  have hQ4 : lpNormReal 4 0 (liouvilleLength op) (liouvillePotential op) = 0 := by
    rw [hQ0_fn, lpNormReal_def]
    simp
  have ha : boundA op (dirichletEigenvalue n) = 0 := by
    rw [boundA_def, hQsup, mul_zero, zero_div]
  have hb : boundB op (dirichletEigenvalue n) = 0 := by
    rw [boundB_def, hQ4, mul_zero, zero_div]
  refine ⟨by rw [ha]; exact zero_lt_one, by rw [hb]; exact zero_lt_one, ?_⟩
  rw [hB, locCoeff_dirichletEigenmode n]
  have hmod : locCoeff 0 1 (modelMode (dirichletEigenvalue n)) = 2 / 3 := by
    have h := locCoeff_modelMode_dirichlet zero_lt_one (Nat.succ_pos n)
      (lam := dirichletEigenvalue n) (by dsimp [dirichletEigenvalue]; rw [div_one])
    rwa [mul_one] at h
  rw [hmod]
  norm_num

/-- Benchmark operator from Equation `(eqn:p)` (`main.tex`, line 51) and Section 6 Setup 1
(`main.tex`, line 465) on `[0, 1]`: `p(x) = tanh(40 x - 10) + 1.1`, `w ≡ 1`, `q ≡ 0`. -/
def tanhMetricOp : SturmLiouville.RegularOperator 0 1 where
  p := fun x ↦ Real.tanh (40 * x - 10) + 1.1
  w := fun _ ↦ 1
  q := fun _ ↦ 0
  hab := zero_lt_one
  hp_cont := by
    simp_rw [Real.tanh_eq]
    exact (Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun x ↦
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne') continuous_const).continuousOn
  hw_cont := continuousOn_const
  hq_cont := continuousOn_const
  hp_pos := fun x _ ↦ by linarith [Real.neg_one_lt_tanh (40 * x - 10)]
  hw_pos := fun _ _ ↦ zero_lt_one
  hq_nonneg := fun _ _ ↦ le_rfl

/-- Diffusion coefficient `p(x) = tanh(40 x - 10) + 1.1` of `tanhMetricOp`. -/
theorem tanhMetricOp_p (x : ℝ) : tanhMetricOp.p x = Real.tanh (40 * x - 10) + 1.1 := by rfl

/-- Weight coefficient `w ≡ 1` of `tanhMetricOp`. -/
theorem tanhMetricOp_w (x : ℝ) : tanhMetricOp.w x = 1 := by rfl

/-- Potential coefficient `q ≡ 0` of `tanhMetricOp`. -/
theorem tanhMetricOp_q (x : ℝ) : tanhMetricOp.q x = 0 := by rfl

/-- Benchmark operator from Section 6 (`main.tex`, lines 468–475) on `[0, L]` (`0 < L`):
`p(x) = tanh(40 x / L - c) + 1.1`, `w(x) = 1`, `q(x) = 2 + sin(2π x)`. -/
def benchmarkTanhSinOp (L c : ℝ) (hL : 0 < L) : SturmLiouville.RegularOperator 0 L where
  p := fun x ↦ Real.tanh (40 * x / L - c) + 1.1
  w := fun _ ↦ 1
  q := fun x ↦ 2 + Real.sin (2 * Real.pi * x)
  hab := hL
  hp_cont := by
    simp_rw [Real.tanh_eq]
    exact (Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun x ↦
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne') continuous_const).continuousOn
  hw_cont := continuousOn_const
  hq_cont := (continuous_const.add (Real.continuous_sin.comp
    (continuous_const.mul continuous_id))).continuousOn
  hp_pos := fun x _ ↦ by linarith [Real.neg_one_lt_tanh (40 * x / L - c)]
  hw_pos := fun _ _ ↦ zero_lt_one
  hq_nonneg := fun x _ ↦ by linarith [Real.neg_one_le_sin (2 * Real.pi * x)]

section ScaledDirichletWitnesses

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Scaled constant-coefficient Dirichlet operator `-(ε u'')` on `[0, 1]` (`0 < ε`). -/
def dirichletScaledOp (ε : ℝ) (hε : 0 < ε) : SturmLiouville.RegularOperator 0 1 where
  p := fun _ ↦ ε
  w := fun _ ↦ 1
  q := fun _ ↦ 0
  hab := zero_lt_one
  hp_cont := continuousOn_const
  hw_cont := continuousOn_const
  hq_cont := continuousOn_const
  hp_pos := fun _ _ ↦ hε
  hw_pos := fun _ _ ↦ zero_lt_one
  hq_nonneg := fun _ _ ↦ le_rfl

/-- Diffusion coefficient `p ≡ ε` of `dirichletScaledOp ε hε`. -/
theorem dirichletScaledOp_p (ε : ℝ) (hε : 0 < ε) :
    (dirichletScaledOp ε hε).p = fun _ ↦ ε := by rfl

/-- Weight coefficient `w ≡ 1` of `dirichletScaledOp ε hε`. -/
theorem dirichletScaledOp_w (ε : ℝ) (hε : 0 < ε) :
    (dirichletScaledOp ε hε).w = fun _ ↦ 1 := by rfl

/-- Potential coefficient `q ≡ 0` of `dirichletScaledOp ε hε`. -/
theorem dirichletScaledOp_q (ε : ℝ) (hε : 0 < ε) :
    (dirichletScaledOp ε hε).q = fun _ ↦ 0 := by rfl

/-- Minimum diffusion coefficient `(dirichletScaledOp ε hε).pMin = ε`. -/
theorem dirichletScaledOp_pMin (ε : ℝ) (hε : 0 < ε) :
    (dirichletScaledOp ε hε).pMin = ε := by rfl

/-- Identification `dirichletScaledOp 1 zero_lt_one = constLaplacianOp 0 1 zero_lt_one`. -/
theorem dirichletScaledOp_one_eq :
    dirichletScaledOp 1 zero_lt_one = SturmLiouville.constLaplacianOp 0 1 zero_lt_one := by rfl

private lemma exists_dirichletScaledOp_mode (ε : ℝ) (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    let op := dirichletScaledOp ε hε
    ∃ U : SturmLiouville.IntervalW120 0 1,
      (∀ x ∈ Icc 0 1,
        repFn op.hab U x = Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi * x)) ∧
      IsWeakEigenpair op (ε * ((m : ℝ) * Real.pi) ^ 2) U ∧
      ‖op.valueWeightedL U‖ = 1 := by
  intro op
  let k : ℝ := (m : ℝ) * Real.pi
  let lam : ℝ := ε * k ^ 2
  let u : ℝ → ℝ := fun x ↦ Real.sqrt 2 * Real.sin (k * x)
  let u₁ : ℝ → ℝ := fun x ↦ ε * Real.sqrt 2 * k * Real.cos (k * x)
  let g : ℝ → ℝ := fun x ↦ lam * u x
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hm
  have hk_pos : 0 < k := mul_pos hm_pos Real.pi_pos
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (continuous_const.mul (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
  have hu_deriv : ∀ x ∈ Icc 0 1, HasDerivWithinAt u (u₁ x / op.p x) (Icc 0 1) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ ↦ k * s) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have h2 := ((Real.hasDerivAt_sin (k * x)).comp x h1).const_mul (Real.sqrt 2)
    refine h2.hasDerivWithinAt.congr_deriv ?_
    dsimp only [u₁]
    rw [dirichletScaledOp_p]
    field_simp [hε.ne']
  have hu₁_deriv : ∀ x ∈ Icc 0 1,
      HasDerivWithinAt u₁ (op.q x * u x - op.w x * g x) (Icc 0 1) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ ↦ k * s) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have h2 := ((Real.hasDerivAt_cos (k * x)).comp x h1).const_mul (ε * Real.sqrt 2 * k)
    refine h2.hasDerivWithinAt.congr_deriv ?_
    dsimp only [u, g, lam]
    rw [dirichletScaledOp_q, dirichletScaledOp_w]
    ring
  have hua : u 0 = 0 := by simp [u]
  have hub : u 1 = 0 := by
    simp only [u, k, mul_one, mul_eq_zero]
    exact Or.inr (Real.sin_nat_mul_pi m)
  obtain ⟨U, hrep, hval_ae, -, hsol⟩ :=
    op.solutionMap_eq_of_quasiDeriv hg_cont hu_deriv hu₁_deriv hua hub
  have hrep_fn : ∀ x ∈ Icc 0 1, repFn op.hab U x = u x := fun x hx ↦ by
    rw [repFn_apply, projIcc_of_mem op.hab.le hx]
    exact hrep x hx
  have hnorm_sq : ‖op.valueWeightedL U‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, op.inner_weightedL2_eq_integral]
    have hae : (fun x ↦ op.valueWeightedL U x * op.valueWeightedL U x * op.w x) =ᵐ[
        volume.restrict (Ioo 0 1)] fun x ↦ u x ^ 2 := by
      filter_upwards [op.coeFn_valueWeightedL_ae U, hval_ae] with x h1 h2
      rw [h1, h2, dirichletScaledOp_w, mul_one, sq]
    rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    let F : ℝ → ℝ := fun x ↦ x - Real.sin (2 * k * x) / (2 * k)
    have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (u x ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * k * s) (2 * k) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * k)
      have hsin := ((Real.hasDerivAt_sin (2 * k * x)).comp x h1).div_const (2 * k)
      refine ((hasDerivAt_id x).sub hsin).congr_deriv ?_
      have hcos : Real.cos (2 * k * x) = 1 - 2 * Real.sin (k * x) ^ 2 := by
        rw [show 2 * k * x = 2 * (k * x) by ring, Real.cos_two_mul_eq_one_sub]
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      field_simp [hk_pos.ne']
      linarith
    have hcont_u2 : ContinuousOn (fun x ↦ u x ^ 2) (uIcc 0 1) :=
      ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).pow 2).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont_u2.intervalIntegrable]
    have hF1 : F 1 = 1 := by
      dsimp only [F]
      have hsin1 : Real.sin (2 * k * 1) = 0 := by
        have harg : 2 * k * 1 = ((2 * m : ℕ) : ℝ) * Real.pi := by
          dsimp only [k]; push_cast; ring
        rw [harg, Real.sin_nat_mul_pi]
      rw [hsin1, zero_div, sub_zero]
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF1, hF0, sub_zero]
  have hnorm : ‖op.valueWeightedL U‖ = 1 := by
    nlinarith [norm_nonneg (op.valueWeightedL U)]
  have hU_ne : U ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have htoW : op.toWeightedL2 g hg_cont = lam • op.valueWeightedL U := by
    apply Lp.ext
    refine (op.coeFn_toWeightedL2_ae hg_cont).trans ((op.ae_weightedMeasure_iff).mpr ?_)
    have hsmul : (⇑(lam • op.valueWeightedL U)) =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ lam * op.valueWeightedL U x := by
      filter_upwards [(Measure.absolutelyContinuous_of_le_smul
        op.volume_restrict_le_smul_weightedMeasure).ae_eq
        (Lp.coeFn_smul lam (op.valueWeightedL U))] with x hx
      exact hx
    filter_upwards [hsmul, op.coeFn_valueWeightedL_ae U, hval_ae] with x h1 h2 h3
    rw [h1, h2, h3]
  have heig : IsWeakEigenpair op lam U := by
    rw [isWeakEigenpair_iff]
    refine ⟨hU_ne, fun v ↦ ?_⟩
    have heq := op.apply_solutionMap (op.toWeightedL2 g hg_cont) v
    rw [← hsol] at heq
    rw [heq, htoW, real_inner_smul_left]
  exact ⟨U, hrep_fn, heig, hnorm⟩

private lemma inner_valueWeightedL_eq_zero_of_ne {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    {lam₁ lam₂ : ℝ} {u₁ u₂ : SturmLiouville.IntervalW120 0 L}
    (h1 : IsWeakEigenpair op lam₁ u₁) (h2 : IsWeakEigenpair op lam₂ u₂)
    (hne : lam₁ ≠ lam₂) :
    ⟪op.valueWeightedL u₁, op.valueWeightedL u₂⟫_ℝ = 0 := by
  have he1 := ((isWeakEigenpair_iff _ _ _).mp h1).2 u₂
  have he2 := ((isWeakEigenpair_iff _ _ _).mp h2).2 u₁
  rw [op.energyForm_comm u₂ u₁, real_inner_comm] at he2
  have hprod : (lam₁ - lam₂) * ⟪op.valueWeightedL u₁, op.valueWeightedL u₂⟫_ℝ = 0 := by
    linarith
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)

private lemma inner_valueWeightedL_pos_of_pos {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    {u₁ u₂ : SturmLiouville.IntervalW120 0 L}
    (h1 : ∀ x ∈ Ioo 0 L, 0 < repFn op.hab u₁ x)
    (h2 : ∀ x ∈ Ioo 0 L, 0 < repFn op.hab u₂ x) :
    0 < ⟪op.valueWeightedL u₁, op.valueWeightedL u₂⟫_ℝ := by
  rw [op.inner_weightedL2_eq_integral]
  have hae : (fun x ↦ op.valueWeightedL u₁ x * op.valueWeightedL u₂ x * op.w x) =ᵐ[
      volume.restrict (Ioo 0 L)]
      fun x ↦ repFn op.hab u₁ x * repFn op.hab u₂ x * op.w x := by
    filter_upwards [op.coeFn_valueWeightedL_ae u₁, repFn_value_ae op.hab u₁,
      op.coeFn_valueWeightedL_ae u₂, repFn_value_ae op.hab u₂] with x ha1 hb1 ha2 hb2
    rw [ha1, hb1, ha2, hb2]
  rw [integral_congr_ae hae]
  have hint :
      IntegrableOn (fun x ↦ repFn op.hab u₁ x * repFn op.hab u₂ x * op.w x) (Ioo 0 L) :=
    (((continuousOn_repFn op.hab u₁).mul (continuousOn_repFn op.hab u₂)).mul
      op.hw_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      0 ≤ repFn op.hab u₁ x * repFn op.hab u₂ x * op.w x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (mul_nonneg (h1 x hx).le (h2 x hx).le)
      (op.hw_pos x (Ioo_subset_Icc_self hx)).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsup : Ioo 0 L ⊆
      Function.support (fun x ↦ repFn op.hab u₁ x * repFn op.hab u₂ x * op.w x) ∩
        Ioo 0 L :=
    fun x hx ↦ ⟨Function.mem_support.mpr
      (mul_pos (mul_pos (h1 x hx) (h2 x hx)) (op.hw_pos x (Ioo_subset_Icc_self hx))).ne',
      hx⟩
  exact lt_of_lt_of_le (by simp [op.hab]) (measure_mono hsup)

/-- Exact first eigenvalue `eigval 0 = ε π²` of `dirichletScaledOp ε hε` for any strictly
monotone spectral basis `(basis, eigval, eigvec)`. -/
theorem dirichletScaledOp_eigval_zero (ε : ℝ) (hε : 0 < ε)
    (basis : HilbertBasis ℕ ℝ (dirichletScaledOp ε hε).WeightedL2)
    {eigval : ℕ → ℝ} {eigvec : ℕ → SturmLiouville.IntervalW120 0 1}
    (hstrict : StrictMono eigval)
    (hval : ∀ n, (dirichletScaledOp ε hε).valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair (dirichletScaledOp ε hε) (eigval n) (eigvec n)) :
    eigval 0 = ε * Real.pi ^ 2 := by
  let op := dirichletScaledOp ε hε
  obtain ⟨U₀, hU₀_rep, hU₀_eig, -⟩ := exists_dirichletScaledOp_mode ε hε (m := 1) le_rfl
  simp only [Nat.cast_one, one_mul] at hU₀_rep hU₀_eig
  obtain ⟨φ₁, hφ₁_eig, -, hφ₁_pos, -⟩ :=
    exists_pos_first_eigenfunction op basis hstrict hval heig
  have hU₀_pos : ∀ x ∈ Ioo 0 1, 0 < repFn op.hab U₀ x := fun x hx ↦ by
    rw [hU₀_rep x (Ioo_subset_Icc_self hx)]
    exact mul_pos (Real.sqrt_pos.mpr zero_lt_two)
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
        (mul_lt_of_lt_one_right Real.pi_pos hx.2))
  have hinter : 0 < ⟪op.valueWeightedL U₀, op.valueWeightedL φ₁⟫_ℝ :=
    inner_valueWeightedL_pos_of_pos op hU₀_pos hφ₁_pos
  by_contra hne
  exact hinter.ne' (inner_valueWeightedL_eq_zero_of_ne op hU₀_eig hφ₁_eig (Ne.symm hne))

/-- Exact second eigenvalue `eigval 1 = 4 ε π²` of `dirichletScaledOp ε hε` for any strictly
monotone spectral basis `(basis, eigval, eigvec)`. -/
theorem dirichletScaledOp_eigval_one (ε : ℝ) (hε : 0 < ε)
    (basis : HilbertBasis ℕ ℝ (dirichletScaledOp ε hε).WeightedL2)
    {eigval : ℕ → ℝ} {eigvec : ℕ → SturmLiouville.IntervalW120 0 1}
    (hstrict : StrictMono eigval)
    (hval : ∀ n, (dirichletScaledOp ε hε).valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair (dirichletScaledOp ε hε) (eigval n) (eigvec n)) :
    eigval 1 = 4 * ε * Real.pi ^ 2 := by
  let op := dirichletScaledOp ε hε
  have h0 : eigval 0 = ε * Real.pi ^ 2 :=
    dirichletScaledOp_eigval_zero ε hε basis hstrict hval heig
  obtain ⟨U₀, hU₀_rep, hU₀_eig, -⟩ := exists_dirichletScaledOp_mode ε hε (m := 1) le_rfl
  simp only [Nat.cast_one, one_mul] at hU₀_rep hU₀_eig
  obtain ⟨U₁, -, hU₁_eig, hU₁_norm⟩ := exists_dirichletScaledOp_mode ε hε (m := 2) (by omega)
  have hU₁_lam : ε * ((2 : ℕ) * Real.pi) ^ 2 = 4 * ε * Real.pi ^ 2 := by
    push_cast; ring
  rw [hU₁_lam] at hU₁_eig
  have hle : eigval 1 ≤ 4 * ε * Real.pi ^ 2 := by
    by_contra hgt
    push Not at hgt
    have hne : ∀ n : ℕ, eigval n ≠ 4 * ε * Real.pi ^ 2 := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
        rw [h0]
        nlinarith
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        exact (lt_of_lt_of_le hgt (hstrict.monotone hn1)).ne'
    have hrepr : ∀ n : ℕ, basis.repr (op.valueWeightedL U₁) n = 0 := fun n ↦ by
      rw [basis.repr_apply_apply, ← hval n]
      exact inner_valueWeightedL_eq_zero_of_ne op (heig n) hU₁_eig (hne n)
    have hsum1 : HasSum (fun n ↦ basis.repr (op.valueWeightedL U₁) n ^ 2)
        (‖op.valueWeightedL U₁‖ ^ 2) := by
      have h := basis.hasSum_inner_mul_inner (op.valueWeightedL U₁) (op.valueWeightedL U₁)
      rw [real_inner_self_eq_norm_sq] at h
      refine h.congr_fun fun n ↦ ?_
      have h1 : ⟪op.valueWeightedL U₁, basis n⟫_ℝ = basis.repr (op.valueWeightedL U₁) n := by
        rw [real_inner_comm, basis.repr_apply_apply]
      have h2 : ⟪basis n, op.valueWeightedL U₁⟫_ℝ = basis.repr (op.valueWeightedL U₁) n :=
        (basis.repr_apply_apply (op.valueWeightedL U₁) n).symm
      rw [h1, h2, sq]
    simp_rw [hrepr, zero_pow two_ne_zero] at hsum1
    have h0sq := hsum1.unique hasSum_zero
    rw [hU₁_norm, one_pow] at h0sq
    exact one_ne_zero h0sq
  have hge : 4 * ε * Real.pi ^ 2 ≤ eigval 1 := by
    by_contra hlt
    push Not at hlt
    have horth : ⟪op.valueWeightedL U₀, op.valueWeightedL (eigvec 1)⟫_ℝ = 0 :=
      inner_valueWeightedL_eq_zero_of_ne op hU₀_eig (heig 1)
        (by rw [← h0]; exact (hstrict zero_lt_one).ne)
    have hU₀_pos : ∀ x ∈ Ioo 0 1, 0 < repFn op.hab U₀ x := fun x hx ↦ by
      rw [hU₀_rep x (Ioo_subset_Icc_self hx)]
      exact mul_pos (Real.sqrt_pos.mpr zero_lt_two)
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
          (mul_lt_of_lt_one_right Real.pi_pos hx.2))
    have hz₀ : ∃ z₀ ∈ Ioo 0 1, repFn op.hab (eigvec 1) z₀ = 0 := by
      by_contra hno
      push Not at hno
      have hmid : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
      have hcont := continuousOn_repFn op.hab (eigvec 1)
      rcases lt_or_gt_of_ne (hno (1 / 2) hmid) with hneg | hpos1
      · have hall : ∀ x ∈ Ioo 0 1, 0 < repFn op.hab (-eigvec 1) x := fun x hx ↦ by
          rw [repFn_neg, neg_pos]
          by_contra hx0
          push Not at hx0
          have hxpos : 0 < repFn op.hab (eigvec 1) x :=
            lt_of_le_of_ne hx0 (Ne.symm (hno x hx))
          have h0_mem : (0 : ℝ) ∈ uIcc (repFn op.hab (eigvec 1) (1 / 2))
              (repFn op.hab (eigvec 1) x) :=
            Icc_subset_uIcc ⟨hneg.le, hxpos.le⟩
          have hsub : uIcc (1 / 2 : ℝ) x ⊆ Ioo 0 1 :=
            ordConnected_Ioo.uIcc_subset hmid hx
          obtain ⟨z, hz, hz_eq⟩ := intermediate_value_uIcc
            (hcont.mono (hsub.trans Ioo_subset_Icc_self)) h0_mem
          exact hno z (hsub hz) hz_eq
        have hinter := inner_valueWeightedL_pos_of_pos op hU₀_pos hall
        rw [op.valueWeightedL.map_neg, inner_neg_right, horth, neg_zero] at hinter
        exact lt_irrefl 0 hinter
      · have hall : ∀ x ∈ Ioo 0 1, 0 < repFn op.hab (eigvec 1) x := fun x hx ↦ by
          by_contra hx0
          push Not at hx0
          have hxneg : repFn op.hab (eigvec 1) x < 0 := lt_of_le_of_ne hx0 (hno x hx)
          have h0_mem : (0 : ℝ) ∈ uIcc (repFn op.hab (eigvec 1) x)
              (repFn op.hab (eigvec 1) (1 / 2)) :=
            Icc_subset_uIcc ⟨hxneg.le, hpos1.le⟩
          have hsub : uIcc x (1 / 2 : ℝ) ⊆ Ioo 0 1 :=
            ordConnected_Ioo.uIcc_subset hx hmid
          obtain ⟨z, hz, hz_eq⟩ := intermediate_value_uIcc
            (hcont.mono (hsub.trans Ioo_subset_Icc_self)) h0_mem
          exact hno z (hsub hz) hz_eq
        exact (inner_valueWeightedL_pos_of_pos op hU₀_pos hall).ne' horth
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := hz₀
    obtain ⟨v₁, -, hv₁⟩ := op.isSturmLiouvilleSolOn_of_weakEigenpair
      ((isWeakEigenpair_iff _ _ _).mp (heig 1)).2
    simp_rw [← repFn_def] at hv₁
    have hq_eq : (fun x ↦ eigval 1 * op.w x - op.q x) = fun _ ↦ eigval 1 := by
      ext x; rw [dirichletScaledOp_w, dirichletScaledOp_q]; ring
    rw [dirichletScaledOp_p, hq_eq] at hv₁
    have hne1 : ∃ t ∈ Icc (0 : ℝ) 1, repFn op.hab (eigvec 1) t ≠ 0 :=
      exists_repFn_ne_zero_of_ne_zero op ((isWeakEigenpair_iff _ _ _).mp (heig 1)).1
    let sin2 : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x)
    let sin2₁ : ℝ → ℝ := fun x ↦ ε * (2 * Real.pi) * Real.cos (2 * Real.pi * x)
    have hsin2 : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ε) (fun _ ↦ 4 * ε * Real.pi ^ 2)
        sin2 sin2₁ (Icc 0 1) := by
      rw [ODE.isSturmLiouvilleSolOn_iff]
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      refine ⟨hε, ?_, ?_⟩
      · refine ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h1).hasDerivWithinAt.congr_deriv
          ?_
        dsimp only [sin2₁]; field_simp [hε.ne']
      · refine (((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t h1).const_mul
          (ε * (2 * Real.pi))).hasDerivWithinAt.congr_deriv ?_
        dsimp only [sin2]; ring
    rcases le_total z₀ (1 / 2) with hz_le | hz_ge
    · have hsub : Icc 0 z₀ ⊆ Icc 0 1 := Icc_subset_Icc_right hz₀.2.le
      have hne_sub : ∃ t₀ ∈ Icc 0 z₀,
          eigval 1 < 4 * ε * Real.pi ^ 2 ∧ repFn op.hab (eigvec 1) t₀ ≠ 0 := by
        by_contra hno
        push Not at hno
        have hzero_sub : ∀ t ∈ Icc 0 z₀, repFn op.hab (eigvec 1) t = 0 := fun t ht ↦ by
          by_contra ht0
          exact ht0 (hno t ht hlt)
        have h0_sub : (0 : ℝ) ∈ Icc 0 z₀ := left_mem_Icc.mpr hz₀.1.le
        have hderiv1 : HasDerivWithinAt (repFn op.hab (eigvec 1)) (v₁ 0 / ε) (Icc 0 z₀) 0 :=
          (hv₁.hasDerivWithinAt_left (left_mem_Icc.mpr zero_le_one)).mono hsub
        have hderiv2 : HasDerivWithinAt (repFn op.hab (eigvec 1)) 0 (Icc 0 z₀) 0 :=
          (hasDerivWithinAt_const 0 (Icc 0 z₀) (0 : ℝ)).congr hzero_sub (hzero_sub 0 h0_sub)
        have hdiv0 : v₁ 0 / ε = 0 :=
          (uniqueDiffOn_Icc hz₀.1 0 h0_sub).eq_deriv (Icc 0 z₀) hderiv1 hderiv2
        have hv0 : v₁ 0 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hε.ne'
        exact ODE.quasiDeriv_ne_zero_of_eq_zero continuousOn_const continuousOn_const hv₁ hne1
          (left_mem_Icc.mpr zero_le_one) (repFn_left op.hab (eigvec 1)) hv0
      obtain ⟨t, ht, hsin_zero⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hz₀.1
        continuousOn_const continuousOn_const continuousOn_const continuousOn_const
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ hlt.le) (hv₁.mono hsub) (hsin2.mono hsub)
        (repFn_left op.hab (eigvec 1)) hz₀_eq hne_sub
      have ht_pos : 0 < 2 * Real.pi * t := mul_pos (mul_pos zero_lt_two Real.pi_pos) ht.1
      have ht_lt : 2 * Real.pi * t < Real.pi := by nlinarith [ht.2, Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt).ne' hsin_zero
    · have hsub : Icc z₀ 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hz₀.1.le
      have hne_sub : ∃ t₀ ∈ Icc z₀ 1,
          eigval 1 < 4 * ε * Real.pi ^ 2 ∧ repFn op.hab (eigvec 1) t₀ ≠ 0 := by
        by_contra hno
        push Not at hno
        have hzero_sub : ∀ t ∈ Icc z₀ 1, repFn op.hab (eigvec 1) t = 0 := fun t ht ↦ by
          by_contra ht0
          exact ht0 (hno t ht hlt)
        have h1_sub : (1 : ℝ) ∈ Icc z₀ 1 := right_mem_Icc.mpr hz₀.2.le
        have hderiv1 : HasDerivWithinAt (repFn op.hab (eigvec 1)) (v₁ 1 / ε) (Icc z₀ 1) 1 :=
          (hv₁.hasDerivWithinAt_left (right_mem_Icc.mpr zero_le_one)).mono hsub
        have hderiv2 : HasDerivWithinAt (repFn op.hab (eigvec 1)) 0 (Icc z₀ 1) 1 :=
          (hasDerivWithinAt_const 1 (Icc z₀ 1) (0 : ℝ)).congr hzero_sub (hzero_sub 1 h1_sub)
        have hdiv0 : v₁ 1 / ε = 0 :=
          (uniqueDiffOn_Icc hz₀.2 1 h1_sub).eq_deriv (Icc z₀ 1) hderiv1 hderiv2
        have hv1 : v₁ 1 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hε.ne'
        exact ODE.quasiDeriv_ne_zero_of_eq_zero continuousOn_const continuousOn_const hv₁ hne1
          (right_mem_Icc.mpr zero_le_one) (repFn_right op.hab (eigvec 1)) hv1
      obtain ⟨t, ht, hsin_zero⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hz₀.2
        continuousOn_const continuousOn_const continuousOn_const continuousOn_const
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ hlt.le) (hv₁.mono hsub) (hsin2.mono hsub)
        hz₀_eq (repFn_right op.hab (eigvec 1)) hne_sub
      have ht_gt : -Real.pi < 2 * Real.pi * t - 2 * Real.pi := by nlinarith [ht.1, Real.pi_pos]
      have ht_neg : 2 * Real.pi * t - 2 * Real.pi < 0 := by nlinarith [ht.2, Real.pi_pos]
      have hneg_sin : sin2 t < 0 := by
        dsimp only [sin2]
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt ht_neg ht_gt
      exact hneg_sin.ne hsin_zero
  exact le_antisymm hle hge

private lemma dirichletScaledOp_iteratedLandscape_one (ε : ℝ) (hε : 0 < ε) :
    let op := dirichletScaledOp ε hε
    let ellTilde := iteratedLandscape op 1
    (∀ x ∈ Icc 0 1, repFn op.hab ellTilde x = x * (1 - x) / (2 * ε)) ∧
      IsWeakDomainPair op 1 (op.valueWeightedL ellTilde) op.constOneWeightedL2 ∧
      ‖op.valueWeightedL ellTilde‖ = (2 * ε * Real.sqrt 30)⁻¹ := by
  intro op ellTilde
  let u : ℝ → ℝ := fun x ↦ x * (1 - x) / (2 * ε)
  let u₁ : ℝ → ℝ := fun x ↦ (1 - 2 * x) / 2
  let g : ℝ → ℝ := fun _ ↦ 1
  have hu_deriv : ∀ x ∈ Icc 0 1, HasDerivWithinAt u (u₁ x / op.p x) (Icc 0 1) x := by
    intro x _
    refine ((((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).div_const
      (2 * ε)).hasDerivWithinAt (s := Icc 0 1)).congr_deriv ?_
    dsimp only [u₁]
    simp only [Pi.sub_apply, id_eq]
    rw [dirichletScaledOp_p]
    ring
  have hu₁_deriv : ∀ x ∈ Icc 0 1,
      HasDerivWithinAt u₁ (op.q x * u x - op.w x * g x) (Icc 0 1) x := by
    intro x _
    refine ((((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2)).div_const
      2).hasDerivWithinAt (s := Icc 0 1)).congr_deriv ?_
    dsimp only [g]
    rw [dirichletScaledOp_q, dirichletScaledOp_w]
    ring
  have hua : u 0 = 0 := by simp [u]
  have hub : u 1 = 0 := by simp [u]
  obtain ⟨U, hrep, hval_ae, -, hsol⟩ :=
    op.solutionMap_eq_of_quasiDeriv continuousOn_const hu_deriv hu₁_deriv hua hub
  have hU : U = ellTilde := by
    dsimp only [ellTilde]
    rw [hsol, iteratedLandscape_def, Nat.sub_self, Function.iterate_zero_apply]
    congr 1
  subst hU
  refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · rw [repFn_apply, projIcc_of_mem op.hab.le hx]
    exact hrep x hx
  · rw [isWeakDomainPair_iff_eq_iterate, valueWeightedL_iteratedLandscape op le_rfl]
  · have hnorm_sq : ‖op.valueWeightedL ellTilde‖ ^ 2 = ((2 * ε * Real.sqrt 30)⁻¹) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, op.inner_weightedL2_eq_integral]
      have hae : (fun x ↦ op.valueWeightedL ellTilde x * op.valueWeightedL ellTilde x * op.w x)
          =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ u x ^ 2 := by
        filter_upwards [op.coeFn_valueWeightedL_ae ellTilde, hval_ae] with x h1 h2
        rw [h1, h2, dirichletScaledOp_w, mul_one, sq]
      rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      let F : ℝ → ℝ := fun x ↦ (x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5) / (4 * ε ^ 2)
      have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (u x ^ 2) x := by
        intro x _
        have hx3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
          refine ((hasDerivAt_pow 3 x).div_const 3).congr_deriv ?_
          norm_num
        have hx4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 2) (2 * x ^ 3) x := by
          refine ((hasDerivAt_pow 4 x).div_const 2).congr_deriv ?_
          norm_num; ring
        have hx5 : HasDerivAt (fun t : ℝ ↦ t ^ 5 / 5) (x ^ 4) x := by
          refine ((hasDerivAt_pow 5 x).div_const 5).congr_deriv ?_
          norm_num
        refine (((hx3.sub hx4).add hx5).div_const (4 * ε ^ 2)).congr_deriv ?_
        dsimp only [u]
        field_simp [hε.ne']
        ring
      have hcont : ContinuousOn (fun x ↦ u x ^ 2) (uIcc 0 1) :=
        (((continuous_id.mul (continuous_const.sub continuous_id)).div_const
          (2 * ε)).pow 2).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable]
      have hF1 : F 1 = 1 / (120 * ε ^ 2) := by dsimp only [F]; ring
      have hF0 : F 0 = 0 := by dsimp only [F]; ring
      rw [hF1, hF0, sub_zero, inv_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30), one_div]
      ring
    nlinarith [norm_nonneg (op.valueWeightedL ellTilde),
      inv_nonneg.mpr (mul_nonneg (mul_nonneg zero_le_two hε.le) (Real.sqrt_nonneg 30))]

private lemma dirichletScaledOp_inner_U0_constOne (ε : ℝ) (hε : 0 < ε) :
    let op := dirichletScaledOp ε hε
    ∃ U₀ : SturmLiouville.IntervalW120 0 1,
      (∀ x ∈ Icc 0 1, repFn op.hab U₀ x = Real.sqrt 2 * Real.sin (Real.pi * x)) ∧
      IsWeakEigenpair op (ε * Real.pi ^ 2) U₀ ∧
      ‖op.valueWeightedL U₀‖ = 1 ∧
      ⟪op.valueWeightedL U₀, op.constOneWeightedL2⟫_ℝ = 2 * Real.sqrt 2 / Real.pi := by
  intro op
  obtain ⟨U₀, hrep, heig, hnorm⟩ := exists_dirichletScaledOp_mode ε hε (m := 1) le_rfl
  simp only [Nat.cast_one, one_mul] at hrep heig
  refine ⟨U₀, hrep, heig, hnorm, ?_⟩
  rw [op.inner_weightedL2_eq_integral]
  have hae : (fun x ↦ op.valueWeightedL U₀ x * op.constOneWeightedL2 x * op.w x) =ᵐ[
      volume.restrict (Ioo 0 1)] fun x ↦ Real.sqrt 2 * Real.sin (Real.pi * x) := by
    filter_upwards [op.coeFn_valueWeightedL_ae U₀, repFn_value_ae op.hab U₀,
      op.coeFn_toWeightedL2_ae_volume (g := fun _ ↦ 1) continuousOn_const,
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 hxI
    rw [h1, h2, hrep x (Ioo_subset_Icc_self hxI),
      SturmLiouville.RegularOperator.constOneWeightedL2_def, h3, dirichletScaledOp_w, mul_one,
      mul_one]
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun x ↦ -(Real.sqrt 2 / Real.pi) * Real.cos (Real.pi * x)
  have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.sqrt 2 * Real.sin (Real.pi * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    refine (((Real.hasDerivAt_cos (Real.pi * x)).comp x h1).const_mul
      (-(Real.sqrt 2 / Real.pi))).congr_deriv ?_
    field_simp [Real.pi_ne_zero]
  have hcont : ContinuousOn (fun x ↦ Real.sqrt 2 * Real.sin (Real.pi * x)) (uIcc 0 1) :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable]
  have hF1 : F 1 = Real.sqrt 2 / Real.pi := by
    dsimp only [F]; rw [mul_one, Real.cos_pi]; ring
  have hF0 : F 0 = -(Real.sqrt 2 / Real.pi) := by
    dsimp only [F]; rw [mul_zero, Real.cos_zero]; ring
  rw [hF1, hF0]
  ring

private lemma dirichletScaledOp_norm_proj0 (ε : ℝ) (hε : 0 < ε)
    (basis : HilbertBasis ℕ ℝ (dirichletScaledOp ε hε).WeightedL2)
    {eigval : ℕ → ℝ} {eigvec : ℕ → SturmLiouville.IntervalW120 0 1}
    (hstrict : StrictMono eigval)
    (hval : ∀ n, (dirichletScaledOp ε hε).valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair (dirichletScaledOp ε hε) (eigval n) (eigvec n)) :
    ‖eigenspaceProj (dirichletScaledOp ε hε) (eigval 0)
        (dirichletScaledOp ε hε).constOneWeightedL2‖ =
      2 * Real.sqrt 2 / Real.pi := by
  let op := dirichletScaledOp ε hε
  obtain ⟨U₀, -, hU₀_eig, hU₀_norm, hinner⟩ := dirichletScaledOp_inner_U0_constOne ε hε
  have h0 : eigval 0 = ε * Real.pi ^ 2 :=
    dirichletScaledOp_eigval_zero ε hε basis hstrict hval heig
  rw [h0, eigenspaceProj_eq_inner_smul op hU₀_norm rfl hU₀_eig op.constOneWeightedL2,
    hinner, norm_smul, hU₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma dirichletScaledOp_spectral_basis (ε : ℝ) (hε : 0 < ε) :
    let op := dirichletScaledOp ε hε
    ∃ (basis : HilbertBasis ℕ ℝ op.WeightedL2) (eigval : ℕ → ℝ)
      (eigvec : ℕ → SturmLiouville.IntervalW120 0 1),
      (∀ n, 0 < eigval n) ∧ StrictMono eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, op.valueWeightedL (eigvec n) = basis n) ∧
      (∀ n, IsWeakEigenpair op (eigval n) (eigvec n)) ∧
      (∀ f : op.WeightedL2, HasSum
        (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f)) ∧
      eigval 0 = ε * Real.pi ^ 2 ∧ eigval 1 = 4 * ε * Real.pi ^ 2 := by
  intro op
  obtain ⟨basis, eigval, eigvec, hpos, hstrict, htend, hval, heig, hsum⟩ :=
    exists_strictMono_spectral_basis op
  exact ⟨basis, eigval, eigvec, hpos, hstrict, htend, hval, heig, hsum,
    dirichletScaledOp_eigval_zero ε hε basis hstrict hval heig,
    dirichletScaledOp_eigval_one ε hε basis hstrict hval heig⟩

private lemma dirichletScaledOp_five_eighths_mem {ε : ℝ} (hε : 0 < ε) :
    (5 / (8 * ε * Real.pi ^ 2) : ℝ) ∈
      Ioo ((4 * ε * Real.pi ^ 2)⁻¹) ((ε * Real.pi ^ 2)⁻¹) := by
  rw [mem_Ioo]
  constructor
  · rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  · rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos Real.pi_pos]

/-- Joint Proposition 1 non-vacuity witness on `SturmLiouville.constLaplacianOp 0 1 zero_lt_one`:
exhibits one fixed spectral basis `(basis, eigval, eigvec)` and positive first eigenfunction
`φ₁` with `eigval 0 = π²`, `eigval 1 = 4 π²`, and for every `k ≥ 1`, exhibits `ellTilde`
satisfying all hypotheses and the literal conclusion of
`iteratedLandscape_sub_first_eigenfunction_le_of_one_le_pMin`. -/
theorem landscape_prop1_witness :
    let op := SturmLiouville.constLaplacianOp 0 1 zero_lt_one
    (∀ x ∈ Icc 0 1, op.w x = 1) ∧
      1 ≤ op.pMin ∧
      ∃ (basis : HilbertBasis ℕ ℝ op.WeightedL2) (eigval : ℕ → ℝ)
        (eigvec : ℕ → SturmLiouville.IntervalW120 0 1)
        (φ₁ : SturmLiouville.IntervalW120 0 1),
        (∀ n, 0 < eigval n) ∧ StrictMono eigval ∧ Tendsto eigval atTop atTop ∧
        (∀ n, op.valueWeightedL (eigvec n) = basis n) ∧
        (∀ n, IsWeakEigenpair op (eigval n) (eigvec n)) ∧ (∀ f : op.WeightedL2,
          HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f)) ∧
        IsWeakEigenpair op (eigval 0) φ₁ ∧
        ‖op.valueWeightedL φ₁‖ = 1 ∧
        (∀ x ∈ Ioo 0 1, 0 < repFn op.hab φ₁ x) ∧
        eigval 0 = Real.pi ^ 2 ∧
        eigval 1 = 4 * Real.pi ^ 2 ∧
        ∀ {k : ℕ}, 1 ≤ k →
          ∃ ellTilde : SturmLiouville.IntervalW120 0 1,
            IsWeakDomainPair op k (op.valueWeightedL ellTilde) op.constOneWeightedL2 ∧
            supNormOn 0 1
                (fun x ↦ ‖op.valueWeightedL ellTilde‖⁻¹ * repFn op.hab ellTilde x -
                  repFn op.hab φ₁ x) ≤
              2 * Real.sqrt (eigval 0) * 1 *
                ‖eigenspaceProj op (eigval 0) op.constOneWeightedL2‖⁻¹ *
                (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2) := by
  intro op
  have hw : ∀ x ∈ Icc 0 1, op.w x = 1 := fun _ _ ↦ rfl
  have hpMin : 1 ≤ op.pMin := by
    dsimp only [op]
    rw [← dirichletScaledOp_one_eq, dirichletScaledOp_pMin]
  obtain ⟨basis, eigval, eigvec, hpos, hstrict, htend, hval, heig, hsum, h0, h1⟩ :=
    dirichletScaledOp_spectral_basis 1 zero_lt_one
  rw [one_mul] at h0
  rw [mul_one] at h1
  obtain ⟨φ₁, hφ₁_eig, hφ₁_norm, hφ₁_pos, -⟩ :=
    exists_pos_first_eigenfunction op basis hstrict hval heig
  refine ⟨hw, hpMin, basis, eigval, eigvec, φ₁, hpos, hstrict, htend, hval, heig, hsum,
    hφ₁_eig, hφ₁_norm, hφ₁_pos, h0, h1, fun {k} hk ↦ ?_⟩
  refine ⟨iteratedLandscape op k, ?_, ?_⟩
  · rw [isWeakDomainPair_iff_eq_iterate, valueWeightedL_iteratedLandscape op hk]
  · refine iteratedLandscape_sub_first_eigenfunction_le_of_one_le_pMin op hw hpMin basis hpos
      hstrict hval heig hsum hk ?_ hφ₁_eig hφ₁_norm hφ₁_pos
    rw [isWeakDomainPair_iff_eq_iterate, valueWeightedL_iteratedLandscape op hk]

/-- Joint Proposition 2 non-vacuity witness on `SturmLiouville.constLaplacianOp 0 1 zero_lt_one`
with `m = 0` and `t = 5 / (8 π²)`: exhibits one fixed spectral basis `(basis, eigval, eigvec)`
with `eigval 0 = π²`, `eigval 1 = 4 π²`, `t ∈ Ioo (eigval 1)⁻¹ (eigval 0)⁻¹`, and for every
`k ≥ 1`, exhibits `ellKT` satisfying `IsWeakScaledDomainPair` and the literal Proposition 2
inequality. -/
theorem landscape_prop2_witness :
    let op := SturmLiouville.constLaplacianOp 0 1 zero_lt_one
    let t : ℝ := 5 / (8 * Real.pi ^ 2)
    (∀ x ∈ Icc 0 1, op.w x = 1) ∧
      1 ≤ op.pMin ∧
      ∃ (basis : HilbertBasis ℕ ℝ op.WeightedL2) (eigval : ℕ → ℝ)
        (eigvec : ℕ → SturmLiouville.IntervalW120 0 1),
        (∀ n, 0 < eigval n) ∧ StrictMono eigval ∧ Tendsto eigval atTop atTop ∧
        (∀ n, op.valueWeightedL (eigvec n) = basis n) ∧
        (∀ n, IsWeakEigenpair op (eigval n) (eigvec n)) ∧ (∀ f : op.WeightedL2,
          HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f)) ∧
        eigval 0 = Real.pi ^ 2 ∧
        eigval 1 = 4 * Real.pi ^ 2 ∧
        t ∈ Ioo ((eigval 1)⁻¹) ((eigval 0)⁻¹) ∧
        ∀ {k : ℕ}, 1 ≤ k →
          ∃ ellKT : SturmLiouville.IntervalW120 0 1,
            IsWeakScaledDomainPair op t k (op.valueWeightedL ellKT) op.constOneWeightedL2 ∧
            supNormOn 0 1
                (fun x ↦ repFn op.hab ellKT x -
                  ∑ j ∈ Finset.range (0 + 1),
                    (t * eigval j)⁻¹ ^ k * basis.repr op.constOneWeightedL2 j *
                      repFn op.hab (eigvec j) x) ≤
              (1 / Real.sqrt t) * (1 / (t * eigval (0 + 1))) ^ ((k : ℝ) - 1 / 2) := by
  intro op t
  have hw : ∀ x ∈ Icc 0 1, op.w x = 1 := fun _ _ ↦ rfl
  have hpMin : 1 ≤ op.pMin := by
    dsimp only [op]
    rw [← dirichletScaledOp_one_eq, dirichletScaledOp_pMin]
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  obtain ⟨basis, eigval, eigvec, hpos, hstrict, htend, hval, heig, hsum, h0, h1⟩ :=
    dirichletScaledOp_spectral_basis 1 zero_lt_one
  rw [one_mul] at h0
  rw [mul_one] at h1
  have ht_mem : t ∈ Ioo ((eigval 1)⁻¹) ((eigval 0)⁻¹) := by
    rw [h0, h1]
    simpa only [mul_one, one_mul] using dirichletScaledOp_five_eighths_mem zero_lt_one
  refine ⟨hw, hpMin, basis, eigval, eigvec, hpos, hstrict, htend, hval, heig, hsum,
    h0, h1, ht_mem, fun {k} hk ↦ ?_⟩
  refine ⟨(t⁻¹) ^ k • iteratedLandscape op k, ?_, ?_⟩
  · rw [isWeakScaledDomainPair_iff_eq_iterate op ht_pos.ne', op.valueWeightedL.map_smul,
      valueWeightedL_iteratedLandscape op hk]
  · refine scaledIteratedLandscape_sub_partialSum_le_of_one_le_pMin op hw hpMin basis hpos hstrict
      hval heig hsum hk 0 ht_mem ?_
    rw [isWeakScaledDomainPair_iff_eq_iterate op ht_pos.ne', op.valueWeightedL.map_smul,
      valueWeightedL_iteratedLandscape op hk]

end ScaledDirichletWitnesses

end NonVacuityAndBenchmarks

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

/-- Smooth regular Sturm–Liouville operator on `[0, 1]` with `p ≡ 1`, `w(x) = (1 + x) ^ 2`, and
`q ≡ 0`. -/
def quadWeightOp : SturmLiouville.RegularOperator 0 1 where
  p := fun _ ↦ 1
  w := fun x ↦ (1 + x) ^ 2
  q := fun _ ↦ 0
  hab := zero_lt_one
  hp_cont := continuousOn_const
  hw_cont := ((continuous_const.add continuous_id).pow 2).continuousOn
  hq_cont := continuousOn_const
  hp_pos := fun _ _ ↦ zero_lt_one
  hw_pos := fun x hx ↦ sq_pos_of_pos (by linarith [hx.1])
  hq_nonneg := fun _ _ ↦ le_rfl

/-- **Erratum 1 counterexample (`main.tex`, line 77)**: on `quadWeightOp` (`p ≡ 1`,
`w(x) = (1 + x)^2`, `q ≡ 0` on `[0, 1]`), all standing regularity hypotheses hold,
`liouvilleLength quadWeightOp = 3 / 2`, and at the interior point
`y = 5 / 8 ∈ Ioo 0 (min 1 (liouvilleLength quadWeightOp))` (`x(5 / 8) = 1 / 2`), the literal
line-77 expression `(w(y) * p(x(y)))^{1/4} = √(13 / 8)` disagrees with
`liouvilleScale quadWeightOp y = √(3 / 2)` (`main.tex`, line 230). -/
theorem erratum_liouvilleScale_ne :
    ContDiffOn ℝ 2 quadWeightOp.p (Icc 0 1) ∧
    ContDiffOn ℝ 2 quadWeightOp.w (Icc 0 1) ∧
    liouvilleLength quadWeightOp = 3 / 2 ∧
    (5 / 8 : ℝ) ∈ Ioo 0 (min 1 (liouvilleLength quadWeightOp)) ∧
    liouvilleInv quadWeightOp (5 / 8) = 1 / 2 ∧
    (quadWeightOp.w (5 / 8) * quadWeightOp.p (liouvilleInv quadWeightOp (5 / 8))) ^
        ((1 : ℝ) / 4) ≠
      liouvilleScale quadWeightOp (5 / 8) := by
  have hw2 : ContDiffOn ℝ 2 quadWeightOp.w (Icc 0 1) :=
    ((contDiff_const.add contDiff_id).pow 2).contDiffOn
  have hcoord : ∀ x ∈ Icc (0 : ℝ) 1, liouvilleCoord quadWeightOp x = x + x ^ 2 / 2 := by
    intro x hx
    rw [liouvilleCoord_apply]
    have hcongr : ∫ s in (0 : ℝ)..x, Real.sqrt (quadWeightOp.w s / quadWeightOp.p s) =
        ∫ s in (0 : ℝ)..x, (1 + s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx.1] at hs
      have hs0 : 0 ≤ 1 + s := by linarith [hs.1]
      change Real.sqrt ((1 + s) ^ 2 / 1) = 1 + s
      rw [div_one, Real.sqrt_sq hs0]
    have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2) (1 + t) t := by
      intro t _
      have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
        norm_num
      exact (hasDerivAt_id' t).fun_add ht2
    have hcont : ContinuousOn (fun s : ℝ ↦ 1 + s) (uIcc 0 x) :=
      (continuous_const.add continuous_id).continuousOn
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable]
    ring
  have hB : liouvilleLength quadWeightOp = 3 / 2 := by
    rw [liouvilleLength_def, ← liouvilleCoord_apply, hcoord 1 (right_mem_Icc.mpr zero_le_one)]
    norm_num
  have hinv : liouvilleInv quadWeightOp (5 / 8) = 1 / 2 := by
    have hc : liouvilleCoord quadWeightOp (1 / 2) = 5 / 8 := by
      rw [hcoord (1 / 2) (by norm_num)]
      norm_num
    rw [← hc, liouvilleInv_liouvilleCoord quadWeightOp (by norm_num)]
  refine ⟨contDiffOn_const, hw2, hB, by rw [hB]; norm_num, hinv, ?_⟩
  rw [liouvilleScale_apply, hinv]
  change ((1 + 5 / 8 : ℝ) ^ 2 * 1) ^ ((1 : ℝ) / 4) ≠ ((1 + 1 / 2 : ℝ) ^ 2 * 1) ^ ((1 : ℝ) / 4)
  have hlt : ((1 + 1 / 2 : ℝ) ^ 2 * 1) ^ ((1 : ℝ) / 4) <
      ((1 + 5 / 8 : ℝ) ^ 2 * 1) ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  exact hlt.ne'

/-- Regular Sturm–Liouville operator on `[0, 1]` with `p ≡ 1`, `w ≡ 1`, `q ≡ 1`, giving
`B = 1` and constant Liouville potential `Q ≡ 1`. -/
def unitShiftOp : SturmLiouville.RegularOperator 0 1 where
  p := fun _ ↦ 1
  w := fun _ ↦ 1
  q := fun _ ↦ 1
  hab := zero_lt_one
  hp_cont := continuousOn_const
  hw_cont := continuousOn_const
  hq_cont := continuousOn_const
  hp_pos := fun _ _ ↦ zero_lt_one
  hw_pos := fun _ _ ↦ zero_lt_one
  hq_nonneg := fun _ _ ↦ zero_le_one

/-- **Erratum 2 counterexample (`main.tex`, lines 341, 345, 349, 388, 392, 400)**: on
`unitShiftOp` (`p ≡ 1, w ≡ 1, q ≡ 1` on `[0, 1]`), `B = 1` and `Q(y) = 1`, so
`I₂(y) = ∫_0^y Q(s) (∫_0^s Q(τ) dτ) ds = y² / 2`. At `y = 1`, the true `λ^{-3/2}` coefficient
`-I₂(1) + Q(0) + Q(1) = 3 / 2` differs from the printed `+I₂(1) + Q(0) + Q(1) = 5 / 2`, and the
true shift `smoothAsymptoticShift unitShiftOp = 1 / 2` differs from the printed `7 / 12`. -/
theorem erratum_nestedIntegral_coeff_ne :
    let B : ℝ := liouvilleLength unitShiftOp
    let Q : ℝ → ℝ := liouvillePotential unitShiftOp
    let I₁ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
    let I₂ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s * I₁ s
    B = 1 ∧ (∀ y : ℝ, Q y = 1) ∧
      -I₂ 1 + Q 0 + Q 1 ≠ I₂ 1 + Q 0 + Q 1 ∧
      smoothAsymptoticShift unitShiftOp = 1 / 2 := by
  have hB : liouvilleLength unitShiftOp = 1 := by
    rw [liouvilleLength_def]
    simp [unitShiftOp]
  have hQ : ∀ y : ℝ, liouvillePotential unitShiftOp y = 1 := by
    intro y
    rw [liouvillePotential_apply]
    have hf : liouvilleScale unitShiftOp = fun _ ↦ (1 : ℝ) := by
      ext z
      rw [liouvilleScale_apply]
      simp [unitShiftOp]
    rw [hf, iteratedDerivWithin_const]
    simp [unitShiftOp]
  have hQ_fn : liouvillePotential unitShiftOp = fun _ ↦ 1 := funext hQ
  have hI₁ : ∀ y : ℝ, (∫ s in (0 : ℝ)..y, liouvillePotential unitShiftOp s) = y := fun y ↦ by
    rw [hQ_fn]
    simp
  have hI₂ : ∀ y : ℝ, (∫ s in (0 : ℝ)..y,
      liouvillePotential unitShiftOp s *
        (∫ τ in (0 : ℝ)..s, liouvillePotential unitShiftOp τ)) = y ^ 2 / 2 := fun y ↦ by
    simp_rw [hQ_fn]
    simp
  refine ⟨hB, hQ, ?_, ?_⟩
  · dsimp only
    rw [hI₂ 1, hQ 0, hQ 1]
    norm_num
  · rw [smoothAsymptoticShift_def]
    dsimp only
    rw [hB]
    simp_rw [hI₂, hI₁, hQ]
    have hint1 : (∫ y in (0 : ℝ)..1, y ^ 2) = 1 / 3 := by
      rw [integral_pow]
      norm_num
    have hint2 : (∫ y in (0 : ℝ)..1, (-(y ^ 2 / 2) + 1 + 1)) = 11 / 6 := by
      have hcongr : (∫ y in (0 : ℝ)..1, (-(y ^ 2 / 2) + 1 + 1)) =
          ∫ y in (0 : ℝ)..1, ((2 : ℝ) - (1 / 2 : ℝ) * y ^ 2) :=
        intervalIntegral.integral_congr fun y _ ↦ by ring
      have hg_int : IntervalIntegrable (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) volume 0 1 :=
        ((continuous_pow 2).intervalIntegrable (a := (0 : ℝ)) (b := 1)).const_mul (1 / 2 : ℝ)
      have hsub := intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (2 : ℝ))
        (g := fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) intervalIntegrable_const hg_int
      have hmul : (∫ y in (0 : ℝ)..1, (1 / 2 : ℝ) * y ^ 2) =
          (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, y ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      rw [hcongr, hsub, hmul, hint1, intervalIntegral.integral_const]
      norm_num
    rw [hint1, hint2]
    norm_num

section ErratumThree

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- **Erratum 3 counterexample (`main.tex`, line 441)**: on `dirichletScaledOp (1 / 100)`
(`p ≡ 1 / 100`, `w ≡ 1`, `q ≡ 0` on `[0, 1]`), all standing and regularity hypotheses hold, yet
the unscaled Sobolev inequality `‖u‖_∞ ≤ √L √(energyForm u u)` fails for the normalized first
eigenfunction `u(x) = √2 sin(π x)` (`‖u‖_∞ = √2 > 1 > √((1 / 100) π²)`). -/
theorem erratum_sobolevEmbedding_literal_false :
    let op := dirichletScaledOp (1 / 100) (by norm_num)
    ∃ u : SturmLiouville.IntervalW120 0 1,
      ContDiffOn ℝ 2 op.p (Icc 0 1) ∧
      ContDiffOn ℝ 2 op.w (Icc 0 1) ∧
      (∀ x ∈ Icc 0 1, op.w x = 1) ∧
      ContDiffOn ℝ 2 (repFn op.hab u) (Icc 0 1) ∧
      IsWeakEigenpair op ((1 / 100 : ℝ) * Real.pi ^ 2) u ∧
      ¬ (supNormOn 0 1 (repFn op.hab u) ≤ Real.sqrt 1 * Real.sqrt (op.energyForm u u)) := by
  intro op
  obtain ⟨U₀, hU₀_rep, hU₀_eig, hU₀_norm⟩ :=
    exists_dirichletScaledOp_mode (1 / 100) (by norm_num) (m := 1) le_rfl
  simp only [Nat.cast_one, one_mul] at hU₀_rep hU₀_eig
  refine ⟨U₀, contDiffOn_const, contDiffOn_const, fun _ _ ↦ rfl,
    ((isClassicalEigenpair_iff _ _ _).mp (hU₀_eig.toClassical contDiffOn_const)).1,
    hU₀_eig, fun hle ↦ ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have hsup_ge : Real.sqrt 2 ≤ supNormOn 0 1 (repFn op.hab U₀) := by
    have hpt := abs_le_supNormOn (continuousOn_repFn op.hab U₀) hhalf
    rw [hU₀_rep (1 / 2) hhalf, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one, abs_of_nonneg (Real.sqrt_nonneg 2)] at hpt
    exact hpt
  have henergy : op.energyForm U₀ U₀ = (1 / 100 : ℝ) * Real.pi ^ 2 := by
    rw [((isWeakEigenpair_iff _ _ _).mp hU₀_eig).2 U₀, real_inner_self_eq_norm_sq,
      hU₀_norm, one_pow, mul_one]
  have hpi_sq : (1 / 100 : ℝ) * Real.pi ^ 2 < 1 := by
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    nlinarith
  have hsqrt_lt : Real.sqrt (op.energyForm U₀ U₀) < 1 := by
    rw [henergy]
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) hpi_sq
  have h1_lt_sqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  rw [Real.sqrt_one, one_mul] at hle
  linarith

/-- **Erratum 3 counterexample (`main.tex`, line 183)**: on `dirichletScaledOp (1 / 1000000)`
(`p ≡ 10⁻⁶`, `w ≡ 1`, `q ≡ 0` on `[0, 1]`), all standing and Proposition 1 hypotheses hold, yet
the unscaled Proposition 1 inequality fails (`‖‖ℓ̃₁‖⁻¹ ℓ̃₁ - φ₁‖_∞ ≥ √2 - √30 / 4 > 1 / 25`,
whereas the literal right-hand side is `π² / (2000 √2) < 1 / 25`). -/
theorem erratum_prop1_literal_false :
    let op := dirichletScaledOp (1 / 1000000) (by norm_num)
    ∃ (basis : HilbertBasis ℕ ℝ op.WeightedL2) (eigval : ℕ → ℝ)
      (eigvec : ℕ → SturmLiouville.IntervalW120 0 1)
      (ellTilde φ₁ : SturmLiouville.IntervalW120 0 1),
      ContDiffOn ℝ 2 op.p (Icc 0 1) ∧
      ContDiffOn ℝ 2 op.w (Icc 0 1) ∧
      (∀ x ∈ Icc 0 1, op.w x = 1) ∧
      (∀ n, 0 < eigval n) ∧ StrictMono eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, op.valueWeightedL (eigvec n) = basis n) ∧
      (∀ n, IsWeakEigenpair op (eigval n) (eigvec n)) ∧ (∀ f : op.WeightedL2,
        HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f)) ∧
      IsWeakDomainPair op 1 (op.valueWeightedL ellTilde) op.constOneWeightedL2 ∧
      IsWeakEigenpair op (eigval 0) φ₁ ∧
      ‖op.valueWeightedL φ₁‖ = 1 ∧
      (∀ x ∈ Ioo 0 1, 0 < repFn op.hab φ₁ x) ∧
      ¬ (supNormOn 0 1
          (fun x ↦ ‖op.valueWeightedL ellTilde‖⁻¹ * repFn op.hab ellTilde x -
            repFn op.hab φ₁ x) ≤
        2 * Real.sqrt (eigval 0) * 1 *
          ‖eigenspaceProj op (eigval 0) op.constOneWeightedL2‖⁻¹ *
          (eigval 0 / eigval 1) ^ ((1 : ℝ) - 1 / 2)) := by
  intro op
  obtain ⟨basis, eigval, eigvec, hpos, hstrict, htend, hval, heig, hsum, h0, h1⟩ :=
    dirichletScaledOp_spectral_basis (1 / 1000000) (by norm_num)
  obtain ⟨φ₁, hφ₁_eig, hφ₁_norm, hφ₁_pos, -⟩ :=
    exists_pos_first_eigenfunction op basis hstrict hval heig
  obtain ⟨hell_rep, hell_pair, hell_norm⟩ :=
    dirichletScaledOp_iteratedLandscape_one (1 / 1000000) (by norm_num)
  let ellTilde := iteratedLandscape op 1
  have hproj :
      ‖eigenspaceProj op (eigval 0) op.constOneWeightedL2‖ = 2 * Real.sqrt 2 / Real.pi :=
    dirichletScaledOp_norm_proj0 (1 / 1000000) (by norm_num) basis hstrict hval heig
  refine ⟨basis, eigval, eigvec, ellTilde, φ₁, contDiffOn_const, contDiffOn_const,
    fun _ _ ↦ rfl, hpos, hstrict, htend, hval, heig, hsum, hell_pair, hφ₁_eig, hφ₁_norm,
    hφ₁_pos, fun hle ↦ ?_⟩
  obtain ⟨U₀, hU₀_rep, hU₀_eig, hU₀_norm, -⟩ :=
    dirichletScaledOp_inner_U0_constOne (1 / 1000000) (by norm_num)
  rw [← h0] at hU₀_eig
  obtain ⟨c, hc⟩ := eq_smul_of_isWeakEigenpair hU₀_eig hφ₁_eig
  have hc_abs : |c| = 1 := by
    have hn := congrArg (fun u ↦ ‖op.valueWeightedL u‖) hc
    rw [hφ₁_norm, op.valueWeightedL.map_smul, norm_smul, hU₀_norm, mul_one,
      Real.norm_eq_abs] at hn
    exact hn.symm
  have hhalf_oo : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hhalf_cc : (1 / 2 : ℝ) ∈ Icc 0 1 := Ioo_subset_Icc_self hhalf_oo
  have hU₀_half : repFn op.hab U₀ (1 / 2) = Real.sqrt 2 := by
    rw [hU₀_rep (1 / 2) hhalf_cc, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one]
  have hc_pos : 0 < c := by
    have hpos_half := hφ₁_pos (1 / 2) hhalf_oo
    rw [hc, repFn_smul, hU₀_half] at hpos_half
    exact pos_of_mul_pos_left hpos_half (Real.sqrt_nonneg 2)
  have hc1 : c = 1 := by rwa [abs_of_pos hc_pos] at hc_abs
  have hφ₁_half : repFn op.hab φ₁ (1 / 2) = Real.sqrt 2 := by
    rw [hc, hc1, one_smul, hU₀_half]
  have hell_half :
      ‖op.valueWeightedL ellTilde‖⁻¹ * repFn op.hab ellTilde (1 / 2) = Real.sqrt 30 / 4 := by
    rw [hell_norm, inv_inv, hell_rep (1 / 2) hhalf_cc]
    ring
  have hcont_diff : ContinuousOn
      (fun x ↦ ‖op.valueWeightedL ellTilde‖⁻¹ * repFn op.hab ellTilde x -
        repFn op.hab φ₁ x)
      (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_repFn op.hab ellTilde)).sub
      (continuousOn_repFn op.hab φ₁)
  have hlhs_gt : (1 / 25 : ℝ) < supNormOn 0 1
      (fun x ↦ ‖op.valueWeightedL ellTilde‖⁻¹ * repFn op.hab ellTilde x -
        repFn op.hab φ₁ x) := by
    have hpt := abs_le_supNormOn hcont_diff hhalf_cc
    rw [hell_half, hφ₁_half] at hpt
    have hs30 : Real.sqrt 30 < 548 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs2 : (141 / 100 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlt : Real.sqrt 30 / 4 < Real.sqrt 2 := by linarith
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hpt
    linarith
  have hrhs_lt :
      2 * Real.sqrt (eigval 0) * 1 *
          ‖eigenspaceProj op (eigval 0) op.constOneWeightedL2‖⁻¹ *
          (eigval 0 / eigval 1) ^ ((1 : ℝ) - 1 / 2) <
        1 / 25 := by
    have hsqrt0 : Real.sqrt (eigval 0) = Real.pi / 1000 := by
      rw [h0, show (1 / 1000000 : ℝ) * Real.pi ^ 2 = (Real.pi / 1000) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hratio : (eigval 0 / eigval 1) ^ ((1 : ℝ) - 1 / 2) = 1 / 2 := by
      have hd : eigval 0 / eigval 1 = 1 / 4 := by
        rw [h0, h1]; field_simp [Real.pi_ne_zero]
      rw [hd, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt0, hproj, hratio]
    have hrhs_eq :
        2 * (Real.pi / 1000) * 1 * (2 * Real.sqrt 2 / Real.pi)⁻¹ * (1 / 2) =
          Real.pi ^ 2 / (2000 * Real.sqrt 2) := by
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr zero_lt_two).ne']; ring
    rw [hrhs_eq]
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    have hs2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Erratum 3 counterexample (`main.tex`, line 203)**: on `dirichletScaledOp (1 / 1000000)`
(`p ≡ 10⁻⁶`, `w ≡ 1`, `q ≡ 0` on `[0, 1]`), with `m = 0` and `t = 5 / (8 ⋅ 10⁻⁶ π²)`, all
standing and Proposition 2 hypotheses hold, yet the unscaled Proposition 2 inequality fails
(`‖ℓ_{1, t} - (t λ₀)⁻¹ P₀ 1‖_∞ ≥ (32 - π³) / (5 π) > 1 / 25`, whereas the literal right-hand
side is `4 π / 5000 < 1 / 25`). -/
theorem erratum_prop2_literal_false :
    let op := dirichletScaledOp (1 / 1000000) (by norm_num)
    let t : ℝ := 5 / (8 * (1 / 1000000 : ℝ) * Real.pi ^ 2)
    ∃ (basis : HilbertBasis ℕ ℝ op.WeightedL2) (eigval : ℕ → ℝ)
      (eigvec : ℕ → SturmLiouville.IntervalW120 0 1)
      (ellKT : SturmLiouville.IntervalW120 0 1),
      ContDiffOn ℝ 2 op.p (Icc 0 1) ∧
      ContDiffOn ℝ 2 op.w (Icc 0 1) ∧
      (∀ x ∈ Icc 0 1, op.w x = 1) ∧
      (∀ n, 0 < eigval n) ∧ StrictMono eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, op.valueWeightedL (eigvec n) = basis n) ∧
      (∀ n, IsWeakEigenpair op (eigval n) (eigvec n)) ∧ (∀ f : op.WeightedL2,
        HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f)) ∧
      t ∈ Ioo ((eigval 1)⁻¹) ((eigval 0)⁻¹) ∧
      IsWeakScaledDomainPair op t 1 (op.valueWeightedL ellKT) op.constOneWeightedL2 ∧
      ¬ (supNormOn 0 1
          (fun x ↦ repFn op.hab ellKT x -
            ∑ j ∈ Finset.range (0 + 1),
              (t * eigval j)⁻¹ ^ 1 * basis.repr op.constOneWeightedL2 j *
                repFn op.hab (eigvec j) x) ≤
        (1 / Real.sqrt t) * (1 / (t * eigval (0 + 1))) ^ ((1 : ℝ) - 1 / 2)) := by
  intro op t
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  obtain ⟨basis, eigval, eigvec, hpos, hstrict, htend, hval, heig, hsum, h0, h1⟩ :=
    dirichletScaledOp_spectral_basis (1 / 1000000) (by norm_num)
  obtain ⟨hell_rep, -, -⟩ :=
    dirichletScaledOp_iteratedLandscape_one (1 / 1000000) (by norm_num)
  have ht_mem : t ∈ Ioo ((eigval 1)⁻¹) ((eigval 0)⁻¹) := by
    rw [h0, h1]
    exact dirichletScaledOp_five_eighths_mem (by norm_num)
  let ellKT : SturmLiouville.IntervalW120 0 1 := t⁻¹ • iteratedLandscape op 1
  have hellKT :
      IsWeakScaledDomainPair op t 1 (op.valueWeightedL ellKT) op.constOneWeightedL2 := by
    rw [isWeakScaledDomainPair_iff_eq_iterate op ht_pos.ne']
    dsimp only [ellKT]
    rw [op.valueWeightedL.map_smul, pow_one, valueWeightedL_iteratedLandscape op le_rfl]
  refine ⟨basis, eigval, eigvec, ellKT, contDiffOn_const, contDiffOn_const, fun _ _ ↦ rfl,
    hpos, hstrict, htend, hval, heig, hsum, ht_mem, hellKT, fun hle ↦ ?_⟩
  have hhalf_cc : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have hellKT_half : repFn op.hab ellKT (1 / 2) = Real.pi ^ 2 / 5 := by
    dsimp only [ellKT, t]
    rw [repFn_smul, hell_rep (1 / 2) hhalf_cc]
    field_simp [Real.pi_ne_zero]
    norm_num
  obtain ⟨U₀, hU₀_rep, hU₀_eig, hU₀_norm, hinner⟩ :=
    dirichletScaledOp_inner_U0_constOne (1 / 1000000) (by norm_num)
  rw [← h0] at hU₀_eig
  obtain ⟨c, hc⟩ := eq_smul_of_isWeakEigenpair hU₀_eig (heig 0)
  have hc_sq : c ^ 2 = 1 := by
    have hn := congrArg (fun u ↦ ‖op.valueWeightedL u‖) hc
    rw [hval 0, basis.orthonormal.1 0, op.valueWeightedL.map_smul, norm_smul, hU₀_norm, mul_one,
      Real.norm_eq_abs] at hn
    rw [← sq_abs, ← hn, one_pow]
  have hU₀_half : repFn op.hab U₀ (1 / 2) = Real.sqrt 2 := by
    rw [hU₀_rep (1 / 2) hhalf_cc, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one]
  have hterm0 :
      basis.repr op.constOneWeightedL2 0 * repFn op.hab (eigvec 0) (1 / 2) = 4 / Real.pi := by
    rw [basis.repr_apply_apply, ← hval 0, hc, op.valueWeightedL.map_smul, real_inner_smul_left,
      hinner, repFn_smul, hU₀_half]
    calc c * (2 * Real.sqrt 2 / Real.pi) * (c * Real.sqrt 2)
        = c ^ 2 * (2 * Real.sqrt 2 ^ 2 / Real.pi) := by ring
      _ = 4 / Real.pi := by rw [hc_sq, Real.sq_sqrt zero_le_two]; ring
  have hsum_half :
      (∑ j ∈ Finset.range (0 + 1),
        (t * eigval j)⁻¹ ^ 1 * basis.repr op.constOneWeightedL2 j *
          repFn op.hab (eigvec j) (1 / 2)) =
        32 / (5 * Real.pi) := by
    rw [Finset.range_one, Finset.sum_singleton, pow_one, mul_assoc, hterm0]
    dsimp only [t]
    rw [h0]
    field_simp [Real.pi_ne_zero]
    ring
  have hcont_diff : ContinuousOn
      (fun x ↦ repFn op.hab ellKT x -
        ∑ j ∈ Finset.range (0 + 1),
          (t * eigval j)⁻¹ ^ 1 * basis.repr op.constOneWeightedL2 j *
            repFn op.hab (eigvec j) x)
      (Icc 0 1) := by
    simp_rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    exact (continuousOn_repFn op.hab ellKT).sub
      (continuousOn_const.mul (continuousOn_repFn op.hab (eigvec 0)))
  have hlhs_gt : (1 / 25 : ℝ) < supNormOn 0 1
      (fun x ↦ repFn op.hab ellKT x -
        ∑ j ∈ Finset.range (0 + 1),
          (t * eigval j)⁻¹ ^ 1 * basis.repr op.constOneWeightedL2 j *
            repFn op.hab (eigvec j) x) := by
    have hpt := abs_le_supNormOn hcont_diff hhalf_cc
    dsimp only at hpt
    rw [hellKT_half, hsum_half] at hpt
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    have hneg : Real.pi ^ 2 / 5 - 32 / (5 * Real.pi) < 0 := by
      rw [sub_neg, div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    rw [abs_of_neg hneg] at hpt
    have hlt : 1 / 25 < -(Real.pi ^ 2 / 5 - 32 / (5 * Real.pi)) := by
      rw [show -(Real.pi ^ 2 / 5 - 32 / (5 * Real.pi)) = (32 - Real.pi ^ 3) / (5 * Real.pi) by
        field_simp [Real.pi_ne_zero]; ring, lt_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hrhs_lt :
      (1 / Real.sqrt t) * (1 / (t * eigval (0 + 1))) ^ ((1 : ℝ) - 1 / 2) < 1 / 25 := by
    have hte1 : 1 / (t * eigval (0 + 1)) = 2 / 5 := by
      dsimp only [t]
      rw [show (0 + 1 : ℕ) = 1 from rfl, h1]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hte1, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, one_div,
      ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr ht_pos.le)]
    have hprod : t⁻¹ * (2 / 5 : ℝ) = (4 * Real.pi / 5000) ^ 2 := by
      dsimp only [t]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hprod, Real.sqrt_sq (by positivity)]
    have hpi := Real.pi_lt_d2
    linarith
  linarith

end ErratumThree

end ErrataCounterexamples

end Papers.arxiv_2306_16137

end
