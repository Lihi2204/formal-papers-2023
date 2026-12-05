module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, "Enhanced Fractional Fourier
   Transform (FRFT) scheme based on closed Newton-Cotes rules", arXiv:2311.16379,
   https://arxiv.org/abs/2311.16379. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FastFourier.DiscreteFractional
public import PaperLib.NumericalAnalysis.Quadrature.NewtonCotesWeights
public import Mathlib.Analysis.Fourier.ZMod

/-!
# Fast Fractional Fourier Transform and Composite Newton–Cotes Schemes

Formalization of Section 3 of A. H. Nzokem, *"Enhanced Fractional Fourier Transform (FRFT) scheme
based on closed Newton-Cotes rules"* (`arXiv:2311.16379`, `Enhanced_FRFT.tex` L287–543):

1. **FRFT & Bailey–Swarztrauber (`eq:l31`–`eq:l6`)**: `FastFourier.frft` bridge, `eq:l4` missing-`δ`
   outer-chirp refutation and repair, and `2M` cyclic convolution / DFT factors (`eq:l5`–`eq:l6`).
2. **DFT & non-weighted FRFT (`eq:l7`)**: refutation/repair of missing `i` and `1/(M - 1)` in
   first `eq:l7`, `nonWeightedFRFTSum` via `FastFourier.frft`, and `γ/(2π)` refutation.
3. **Composite Newton–Cotes & double-FRFT (`eq:l8`–`eq:l121`)**: `(Q + 1) × N` quadrature sum
   `compositeWeightedFT`, double-FRFTs `tildeFQN` / `tildeFNQ` with commutativity and `Q = 2, N = 2`
   witness, `j = Q` truncation refutation and `foldedWeight` length-`QN` repair (`F(y_{QN}) = 0`),
   and `N * δ` phase refutations and repairs in `eq:l116` and `eq:l121`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2311_16379

/-! ### 1. FRFT Definition and Bailey–Swarztrauber Reduction (`eq:l31`–`eq:l6`) -/

/-- Complex-scalar FRFT evaluation (`eq:l31`), bridging `G_{k+s}(x, δ)` to `FastFourier.frft`. -/
theorem eq_l31_frft {M : ℕ} (x : Fin M → ℂ) (k : ℕ) (s δ : ℂ) :
    FastFourier.frft x ((k : ℂ) + s) δ = ∑ j : Fin M,
      x j * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((k : ℂ) + s) * δ) :=
  FastFourier.frft_apply_complex x ((k : ℂ) + s) δ

/-- Refutation of literal `eq:l4` (`Enhanced_FRFT.tex:303`) omitting `δ` from `exp (-π i (k+s)^2)`,
witnessed at `M = 1, x = ![1], k = 0, s = 1, δ = 1/2`. -/
theorem eq_l4_literal_false :
    ¬ ∀ (M : ℕ) (x : Fin M → ℂ) (k : ℕ) (s δ : ℝ), k < M → 0 ≤ s → s ≤ 1 →
      FastFourier.frft x ((k : ℂ) + (s : ℂ)) (δ : ℂ) =
        Complex.exp (-Real.pi * Complex.I * ((k : ℂ) + (s : ℂ)) ^ 2) *
          ∑ j : Fin M, x j * Complex.exp (-Real.pi * Complex.I * (j : ℂ) ^ 2 * (δ : ℂ)) *
            Complex.exp
              (Real.pi * Complex.I * ((k : ℂ) - (j : ℂ) + (s : ℂ)) ^ 2 * (δ : ℂ)) := by
  intro h; have h0 := h 1 ![1] 0 1 (1 / 2) (by decide) zero_le_one le_rfl
  simp only [FastFourier.frft_apply, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
    Fin.val_zero, Nat.cast_zero, Complex.ofReal_one, zero_add, Complex.ofReal_div,
    Complex.ofReal_ofNat, mul_zero, zero_mul, Complex.exp_zero, smul_eq_mul, mul_one, one_pow,
    sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  rw [show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I, inv_neg, inv_one, show (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) =
      (Real.pi : ℂ) / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I] at h0
  have him := congrArg Complex.im h0; norm_num at him

/-- Repaired chirp factorization for `eq:l4`, restoring `δ` in `-π i (k + s)^2 δ`. -/
theorem eq_l4_repaired {M : ℕ} (x : Fin M → ℂ) (k : ℕ) (s δ : ℂ) :
    FastFourier.frft x ((k : ℂ) + s) δ =
      Complex.exp (-Real.pi * Complex.I * ((k : ℂ) + s) ^ 2 * δ) *
        ∑ j : Fin M, x j * Complex.exp (-Real.pi * Complex.I * (j : ℂ) ^ 2 * δ) *
          Complex.exp (Real.pi * Complex.I * ((k : ℂ) - (j : ℂ) + s) ^ 2 * δ) :=
  FastFourier.frft_eq_chirp_sum x k s δ

/-- Verification of the `2M`-length zero-padded input sequence `y` in `eq:l5`. -/
theorem eq_l5_frftInput_eq {M : ℕ} (x : Fin M → ℂ) (δ : ℂ) (j : ℕ) (hj : j < 2 * M) :
    FastFourier.frftInput x δ (j : ZMod (2 * M)) = if h : j < M then
      x ⟨j, h⟩ * Complex.exp (-Real.pi * Complex.I * (j : ℂ) ^ 2 * δ) else 0 := by
  rw [FastFourier.frftInput_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hj]

/-- Verification of the `2M`-length wrap-around chirp kernel `z` in `eq:l5`. -/
theorem eq_l5_frftKernel_eq (M : ℕ) (s δ : ℂ) (j : ℕ) (hj : j < 2 * M) :
    FastFourier.frftKernel M s δ (j : ZMod (2 * M)) =
      if j < M then Complex.exp (Real.pi * Complex.I * ((j : ℂ) + s) ^ 2 * δ)
      else Complex.exp (Real.pi * Complex.I * ((j : ℂ) + s - (2 * M : ℂ)) ^ 2 * δ) := by
  rw [FastFourier.frftKernel_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hj]

/-- Bailey–Swarztrauber cyclic convolution and DFT/inverse-DFT factorization (`eq:l6`). -/
theorem eq_l6_bailey_swarztrauber {M : ℕ} [NeZero M] (x : Fin M → ℂ)
    {k : ℕ} (hk : k < M) (s δ : ℂ) :
    FastFourier.frft x ((k : ℂ) + s) δ =
        Complex.exp (-Real.pi * Complex.I * ((k : ℂ) + s) ^ 2 * δ) *
          ZMod.cyclicConv (FastFourier.frftInput x δ) (FastFourier.frftKernel M s δ)
            (k : ZMod (2 * M)) ∧
      FastFourier.frft x ((k : ℂ) + s) δ =
        Complex.exp (-Real.pi * Complex.I * ((k : ℂ) + s) ^ 2 * δ) *
          ZMod.dft.symm
            (ZMod.dft (FastFourier.frftInput x δ) * ZMod.dft (FastFourier.frftKernel M s δ))
            (k : ZMod (2 * M)) :=
  ⟨FastFourier.frft_eq_chirp_mul_cyclicConv x hk s δ,
    FastFourier.frft_eq_chirp_mul_invDFT_dft x hk s δ⟩

/-! ### 2. First `eq:l7`: DFT and Inverse DFT Erratum and Repair -/

/-- Literal `DFT_k(z)` printed in the first `eq:l7` (`Enhanced_FRFT.tex:324`), omitting `i`. -/
noncomputable def literalDFT {M : ℕ} (z : Fin M → ℂ) (k : Fin M) : ℂ :=
  ∑ j : Fin M, z j * Complex.exp (-(2 * Real.pi / (M : ℂ)) * (j : ℂ) * (k : ℂ))

/-- Pointwise evaluation formula for `literalDFT`. -/
theorem literalDFT_apply {M : ℕ} (z : Fin M → ℂ) (k : Fin M) : literalDFT z k =
    ∑ j : Fin M, z j * Complex.exp (-(2 * Real.pi / (M : ℂ)) * (j : ℂ) * (k : ℂ)) := by rfl

/-- Literal `DFT⁻¹_k(z)` printed in first `eq:l7` (`Enhanced_FRFT.tex:324`), omitting `i` and
dividing by `M - 1` instead of `M`. -/
noncomputable def literalInvDFT {M : ℕ} (z : Fin M → ℂ) (k : Fin M) : ℂ :=
  ((M : ℂ) - 1)⁻¹ *
    ∑ j : Fin M, z j * Complex.exp ((2 * Real.pi / (M : ℂ)) * (j : ℂ) * (k : ℂ))

/-- Pointwise evaluation formula for `literalInvDFT`. -/
theorem literalInvDFT_apply {M : ℕ} (z : Fin M → ℂ) (k : Fin M) : literalInvDFT z k =
    ((M : ℂ) - 1)⁻¹ *
      ∑ j : Fin M, z j * Complex.exp ((2 * Real.pi / (M : ℂ)) * (j : ℂ) * (k : ℂ)) := by rfl

/-- Concrete `M = 2` counterexample showing `literalDFT` and `literalInvDFT`
(`Enhanced_FRFT.tex:324`) neither invert each other nor match `ZMod.dft` and `ZMod.dft.symm`. -/
theorem eq_l7_dft_literal_inv_false :
    let z : ZMod 2 → ℂ := fun _ ↦ 1
    let zFin : Fin 2 → ℂ := fun j ↦ z (j.1 : ZMod 2)
    literalInvDFT (literalDFT zFin) 0 ≠ zFin 0 ∧
      literalDFT zFin 1 ≠ ZMod.dft z (1 : ZMod 2) ∧
      literalInvDFT zFin 0 ≠ ZMod.dft.symm z (0 : ZMod 2) := by
  intro z zFin
  have h1 : literalDFT zFin 0 = 2 := by simp [literalDFT_apply, zFin, z]
  have h2 : literalDFT zFin 1 = 1 + Complex.exp (-(Real.pi : ℂ)) := by
    simp [literalDFT_apply, zFin, z]
  have hexp : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have hexp_re : (Complex.exp (-(Real.pi : ℂ))).re = Real.exp (-Real.pi) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  refine ⟨?_, ?_, ?_⟩
  · simp only [literalInvDFT_apply, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Nat.cast_zero,
      mul_zero, Complex.exp_zero, mul_one, h1, h2]
    intro heq; have hre := congrArg Complex.re heq
    rw [show (((2 : ℕ) : ℂ) - 1)⁻¹ = 1 by norm_num, one_mul, Complex.add_re, Complex.add_re,
      hexp_re] at hre
    norm_num [zFin, z] at hre; linarith
  · have hdft1 : ZMod.dft z (1 : ZMod 2) = 0 := by
      rw [show (1 : ZMod 2) = ((1 : Fin 2).1 : ZMod 2) by rfl,
        ← FastFourier.frft_one_div_eq_dft (M := 2) z 1, FastFourier.frft_apply_complex]
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_one, z]
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (1 / (2 : ℕ)) = -((Real.pi : ℂ) * Complex.I)
        by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [h2, hdft1]; intro heq; have hre := congrArg Complex.re heq
    rw [Complex.add_re, hexp_re] at hre; norm_num at hre; linarith
  · have hinv0 : ZMod.dft.symm z (0 : ZMod 2) = 1 := by
      rw [show (0 : ZMod 2) = ((0 : Fin 2).1 : ZMod 2) by rfl,
        ← FastFourier.frft_neg_one_div_eq_invDFT (M := 2) z 0, FastFourier.frft_apply_complex]
      simp [z]
    rw [hinv0]; simp [literalInvDFT_apply, zFin, z]; norm_num

/-- Repaired DFT and inverse DFT identities for the first `eq:l7` via `FastFourier.frft` and
`ZMod.dft` / `ZMod.dft.symm`. -/
theorem eq_l7_dft_repaired {M : ℕ} [NeZero M] (z : ZMod M → ℂ) (k : Fin M) :
    FastFourier.frft (fun j : Fin M ↦ z (j.1 : ZMod M)) (k.1 : ℂ) (1 / (M : ℂ)) =
        ZMod.dft z (k.1 : ZMod M) ∧
      (M : ℂ)⁻¹ * FastFourier.frft (fun j : Fin M ↦ z (j.1 : ZMod M))
          (k.1 : ℂ) (-1 / (M : ℂ)) = ZMod.dft.symm z (k.1 : ZMod M) ∧
      ZMod.dft.symm (ZMod.dft z) (k.1 : ZMod M) = z (k.1 : ZMod M) :=
  ⟨FastFourier.frft_one_div_eq_dft z k,
    by simpa [smul_eq_mul] using FastFourier.frft_neg_one_div_eq_invDFT z k,
    congrFun (ZMod.dft.symm_apply_apply z) (k.1 : ZMod M)⟩

/-! ### 3. Second `eq:l7`: Non-Weighted FRFT Density Sum and Prefactor Erratum -/

/-- Input frequency grid node `y_j = (j - M / 2) * β` (`Enhanced_FRFT.tex:328`). -/
noncomputable def inputNode (M : ℕ) (β : ℝ) (j : ℕ) : ℝ := ((j : ℝ) - (M : ℝ) / 2) * β

/-- Definitional formula for `inputNode`. -/
theorem inputNode_def (M : ℕ) (β : ℝ) :
    inputNode M β = fun j : ℕ ↦ ((j : ℝ) - (M : ℝ) / 2) * β := by rfl

/-- Pointwise evaluation formula for `inputNode`. -/
@[simp, grind =]
theorem inputNode_apply (M : ℕ) (β : ℝ) (j : ℕ) :
    inputNode M β j = ((j : ℝ) - (M : ℝ) / 2) * β := by rfl

/-- Output spatial grid coordinate `x_u = (u - M / 2) * γ` (`Enhanced_FRFT.tex:328`). -/
noncomputable def outputNode (M : ℕ) (γ u : ℝ) : ℝ := (u - (M : ℝ) / 2) * γ

/-- Definitional formula for `outputNode`. -/
theorem outputNode_def (M : ℕ) (γ : ℝ) :
    outputNode M γ = fun u : ℝ ↦ (u - (M : ℝ) / 2) * γ := by rfl

/-- Pointwise evaluation formula for `outputNode`. -/
@[simp, grind =]
theorem outputNode_apply (M : ℕ) (γ u : ℝ) :
    outputNode M γ u = (u - (M : ℝ) / 2) * γ := by rfl

/-- FRFT discretization parameter `δ = β * γ / (2 * π)` (`Enhanced_FRFT.tex:329`). -/
noncomputable def frftDelta (β γ : ℝ) : ℝ := β * γ / (2 * Real.pi)

/-- Definitional formula for `frftDelta`. -/
theorem frftDelta_def (β : ℝ) : frftDelta β = fun γ : ℝ ↦ β * γ / (2 * Real.pi) := by rfl

/-- Pointwise evaluation formula for `frftDelta`. -/
@[simp, grind =]
theorem frftDelta_apply (β γ : ℝ) : frftDelta β γ = β * γ / (2 * Real.pi) := by rfl

/-- Non-weighted midpoint quadrature sum `(β/(2π)) ∑_{j=0}^{M-1} F(y_j) exp(i x_u y_j)`. -/
noncomputable def nonWeightedFRFTSum (F : ℝ → ℂ) (M : ℕ) (β γ u : ℝ) : ℂ :=
  ((β : ℂ) / (2 * Real.pi)) * ∑ j : Fin M,
    F (inputNode M β j.1) *
      Complex.exp (Complex.I * (outputNode M γ u : ℂ) * (inputNode M β j.1 : ℂ))

/-- Pointwise evaluation formula for `nonWeightedFRFTSum`. -/
theorem nonWeightedFRFTSum_apply (F : ℝ → ℂ) (M : ℕ) (β γ u : ℝ) :
    nonWeightedFRFTSum F M β γ u = ((β : ℂ) / (2 * Real.pi)) * ∑ j : Fin M,
      F (inputNode M β j.1) *
        Complex.exp (Complex.I * (outputNode M γ u : ℂ) * (inputNode M β j.1 : ℂ)) := by rfl

private lemma grid_exponent_eq (M k : ℕ) (β γ u : ℝ) :
    Complex.I * (outputNode M γ u : ℂ) * (inputNode M β k : ℂ) =
      (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * (M : ℂ) * ((u : ℂ) - (M : ℂ) / 2)) +
        (-Real.pi * Complex.I * (k : ℂ) * (M : ℂ) * (frftDelta β γ : ℂ)) +
        (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) * -(frftDelta β γ : ℂ)) := by
  simp only [outputNode_apply, inputNode_apply, frftDelta_apply]; push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp; ring

private lemma gridSum_eq_frft_inner {M : ℕ} (W : Fin M → ℂ) (F : ℝ → ℂ) (β γ u : ℝ) :
    ∑ k : Fin M, W k * F (inputNode M β k.1) *
        Complex.exp (Complex.I * (outputNode M γ u : ℂ) * (inputNode M β k.1 : ℂ)) =
      Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * (M : ℂ) *
          ((u : ℂ) - (M : ℂ) / 2)) *
        FastFourier.frft
          (fun k : Fin M ↦ W k * F (inputNode M β k.1) *
            Complex.exp (-Real.pi * Complex.I * (k : ℂ) * (M : ℂ) * (frftDelta β γ : ℂ)))
          (u : ℂ) (-(frftDelta β γ : ℂ)) := by
  rw [FastFourier.frft_apply_complex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [grid_exponent_eq, Complex.exp_add, Complex.exp_add]; ring

/-- Exact FRFT identity for `nonWeightedFRFTSum` (repaired second `eq:l7` using `β / (2π)`). -/
theorem nonWeightedFRFTSum_eq_frft (F : ℝ → ℂ) (M : ℕ) (β γ u : ℝ) :
    nonWeightedFRFTSum F M β γ u =
      ((β : ℂ) / (2 * Real.pi)) *
        Complex.exp (-Real.pi * Complex.I * ((u : ℂ) - (M : ℂ) / 2) * (M : ℂ) *
          (frftDelta β γ : ℂ)) *
        FastFourier.frft
          (fun j : Fin M ↦ F (inputNode M β j.1) *
            Complex.exp (-Real.pi * Complex.I * (j : ℂ) * (M : ℂ) * (frftDelta β γ : ℂ)))
          (u : ℂ) (-(frftDelta β γ : ℂ)) := by
  have h := gridSum_eq_frft_inner (fun _ : Fin M ↦ (1 : ℂ)) F β γ u
  simp only [one_mul] at h
  have hexp : Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * (M : ℂ) *
        ((u : ℂ) - (M : ℂ) / 2)) =
      Complex.exp (-Real.pi * Complex.I * ((u : ℂ) - (M : ℂ) / 2) * (M : ℂ) *
        (frftDelta β γ : ℂ)) := by congr 1; ring
  rw [nonWeightedFRFTSum_apply, h, hexp]; ring

/-- Literal second `eq:l7` (`Enhanced_FRFT.tex:333,339`), using `γ/(2π)` instead of `β/(2π)`. -/
noncomputable def literalSecondEqL7 (F : ℝ → ℂ) (M : ℕ) (β γ u : ℝ) : ℂ :=
  ((γ : ℂ) / (2 * Real.pi)) *
    Complex.exp (-Real.pi * Complex.I * ((u : ℂ) - (M : ℂ) / 2) * (M : ℂ) *
      (frftDelta β γ : ℂ)) *
    FastFourier.frft
      (fun j : Fin M ↦ F (inputNode M β j.1) *
        Complex.exp (-Real.pi * Complex.I * (j : ℂ) * (M : ℂ) * (frftDelta β γ : ℂ)))
      (u : ℂ) (-(frftDelta β γ : ℂ))

/-- Pointwise evaluation formula for `literalSecondEqL7`. -/
theorem literalSecondEqL7_apply (F : ℝ → ℂ) (M : ℕ) (β γ u : ℝ) :
    literalSecondEqL7 F M β γ u = ((γ : ℂ) / (2 * Real.pi)) *
      Complex.exp (-Real.pi * Complex.I * ((u : ℂ) - (M : ℂ) / 2) * (M : ℂ) *
        (frftDelta β γ : ℂ)) *
      FastFourier.frft
        (fun j : Fin M ↦ F (inputNode M β j.1) *
          Complex.exp (-Real.pi * Complex.I * (j : ℂ) * (M : ℂ) * (frftDelta β γ : ℂ)))
        (u : ℂ) (-(frftDelta β γ : ℂ)) := by rfl

/-- General mismatch and compactly supported continuous witness (`M = 2, a = 2, β = 1, γ = 2,
u = 1/2`, `F(y) = max 0 (1 - |y|)` vanishing outside `(-1, 1)`) refuting the `γ / (2π)` prefactor
in the second `eq:l7` (`Enhanced_FRFT.tex:333,339`). -/
theorem eq_l7_second_gamma_prefactor_false :
    (∀ (F : ℝ → ℂ) (M : ℕ) (β γ u : ℝ), β ≠ γ →
      (∑ j : Fin M, F (inputNode M β j.1) *
        Complex.exp (Complex.I * (outputNode M γ u : ℂ) * (inputNode M β j.1 : ℂ))) ≠ 0 →
      literalSecondEqL7 F M β γ u ≠ nonWeightedFRFTSum F M β γ u) ∧
      let F : ℝ → ℂ := fun y ↦ ((max 0 (1 - |y|) : ℝ) : ℂ)
      Continuous F ∧ (∀ y ∉ Set.Ioo (-1 : ℝ) 1, F y = 0) ∧
        literalSecondEqL7 F 2 1 2 (1 / 2) ≠ nonWeightedFRFTSum F 2 1 2 (1 / 2) := by
  have hgen : ∀ (F : ℝ → ℂ) (M : ℕ) (β γ u : ℝ), β ≠ γ →
      (∑ j : Fin M, F (inputNode M β j.1) *
        Complex.exp (Complex.I * (outputNode M γ u : ℂ) * (inputNode M β j.1 : ℂ))) ≠ 0 →
      literalSecondEqL7 F M β γ u ≠ nonWeightedFRFTSum F M β γ u := by
    intro F M β γ u hne hsum heq
    have hinner := gridSum_eq_frft_inner (fun _ : Fin M ↦ (1 : ℂ)) F β γ u
    simp only [one_mul] at hinner
    have hexp : Complex.exp (-Real.pi * Complex.I * ((u : ℂ) - (M : ℂ) / 2) * (M : ℂ) *
          (frftDelta β γ : ℂ)) =
        Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * (M : ℂ) *
          ((u : ℂ) - (M : ℂ) / 2)) := by congr 1; ring
    rw [literalSecondEqL7_apply, nonWeightedFRFTSum_apply, mul_assoc ((γ : ℂ) / _),
      hexp, ← hinner] at heq
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact hne (Complex.ofReal_injective (by
      simpa [div_mul_cancel₀ _ hpi] using
        congrArg (· * (2 * (Real.pi : ℂ))) (mul_right_cancel₀ hsum heq))).symm
  refine ⟨hgen, ?_⟩
  intro F
  have hcont : Continuous F := by dsimp only [F]; fun_prop
  have hsupp : ∀ y ∉ Set.Ioo (-1 : ℝ) 1, F y = 0 := fun y hy ↦ by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hy
    have hle : 1 - |y| ≤ 0 := by
      rcases hy with h | h
      · linarith [neg_le_abs y]
      · linarith [le_abs_self y]
    simp [F, max_eq_left hle]
  have hsum : (∑ j : Fin 2, F (inputNode 2 1 j.1) *
      Complex.exp (Complex.I * (outputNode 2 2 (1 / 2) : ℂ) * (inputNode 2 1 j.1 : ℂ))) ≠ 0 := by
    rw [Fin.sum_univ_two]
    have h0 : F (-1) = 0 := by norm_num [F]
    have h1 : F 0 = 1 := by norm_num [F]
    simp [h0, h1]
  exact ⟨hcont, hsupp, hgen F 2 1 2 (1 / 2) (by norm_num) hsum⟩

/-! ### 4. Composite Newton–Cotes FRFT and Double-FRFT Decompositions (`eq:l8`–`eq:l121`) -/

/-- `(Q + 1) × N` composite weighted Fourier sum (`eq:l9`–`eq:l10`, `Enhanced_FRFT.tex:358–369`). -/
noncomputable def compositeWeightedFT (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ)
    (l f : ℕ) (s : ℝ) : ℂ :=
  ((β : ℂ) / (2 * Real.pi)) * ∑ p : Fin N, ∑ j : Fin (Q + 1),
    (w j.1 : ℂ) * F (inputNode (Q * N) β (Q * p.1 + j.1)) *
      Complex.exp (Complex.I * (outputNode (Q * N) γ (((Q * l + f : ℕ) : ℝ) + s) : ℂ) *
        (inputNode (Q * N) β (Q * p.1 + j.1) : ℂ))

/-- Pointwise evaluation formula for `compositeWeightedFT`. -/
theorem compositeWeightedFT_apply (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ) (l f : ℕ) (s : ℝ) :
    compositeWeightedFT F w Q N β γ l f s = ((β : ℂ) / (2 * Real.pi)) * ∑ p : Fin N,
      ∑ j : Fin (Q + 1), (w j.1 : ℂ) * F (inputNode (Q * N) β (Q * p.1 + j.1)) *
        Complex.exp (Complex.I * (outputNode (Q * N) γ (((Q * l + f : ℕ) : ℝ) + s) : ℂ) *
          (inputNode (Q * N) β (Q * p.1 + j.1) : ℂ)) := by rfl

/-- Bridge from `compositeWeightedFT` with `Quadrature.newtonCotesWeight Q` to
`Quadrature.compositeNewtonCotes Q N` on `[-a/2, a/2]` where `a = (Q * N) * β`. -/
theorem compositeWeightedFT_newtonCotes_eq_compositeNewtonCotes (F : ℝ → ℂ)
    {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) (β γ : ℝ) (l f : ℕ) (s : ℝ) :
    let a : ℝ := ((Q * N : ℕ) : ℝ) * β
    let u : ℝ := ((Q * l + f : ℕ) : ℝ) + s
    compositeWeightedFT F (Quadrature.newtonCotesWeight Q) Q N β γ l f s =
      ((2 * Real.pi : ℂ)⁻¹) * Quadrature.compositeNewtonCotes Q N
        (fun y ↦ F y * Complex.exp (Complex.I * (outputNode (Q * N) γ u : ℂ) * (y : ℂ)))
        (-a / 2) (a / 2) := by
  intro a u
  have hQN : ((Q * N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hQ hN).ne'
  have hstep : (a / 2 - -a / 2) / ((Q * N : ℕ) : ℝ) = β := by dsimp only [a]; field_simp; ring
  rw [compositeWeightedFT_apply, Quadrature.compositeNewtonCotes_apply, hstep]
  have hnode : ∀ p j : ℕ, -a / 2 + ((Q * p + j : ℕ) : ℝ) * β =
      inputNode (Q * N) β (Q * p + j) := fun p j ↦ by
    dsimp only [a]; rw [inputNode_apply]; push_cast; ring
  simp_rw [hnode, ← Fin.sum_univ_eq_sum_range _ N, ← Fin.sum_univ_eq_sum_range _ (Q + 1),
    Complex.real_smul]
  rw [← mul_assoc, mul_comm (2 * (Real.pi : ℂ))⁻¹ (β : ℂ), div_eq_mul_inv]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Inner length-`N` modulated sequence `ξ_p(j)` (`eq:l113`, `Enhanced_FRFT.tex:397`). -/
noncomputable def tildeFQNInner (F : ℝ → ℂ) (Q N : ℕ) (β γ : ℝ) (j : ℕ) (p : Fin N) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) * (Q : ℂ) *
    (p : ℂ)) * F (inputNode (Q * N) β (Q * p.1 + j))

/-- Pointwise evaluation formula for `tildeFQNInner`. -/
theorem tildeFQNInner_apply (F : ℝ → ℂ) (Q N : ℕ) (β γ : ℝ) (j : ℕ) (p : Fin N) :
    tildeFQNInner F Q N β γ j p = Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) *
      ((Q * N : ℕ) : ℂ) * (Q : ℂ) * (p : ℂ)) * F (inputNode (Q * N) β (Q * p.1 + j)) := by rfl

/-- Outer `(Q + 1)`-long sequence `z_j` in `eq:l115` (`Enhanced_FRFT.tex:412`). -/
noncomputable def tildeFQNOuter (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ)
    (l f : ℕ) (s : ℝ) (j : Fin (Q + 1)) : ℂ :=
  (w j.1 : ℂ) * FastFourier.frft (tildeFQNInner F Q N β γ j.1)
      ((l : ℂ) + ((f : ℂ) + (s : ℂ)) / (Q : ℂ)) (-(frftDelta β γ : ℂ) * (Q : ℂ) ^ 2) *
    Complex.exp (2 * Real.pi * Complex.I * (frftDelta β γ : ℂ) *
      ((Q : ℂ) * (l : ℂ) - ((Q * N : ℕ) : ℂ) / 2) * (j : ℂ))

/-- Pointwise evaluation formula for `tildeFQNOuter`. -/
theorem tildeFQNOuter_apply (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ)
    (l f : ℕ) (s : ℝ) (j : Fin (Q + 1)) :
    tildeFQNOuter F w Q N β γ l f s j = (w j.1 : ℂ) *
      FastFourier.frft (tildeFQNInner F Q N β γ j.1)
        ((l : ℂ) + ((f : ℂ) + (s : ℂ)) / (Q : ℂ)) (-(frftDelta β γ : ℂ) * (Q : ℂ) ^ 2) *
      Complex.exp (2 * Real.pi * Complex.I * (frftDelta β γ : ℂ) *
        ((Q : ℂ) * (l : ℂ) - ((Q * N : ℕ) : ℂ) / 2) * (j : ℂ)) := by rfl

/-- Double-FRFT decomposition `tildeF_QN` (`eq:l115`, `Enhanced_FRFT.tex:420`). -/
noncomputable def tildeFQN (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ)
    (l f : ℕ) (s : ℝ) : ℂ :=
  ((β : ℂ) / (2 * Real.pi)) * Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) *
      ((Q * N : ℕ) : ℂ) * (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
    FastFourier.frft (tildeFQNOuter F w Q N β γ l f s) ((f : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ))

/-- Pointwise evaluation formula for `tildeFQN`. -/
theorem tildeFQN_apply (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ) (l f : ℕ) (s : ℝ) :
    tildeFQN F w Q N β γ l f s = ((β : ℂ) / (2 * Real.pi)) *
      Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) *
        (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
      FastFourier.frft (tildeFQNOuter F w Q N β γ l f s)
        ((f : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ)) := by rfl

/-- Inner `(Q + 1)`-long modulated sequence `z_j(p)` in `eq:l120` (`Enhanced_FRFT.tex:479`). -/
noncomputable def tildeFNQInner (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ)
    (l : ℕ) (p : Fin N) (j : Fin (Q + 1)) : ℂ :=
  (w j.1 : ℂ) * F (inputNode (Q * N) β (Q * p.1 + j.1)) *
    Complex.exp (2 * Real.pi * Complex.I * (frftDelta β γ : ℂ) *
      ((Q : ℂ) * (l : ℂ) - ((Q * N : ℕ) : ℂ) / 2) * (j : ℂ))

/-- Pointwise evaluation formula for `tildeFNQInner`. -/
theorem tildeFNQInner_apply (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ)
    (l : ℕ) (p : Fin N) (j : Fin (Q + 1)) :
    tildeFNQInner F w Q N β γ l p j = (w j.1 : ℂ) * F (inputNode (Q * N) β (Q * p.1 + j.1)) *
      Complex.exp (2 * Real.pi * Complex.I * (frftDelta β γ : ℂ) *
        ((Q : ℂ) * (l : ℂ) - ((Q * N : ℕ) : ℂ) / 2) * (j : ℂ)) := by rfl

/-- Outer length-`N` sequence `ξ_p` in `eq:l120` (`Enhanced_FRFT.tex:492`). -/
noncomputable def tildeFNQOuter (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ)
    (l f : ℕ) (s : ℝ) (p : Fin N) : ℂ :=
  FastFourier.frft (tildeFNQInner F w Q N β γ l p) ((f : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ)) *
    Complex.exp
      (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) * (Q : ℂ) * (p : ℂ))

/-- Pointwise evaluation formula for `tildeFNQOuter`. -/
theorem tildeFNQOuter_apply (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ)
    (l f : ℕ) (s : ℝ) (p : Fin N) :
    tildeFNQOuter F w Q N β γ l f s p =
      FastFourier.frft (tildeFNQInner F w Q N β γ l p) ((f : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) *
          (Q : ℂ) * (p : ℂ)) := by rfl

/-- Reversed double-FRFT decomposition `tildeF_NQ` (`eq:l120`, `Enhanced_FRFT.tex:500`). -/
noncomputable def tildeFNQ (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ)
    (l f : ℕ) (s : ℝ) : ℂ :=
  ((β : ℂ) / (2 * Real.pi)) * Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) *
      ((Q * N : ℕ) : ℂ) * (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
    FastFourier.frft (tildeFNQOuter F w Q N β γ l f s)
      ((l : ℂ) + ((f : ℂ) + (s : ℂ)) / (Q : ℂ)) (-(frftDelta β γ : ℂ) * (Q : ℂ) ^ 2)

/-- Pointwise evaluation formula for `tildeFNQ`. -/
theorem tildeFNQ_apply (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ) (l f : ℕ) (s : ℝ) :
    tildeFNQ F w Q N β γ l f s = ((β : ℂ) / (2 * Real.pi)) *
      Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) *
        (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
      FastFourier.frft (tildeFNQOuter F w Q N β γ l f s)
        ((l : ℂ) + ((f : ℂ) + (s : ℂ)) / (Q : ℂ)) (-(frftDelta β γ : ℂ) * (Q : ℂ) ^ 2) := by rfl

private lemma composite_phase_eq {Q N l f p j : ℕ} (hQ : 1 ≤ Q) (β γ s : ℝ) :
    Complex.I * (outputNode (Q * N) γ (((Q * l + f : ℕ) : ℝ) + s) : ℂ) *
        (inputNode (Q * N) β (Q * p + j) : ℂ) =
      (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) *
          (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) +
        (-2 * Real.pi * Complex.I * (j : ℂ) * ((f : ℂ) + (s : ℂ)) * -(frftDelta β γ : ℂ)) +
        (2 * Real.pi * Complex.I * (frftDelta β γ : ℂ) *
          ((Q : ℂ) * (l : ℂ) - ((Q * N : ℕ) : ℂ) / 2) * (j : ℂ)) +
        (-2 * Real.pi * Complex.I * (p : ℂ) * ((l : ℂ) + ((f : ℂ) + (s : ℂ)) / (Q : ℂ)) *
          (-(frftDelta β γ : ℂ) * (Q : ℂ) ^ 2)) +
        (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) * (Q : ℂ) *
          (p : ℂ)) := by
  simp only [outputNode_apply, inputNode_apply, frftDelta_apply]; push_cast
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp; ring

private lemma tildeFQN_inner_eq (F : ℝ → ℂ) (w : ℕ → ℝ) {Q N : ℕ} (hQ : 1 ≤ Q)
    (β γ : ℝ) (l f : ℕ) (s : ℝ) :
    Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) *
          (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
      FastFourier.frft (tildeFQNOuter F w Q N β γ l f s)
        ((f : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ)) =
      ∑ p : Fin N, ∑ j : Fin (Q + 1), (w j.1 : ℂ) * F (inputNode (Q * N) β (Q * p.1 + j.1)) *
        Complex.exp (Complex.I * (outputNode (Q * N) γ (((Q * l + f : ℕ) : ℝ) + s) : ℂ) *
          (inputNode (Q * N) β (Q * p.1 + j.1) : ℂ)) := by
  rw [FastFourier.frft_apply_complex, Finset.mul_sum, Finset.sum_comm]
  simp_rw [tildeFQNOuter_apply, FastFourier.frft_apply_complex, tildeFQNInner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [composite_phase_eq hQ]; simp only [Complex.exp_add]; ring

/-- First double-FRFT identity (`eq:l115`, `Enhanced_FRFT.tex:420`): `tildeFQN` equals
`compositeWeightedFT` for every `Q ≥ 1`. -/
theorem tildeF_QN_eq_compositeWeightedFT (F : ℝ → ℂ) (w : ℕ → ℝ) {Q : ℕ} (hQ : 1 ≤ Q)
    (N : ℕ) (β γ : ℝ) (l f : ℕ) (s : ℝ) :
    tildeFQN F w Q N β γ l f s = compositeWeightedFT F w Q N β γ l f s := by
  rw [tildeFQN_apply, compositeWeightedFT_apply, mul_assoc, tildeFQN_inner_eq F w hQ]

private lemma tildeFNQ_inner_eq (F : ℝ → ℂ) (w : ℕ → ℝ) {Q N : ℕ} (hQ : 1 ≤ Q)
    (β γ : ℝ) (l f : ℕ) (s : ℝ) :
    Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) *
          (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
      FastFourier.frft (tildeFNQOuter F w Q N β γ l f s)
        ((l : ℂ) + ((f : ℂ) + (s : ℂ)) / (Q : ℂ)) (-(frftDelta β γ : ℂ) * (Q : ℂ) ^ 2) =
      ∑ p : Fin N, ∑ j : Fin (Q + 1), (w j.1 : ℂ) * F (inputNode (Q * N) β (Q * p.1 + j.1)) *
        Complex.exp (Complex.I * (outputNode (Q * N) γ (((Q * l + f : ℕ) : ℝ) + s) : ℂ) *
          (inputNode (Q * N) β (Q * p.1 + j.1) : ℂ)) := by
  rw [FastFourier.frft_apply_complex, Finset.mul_sum]
  simp_rw [tildeFNQOuter_apply, FastFourier.frft_apply_complex, tildeFNQInner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [composite_phase_eq hQ]; simp only [Complex.exp_add]; ring

/-- Second double-FRFT identity (`eq:l120`, `Enhanced_FRFT.tex:500`): `tildeFNQ` equals
`compositeWeightedFT` for every `Q ≥ 1`. -/
theorem tildeF_NQ_eq_compositeWeightedFT (F : ℝ → ℂ) (w : ℕ → ℝ) {Q : ℕ} (hQ : 1 ≤ Q)
    (N : ℕ) (β γ : ℝ) (l f : ℕ) (s : ℝ) :
    tildeFNQ F w Q N β γ l f s = compositeWeightedFT F w Q N β γ l f s := by
  rw [tildeFNQ_apply, compositeWeightedFT_apply, mul_assoc, tildeFNQ_inner_eq F w hQ]

/-- Exact algebraic commutativity `tildeFQN = tildeFNQ` for all `Q ≥ 1` and `N`. -/
theorem tildeF_QN_eq_tildeF_NQ (F : ℝ → ℂ) (w : ℕ → ℝ) {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ)
    (β γ : ℝ) (l f : ℕ) (s : ℝ) :
    tildeFQN F w Q N β γ l f s = tildeFNQ F w Q N β γ l f s := by
  rw [tildeF_QN_eq_compositeWeightedFT F w hQ, tildeF_NQ_eq_compositeWeightedFT F w hQ]

/-- Concrete nonzero `Q = 2, N = 2` witness verifying `tildeFQN = tildeFNQ` with Simpson weights
`Quadrature.newtonCotesWeight 2`, `β = 1`, `γ = 2π`, `l = 0`, `f = 1`, `s = 1 / 2`, `F = 1`. -/
theorem tildeF_QN_eq_tildeF_NQ_witness :
    let F : ℝ → ℂ := fun _ ↦ 1
    let w := Quadrature.newtonCotesWeight 2
    tildeFQN F w 2 2 1 (2 * Real.pi) 0 1 (1 / 2) =
        tildeFNQ F w 2 2 1 (2 * Real.pi) 0 1 (1 / 2) ∧
      tildeFQN F w 2 2 1 (2 * Real.pi) 0 1 (1 / 2) = (-2 / (3 * (Real.pi : ℂ))) ∧
      tildeFQN F w 2 2 1 (2 * Real.pi) 0 1 (1 / 2) ≠ 0 := by
  intro F w
  have heq := tildeF_QN_eq_tildeF_NQ F w (by decide : 1 ≤ 2) 2 1 (2 * Real.pi) 0 1 (1 / 2)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : tildeFQN F w 2 2 1 (2 * Real.pi) 0 1 (1 / 2) = (-2 / (3 * (Real.pi : ℂ))) := by
    rw [tildeF_QN_eq_compositeWeightedFT F w (by decide : 1 ≤ 2), compositeWeightedFT_apply]
    have hexp : ∀ p j : ℕ, Complex.exp (Complex.I *
        (outputNode (2 * 2) (2 * Real.pi) (((2 * 0 + 1 : ℕ) : ℝ) + 1 / 2) : ℂ) *
        (inputNode (2 * 2) 1 (2 * p + j) : ℂ)) = (-1 : ℂ) ^ j := fun p j ↦ by
      trans Complex.exp (((1 - (p : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          (j : ℕ) * (-((Real.pi : ℂ) * Complex.I)))
      · congr 1; simp only [outputNode_apply, inputNode_apply]; push_cast; ring
      · rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_nat_mul,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    simp only [F, w]; simp_rw [hexp]; simp only [Fin.sum_univ_two]; rw [Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Quadrature.newtonCotesWeight_two_zero, Quadrature.newtonCotesWeight_two_one,
      Quadrature.newtonCotesWeight_two_two]
    norm_num; field_simp; ring
  exact ⟨heq, hval, by rw [hval]; exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hpi)⟩

/-! ### 5. Truncation (`eq:l11`), Folded Weight, and `N * δ` (`eq:l116`, `eq:l121`) -/

/-- Literal `Q * N`-long FRFT in `eq:l11` (`Enhanced_FRFT.tex:374–378`), indexing `0 ≤ j < Q`
and `0 ≤ p < N` via `k = Q * p + j` (dropping `j = Q`). -/
noncomputable def truncatedLengthQNFRFT (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ)
    (l f : ℕ) (s : ℝ) : ℂ :=
  ((β : ℂ) / (2 * Real.pi)) * Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) *
      ((Q * N : ℕ) : ℂ) * (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
    FastFourier.frft
      (fun k : Fin (Q * N) ↦ (w (k.1 % Q) : ℂ) * F (inputNode (Q * N) β k.1) *
        Complex.exp (-Real.pi * Complex.I * (k : ℂ) * ((Q * N : ℕ) : ℂ) * (frftDelta β γ : ℂ)))
      (((Q * l + f : ℕ) : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ))

/-- Pointwise evaluation formula for `truncatedLengthQNFRFT`. -/
theorem truncatedLengthQNFRFT_apply (F : ℝ → ℂ) (w : ℕ → ℝ) (Q N : ℕ) (β γ : ℝ)
    (l f : ℕ) (s : ℝ) :
    truncatedLengthQNFRFT F w Q N β γ l f s = ((β : ℂ) / (2 * Real.pi)) *
      Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) *
        (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
      FastFourier.frft
        (fun k : Fin (Q * N) ↦ (w (k.1 % Q) : ℂ) * F (inputNode (Q * N) β k.1) *
          Complex.exp
            (-Real.pi * Complex.I * (k : ℂ) * ((Q * N : ℕ) : ℂ) * (frftDelta β γ : ℂ)))
        (((Q * l + f : ℕ) : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ)) := by rfl

private def panelEquiv {Q N : ℕ} (hQ : 0 < Q) : Fin N × Fin Q ≃ Fin (Q * N) where
  toFun pj := ⟨Q * pj.1.1 + pj.2.1, calc
    Q * pj.1.1 + pj.2.1 < Q * pj.1.1 + Q := Nat.add_lt_add_left pj.2.2 _
    _ = Q * (pj.1.1 + 1) := by ring
    _ ≤ Q * N := Nat.mul_le_mul_left Q pj.1.2⟩
  invFun k := (⟨k.1 / Q, Nat.div_lt_of_lt_mul k.2⟩, ⟨k.1 % Q, Nat.mod_lt k.1 hQ⟩)
  left_inv pj := by
    ext
    · exact (Nat.mul_add_div hQ pj.1.1 pj.2.1).trans (by rw [Nat.div_eq_of_lt pj.2.2, add_zero])
    · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt pj.2.2]
  right_inv k := by ext; exact Nat.div_add_mod k.1 Q

/-- Refutation of the `0 ≤ j < Q` truncation in `eq:l11` (`Enhanced_FRFT.tex:374–378`), witnessed
at `Q = 2, N = 2, β = 1/2, γ = 2π` (`a = 2`) with compactly supported continuous
`F(y) = max 0 (1 - |y|)` vanishing outside `(-1, 1)` (so `F(y_{QN}) = F(1) = 0` holds). -/
theorem eq_l11_length_QN_truncation_false :
    let F : ℝ → ℂ := fun y ↦ ((max 0 (1 - |y|) : ℝ) : ℂ)
    Continuous F ∧ (∀ y ∉ Set.Ioo (-1 : ℝ) 1, F y = 0) ∧
      F (inputNode (2 * 2) (1 / 2) (2 * 2)) = 0 ∧
      truncatedLengthQNFRFT F (Quadrature.newtonCotesWeight 2) 2 2 (1 / 2) (2 * Real.pi) 0 0 0 ≠
        compositeWeightedFT F (Quadrature.newtonCotesWeight 2) 2 2 (1 / 2)
          (2 * Real.pi) 0 0 0 := by
  intro F
  have hcont : Continuous F := by dsimp only [F]; fun_prop
  have hsupp : ∀ y ∉ Set.Ioo (-1 : ℝ) 1, F y = 0 := fun y hy ↦ by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hy
    have hle : 1 - |y| ≤ 0 := by
      rcases hy with h | h
      · linarith [neg_le_abs y]
      · linarith [le_abs_self y]
    simp [F, max_eq_left hle]
  have hright : F (inputNode (2 * 2) (1 / 2) (2 * 2)) = 0 := by norm_num [F, inputNode_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : ∀ k : ℕ, Complex.exp (Complex.I *
      (outputNode (2 * 2) (2 * Real.pi) (((2 * 0 + 0 : ℕ) : ℝ) + 0) : ℂ) *
      (inputNode (2 * 2) (1 / 2) k : ℂ)) = 1 := fun k ↦ by
    trans Complex.exp (((2 - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
    · congr 1; simp only [outputNode_apply, inputNode_apply]; push_cast; ring
    · exact Complex.exp_int_mul_two_pi_mul_I _
  have hF0 : F (inputNode (2 * 2) (1 / 2) 0) = 0 := by norm_num [F, inputNode_apply]
  have hF1 : F (inputNode (2 * 2) (1 / 2) 1) = (1 / 2 : ℂ) := by norm_num [F, inputNode_apply]
  have hF2 : F (inputNode (2 * 2) (1 / 2) 2) = 1 := by norm_num [F, inputNode_apply]
  have hF3 : F (inputNode (2 * 2) (1 / 2) 3) = (1 / 2 : ℂ) := by norm_num [F, inputNode_apply]
  have hF4 : F (inputNode (2 * 2) (1 / 2) 4) = 0 := by norm_num [F, inputNode_apply]
  have ht : truncatedLengthQNFRFT F (Quadrature.newtonCotesWeight 2)
      2 2 (1 / 2) (2 * Real.pi) 0 0 0 = (5 : ℂ) / (12 * (Real.pi : ℂ)) := by
    have hw := gridSum_eq_frft_inner
      (fun k : Fin (2 * 2) ↦ (Quadrature.newtonCotesWeight 2 (k.1 % 2) : ℂ))
      F (1 / 2) (2 * Real.pi) (((2 * 0 + 0 : ℕ) : ℝ) + 0)
    rw [truncatedLengthQNFRFT_apply, mul_assoc,
      show ((((2 * 0 + 0 : ℕ) : ℂ) + (0 : ℝ)) : ℂ) = ((((2 * 0 + 0 : ℕ) : ℝ) + 0 : ℝ) : ℂ)
        by push_cast; ring, ← hw]
    simp_rw [hexp]
    rw [Fin.sum_univ_four]
    have h0 : ((0 : Fin 4) : ℕ) % 2 = 0 := rfl
    have h1 : ((1 : Fin 4) : ℕ) % 2 = 1 := rfl
    have h2 : ((2 : Fin 4) : ℕ) % 2 = 0 := rfl
    have h3 : ((3 : Fin 4) : ℕ) % 2 = 1 := rfl
    have hn0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    have hn1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have hn2 : ((2 : Fin 4) : ℕ) = 2 := rfl
    have hn3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [h0, h1, h2, h3, hn0, hn1, hn2, hn3,
      Quadrature.newtonCotesWeight_two_zero, Quadrature.newtonCotesWeight_two_one,
      hF0, hF1, hF2, hF3]
    push_cast; field_simp; norm_num
  have hc : compositeWeightedFT F (Quadrature.newtonCotesWeight 2)
      2 2 (1 / 2) (2 * Real.pi) 0 0 0 = (1 : ℂ) / (2 * (Real.pi : ℂ)) := by
    rw [compositeWeightedFT_apply]; simp_rw [hexp]; rw [Fin.sum_univ_two]
    rw [show (2 + 1 : ℕ) = 3 from rfl]
    simp_rw [Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Quadrature.newtonCotesWeight_two_zero, Quadrature.newtonCotesWeight_two_one,
      Quadrature.newtonCotesWeight_two_two]
    norm_num [F]; field_simp
  refine ⟨hcont, hsupp, hright, ?_⟩
  rw [ht, hc]; intro heq
  have hmul := congrArg (· * (12 * (Real.pi : ℂ))) heq; field_simp at hmul; norm_num at hmul

/-- Folded length-`QN` composite Newton–Cotes weight: `w 0` at `k = 0`, `w 0 + w Q` at interior
panel boundaries `k = Q * p` (`0 < p < N`), and `w (k % Q)` at interior nodes. -/
def foldedWeight (w : ℕ → ℝ) (Q k : ℕ) : ℝ :=
  if k = 0 then w 0 else if k % Q = 0 then w 0 + w Q else w (k % Q)

/-- Definitional formula for `foldedWeight`. -/
theorem foldedWeight_def (w : ℕ → ℝ) (Q : ℕ) : foldedWeight w Q = fun k ↦
    if k = 0 then w 0 else if k % Q = 0 then w 0 + w Q else w (k % Q) := by rfl

/-- Pointwise evaluation formula for `foldedWeight`. -/
@[simp, grind =]
theorem foldedWeight_apply (w : ℕ → ℝ) (Q k : ℕ) :
    foldedWeight w Q k = if k = 0 then w 0 else if k % Q = 0 then w 0 + w Q else w (k % Q) := by rfl

private lemma sum_panel_eq_foldedWeight (w : ℕ → ℝ) (G : ℕ → ℂ) {Q N : ℕ} (hQ : 1 ≤ Q)
    (hGN : G (Q * N) = 0) :
    ∑ p : Fin N, ∑ j : Fin (Q + 1), (w j.1 : ℂ) * G (Q * p.1 + j.1) =
      ∑ k : Fin (Q * N), (foldedWeight w Q k.1 : ℂ) * G k.1 := by
  cases N with
  | zero => simp
  | succ n =>
    have hsplit : ∀ p : Fin (n + 1),
        (∑ j : Fin (Q + 1), (w j.1 : ℂ) * G (Q * p.1 + j.1)) =
          (∑ j : Fin Q, (w j.1 : ℂ) * G (Q * p.1 + j.1)) + (w Q : ℂ) * G (Q * (p.1 + 1)) :=
      fun p ↦ by rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last, mul_add]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib]
    have htail : (∑ p : Fin (n + 1), (w Q : ℂ) * G (Q * (p.1 + 1))) =
        ∑ p : Fin (n + 1), ∑ j : Fin Q,
          if p.1 ≠ 0 ∧ j.1 = 0 then (w Q : ℂ) * G (Q * p.1 + j.1) else 0 := by
      rw [Fin.sum_univ_castSucc, Fin.val_last, hGN, mul_zero, add_zero, Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, ne_eq, not_true_eq_false, false_and,
        Finset.sum_const_zero, zero_add, Fin.val_succ, Nat.succ_ne_zero, not_false_eq_true,
        true_and]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single ⟨0, hQ⟩
        (fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [Fin.val_castSucc]
    rw [htail, ← Finset.sum_add_distrib]
    have hcomb :
        (∑ p : Fin (n + 1),
          ((∑ j : Fin Q, (w j.1 : ℂ) * G (Q * p.1 + j.1)) +
            ∑ j : Fin Q, if p.1 ≠ 0 ∧ j.1 = 0 then (w Q : ℂ) * G (Q * p.1 + j.1) else 0)) =
          ∑ p : Fin (n + 1), ∑ j : Fin Q,
            (foldedWeight w Q (Q * p.1 + j.1) : ℂ) * G (Q * p.1 + j.1) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmod : (Q * p.1 + j.1) % Q = j.1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      rw [foldedWeight_apply]
      by_cases hp0 : p.1 = 0 <;> by_cases hj0 : j.1 = 0
      · simp [hp0, hj0]
      · simp [hp0, hj0, Nat.mod_eq_of_lt j.2]
      · have hQp : Q * p.1 ≠ 0 := (Nat.mul_pos hQ (Nat.pos_of_ne_zero hp0)).ne'
        simp only [hp0, ne_eq, not_false_eq_true, hj0, and_self, ↓reduceIte, add_zero, hQp,
          Nat.mul_mod_right, Complex.ofReal_add]; ring
      · rw [hmod]; simp [hp0, hj0]
    rw [hcomb, (Fintype.sum_prod_type (fun pj : Fin (n + 1) × Fin Q ↦
      (foldedWeight w Q (Q * pj.1.1 + pj.2.1) : ℂ) * G (Q * pj.1.1 + pj.2.1))).symm]
    exact Fintype.sum_equiv (panelEquiv hQ) _ _ fun _ ↦ rfl

private lemma folded_inner_eq (F : ℝ → ℂ) (w : ℕ → ℝ) {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ)
    (β γ : ℝ) (l f : ℕ) (s : ℝ) (hRight : F (inputNode (Q * N) β (Q * N)) = 0) :
    Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) *
          (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
      FastFourier.frft
        (fun k : Fin (Q * N) ↦ (foldedWeight w Q k.1 : ℂ) * F (inputNode (Q * N) β k.1) *
          Complex.exp (-Real.pi * Complex.I * (k : ℂ) * ((Q * N : ℕ) : ℂ) * (frftDelta β γ : ℂ)))
        (((Q * l + f : ℕ) : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ)) =
      ∑ p : Fin N, ∑ j : Fin (Q + 1), (w j.1 : ℂ) * F (inputNode (Q * N) β (Q * p.1 + j.1)) *
        Complex.exp (Complex.I * (outputNode (Q * N) γ (((Q * l + f : ℕ) : ℝ) + s) : ℂ) *
          (inputNode (Q * N) β (Q * p.1 + j.1) : ℂ)) := by
  let G : ℕ → ℂ := fun k ↦ F (inputNode (Q * N) β k) * Complex.exp
    (Complex.I * (outputNode (Q * N) γ (((Q * l + f : ℕ) : ℝ) + s) : ℂ) *
      (inputNode (Q * N) β k : ℂ))
  have hGN : G (Q * N) = 0 := by simp only [G, hRight, zero_mul]
  have hfold := sum_panel_eq_foldedWeight w G hQ hGN
  simp_rw [G, ← mul_assoc] at hfold; rw [hfold]
  have hw := gridSum_eq_frft_inner (fun k : Fin (Q * N) ↦ (foldedWeight w Q k.1 : ℂ)) F β γ
    (((Q * l + f : ℕ) : ℝ) + s)
  push_cast at hw ⊢; exact hw.symm

/-- Repaired length-`QN` single-FRFT formula for `compositeWeightedFT` under `1 ≤ Q` and
boundary vanishing `F(y_{QN}) = 0`. -/
theorem compositeWeightedFT_folded_eq_frft (F : ℝ → ℂ) (w : ℕ → ℝ) {Q : ℕ} (hQ : 1 ≤ Q)
    (N : ℕ) (β γ : ℝ) (l f : ℕ) (s : ℝ) (hRight : F (inputNode (Q * N) β (Q * N)) = 0) :
    compositeWeightedFT F w Q N β γ l f s =
      ((β : ℂ) / (2 * Real.pi)) *
        Complex.exp (-Real.pi * Complex.I * (frftDelta β γ : ℂ) * ((Q * N : ℕ) : ℂ) *
          (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
        FastFourier.frft
          (fun k : Fin (Q * N) ↦ (foldedWeight w Q k.1 : ℂ) * F (inputNode (Q * N) β k.1) *
            Complex.exp
              (-Real.pi * Complex.I * (k : ℂ) * ((Q * N : ℕ) : ℂ) * (frftDelta β γ : ℂ)))
          (((Q * l + f : ℕ) : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ)) := by
  rw [compositeWeightedFT_apply, mul_assoc, folded_inner_eq F w hQ N β γ l f s hRight]

/-- Refutation of the `N * δ` phase in `eq:l116` (`Enhanced_FRFT.tex:429`) at
`Q = 2, N = 1, δ = 1/2`, even with folded weights and `F(y_{QN}) = 0`. -/
theorem eq_l116_ndelta_false :
    let F : ℝ → ℂ := fun y ↦ if y = inputNode 2 1 1 then 1 else 0
    let w := Quadrature.newtonCotesWeight 2
    let δ : ℝ := frftDelta 1 Real.pi
    F (inputNode (2 * 1) 1 (2 * 1)) = 0 ∧
      FastFourier.frft
          (fun k : Fin (2 * 1) ↦ (foldedWeight w 2 k.1 : ℂ) * F (inputNode (2 * 1) 1 k.1) *
            Complex.exp (-Real.pi * Complex.I * (k : ℂ) * (1 : ℂ) * (δ : ℂ)))
          ((2 * 0 + 1 : ℕ) : ℂ) (-(δ : ℂ)) ≠
        FastFourier.frft (tildeFQNOuter F w 2 1 1 Real.pi 0 1 0) 1 (-(δ : ℂ)) := by
  intro F w δ
  have hδ : frftDelta 1 Real.pi = 1 / 2 := by
    simp [frftDelta_apply]; field_simp [Real.pi_ne_zero]
  have hF0 : F (inputNode (2 * 1) 1 0) = 0 := by simp [F, inputNode_apply]
  have hF1 : F (inputNode (2 * 1) 1 1) = 1 := by simp [F, inputNode_apply]
  have hF2 : F (inputNode (2 * 1) 1 (2 * 0 + 2)) = 0 := by simp [F, inputNode_apply]; norm_num
  have hLHS : FastFourier.frft
      (fun k : Fin (2 * 1) ↦ (foldedWeight w 2 k.1 : ℂ) * F (inputNode (2 * 1) 1 k.1) *
        Complex.exp (-Real.pi * Complex.I * (k : ℂ) * (1 : ℂ) * (δ : ℂ)))
      ((2 * 0 + 1 : ℕ) : ℂ) (-(δ : ℂ)) = (4 / 3 : ℂ) * Complex.I := by
    rw [FastFourier.frft_apply_complex, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one]; rw [hF0, hF1]
    simp only [w, δ, hδ, foldedWeight_apply, one_ne_zero, ↓reduceIte, Nat.one_mod,
      Quadrature.newtonCotesWeight_two_one, mul_zero, zero_mul, zero_add, mul_one, Nat.cast_one]
    push_cast; rw [mul_assoc, ← Complex.exp_add, show -Real.pi * Complex.I * (1 / 2 : ℂ) +
      -2 * Real.pi * Complex.I * -(1 / 2 : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hRHS :
      FastFourier.frft (tildeFQNOuter F w 2 1 1 Real.pi 0 1 0) 1 (-(δ : ℂ)) = (4 / 3 : ℂ) := by
    rw [FastFourier.frft_apply_complex, Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, tildeFQNOuter_apply,
      FastFourier.frft_apply_complex, Fin.sum_univ_one, tildeFQNInner_apply]
    rw [show F (inputNode (2 * 1) 1 (2 * 0 + 0)) = 0 from hF0,
      show F (inputNode (2 * 1) 1 (2 * 0 + 1)) = 1 from hF1, hF2]
    simp only [w, δ, hδ, Quadrature.newtonCotesWeight_two_one, Nat.cast_zero, Nat.cast_one,
      mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_add, add_zero]
    push_cast; rw [mul_assoc, ← Complex.exp_add, show 2 * Real.pi * Complex.I * (1 / 2 : ℂ) *
      (0 - 2 / 2 : ℂ) + -2 * Real.pi * Complex.I * -(1 / 2 : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one]
  refine ⟨by simpa using hF2, ?_⟩
  rw [hLHS, hRHS]; intro heq; have him := congrArg Complex.im heq; norm_num at him

/-- Refutation of the `N * δ` phase in `eq:l121` (`Enhanced_FRFT.tex:509`) at
`Q = 2, N = 1, δ = 1/2`. -/
theorem eq_l121_ndelta_false :
    let F : ℝ → ℂ := fun y ↦ if y = inputNode 2 1 1 then 1 else 0
    let w := Quadrature.newtonCotesWeight 2
    let δ : ℝ := frftDelta 1 Real.pi
    FastFourier.frft
        (fun k : Fin (2 * 1) ↦ (foldedWeight w 2 k.1 : ℂ) * F (inputNode (2 * 1) 1 k.1) *
          Complex.exp (-Real.pi * Complex.I * (k : ℂ) * (1 : ℂ) * (δ : ℂ)))
        ((2 * 0 + 1 : ℕ) : ℂ) (-(δ : ℂ)) ≠
      FastFourier.frft (tildeFNQOuter F w 2 1 1 Real.pi 0 1 0)
        ((0 : ℂ) + ((1 : ℂ) + 0) / 2) (-(δ : ℂ) * (2 : ℂ) ^ 2) := by
  intro F w δ
  have hne := eq_l116_ndelta_false.2
  have h0 := tildeFQN_inner_eq F w (Q := 2) (N := 1) (by decide) 1 Real.pi 0 1 0
  have h1 := tildeFNQ_inner_eq F w (Q := 2) (N := 1) (by decide) 1 Real.pi 0 1 0
  have hRHS : FastFourier.frft (tildeFQNOuter F w 2 1 1 Real.pi 0 1 0) 1 (-(δ : ℂ)) =
      FastFourier.frft (tildeFNQOuter F w 2 1 1 Real.pi 0 1 0)
        ((0 : ℂ) + ((1 : ℂ) + 0) / 2) (-(δ : ℂ) * (2 : ℂ) ^ 2) := by
    convert mul_left_cancel₀ (Complex.exp_ne_zero _) (h0.trans h1.symm) <;> norm_num
  rwa [← hRHS]

/-- Repaired `eq:l116`: restoring `M * δ` and `foldedWeight w Q` under `1 ≤ Q` and
`F(y_{QN}) = 0`. -/
theorem eq_l116_repaired (F : ℝ → ℂ) (w : ℕ → ℝ) {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ)
    (β γ : ℝ) (l f : ℕ) (s : ℝ) (hRight : F (inputNode (Q * N) β (Q * N)) = 0) :
    FastFourier.frft
        (fun k : Fin (Q * N) ↦ (foldedWeight w Q k.1 : ℂ) * F (inputNode (Q * N) β k.1) *
          Complex.exp (-Real.pi * Complex.I * (k : ℂ) * ((Q * N : ℕ) : ℂ) * (frftDelta β γ : ℂ)))
        (((Q * l + f : ℕ) : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ)) =
      FastFourier.frft (tildeFQNOuter F w Q N β γ l f s)
        ((f : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ)) :=
  mul_left_cancel₀ (Complex.exp_ne_zero _)
    ((folded_inner_eq F w hQ N β γ l f s hRight).trans
      (tildeFQN_inner_eq F w (N := N) hQ β γ l f s).symm)

/-- Repaired `eq:l121`: restoring `M * δ` and `foldedWeight w Q` under `1 ≤ Q` and
`F(y_{QN}) = 0`. -/
theorem eq_l121_repaired (F : ℝ → ℂ) (w : ℕ → ℝ) {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ)
    (β γ : ℝ) (l f : ℕ) (s : ℝ) (hRight : F (inputNode (Q * N) β (Q * N)) = 0) :
    FastFourier.frft
        (fun k : Fin (Q * N) ↦ (foldedWeight w Q k.1 : ℂ) * F (inputNode (Q * N) β k.1) *
          Complex.exp (-Real.pi * Complex.I * (k : ℂ) * ((Q * N : ℕ) : ℂ) * (frftDelta β γ : ℂ)))
        (((Q * l + f : ℕ) : ℂ) + (s : ℂ)) (-(frftDelta β γ : ℂ)) =
      FastFourier.frft (tildeFNQOuter F w Q N β γ l f s)
        ((l : ℂ) + ((f : ℂ) + (s : ℂ)) / (Q : ℂ)) (-(frftDelta β γ : ℂ) * (Q : ℂ) ^ 2) :=
  mul_left_cancel₀ (Complex.exp_ne_zero _)
    ((folded_inner_eq F w hQ N β γ l f s hRight).trans
      (tildeFNQ_inner_eq F w (N := N) hQ β γ l f s).symm)

end Papers.arxiv_2311_16379
