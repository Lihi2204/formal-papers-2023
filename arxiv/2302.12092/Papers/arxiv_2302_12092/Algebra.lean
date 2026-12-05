module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Kosovalic, Brian Pigott, "Hopf-Like
   Bifurcation in a Wave Equation at a Removable Singularity", arXiv:2302.12092,
   https://arxiv.org/abs/2302.12092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12092.Space

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Sobolev Banach Algebra, Odd Powers, and Differentiation on `WaveX`

This module develops the supercritical (`1 < s`) Banach algebra structure, uniform Sobolev
constant bounds, `isOddInX`/`isEvenInX` multiplication parity, polynomial powers `sobolevPow`,
binomial expansions, telescoping Lipschitz estimates, and `HasDerivAt` differentiation on
`WaveX s` for Kosovali\'c--Pigott, *Hopf-like bifurcation in a wave equation at a removable
singularity* (`revision_2023.tex`).

## Main declarations

* **Uniform Sobolev constant bounds**:
  `Papers.arxiv_2302_12092.embeddingConst_antitone_box2Pi`,
  `Papers.arxiv_2302_12092.algConst_le_of_Icc`, `Papers.arxiv_2302_12092.waveAlgBound`,
  `Papers.arxiv_2302_12092.waveAlgBound_def`, `Papers.arxiv_2302_12092.waveAlgBound_pos`,
  `Papers.arxiv_2302_12092.algConst_sub_one_le_waveAlgBound`,
  `Papers.arxiv_2302_12092.embeddingConst_sub_one_le_waveAlgBound`.
* **Multiplication parity and multiplicative unit**:
  `Papers.arxiv_2302_12092.mul_isOddInX_isOddInX`,
  `Papers.arxiv_2302_12092.mul_isEvenInX_isOddInX`,
  `Papers.arxiv_2302_12092.mul_isOddInX_isEvenInX`,
  `Papers.arxiv_2302_12092.mul_isEvenInX_isEvenInX`,
  `Papers.arxiv_2302_12092.conj_single_zero_one`,
  `Papers.arxiv_2302_12092.isEvenInX_single_zero_one`,
  `Papers.arxiv_2302_12092.mul_single_zero_one_left`,
  `Papers.arxiv_2302_12092.mul_single_zero_one_right`,
  `Papers.arxiv_2302_12092.toSubBox_single`, `Papers.arxiv_2302_12092.toSubBox_mul`.
* **Sobolev powers and algebraic identities**: `Papers.arxiv_2302_12092.sobolevPow`,
  `Papers.arxiv_2302_12092.sobolevPow_zero`, `Papers.arxiv_2302_12092.sobolevPow_succ`,
  `Papers.arxiv_2302_12092.sobolevPow_one`, `Papers.arxiv_2302_12092.sobolevPow_add`,
  `Papers.arxiv_2302_12092.mul_sobolevPow_comm`, `Papers.arxiv_2302_12092.eval_sobolevPow`,
  `Papers.arxiv_2302_12092.conj_sobolevPow`, `Papers.arxiv_2302_12092.sobolevPow_real_smul`,
  `Papers.arxiv_2302_12092.inclusion_sobolevPow`,
  `Papers.arxiv_2302_12092.isEvenInX_sobolevPow_even`,
  `Papers.arxiv_2302_12092.isOddInX_sobolevPow_odd`,
  `Papers.arxiv_2302_12092.norm_sobolevPow_le`,
  `Papers.arxiv_2302_12092.sobolevPow_mul_sobolevPow_mem_waveXSubmodule`,
  `Papers.arxiv_2302_12092.sobolevPow_sub`, `Papers.arxiv_2302_12092.norm_sobolevPow_sub_le`,
  `Papers.arxiv_2302_12092.sobolevPow_binomial_add`.
* **`WaveX` odd-power, perturbation, and differentiation API**:
  `Papers.arxiv_2302_12092.waveOddPow`, `Papers.arxiv_2302_12092.waveOddPow_def`,
  `Papers.arxiv_2302_12092.waveOddPow_coe`, `Papers.arxiv_2302_12092.waveOddPow_one`,
  `Papers.arxiv_2302_12092.waveOddPow_real_smul`, `Papers.arxiv_2302_12092.waveOddPow_neg`,
  `Papers.arxiv_2302_12092.waveXInclusion_waveOddPow`,
  `Papers.arxiv_2302_12092.norm_waveOddPow_le`, `Papers.arxiv_2302_12092.eval_waveOddPow`,
  `Papers.arxiv_2302_12092.waveBinomialRest`, `Papers.arxiv_2302_12092.waveBinomialRest_def`,
  `Papers.arxiv_2302_12092.waveBinomialRest_coe`, `Papers.arxiv_2302_12092.waveOddPow_add`,
  `Papers.arxiv_2302_12092.waveOddPow_sub_bound`,
  `Papers.arxiv_2302_12092.norm_waveBinomialRest_sub_le`,
  `Papers.arxiv_2302_12092.norm_waveBinomialRest_le`,
  `Papers.arxiv_2302_12092.waveOddPowDerivTerm`,
  `Papers.arxiv_2302_12092.waveOddPowDerivTerm_def`,
  `Papers.arxiv_2302_12092.waveOddPowDerivTerm_coe`,
  `Papers.arxiv_2302_12092.norm_waveOddPowDerivTerm_le`,
  `Papers.arxiv_2302_12092.hasDerivAt_waveOddPow`,
  `Papers.arxiv_2302_12092.hasDerivAt_waveBinomialRest`.
* **Parity witnesses**: `Papers.arxiv_2302_12092.not_mem_waveXSubmodule_mul_cosSinMode`,
  `Papers.arxiv_2302_12092.waveOddPow_sinSinMode_mem`.

## Source correspondence

* Section 2.1.1 (, `\eqref{algebra}`):
  `Papers.arxiv_2302_12092.embeddingConst_antitone_box2Pi`,
  `Papers.arxiv_2302_12092.algConst_le_of_Icc`, `Papers.arxiv_2302_12092.sobolevPow`,
  `Papers.arxiv_2302_12092.norm_sobolevPow_le`, `Papers.arxiv_2302_12092.waveOddPow`.
* Section 3: `Papers.arxiv_2302_12092.waveAlgBound`,
  `Papers.arxiv_2302_12092.algConst_sub_one_le_waveAlgBound`,
  `Papers.arxiv_2302_12092.embeddingConst_sub_one_le_waveAlgBound`.
* Section 4.2:
  `Papers.arxiv_2302_12092.waveBinomialRest`, `Papers.arxiv_2302_12092.waveOddPow_add`,
  `Papers.arxiv_2302_12092.norm_waveBinomialRest_le`,
  `Papers.arxiv_2302_12092.norm_waveBinomialRest_sub_le`,
  `Papers.arxiv_2302_12092.waveOddPowDerivTerm`,
  `Papers.arxiv_2302_12092.hasDerivAt_waveOddPow`,
  `Papers.arxiv_2302_12092.hasDerivAt_waveBinomialRest`.

## Formalization notes

None for the algebraic and differentiation identities; `PeriodicBox.algConst box2PiLen s` gives
the explicit Banach algebra constant `2 ^ (s + 1) * PeriodicBox.embeddingConst box2PiLen s` in
place of the paper's unproved `2 ^ (2 * s)` constant in `\eqref{algebra}`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2302_12092

/-! ### 1. Uniform Sobolev Constant Bounds on `(0, 2π)^2` -/

section UniformBounds

/-- Antitonicity of `PeriodicBox.embeddingConst box2PiLen` in the supercritical order `s > 1`. -/
theorem embeddingConst_antitone_box2Pi {r s : ℝ} (hr : 1 < r) (hrs : r ≤ s) :
    PeriodicBox.embeddingConst box2PiLen s ≤ PeriodicBox.embeddingConst box2PiLen r := by
  have hr2 : ((2 : ℕ) : ℝ) / 2 < r := by norm_num; exact hr
  have hs2 : ((2 : ℕ) : ℝ) / 2 < s := by norm_num; linarith
  rw [PeriodicBox.embeddingConst_def, PeriodicBox.embeddingConst_def]
  refine Real.sqrt_le_sqrt <| mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.2 (PeriodicBox.boxVol_pos box2PiLen).le)
  refine (PeriodicBox.summable_inv_one_add_freqSq_rpow box2PiLen hs2).tsum_le_tsum
    (fun m ↦ ?_) (PeriodicBox.summable_inv_one_add_freqSq_rpow box2PiLen hr2)
  have hbase : 1 ≤ 1 + PeriodicBox.freqSq box2PiLen m :=
    le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg box2PiLen m)
  exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)

/-- Uniform upper bound on `PeriodicBox.algConst box2PiLen s` over a closed supercritical
interval `s ∈ [s₀, s₁]` with `1 < s₀`. -/
theorem algConst_le_of_Icc {s₀ s s₁ : ℝ} (hs₀ : 1 < s₀) (h0 : s₀ ≤ s) (h1 : s ≤ s₁) :
    PeriodicBox.algConst box2PiLen s ≤
      (2 : ℝ) ^ (s₁ + 1) * PeriodicBox.embeddingConst box2PiLen s₀ := by
  rw [PeriodicBox.algConst_def]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
    (embeddingConst_antitone_box2Pi hs₀ h0)
    (PeriodicBox.embeddingConst_nonneg box2PiLen s)
    (by positivity)

/-- Uniform upper bound for `PeriodicBox.algConst box2PiLen (s - 1)` and
`PeriodicBox.embeddingConst box2PiLen (s - 1)` across `s ∈ [k₀ + 10, k₀ + 20]`. -/
def waveAlgBound (k₀ : ℕ) : ℝ :=
  (2 : ℝ) ^ ((k₀ : ℝ) + 20) * PeriodicBox.embeddingConst box2PiLen ((k₀ : ℝ) + 9)

theorem waveAlgBound_def (k₀ : ℕ) :
    waveAlgBound k₀ =
      (2 : ℝ) ^ ((k₀ : ℝ) + 20) * PeriodicBox.embeddingConst box2PiLen ((k₀ : ℝ) + 9) := rfl

/-- Strict positivity of `waveAlgBound k₀`. -/
theorem waveAlgBound_pos (k₀ : ℕ) : 0 < waveAlgBound k₀ := by
  rw [waveAlgBound_def]
  have hk : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
  have hlt : ((2 : ℕ) : ℝ) / 2 < (k₀ : ℝ) + 9 := by norm_num; linarith
  exact mul_pos (by positivity) (PeriodicBox.embeddingConst_pos box2PiLen hlt)

/-- Uniform bound `PeriodicBox.algConst box2PiLen (s - 1) ≤ waveAlgBound k₀` for `k₀ ≥ 2` and
`s ∈ [k₀ + 10, k₀ + 20]`. -/
theorem algConst_sub_one_le_waveAlgBound {k₀ : ℕ} (hk₀ : 2 ≤ k₀) {s : ℝ}
    (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20) :
    PeriodicBox.algConst box2PiLen (s - 1) ≤ waveAlgBound k₀ := by
  have hk₀' : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀
  have h1 : 1 < (k₀ : ℝ) + 9 := by linarith
  simpa only [waveAlgBound_def, show ((k₀ : ℝ) + 19) + 1 = (k₀ : ℝ) + 20 by ring] using
    algConst_le_of_Icc (s := s - 1) (s₁ := (k₀ : ℝ) + 19) h1 (by linarith) (by linarith)

/-- Uniform bound `PeriodicBox.embeddingConst box2PiLen (s - 1) ≤ waveAlgBound k₀` for `k₀ ≥ 2`
and `s ∈ [k₀ + 10, k₀ + 20]`. -/
theorem embeddingConst_sub_one_le_waveAlgBound {k₀ : ℕ} (hk₀ : 2 ≤ k₀) {s : ℝ}
    (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20) :
    PeriodicBox.embeddingConst box2PiLen (s - 1) ≤ waveAlgBound k₀ := by
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (s - 1 + 1) := by
    have hk₀' : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀
    exact Real.one_le_rpow one_le_two (by linarith)
  calc
    PeriodicBox.embeddingConst box2PiLen (s - 1)
      ≤ (2 : ℝ) ^ (s - 1 + 1) * PeriodicBox.embeddingConst box2PiLen (s - 1) :=
        le_mul_of_one_le_left (PeriodicBox.embeddingConst_nonneg box2PiLen (s - 1)) h2
    _ = PeriodicBox.algConst box2PiLen (s - 1) := (PeriodicBox.algConst_def box2PiLen (s - 1)).symm
    _ ≤ waveAlgBound k₀ := algConst_sub_one_le_waveAlgBound hk₀ hs0 hs1

end UniformBounds

/-! ### 2. Multiplication Parity and Unit under `PeriodicBox.mul` -/

section MultiplicationParity

private def flipXEquiv : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun m := ![m 0, -m 1]
  invFun m := ![m 0, -m 1]
  left_inv m := by ext i; fin_cases i <;> simp
  right_inv m := by ext i; fin_cases i <;> simp

private theorem flipXEquiv_apply (m : Fin 2 → ℤ) : flipXEquiv m = ![m 0, -m 1] := rfl

private theorem sub_flipXEquiv (n k : ℤ) (m : Fin 2 → ℤ) :
    ![n, -k] - flipXEquiv m = flipXEquiv (![n, k] - m) := by
  ext i
  fin_cases i
  · rfl
  · change -k - -m 1 = -(k - m 1)
    ring

private theorem coeff_flipX_of_isOddInX {s : ℝ} {u : PeriodicBox.PeriodicBoxSobolev box2PiLen s}
    (hu : isOddInX u) (m : Fin 2 → ℤ) : u.coeff (flipXEquiv m) = -u.coeff m := by
  have hm : ![m 0, m 1] = m := by ext i; fin_cases i <;> rfl
  simpa only [flipXEquiv_apply, hm] using hu (m 0) (m 1)

private theorem coeff_flipX_of_isEvenInX {s : ℝ} {u : PeriodicBox.PeriodicBoxSobolev box2PiLen s}
    (hu : isEvenInX u) (m : Fin 2 → ℤ) : u.coeff (flipXEquiv m) = u.coeff m := by
  have hm : ![m 0, m 1] = m := by ext i; fin_cases i <;> rfl
  simpa only [flipXEquiv_apply, hm] using hu (m 0) (m 1)

private theorem mul_coeff_flipX {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s)
    (u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (n k : ℤ) :
    (PeriodicBox.mul hs u v).coeff ![n, -k] =
      ∑' m : Fin 2 → ℤ, u.coeff (flipXEquiv m) * v.coeff (flipXEquiv (![n, k] - m)) := by
  rw [PeriodicBox.mul_coeff, ← flipXEquiv.tsum_eq]
  exact tsum_congr fun m ↦ by rw [sub_flipXEquiv]

/-- The product of two spatially odd functions is spatially even. -/
theorem mul_isOddInX_isOddInX {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s)
    {u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s} (hu : isOddInX u) (hv : isOddInX v) :
    isEvenInX (PeriodicBox.mul hs u v) := fun n k ↦ by
  rw [mul_coeff_flipX hs u v n k, PeriodicBox.mul_coeff]
  exact tsum_congr fun m ↦ by
    rw [coeff_flipX_of_isOddInX hu, coeff_flipX_of_isOddInX hv, neg_mul_neg]

/-- The product of a spatially even function and a spatially odd function is spatially odd. -/
theorem mul_isEvenInX_isOddInX {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s)
    {u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s} (hu : isEvenInX u) (hv : isOddInX v) :
    isOddInX (PeriodicBox.mul hs u v) := fun n k ↦ by
  rw [mul_coeff_flipX hs u v n k, PeriodicBox.mul_coeff, ← tsum_neg]
  exact tsum_congr fun m ↦ by
    rw [coeff_flipX_of_isEvenInX hu, coeff_flipX_of_isOddInX hv, mul_neg]

/-- The product of a spatially odd function and a spatially even function is spatially odd. -/
theorem mul_isOddInX_isEvenInX {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s)
    {u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s} (hu : isOddInX u) (hv : isEvenInX v) :
    isOddInX (PeriodicBox.mul hs u v) := by
  rw [PeriodicBox.mul_comm]
  exact mul_isEvenInX_isOddInX hs hv hu

/-- The product of two spatially even functions is spatially even. -/
theorem mul_isEvenInX_isEvenInX {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s)
    {u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s} (hu : isEvenInX u) (hv : isEvenInX v) :
    isEvenInX (PeriodicBox.mul hs u v) := fun n k ↦ by
  rw [mul_coeff_flipX hs u v n k, PeriodicBox.mul_coeff]
  exact tsum_congr fun m ↦ by
    rw [coeff_flipX_of_isEvenInX hu, coeff_flipX_of_isEvenInX hv]

/-- The constant unit mode `PeriodicBox.single box2PiLen s 0 1` is Fourier-real. -/
@[simp] theorem conj_single_zero_one (s : ℝ) :
    PeriodicBox.conj (PeriodicBox.single box2PiLen s 0 1) =
      PeriodicBox.single box2PiLen s 0 1 := by
  ext m
  simp only [PeriodicBox.conj_coeff, PeriodicBox.single_coeff, neg_eq_zero]
  split_ifs <;> simp

/-- The constant unit mode `PeriodicBox.single box2PiLen s 0 1` is spatially even. -/
theorem isEvenInX_single_zero_one (s : ℝ) :
    isEvenInX (PeriodicBox.single box2PiLen s 0 1) := fun n k ↦ by
  simp only [PeriodicBox.single_coeff]
  have heq : (![n, -k] = (0 : Fin 2 → ℤ)) ↔ (![n, k] = (0 : Fin 2 → ℤ)) := by
    simp [funext_iff, Fin.forall_fin_two]
  simp only [heq]

@[simp] theorem mul_single_zero_one_left {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    PeriodicBox.mul hs (PeriodicBox.single box2PiLen s 0 1) u = u := by
  ext k
  rw [PeriodicBox.mul_coeff, tsum_eq_single (0 : Fin 2 → ℤ) (fun m hm ↦ by simp [hm])]
  simp

@[simp] theorem mul_single_zero_one_right {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    PeriodicBox.mul hs u (PeriodicBox.single box2PiLen s 0 1) = u := by
  rw [PeriodicBox.mul_comm, mul_single_zero_one_left]

@[simp] theorem toSubBox_single (s : ℝ) (k : Fin 2 → ℤ) (c : ℂ) :
    toSubBox (PeriodicBox.single box2PiLen s k c) =
      PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) s k c := by
  ext m
  rw [toSubBox_coeff, PeriodicBox.single_coeff, PeriodicBox.single_coeff]

@[simp] theorem toSubBox_mul {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s)
    (u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    toSubBox (PeriodicBox.mul hs u v) = PeriodicBox.mul hs (toSubBox u) (toSubBox v) := by
  ext k
  rw [toSubBox_coeff, PeriodicBox.mul_coeff, PeriodicBox.mul_coeff]
  simp only [toSubBox_coeff]

end MultiplicationParity

/-! ### 3. Sobolev Powers, Binomial Expansion, and Telescoping Difference -/

section SobolevPowers

private theorem two_div_two_lt {s : ℝ} (hs : 1 < s) : ((2 : ℕ) : ℝ) / 2 < s := by
  norm_num; exact hs

private theorem mul_sum {ι : Type*} {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s) (S : Finset ι)
    (a : PeriodicBox.PeriodicBoxSobolev box2PiLen s)
    (f : ι → PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    PeriodicBox.mul hs a (∑ i ∈ S, f i) = ∑ i ∈ S, PeriodicBox.mul hs a (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, PeriodicBox.mul_add, ih, Finset.sum_insert hi]

/-- Natural-number powers `u ^ n` under the supercritical Banach algebra multiplication
`PeriodicBox.mul` on `PeriodicBoxSobolev box2PiLen s` (`1 < s`). -/
def sobolevPow {s : ℝ} (hs : 1 < s) (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    ℕ → PeriodicBox.PeriodicBoxSobolev box2PiLen s
  | 0 => PeriodicBox.single box2PiLen s 0 1
  | n + 1 => PeriodicBox.mul (by norm_num; exact hs) u (sobolevPow hs u n)

@[simp] theorem sobolevPow_zero {s : ℝ} (hs : 1 < s)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    sobolevPow hs u 0 = PeriodicBox.single box2PiLen s 0 1 := rfl

/-- Successor recursion formula `sobolevPow hs u (n + 1) = u * sobolevPow hs u n`. -/
theorem sobolevPow_succ {s : ℝ} (hs : 1 < s)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (n : ℕ) :
    sobolevPow hs u (n + 1) =
      PeriodicBox.mul (by norm_num; exact hs) u (sobolevPow hs u n) := rfl

@[simp] theorem sobolevPow_one {s : ℝ} (hs : 1 < s)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    sobolevPow hs u 1 = u := by
  rw [sobolevPow_succ, sobolevPow_zero, mul_single_zero_one_right]

/-- Multiplicativity `u ^ (m + n) = u ^ m * u ^ n` for `sobolevPow`. -/
theorem sobolevPow_add {s : ℝ} (hs : 1 < s)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (m n : ℕ) :
    sobolevPow hs u (m + n) =
      PeriodicBox.mul (by norm_num; exact hs) (sobolevPow hs u m) (sobolevPow hs u n) := by
  induction m with
  | zero => rw [Nat.zero_add, sobolevPow_zero, mul_single_zero_one_left]
  | succ m ih =>
    rw [Nat.succ_add, sobolevPow_succ, sobolevPow_succ, ih, PeriodicBox.mul_assoc]

/-- Commutativity of multiplication with `sobolevPow`: `u * u ^ n = u ^ n * u`. -/
theorem mul_sobolevPow_comm {s : ℝ} (hs : 1 < s)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (n : ℕ) :
    PeriodicBox.mul (by norm_num; exact hs) u (sobolevPow hs u n) =
      PeriodicBox.mul (by norm_num; exact hs) (sobolevPow hs u n) u :=
  PeriodicBox.mul_comm (two_div_two_lt hs) u (sobolevPow hs u n)

/-- Pointwise Fourier evaluation intertwines `sobolevPow hs u n` with `(eval u x) ^ n`. -/
theorem eval_sobolevPow {s : ℝ} (hs : 1 < s)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (n : ℕ) (x : Fin 2 → ℝ) :
    PeriodicBox.eval box2PiZero box2PiLen (toSubBox (sobolevPow hs u n)) x =
      (PeriodicBox.eval box2PiZero box2PiLen (toSubBox u) x) ^ n := by
  induction n with
  | zero =>
    rw [sobolevPow_zero, toSubBox_single, PeriodicBox.eval_single, PeriodicBox.boxChar_zero,
      mul_one, pow_zero]
  | succ n ih =>
    rw [sobolevPow_succ, toSubBox_mul,
      PeriodicBox.eval_mul box2PiZero box2PiLen (two_div_two_lt hs), ih, pow_succ']

/-- Fourier conjugation commutes with `sobolevPow`. -/
@[simp] theorem conj_sobolevPow {s : ℝ} (hs : 1 < s)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (n : ℕ) :
    PeriodicBox.conj (sobolevPow hs u n) = sobolevPow hs (PeriodicBox.conj u) n := by
  induction n with
  | zero => rw [sobolevPow_zero, sobolevPow_zero, conj_single_zero_one]
  | succ n ih => rw [sobolevPow_succ, sobolevPow_succ, PeriodicBox.conj_mul, ih]

/-- Real scalar homogeneity `(c • u) ^ n = c ^ n • u ^ n` for `sobolevPow`. -/
theorem sobolevPow_real_smul {s : ℝ} (hs : 1 < s) (c : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (n : ℕ) :
    sobolevPow hs (c • u) n = (c ^ n) • sobolevPow hs u n := by
  induction n with
  | zero => simp [sobolevPow_zero]
  | succ n ih =>
    rw [sobolevPow_succ, sobolevPow_succ, ih, ← Complex.coe_smul c u,
      ← Complex.coe_smul (c ^ n) (sobolevPow hs u n), PeriodicBox.smul_mul, PeriodicBox.mul_smul,
      smul_smul, ← Complex.coe_smul]
    congr 1
    push_cast
    ring

/-- Compatibility of `sobolevPow` with Sobolev inclusions (`1 < r ≤ s`). -/
theorem inclusion_sobolevPow {r s : ℝ} (hr : 1 < r) (hrs : r ≤ s)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (n : ℕ) :
    PeriodicBox.inclusion hrs (sobolevPow (hr.trans_le hrs) u n) =
      sobolevPow hr (PeriodicBox.inclusion hrs u) n := by
  induction n with
  | zero => ext k; simp [sobolevPow_zero]
  | succ n ih =>
    ext k
    simp only [sobolevPow_succ, PeriodicBox.inclusion_coeff, PeriodicBox.mul_coeff]
    exact tsum_congr fun m ↦ by rw [← ih]; simp

private theorem parity_sobolevPow_two_mul {s : ℝ} (hs : 1 < s)
    {u : PeriodicBox.PeriodicBoxSobolev box2PiLen s} (hu : isOddInX u) (p : ℕ) :
    isEvenInX (sobolevPow hs u (2 * p)) ∧ isOddInX (sobolevPow hs u (2 * p + 1)) := by
  induction p with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa only [Nat.mul_zero, sobolevPow_zero] using isEvenInX_single_zero_one s
    · simpa only [Nat.mul_zero, Nat.zero_add, sobolevPow_one] using hu
  | succ p ih =>
    have hev : isEvenInX (sobolevPow hs u (2 * (p + 1))) := by
      rw [show 2 * (p + 1) = (2 * p + 1) + 1 by ring, sobolevPow_succ]
      exact mul_isOddInX_isOddInX (two_div_two_lt hs) hu ih.2
    refine ⟨hev, ?_⟩
    rw [sobolevPow_succ]
    exact mul_isOddInX_isEvenInX (two_div_two_lt hs) hu hev

/-- Even powers of a spatially odd function are spatially even. -/
theorem isEvenInX_sobolevPow_even {s : ℝ} (hs : 1 < s)
    {u : PeriodicBox.PeriodicBoxSobolev box2PiLen s} (hu : isOddInX u)
    {n : ℕ} (hn : Even n) : isEvenInX (sobolevPow hs u n) := by
  rcases hn with ⟨p, rfl⟩
  rw [← two_mul]
  exact (parity_sobolevPow_two_mul hs hu p).1

/-- Odd powers of a spatially odd function are spatially odd. -/
theorem isOddInX_sobolevPow_odd {s : ℝ} (hs : 1 < s)
    {u : PeriodicBox.PeriodicBoxSobolev box2PiLen s} (hu : isOddInX u)
    {n : ℕ} (hn : Odd n) : isOddInX (sobolevPow hs u n) := by
  rcases hn with ⟨p, rfl⟩
  exact (parity_sobolevPow_two_mul hs hu p).2

/-- Sobolev norm bound for `sobolevPow hs u n` when `1 ≤ n`:
`‖sobolevPow hs u n‖ ≤ PeriodicBox.algConst box2PiLen s ^ (n - 1) * ‖u‖ ^ n`. -/
theorem norm_sobolevPow_le {s : ℝ} (hs : 1 < s)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) {n : ℕ} (hn : 1 ≤ n) :
    ‖sobolevPow hs u n‖ ≤ PeriodicBox.algConst box2PiLen s ^ (n - 1) * ‖u‖ ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sobolevPow_succ, Nat.add_sub_cancel]
    have hmul := PeriodicBox.norm_mul_le (two_div_two_lt hs) u (sobolevPow hs u n)
    have hC : 0 ≤ PeriodicBox.algConst box2PiLen s := PeriodicBox.algConst_nonneg box2PiLen s
    calc
      ‖PeriodicBox.mul (two_div_two_lt hs) u (sobolevPow hs u n)‖
        ≤ PeriodicBox.algConst box2PiLen s * ‖u‖ * ‖sobolevPow hs u n‖ := hmul
      _ ≤ PeriodicBox.algConst box2PiLen s * ‖u‖ *
            (PeriodicBox.algConst box2PiLen s ^ (n - 1) * ‖u‖ ^ n) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg hC (norm_nonneg u))
      _ = PeriodicBox.algConst box2PiLen s ^ n * ‖u‖ ^ (n + 1) := by
          have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
          rw [← hsub, pow_succ (PeriodicBox.algConst box2PiLen s), pow_succ ‖u‖]
          conv_lhs => rw [hsub]
          ring

private theorem norm_mul_sobolevPow_le {s : ℝ} (hs : 1 < s)
    (u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s) {a b : ℕ} (hab : 1 ≤ a + b) :
    ‖PeriodicBox.mul (two_div_two_lt hs) (sobolevPow hs u a) (sobolevPow hs v b)‖ ≤
      PeriodicBox.algConst box2PiLen s ^ (a + b - 1) * ‖u‖ ^ a * ‖v‖ ^ b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_add] at hab ⊢
    rw [sobolevPow_zero, mul_single_zero_one_left, pow_zero, mul_one]
    exact norm_sobolevPow_le hs v hab
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [add_zero] at hab ⊢
      rw [sobolevPow_zero, mul_single_zero_one_right, pow_zero, mul_one]
      exact norm_sobolevPow_le hs u hab
    · have hmul := PeriodicBox.norm_mul_le (two_div_two_lt hs) (sobolevPow hs u a)
        (sobolevPow hs v b)
      have hC : 0 ≤ PeriodicBox.algConst box2PiLen s := PeriodicBox.algConst_nonneg box2PiLen s
      have hua := norm_sobolevPow_le hs u ha
      have hvb := norm_sobolevPow_le hs v hb
      have hexp : 1 + (a - 1) + (b - 1) = a + b - 1 := by omega
      calc
        ‖PeriodicBox.mul (two_div_two_lt hs) (sobolevPow hs u a) (sobolevPow hs v b)‖
          ≤ PeriodicBox.algConst box2PiLen s * ‖sobolevPow hs u a‖ * ‖sobolevPow hs v b‖ := hmul
        _ ≤ PeriodicBox.algConst box2PiLen s *
              (PeriodicBox.algConst box2PiLen s ^ (a - 1) * ‖u‖ ^ a) *
              (PeriodicBox.algConst box2PiLen s ^ (b - 1) * ‖v‖ ^ b) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hua hC) hvb (norm_nonneg _)
              (mul_nonneg hC (by positivity))
        _ = PeriodicBox.algConst box2PiLen s ^ (1 + (a - 1) + (b - 1)) * ‖u‖ ^ a * ‖v‖ ^ b := by
            rw [pow_add, pow_add, pow_one]; ring
        _ = PeriodicBox.algConst box2PiLen s ^ (a + b - 1) * ‖u‖ ^ a * ‖v‖ ^ b := by rw [hexp]

/-- For `u, v ∈ waveXSubmodule s` and `Odd (j + k)`, the mixed power `u ^ j * v ^ k` remains in
`waveXSubmodule s`. -/
theorem sobolevPow_mul_sobolevPow_mem_waveXSubmodule {s : ℝ} (hs : 1 < s)
    {u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s}
    (hu : u ∈ waveXSubmodule s) (hv : v ∈ waveXSubmodule s) {j k : ℕ} (hjk : Odd (j + k)) :
    PeriodicBox.mul (by norm_num; exact hs) (sobolevPow hs u j) (sobolevPow hs v k) ∈
      waveXSubmodule s := by
  rw [mem_waveXSubmodule_iff] at hu hv ⊢
  refine ⟨?_, ?_⟩
  · rw [PeriodicBox.conj_mul, conj_sobolevPow, conj_sobolevPow, hu.1, hv.1]
  · rcases Nat.even_or_odd j with hj | hj
    · have hk : Odd k := by
        rcases Nat.even_or_odd k with hk | hk
        · exfalso; exact Nat.not_odd_iff_even.2 (hj.add hk) hjk
        · exact hk
      exact mul_isEvenInX_isOddInX (two_div_two_lt hs)
        (isEvenInX_sobolevPow_even hs hu.2 hj) (isOddInX_sobolevPow_odd hs hv.2 hk)
    · have hk : Even k := by
        rcases Nat.even_or_odd k with hk | hk
        · exact hk
        · exfalso; exact Nat.not_odd_iff_even.2 (hj.add_odd hk) hjk
      exact mul_isOddInX_isEvenInX (two_div_two_lt hs)
        (isOddInX_sobolevPow_odd hs hu.2 hj) (isEvenInX_sobolevPow_even hs hv.2 hk)

/-- Telescoping difference formula for `sobolevPow` when `1 ≤ n`:
`u ^ n - v ^ n = (u - v) * ∑ j ∈ Finset.range n, u ^ (n - 1 - j) * v ^ j`. -/
theorem sobolevPow_sub {s : ℝ} (hs : 1 < s)
    (u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s) {n : ℕ} (hn : 1 ≤ n) :
    sobolevPow hs u n - sobolevPow hs v n =
      PeriodicBox.mul (by norm_num; exact hs) (u - v)
        (∑ j ∈ Finset.range n, PeriodicBox.mul (by norm_num; exact hs)
          (sobolevPow hs u (n - 1 - j)) (sobolevPow hs v j)) := by
  let f : ℕ → PeriodicBox.PeriodicBoxSobolev box2PiLen s := fun j ↦
    PeriodicBox.mul (two_div_two_lt hs) (sobolevPow hs u (n - j)) (sobolevPow hs v j)
  have htel : ∑ j ∈ Finset.range n, (f j - f (j + 1)) = f 0 - f n :=
    Finset.sum_range_sub' f n
  have hf0 : f 0 = sobolevPow hs u n := by
    simp only [f, Nat.sub_zero, sobolevPow_zero, mul_single_zero_one_right]
  have hfn : f n = sobolevPow hs v n := by
    simp only [f, Nat.sub_self, sobolevPow_zero, mul_single_zero_one_left]
  rw [hf0, hfn] at htel
  rw [← htel, mul_sum (two_div_two_lt hs)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < n := Finset.mem_range.1 hj
  have hsub1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hnj : n - j = (n - 1 - j) + 1 := by omega
  have hnj1 : n - (j + 1) = n - 1 - j := by omega
  dsimp only [f]
  rw [hnj, hnj1]
  have hu_term :
      PeriodicBox.mul (two_div_two_lt hs) u
          (PeriodicBox.mul (two_div_two_lt hs) (sobolevPow hs u (n - 1 - j))
            (sobolevPow hs v j)) =
        PeriodicBox.mul (two_div_two_lt hs) (sobolevPow hs u ((n - 1 - j) + 1))
          (sobolevPow hs v j) := by
    rw [← PeriodicBox.mul_assoc, sobolevPow_succ]
  have hv_term :
      PeriodicBox.mul (two_div_two_lt hs) v
          (PeriodicBox.mul (two_div_two_lt hs) (sobolevPow hs u (n - 1 - j))
            (sobolevPow hs v j)) =
        PeriodicBox.mul (two_div_two_lt hs) (sobolevPow hs u (n - 1 - j))
          (sobolevPow hs v (j + 1)) := by
    rw [← PeriodicBox.mul_assoc, PeriodicBox.mul_comm (two_div_two_lt hs) v,
      PeriodicBox.mul_assoc, sobolevPow_succ]
  rw [← hu_term, ← hv_term, PeriodicBox.sub_mul]

/-- Explicit Lipschitz norm bound for `sobolevPow hs u n - sobolevPow hs v n` when `1 ≤ n`. -/
theorem norm_sobolevPow_sub_le {s : ℝ} (hs : 1 < s)
    (u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s) {n : ℕ} (hn : 1 ≤ n) :
    ‖sobolevPow hs u n - sobolevPow hs v n‖ ≤
      (n : ℝ) * PeriodicBox.algConst box2PiLen s ^ (n - 1) *
        (max ‖u‖ ‖v‖) ^ (n - 1) * ‖u - v‖ := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hC : 0 ≤ PeriodicBox.algConst box2PiLen s := PeriodicBox.algConst_nonneg box2PiLen s
    let M : ℝ := max ‖u‖ ‖v‖
    have huM : ‖u‖ ≤ M := le_max_left _ _
    have hvM : ‖v‖ ≤ M := le_max_right _ _
    have hsum :
        ‖∑ j ∈ Finset.range n, PeriodicBox.mul (two_div_two_lt hs)
            (sobolevPow hs u (n - 1 - j)) (sobolevPow hs v j)‖ ≤
          (n : ℝ) * PeriodicBox.algConst box2PiLen s ^ (n - 2) * M ^ (n - 1) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
          ‖PeriodicBox.mul (two_div_two_lt hs)
              (sobolevPow hs u (n - 1 - j)) (sobolevPow hs v j)‖ ≤
            PeriodicBox.algConst box2PiLen s ^ (n - 2) * M ^ (n - 1) := by
        have hjlt : j < n := Finset.mem_range.1 hj
        have hab : 1 ≤ (n - 1 - j) + j := by omega
        have hab_eq : (n - 1 - j) + j = n - 1 := by omega
        refine (norm_mul_sobolevPow_le hs u v hab).trans ?_
        rw [hab_eq, show n - 1 - 1 = n - 2 by omega]
        calc
          PeriodicBox.algConst box2PiLen s ^ (n - 2) * ‖u‖ ^ (n - 1 - j) * ‖v‖ ^ j
            ≤ PeriodicBox.algConst box2PiLen s ^ (n - 2) * M ^ (n - 1 - j) * M ^ j := by
              gcongr
          _ = PeriodicBox.algConst box2PiLen s ^ (n - 2) * (M ^ (n - 1 - j) * M ^ j) := by ring
          _ = PeriodicBox.algConst box2PiLen s ^ (n - 2) * M ^ (n - 1) := by
              rw [← pow_add, hab_eq]
      calc
        ∑ j ∈ Finset.range n,
            ‖PeriodicBox.mul (two_div_two_lt hs)
              (sobolevPow hs u (n - 1 - j)) (sobolevPow hs v j)‖
          ≤ ∑ _j ∈ Finset.range n, PeriodicBox.algConst box2PiLen s ^ (n - 2) * M ^ (n - 1) :=
            Finset.sum_le_sum hterm
        _ = (n : ℝ) * PeriodicBox.algConst box2PiLen s ^ (n - 2) * M ^ (n - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [sobolevPow_sub hs u v hn]
    calc
      ‖PeriodicBox.mul (two_div_two_lt hs) (u - v)
          (∑ j ∈ Finset.range n, PeriodicBox.mul (two_div_two_lt hs)
            (sobolevPow hs u (n - 1 - j)) (sobolevPow hs v j))‖
        ≤ PeriodicBox.algConst box2PiLen s * ‖u - v‖ *
            ‖∑ j ∈ Finset.range n, PeriodicBox.mul (two_div_two_lt hs)
              (sobolevPow hs u (n - 1 - j)) (sobolevPow hs v j)‖ :=
          PeriodicBox.norm_mul_le (two_div_two_lt hs) _ _
      _ ≤ PeriodicBox.algConst box2PiLen s * ‖u - v‖ *
            ((n : ℝ) * PeriodicBox.algConst box2PiLen s ^ (n - 2) * M ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (norm_nonneg _))
      _ = (n : ℝ) * PeriodicBox.algConst box2PiLen s ^ (n - 1) * M ^ (n - 1) * ‖u - v‖ := by
          have hexp : (n - 2) + 1 = n - 1 := by omega
          have halg : PeriodicBox.algConst box2PiLen s ^ (n - 1) =
              PeriodicBox.algConst box2PiLen s ^ (n - 2) * PeriodicBox.algConst box2PiLen s := by
            rw [← hexp, pow_succ]
          rw [halg]
          ring

private theorem sobolevPow_add_eq_sum {s : ℝ} (hs : 1 < s)
    (u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (n : ℕ) :
    sobolevPow hs (u + v) n = ∑ j ∈ Finset.range (n + 1),
      (Nat.choose n j : ℝ) • PeriodicBox.mul (two_div_two_lt hs)
        (sobolevPow hs u (n - j)) (sobolevPow hs v j) := by
  let term (k j : ℕ) : PeriodicBox.PeriodicBoxSobolev box2PiLen s :=
    PeriodicBox.mul (two_div_two_lt hs) (sobolevPow hs u (k - j)) (sobolevPow hs v j)
  have hsmul (r : ℝ) (w : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
      r • w = (r : ℂ) • w := (Complex.coe_smul r w).symm
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hmul_u :
        PeriodicBox.mul (two_div_two_lt hs) u (sobolevPow hs (u + v) n) =
          ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) • term (n + 1) j := by
      rw [ih, mul_sum (two_div_two_lt hs)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [hsmul, PeriodicBox.mul_smul, ← hsmul]
      congr 1
      dsimp only [term]
      rw [← PeriodicBox.mul_assoc, ← sobolevPow_succ, show n - j + 1 = n + 1 - j by omega]
    have hmul_v :
        PeriodicBox.mul (two_div_two_lt hs) v (sobolevPow hs (u + v) n) =
          ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) • term (n + 1) (j + 1) := by
      rw [ih, mul_sum (two_div_two_lt hs)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsmul, PeriodicBox.mul_smul, ← hsmul]
      congr 1
      dsimp only [term]
      rw [← PeriodicBox.mul_assoc, PeriodicBox.mul_comm (two_div_two_lt hs) v,
        PeriodicBox.mul_assoc, ← sobolevPow_succ, Nat.succ_sub_succ]
    rw [sobolevPow_succ, PeriodicBox.add_mul, hmul_u, hmul_v]
    rw [Finset.sum_range_succ' (fun j ↦ (Nat.choose n j : ℝ) • term (n + 1) j) n,
      Finset.sum_range_succ (fun j ↦ (Nat.choose n j : ℝ) • term (n + 1) (j + 1)) n]
    rw [Nat.choose_zero_right, Nat.choose_self]
    have hcomb :
        (∑ j ∈ Finset.range n, (Nat.choose n (j + 1) : ℝ) • term (n + 1) (j + 1)) +
          ∑ j ∈ Finset.range n, (Nat.choose n j : ℝ) • term (n + 1) (j + 1) =
          ∑ j ∈ Finset.range n, (Nat.choose (n + 1) (j + 1) : ℝ) • term (n + 1) (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, Nat.choose_succ_succ, Nat.cast_add, add_comm]
    calc
      (∑ j ∈ Finset.range n, (Nat.choose n (j + 1) : ℝ) • term (n + 1) (j + 1)) +
            (1 : ℕ) • term (n + 1) 0 +
          ((∑ j ∈ Finset.range n, (Nat.choose n j : ℝ) • term (n + 1) (j + 1)) +
            (1 : ℕ) • term (n + 1) (n + 1))
        = (1 : ℝ) • term (n + 1) 0 +
            ((∑ j ∈ Finset.range n, (Nat.choose n (j + 1) : ℝ) • term (n + 1) (j + 1)) +
              ∑ j ∈ Finset.range n, (Nat.choose n j : ℝ) • term (n + 1) (j + 1)) +
            (1 : ℝ) • term (n + 1) (n + 1) := by
          simp only [one_smul]; abel
      _ = (Nat.choose (n + 1) 0 : ℝ) • term (n + 1) 0 +
            (∑ j ∈ Finset.range n, (Nat.choose (n + 1) (j + 1) : ℝ) • term (n + 1) (j + 1)) +
            (Nat.choose (n + 1) (n + 1) : ℝ) • term (n + 1) (n + 1) := by
          rw [hcomb, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
      _ = ∑ j ∈ Finset.range (n + 2), (Nat.choose (n + 1) j : ℝ) • term (n + 1) j := by
          rw [Finset.sum_range_succ (fun j ↦ (Nat.choose (n + 1) j : ℝ) • term (n + 1) j) (n + 1),
            Finset.sum_range_succ' (fun j ↦ (Nat.choose (n + 1) j : ℝ) • term (n + 1) j) n]
          abel

/-- Binomial expansion for `sobolevPow hs (u + v) n` separated into leading term `u ^ n` and
remainder sum over `1 ≤ j ≤ n` when `1 ≤ n`. -/
theorem sobolevPow_binomial_add {s : ℝ} (hs : 1 < s)
    (u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s) {n : ℕ} (hn : 1 ≤ n) :
    sobolevPow hs (u + v) n = sobolevPow hs u n +
      ∑ j ∈ Finset.Icc 1 n, (Nat.choose n j : ℝ) •
        PeriodicBox.mul (by norm_num; exact hs) (sobolevPow hs u (n - j)) (sobolevPow hs v j) := by
  rw [sobolevPow_add_eq_sum hs u v n]
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  simp

end SobolevPowers

/-! ### 4. Odd Powers, Perturbation Remainder, Differentiation, and Witnesses on `WaveX s` -/

section WaveXAlgebra

/-- Odd-degree power `u ↦ u ^ n` restricted to `WaveX s` when `1 < s` and `Odd n`. -/
def waveOddPow {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (u : WaveX s) : WaveX s :=
  ⟨sobolevPow hs u.1 n, mem_waveXSubmodule_iff.2
    ⟨by rw [conj_sobolevPow, u.2.1], isOddInX_sobolevPow_odd hs u.2.2 hn⟩⟩

theorem waveOddPow_def {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (u : WaveX s) :
    (waveOddPow hs n hn u).1 = sobolevPow hs u.1 n := rfl

@[simp] theorem waveOddPow_coe {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (u : WaveX s) :
    (waveOddPow hs n hn u).1 = sobolevPow hs u.1 n := rfl

@[simp] theorem waveOddPow_one {s : ℝ} (hs : 1 < s) (hn : Odd 1) (u : WaveX s) :
    waveOddPow hs 1 hn u = u :=
  Subtype.ext (sobolevPow_one hs u.1)

/-- Real scalar homogeneity `waveOddPow hs n hn (c • u) = c ^ n • waveOddPow hs n hn u`. -/
@[simp] theorem waveOddPow_real_smul {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (c : ℝ)
    (u : WaveX s) :
    waveOddPow hs n hn (c • u) = (c ^ n) • waveOddPow hs n hn u :=
  Subtype.ext (sobolevPow_real_smul hs c u.1 n)

/-- Odd symmetry `waveOddPow hs n hn (-u) = -waveOddPow hs n hn u`. -/
@[simp] theorem waveOddPow_neg {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (u : WaveX s) :
    waveOddPow hs n hn (-u) = -waveOddPow hs n hn u := by
  rw [show -u = (-1 : ℝ) • u by simp, waveOddPow_real_smul, hn.neg_one_pow, neg_one_smul]

/-- Compatibility of `waveOddPow` with Sobolev inclusions (`1 < r ≤ s`). -/
theorem waveXInclusion_waveOddPow {r s : ℝ} (hr : 1 < r) (hrs : r ≤ s) (n : ℕ) (hn : Odd n)
    (u : WaveX s) :
    waveXInclusion hrs (waveOddPow (hr.trans_le hrs) n hn u) =
      waveOddPow hr n hn (waveXInclusion hrs u) :=
  Subtype.ext (inclusion_sobolevPow hr hrs u.1 n)

/-- Sobolev norm bound for `waveOddPow hs n hn u`. -/
theorem norm_waveOddPow_le {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (u : WaveX s) :
    ‖waveOddPow hs n hn u‖ ≤ PeriodicBox.algConst box2PiLen s ^ (n - 1) * ‖u‖ ^ n :=
  norm_sobolevPow_le hs u.1 hn.pos

/-- Pointwise Fourier evaluation of `waveOddPow hs n hn u`. -/
theorem eval_waveOddPow {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (u : WaveX s)
    (x : Fin 2 → ℝ) :
    PeriodicBox.eval box2PiZero box2PiLen (toSubBox (waveOddPow hs n hn u).1) x =
      (PeriodicBox.eval box2PiZero box2PiLen (toSubBox u.1) x) ^ n := by
  rw [waveOddPow_coe, eval_sobolevPow]

/-- Binomial perturbation remainder `∑_{j=1}^n binom(n, j) a^{n-j} b^j` on `WaveX s` for
`1 < s` and `Odd n`. -/
def waveBinomialRest {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (a b : WaveX s) : WaveX s :=
  ⟨∑ j ∈ Finset.Icc 1 n, (Nat.choose n j : ℝ) •
      PeriodicBox.mul (by norm_num; exact hs) (sobolevPow hs a.1 (n - j)) (sobolevPow hs b.1 j),
    Submodule.sum_mem (waveXSubmodule s) fun j hj ↦
      (waveXSubmodule s).smul_mem _ <| sobolevPow_mul_sobolevPow_mem_waveXSubmodule hs a.2 b.2
        (by rw [Nat.sub_add_cancel (Finset.mem_Icc.1 hj).2]; exact hn)⟩

theorem waveBinomialRest_def {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (a b : WaveX s) :
    (waveBinomialRest hs n hn a b).1 =
      ∑ j ∈ Finset.Icc 1 n, (Nat.choose n j : ℝ) •
        PeriodicBox.mul (by norm_num; exact hs)
          (sobolevPow hs a.1 (n - j)) (sobolevPow hs b.1 j) := rfl

@[simp] theorem waveBinomialRest_coe {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (a b : WaveX s) :
    (waveBinomialRest hs n hn a b).1 =
      ∑ j ∈ Finset.Icc 1 n, (Nat.choose n j : ℝ) •
        PeriodicBox.mul (by norm_num; exact hs)
          (sobolevPow hs a.1 (n - j)) (sobolevPow hs b.1 j) := rfl

/-- Exact decomposition `waveOddPow hs n hn (a + b) = waveOddPow hs n hn a +
waveBinomialRest hs n hn a b`. -/
theorem waveOddPow_add {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (a b : WaveX s) :
    waveOddPow hs n hn (a + b) = waveOddPow hs n hn a + waveBinomialRest hs n hn a b := by
  apply Subtype.ext
  rw [Submodule.coe_add, waveOddPow_coe, waveOddPow_coe, waveBinomialRest_coe, Submodule.coe_add]
  exact sobolevPow_binomial_add hs a.1 b.1 hn.pos

@[simp] theorem waveBinomialRest_zero_right {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n)
    (a : WaveX s) : waveBinomialRest hs n hn a 0 = 0 := by
  have h := waveOddPow_add hs n hn a 0
  rw [add_zero, left_eq_add] at h
  exact h

/-- Lipschitz norm bound for `waveOddPow hs n hn u - waveOddPow hs n hn v`. -/
theorem waveOddPow_sub_bound {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (u v : WaveX s) :
    ‖waveOddPow hs n hn u - waveOddPow hs n hn v‖ ≤
      (n : ℝ) * PeriodicBox.algConst box2PiLen s ^ (n - 1) *
        (max ‖u‖ ‖v‖) ^ (n - 1) * ‖u - v‖ :=
  norm_sobolevPow_sub_le hs u.1 v.1 hn.pos

/-- Lipschitz norm bound for `waveBinomialRest hs n hn a b₁ - waveBinomialRest hs n hn a b₂`. -/
theorem norm_waveBinomialRest_sub_le {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n)
    (a b₁ b₂ : WaveX s) :
    ‖waveBinomialRest hs n hn a b₁ - waveBinomialRest hs n hn a b₂‖ ≤
      (n : ℝ) * PeriodicBox.algConst box2PiLen s ^ (n - 1) *
        (‖a‖ + max ‖b₁‖ ‖b₂‖) ^ (n - 1) * ‖b₁ - b₂‖ := by
  have heq : waveBinomialRest hs n hn a b₁ - waveBinomialRest hs n hn a b₂ =
      waveOddPow hs n hn (a + b₁) - waveOddPow hs n hn (a + b₂) := by
    rw [waveOddPow_add, waveOddPow_add]; abel
  rw [heq]
  refine (waveOddPow_sub_bound hs n hn (a + b₁) (a + b₂)).trans ?_
  rw [add_sub_add_left_eq_sub]
  have hC : 0 ≤ PeriodicBox.algConst box2PiLen s := PeriodicBox.algConst_nonneg box2PiLen s
  have hmax : max ‖a + b₁‖ ‖a + b₂‖ ≤ ‖a‖ + max ‖b₁‖ ‖b₂‖ := by
    refine max_le ?_ ?_
    · exact (norm_add_le a b₁).trans (by gcongr; exact le_max_left _ _)
    · exact (norm_add_le a b₂).trans (by gcongr; exact le_max_right _ _)
  gcongr

/-- Norm estimate on the binomial remainder `waveBinomialRest hs n hn a b`. -/
theorem norm_waveBinomialRest_le {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (a b : WaveX s) :
    ‖waveBinomialRest hs n hn a b‖ ≤
      (n : ℝ) * PeriodicBox.algConst box2PiLen s ^ (n - 1) * (‖a‖ + ‖b‖) ^ (n - 1) * ‖b‖ := by
  simpa [max_eq_left (norm_nonneg b)] using norm_waveBinomialRest_sub_le hs n hn a b 0

/-- Directional derivative term `(n : ℝ) • u ^ (n - 1) * du` on `WaveX s` for `1 < s` and
`Odd n`. -/
def waveOddPowDerivTerm {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (u du : WaveX s) : WaveX s :=
  ⟨(n : ℝ) • PeriodicBox.mul (by norm_num; exact hs) (sobolevPow hs u.1 (n - 1)) du.1,
    (waveXSubmodule s).smul_mem (n : ℝ) <| by
      have hmem := sobolevPow_mul_sobolevPow_mem_waveXSubmodule hs u.2 du.2
        (j := n - 1) (k := 1) (by rw [Nat.sub_add_cancel hn.pos]; exact hn)
      simpa only [sobolevPow_one] using hmem⟩

theorem waveOddPowDerivTerm_def {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (u du : WaveX s) :
    (waveOddPowDerivTerm hs n hn u du).1 =
      (n : ℝ) • PeriodicBox.mul (by norm_num; exact hs)
        (sobolevPow hs u.1 (n - 1)) du.1 := rfl

@[simp] theorem waveOddPowDerivTerm_coe {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n)
    (u du : WaveX s) :
    (waveOddPowDerivTerm hs n hn u du).1 =
      (n : ℝ) • PeriodicBox.mul (by norm_num; exact hs)
        (sobolevPow hs u.1 (n - 1)) du.1 := rfl

/-- Norm bound for `waveOddPowDerivTerm hs n hn u du`. -/
theorem norm_waveOddPowDerivTerm_le {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n)
    (u du : WaveX s) :
    ‖waveOddPowDerivTerm hs n hn u du‖ ≤
      (n : ℝ) * PeriodicBox.algConst box2PiLen s ^ (n - 1) * ‖u‖ ^ (n - 1) * ‖du‖ := by
  change ‖(waveOddPowDerivTerm hs n hn u du).1‖ ≤ _
  rw [waveOddPowDerivTerm_coe, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  have h1 : 1 ≤ (n - 1) + 1 := by omega
  have hmul := norm_mul_sobolevPow_le hs u.1 du.1 h1
  rw [sobolevPow_one, Nat.sub_add_cancel hn.pos, pow_one] at hmul
  calc
    (n : ℝ) * ‖PeriodicBox.mul (two_div_two_lt hs) (sobolevPow hs u.1 (n - 1)) du.1‖
      ≤ (n : ℝ) * (PeriodicBox.algConst box2PiLen s ^ (n - 1) * ‖u.1‖ ^ (n - 1) * ‖du.1‖) :=
        mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg n)
    _ = (n : ℝ) * PeriodicBox.algConst box2PiLen s ^ (n - 1) * ‖u‖ ^ (n - 1) * ‖du‖ := by
        change (n : ℝ) * (PeriodicBox.algConst box2PiLen s ^ (n - 1) * ‖u‖ ^ (n - 1) * ‖du‖) = _
        ring

private def sobolevMulBL {s : ℝ} (hs : 1 < s) :
    PeriodicBox.PeriodicBoxSobolev box2PiLen s →L[ℝ]
      PeriodicBox.PeriodicBoxSobolev box2PiLen s →L[ℝ]
        PeriodicBox.PeriodicBoxSobolev box2PiLen s :=
  LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun b ↦ PeriodicBox.mul (two_div_two_lt hs) a b
          map_add' := PeriodicBox.mul_add (two_div_two_lt hs) a
          map_smul' := fun r b ↦ by
            simpa only [Complex.coe_smul, RingHom.id_apply] using
              PeriodicBox.mul_smul (two_div_two_lt hs) (r : ℂ) a b }
      map_add' := fun a₁ a₂ ↦ by
        ext b k; simp [PeriodicBox.add_mul]
      map_smul' := fun r a ↦ by
        ext b k
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [← Complex.coe_smul r a, ← Complex.coe_smul r (PeriodicBox.mul _ a b),
          PeriodicBox.smul_mul] }
    (PeriodicBox.algConst box2PiLen s)
    fun a b ↦ PeriodicBox.norm_mul_le (two_div_two_lt hs) a b

private theorem sobolevMulBL_apply {s : ℝ} (hs : 1 < s)
    (a b : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    sobolevMulBL hs a b = PeriodicBox.mul (two_div_two_lt hs) a b := rfl

private theorem hasDerivAt_sobolevPow {s : ℝ} (hs : 1 < s)
    {u : ℝ → PeriodicBox.PeriodicBoxSobolev box2PiLen s}
    {u' : PeriodicBox.PeriodicBoxSobolev box2PiLen s} {α₀ : ℝ} (hu : HasDerivAt u u' α₀)
    (k : ℕ) :
    HasDerivAt (fun α ↦ sobolevPow hs (u α) k)
      ((k : ℝ) • PeriodicBox.mul (two_div_two_lt hs) (sobolevPow hs (u α₀) (k - 1)) u') α₀ := by
  induction k with
  | zero =>
    simpa only [sobolevPow_zero, Nat.cast_zero, zero_smul] using
      hasDerivAt_const α₀ (PeriodicBox.single box2PiLen s 0 1)
  | succ k ih =>
    have hcomp : HasDerivAt (fun α ↦ sobolevMulBL hs (u α)) (sobolevMulBL hs u') α₀ :=
      (sobolevMulBL hs).hasFDerivAt.comp_hasDerivAt α₀ hu
    have hprod := HasDerivAt.clm_apply hcomp ih
    simp only [sobolevMulBL_apply, ← sobolevPow_succ] at hprod
    refine hprod.congr_deriv ?_
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      have h1 : PeriodicBox.mul (two_div_two_lt hs) (u α₀)
          (((k + 1 : ℕ) : ℝ) • PeriodicBox.mul (two_div_two_lt hs)
            (sobolevPow hs (u α₀) k) u') =
          ((k + 1 : ℕ) : ℝ) • PeriodicBox.mul (two_div_two_lt hs)
            (sobolevPow hs (u α₀) (k + 1)) u' := by
        rw [← Complex.coe_smul, PeriodicBox.mul_smul, Complex.coe_smul,
          ← PeriodicBox.mul_assoc, ← sobolevPow_succ]
      have h2 : PeriodicBox.mul (two_div_two_lt hs) u' (sobolevPow hs (u α₀) (k + 1)) =
          (1 : ℝ) • PeriodicBox.mul (two_div_two_lt hs) (sobolevPow hs (u α₀) (k + 1)) u' := by
        rw [one_smul, PeriodicBox.mul_comm]
      rw [h1, h2, ← add_smul]
      congr 1; push_cast; ring

private theorem hasDerivAt_waveX_iff {s : ℝ} {f : ℝ → WaveX s} {f' : WaveX s} {α₀ : ℝ} :
    HasDerivAt f f' α₀ ↔ HasDerivAt (fun α ↦ (f α).1) f'.1 α₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, hasDerivAt_iff_isLittleO_nhds_zero]
  rw [← Asymptotics.isLittleO_norm_left]
  conv_rhs => rw [← Asymptotics.isLittleO_norm_left]
  rfl

/-- Chain rule for `waveOddPow`: if `u` has derivative `u'` at `α₀`, then `α ↦ waveOddPow hs n
hn (u α)` has derivative `waveOddPowDerivTerm hs n hn (u α₀) u'` at `α₀`. -/
theorem hasDerivAt_waveOddPow {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n)
    {u : ℝ → WaveX s} {u' : WaveX s} {α₀ : ℝ} (hu : HasDerivAt u u' α₀) :
    HasDerivAt (fun α ↦ waveOddPow hs n hn (u α))
      (waveOddPowDerivTerm hs n hn (u α₀) u') α₀ := by
  rw [hasDerivAt_waveX_iff]
  simpa only [waveOddPow_coe, waveOddPowDerivTerm_coe] using
    hasDerivAt_sobolevPow hs (hasDerivAt_waveX_iff.1 hu) n

/-- Chain rule for the binomial remainder `waveBinomialRest`: if `v` has derivative `v'` at
`α₀`, then `α ↦ waveBinomialRest hs n hn a (v α)` has derivative
`waveOddPowDerivTerm hs n hn (a + v α₀) v'` at `α₀`. -/
theorem hasDerivAt_waveBinomialRest {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (a : WaveX s)
    {v : ℝ → WaveX s} {v' : WaveX s} {α₀ : ℝ} (hv : HasDerivAt v v' α₀) :
    HasDerivAt (fun α ↦ waveBinomialRest hs n hn a (v α))
      (waveOddPowDerivTerm hs n hn (a + v α₀) v') α₀ := by
  have hcomp := hasDerivAt_waveOddPow hs n hn (hv.const_add a)
  have hsub := hcomp.sub_const (waveOddPow hs n hn a)
  refine HasDerivAt.congr_of_eventuallyEq hsub (Eventually.of_forall fun α ↦ ?_)
  dsimp only
  rw [waveOddPow_add, add_sub_cancel_left]

end WaveXAlgebra

/-! ### 5. Parity and Membership Witnesses -/

section Witnesses

/-- Negative witness: quadratic products of `WaveX s` elements leave `WaveX s`, witnessed by
`(cos(t) sin(x))^2 ∉ waveXSubmodule s` for `s > 1`. -/
theorem not_mem_waveXSubmodule_mul_cosSinMode {s : ℝ} (hs : 1 < s) :
    PeriodicBox.mul (by norm_num; exact hs)
      (cosSinMode s 1 1).1 (cosSinMode s 1 1).1 ∉ waveXSubmodule s := by
  intro hmem
  have h0 : (PeriodicBox.mul (by norm_num; exact hs)
      (cosSinMode s 1 1).1 (cosSinMode s 1 1).1).coeff ![0, 0] = 0 :=
    isOddInX_coeff_zero hmem.2 0
  let S : Finset (Fin 2 → ℤ) := {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}
  have hsupp : ∀ m ∉ S,
      (cosSinMode s 1 1).1.coeff m * (cosSinMode s 1 1).1.coeff (![0, 0] - m) = 0 := by
    intro m hm
    have hm1 : m ≠ ![1, 1] := fun h ↦ hm (by simp [S, h])
    have hm2 : m ≠ ![1, -1] := fun h ↦ hm (by simp [S, h])
    have hm3 : m ≠ ![-1, 1] := fun h ↦ hm (by simp [S, h])
    have hm4 : m ≠ ![-1, -1] := fun h ↦ hm (by simp [S, h])
    simp [cosSinMode_coeff, hm1, hm2, hm3, hm4]
  rw [PeriodicBox.mul_coeff, tsum_eq_sum hsupp] at h0
  have h12 : ![1, 1] ∉ ({![1, -1], ![-1, 1], ![-1, -1]} : Finset (Fin 2 → ℤ)) := by
    simp [funext_iff, Fin.forall_fin_two]
  have h23 : ![1, -1] ∉ ({![-1, 1], ![-1, -1]} : Finset (Fin 2 → ℤ)) := by
    simp [funext_iff, Fin.forall_fin_two]
  have h34 : ![-1, 1] ∉ ({![-1, -1]} : Finset (Fin 2 → ℤ)) := by
    simp [funext_iff, Fin.forall_fin_two]
  simp only [S, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_insert h34,
    Finset.sum_singleton, cosSinMode_coeff] at h0
  simp [funext_iff, Fin.forall_fin_two] at h0
  norm_num [Complex.ext_iff] at h0

/-- Positive witness: every odd `sobolevPow` of `sinSinMode s n k` remains in
`waveXSubmodule s`. -/
theorem waveOddPow_sinSinMode_mem {s : ℝ} (hs : 1 < s) (n k : ℤ) (p : ℕ) :
    sobolevPow hs (sinSinMode s n k).1 (2 * p + 1) ∈ waveXSubmodule s :=
  (waveOddPow hs (2 * p + 1) ⟨p, rfl⟩ (sinSinMode s n k)).2

end Witnesses

end Papers.arxiv_2302_12092

end
