module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis do A. Soares, Amaro G. Barreto,
   Frederico W. Tavares, "Exponential Integrators for Phase-Field Equations using
   Pseudo-spectral Methods: A Python Implementation", arXiv:2305.08998,
   https://arxiv.org/abs/2305.08998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.RectangularDFT
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Two-Thirds Rule Dealiasing and Discrete 2D Pseudo-Spectral Time-Stepping Solver

Formalization of Section 3 (`\section{Numerical Implementation in Python}`,
lines 222–318) of Elvis do A. Soares, Amaro G. Barreto Jr., and Frederico W. Tavares
(`arXiv:2305.08998`):

1. **Discrete 2D uniform mesh and signed FFT wavenumber grid (lines 229–260)**:
   signed frequency index `discreteSignedFreq`, physical wavenumber `discreteWaveNumber`,
   squared 2D wavenumber magnitude `discreteWaveNumberSq2D`, and negation symmetries for
   non-Nyquist modes.
2. **Orszag's $2/3$-rule dealiasing and Erratum 4 (lines 262–268)**:
   1D keep predicate `dealiasKeep1D`, 2D rectangular mask `dealiasMask2D`, negation invariance,
   concrete counterexample `erratum4_onesided_mask_counterexample` on the $N = 256$ grid showing
   that the one-sided Heaviside formula $\Theta(k_i^{\mathrm{cut}} - k_i)$ in line 262 fails to
   filter the negative Nyquist mode $m_1 = -128$ and breaks conjugate symmetry at $m_1 = \pm 127$,
   integer non-wrapping lemma `dealias_sum_no_wrap`, full 2D quadratic alias-free convolution
   theorem `orszag_two_thirds_quadratic_alias_free` via `ZMod.dft2D`, and the $N = 6$ sharpness
   witness `cubic_aliasing_sharpness_witness` for cubic nonlinearities.
3. **Removable-singularity evaluation `myexp` of $\varphi_1$ (lines 289–296)**:
   scalar function `pythonMyExp`, exact identity `pythonMyExp_exp_eq_phiSeries` with
   `NumericalAnalysis.phiSeries 1`, and dissipative-mode bounds
   `pythonMyExp_exp_bounds_of_nonpos`.
4. **2D discrete spectral time-stepping loop and invariants (lines 279–317)**:
   scheme selector `SpectralSchemeKind`, modal multipliers `spectralLinearMult` and
   `spectralNonlinMult`, single-step Fourier/physical updates `discreteSpectralModeUpdate` and
   `discreteSpectralStep`, multi-step iteration `discreteSpectralIter`, Hermitian conjugate
   symmetry preservation (`discreteSpectralStep_hermitian_preserved`, justifying `.real` after
   `ifft2`), discrete mass conservation (`discreteSpectralStep_mass_conserved`), and dissipative
   linear mode contraction (`discreteSpectralStep_linear_mode_contraction`).

## Main declarations

* `Papers.arxiv_2305_08998.discreteSignedFreq`, `discreteWaveNumber`,
  `discreteWaveNumberSq2D`, `discreteSignedFreq_neg_of_lt`,
  `discreteSignedFreq_neg_of_two_mul_ne`, `discreteWaveNumberSq2D_neg`.
* `Papers.arxiv_2305_08998.dealiasKeep1D`, `dealiasMask2D`, `dealiasKeep1D_neg`,
  `dealiasMask2D_neg`, `oneSidedHeavisideMask2D`, `erratum4_onesided_mask_counterexample`,
  `dealias_sum_no_wrap`, `orszag_two_thirds_quadratic_alias_free`,
  `cubic_aliasing_sharpness_witness`.
* `Papers.arxiv_2305_08998.pythonMyExp`, `pythonMyExp_exp_eq_phiSeries`,
  `pythonMyExp_exp_bounds_of_nonpos`.
* `Papers.arxiv_2305_08998.SpectralSchemeKind`, `spectralLinearMult`, `spectralNonlinMult`,
  `discreteSpectralModeUpdate`, `discreteSpectralStep`, `discreteSpectralIter`,
  `discreteSpectralStep_hermitian_preserved`, `dft2D_discreteSpectralStep_eq`,
  `discreteSpectralStep_mass_conserved`, `discreteSpectralStep_linear_mode_contraction`.

## Source correspondence

* `main.tex` (`\label{sec:numerical}`, lines 222–318):
  - Lines 229–260: `discreteSignedFreq`, `discreteWaveNumber`, `discreteWaveNumberSq2D`,
    `discreteSignedFreq_neg_of_lt`, `discreteWaveNumberSq2D_neg`.
  - Lines 262–268: `dealiasKeep1D`, `dealiasMask2D`, `dealiasKeep1D_neg`,
    `erratum4_onesided_mask_counterexample`, `dealias_sum_no_wrap`,
    `orszag_two_thirds_quadratic_alias_free`, `cubic_aliasing_sharpness_witness`.
  - Lines 289–296: `pythonMyExp`, `pythonMyExp_exp_eq_phiSeries`,
    `pythonMyExp_exp_bounds_of_nonpos`.
  - Lines 279–317: `SpectralSchemeKind`, `spectralLinearMult`, `spectralNonlinMult`,
    `discreteSpectralModeUpdate`, `discreteSpectralStep`, `discreteSpectralIter`,
    `discreteSpectralStep_hermitian_preserved`, `discreteSpectralStep_mass_conserved`,
    `discreteSpectralStep_linear_mode_contraction`.

## Formalization Notes

* Erratum 4 (`main.tex`, line 262): writes the dealiasing filter as the one-sided Heaviside
  product $\prod_i \Theta(k_i^{\mathrm{cut}} - k_i)$ without absolute value $|k_i|$, whereas the
  Python implementation in line 267 uses `np.abs(k[0]) < kmax_dealias`. On the paper's $N = 256$
  grid, the one-sided formula retains the highest-frequency Nyquist mode $m_1 = -128$ and breaks
  conjugate symmetry at $m_1 = \pm 127$ (`erratum4_onesided_mask_counterexample`).
-/

public section

open scoped BigOperators ZMod

namespace Papers.arxiv_2305_08998

/-! ### 1. Discrete 2D Grid and Signed FFT Wavenumber Grid -/

/-- Signed FFT integer frequency index matching `numpy.fft.fftfreq(N) * N`: maps
$m \in \mathbb{Z}/N\mathbb{Z}$ with canonical representative $m.\mathrm{val} \in \{0, \dots, N-1\}$
to $m.\mathrm{val}$ when $2 m.\mathrm{val} < N$ and to $m.\mathrm{val} - N$ otherwise. -/
def discreteSignedFreq (N : ℕ) (m : ZMod N) : ℤ :=
  if 2 * m.val < N then (m.val : ℤ) else (m.val : ℤ) - (N : ℤ)

/-- Definitional formula for `discreteSignedFreq`. -/
theorem discreteSignedFreq_def (N : ℕ) (m : ZMod N) :
    discreteSignedFreq N m =
      if 2 * m.val < N then (m.val : ℤ) else (m.val : ℤ) - (N : ℤ) := by rfl

/-- Pointwise evaluation formula for `discreteSignedFreq`. -/
@[simp, grind =]
theorem discreteSignedFreq_apply (N : ℕ) (m : ZMod N) :
    discreteSignedFreq N m =
      if 2 * m.val < N then (m.val : ℤ) else (m.val : ℤ) - (N : ℤ) := by rfl

/-- The zero mode has signed FFT frequency index `0`. -/
theorem discreteSignedFreq_zero (N : ℕ) [NeZero N] :
    discreteSignedFreq N 0 = 0 := by
  simp [discreteSignedFreq_apply, NeZero.pos N]

/-- Casting `discreteSignedFreq N m` back to `ZMod N` recovers `m`. -/
theorem discreteSignedFreq_coe (N : ℕ) [NeZero N] (m : ZMod N) :
    (discreteSignedFreq N m : ZMod N) = m := by
  rw [discreteSignedFreq_apply]
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, sub_zero]

/-- Two-sided Nyquist range bound $-N \le 2\,\mathrm{discreteSignedFreq}\,N\,m < N$. -/
theorem discreteSignedFreq_bounds (N : ℕ) [NeZero N] (m : ZMod N) :
    -(N : ℤ) ≤ 2 * discreteSignedFreq N m ∧ 2 * discreteSignedFreq N m < (N : ℤ) := by
  have hlt : m.val < N := ZMod.val_lt m
  rw [discreteSignedFreq_apply]
  split_ifs with h <;> omega

/-- Antisymmetry of `discreteSignedFreq` under negation for positive sub-Nyquist modes
$0 < m.\mathrm{val}$ with $2 m.\mathrm{val} < N$. -/
theorem discreteSignedFreq_neg_of_lt {N : ℕ} [NeZero N] {m : ZMod N}
    (hm0 : 0 < m.val) (hm : 2 * m.val < N) :
    discreteSignedFreq N (-m) = -discreteSignedFreq N m := by
  have hne : m ≠ 0 := by
    intro h
    subst h
    simp at hm0
  have : NeZero m := ⟨hne⟩
  have hval : (-m).val = N - m.val := ZMod.val_neg_of_ne_zero m
  have hnot : ¬ (2 * (-m).val < N) := by omega
  rw [discreteSignedFreq_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    discreteSignedFreq_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), hval]
  omega

/-- Antisymmetry of `discreteSignedFreq` under negation for every non-Nyquist mode
($2 m.\mathrm{val} \ne N$). -/
theorem discreteSignedFreq_neg_of_two_mul_ne {N : ℕ} [NeZero N] {m : ZMod N}
    (hm : 2 * m.val ≠ N) :
    discreteSignedFreq N (-m) = -discreteSignedFreq N m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [NeZero.pos N]
  · have : NeZero m := ⟨hm0⟩
    have hpos : 0 < m.val :=
      Nat.pos_of_ne_zero (fun h ↦ hm0 (ZMod.val_injective N (by simpa using h)))
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · exact discreteSignedFreq_neg_of_lt hpos hlt
    · have hval : (-m).val = N - m.val := ZMod.val_neg_of_ne_zero m
      have hpos' : 0 < (-m).val := by
        have := ZMod.val_lt m
        omega
      have hlt' : 2 * (-m).val < N := by omega
      have h1 := discreteSignedFreq_neg_of_lt hpos' hlt'
      rw [neg_neg] at h1
      omega

/-- Discrete physical wavenumber $k_m = \frac{2\pi}{L}\,\mathrm{discreteSignedFreq}\,N\,m$
matching `2 * np.pi * np.fft.fftfreq(N, d=L/N)` on $[0, L]$. -/
noncomputable def discreteWaveNumber (L : ℝ) (N : ℕ) (m : ZMod N) : ℝ :=
  (2 * Real.pi / L) * (discreteSignedFreq N m : ℝ)

/-- Definitional formula for `discreteWaveNumber`. -/
theorem discreteWaveNumber_def (L : ℝ) (N : ℕ) (m : ZMod N) :
    discreteWaveNumber L N m = (2 * Real.pi / L) * (discreteSignedFreq N m : ℝ) := by rfl

/-- Pointwise evaluation formula for `discreteWaveNumber`. -/
@[simp, grind =]
theorem discreteWaveNumber_apply (L : ℝ) (N : ℕ) (m : ZMod N) :
    discreteWaveNumber L N m = (2 * Real.pi / L) * (discreteSignedFreq N m : ℝ) := by rfl

/-- Squared discrete 2D wavenumber magnitude $|\mathbf{k}_q|^2 = k_{q_1}^2 + k_{q_2}^2$ on
$[0, L]^2$. -/
noncomputable def discreteWaveNumberSq2D (L : ℝ) (N : ℕ) (q : ZMod N × ZMod N) : ℝ :=
  (discreteWaveNumber L N q.1) ^ 2 + (discreteWaveNumber L N q.2) ^ 2

/-- Definitional formula for `discreteWaveNumberSq2D`. -/
theorem discreteWaveNumberSq2D_def (L : ℝ) (N : ℕ) (q : ZMod N × ZMod N) :
    discreteWaveNumberSq2D L N q =
      (discreteWaveNumber L N q.1) ^ 2 + (discreteWaveNumber L N q.2) ^ 2 := by rfl

/-- Pointwise evaluation formula for `discreteWaveNumberSq2D`. -/
@[simp, grind =]
theorem discreteWaveNumberSq2D_apply (L : ℝ) (N : ℕ) (q : ZMod N × ZMod N) :
    discreteWaveNumberSq2D L N q =
      (discreteWaveNumber L N q.1) ^ 2 + (discreteWaveNumber L N q.2) ^ 2 := by rfl

/-- Nonnegativity of the squared discrete 2D wavenumber magnitude. -/
theorem discreteWaveNumberSq2D_nonneg (L : ℝ) (N : ℕ) (q : ZMod N × ZMod N) :
    0 ≤ discreteWaveNumberSq2D L N q := by
  rw [discreteWaveNumberSq2D_apply]
  positivity

/-- Radial symmetry $|\mathbf{k}_{-q}|^2 = |\mathbf{k}_q|^2$ for non-Nyquist 2D modes
($2 q_1.\mathrm{val} \ne N$ and $2 q_2.\mathrm{val} \ne N$). -/
theorem discreteWaveNumberSq2D_neg (L : ℝ) {N : ℕ} [NeZero N] {q : ZMod N × ZMod N}
    (hq₁ : 2 * q.1.val ≠ N) (hq₂ : 2 * q.2.val ≠ N) :
    discreteWaveNumberSq2D L N (-q) = discreteWaveNumberSq2D L N q := by
  simp only [discreteWaveNumberSq2D_apply, discreteWaveNumber_apply, Prod.fst_neg, Prod.snd_neg,
    discreteSignedFreq_neg_of_two_mul_ne hq₁, discreteSignedFreq_neg_of_two_mul_ne hq₂,
    Int.cast_neg, mul_neg, neg_sq]

/-! ### 2. Two-Thirds Rule Dealiasing and Erratum 4 -/

/-- One-dimensional Orszag $2/3$-rule dealiasing keep condition: the signed frequency index
satisfies $3 |\mathrm{discreteSignedFreq}\,N\,m| < N$. -/
def dealiasKeep1D (N : ℕ) (m : ZMod N) : Prop :=
  3 * |discreteSignedFreq N m| < N

instance (N : ℕ) (m : ZMod N) : Decidable (dealiasKeep1D N m) :=
  inferInstanceAs (Decidable (3 * |discreteSignedFreq N m| < N))

/-- Definitional formula for `dealiasKeep1D`. -/
theorem dealiasKeep1D_def (N : ℕ) (m : ZMod N) :
    dealiasKeep1D N m = (3 * |discreteSignedFreq N m| < N) := by rfl

/-- Equivalence characterization of `dealiasKeep1D`. -/
@[simp, grind =]
theorem dealiasKeep1D_iff (N : ℕ) (m : ZMod N) :
    dealiasKeep1D N m ↔ 3 * |discreteSignedFreq N m| < N := by rfl

/-- Two-dimensional rectangular $2/3$-rule dealiasing mask $\xi^{\mathrm{dealias}}_q \in \{0, 1\}$,
retaining modes whose components both satisfy `dealiasKeep1D N`. -/
def dealiasMask2D (N : ℕ) (q : ZMod N × ZMod N) : ℝ :=
  if dealiasKeep1D N q.1 ∧ dealiasKeep1D N q.2 then 1 else 0

/-- Definitional formula for `dealiasMask2D`. -/
theorem dealiasMask2D_def (N : ℕ) (q : ZMod N × ZMod N) :
    dealiasMask2D N q =
      if dealiasKeep1D N q.1 ∧ dealiasKeep1D N q.2 then 1 else 0 := by rfl

/-- Pointwise evaluation formula for `dealiasMask2D`. -/
@[simp, grind =]
theorem dealiasMask2D_apply (N : ℕ) (q : ZMod N × ZMod N) :
    dealiasMask2D N q =
      if dealiasKeep1D N q.1 ∧ dealiasKeep1D N q.2 then 1 else 0 := by rfl

/-- Bounds $0 \le \mathrm{dealiasMask2D}\,N\,q \le 1$. -/
theorem dealiasMask2D_bounds (N : ℕ) (q : ZMod N × ZMod N) :
    0 ≤ dealiasMask2D N q ∧ dealiasMask2D N q ≤ 1 := by
  rw [dealiasMask2D_apply]
  split_ifs <;> norm_num

/-- Negation invariance of `dealiasKeep1D N` for all $N > 0$ (including Nyquist modes where
$-m = m$). -/
theorem dealiasKeep1D_neg {N : ℕ} (hN : 0 < N) (m : ZMod N) :
    dealiasKeep1D N (-m) ↔ dealiasKeep1D N m := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  by_cases hnyq : 2 * m.val = N
  · have hm_ne : m ≠ 0 := by
      intro h
      subst h
      simp at hnyq
      omega
    have : NeZero m := ⟨hm_ne⟩
    have hneg_eq : -m = m := by
      apply ZMod.val_injective
      rw [ZMod.val_neg_of_ne_zero m]
      omega
    rw [hneg_eq]
  · rw [dealiasKeep1D_iff, discreteSignedFreq_neg_of_two_mul_ne hnyq, abs_neg, dealiasKeep1D_iff]

/-- Negation invariance of `dealiasMask2D N` for all $N > 0$. -/
theorem dealiasMask2D_neg {N : ℕ} (hN : 0 < N) (q : ZMod N × ZMod N) :
    dealiasMask2D N (-q) = dealiasMask2D N q := by
  simp only [dealiasMask2D_apply, Prod.fst_neg, Prod.snd_neg, dealiasKeep1D_neg hN]

/-- One-sided Heaviside mask $\prod_i \Theta(k_i^{\mathrm{cut}} - k_i)$ written in `main.tex`
line 262 without absolute values around $k_i$ (shown here in integer frequency units with
cutoff $N / 3$). -/
def oneSidedHeavisideMask2D (N : ℕ) (q : ZMod N × ZMod N) : ℝ :=
  if discreteSignedFreq N q.1 < (N / 3 : ℤ) ∧ discreteSignedFreq N q.2 < (N / 3 : ℤ) then 1 else 0

/-- **Erratum 4 (`main.tex`, line 262)**: on the paper's $N = 256$ grid, the one-sided Heaviside
formula $\prod_i \Theta(k_i^{\mathrm{cut}} - k_i)$ without absolute value retains the negative
Nyquist mode $m_1 = -128$ (`(128 : ZMod 256)`) with weight `1` and breaks conjugate symmetry
between $m_1 = +127$ (`(127 : ZMod 256)`) and $m_1 = -127$ (`-(127 : ZMod 256)`), whereas
`dealiasMask2D 256` filters all three modes to `0`. -/
theorem erratum4_onesided_mask_counterexample :
    let qNyq : ZMod 256 × ZMod 256 := ((128 : ZMod 256), 0)
    let qPos : ZMod 256 × ZMod 256 := ((127 : ZMod 256), 0)
    oneSidedHeavisideMask2D 256 qNyq = 1 ∧
      oneSidedHeavisideMask2D 256 qPos = 0 ∧
      oneSidedHeavisideMask2D 256 (-qPos) = 1 ∧
      dealiasMask2D 256 qNyq = 0 ∧
      dealiasMask2D 256 qPos = 0 ∧
      dealiasMask2D 256 (-qPos) = 0 := by
  simp only [oneSidedHeavisideMask2D, dealiasMask2D_apply, dealiasKeep1D_iff,
    discreteSignedFreq_apply, Prod.fst_neg, Prod.snd_neg, neg_zero, ZMod.val_zero]
  norm_num [show ((128 : ZMod 256)).val = 128 from rfl,
    show ((127 : ZMod 256)).val = 127 from rfl,
    show ((-(127 : ZMod 256))).val = 129 from rfl]

/-- Integer non-wrapping lemma for Orszag's $2/3$-rule: if $a, b, c \in \mathbb{Z}$ each satisfy
$3|a| < N$, $3|b| < N$, and $3|c| < N$ for $N > 0$, then $(a + b \bmod N) = (c \bmod N)$ implies
exact integer equality $a + b = c$. -/
theorem dealias_sum_no_wrap {N : ℕ} (hN : 0 < N) {a b c : ℤ}
    (ha : 3 * |a| < N) (hb : 3 * |b| < N) (hc : 3 * |c| < N)
    (hmod : ((a + b : ℤ) : ZMod N) = (c : ZMod N)) : a + b = c := by
  have hN_pos : (0 : ℤ) < N := Int.ofNat_lt.mpr hN
  have hdvd : (N : ℤ) ∣ a + b - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have h1 : |a + b - c| ≤ |a + b| + |c| := by
    simpa [sub_eq_add_neg] using abs_add_le (a + b) (-c)
  have h2 : |a + b| ≤ |a| + |b| := abs_add_le a b
  have hbound : |(a + b - c : ℤ)| < (N : ℤ) := by omega
  rw [hk, abs_mul, Nat.abs_cast] at hbound
  have hk_lt : |k| < 1 := by nlinarith
  have habs0 : |k| = 0 := by
    have := abs_nonneg k
    omega
  have hk0 : k = 0 := abs_eq_zero.mp habs0
  subst hk0
  omega

private lemma sum_stdAddChar_mul_eq_ite {N : ℕ} [NeZero N] (a : ZMod N) :
    (∑ x : ZMod N, ZMod.stdAddChar (x * a)) = if a = 0 then (N : ℂ) else 0 := by
  have hdft : ZMod.dft (Pi.single (0 : ZMod N) (1 : ℂ)) = fun _ ↦ (1 : ℂ) := by
    ext k
    rw [ZMod.dft_apply, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro h
      exact absurd (Finset.mem_univ 0) h
  have hinv := congrFun (ZMod.dft.symm_apply_apply (Pi.single (0 : ZMod N) (1 : ℂ))) a
  rw [hdft, ZMod.invDFT_apply] at hinv
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum :
      (∑ x : ZMod N, ZMod.stdAddChar (x * a)) =
        (N : ℂ) * (Pi.single (0 : ZMod N) (1 : ℂ) : ZMod N → ℂ) a := by
    have hmul := congrArg ((N : ℂ) * ·) hinv
    simp_rw [smul_eq_mul, mul_one] at hmul
    rwa [← mul_assoc, mul_inv_cancel₀ hN, one_mul] at hmul
  rw [hsum]
  by_cases ha : a = 0
  · subst ha
    simp
  · simp [ha]

private lemma dft2D_mul_invDFT2D {N : ℕ} [NeZero N]
    (fHat gHat : ZMod N × ZMod N → ℂ) (q : ZMod N × ZMod N) :
    ZMod.dft2D (fun p ↦ ZMod.dft2D.symm fHat p * ZMod.dft2D.symm gHat p) q =
      ((N * N : ℕ) : ℂ)⁻¹ *
        ∑ r : ZMod N × ZMod N, fHat r * gHat (q - r) := by
  rw [ZMod.dft2D_apply]
  simp_rw [ZMod.dft2D_symm_apply, smul_eq_mul]
  have hterm (p : ZMod N × ZMod N) :
      ZMod.stdAddChar (-(p.1 * q.1)) * ZMod.stdAddChar (-(p.2 * q.2)) *
        (((N * N : ℕ) : ℂ)⁻¹ *
          ∑ r : ZMod N × ZMod N,
            ZMod.stdAddChar (p.1 * r.1) * ZMod.stdAddChar (p.2 * r.2) * fHat r) *
        (((N * N : ℕ) : ℂ)⁻¹ *
          ∑ s : ZMod N × ZMod N,
            ZMod.stdAddChar (p.1 * s.1) * ZMod.stdAddChar (p.2 * s.2) * gHat s) =
      ((N * N : ℕ) : ℂ)⁻¹ * ((N * N : ℕ) : ℂ)⁻¹ *
        ∑ r : ZMod N × ZMod N, ∑ s : ZMod N × ZMod N,
          fHat r * gHat s *
            (ZMod.stdAddChar (p.1 * (r.1 + s.1 - q.1)) *
              ZMod.stdAddChar (p.2 * (r.2 + s.2 - q.2))) := by
    have hfront :
        ZMod.stdAddChar (-(p.1 * q.1)) * ZMod.stdAddChar (-(p.2 * q.2)) *
          (((N * N : ℕ) : ℂ)⁻¹ *
            ∑ r : ZMod N × ZMod N,
              ZMod.stdAddChar (p.1 * r.1) * ZMod.stdAddChar (p.2 * r.2) * fHat r) *
          (((N * N : ℕ) : ℂ)⁻¹ *
            ∑ s : ZMod N × ZMod N,
              ZMod.stdAddChar (p.1 * s.1) * ZMod.stdAddChar (p.2 * s.2) * gHat s) =
        ((N * N : ℕ) : ℂ)⁻¹ * ((N * N : ℕ) : ℂ)⁻¹ *
          ((∑ r : ZMod N × ZMod N,
              ZMod.stdAddChar (-(p.1 * q.1)) * ZMod.stdAddChar (-(p.2 * q.2)) *
                (ZMod.stdAddChar (p.1 * r.1) * ZMod.stdAddChar (p.2 * r.2) * fHat r)) *
            ∑ s : ZMod N × ZMod N,
              ZMod.stdAddChar (p.1 * s.1) * ZMod.stdAddChar (p.2 * s.2) * gHat s) := by
      rw [← Finset.mul_sum]
      ring
    rw [hfront]
    congr 2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hc1 : ZMod.stdAddChar (-(p.1 * q.1)) * ZMod.stdAddChar (p.1 * r.1) *
        ZMod.stdAddChar (p.1 * s.1) = ZMod.stdAddChar (p.1 * (r.1 + s.1 - q.1)) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    have hc2 : ZMod.stdAddChar (-(p.2 * q.2)) * ZMod.stdAddChar (p.2 * r.2) *
        ZMod.stdAddChar (p.2 * s.2) = ZMod.stdAddChar (p.2 * (r.2 + s.2 - q.2)) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc ZMod.stdAddChar (-(p.1 * q.1)) * ZMod.stdAddChar (-(p.2 * q.2)) *
          (ZMod.stdAddChar (p.1 * r.1) * ZMod.stdAddChar (p.2 * r.2) * fHat r) *
          (ZMod.stdAddChar (p.1 * s.1) * ZMod.stdAddChar (p.2 * s.2) * gHat s)
        = fHat r * gHat s *
            ((ZMod.stdAddChar (-(p.1 * q.1)) * ZMod.stdAddChar (p.1 * r.1) *
                ZMod.stdAddChar (p.1 * s.1)) *
              (ZMod.stdAddChar (-(p.2 * q.2)) * ZMod.stdAddChar (p.2 * r.2) *
                ZMod.stdAddChar (p.2 * s.2))) := by ring
      _ = fHat r * gHat s *
            (ZMod.stdAddChar (p.1 * (r.1 + s.1 - q.1)) *
              ZMod.stdAddChar (p.2 * (r.2 + s.2 - q.2))) := by rw [hc1, hc2]
  have houter :
      (∑ p : ZMod N × ZMod N,
        ZMod.stdAddChar (-(p.1 * q.1)) * ZMod.stdAddChar (-(p.2 * q.2)) *
          ((((N * N : ℕ) : ℂ)⁻¹ *
            ∑ r : ZMod N × ZMod N,
              ZMod.stdAddChar (p.1 * r.1) * ZMod.stdAddChar (p.2 * r.2) * fHat r) *
          (((N * N : ℕ) : ℂ)⁻¹ *
            ∑ s : ZMod N × ZMod N,
              ZMod.stdAddChar (p.1 * s.1) * ZMod.stdAddChar (p.2 * s.2) * gHat s))) =
      ∑ p : ZMod N × ZMod N,
        ((N * N : ℕ) : ℂ)⁻¹ * ((N * N : ℕ) : ℂ)⁻¹ *
          ∑ r : ZMod N × ZMod N, ∑ s : ZMod N × ZMod N,
            fHat r * gHat s *
              (ZMod.stdAddChar (p.1 * (r.1 + s.1 - q.1)) *
                ZMod.stdAddChar (p.2 * (r.2 + s.2 - q.2))) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_assoc, hterm p]
  rw [houter, ← Finset.mul_sum, Finset.sum_comm]
  have hcomm_inner :
      (∑ r : ZMod N × ZMod N, ∑ p : ZMod N × ZMod N, ∑ s : ZMod N × ZMod N,
        fHat r * gHat s *
          (ZMod.stdAddChar (p.1 * (r.1 + s.1 - q.1)) *
            ZMod.stdAddChar (p.2 * (r.2 + s.2 - q.2)))) =
      ∑ r : ZMod N × ZMod N, ∑ s : ZMod N × ZMod N, ∑ p : ZMod N × ZMod N,
        fHat r * gHat s *
          (ZMod.stdAddChar (p.1 * (r.1 + s.1 - q.1)) *
            ZMod.stdAddChar (p.2 * (r.2 + s.2 - q.2))) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm_inner]
  have hinner (r s : ZMod N × ZMod N) :
      (∑ p : ZMod N × ZMod N,
        fHat r * gHat s *
          (ZMod.stdAddChar (p.1 * (r.1 + s.1 - q.1)) *
            ZMod.stdAddChar (p.2 * (r.2 + s.2 - q.2)))) =
      if r + s = q then fHat r * gHat s * ((N * N : ℕ) : ℂ) else 0 := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_stdAddChar_mul_eq_ite, sum_stdAddChar_mul_eq_ite]
    by_cases hrs : r + s = q
    · have h1 : r.1 + s.1 - q.1 = 0 := sub_eq_zero.mpr (congrArg Prod.fst hrs)
      have h2 : r.2 + s.2 - q.2 = 0 := sub_eq_zero.mpr (congrArg Prod.snd hrs)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrs h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), Nat.cast_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrs)]
      by_cases h1 : r.1 + s.1 - q.1 = 0
      · have h2 : r.2 + s.2 - q.2 ≠ 0 := fun h2 ↦ hrs
          (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero, mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul, mul_zero]
  have hswap :
      (∑ r : ZMod N × ZMod N, ∑ s : ZMod N × ZMod N,
        ∑ p : ZMod N × ZMod N,
          fHat r * gHat s *
            (ZMod.stdAddChar (p.1 * (r.1 + s.1 - q.1)) *
              ZMod.stdAddChar (p.2 * (r.2 + s.2 - q.2)))) =
      ∑ r : ZMod N × ZMod N, fHat r * gHat (q - r) * ((N * N : ℕ) : ℂ) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [hinner]
    rw [Finset.sum_eq_single (q - r)]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (add_sub_cancel r q) h)]
    · intro s _ hs
      have hne : r + s ≠ q := fun h ↦ hs (eq_sub_of_add_eq' h)
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hswap, ← Finset.sum_mul]
  have hN_ne : ((N * N : ℕ) : ℂ) ≠ 0 := by
    have : N * N ≠ 0 := Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne N)
    exact Nat.cast_ne_zero.mpr this
  calc ((N * N : ℕ) : ℂ)⁻¹ * ((N * N : ℕ) : ℂ)⁻¹ *
        ((∑ r : ZMod N × ZMod N, fHat r * gHat (q - r)) * ((N * N : ℕ) : ℂ))
      = ((N * N : ℕ) : ℂ)⁻¹ * (((N * N : ℕ) : ℂ)⁻¹ * ((N * N : ℕ) : ℂ)) *
          ∑ r : ZMod N × ZMod N, fHat r * gHat (q - r) := by ring
    _ = ((N * N : ℕ) : ℂ)⁻¹ * ∑ r : ZMod N × ZMod N, fHat r * gHat (q - r) := by
        rw [inv_mul_cancel₀ hN_ne, mul_one]

/-- **Orszag's $2/3$-Rule Quadratic Alias-Free Convolution Theorem**: for any 2D spectra
$\hat{f}, \hat{g} : \mathbb{Z}/N\mathbb{Z} \times \mathbb{Z}/N\mathbb{Z} \to \mathbb{C}$
supported in the $2/3$-dealiased box (`dealiasKeep1D N q.1 ∧ dealiasKeep1D N q.2`), on every
kept mode $q$ (`dealiasKeep1D N q.1 ∧ dealiasKeep1D N q.2`), the 2D DFT of the pointwise
physical-space product $\mathcal{F}_2^{-1}(\hat{f}) \cdot \mathcal{F}_2^{-1}(\hat{g})$
agrees identically with the unaliased integer-lattice mode convolution (with zero modulo-$N$
frequency wrap-around). -/
theorem orszag_two_thirds_quadratic_alias_free {N : ℕ} [NeZero N]
    (fHat gHat : ZMod N × ZMod N → ℂ)
    (hf : ∀ r : ZMod N × ZMod N, ¬ (dealiasKeep1D N r.1 ∧ dealiasKeep1D N r.2) → fHat r = 0)
    (hg : ∀ s : ZMod N × ZMod N, ¬ (dealiasKeep1D N s.1 ∧ dealiasKeep1D N s.2) → gHat s = 0)
    {q : ZMod N × ZMod N} (hq : dealiasKeep1D N q.1 ∧ dealiasKeep1D N q.2) :
    ZMod.dft2D (fun p ↦ ZMod.dft2D.symm fHat p * ZMod.dft2D.symm gHat p) q =
      ((N * N : ℕ) : ℂ)⁻¹ *
        ∑ r ∈ Finset.univ.filter (fun r : ZMod N × ZMod N ↦
            discreteSignedFreq N r.1 + discreteSignedFreq N (q - r).1 =
              discreteSignedFreq N q.1 ∧
            discreteSignedFreq N r.2 + discreteSignedFreq N (q - r).2 =
              discreteSignedFreq N q.2),
          fHat r * gHat (q - r) := by
  rw [dft2D_mul_invDFT2D]
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnot ↦ ?_
  by_cases hfr : dealiasKeep1D N r.1 ∧ dealiasKeep1D N r.2
  · by_cases hgs : dealiasKeep1D N (q - r).1 ∧ dealiasKeep1D N (q - r).2
    · exfalso
      apply hnot
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ r, ?_, ?_⟩
      · refine dealias_sum_no_wrap (NeZero.pos N) hfr.1 hgs.1 hq.1 ?_
        rw [Int.cast_add, discreteSignedFreq_coe, discreteSignedFreq_coe, discreteSignedFreq_coe]
        exact add_sub_cancel r.1 q.1
      · refine dealias_sum_no_wrap (NeZero.pos N) hfr.2 hgs.2 hq.2 ?_
        rw [Int.cast_add, discreteSignedFreq_coe, discreteSignedFreq_coe, discreteSignedFreq_coe]
        exact add_sub_cancel r.2 q.2
    · rw [hg (q - r) hgs, mul_zero]
  · rw [hf r hfr, zero_mul]

/-- **Sharpness of the $2/3$-rule for quadratic vs. cubic nonlinearities**: on $N = 6$, the mode
$m = 1 \in \mathbb{Z}/6\mathbb{Z}$ lies strictly inside the $2/3$-dealiased keep set
($3 \cdot |1| = 3 < 6$), yet its threefold product $m + m + m = 3 \in \mathbb{Z}/6\mathbb{Z}$
wraps modulo $6$ to signed frequency $-3 \ne 1 + 1 + 1 = 3$. -/
theorem cubic_aliasing_sharpness_witness :
    let m : ZMod 6 := 1
    dealiasKeep1D 6 m ∧
      discreteSignedFreq 6 m = 1 ∧
      discreteSignedFreq 6 (m + m + m) = -3 ∧
      discreteSignedFreq 6 m + discreteSignedFreq 6 m + discreteSignedFreq 6 m ≠
        discreteSignedFreq 6 (m + m + m) := by
  decide

/-! ### 3. Python `myexp` Evaluation of $\varphi_1$ -/

/-- Removable-singularity evaluation of $(x - 1) / \ln x$ at $x = 1$, matching `myexp(x)` in
Section 3 (`main.tex`, lines 291–293). -/
noncomputable def pythonMyExp (x : ℝ) : ℝ :=
  if x = 1 then 1 else (x - 1) / Real.log x

/-- Definitional formula for `pythonMyExp`. -/
theorem pythonMyExp_def (x : ℝ) :
    pythonMyExp x = if x = 1 then 1 else (x - 1) / Real.log x := by rfl

/-- Pointwise evaluation formula for `pythonMyExp`. -/
@[simp, grind =]
theorem pythonMyExp_apply (x : ℝ) :
    pythonMyExp x = if x = 1 then 1 else (x - 1) / Real.log x := by rfl

/-- Evaluation of `pythonMyExp` at $x = 1$. -/
theorem pythonMyExp_one : pythonMyExp 1 = 1 := by
  simp [pythonMyExp_apply]

/-- Exact agreement of `pythonMyExp (Real.exp z)` with the entire $\varphi_1$ power series
`NumericalAnalysis.phiSeries 1 z` for every $z \in \mathbb{R}$. -/
theorem pythonMyExp_exp_eq_phiSeries (z : ℝ) :
    pythonMyExp (Real.exp z) = NumericalAnalysis.phiSeries 1 z := by
  by_cases hz : z = 0
  · subst hz
    simp [pythonMyExp_apply]
  · have hexp : Real.exp z ≠ 1 := by
      simpa using Real.exp_injective.ne hz
    rw [pythonMyExp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hexp), Real.log_exp]
    have hrec := NumericalAnalysis.phiSeries_succ_eq_div (𝕜 := ℝ) 0 hz
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, NumericalAnalysis.phiSeries_zero,
      ← Real.exp_eq_exp_ℝ] at hrec
    exact hrec.symm

/-- Positivity and unit upper bound $0 < \mathrm{pythonMyExp}(\exp z) \le 1$ for every
$z \le 0$. -/
theorem pythonMyExp_exp_bounds_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    0 < pythonMyExp (Real.exp z) ∧ pythonMyExp (Real.exp z) ≤ 1 := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [pythonMyExp_apply]
  · have hz_neg : z < 0 := lt_of_le_of_ne hz hz0
    have hexp_ne : Real.exp z ≠ 1 := by
      simpa using Real.exp_injective.ne hz0
    have hexp_lt : Real.exp z < 1 := Real.exp_lt_one_iff.mpr hz_neg
    rw [pythonMyExp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hexp_ne), Real.log_exp]
    refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr hexp_lt) hz_neg, ?_⟩
    rw [div_le_one_of_neg hz_neg]
    linarith [Real.add_one_le_exp z]

/-! ### 4. 2D Discrete Spectral Time-Stepping Loop and Invariants -/

/-- Time-integration scheme choices implemented in Section 3 (`main.tex`, lines 283–296):
Implicit–Explicit Euler (`imex`), Integrating Factor (`ifScheme`), and Exponential Time
Differencing (`etd`). -/
inductive SpectralSchemeKind : Type
  | imex
  | ifScheme
  | etd
  deriving DecidableEq, Repr

/-- Linear modal time-marching multiplier $T_{\mathrm{linear}, q}$ for step size $h \in \mathbb{R}$
and real linear Fourier symbol $L_k : \mathbb{Z}/N\mathbb{Z} \times \mathbb{Z}/N\mathbb{Z} \to
\mathbb{R}$ (`main.tex`, lines 284, 287, 290). -/
noncomputable def spectralLinearMult {N : ℕ} (scheme : SpectralSchemeKind) (h : ℝ)
    (L_k : ZMod N × ZMod N → ℝ) (q : ZMod N × ZMod N) : ℝ :=
  match scheme with
  | .imex => 1 / (1 - h * L_k q)
  | .ifScheme => Real.exp (h * L_k q)
  | .etd => Real.exp (h * L_k q)

/-- Dealiased nonlinear modal time-marching multiplier $T_{\mathrm{non}, q}$ incorporating the
$2/3$-rule mask `dealiasMask2D` (`main.tex`, lines 285, 288, 295). -/
noncomputable def spectralNonlinMult {N : ℕ} (scheme : SpectralSchemeKind) (h : ℝ)
    (L_k : ZMod N × ZMod N → ℝ) (q : ZMod N × ZMod N) : ℝ :=
  match scheme with
  | .imex => dealiasMask2D N q * h / (1 - h * L_k q)
  | .ifScheme => dealiasMask2D N q * h * Real.exp (h * L_k q)
  | .etd => dealiasMask2D N q * h * pythonMyExp (Real.exp (h * L_k q))

/-- Definitional formula for `spectralLinearMult`. -/
theorem spectralLinearMult_def {N : ℕ} (scheme : SpectralSchemeKind) (h : ℝ)
    (L_k : ZMod N × ZMod N → ℝ) (q : ZMod N × ZMod N) :
    spectralLinearMult scheme h L_k q =
      match scheme with
      | .imex => 1 / (1 - h * L_k q)
      | .ifScheme => Real.exp (h * L_k q)
      | .etd => Real.exp (h * L_k q) := by rfl

/-- Definitional formula for `spectralNonlinMult`. -/
theorem spectralNonlinMult_def {N : ℕ} (scheme : SpectralSchemeKind) (h : ℝ)
    (L_k : ZMod N × ZMod N → ℝ) (q : ZMod N × ZMod N) :
    spectralNonlinMult scheme h L_k q =
      match scheme with
      | .imex => dealiasMask2D N q * h / (1 - h * L_k q)
      | .ifScheme => dealiasMask2D N q * h * Real.exp (h * L_k q)
      | .etd => dealiasMask2D N q * h * pythonMyExp (Real.exp (h * L_k q)) := by rfl

/-- At a mode where $L_k q = 0$, the linear multiplier equals `1` for all three schemes. -/
theorem spectralLinearMult_eq_one_of_zero {N : ℕ} (scheme : SpectralSchemeKind) (h : ℝ)
    {L_k : ZMod N × ZMod N → ℝ} {q : ZMod N × ZMod N} (hL : L_k q = 0) :
    spectralLinearMult scheme h L_k q = 1 := by
  cases scheme <;> simp [spectralLinearMult_def, hL]

/-- Dissipative linear multiplier bounds $0 \le T_{\mathrm{linear}, q} \le 1$ whenever $h \ge 0$
and $L_k q \le 0$. -/
theorem spectralLinearMult_bounds_of_nonpos {N : ℕ} (scheme : SpectralSchemeKind) {h : ℝ}
    (hh : 0 ≤ h) {L_k : ZMod N × ZMod N → ℝ} {q : ZMod N × ZMod N} (hL : L_k q ≤ 0) :
    0 ≤ spectralLinearMult scheme h L_k q ∧ spectralLinearMult scheme h L_k q ≤ 1 := by
  have hz : h * L_k q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh hL
  cases scheme
  · simp only [spectralLinearMult_def]
    refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith
  · simp only [spectralLinearMult_def]
    exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr hz⟩
  · simp only [spectralLinearMult_def]
    exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr hz⟩

/-- Dissipative nonlinear multiplier bounds $0 \le T_{\mathrm{non}, q} \le h$ whenever $h \ge 0$
and $L_k q \le 0$. -/
theorem spectralNonlinMult_bounds_of_nonpos {N : ℕ} (scheme : SpectralSchemeKind) {h : ℝ}
    (hh : 0 ≤ h) {L_k : ZMod N × ZMod N → ℝ} {q : ZMod N × ZMod N} (hL : L_k q ≤ 0) :
    0 ≤ spectralNonlinMult scheme h L_k q ∧ spectralNonlinMult scheme h L_k q ≤ h := by
  have hz : h * L_k q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh hL
  have hm := dealiasMask2D_bounds N q
  have hmh_nn : 0 ≤ dealiasMask2D N q * h := mul_nonneg hm.1 hh
  have hmh_le : dealiasMask2D N q * h ≤ h := mul_le_of_le_one_left hh hm.2
  cases scheme
  · simp only [spectralNonlinMult_def]
    refine ⟨div_nonneg hmh_nn (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · simp only [spectralNonlinMult_def]
    exact ⟨mul_nonneg hmh_nn (Real.exp_nonneg _),
      (mul_le_of_le_one_right hmh_nn (Real.exp_le_one_iff.mpr hz)).trans hmh_le⟩
  · simp only [spectralNonlinMult_def]
    have hphi := pythonMyExp_exp_bounds_of_nonpos hz
    exact ⟨mul_nonneg hmh_nn (le_of_lt hphi.1),
      (mul_le_of_le_one_right hmh_nn hphi.2).trans hmh_le⟩

/-- Single-step Fourier-space modal update
$\hat{u}^{\mathrm{next}}_q = \hat{u}_q T_{\mathrm{linear}, q} +
\widehat{N}(u)_q T_{\mathrm{non}, q}$ (`main.tex`, line 312). -/
noncomputable def discreteSpectralModeUpdate {N : ℕ} [NeZero N]
    (scheme : SpectralSchemeKind) (h : ℝ) (L_k : ZMod N × ZMod N → ℝ)
    (N_op : (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℂ))
    (u : ZMod N × ZMod N → ℝ) (q : ZMod N × ZMod N) : ℂ :=
  ZMod.dft2D (fun p ↦ (u p : ℂ)) q * (spectralLinearMult scheme h L_k q : ℂ) +
    N_op u q * (spectralNonlinMult scheme h L_k q : ℂ)

/-- Definitional formula for `discreteSpectralModeUpdate`. -/
theorem discreteSpectralModeUpdate_def {N : ℕ} [NeZero N]
    (scheme : SpectralSchemeKind) (h : ℝ) (L_k : ZMod N × ZMod N → ℝ)
    (N_op : (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℂ))
    (u : ZMod N × ZMod N → ℝ) (q : ZMod N × ZMod N) :
    discreteSpectralModeUpdate scheme h L_k N_op u q =
      ZMod.dft2D (fun p ↦ (u p : ℂ)) q * (spectralLinearMult scheme h L_k q : ℂ) +
        N_op u q * (spectralNonlinMult scheme h L_k q : ℂ) := by rfl

/-- Single-step physical-space update
$u^{(1)}_p = \mathrm{Re}(\mathcal{F}_2^{-1}(\hat{u}^{\mathrm{next}})_p)$ (`main.tex`, lines 306,
310–314). -/
noncomputable def discreteSpectralStep {N : ℕ} [NeZero N]
    (scheme : SpectralSchemeKind) (h : ℝ) (L_k : ZMod N × ZMod N → ℝ)
    (N_op : (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℂ))
    (u : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  (ZMod.dft2D.symm (discreteSpectralModeUpdate scheme h L_k N_op u) p).re

/-- Definitional formula for `discreteSpectralStep`. -/
theorem discreteSpectralStep_def {N : ℕ} [NeZero N]
    (scheme : SpectralSchemeKind) (h : ℝ) (L_k : ZMod N × ZMod N → ℝ)
    (N_op : (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℂ))
    (u : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) :
    discreteSpectralStep scheme h L_k N_op u p =
      (ZMod.dft2D.symm (discreteSpectralModeUpdate scheme h L_k N_op u) p).re := by rfl

/-- $n$-step physical-space time-stepping iteration of the 2D pseudo-spectral solver
(`main.tex`, lines 308–317). -/
noncomputable def discreteSpectralIter {N : ℕ} [NeZero N]
    (scheme : SpectralSchemeKind) (h : ℝ) (L_k : ZMod N × ZMod N → ℝ)
    (N_op : (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℂ)) :
    ℕ → (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℝ)
  | 0, u => u
  | n + 1, u => discreteSpectralIter scheme h L_k N_op n (discreteSpectralStep scheme h L_k N_op u)

/-- Base case of `discreteSpectralIter`. -/
@[simp, grind =]
theorem discreteSpectralIter_zero {N : ℕ} [NeZero N]
    (scheme : SpectralSchemeKind) (h : ℝ) (L_k : ZMod N × ZMod N → ℝ)
    (N_op : (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℂ))
    (u : ZMod N × ZMod N → ℝ) :
    discreteSpectralIter scheme h L_k N_op 0 u = u := by rfl

/-- Step recurrence of `discreteSpectralIter`. -/
@[simp, grind =]
theorem discreteSpectralIter_succ {N : ℕ} [NeZero N]
    (scheme : SpectralSchemeKind) (h : ℝ) (L_k : ZMod N × ZMod N → ℝ)
    (N_op : (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℂ))
    (n : ℕ) (u : ZMod N × ZMod N → ℝ) :
    discreteSpectralIter scheme h L_k N_op (n + 1) u =
      discreteSpectralIter scheme h L_k N_op n (discreteSpectralStep scheme h L_k N_op u) := by rfl

/-- **Hermitian symmetry preservation and reality of the inverse 2D DFT**: if the linear symbol
is even ($L_k(-q) = L_k(q)$) and the nonlinear Fourier operator is Hermitian-symmetric
($\widehat{N}(u)(-q) = \overline{\widehat{N}(u)(q)}$), then the updated Fourier modes
$\hat{u}^{\mathrm{next}}$ satisfy
$\hat{u}^{\mathrm{next}}(-q) = \overline{\hat{u}^{\mathrm{next}}(q)}$
and the inverse 2D DFT $\mathcal{F}_2^{-1}(\hat{u}^{\mathrm{next}})_p$ has identically zero
imaginary part at every grid node $p$ (justifying `ifft2(n_k).real` in `main.tex`, line 314). -/
theorem discreteSpectralStep_hermitian_preserved {N : ℕ} [NeZero N]
    (scheme : SpectralSchemeKind) (h : ℝ) {L_k : ZMod N × ZMod N → ℝ}
    {N_op : (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℂ)}
    (u : ZMod N × ZMod N → ℝ)
    (hL : ∀ q : ZMod N × ZMod N, L_k (-q) = L_k q)
    (hN_op : ∀ q : ZMod N × ZMod N, N_op u (-q) = star (N_op u q)) :
    (∀ q : ZMod N × ZMod N,
        discreteSpectralModeUpdate scheme h L_k N_op u (-q) =
          star (discreteSpectralModeUpdate scheme h L_k N_op u q)) ∧
      (∀ p : ZMod N × ZMod N,
        (ZMod.dft2D.symm (discreteSpectralModeUpdate scheme h L_k N_op u) p).im = 0) := by
  have hlin_neg (q : ZMod N × ZMod N) :
      spectralLinearMult scheme h L_k (-q) = spectralLinearMult scheme h L_k q := by
    cases scheme <;> rw [spectralLinearMult_def, spectralLinearMult_def, hL q]
  have hnon_neg (q : ZMod N × ZMod N) :
      spectralNonlinMult scheme h L_k (-q) = spectralNonlinMult scheme h L_k q := by
    cases scheme <;>
      rw [spectralNonlinMult_def, spectralNonlinMult_def, dealiasMask2D_neg (NeZero.pos N) q, hL q]
  have hherm (q : ZMod N × ZMod N) :
      discreteSpectralModeUpdate scheme h L_k N_op u (-q) =
        star (discreteSpectralModeUpdate scheme h L_k N_op u q) := by
    rw [discreteSpectralModeUpdate_def, discreteSpectralModeUpdate_def,
      ZMod.dft2D_real_neg, hlin_neg, hN_op, hnon_neg, star_add, star_mul', star_mul']
    simp only [Complex.star_def, Complex.conj_ofReal]
  refine ⟨hherm, fun p ↦ ?_⟩
  rw [ZMod.dft2D_symm_apply, smul_eq_mul,
    show ((N * N : ℕ) : ℂ) = (((N * N : ℕ) : ℝ) : ℂ) by norm_cast,
    ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero]
  refine mul_eq_zero_of_right _ (Complex.conj_eq_iff_im.mp ?_)
  rw [← Complex.star_def, star_sum]
  calc ∑ q : ZMod N × ZMod N,
        star (ZMod.stdAddChar (p.1 * q.1) * ZMod.stdAddChar (p.2 * q.2) *
          discreteSpectralModeUpdate scheme h L_k N_op u q)
      = ∑ q : ZMod N × ZMod N,
          ZMod.stdAddChar (p.1 * (-q).1) * ZMod.stdAddChar (p.2 * (-q).2) *
            discreteSpectralModeUpdate scheme h L_k N_op u (-q) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hherm, star_mul', star_mul', ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
          ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, Prod.fst_neg, Prod.snd_neg, mul_neg,
          mul_neg, AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
          Circle.coe_inv_eq_conj, Complex.star_def]
    _ = ∑ q : ZMod N × ZMod N,
          ZMod.stdAddChar (p.1 * q.1) * ZMod.stdAddChar (p.2 * q.2) *
            discreteSpectralModeUpdate scheme h L_k N_op u q :=
        Finset.sum_bij (fun (q : ZMod N × ZMod N) _ ↦ -q)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ neg_injective h)
          (fun q _ ↦ ⟨-q, Finset.mem_univ _, neg_neg q⟩)
          (fun _ _ ↦ rfl)

/-- Under the Hermitian symmetry hypotheses of `discreteSpectralStep_hermitian_preserved`,
taking the 2D DFT of the updated physical grid recovers `discreteSpectralModeUpdate` exactly. -/
theorem dft2D_discreteSpectralStep_eq {N : ℕ} [NeZero N]
    (scheme : SpectralSchemeKind) (h : ℝ) {L_k : ZMod N × ZMod N → ℝ}
    {N_op : (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℂ)}
    (u : ZMod N × ZMod N → ℝ)
    (hL : ∀ q : ZMod N × ZMod N, L_k (-q) = L_k q)
    (hN_op : ∀ q : ZMod N × ZMod N, N_op u (-q) = star (N_op u q)) :
    ZMod.dft2D (fun p ↦ (discreteSpectralStep scheme h L_k N_op u p : ℂ)) =
      discreteSpectralModeUpdate scheme h L_k N_op u := by
  have him := (discreteSpectralStep_hermitian_preserved scheme h u hL hN_op).2
  have hfun : (fun p ↦ (discreteSpectralStep scheme h L_k N_op u p : ℂ)) =
      ZMod.dft2D.symm (discreteSpectralModeUpdate scheme h L_k N_op u) := by
    ext p
    apply Complex.ext
    · rw [Complex.ofReal_re, discreteSpectralStep_def]
    · rw [Complex.ofReal_im, him p]
  rw [hfun]
  exact ZMod.dft2D.apply_symm_apply _

/-- **Discrete mass conservation**: when the zero-frequency linear symbol and nonlinear Fourier
component vanish ($L_k(0) = 0$ and $\widehat{N}(u)(0) = 0$), a single time step preserves the
total grid sum $\sum_p u^{(1)}_p = \sum_p u_p$. -/
theorem discreteSpectralStep_mass_conserved {N : ℕ} [NeZero N]
    (scheme : SpectralSchemeKind) (h : ℝ) {L_k : ZMod N × ZMod N → ℝ}
    {N_op : (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℂ)}
    (u : ZMod N × ZMod N → ℝ)
    (hL0 : L_k 0 = 0) (hN0 : N_op u 0 = 0) :
    ∑ p : ZMod N × ZMod N, discreteSpectralStep scheme h L_k N_op u p =
      ∑ p : ZMod N × ZMod N, u p := by
  have hsum_inv :
      (∑ p : ZMod N × ZMod N,
        ZMod.dft2D.symm (discreteSpectralModeUpdate scheme h L_k N_op u) p) =
      discreteSpectralModeUpdate scheme h L_k N_op u 0 := by
    simp_rw [ZMod.dft2D_symm_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner (q : ZMod N × ZMod N) :
        (∑ p : ZMod N × ZMod N,
          ZMod.stdAddChar (p.1 * q.1) * ZMod.stdAddChar (p.2 * q.2) *
            discreteSpectralModeUpdate scheme h L_k N_op u q) =
        if q = 0 then discreteSpectralModeUpdate scheme h L_k N_op u 0 * ((N * N : ℕ) : ℂ)
        else 0 := by
      rw [← Finset.sum_mul, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      simp_rw [sum_stdAddChar_mul_eq_ite]
      by_cases hq : q = 0
      · subst hq
        simp only [Prod.fst_zero, Prod.snd_zero, ite_true, Nat.cast_mul]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
        by_cases hq1 : q.1 = 0
        · have hq2 : q.2 ≠ 0 := fun hq2 ↦ hq (Prod.ext hq1 hq2)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hq2), mul_zero, zero_mul]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq1), zero_mul, zero_mul]
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hN_ne : ((N * N : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne N))
    calc ((N * N : ℕ) : ℂ)⁻¹ *
          (discreteSpectralModeUpdate scheme h L_k N_op u 0 * ((N * N : ℕ) : ℂ))
        = (((N * N : ℕ) : ℂ)⁻¹ * ((N * N : ℕ) : ℂ)) *
            discreteSpectralModeUpdate scheme h L_k N_op u 0 := by ring
      _ = discreteSpectralModeUpdate scheme h L_k N_op u 0 := by
          rw [inv_mul_cancel₀ hN_ne, one_mul]
  have hmode0 :
      discreteSpectralModeUpdate scheme h L_k N_op u 0 = ∑ p : ZMod N × ZMod N, (u p : ℂ) := by
    rw [discreteSpectralModeUpdate_def, spectralLinearMult_eq_one_of_zero scheme h hL0, hN0,
      Complex.ofReal_one, mul_one, zero_mul, add_zero, ZMod.dft2D_apply_zero]
  have hre := congrArg Complex.re (hsum_inv.trans hmode0)
  simpa [discreteSpectralStep_def] using hre

/-- **Dissipative linear mode contraction**: for $h \ge 0$, $L_k(q) \le 0$, and vanishing
nonlinear forcing $\widehat{N}(u)(q) = 0$, the modulus of the updated Fourier coefficient at
mode $q$ is bounded above by its initial modulus for all three time-stepping schemes (`imex`,
`ifScheme`, `etd`). -/
theorem discreteSpectralStep_linear_mode_contraction {N : ℕ} [NeZero N]
    (scheme : SpectralSchemeKind) {h : ℝ} (hh : 0 ≤ h) {L_k : ZMod N × ZMod N → ℝ}
    {N_op : (ZMod N × ZMod N → ℝ) → (ZMod N × ZMod N → ℂ)}
    (u : ZMod N × ZMod N → ℝ) {q : ZMod N × ZMod N}
    (hL : L_k q ≤ 0) (hN_zero : N_op u q = 0) :
    ‖discreteSpectralModeUpdate scheme h L_k N_op u q‖ ≤
      ‖ZMod.dft2D (fun p ↦ (u p : ℂ)) q‖ := by
  have hb := spectralLinearMult_bounds_of_nonpos scheme hh hL
  rw [discreteSpectralModeUpdate_def, hN_zero, zero_mul, add_zero, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hb.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hb.2

end Papers.arxiv_2305_08998
