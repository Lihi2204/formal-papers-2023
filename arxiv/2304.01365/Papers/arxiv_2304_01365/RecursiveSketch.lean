module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan
   Shomorony, Olgica Milenkovic, "Finding a Burst of Positives via Nonadaptive Semiquantitative
   Group Testing", arXiv:2304.01365 (v1), https://arxiv.org/abs/2304.01365v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2304_01365.RepeatMeas
import Mathlib.Tactic

/-!
# Recursive Paired-Gray Construction, Saturation Exact Scheme, and Modified Sketch Matrix

This module formalizes the recursive paired-Gray construction $\mathbf{M}[h]$ (Equation (3) and
Lemma 2), the Saturation Exact Scheme for $s = \ell$, and the construction and boundary-zero
lemmas of the modified recursive sketch matrix $\mathbf{M}'[i]$ and general sketch matrix
$\mathbf{K}$ from Section IV-A1 of Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan Shomorony, and Olgica
Milenkovic, *"Finding a Burst of Positives via Nonadaptive Semiquantitative Group Testing"*
(`arXiv:2304.01365v1`), under standard Lean axioms.

## Main declarations

* Recursive construction $\mathbf{M}[h]^\infty$ and Lemma 2:
  - `recRepeatCount`, `recRepeatCount_mul_add_one`, `recRepeatCount_pos`, `recRepeatCount_one`:
    repetition count $c_m = \frac{(\ell + 1)^m - 1}{\ell}$ for $s = \ell$.
  - `recMeas`, `recMeas_apply`, `isBinaryMatrix_recMeas`, `recMeas_one`, `recMeas_succ`:
    recursive $h \times n$ matrix $\mathbf{M}[h]^\infty$.
  - `measOutcome_recMeas`, `outcomeMatrix_recMeas`: Lemma 2 showing that $\mathbf{M}[h]^\infty$
    produces outcome matrix $(\mathbf{P}_{\ell + 1, h} \otimes \mathbf{1}^{\ell + 1})^\infty$.
* Exact fixed-length burst scheme for the saturation model $s = \ell$:
  - `satBottomRow`, `satBottomRow_apply`, `measDot_satBottomRow`, `measOutcome_satBottomRow`:
    bottom measurement row $\mathbf{0}^\ell (\mathbf{1}^{\ell + 1}\mathbf{0}^{\ell + 1})^\infty$.
  - `satExactMatrix`, `satExactMatrix_succ_eq_vcat`, `measOutcome_satExactMatrix`,
    `outcomeMatrix_satExactMatrix_eq_grayCode`, `solvesFixedBurst_satExactMatrix_of_le_pow`:
    $h \times n$ saturation exact measurement matrix.
  - `solvesFixedBurst_saturation_eq_length`, `minMeasFixed_saturation_eq_length_le`: saturation
    exact theorem (`sec_results.tex`, lines 97–104) achieving $\lceil \log_{\ell + 1}(n - \ell + 1)
    \rceil$ measurements.
* Modified recursive sketch matrix $\mathbf{M}'[i]$ and general sketch matrix $\mathbf{K}$:
  - `sketchHalfWidth`, `sketchHalfWidth_decomp`, `pow_mul_lt_sketchHalfWidth`,
    `sketchHalfWidth_ge_one`, `sketchRem_lt`, `sketchQuot_pos`, `sketchQuot_mul_add_one`,
    `sketchHalfWidth_pos`, `sketchHalfWidth_succ_eq`: half-width sequence $H_i$ and bounds.
  - `stepBottomIdxVal`, `stepBottomIdxVal_lt`, `stepBottomIdxVal_copy`: column-index folding
    map for $\mathbf{M}'[i + 1]$.
  - `sketchTopRow`, `sketchTopRow_apply`, `stepBottomCols`, `stepBottomCols_apply`, `recSketchMod`,
    `recSketchMod_succ_zero`, `recSketchMod_succ_succ`, `recSketchMod_one_apply`,
    `isBinaryMatrix_recSketchMod`, `generalSketchMatrix`, `generalSketchMatrix_apply`,
    `isBinaryMatrix_generalSketchMatrix`: construction of $\mathbf{M}'[i]$ and $\mathbf{K}$.
  - `recSketchMod_top_left_zero`, `recSketchMod_bot_left_zero`: left-prefix vanishing lemmas on
    $\mathbf{M}'[i]$ needed for the general window-dot analysis.
-/

public section

namespace Papers.arxiv_2304_01365

/-! ### Recursive Paired-Gray Construction $\mathbf{M}[h]$ (Lemma 2) -/

/-- Repetition parameter $c_m = \frac{(\ell + 1)^m - 1}{\ell}$ appearing in the recursive
measurement matrix $\mathbf{M}[h]$ for $s = \ell$. -/
@[expose] def recRepeatCount (ℓ m : ℕ) : ℕ := ((ℓ + 1) ^ m - 1) / ℓ

private theorem dvd_pow_add_one_sub_one (ℓ m : ℕ) : ℓ ∣ (ℓ + 1) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ (ℓ + 1) ^ m := Nat.one_le_pow m (ℓ + 1) (Nat.succ_pos ℓ)
    have hmul : (ℓ + 1) ^ (m + 1) = ((ℓ + 1) ^ m - 1) * (ℓ + 1) + (ℓ + 1) := by
      calc
        (ℓ + 1) ^ (m + 1) = (((ℓ + 1) ^ m - 1) + 1) * (ℓ + 1) := by
          rw [pow_succ, Nat.sub_add_cancel hpos]
        _ = ((ℓ + 1) ^ m - 1) * (ℓ + 1) + (ℓ + 1) := by ring
    rw [show (ℓ + 1) ^ (m + 1) - 1 = ((ℓ + 1) ^ m - 1) * (ℓ + 1) + ℓ by omega]
    exact dvd_add (dvd_mul_of_dvd_left ih (ℓ + 1)) dvd_rfl

theorem recRepeatCount_mul_add_one {ℓ : ℕ} (_hℓ : 0 < ℓ) (m : ℕ) :
    recRepeatCount ℓ m * ℓ + 1 = (ℓ + 1) ^ m := by
  unfold recRepeatCount
  have := Nat.one_le_pow m (ℓ + 1) (Nat.succ_pos ℓ)
  have := Nat.div_mul_cancel (dvd_pow_add_one_sub_one ℓ m); omega

theorem recRepeatCount_pos {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) :
    0 < recRepeatCount ℓ m := by
  have hpow : ℓ + 1 ≤ (ℓ + 1) ^ m := by simpa using Nat.pow_le_pow_right (Nat.succ_pos ℓ) hm
  have hEq := recRepeatCount_mul_add_one hℓ m
  by_contra h0; rw [show recRepeatCount ℓ m = 0 by omega, zero_mul, zero_add] at hEq; omega

@[simp]
theorem recRepeatCount_one {ℓ : ℕ} (hℓ : 0 < ℓ) : recRepeatCount ℓ 1 = 1 := by
  unfold recRepeatCount; simp [Nat.div_self hℓ]

/-- Recursive measurement matrix $\mathbf{M}[h]^\infty$ of size $h \times n$ for $s = \ell$, whose
$r$-th row ($0 \le r < h$) is $\mathbf{m}\!\left(\frac{(\ell + 1)^{h - r} - 1}{\ell}\right)$. -/
@[expose] def recMeas (n ℓ : ℕ) (T : Thresholds ℓ n) (h : ℕ) : Fin h → Fin n → ℕ :=
  fun r ↦ repeatMeas n (recRepeatCount ℓ (h - r.1)) ℓ T 0

@[simp]
theorem recMeas_apply (n ℓ : ℕ) (T : Thresholds ℓ n) (h : ℕ) (r : Fin h) (j : Fin n) :
    recMeas n ℓ T h r j = repeatMeas n (recRepeatCount ℓ (h - r.1)) ℓ T 0 j := rfl

theorem isBinaryMatrix_recMeas (n ℓ : ℕ) (T : Thresholds ℓ n) (h : ℕ) :
    IsBinaryMatrix (recMeas n ℓ T h) :=
  fun r j ↦ isBinaryMatrix_repeatMeas n (recRepeatCount ℓ (h - r.1)) ℓ T 0 j

/-- Base case of the recursive construction: $\mathbf{M}[1]^\infty = \mathbf{m}(1)$. -/
theorem recMeas_one {n ℓ : ℕ} (hℓ : 0 < ℓ) (T : Thresholds ℓ n) :
    recMeas n ℓ T 1 = repeatMeas n 1 ℓ T := by
  ext r j; have hr : r = 0 := Fin.ext (by omega); subst hr
  change recMeas n ℓ T 1 0 j = repeatMeas n 1 ℓ T 0 j
  simp [recMeas, recRepeatCount_one hℓ]

/-- Recursive step of Equation (3):
$\mathbf{M}[h + 1]^\infty = \begin{bmatrix}
\mathbf{m}\!\left(\frac{(\ell + 1)^{h + 1} - 1}{\ell}\right) \\
\mathbf{M}[h]^\infty \end{bmatrix}$. -/
theorem recMeas_succ (n ℓ : ℕ) (T : Thresholds ℓ n) (h : ℕ) (r : Fin (1 + h)) (j : Fin n) :
    recMeas n ℓ T (h + 1) ⟨r.1, by omega⟩ j =
      vcat (repeatMeas n (recRepeatCount ℓ (h + 1)) ℓ T) (recMeas n ℓ T h) r j := by
  have hL : recMeas n ℓ T (h + 1) ⟨r.1, by omega⟩ j =
      repeatMeas n (recRepeatCount ℓ (h + 1 - r.1)) ℓ T 0 j := rfl
  rw [hL, vcat_apply]
  split_ifs with hr
  · simp [show r.1 = 0 by omega]
  · simp [recMeas_apply, show h + 1 - r.1 = h - (r.1 - 1) by omega]

/-- **Lemma 2**: For $s = \ell \ge 1$ and $\eta_\ell \le \ell$, the recursive
measurement matrix $\mathbf{M}[h]^\infty = \text{recMeas } n \ell T h$ produces the quantized
outcome $\text{pairedGrayDigit } (\ell + 1) \lfloor i / (\ell + 1)^{h - r} \rfloor$ in row $r$ on
every fixed-length burst $\mathbf{b}^i$ ($i + \ell \le n$). -/
theorem measOutcome_recMeas {n ℓ h : ℕ} (T : Thresholds ℓ n)
    (hℓ : 0 < ℓ) (hη : T.η ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ ≤ ℓ)
    (r : Fin h) {i : ℕ} (hi : i + ℓ ≤ n) :
    measOutcome T (recMeas n ℓ T h) (fixedBurstVec n ℓ i) r =
      pairedGrayDigit (ℓ + 1) (i / (ℓ + 1) ^ (h - r.1)) := by
  have hm : 0 < h - r.1 := by omega
  have hrow := measOutcome_repeatMeas T (recRepeatCount_pos hℓ hm) hℓ hℓ hη hi
  rwa [recRepeatCount_mul_add_one hℓ (h - r.1)] at hrow

/-- Matrix-form statement of Lemma 2: the outcome matrix of `recMeas n ℓ T h` equals
$(\mathbf{P}_{\ell + 1, h} \otimes \mathbf{1}^{\ell + 1})^\infty$. -/
theorem outcomeMatrix_recMeas {n ℓ h : ℕ} (T : Thresholds ℓ n)
    (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n) (hη : T.η ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ ≤ ℓ)
    (r : Fin h) (i : Fin (n - ℓ + 1)) :
    outcomeMatrix n ℓ T (recMeas n ℓ T h) r i =
      periodicCols (n - ℓ + 1) (kronOnes (ℓ + 1) (pairedGrayCode (ℓ + 1) h)) r i := by
  have hi : i.1 + ℓ ≤ n := by omega
  rw [outcomeMatrix_apply, measOutcome_recMeas T hℓ hη r hi]
  have hL : 0 < ℓ + 1 := Nat.succ_pos ℓ; have hW : 0 < 2 * (ℓ + 1) ^ h * (ℓ + 1) := by positivity
  simp only [periodicCols_apply_of_pos _ _ hW, kronOnes_apply_of_pos _ _ hL, pairedGrayCode_apply]
  set b := (ℓ + 1) ^ (h - r.1); have hb : 0 < b := Nat.pow_pos hL
  have hpow_mul : (ℓ + 1) * (ℓ + 1) ^ (h - 1 - r.1) = b := by
    dsimp [b]; rw [← pow_succ']; congr 1; omega
  set W := 2 * (ℓ + 1) ^ h * (ℓ + 1)
  have hdiv_combine : ((i.1 % W) / (ℓ + 1)) / (ℓ + 1) ^ (h - 1 - r.1) = (i.1 % W) / b := by
    rw [Nat.div_div_eq_div_mul, hpow_mul]
  have hW_split : W = b * (2 * (ℓ + 1) * (ℓ + 1) ^ r.1) := by
    calc
      W = 2 * (ℓ + 1) ^ ((h - r.1) + r.1) * (ℓ + 1) := by
        dsimp [W]; rw [show (h - r.1) + r.1 = h by omega]
      _ = b * (2 * (ℓ + 1) * (ℓ + 1) ^ r.1) := by dsimp [b]; rw [pow_add]; ring
  rw [hdiv_combine, hW_split, pairedGrayDigit_div_mod_mul (ℓ + 1) b ((ℓ + 1) ^ r.1) i.1 hb]

/-! ### Exact Fixed-Length Burst Scheme for the Saturation SQGT Model -/

/-- Bottom row $\mathbf{0}^\ell (\mathbf{1}^{\ell + 1}\mathbf{0}^{\ell + 1})^\infty$ of the
saturation exact measurement matrix, truncated to $n$ columns. -/
def satBottomRow (n ℓ : ℕ) : Fin 1 → Fin n → ℕ :=
  fun _ j ↦ if j.1 < ℓ then 0 else if (j.1 - ℓ) % (2 * (ℓ + 1)) < ℓ + 1 then 1 else 0

@[simp]
theorem satBottomRow_apply (n ℓ : ℕ) (r : Fin 1) (j : Fin n) :
    satBottomRow n ℓ r j =
      if j.1 < ℓ then 0 else if (j.1 - ℓ) % (2 * (ℓ + 1)) < ℓ + 1 then 1 else 0 := by
  rfl

theorem isBinaryMatrix_satBottomRow (n ℓ : ℕ) : IsBinaryMatrix (satBottomRow n ℓ) := by
  intro r j; simp only [satBottomRow_apply]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]

private theorem satBottomRow_periodic_eq (n ℓ : ℕ) (r : Fin 1) (j : Fin n) :
    satBottomRow n ℓ r j =
      if (j.1 + ℓ + 2) % (2 * (ℓ + 1)) < ℓ + 1 then 1 else 0 := by
  simp only [satBottomRow_apply]
  by_cases hj : j.1 < ℓ
  · simp [hj, Nat.mod_eq_of_lt (show j.1 + ℓ + 2 < 2 * (ℓ + 1) by omega),
      show ¬ (j.1 + ℓ + 2 < ℓ + 1) by omega]
  · simp [hj, show j.1 + ℓ + 2 = (j.1 - ℓ) + 2 * (ℓ + 1) by omega, Nat.add_mod_right]

/-- The raw dot product of `satBottomRow n ℓ 0` with $\mathbf{b}^i$ ($i + \ell \le n$) equals
$\text{pairedGrayDigit } (\ell + 1) i$. -/
theorem measDot_satBottomRow {n ℓ i : ℕ} (hi : i + ℓ ≤ n) :
    measDot (satBottomRow n ℓ 0) (fixedBurstVec n ℓ i) = pairedGrayDigit (ℓ + 1) i := by
  rw [measDot_fixedBurstVec hi]
  set M := 2 * (ℓ + 1); have hM : 0 < M := by positivity
  set rem := i % M; have hrem : rem < M := Nat.mod_lt i hM
  rw [show (∑ k : Fin ℓ, satBottomRow n ℓ 0 ⟨i + k.1, by omega⟩) =
      ∑ k : Fin ℓ, if ℓ - rem ≤ k.1 ∧ k.1 < 2 * ℓ + 1 - rem then 1 else 0 by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [satBottomRow_periodic_eq]; have hk := k.2
    rw [show (i + k.1 + ℓ + 2) % M = (rem + k.1 + ℓ + 2) % M by
      rw [show i + k.1 + ℓ + 2 = i + (k.1 + ℓ + 2) by ring,
        show rem + k.1 + ℓ + 2 = rem + (k.1 + ℓ + 2) by ring]
      exact (Nat.mod_add_mod i M (k.1 + ℓ + 2)).symm]
    by_cases h1 : rem + k.1 < ℓ
    · rw [Nat.mod_eq_of_lt (show rem + k.1 + ℓ + 2 < M by dsimp [M]; omega)]; split_ifs <;> omega
    · rw [show rem + k.1 + ℓ + 2 = (rem + k.1 - ℓ) + M by dsimp [M]; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show rem + k.1 - ℓ < M by dsimp [M]; omega)]
      split_ifs <;> omega, sum_fin_ite_Ico]
  rw [pairedGrayDigit_def]
  change min (2 * ℓ + 1 - rem) ℓ - min (ℓ - rem) (min (2 * ℓ + 1 - rem) ℓ) =
    if rem < ℓ + 1 then rem else M - 1 - rem
  split_ifs <;> omega

/-- Under the saturation SQGT model $\underline{\eta} = (1, \dots, \ell)$, the measurement row
`satBottomRow n ℓ` produces the quantized outcome $\text{pairedGrayDigit } (\ell + 1) i$ on
$\mathbf{b}^i$ ($i + \ell \le n$). -/
theorem measOutcome_satBottomRow {n ℓ : ℕ} (hℓn : ℓ ≤ n) {i : ℕ} (hi : i + ℓ ≤ n) :
    measOutcome (saturationThresholds ℓ n hℓn) (satBottomRow n ℓ) (fixedBurstVec n ℓ i) 0 =
      pairedGrayDigit (ℓ + 1) i := by
  simp only [measOutcome_apply, measApply_apply, measDot_satBottomRow hi, quantize_saturation]
  have hlt : pairedGrayDigit (ℓ + 1) i < ℓ + 1 := pairedGrayDigit_lt (Nat.succ_pos ℓ) i; omega

/-- Saturation exact measurement matrix of size $h \times n$ for $B(n, \ell, (1, \dots, \ell))$. -/
def satExactMatrix (n ℓ : ℕ) (hℓn : ℓ ≤ n) (h : ℕ) : Fin h → Fin n → ℕ :=
  fun r ↦
    if hr : r.1 < h - 1 then recMeas n ℓ (saturationThresholds ℓ n hℓn) (h - 1) ⟨r.1, hr⟩
    else satBottomRow n ℓ 0

theorem satExactMatrix_succ_eq_vcat (n ℓ : ℕ) (hℓn : ℓ ≤ n) (m : ℕ) :
    satExactMatrix n ℓ hℓn (m + 1) =
      vcat (recMeas n ℓ (saturationThresholds ℓ n hℓn) m) (satBottomRow n ℓ) := by
  ext r j; simp only [satExactMatrix, vcat_apply, Nat.add_sub_cancel]
  split_ifs with hr
  · rfl
  · rw [show (⟨r.1 - m, by omega⟩ : Fin 1) = 0 from Fin.ext (by omega)]

theorem isBinaryMatrix_satExactMatrix (n ℓ : ℕ) (hℓn : ℓ ≤ n) (h : ℕ) :
    IsBinaryMatrix (satExactMatrix n ℓ hℓn h) := by
  intro r j; unfold satExactMatrix
  split_ifs with hr
  · exact isBinaryMatrix_recMeas n ℓ (saturationThresholds ℓ n hℓn) (h - 1) ⟨r.1, hr⟩ j
  · exact isBinaryMatrix_satBottomRow n ℓ 0 j

/-- On any valid burst $\mathbf{b}^i$ ($i + \ell \le n$), row $r$ of `satExactMatrix n ℓ hℓn h`
produces $\text{pairedGrayDigit } (\ell + 1) \lfloor i / (\ell + 1)^{h - 1 - r} \rfloor$. -/
theorem measOutcome_satExactMatrix {n ℓ h : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n)
    (r : Fin h) {i : ℕ} (hi : i + ℓ ≤ n) :
    measOutcome (saturationThresholds ℓ n hℓn) (satExactMatrix n ℓ hℓn h)
      (fixedBurstVec n ℓ i) r =
      pairedGrayDigit (ℓ + 1) (i / (ℓ + 1) ^ (h - 1 - r.1)) := by
  have hη : (saturationThresholds ℓ n hℓn).η ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ ≤ ℓ := by
    simp [Nat.sub_add_cancel hℓ]
  by_cases hr : r.1 < h - 1
  · change (saturationThresholds ℓ n hℓn).quantize
      (measDot (satExactMatrix n ℓ hℓn h r) (fixedBurstVec n ℓ i)) = _
    rw [show satExactMatrix n ℓ hℓn h r =
        recMeas n ℓ (saturationThresholds ℓ n hℓn) (h - 1) ⟨r.1, hr⟩ by
      ext j; simp [satExactMatrix, hr]]
    exact measOutcome_recMeas (saturationThresholds ℓ n hℓn) hℓ hη ⟨r.1, hr⟩ hi
  · change (saturationThresholds ℓ n hℓn).quantize
      (measDot (satExactMatrix n ℓ hℓn h r) (fixedBurstVec n ℓ i)) = _
    rw [show satExactMatrix n ℓ hℓn h r = satBottomRow n ℓ 0 by ext j; simp [satExactMatrix, hr],
      show h - 1 - r.1 = 0 by omega, pow_zero, Nat.div_one]
    exact measOutcome_satBottomRow hℓn hi

/-- For $n - \ell + 1 \le (\ell + 1)^h$, the outcome matrix of `satExactMatrix n ℓ hℓn h` coincides
with the first $n - \ell + 1$ columns of the $(\ell + 1)$-ary Gray code
$\mathbf{G}_{\ell + 1, h}$. -/
theorem outcomeMatrix_satExactMatrix_eq_grayCode {n ℓ h : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n)
    (hh : n - ℓ + 1 ≤ (ℓ + 1) ^ h) (r : Fin h) (i : Fin (n - ℓ + 1)) :
    outcomeMatrix n ℓ (saturationThresholds ℓ n hℓn) (satExactMatrix n ℓ hℓn h) r i =
      grayCode (ℓ + 1) h r ⟨i.1, Nat.lt_of_lt_of_le i.2 hh⟩ := by
  rw [outcomeMatrix_apply, measOutcome_satExactMatrix hℓ hℓn r (by omega), grayCode_apply]

/-- For $0 < \ell \le n$ and any height $h$ with $n - \ell + 1 \le (\ell + 1)^h$,
`satExactMatrix n ℓ hℓn h` solves $B(n, \ell, (1, \dots, \ell))$. -/
theorem solvesFixedBurst_satExactMatrix_of_le_pow {n ℓ h : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n)
    (hh : n - ℓ + 1 ≤ (ℓ + 1) ^ h) :
    SolvesFixedBurst n ℓ (saturationThresholds ℓ n hℓn) (satExactMatrix n ℓ hℓn h) := by
  refine ⟨isBinaryMatrix_satExactMatrix n ℓ hℓn h, fun i j hi hj hij hEq ↦ ?_⟩
  have hcol : (fun r ↦ grayCode (ℓ + 1) h r ⟨i, by omega⟩) =
      (fun r ↦ grayCode (ℓ + 1) h r ⟨j, by omega⟩) := by
    funext r; have hr := congrFun hEq r
    rw [measOutcome_satExactMatrix hℓ hℓn r hi, measOutcome_satExactMatrix hℓ hℓn r hj] at hr
    simpa [grayCode_apply] using hr
  exact hij (congrArg Fin.val ((isGrayCode_grayCode (ℓ + 1) h).2.2 hcol))

/-- **Saturation Exact Theorem** (`sec_results.tex`, lines 97–104): For the saturation SQGT model
with $\ell$ thresholds $\underline{\eta} = (1, \dots, \ell)$ and $0 < \ell \le n$, the stacked
matrix `satExactMatrix n ℓ hℓn (Nat.clog (ℓ + 1) (n - ℓ + 1))` solves $B(n, \ell, \underline{\eta})$
using $\lceil \log_{\ell + 1}(n - \ell + 1) \rceil$ measurements. -/
theorem solvesFixedBurst_saturation_eq_length {n ℓ : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n) :
    SolvesFixedBurst n ℓ (saturationThresholds ℓ n hℓn)
      (satExactMatrix n ℓ hℓn (Nat.clog (ℓ + 1) (n - ℓ + 1))) :=
  solvesFixedBurst_satExactMatrix_of_le_pow hℓ hℓn
    (Nat.le_pow_clog (by omega : 1 < ℓ + 1) (n - ℓ + 1))

theorem minMeasFixed_saturation_eq_length_le {n ℓ : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n) :
    minMeasFixed n ℓ (saturationThresholds ℓ n hℓn) ≤ Nat.clog (ℓ + 1) (n - ℓ + 1) :=
  minMeasFixed_le_of_solves (solvesFixedBurst_saturation_eq_length hℓ hℓn)

/-! ### Modified Recursive Sketch Matrix $\mathbf{M}'[i]$ and General Sketch Matrix $\mathbf{K}$ -/

/-- Half-width sequence $H_i = \frac{w(\mathbf{M}'[i])}{2}$ of the modified recursive sketch
matrix $\mathbf{M}'[i]$: $H_0 = \ell + 1$ and
$H_{i + 1} = (s + 1) H_i - s ((H_i - 1) \bmod \ell)$. -/
@[expose] def sketchHalfWidth (s ℓ : ℕ) : ℕ → ℕ
  | 0 => ℓ + 1
  | i + 1 =>
    let H := sketchHalfWidth s ℓ i
    (s + 1) * H - s * ((H - 1) % ℓ)

@[simp] theorem sketchHalfWidth_zero (s ℓ : ℕ) : sketchHalfWidth s ℓ 0 = ℓ + 1 := rfl
theorem sketchHalfWidth_succ (s ℓ i : ℕ) :
    sketchHalfWidth s ℓ (i + 1) =
      (s + 1) * sketchHalfWidth s ℓ i - s * ((sketchHalfWidth s ℓ i - 1) % ℓ) := rfl
@[simp] theorem sketchHalfWidth_one (s ℓ : ℕ) (_hℓ : 0 < ℓ) :
    sketchHalfWidth s ℓ 1 = (s + 1) * (ℓ + 1) := by simp [sketchHalfWidth, Nat.mod_self]

/-- For $s \ge 1$ and $\ell \ge 1$, the half-width $H_i$ satisfies
$H_i = (s + 1)^i \ell + \delta_i$ for some integer $\delta_i \ge 1$. -/
theorem sketchHalfWidth_decomp {s ℓ : ℕ} (hs : 0 < s) (_hℓ : 0 < ℓ) (i : ℕ) :
    ∃ δ ≥ 1, sketchHalfWidth s ℓ i = (s + 1) ^ i * ℓ + δ := by
  induction i with
  | zero => exact ⟨1, le_rfl, by simp⟩
  | succ i ih =>
    rcases ih with ⟨δ, hδ, hH⟩; set H := sketchHalfWidth s ℓ i; set r := (H - 1) % ℓ
    have hH_sub : H - 1 = ℓ * (s + 1) ^ i + (δ - 1) := by
      have : (s + 1) ^ i * ℓ = ℓ * (s + 1) ^ i := Nat.mul_comm _ _; omega
    have hr_le : r ≤ δ - 1 := by
      have hr_eq : r = (δ - 1) % ℓ := by dsimp [r]; rw [hH_sub, Nat.mul_add_mod]
      exact hr_eq ▸ Nat.mod_le (δ - 1) ℓ
    have hsr : s * r ≤ s * (δ - 1) := Nat.mul_le_mul_left s hr_le
    have hsd : s * (δ - 1) + s = s * δ := by
      calc
        s * (δ - 1) + s = s * (δ - 1 + 1) := by ring
        _ = s * δ := by rw [Nat.sub_add_cancel hδ]
    have h1d : (s + 1) * δ = s * δ + δ := by ring
    refine ⟨(s + 1) * δ - s * r, by omega, ?_⟩; rw [sketchHalfWidth_succ]
    change (s + 1) * H - s * r = (s + 1) ^ (i + 1) * ℓ + ((s + 1) * δ - s * r)
    rw [hH, show (s + 1) * ((s + 1) ^ i * ℓ + δ) = (s + 1) ^ (i + 1) * ℓ + (s + 1) * δ by
      rw [pow_succ']; ring]; omega

theorem pow_mul_lt_sketchHalfWidth {s ℓ : ℕ} (hs : 0 < s) (hℓ : 0 < ℓ) (i : ℕ) :
    (s + 1) ^ i * ℓ < sketchHalfWidth s ℓ i := by
  rcases sketchHalfWidth_decomp hs hℓ i with ⟨δ, hδ, hH⟩; omega

theorem sketchHalfWidth_ge_one {s ℓ : ℕ} (hs : 0 < s) (hℓ : 0 < ℓ) {i : ℕ} (hi : 1 ≤ i) :
    (s + 1) * (ℓ + 1) ≤ sketchHalfWidth s ℓ i := by
  rcases i with _ | m
  · omega
  · induction m with
    | zero => rw [sketchHalfWidth_one s ℓ hℓ]
    | succ m ih =>
      have hm1 := ih (Nat.succ_pos m); rw [sketchHalfWidth_succ]
      set H := sketchHalfWidth s ℓ (m + 1); have hr : (H - 1) % ℓ < ℓ := Nat.mod_lt _ hℓ
      have : 1 * (ℓ + 1) ≤ (s + 1) * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) (by omega)
      have : s * ((H - 1) % ℓ) ≤ s * H := Nat.mul_le_mul_left s (by omega)
      have : (s + 1) * H = s * H + H := by ring
      omega

theorem sketchRem_lt {s ℓ : ℕ} (hℓ : 0 < ℓ) (i : ℕ) :
    (sketchHalfWidth s ℓ i - 1) % ℓ < ℓ := Nat.mod_lt _ hℓ

theorem sketchQuot_pos {s ℓ : ℕ} (hs : 0 < s) (hℓ : 0 < ℓ) (i : ℕ) :
    0 < (sketchHalfWidth s ℓ i - 1) / ℓ := by
  have hlt := pow_mul_lt_sketchHalfWidth hs hℓ i
  have : 1 * ℓ ≤ (s + 1) ^ i * ℓ :=
    Nat.mul_le_mul_right ℓ (Nat.one_le_pow i (s + 1) (by omega))
  exact Nat.div_pos (by omega) hℓ

theorem sketchQuot_mul_add_one {s ℓ : ℕ} (hs : 0 < s) (hℓ : 0 < ℓ) (i : ℕ) :
    ((sketchHalfWidth s ℓ i - 1) / ℓ) * ℓ + 1 =
      sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ := by
  set H := sketchHalfWidth s ℓ i; have := pow_mul_lt_sketchHalfWidth hs hℓ i
  have := Nat.div_add_mod (H - 1) ℓ; have := Nat.mod_le (H - 1) ℓ
  have : ((H - 1) / ℓ) * ℓ = ℓ * ((H - 1) / ℓ) := Nat.mul_comm _ _
  omega

theorem sketchHalfWidth_pos (s ℓ i : ℕ) : 0 < sketchHalfWidth s ℓ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sketchHalfWidth_succ]; set H := sketchHalfWidth s ℓ i
    have hr : (H - 1) % ℓ < H := lt_of_le_of_lt (Nat.mod_le _ ℓ) (Nat.sub_lt ih Nat.one_pos)
    have : s * ((H - 1) % ℓ) ≤ s * H := Nat.mul_le_mul_left s (by omega)
    have : (s + 1) * H = s * H + H := by ring
    omega

theorem sketchHalfWidth_succ_eq (s ℓ i : ℕ) :
    sketchHalfWidth s ℓ (i + 1) =
      sketchHalfWidth s ℓ i +
        s * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) := by
  rw [sketchHalfWidth_succ]; set H := sketchHalfWidth s ℓ i; set r := (H - 1) % ℓ
  have hr : r ≤ H := (Nat.mod_le (H - 1) ℓ).trans (Nat.sub_le H 1)
  have : (s + 1) * H = H + s * H := by ring
  have : s * (H - r) + s * r = s * H := by rw [← Nat.mul_add, Nat.sub_add_cancel hr]
  omega

/-- Column index map for the lower $i$ rows of $\mathbf{M}'[i + 1]$ in terms of $\mathbf{M}'[i]$. -/
@[expose] def stepBottomIdxVal (s ℓ i j : ℕ) : ℕ :=
  let H := sketchHalfWidth s ℓ i; let r_rem := (H - 1) % ℓ; let L := H - r_rem
  if j < 2 * H - r_rem then j
  else if j < r_rem + 2 * s * L then r_rem + (j - r_rem) % (2 * L)
  else j - 2 * s * L

theorem stepBottomIdxVal_lt {s ℓ i j : ℕ} (hj : j < 2 * sketchHalfWidth s ℓ (i + 1)) :
    stepBottomIdxVal s ℓ i j < 2 * sketchHalfWidth s ℓ i := by
  unfold stepBottomIdxVal; dsimp
  set H := sketchHalfWidth s ℓ i; set r_rem := (H - 1) % ℓ; set L := H - r_rem
  have hr : r_rem < H :=
    lt_of_le_of_lt (Nat.mod_le _ ℓ) (Nat.sub_lt (sketchHalfWidth_pos s ℓ i) Nat.one_pos)
  have hEq : sketchHalfWidth s ℓ (i + 1) = H + s * L := sketchHalfWidth_succ_eq s ℓ i
  have h2s : 2 * s * L = 2 * (s * L) := by ring
  split_ifs with h1 h2
  · omega
  · have : (j - r_rem) % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
    omega
  · omega

/-- Top row $\left[\mathbf{0}^{\alpha \bmod \ell}, \mathbf{m}(\lfloor \alpha / \ell \rfloor),
\mathbf{0}^{\alpha \bmod \ell}\right]$ of $\mathbf{M}'[i + 1]$, where $\alpha = H_i - 1$. -/
@[expose] def sketchTopRow (s ℓ : ℕ) {n : ℕ} (T : Thresholds s n) (i : ℕ) :
    Fin 1 → Fin (2 * sketchHalfWidth s ℓ (i + 1)) → ℕ :=
  fun r j ↦
    let H := sketchHalfWidth s ℓ i; let r_rem := (H - 1) % ℓ; let q := (H - 1) / ℓ
    if j.1 < r_rem then 0
    else if hlt : j.1 - r_rem < 2 * (s + 1) * (q * ℓ + 1) then
      repeatMeasPeriod q ℓ T r ⟨j.1 - r_rem, hlt⟩
    else 0

theorem sketchTopRow_apply (s ℓ : ℕ) {n : ℕ} (T : Thresholds s n) (i : ℕ)
    (r : Fin 1) (j : Fin (2 * sketchHalfWidth s ℓ (i + 1))) :
    sketchTopRow s ℓ T i r j =
      if j.1 < (sketchHalfWidth s ℓ i - 1) % ℓ then 0
      else if hlt : j.1 - (sketchHalfWidth s ℓ i - 1) % ℓ <
          2 * (s + 1) * (((sketchHalfWidth s ℓ i - 1) / ℓ) * ℓ + 1) then
        repeatMeasPeriod ((sketchHalfWidth s ℓ i - 1) / ℓ) ℓ T r
          ⟨j.1 - (sketchHalfWidth s ℓ i - 1) % ℓ, hlt⟩
      else 0 := rfl

/-- Column transformation $\left[\mathbf{M}'_r[i], (\mathbf{M}'_{lr}[i])^{s - 1},
\mathbf{M}'_l[i]\right]$ forming the lower $i$ rows of $\mathbf{M}'[i + 1]$ from
$\mathbf{M}'[i]$. -/
@[expose] def stepBottomCols (s ℓ i : ℕ) (M : Fin i → Fin (2 * sketchHalfWidth s ℓ i) → ℕ) :
    Fin i → Fin (2 * sketchHalfWidth s ℓ (i + 1)) → ℕ :=
  fun r j ↦ M r ⟨stepBottomIdxVal s ℓ i j.1, stepBottomIdxVal_lt j.2⟩

@[simp]
theorem stepBottomCols_apply (s ℓ i : ℕ) (M : Fin i → Fin (2 * sketchHalfWidth s ℓ i) → ℕ)
    (r : Fin i) (j : Fin (2 * sketchHalfWidth s ℓ (i + 1))) :
    stepBottomCols s ℓ i M r j = M r ⟨stepBottomIdxVal s ℓ i j.1, stepBottomIdxVal_lt j.2⟩ := rfl

/-- Modified recursive sketch matrix $\mathbf{M}'[i]$ of size $i \times (2 H_i)$. -/
@[expose] def recSketchMod (s ℓ : ℕ) {n : ℕ} (T : Thresholds s n) :
    (i : ℕ) → Fin i → Fin (2 * sketchHalfWidth s ℓ i) → ℕ
  | 0 => fun r ↦ Fin.elim0 r
  | i + 1 =>
    fun r j ↦
      if hr : r.1 = 0 then sketchTopRow s ℓ T i 0 j
      else stepBottomCols s ℓ i (recSketchMod s ℓ T i) ⟨r.1 - 1, by omega⟩ j

@[simp]
theorem recSketchMod_succ_zero (s ℓ : ℕ) {n : ℕ} (T : Thresholds s n) (i : ℕ)
    (j : Fin (2 * sketchHalfWidth s ℓ (i + 1))) :
    recSketchMod s ℓ T (i + 1) 0 j = sketchTopRow s ℓ T i 0 j := rfl

@[simp]
theorem recSketchMod_succ_succ (s ℓ : ℕ) {n : ℕ} (T : Thresholds s n) (i : ℕ)
    (r : Fin i) (j : Fin (2 * sketchHalfWidth s ℓ (i + 1))) :
    recSketchMod s ℓ T (i + 1) ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ j =
      stepBottomCols s ℓ i (recSketchMod s ℓ T i) r j := rfl

theorem isBinaryMatrix_sketchTopRow (s ℓ : ℕ) {n : ℕ} (T : Thresholds s n) (i : ℕ) :
    IsBinaryMatrix (sketchTopRow s ℓ T i) := by
  intro r j; unfold sketchTopRow; dsimp
  split_ifs with h1 h2
  · exact Or.inl rfl
  · exact isBinaryMatrix_repeatMeasPeriod _ ℓ T r ⟨j.1 - _, h2⟩
  · exact Or.inl rfl

theorem isBinaryMatrix_recSketchMod (s ℓ : ℕ) {n : ℕ} (T : Thresholds s n) (i : ℕ) :
    IsBinaryMatrix (recSketchMod s ℓ T i) := by
  induction i with
  | zero => intro r; exact Fin.elim0 r
  | succ i ih =>
    intro r j; unfold recSketchMod
    split_ifs with hr
    · exact isBinaryMatrix_sketchTopRow s ℓ T i 0 j
    · exact ih _ _

/-- The General Sketch measurement matrix $\mathbf{K}$ of size $h \times n$, obtained by truncating
$\mathbf{M}'[h]$ to $n$ columns. -/
@[expose] def generalSketchMatrix (n ℓ : ℕ) {s : ℕ} (T : Thresholds s n) (h : ℕ) :
    Fin h → Fin n → ℕ :=
  periodicCols n (recSketchMod s ℓ T h)

@[simp]
theorem generalSketchMatrix_apply (n ℓ : ℕ) {s : ℕ} (T : Thresholds s n) (h : ℕ)
    (r : Fin h) (j : Fin n) :
    generalSketchMatrix n ℓ T h r j = periodicCols n (recSketchMod s ℓ T h) r j := rfl

theorem isBinaryMatrix_generalSketchMatrix (n ℓ : ℕ) {s : ℕ} (T : Thresholds s n) (h : ℕ) :
    IsBinaryMatrix (generalSketchMatrix n ℓ T h) :=
  (isBinaryMatrix_recSketchMod s ℓ T h).periodicCols n

theorem stepBottomIdxVal_copy {s ℓ i m w : ℕ} (hm : m ≤ s)
    (hw : w < 2 * sketchHalfWidth s ℓ i)
    (hleft : m = 0 ∨ (sketchHalfWidth s ℓ i - 1) % ℓ ≤ w)
    (hright : m = s ∨ w < 2 * sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) :
    stepBottomIdxVal s ℓ i
      (2 * m * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) + w) = w := by
  unfold stepBottomIdxVal; dsimp
  set H := sketchHalfWidth s ℓ i; set r_rem := (H - 1) % ℓ; set L := H - r_rem
  have hr : r_rem < H :=
    lt_of_le_of_lt (Nat.mod_le _ ℓ) (Nat.sub_lt (sketchHalfWidth_pos s ℓ i) Nat.one_pos)
  have h2H : 2 * H - r_rem = r_rem + 2 * L := by dsimp [L]; omega
  split_ifs with h1 h2
  · have hm0 : m = 0 := by
      by_contra hne; have := Nat.mul_le_mul_right L (show 2 * 1 ≤ 2 * m by omega)
      have := hleft.resolve_left hne; omega
    subst hm0; omega
  · have hm0 : m ≠ 0 := by rintro rfl; rcases hright with rfl | hlt <;> omega
    have hge := hleft.resolve_left hm0; have hms : m ≠ s := by rintro rfl; omega
    have hlt := hright.resolve_left hms
    have hmod : (2 * m * L + w - r_rem) % (2 * L) = w - r_rem := by
      rw [show 2 * m * L + w - r_rem = 2 * L * m + (w - r_rem) by
        have : 2 * m * L = 2 * L * m := by ring
        omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hms : m = s := by
      by_contra hne; have := hright.resolve_left hne
      have : 2 * (m + 1) * L ≤ 2 * s * L := Nat.mul_le_mul_right L (by omega)
      have : 2 * (m + 1) * L = 2 * m * L + 2 * L := by ring
      omega
    subst hms; omega

theorem recSketchMod_top_left_zero {s ℓ n : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) :
    ∀ (i : ℕ) (r : Fin i), r.1 + 1 < i →
      ∀ (x : ℕ) (hx : x < 2 * sketchHalfWidth s ℓ i), x < 2 * ℓ →
        recSketchMod s ℓ T i r ⟨x, hx⟩ = 0
  | 0, r => Fin.elim0 r
  | i + 1, r => by
    intro hr x hx hx2
    have hH_ge := sketchHalfWidth_ge_one hs hℓ (by omega : 1 ≤ i)
    have h1_le : 2 * (ℓ + 1) ≤ (s + 1) * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) (by omega)
    set H := sketchHalfWidth s ℓ i; set r_rem := (H - 1) % ℓ
    have hr_lt : r_rem < ℓ := Nat.mod_lt _ hℓ; unfold recSketchMod
    split_ifs with hr0
    · unfold sketchTopRow; dsimp
      split_ifs with h1 h2
      · rfl
      · set q := (H - 1) / ℓ
        have hqL : q * ℓ + 1 = H - r_rem := sketchQuot_mul_add_one hs hℓ i
        have hlt_L : x - r_rem < q * ℓ + 1 := by omega
        have hlt_qℓ : x - r_rem < q * ℓ := by omega
        have h0_lt : 0 < 2 * (s + 1) := by positivity
        rw [show (⟨x - r_rem, h2⟩ : Fin (2 * (s + 1) * (q * ℓ + 1))) =
          ⟨0 * (q * ℓ + 1) + (x - r_rem), lt_period_of_block h0_lt hlt_L⟩ by ext; simp,
          repeatMeasPeriod_block_apply T hℓ h0_lt hlt_L]
        simp only [hlt_qℓ, ↓reduceIte, repeatBlockBase_zero, rightOnesBlock_apply]
        have := Nat.mod_lt (x - r_rem) hℓ; split_ifs <;> omega
      · rfl
    · unfold stepBottomCols; have hj1 : x < 2 * H - r_rem := by omega
      have hval : stepBottomIdxVal s ℓ i x = x := by
        simpa using stepBottomIdxVal_copy (s := s) (ℓ := ℓ) (i := i) (m := 0) (w := x)
          (Nat.zero_le s) (by omega) (Or.inl rfl) (Or.inr hj1)
      rw [show (⟨stepBottomIdxVal s ℓ i x, stepBottomIdxVal_lt hx⟩ : Fin (2 * H)) =
        ⟨x, by omega⟩ by ext; exact hval]
      exact recSketchMod_top_left_zero T hs hℓ i ⟨r.1 - 1, by omega⟩
        (by dsimp; omega) x (by omega) hx2

theorem recSketchMod_bot_left_zero {s ℓ n : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ) :
    ∀ (i : ℕ) (hi : 0 < i) (x : ℕ) (hx : x < 2 * sketchHalfWidth s ℓ i),
      x < 2 * ℓ + 1 - T.η ⟨0, hs⟩ →
        recSketchMod s ℓ T i ⟨i - 1, Nat.sub_lt hi Nat.one_pos⟩ ⟨x, hx⟩ = 0
  | 0, hi => by omega
  | 1, _ => by
    intro x hx hlt
    have hη0_le : T.η ⟨0, hs⟩ ≤ ℓ := (T.monotone (by change (0 : ℕ) ≤ s - 1; omega)).trans hη
    have hη0_pos : 0 < T.η ⟨0, hs⟩ := T.pos ⟨0, hs⟩
    change sketchTopRow s ℓ T 0 0 ⟨x, hx⟩ = 0; unfold sketchTopRow; dsimp
    have hr0 : ℓ % ℓ = 0 := Nat.mod_self ℓ; have hq0 : ℓ / ℓ = 1 := Nat.div_self hℓ
    split_ifs with h1 h2
    · rfl
    · have h2' : x < 2 * (s + 1) * (1 * ℓ + 1) := by simpa [hr0, hq0] using h2
      rw [show repeatMeasPeriod (ℓ / ℓ) ℓ T 0 ⟨x - ℓ % ℓ, h2⟩ = repeatMeasPeriod 1 ℓ T 0 ⟨x, h2'⟩ by
        simp only [repeatMeasPeriod_apply, hr0, hq0, Nat.sub_zero]]
      by_cases hx1 : x < ℓ + 1
      · have h0_lt : 0 < 2 * (s + 1) := by positivity
        rw [show (⟨x, h2'⟩ : Fin (2 * (s + 1) * (1 * ℓ + 1))) =
          ⟨0 * (1 * ℓ + 1) + x, lt_period_of_block h0_lt (by omega)⟩ by ext; simp,
          repeatMeasPeriod_block_apply T hℓ h0_lt (by omega)]
        have := Nat.mod_lt x hℓ
        split_ifs <;> simp only [repeatBlockBase_zero, rightOnesBlock_apply, repeatBlockSep_def] <;>
          split_ifs <;> omega
      · have h1_lt : 1 < 2 * (s + 1) := by omega
        set t := x - (ℓ + 1); have ht_lt : t < 1 * ℓ := by omega
        rw [show (⟨x, h2'⟩ : Fin (2 * (s + 1) * (1 * ℓ + 1))) =
          ⟨1 * (1 * ℓ + 1) + t, lt_period_of_block h1_lt (by omega)⟩ by ext; dsimp [t]; omega,
          repeatMeasPeriod_block_apply T hℓ h1_lt (by omega)]
        simp only [ht_lt, ↓reduceIte, repeatBlockBase_low ℓ T le_rfl hs, Nat.sub_self,
          rightOnesBlock_apply, Nat.mod_eq_of_lt (show t < ℓ by omega)]
        split_ifs <;> omega
    · rfl
  | i + 2, _ => by
    intro x hx hlt
    have hH_ge := sketchHalfWidth_ge_one hs hℓ (Nat.succ_pos i)
    have h1_le : 2 * (ℓ + 1) ≤ (s + 1) * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) (by omega)
    set H := sketchHalfWidth s ℓ (i + 1); set r_rem := (H - 1) % ℓ
    have hr_lt : r_rem < ℓ := Nat.mod_lt _ hℓ; have hj1 : x < 2 * H - r_rem := by omega
    change stepBottomCols s ℓ (i + 1) (recSketchMod s ℓ T (i + 1)) ⟨i, by omega⟩ ⟨x, hx⟩ = 0
    unfold stepBottomCols
    have hval : stepBottomIdxVal s ℓ (i + 1) x = x := by
      simpa using stepBottomIdxVal_copy (s := s) (ℓ := ℓ) (i := i + 1) (m := 0) (w := x)
        (Nat.zero_le s) (by omega) (Or.inl rfl) (Or.inr hj1)
    rw [show (⟨stepBottomIdxVal s ℓ (i + 1) x, stepBottomIdxVal_lt hx⟩ : Fin (2 * H)) =
      ⟨x, by omega⟩ by ext; exact hval]
    exact recSketchMod_bot_left_zero T hs hℓ hη (i + 1) (Nat.succ_pos i) x (by omega) hlt

theorem recSketchMod_one_apply {s ℓ n : ℕ} (T : Thresholds s n) (hℓ : 0 < ℓ)
    (x : ℕ) (hx : x < 2 * sketchHalfWidth s ℓ 1) :
    recSketchMod s ℓ T 1 0 ⟨x, hx⟩ =
      repeatMeasPeriod 1 ℓ T 0
        ⟨x, by
          have hx' : x < 2 * ((s + 1) * (ℓ + 1)) := by rwa [sketchHalfWidth_one s ℓ hℓ] at hx
          have : 2 * (s + 1) * (1 * ℓ + 1) = 2 * ((s + 1) * (ℓ + 1)) := by ring
          omega⟩ := by
  change sketchTopRow s ℓ T 0 0 ⟨x, hx⟩ = _; unfold sketchTopRow; dsimp
  have hr0 : ℓ % ℓ = 0 := Nat.mod_self ℓ; have hq0 : ℓ / ℓ = 1 := Nat.div_self hℓ
  have hx' : x < 2 * ((s + 1) * (ℓ + 1)) := by rwa [sketchHalfWidth_one s ℓ hℓ] at hx
  have : 2 * (s + 1) * (1 * ℓ + 1) = 2 * ((s + 1) * (ℓ + 1)) := by ring
  have h2 : x < 2 * (s + 1) * (1 * ℓ + 1) := by omega
  simp only [hr0, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  have hfn : ∀ q, q = 1 → ∀ (h' : x < 2 * (s + 1) * (q * ℓ + 1)),
      repeatMeasPeriod q ℓ T 0 ⟨x, h'⟩ = repeatMeasPeriod 1 ℓ T 0 ⟨x, h2⟩ := by
    rintro q rfl h'; rfl
  split_ifs with hlt
  · exact hfn (ℓ / ℓ) hq0 hlt
  · exact absurd (by rw [hq0]; exact h2) hlt

attribute [nolint defsWithUnderscore] recRepeatCount recMeas satBottomRow satExactMatrix
  sketchHalfWidth stepBottomIdxVal sketchTopRow stepBottomCols recSketchMod generalSketchMatrix

end Papers.arxiv_2304_01365
