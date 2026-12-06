module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon T. Butler, Tsutomu Sasao, Shinobu
   Nagayama, "On the distribution of sensitivities of symmetric Boolean functions",
   arXiv:2306.14401, https://arxiv.org/abs/2306.14401. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2306_14401.CompositionSensitivity

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 4: Generating Function for Maximum-Sensitivity Symmetric Boolean Functions

This module formalizes Section 4 of Butler, Sasao, and Nagayama (`arXiv:2306.14401`,
`TOC_Submitted.tex:180-301`):

* **Counting sequences (`TOC_Submitted.tex:183-214`)**:
  * `numSymmetric n` ($2^{n + 1}$ symmetric $n$-variable Boolean functions, `numSymmetric_eq`),
  * `numMaxSensitivitySymmetric n` ($a_n = 2^{n + 1} - 2 F_n$, `numMaxSensitivitySymmetric_eq`),
  * `numNoOneSymmetric n` ($2 F_n = 2 \, C(n + 1, \hat{1})$, `numNoOneSymmetric_eq_two_fib`),
  * `numCompositions n` ($C(n) = 2^{n - 1}$, `numCompositions_eq`), and
  * `numCompositionsNoOne n` ($C(n, \hat{1})$).
* **Equation (1) (`TOC_Submitted.tex:194`)**:
  $T(z) = \frac{4z}{1 - 2z} = \sum_{n \ge 1} 2^{n + 1} z^n$ (`eq_1_T_gf_hasSum`,
  `eq_1_T_fps`), together with the unshifted $n \ge 0$ series $2 + T(z)$
  (`eq_1_T_gf_hasSum_from_zero`).
* **Equations (2) and (3) (`TOC_Submitted.tex:229, 237`)**:
  Chinn and Heubach's recurrence $C(n, \hat{1}) = 2 C(n - 1, \hat{1}) - C(n - 1, \hat{1}) +
  C(n - 2, \hat{1}) = C(n - 1, \hat{1}) + C(n - 2, \hat{1})$ for $n \ge 2$.
* **Table 2 (`TOC_Submitted.tex:245-257`) & Equation (4) (`TOC_Submitted.tex:290`)**:
  functional equation $N_{\hat{1}}(z) = 2z N_{\hat{1}}(z) + z^2 N_{\hat{1}}(z) - z N_{\hat{1}}(z) +
  2z$ and closed form $N_{\hat{1}}(z) = \frac{2z}{1 - z - z^2}$ on its full disk of convergence
  $|z| < (\sqrt{5} - 1) / 2$ (`table2_NNoOne_fps`, `eq_4_NNoOne_gf_hasSum`).
* **Equation (5) (`TOC_Submitted.tex:297`)**:
  $A(z) = T(z) - N_{\hat{1}}(z) = \frac{4z}{1 - 2z} - \frac{2z}{1 - z - z^2}$
  (`eq_5_A_gf_eq`, `eq_5_A_gf_hasSum`, `eq_5_A_gf_hasSum_from_zero`,
  `hasFPowerSeriesOnBall_A_gf`).
-/

public section

namespace Papers.arxiv_2306_14401

open Cslib Cslib.BitString Filter Finset PaperLib
open scoped Topology

/-! ### 1. Counting Sequences and Chinn–Heubach Recurrences -/

/-- Total number of $n$-variable symmetric Boolean functions (`TOC_Submitted.tex:190-198`). -/
noncomputable def numSymmetric (n : ℕ) : ℕ :=
  Nat.card {f : Cslib.BooleanFunction n | f.IsSymmetric}

/-- $a_n$: number of $n$-variable symmetric Boolean functions with maximum sensitivity $s(f) = n$
(`TOC_Submitted.tex:183`). -/
noncomputable def numMaxSensitivitySymmetric (n : ℕ) : ℕ :=
  Nat.card {f : Cslib.BooleanFunction n |
    f.IsSymmetric ∧ Cslib.BitString.sensitivity f = n}

/-- Number of $n$-variable symmetric Boolean functions whose composition has no $1$'s
(`TOC_Submitted.tex:200`). -/
noncomputable def numNoOneSymmetric (n : ℕ) : ℕ :=
  Nat.card {f : Cslib.BooleanFunction n |
    f.IsSymmetric ∧ PaperLib.Enumerative.Composition.AvoidsOne (compositionOf f)}

/-- $C(n)$: total number of integer compositions of $n$ (`TOC_Submitted.tex:209`). -/
def numCompositions (n : ℕ) : ℕ :=
  Fintype.card (Composition n)

/-- $C(n, \hat{1})$: number of integer compositions of $n$ with no occurrence of $1$
(`TOC_Submitted.tex:210`). -/
public abbrev numCompositionsNoOne (n : ℕ) : ℕ :=
  PaperLib.Enumerative.countCompositionsWithoutOne n

/-- There are $2^{n + 1}$ symmetric $n$-variable Boolean functions (`TOC_Submitted.tex:198`). -/
theorem numSymmetric_eq (n : ℕ) : numSymmetric n = 2 ^ (n + 1) :=
  PaperLib.BooleanFunction.card_isSymmetric n

/-- Small-variable values $4, 8, 16$ noted after Equation (1) (`TOC_Submitted.tex:198`). -/
theorem numSymmetric_small :
    numSymmetric 1 = 4 ∧ numSymmetric 2 = 8 ∧ numSymmetric 3 = 16 := by
  simp [numSymmetric_eq]

/-- $C(n) = 2^{n - 1}$ for every $n \in \mathbb{N}$ (`TOC_Submitted.tex:209`). -/
theorem numCompositions_eq (n : ℕ) : numCompositions n = 2 ^ (n - 1) := by
  unfold numCompositions
  exact (Fintype.card_congr ((compositionEquiv n).trans (compositionAsSetEquiv n))).trans
    (by simp)

/-- **Equation (2) (`TOC_Submitted.tex:229`, Chinn–Heubach 2003)**: inclusion-exclusion
recurrence $C(n, \hat{1}) = 2 C(n - 1, \hat{1}) - C(n - 1, \hat{1}) + C(n - 2, \hat{1})$ for all
$n \ge 2$. -/
theorem eq_2_chinn_heubach {n : ℕ} (hn : 2 ≤ n) :
    numCompositionsNoOne n =
      2 * numCompositionsNoOne (n - 1) - numCompositionsNoOne (n - 1) +
        numCompositionsNoOne (n - 2) := by
  have hrec := PaperLib.Enumerative.countCompositionsWithoutOne_sub_rec hn
  unfold numCompositionsNoOne
  omega

/-- **Equation (3) (`TOC_Submitted.tex:237`)**: simplified Fibonacci recurrence
$C(n, \hat{1}) = C(n - 1, \hat{1}) + C(n - 2, \hat{1})$ for all $n \ge 2$. -/
theorem eq_3_chinn_heubach {n : ℕ} (hn : 2 ≤ n) :
    numCompositionsNoOne n =
      numCompositionsNoOne (n - 1) + numCompositionsNoOne (n - 2) :=
  PaperLib.Enumerative.countCompositionsWithoutOne_sub_rec hn

/-- Exact Fibonacci closed form $a_n = 2^{n + 1} - 2 F_n$ for the number of symmetric $n$-variable
Boolean functions of sensitivity $n$. -/
theorem numMaxSensitivitySymmetric_eq (n : ℕ) :
    numMaxSensitivitySymmetric n = 2 ^ (n + 1) - 2 * Nat.fib n :=
  PaperLib.BooleanFunction.card_isSymmetric_and_sensitivity_eq n

/-- Exact count $2 F_n$ of symmetric $n$-variable Boolean functions whose composition avoids $1$. -/
theorem numNoOneSymmetric_eq_two_fib (n : ℕ) :
    numNoOneSymmetric n = 2 * Nat.fib n := by
  have hset : {f : Cslib.BooleanFunction n |
      f.IsSymmetric ∧ PaperLib.Enumerative.Composition.AvoidsOne (compositionOf f)} =
      {f : Cslib.BooleanFunction n |
        f.IsSymmetric ∧ Cslib.BitString.sensitivity f < n} := by
    ext f
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hf ↦ ?_
    rw [← PaperLib.Enumerative.Composition.one_lt_minPart_iff]
    have hge := PaperLib.Enumerative.Composition.one_le_minPart (compositionOf f)
    have hle := sensitivity_le_vars f
    have hth : Cslib.BitString.sensitivity f = n ↔
        PaperLib.Enumerative.Composition.minPart (compositionOf f) = 1 := theorem_3_1 hf
    omega
  unfold numNoOneSymmetric
  rw [hset]
  exact PaperLib.BooleanFunction.card_isSymmetric_and_sensitivity_lt n

/-- Relation between `numNoOneSymmetric n` and `numCompositionsNoOne (n + 1)`: each $1$-avoiding
composition of $n + 1$ corresponds to $2$ symmetric $n$-variable Boolean functions. -/
theorem numNoOneSymmetric_eq_two_mul_numCompositionsNoOne (n : ℕ) :
    numNoOneSymmetric n = 2 * numCompositionsNoOne (n + 1) := by
  unfold numCompositionsNoOne
  rw [numNoOneSymmetric_eq_two_fib, PaperLib.Enumerative.countCompositionsWithoutOne_succ]

/-- Partition identity $a_n + n_{\hat{1}, n} = 2^{n + 1}$ (`TOC_Submitted.tex:200`). -/
theorem numMaxSensitivitySymmetric_add_numNoOneSymmetric (n : ℕ) :
    numMaxSensitivitySymmetric n + numNoOneSymmetric n = numSymmetric n := by
  have hle : numNoOneSymmetric n ≤ numSymmetric n := by
    classical
    unfold numNoOneSymmetric numSymmetric
    exact Nat.card_mono (Set.toFinite _) fun f hf ↦ hf.1
  rw [numSymmetric_eq, numNoOneSymmetric_eq_two_fib] at hle ⊢
  rw [numMaxSensitivitySymmetric_eq]
  omega

/-- Zero-variable boundary counts: on $n = 0$ variables, both constant Boolean functions are
symmetric with sensitivity $0 = n$, so `numSymmetric 0 = 2`, `numNoOneSymmetric 0 = 0`, and
`numMaxSensitivitySymmetric 0 = 2` (whereas the $n \ge 1$ generating functions in Equations (1) and
(5) have constant term $0$). -/
theorem numSymmetric_zero : numSymmetric 0 = 2 := by
  simp [numSymmetric_eq]

/-- Zero-variable count for `numNoOneSymmetric`: `numNoOneSymmetric 0 = 0`. -/
theorem numNoOneSymmetric_zero : numNoOneSymmetric 0 = 0 := by
  simp [numNoOneSymmetric_eq_two_fib]

/-- Zero-variable count for `numMaxSensitivitySymmetric`: `numMaxSensitivitySymmetric 0 = 2`. -/
theorem numMaxSensitivitySymmetric_zero : numMaxSensitivitySymmetric 0 = 2 := by
  simp [numMaxSensitivitySymmetric_eq]

/-! ### 2. Formal Power Series Identities (`ℤ⟦X⟧`) -/

/-- Formal power series $T_{\mathrm{fps}}(X) = \sum_{n \ge 1} 2^{n + 1} X^n \in \mathbb{Z}\llbracket
X \rrbracket$ (`TOC_Submitted.tex:194`), with constant term $0$ per the $n \ge 1$ convention
$4z + 8z^2 + 16z^3 + \cdots$. -/
def T_fps : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (2 ^ (n + 1) : ℤ)

/-- Formal power series $N_{\hat{1}, \mathrm{fps}}(X) = \sum_{n \ge 0} 2 F_n X^n \in
\mathbb{Z}\llbracket X \rrbracket$ (with $2 F_0 = 0$). -/
def NNoOne_fps : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (2 * Nat.fib n : ℤ)

/-- Formal power series $A_{\mathrm{fps}}(X) = T_{\mathrm{fps}}(X) - N_{\hat{1}, \mathrm{fps}}(X)
= \sum_{n \ge 1} a_n X^n \in \mathbb{Z}\llbracket X \rrbracket$ (`TOC_Submitted.tex:297`). -/
def A_fps : PowerSeries ℤ :=
  T_fps - NNoOne_fps

/-- **Equation (1) (`TOC_Submitted.tex:194`, formal power series form)**:
$T_{\mathrm{fps}}(X) \cdot (1 - 2 X) = 4 X$ in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem eq_1_T_fps :
    T_fps * (1 - 2 * PowerSeries.X) = 4 * PowerSeries.X := by
  have hcomm : T_fps * (1 - 2 * PowerSeries.X) = T_fps - (2 : ℤ) • (PowerSeries.X * T_fps) := by
    rw [zsmul_eq_mul]
    ring
  have hrhs : (4 : PowerSeries ℤ) * PowerSeries.X = (4 : ℤ) • PowerSeries.X := by
    rw [zsmul_eq_mul]
    norm_cast
  rw [hcomm, hrhs]
  ext n
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases n with _ | _ | m
  · simp [T_fps, PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [T_fps, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
    have hne1 : m + 2 ≠ 1 := by omega
    have hne0 : m + 2 ≠ 0 := by omega
    have hne0' : m + 1 ≠ 0 := by omega
    simp only [T_fps, PowerSeries.coeff_mk, hne1, hne0, hne0', ↓reduceIte, mul_zero]
    have hp : (2 : ℤ) ^ (m + 2 + 1) = 2 * (2 : ℤ) ^ (m + 1 + 1) := by ring
    linarith

/-- **Table 2 (`TOC_Submitted.tex:249-255`, formal power series form)**:
$N_{\hat{1}}(X) = 2 X N_{\hat{1}}(X) + X^2 N_{\hat{1}}(X) - X N_{\hat{1}}(X) + 2 X$, including the
initial condition at $n = 1$ (`NNoOne_fps` coefficient $2 F_1 = 2$). -/
theorem table2_NNoOne_fps :
    NNoOne_fps = 2 * PowerSeries.X * NNoOne_fps + PowerSeries.X ^ 2 * NNoOne_fps -
      PowerSeries.X * NNoOne_fps + 2 * PowerSeries.X := by
  have hfib := PaperLib.Enumerative.mk_fib_mul_one_sub_X_sub_X_sq
  have hN : NNoOne_fps = 2 * PowerSeries.mk (fun n ↦ (Nat.fib n : ℤ)) := by
    ext n
    simp [NNoOne_fps]
  have hmul : NNoOne_fps * (1 - PowerSeries.X - PowerSeries.X ^ 2) = 2 * PowerSeries.X := by
    calc
      NNoOne_fps * (1 - PowerSeries.X - PowerSeries.X ^ 2)
          = 2 * ((PowerSeries.mk fun n ↦ (Nat.fib n : ℤ)) *
              (1 - PowerSeries.X - PowerSeries.X ^ 2)) := by
            rw [hN]
            ring
      _ = 2 * PowerSeries.X := by rw [hfib]
  linear_combination hmul

/-- **Equation (4) (`TOC_Submitted.tex:290`, formal power series form)**:
$N_{\hat{1}, \mathrm{fps}}(X) \cdot (1 - X - X^2) = 2 X$ in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem eq_4_NNoOne_fps :
    NNoOne_fps * (1 - PowerSeries.X - PowerSeries.X ^ 2) = 2 * PowerSeries.X := by
  linear_combination table2_NNoOne_fps

/-- Constant term of `T_fps` is $0$ (consistent with `T(z) = 4z / (1 - 2z)` at `z = 0`). -/
theorem coeff_T_fps_zero : PowerSeries.coeff 0 T_fps = 0 := by
  simp [T_fps]

/-- Positive-index coefficients of `T_fps` equal `numSymmetric n` ($2^{n + 1}$). -/
theorem coeff_T_fps_pos {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n T_fps = (numSymmetric n : ℤ) := by
  have hne : n ≠ 0 := by omega
  simp [T_fps, hne, numSymmetric_eq]

/-- Constant term of `A_fps` is $0$ (consistent with `A(z) = 4z/(1-2z) - 2z/(1-z-z^2)` at
`z = 0`, whereas `numMaxSensitivitySymmetric 0 = 2`). -/
theorem coeff_A_fps_zero : PowerSeries.coeff 0 A_fps = 0 := by
  simp [A_fps, T_fps, NNoOne_fps]

/-- Positive-index coefficients of `A_fps` equal `numMaxSensitivitySymmetric n` ($a_n$). -/
theorem coeff_A_fps_pos {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n A_fps = (numMaxSensitivitySymmetric n : ℤ) := by
  have hne : n ≠ 0 := by omega
  have hle : 2 * Nat.fib n ≤ 2 ^ (n + 1) := by
    have h := numMaxSensitivitySymmetric_add_numNoOneSymmetric n
    rw [numSymmetric_eq, numNoOneSymmetric_eq_two_fib] at h
    omega
  unfold A_fps T_fps NNoOne_fps
  simp only [map_sub, PowerSeries.coeff_mk, hne, ↓reduceIte, numMaxSensitivitySymmetric_eq]
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]

/-! ### 3. Analytic Generating Functions (Equations (1), (4), (5)) -/

/-- Complex coefficient sequence of $T(z) = \sum_{n \ge 1} 2^{n + 1} z^n$
(`TOC_Submitted.tex:194`), zeroing out $n = 0$ to match $4z / (1 - 2z)$ at $z = 0$. -/
noncomputable def ogfCoeffT (n : ℕ) : ℂ :=
  if n = 0 then 0 else (numSymmetric n : ℂ)

/-- Complex coefficient sequence of $N_{\hat{1}}(z) = \sum_{n \ge 0} 2 F_n z^n$
(`TOC_Submitted.tex:290`). -/
noncomputable def ogfCoeffNNoOne (n : ℕ) : ℂ :=
  (numNoOneSymmetric n : ℂ)

/-- Complex coefficient sequence of $A(z) = \sum_{n \ge 1} a_n z^n$ (`TOC_Submitted.tex:297`),
zeroing out $n = 0$ to match $4z / (1 - 2z) - 2z / (1 - z - z^2)$ at $z = 0$. -/
noncomputable def ogfCoeffA (n : ℕ) : ℂ :=
  if n = 0 then 0 else (numMaxSensitivitySymmetric n : ℂ)

/-- For $n \ge 1$, `ogfCoeffA n` equals $a_n = \mathrm{numMaxSensitivitySymmetric}(n)$. -/
theorem ogfCoeffA_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ogfCoeffA n = (numMaxSensitivitySymmetric n : ℂ) := by
  simp [ogfCoeffA, hn]

/-- Analytic generating function $T(z) = \frac{4z}{1 - 2z}$ (`TOC_Submitted.tex:194`). -/
noncomputable def T_gf (z : ℂ) : ℂ :=
  4 * z / (1 - 2 * z)

/-- Analytic generating function $N_{\hat{1}}(z) = \frac{2z}{1 - z - z^2}$
(`TOC_Submitted.tex:290`). -/
noncomputable def NNoOne_gf (z : ℂ) : ℂ :=
  2 * z / (1 - z - z ^ 2)

/-- Analytic generating function $A(z) = \frac{4z}{1 - 2z} - \frac{2z}{1 - z - z^2}$
(`TOC_Submitted.tex:297`). -/
noncomputable def A_gf (z : ℂ) : ℂ :=
  4 * z / (1 - 2 * z) - 2 * z / (1 - z - z ^ 2)

/-- **Equation (5) (`TOC_Submitted.tex:200, 297`)**: $A(z) = T(z) - N_{\hat{1}}(z)$. -/
theorem eq_5_A_gf_eq (z : ℂ) : A_gf z = T_gf z - NNoOne_gf z := by
  rfl

/-- On the open disk $|z| < (\sqrt{5} - 1) / 2$, the denominator $1 - z - z^2$ of
$N_{\hat{1}}(z)$ is nonzero (`|z + z^2| < 1`). -/
theorem one_sub_sub_sq_ne_zero_of_norm_lt_inv_goldenRatio {z : ℂ}
    (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) : 1 - z - z ^ 2 ≠ 0 := by
  intro h0
  have heq : z + z ^ 2 = 1 := by linear_combination -h0
  let r : ℝ := (Real.sqrt 5 - 1) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr_eq : r + r ^ 2 = 1 := by
    dsimp [r]
    nlinarith [hsq5]
  have hz_lt : ‖z‖ < r := hz
  have hnorm_sq : ‖z‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg z]
  have hnorm : ‖z + z ^ 2‖ < 1 := by
    calc
      ‖z + z ^ 2‖ ≤ ‖z‖ + ‖z ^ 2‖ := norm_add_le _ _
      _ = ‖z‖ + ‖z‖ ^ 2 := by rw [norm_pow]
      _ < r + r ^ 2 := by linarith
      _ = 1 := hr_eq
  rw [heq, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- On the closed disk $|z| \le 1 / 2$, the denominator $1 - z - z^2$ of $N_{\hat{1}}(z)$ is
nonzero (`|z + z^2| ≤ 3 / 4 < 1`). -/
theorem one_sub_sub_sq_ne_zero_of_norm_le_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    1 - z - z ^ 2 ≠ 0 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  exact one_sub_sub_sq_ne_zero_of_norm_lt_inv_goldenRatio (by linarith)

/-- **Table 2 (`TOC_Submitted.tex:245-257`, analytic form)**: for every $z \in \mathbb{C}$ with
$1 - z - z^2 \ne 0$, $N_{\hat{1}}(z) = 2z N_{\hat{1}}(z) + z^2 N_{\hat{1}}(z) - z N_{\hat{1}}(z) +
2z$. -/
theorem table2_NNoOne_gf {z : ℂ} (hz : 1 - z - z ^ 2 ≠ 0) :
    NNoOne_gf z = 2 * z * NNoOne_gf z + z ^ 2 * NNoOne_gf z - z * NNoOne_gf z + 2 * z := by
  unfold NNoOne_gf
  field_simp
  ring

/-- **Equation (1) (`TOC_Submitted.tex:194`)**: for every $z \in \mathbb{C}$ in the
disk $|z| < 1 / 2$, $\sum_{n = 0}^\infty \mathrm{ogfCoeffT}(n) \, z^n = \frac{4z}{1 - 2z}$. -/
theorem eq_1_T_gf_hasSum {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ ogfCoeffT n * z ^ n) (T_gf z) := by
  have h2z : ‖2 * z‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hgeom := (hasSum_geometric_of_norm_lt_one h2z).mul_left (4 * z)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ogfCoeffT, ↓reduceIte, zero_mul, sub_zero]
  unfold T_gf
  rw [div_eq_mul_inv]
  refine hgeom.congr_fun fun m ↦ ?_
  have hne : m + 1 ≠ 0 := by omega
  simp only [hne, ↓reduceIte, numSymmetric_eq, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_pow]
  ring

/-- Unshifted $n \ge 0$ version of Equation (1): including the two $0$-variable symmetric Boolean
functions shifts the sum by $2$, giving $\sum_{n = 0}^\infty 2^{n + 1} z^n = 2 + T(z)$ on
$|z| < 1 / 2$. -/
theorem eq_1_T_gf_hasSum_from_zero {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ (numSymmetric n : ℂ) * z ^ n) (2 + T_gf z) := by
  have hsum := (hasSum_ite_eq 0 (2 : ℂ)).add (eq_1_T_gf_hasSum hz)
  refine hsum.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [numSymmetric_zero, ogfCoeffT]
  · simp [ogfCoeffT, hn0]

private lemma fib_le_goldenRatio_pow (n : ℕ) :
    (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt1 : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hφ_ge1 : 1 ≤ φ := by
    dsimp [φ]
    linarith
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp [φ]
    nlinarith [hsq5]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simpa [φ] using hφ_ge1
    · rw [Nat.fib_add_two, Nat.cast_add]
      have h0 := ih m (by omega)
      have h1 := ih (m + 1) (by omega)
      calc
        (Nat.fib m : ℝ) + (Nat.fib (m + 1) : ℝ)
            ≤ φ ^ m + φ ^ (m + 1) := add_le_add h0 h1
        _ = φ ^ m * (1 + φ) := by ring
        _ = φ ^ m * φ ^ 2 := by rw [add_comm 1 φ, ← hφ_sq]
        _ = φ ^ (m + 2) := by ring

private lemma fib_partial_sum_telescoping (z : ℂ) (N : ℕ) :
    (1 - z - z ^ 2) * (∑ n ∈ Finset.range (N + 2), (Nat.fib n : ℂ) * z ^ n) =
      z - (Nat.fib (N + 2) : ℂ) * z ^ (N + 2) - (Nat.fib (N + 1) : ℂ) * z ^ (N + 3) := by
  induction N with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 2), mul_add, ih]
    have hfib : (Nat.fib (k + 3) : ℂ) = (Nat.fib (k + 1) : ℂ) + (Nat.fib (k + 2) : ℂ) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    rw [hfib]
    ring

/-- **Equation (4) (`TOC_Submitted.tex:290`)**: for every $z \in \mathbb{C}$ in the full open
disk of convergence $|z| < (\sqrt{5} - 1) / 2$,
$\sum_{n = 0}^\infty \mathrm{ogfCoeffNNoOne}(n) \, z^n = \frac{2z}{1 - z - z^2}$. -/
theorem eq_4_NNoOne_gf_hasSum {z : ℂ} (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) :
    HasSum (fun n : ℕ ↦ ogfCoeffNNoOne n * z ^ n) (NNoOne_gf z) := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_pos : 0 < φ := by
    dsimp [φ]
    nlinarith [Real.sqrt_nonneg 5]
  have hprod : φ * ((Real.sqrt 5 - 1) / 2) = 1 := by
    dsimp [φ]
    nlinarith [hsq5]
  have hφz : φ * ‖z‖ < 1 := by
    calc
      φ * ‖z‖ < φ * ((Real.sqrt 5 - 1) / 2) := mul_lt_mul_of_pos_left hz hφ_pos
      _ = 1 := hprod
  have hsumm_fib : Summable (fun n : ℕ ↦ (Nat.fib n : ℂ) * z ^ n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hφz) fun n ↦ ?_
    rw [norm_mul, RCLike.norm_natCast, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (fib_le_goldenRatio_pow n) (pow_nonneg (norm_nonneg z) n)
  let S : ℂ := ∑' n : ℕ, (Nat.fib n : ℂ) * z ^ n
  have hS : HasSum (fun n : ℕ ↦ (Nat.fib n : ℂ) * z ^ n) S := hsumm_fib.hasSum
  have hterm0 : Tendsto (fun n : ℕ ↦ (Nat.fib n : ℂ) * z ^ n) atTop (𝓝 0) :=
    hsumm_fib.tendsto_atTop_zero
  have hpart : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 2), (Nat.fib n : ℂ) * z ^ n)
      atTop (𝓝 S) :=
    hS.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  have hlhs : Tendsto
      (fun N : ℕ ↦ (1 - z - z ^ 2) * ∑ n ∈ Finset.range (N + 2), (Nat.fib n : ℂ) * z ^ n)
      atTop (𝓝 ((1 - z - z ^ 2) * S)) :=
    tendsto_const_nhds.mul hpart
  have ht1 : Tendsto (fun N : ℕ ↦ (Nat.fib (N + 2) : ℂ) * z ^ (N + 2)) atTop (𝓝 0) :=
    hterm0.comp (tendsto_add_atTop_nat 2)
  have ht2 : Tendsto (fun N : ℕ ↦ (Nat.fib (N + 1) : ℂ) * z ^ (N + 3)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun N : ℕ ↦ ((Nat.fib (N + 1) : ℂ) * z ^ (N + 1)) * z ^ 2)
        atTop (𝓝 (0 * z ^ 2)) :=
      (hterm0.comp (tendsto_add_atTop_nat 1)).mul tendsto_const_nhds
    rw [zero_mul] at hshift
    refine hshift.congr fun N ↦ ?_
    ring
  have hrhs : Tendsto
      (fun N : ℕ ↦ z - (Nat.fib (N + 2) : ℂ) * z ^ (N + 2) -
        (Nat.fib (N + 1) : ℂ) * z ^ (N + 3))
      atTop (𝓝 z) := by
    simpa using (tendsto_const_nhds.sub ht1).sub ht2
  have htel : Tendsto
      (fun N : ℕ ↦ (1 - z - z ^ 2) * ∑ n ∈ Finset.range (N + 2), (Nat.fib n : ℂ) * z ^ n)
      atTop (𝓝 z) :=
    hrhs.congr fun N ↦ (fib_partial_sum_telescoping z N).symm
  have hmul_eq : (1 - z - z ^ 2) * S = z := tendsto_nhds_unique hlhs htel
  have hden_ne : 1 - z - z ^ 2 ≠ 0 := one_sub_sub_sq_ne_zero_of_norm_lt_inv_goldenRatio hz
  have h2S : 2 * S = NNoOne_gf z := by
    unfold NNoOne_gf
    rw [eq_div_iff hden_ne]
    linear_combination 2 * hmul_eq
  rw [← h2S]
  refine (hS.mul_left 2).congr_fun fun n ↦ ?_
  unfold ogfCoeffNNoOne
  rw [numNoOneSymmetric_eq_two_fib]
  push_cast
  ring

/-- **Equation (5) (`TOC_Submitted.tex:297`)**: for every $z \in \mathbb{C}$ with
$|z| < 1 / 2$, $\sum_{n = 0}^\infty \mathrm{ogfCoeffA}(n) \, z^n = \frac{4z}{1 - 2z} -
\frac{2z}{1 - z - z^2}$. -/
theorem eq_5_A_gf_hasSum {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ ogfCoeffA n * z ^ n) (A_gf z) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hz_phi : ‖z‖ < (Real.sqrt 5 - 1) / 2 := by linarith
  rw [eq_5_A_gf_eq]
  refine ((eq_1_T_gf_hasSum hz).sub (eq_4_NNoOne_gf_hasSum hz_phi)).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [ogfCoeffA, ogfCoeffT, ogfCoeffNNoOne, numNoOneSymmetric_eq_two_fib]
  · simp only [ogfCoeffA, ogfCoeffT, ogfCoeffNNoOne, hn0, ↓reduceIte]
    have hpart := numMaxSensitivitySymmetric_add_numNoOneSymmetric n
    have hcast : (numMaxSensitivitySymmetric n : ℂ) =
        (numSymmetric n : ℂ) - (numNoOneSymmetric n : ℂ) := by
      have : (numMaxSensitivitySymmetric n : ℂ) + (numNoOneSymmetric n : ℂ) =
          (numSymmetric n : ℂ) := by exact_mod_cast hpart
      linear_combination this
    rw [hcast, sub_mul]

/-- Unshifted $n \ge 0$ version of Equation (5): including the two $0$-variable symmetric Boolean
functions of sensitivity $0$ ($a_0 = 2$) shifts the sum by $2$, giving
$\sum_{n = 0}^\infty a_n z^n = 2 + A(z)$ on $|z| < 1 / 2$. -/
theorem eq_5_A_gf_hasSum_from_zero {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ (numMaxSensitivitySymmetric n : ℂ) * z ^ n) (2 + A_gf z) := by
  have hsum := (hasSum_ite_eq 0 (2 : ℂ)).add (eq_5_A_gf_hasSum hz)
  refine hsum.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [numMaxSensitivitySymmetric_zero, ogfCoeffA]
  · simp [ogfCoeffA, hn0]

private lemma hasFPowerSeriesOnBall_of_hasSum_ball {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal r) where
  r_le := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun ρ hρ0 hρr ↦ ?_
    have hρ_lt : (ρ : ℝ) < r := by
      have := (ENNReal.ofReal_lt_ofReal_iff hr).mp
        (show ENNReal.ofReal (ρ : ℝ) < ENNReal.ofReal r by simpa using hρr)
      exact this
    have hs := hsum (ρ : ℂ) (by simp [hρ_lt])
    have htend :
        Tendsto (fun n : ℕ ↦ ‖(FormalMultilinearSeries.ofScalars ℂ c) n‖ * (ρ : ℝ) ^ n)
          atTop (𝓝 0) := by
      refine (tendsto_norm_zero.comp hs.summable.tendsto_atTop_zero).congr fun n ↦ ?_
      rw [Function.comp_apply, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, FormalMultilinearSeries.ofScalars_norm]
    exact FormalMultilinearSeries.le_radius_of_tendsto _ htend
  r_pos := ENNReal.ofReal_pos.mpr hr
  hasSum := by
    intro y hy
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
    have hy_lt : ‖y‖ < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hy
    rw [zero_add]
    refine (hsum y hy_lt).congr_fun fun n ↦ ?_
    simp [FormalMultilinearSeries.ofScalars]

/-- `HasFPowerSeriesOnBall` representation of $N_{\hat{1}}(z)$ on its full disk of convergence
$|z| < (\sqrt{5} - 1) / 2$. -/
theorem hasFPowerSeriesOnBall_NNoOne_gf :
    HasFPowerSeriesOnBall NNoOne_gf (.ofScalars ℂ ogfCoeffNNoOne) 0
      (ENNReal.ofReal ((Real.sqrt 5 - 1) / 2)) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < (Real.sqrt 5 - 1) / 2 := by nlinarith [Real.sqrt_nonneg 5]
  exact hasFPowerSeriesOnBall_of_hasSum_ball hpos fun _ hz ↦ eq_4_NNoOne_gf_hasSum hz

/-- `HasFPowerSeriesOnBall` representation of $A(z)$ on $|z| < 1 / 2$, feeding directly into
Section 5's algebraic singularity analysis. -/
theorem hasFPowerSeriesOnBall_A_gf :
    HasFPowerSeriesOnBall A_gf (.ofScalars ℂ ogfCoeffA) 0 (ENNReal.ofReal (1 / 2)) :=
  hasFPowerSeriesOnBall_of_hasSum_ball (by norm_num) fun _ hz ↦ eq_5_A_gf_hasSum hz

/-- Analyticity of $A(z)$ at every point of $|z| \le 1 / 2$ away from its pole $z = 1 / 2$. -/
theorem analyticAt_A_gf_of_ne_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hne : z ≠ 1 / 2) :
    AnalyticAt ℂ A_gf z := by
  have h12 : 1 - 2 * z ≠ 0 := by
    intro h0
    apply hne
    linear_combination -h0 / 2
  have hden2 : 1 - z - z ^ 2 ≠ 0 := one_sub_sub_sq_ne_zero_of_norm_le_half hz
  unfold A_gf
  have han1 : AnalyticAt ℂ (fun w : ℂ ↦ 4 * w / (1 - 2 * w)) z :=
    ((analyticAt_const.mul analyticAt_id).mul
      ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv h12)).congr
      (Eventually.of_forall fun w ↦ (div_eq_mul_inv _ _).symm)
  have han2 : AnalyticAt ℂ (fun w : ℂ ↦ 2 * w / (1 - w - w ^ 2)) z :=
    ((analyticAt_const.mul analyticAt_id).mul
      (((analyticAt_const.sub analyticAt_id).sub (analyticAt_id.pow 2)).inv hden2)).congr
      (Eventually.of_forall fun w ↦ (div_eq_mul_inv _ _).symm)
  exact han1.sub han2

/-- Analyticity of $-N_{\hat{1}}(z) = -\frac{2z}{1 - z - z^2}$ at $z = 1 / 2$. -/
theorem analyticAt_neg_NNoOne_gf_half :
    AnalyticAt ℂ (fun w : ℂ ↦ -NNoOne_gf w) (1 / 2) := by
  have hden_half : 1 - (1 / 2 : ℂ) - (1 / 2 : ℂ) ^ 2 ≠ 0 :=
    one_sub_sub_sq_ne_zero_of_norm_le_half (by norm_num)
  unfold NNoOne_gf
  exact (((analyticAt_const.mul analyticAt_id).mul
    (((analyticAt_const.sub analyticAt_id).sub (analyticAt_id.pow 2)).inv hden_half)).congr
    (Eventually.of_forall fun w ↦ (div_eq_mul_inv _ _).symm)).neg

/-- Decomposition of $A(z)$ at its dominant pole $\alpha_1 = 1 / 2$ into $-N_{\hat{1}}(z)$ plus
$(1 - z / (1 / 2))^{-1} \cdot (4z)$. -/
theorem A_gf_eq_neg_NNoOne_add_pole (z : ℂ) :
    A_gf z = -NNoOne_gf z + (1 - z / (1 / 2 : ℂ)) ^ (-1 : ℂ) * (4 * z) := by
  unfold A_gf NNoOne_gf
  rw [Complex.cpow_neg_one]
  have hdiv : 1 - z / (1 / 2 : ℂ) = 1 - 2 * z := by ring
  rw [hdiv]
  ring

attribute [nolint defsWithUnderscore]
  numSymmetric numMaxSensitivitySymmetric numNoOneSymmetric numCompositions numCompositionsNoOne
  T_fps NNoOne_fps A_fps ogfCoeffT ogfCoeffNNoOne ogfCoeffA T_gf NNoOne_gf A_gf

end Papers.arxiv_2306_14401
